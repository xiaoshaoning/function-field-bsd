"""Is a bundle actually submission-ready? Checks, not reassurance.

For each paper under arxiv/<name>/:
  1. the zip (arxiv/<name>.zip) holds exactly the source and is byte-identical to the working copy;
  2. the source compiles from a clean directory (pdflatex twice, zero errors) -- arXiv compiles
     exactly that, with no access to anything outside the upload;
  3. metadata.txt has every field the arXiv form needs, and the abstract is plain text
     (no $ or backslash commands, which the form rejects);
  4. the page count of the built PDF matches the "N pages" claim in the Comments field.

A check that cannot run says so (SKIP), never a silent pass: pdfinfo missing is reported, and a
compile failure is a failure even if a stale PDF exists.

Run: python arxiv/check_submission.py
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REQUIRED = ("Title", "Author", "Email", "Primary category", "Cross-list", "Comments", "MSC")


def _fields(text):
    out = {}
    for line in text.splitlines():
        m = re.match(r"^([A-Za-z][A-Za-z -]*?):\s*(.*)$", line)
        if m:
            out[m.group(1).strip()] = m.group(2).strip()
    return out


def _pages(pdf):
    try:
        out = subprocess.run(["pdfinfo", pdf], capture_output=True, text=True, timeout=60)
    except FileNotFoundError:
        return None
    m = re.search(r"^Pages:\s+(\d+)", out.stdout, re.M)
    return int(m.group(1)) if m else None


def check(name):
    """The zip is a sibling of the folder: arxiv/<name>.zip next to arxiv/<name>/."""
    d = os.path.join(HERE, name)
    z = os.path.join(HERE, name + ".zip")
    texs = [f for f in os.listdir(d) if f.endswith(".tex")]
    problems = []
    if not os.path.exists(z) or len(texs) != 1:
        return [f"expected {name}.zip and one .tex, found "
                f"{'zip' if os.path.exists(z) else 'no zip'} / {texs}"]
    tex = texs[0]

    with zipfile.ZipFile(z) as zf:
        names = zf.namelist()
        if names != [tex]:
            problems.append(f"zip holds {names}, expected [{tex}]")
        elif zf.read(tex) != open(os.path.join(ROOT, tex), "rb").read():
            problems.append("zip content differs from the working copy")

    meta_path = os.path.join(d, "metadata.txt")
    if not os.path.exists(meta_path):
        problems.append("metadata.txt missing")
        meta = ""
    else:
        meta = open(meta_path, encoding="utf-8").read()
        f = _fields(meta)
        for key in REQUIRED:
            if not f.get(key):
                problems.append(f"metadata field missing or empty: {key}")
        abstract = meta.split("Abstract", 1)[-1]
        if "$" in abstract or "\\" in abstract:
            problems.append("abstract contains TeX ($ or backslash); the form needs plain text")
        if len(abstract.strip()) < 400:
            problems.append(f"abstract suspiciously short ({len(abstract.strip())} chars)")

    # compile from a clean directory, exactly as arXiv would
    tmp = tempfile.mkdtemp(prefix="arxivchk_")
    try:
        shutil.copy(os.path.join(ROOT, tex), os.path.join(tmp, tex))
        for _ in range(2):
            r = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", tex],
                               cwd=tmp, capture_output=True, text=True, timeout=600)
        log_path = os.path.join(tmp, tex[:-4] + ".log")
        errors = 0
        if os.path.exists(log_path):
            log = open(log_path, encoding="utf-8", errors="ignore").read()
            errors = len(re.findall(r"^!", log, re.M))
            if re.search(r"undefined", log, re.I):
                problems.append("log reports undefined references/citations")
        if r.returncode != 0 or errors:
            problems.append(f"compile failed (exit {r.returncode}, {errors} errors)")
        pdf = os.path.join(tmp, tex[:-4] + ".pdf")
        if not os.path.exists(pdf):
            problems.append("no PDF produced")
        else:
            got = _pages(pdf)
            m = re.search(r"(\d+)\s+pages", _fields(meta).get("Comments", ""))
            if got is None:
                print("   SKIP: pdfinfo not available, page count unchecked")
            elif m and int(m.group(1)) != got:
                problems.append(f"Comments say {m.group(1)} pages, PDF has {got}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return problems


def main():
    names = sorted(x for x in os.listdir(HERE) if os.path.isdir(os.path.join(HERE, x)))
    bad = 0
    for name in names:
        problems = check(name)
        print(("PASS " if not problems else "FAIL ") + name)
        for p in problems:
            print("   -", p)
            bad += 1
    if not names:
        print("SKIP: no bundle directories found")
        return 1
    print("submission-ready" if not bad else f"{bad} problem(s)")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
