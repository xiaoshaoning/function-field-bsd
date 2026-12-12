# arXiv submission bundles

Each folder holds one paper's source (`*.tex`) and a `metadata.txt` with the
title, author, abstract, categories, comments and MSC for the submission form.
The `*.zip` files are what you upload to arXiv (they contain the .tex only;
arXiv compiles it).

See `SUBMISSION_CHECKLIST.md` for the actionable checklist and
`COPY_PASTE.md` for the exact form fields. The papers have not yet been
submitted to arXiv.

Build check: each source compiles standalone with `pdflatex` twice, no external
files, no BibTeX (references are inline `thebibliography`). Standard packages only
(amsmath, amssymb, amsthm, geometry, enumitem, hyperref).

## Steps (needs your arXiv account)

1. Log in at https://arxiv.org. A first submission in math.AG/math.NT may need an
   endorsement; if you have posted before, skip this.
2. "Start new submission" -> choose CC BY 4.0 to match `../LICENSE` (arXiv
   licenses are irrevocable) -> upload the `.zip`.
3. arXiv detects the `.tex` and compiles it. Check the generated PDF.
4. Fill the metadata from `metadata.txt` (title, author, abstract, comments, MSC).
5. Primary category `math.AG`, cross-list `math.NT`.
6. Submit. You can upload a replacement (v2) later at any time.

## Order

- `supersingular.zip` — unconditional; submit first.
- `tate_genus_one.zip` — conditional on the NVW purity and basic-locus
  dimension inputs stated in the paper.
- `finite_height.zip` — conditional on the IIK port (stated as Proposition 2.1).
