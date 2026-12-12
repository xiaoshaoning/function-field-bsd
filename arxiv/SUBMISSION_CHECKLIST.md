# arXiv submission checklist

The bundles are ready; the upload itself needs the author's arXiv account and,
for a first `math.AG` submission, possibly an endorsement.

**Verified 2026-12-13:** `python arxiv/check_submission.py` prints
`PASS finite_height`, `PASS supersingular`, `PASS tate_genus_one`, and
`submission-ready`. No arXiv identifiers exist yet.

## Rate limit

The account can submit **2 new papers per calendar month**. Do not submit a
placeholder or duplicate to use the quota. Recommended split:

- **This month:** paper 1 (supersingular, unconditional) and paper 2 (the three
exceptional cases).
- **Next month:** paper 3 (finite height, conditional on the IIK port), after
paper 1 is already public.

If you prefer the companion pair 1 + 3 first, swap papers 2 and 3; the three
uploads are independent.

## Before submitting

- [ ] Log in as `xiaoshaoning`; the account email is verified.
- [ ] Check whether `math.AG` requires an endorsement for this account.
- [x] Run `python arxiv/check_submission.py`; it prints
      `PASS finite_height`, `PASS supersingular`, `PASS tate_genus_one`, and
      `submission-ready` (2026-12-13).
- [ ] Decide the arXiv license. arXiv licenses are irrevocable. Choosing
      CC BY 4.0 matches this repository's `LICENSE` for the papers.

## Each paper

| Order | Month | Paper | Upload | Primary | Cross-list | Status |
|---|---|---|---|---|---|---|
| 1 | 1 | Supersingular case | `supersingular.zip` | `math.AG` | `math.NT` | Unconditional |
| 2 | 1 | Exceptional cases at `p = 5, 7` | `tate_genus_one.zip` | `math.AG` | `math.NT` | Conditional on NVW purity and basic-locus dimension inputs |
| 3 | 2 | Finite height at `p = 2, 3` | `finite_height.zip` | `math.AG` | `math.NT` | Conditional on the IIK port to `p_g = q = 1` |

For each paper:

1. Start a new submission and choose the license (CC BY 4.0 if available).
2. Upload the `.zip`; arXiv extracts and compiles the `.tex`.
3. Check the compiled PDF and the page count.
4. Fill the metadata from the corresponding `metadata.txt`: title, author,
   abstract, comments, and MSC.
5. Set the primary category to `math.AG` and cross-list `math.NT`.
6. Preview, then submit.
7. Record the arXiv identifier.

## After the announcements

- [ ] Add the arXiv identifiers to `README.md` under **Status**.
- [ ] Commit and push the update; tag the next release if appropriate.
- [ ] Keep the PDFs and bundles in sync with any replacement (v2) source.
