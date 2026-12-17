# Function-field BSD: three papers

Preprints by **Xiao, Shaoning** (<xiaoshaoning@foxmail.com>) on the Tate
conjecture for divisors on height-one genus-one elliptic surfaces, and the
Birch–Swinnerton-Dyer conjecture over function fields.

Repository: <https://github.com/xiaoshaoning/function-field-bsd>

## Papers

### 1. The supersingular case for height-one elliptic surfaces

`h = ∞ ⇒ ρ = b₂ = 14` over genus-one bases, in every characteristic.
Unconditional. Files: `supersingular.tex`, `supersingular.pdf`;
bundle: `arxiv/supersingular.zip`.

### 2. The supersingular locus is large enough: the three exceptional cases of the Tate conjecture for surfaces of geometric genus one

For `p = 5, 7` and `j` nonconstant and inseparable, the supersingular locus in
the Weierstrass moduli has codimension at most 6; combined with Guo–Yang this
proves Tate for the three exceptional cases, and with their `p ≥ 11` result,
BSD for every height-one elliptic curve over a genus-one global function field
of characteristic `p ≥ 5`. See **Conditionality** below. Files:
`tate_genus_one_exceptional_cases.tex`,
`tate_genus_one_exceptional_cases.pdf`; bundle:
`arxiv/tate_genus_one.zip`.

### 3. The finite-height case at characteristic two and three: CM liftings and the Tate conjecture

For `p = 2, 3` and finite formal Brauer height, CM lifting (IIK) plus
Lefschetz `(1,1)` proves Tate for divisors. See **Conditionality** below; the
input table is in the paper. Files: `finite_height.tex`, `finite_height.pdf`;
bundle: `arxiv/finite_height.zip`.

## Conditionality

| Paper | Status | External input |
|---|---|---|
| 1. Supersingular | Unconditional | None. |
| 2. Exceptional cases | Conditional | The published NVW purity and basic-locus dimension inputs stated in the paper, together with the explicit equidimensionality assumption for the pullback \(S^{ss}\subset M\). The BSD corollary also uses Guo–Yang for `p ≥ 11`. |
| 3. Finite height at `p = 2, 3` | Conditional | A port of the Ito–Ito–Koshikawa (IIK) lifting theorem from K3 surfaces to the case `p_g = q = 1`. |

Only paper 1 is unconditional. Papers 2 and 3 state their inputs explicitly in
their abstracts and input tables. Paper 3 is currently being revised in
`D:\projects\BSD`; the copy in this repository is provisional.

## Abstracts

### 1. The supersingular case for height-one elliptic surfaces

> Let k be a finite field of characteristic p, let C/k be a smooth projective
> genus-one curve, and let π: X → C be a minimal smooth projective elliptic
> surface with a section and deg((R¹π_*O_X)^∨) = 1. We show that if the formal
> Brauer group of X has infinite height, then the geometric Picard number of X
> is maximal, ρ(X) = b₂ = 14; consequently X satisfies the Tate conjecture for
> divisors over k. The argument is Artin's proof for elliptic supersingular K3
> surfaces, transported to the case p_g = q = 1. The transport needs four
> checks — the Kummer step, the homogeneous spaces, the bounded-multisection
> lemma, and the closedness of the supersingular locus — none of which uses the
> triviality of the canonical bundle or q = 0. The result holds in every
> characteristic, in particular for p = 2, 3, where the Tate conjecture for
> these surfaces was previously open. Combined with the equivalence of
> Kato–Trihan, it removes the supersingular half of the remaining
> small-characteristic cases of the Birch–Swinnerton-Dyer conjecture over
> function fields.

### 2. The supersingular locus is large enough: the three exceptional cases of the Tate conjecture for surfaces of geometric genus one

> Let k be a finite field of characteristic p ∈ {5, 7} and let X be a minimal
> smooth projective elliptic surface over a genus-1 curve, of height one, whose
> j-invariant map is nonconstant and inseparable. We show that the
> supersingular locus in the Weierstrass moduli containing X has codimension at
> most 6. Combined with the reduction of Guo–Yang, this proves the Tate
> conjecture for divisors on X; together with [GY, Thm. 1.1], which covers
> p ≥ 11, it shows that every height-one elliptic curve over a genus-1 global
> function field of characteristic p ≥ 5 satisfies the Birch–Swinnerton-Dyer
> conjecture.

### 3. The finite-height case at characteristic two and three: CM liftings and the Tate conjecture

> Let k be a finite field of characteristic p ∈ {2, 3}, let C/k be a smooth
> projective genus-one curve, and let π: X → C be a minimal smooth projective
> elliptic surface with a section and deg((R¹π_*O_X)^∨) = 1, of *finite* formal
> Brauer height. We assemble the CM-lifting method of Ito–Ito–Koshikawa with
> the classical Lefschetz (1, 1) theorem to prove that X satisfies the Tate
> conjecture for divisors over k. The only external input is a port of the IIK
> lifting theorem from K3 surfaces to the case p_g = q = 1, whose K3-specific
> ingredients we isolate and show to be replaceable. Together with the
> supersingular companion note, this covers all heights at p = 2, 3
> (conditionally on the port).


## Lean 4 verification

A Lean 4 project lives under `lean/` and checks the elementary,
arithmetic, lattice-theoretic, dimension-theoretic, period-index, and
weight-theoretic parts of all three papers, together with conditional proof
skeletons for Papers 1–2. Build and audit with:

```bash
cd lean
./verify.sh
```

### Verification status

**Last run:** 2026-12-18.

- `cd lean && ./verify.sh` — **PASSED**.
  - No `sorry`; no project-specific axioms.
  - All audited theorems depend only on Lean's standard axioms
    (`propext`, `Classical.choice`, `Quot.sound`).
- `python arxiv/check_submission.py` — **PASS** for all three bundles
  (`submission-ready`).

| Paper | Lean status | Remaining explicit inputs |
|---|---|---|
| **1. Supersingular** | Arithmetic, lattice/signature, Schur-complement unimodularity, closedness, Kummer linear algebra, period–index contradiction, finite-family uniform bound, and conditional main/BSD theorems (`paper1_main_outside_local`, `paper1_bsd_outside_local`) are checked. | `Paper1Local`: `h_kummer_ℓ`, `h_kummer_br`, `h_jacobian_group`; plus `Paper1Outside` fields. ASD Lemma 5.18 is confirmed indirectly via Artin 1974; Borel §5(b) is unverified full-text. |
| **2. Exceptional cases** | Signature/codimension/dimension arithmetic, component-avoidance step, codim-transfer and component-dimension derivations, and conditional main theorem (`paper2_main_outside_local`, `paper2_codim_M_outside_local`) are checked. | `Paper2Local`: period-morphism fibre-dimension data (`fibreDim`, `h_dimM`, `h_preimage_dim`) and equidimensionality `h_equidim` (Assumption `assump:equidim`); plus `Paper2Outside` fields. |
| **3. Finite height** | Arithmetic/lattice/Clifford/trace data and logical skeleton (`paper3_main`, `paper3_bsd`) are checked. | Entire IIK port/geometric lift remains an outside hypothesis; manuscript is provisional pending revision in `D:\projects\BSD`. |

The exact outside/local boundary is machine-visible in
`lean/FunctionFieldBSD/ConditionalOnOutside.lean`. Thus Papers 1–2 are
**Lean-verified conditional on `Outside + Local` hypotheses**, not yet
conditional on the cited outside papers alone. No existing Lean package
eliminates the remaining local geometry (`LEAN_PACKAGES.md`).

See `VERIFICATION.md` for the full paper-by-paper ledger and field
provenance, and `AUDIT.md` for the citation/internal-deduction audit.

## Files

- The three LaTeX sources and compiled PDFs at the repository root.
- `arxiv/` — submission bundles: one directory per paper with the source and
  `metadata.txt`, the `.zip` files, `check_submission.py`, and the submission
  checklist.
- Build: `pdflatex` twice; no BibTeX (references are an inline
  `thebibliography`).

## Status

The three arXiv bundles are submission-ready. `python arxiv/check_submission.py`
prints `PASS` for all three papers and `submission-ready` (verified 2026-12-18).

They have **not** been uploaded. Submission requires the author's arXiv account,
acceptance of arXiv's irrevocable license, and — for a first `math.AG`
submission — possibly an endorsement. The upload order is recorded in
`arxiv/SUBMISSION_CHECKLIST.md`.

## Archiving

The `v1.0.5` tag includes `.zenodo.json`; create the GitHub release from that
tag so Zenodo can mint the DOI.

## Citation

See `CITATION.cff`. The individual preprints are listed above.

## License

The papers and documentation are licensed under CC BY 4.0; the code
`arxiv/check_submission.py` is MIT. See `LICENSE`.
