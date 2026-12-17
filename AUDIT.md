# Citation and internal-deduction audit

This audit covers the three papers in this repository:

- **Paper 1:** `supersingular.tex`
- **Paper 2:** `tate_genus_one_exceptional_cases.tex`
- **Paper 3:** `finite_height.tex`

## Method

- Downloaded the arXiv **source** of the cited versions:
  - Guo–Yang, arXiv:`2501.18541v2` (`gy_src/main.tex`);
  - Ito–Ito–Koshikawa, arXiv:`1809.09604v2` (`iik_src/main.tex`).
- Reconstructed theorem numbers from the LaTeX counters (excluding
  `\begin{comment}` blocks and `%` comments) and checked each cited number
  against the actual environment and label.
- Checked bibliographic metadata of Kato–Trihan, Artin–Swinnerton-Dyer,
  Nicole–Vasiu–Wedhorn, Artin–Mazur via Crossref; checked arXiv metadata for
  Vasiu, Viehmann, Urbanik–Yang, Jiang–Shankar–Yang, Hamacher–Yang–Zhao,
  Madapusi Pera, IIK, Guo–Yang.
- Retrieved and read M. Artin, *Supersingular K3 surfaces*,
  Ann. Sci. ENS **7** (1974), 543–567 (Numdam PDF, local copy
  `C:\Users\admin\Downloads\ASENS_1974_4_7_4_543_0.pdf`). In particular
  checked Theorem (1.7), Lemma (1.6), Proposition (1.5), and Lemma (1.8).
- Did **not** independently verify the full text / theorem numbers of
  Artin–Swinnerton-Dyer, Borel, NVW, Ogus, Urbanik–Yang,
  Jiang–Shankar–Yang, Vasiu, Viehmann. Those remain citation-level checks
  only. (NVW, Urbanik–Yang, Jiang–Shankar–Yang were subsequently retrieved
  and checked; see below. Artin–Swinnerton-Dyer and Borel could not be
  obtained online — the only downloaded Borel-volume candidate was
  Humphreys' *Arithmetic Groups*, not Borel's article — and remain
  unverified full-text.)

## Summary of findings

| Paper | Finding | Severity |
|---|---|---|
| 1 | The original proof did not use `h = ∞` in a logically connected way; Artin’s (1.7) uses supersingularity via (1.8) to keep the homogeneous spaces in a closed subfamily of supersingular surfaces. | **Repaired in revised text / Lean skeleton** |
| 1 | The original `prop:construct` had no supersingularity hypothesis; Artin’s proof produces homogeneous spaces that are supersingular by (1.8). If stated for all surfaces it would imply Tate for all height-one surfaces, contradicting Papers 2–3. | **Repaired in revised text** |
| 1 | Homogeneous spaces of order `ℓ^ν > 1` have no rational point, hence no section, so they do not obviously lie in the Weierstrass moduli of elliptic surfaces *with a section*; the finite-type moduli used for the uniform bound is not defined. | **Needs clarification** |
| 1 | Standard relative duality gives `R¹π_*O_X ≅ L^{-1}` of degree `-1`; GY uses `deg((R¹π_*O_X)^∨) = 1`. Papers 1–3 wrote `deg(R¹π_*O_X) = 1`. | **Repaired** |
| 1 | Artin (1.7) and Lemma (1.6) verified against Artin 1974; ASD Lemma 5.18 confirmed indirectly: Artin cites it for the per-`K3` bound. Paper 1’s statement for arbitrary smooth projective surfaces with indefinite NS is a generalization not verbatim in Artin’s quote and still merits checking. | **Partially verified** |
| 2 | All GY theorem numbers checked (`Prop. 2.8`, `Thm. 2.22`, `Prop. 2.23`, `Cor. 2.24`, `Thm. 3.4`, `Thm. 4.2`, `Constr. 4.31`, `Thm. 4.33`, `Rmk. 4.35`) match v2. | Verified |
| 2 | `thm:crys` cites only GY Thm. 3.4 (period morphism); the crystalline F-crystal comparison is GY **Prop. 3.11**. The `(-1)` twist in Prop. 3.11 must be tracked. | **Citation incompleteness** |
| 2 | The assertion that a component of `S^{ss}` meeting `E` has dimension `≥ 6` needs equidimensionality/purity. The revised text isolates the transfer through the extended period morphism as explicit Assumption `assump:equidim`, matching Lean `Paper2Local.h_equidim` (with `h_purity` derived in `paper2SetupOf`). | **Isolated as explicit hypothesis** |
| 2 | `D^-` is used in the proof but never defined in Paper 2; it is defined in GY Set-up 4.1 (`D^- = D \setminus D^+`). | **Minor omission** |
| 2 | `G = SO(Λ^⊥)` and `dim M = 12`, `dim E ≤ 4`, `codim E ≥ 8`, signature and Schur-complement/unimodularity computations check out. | Verified |
| 3 | IIK theorem numbers (`Thm. 1.1`, `Thm. 1.7`, `Thm. 7.1`, `Cor. 7.8`, `Prop. 7.7(4)`, `Prop. 8.2(2)`, `Def. 8.1`, `Lem. 8.3`, `Lem. 9.6`, `Thm. 9.7`, `Props. 9.1, 9.3`, `Prop. 5.2`, `Prop. 6.4`) match IIK v2. | Verified |
| 3 | The claim “from §2 on IIK fix a general quadratic lattice `L`” is **false**: IIK fixes the K3 lattice of rank 22 and its primitive lattice `L` of rank 21, signature `(19,2)`, and uses an auxiliary rank-22 lattice `L̃` (even, self-dual at `p`). The rank-12 port therefore requires a new lattice-embedding/parity check not provided by IIK. | **Port gap / revised in manuscript** |
| 3 | `D(Br) ⊂ L_crys` is attributed to GY `Thm. 3.4`; the relevant GY result is `Prop. 3.11` (crystalline comparison), combined with the K3-specific decomposition `IIK Prop. 6.6`. | **Citation error** |
| 3 | IIK Lemma 7.4 proves `t_H(B)=t_N(B)=-2^{10}` in the K3 case. The rank-12 value `-2^5` is not stated in IIK; it is the author’s scaling argument (consistent with `n=2^6` for a rank-12 Clifford algebra), but it needs its own verification. | **Port burden** |
| 3 | `Props. 9.1–9.3` includes a remark (9.2); actual propositions are 9.1 and 9.3. Minor. | **Minor citation slip** |
| 3 | Same sign issue `deg(R¹π_*O_X)=1` for types `(1,1)`. | **Sign/convention error** |
| all | Kato–Trihan (Invent. Math. 153 (2003), 537–592, DOI `10.1007/s00222-003-0299-2`) and Artin–Swinnerton-Dyer (Invent. Math. 20 (1973), 249–266, DOI `10.1007/BF01394097`) bibliographic data match. | Verified |

## Paper 1: `supersingular.tex`

### Citation checks

- `[GY, Prop. 2.8]` for upper semicontinuity of the Newton polygon:
  **matches** GY v2 Proposition 2.8 (`\label{prop:var_of_Netwon}`).
- `[ASD73, Lemma 5.18]`: bibliographic data for ASD (1973) match. Artin
  1974, proof of Lemma (1.6), explicitly cites `[5], Lemma (5.18)` for the
  individual `K3` bound, so the existence/numbering is confirmed indirectly.
  The original ASD text is still not available locally; Paper 1’s stronger
  wording for arbitrary smooth projective surfaces with indefinite NS is not
  literally verified by Artin’s quote.
- `[Bor63, §5(b)]`: not checked (source not retrieved).
- Artin 1974: Theorem (1.7), Lemma (1.6), Proposition (1.5), Lemma (1.8)
  checked in the Numdam PDF. Artin’s proof shows:
  the homogeneous spaces `X_ν` are supersingular by (1.8); the supersingular
  members of the limited family form a closed subfamily; and Lemma (1.6)
  bounds multisections on that subfamily. The revised Paper 1 now mirrors this
  structure.
- `[KT]` Kato–Trihan: DOI/title/journal/pages verified via Crossref.

### Internal deductions

1. **Supersingularity is not used in the written proof.**
   `thm:main` assumes `h = ∞`, but the proof by contradiction assumes
   `ρ(X) < 14` and derives a contradiction from:
   - the Kummer/relative-cohomology step;
   - `prop:construct`;
   - `lem:torsor`;
   - closedness of `S^{ss}` and `lem:multi`;
   - period `|` index `|` multisection degree.
   The hypothesis `h = ∞` appears only in the sentence “by §5 the supersingular
   locus is closed there”; the text does not show that the `X_ν` lie in the
   supersingular locus, nor how closedness is used. The conditional skeleton
   in `lean/FunctionFieldBSD/ConditionalSkeleton.lean` reflects this: its
   theorem `paper1_main` does not take a supersingularity hypothesis.

2. **`prop:construct` lacks a supersingularity hypothesis as stated.**
   It says: “Suppose `ρ(X) < b₂` ... Then the Jacobian fibration of `X` admits
   homogeneous spaces `X_ν` of arbitrarily high order ...”. If this held for
   every `X`, Paper 1 would prove Tate for all height-one elliptic surfaces in
   every characteristic, making Papers 2–3 unnecessary. The missing
   hypothesis/argument should be supplied.

3. **Torsors versus Weierstrass moduli.**
   `lem:torsor` concludes `p_g = q = 1` and `b₂ = 14`, hence the `X_ν` “lie in
   the finite-type moduli”. A homogeneous space of order `ℓ^ν > 1` has no
   rational point, whereas the Weierstrass moduli of Paper 2 (GY
   Construction 4.31) parametrizes elliptic surfaces *with a section*. The
   finite-type parameter space of genus-one fibrations without a section is
   not defined in the paper. The uniform boundedness of `lem:multi` is then
   not justified over an unspecified parameter space.

4. **Sign of `deg(R¹π_*O_X)`.**
   With `L = O_C(e)` of degree `1`, relative duality gives
   `R¹π_*O_X ≅ (π_*ω_{X/C})^∨ = L^{-1}`, of degree `-1`.
   GY uses `deg((R¹π_*O_X)^∨) = 1`. Papers 1–3 write
   `deg(R¹π_*O_X) = 1`; this should be `deg((R¹π_*O_X)^∨) = 1` or
   `deg(R¹π_*O_X) = -1`.

5. **Verified elementary parts.** The Hodge/Betti arithmetic, signature
   counts, and period–index contradiction are Lean-checked.

## Paper 2: `tate_genus_one_exceptional_cases.tex`

### Citation checks against GY v2 source

All of the following match the cited arXiv version `2501.18541v2`:

- `[GY, Prop. 2.8]`: upper semicontinuity of Newton polygons;
- `[GY, Thm. 2.22]`: Hodge diamond of elliptic surfaces;
- `[GY, Prop. 2.23]`: the three inseparable-`j` cases at `p = 5, 7`;
- `[GY, Cor. 2.24]`: dimension bound for the inseparable-`j` locus;
- `[GY, Constr. 3.3]`: Shimura data/sheaves construction;
- `[GY, Thm. 3.4]`: period morphism;
- `[GY, Thm. 4.2]`: general Tate theorem (items (i), (ii), (iii));
- `[GY, Constr. 4.31]`: Weierstrass moduli construction;
- `[GY, Thm. 4.33]`: `thm: BSD_more_general`;
- `[GY, Rmk. 4.35]`: remaining `p = 5, 7` cases via purity and Morrow.

One citation is incomplete:

- **`thm:crys`** (and the input table's “Period morphism and F-crystal”
  row) attributes to GY `Thm. 3.4` the statement that the primitive
  crystalline cohomology sheaf is isomorphic to the pullback of the
  automorphic F-crystal. GY `Thm. 3.4` gives the period morphism and
  Betti/ℓ-adic/p-adic comparisons; the crystalline F-isocrystal comparison is
  GY **Proposition 3.11** (`prop: crystalline period`), which states, after
  inverting `p`,
  \[
  \alpha_{\mathrm{crys}}:\mathbb L_{\mathrm{crys}}(-1)[1/p]
  \xrightarrow{\ \sim\ } \mathbb P_{\mathrm{crys}}[1/p]|_{\mathcal S_{\mathbb F_p}}
  \]
  (with integrality under a torsion-freeness hypothesis on `H²_crys`, `H³_crys`).
  The `(-1)` twist must be tracked when identifying Newton polygons.

### Internal deductions

1. **Purity/equidimensionality is needed but not explicitly used.**
   The proof of `prop:codim` obtains `codim_M S^{ss} ≤ 6` from the dimension
   formula for the basic locus on the Shimura side and the period morphism.
   In `thm:main2` the text then asserts that “a component of `S^{ss}` meeting
   `E` has dimension `≥ 12 - 6 = 6`”. If `codim_M S^{ss} ≤ 6` is read as the
   codimension of *some* component (the usual definition for reducible
   varieties), this inference is invalid; one needs purity/equidimensionality
   of `S^{ss}` (or of every component meeting `E`). Theorem `thm:purity` is
   stated for Newton strata on the Shimura side, but the paper never invokes
   it and does not justify that purity transfers through the period morphism
   over the discriminant locus `D^-`.

2. **Extended period morphism on the discriminant locus.**
   GY `Prop. 3.11` is formulated for a smooth projective family satisfying
   GY Assumption 3.2. The Weierstrass family in Paper 2 has singular RDP
   fibers over `D`; identifying `S^{ss}` with `ρ^{-1}`(basic stratum) over all
   of `M`, including `D^-`, requires the extended period morphism
   constructions of GY §4. The paper only sketches this (“over the
   discriminant locus ... fibers can be positive-dimensional”), referencing
   `[GY, §1.2, Case D^-]`; a precise citation/proof is missing.

3. **Undefined notation `D^-`.**
   Paper 2 uses `D^- ∩ S^{ss} ∩ E` in the proof of `thm:main2` but never
   defines `D^-`. In GY Set-up 4.1, `D^+ ⊆ D` is the smooth locus of the
   discriminant and `D^- = D \setminus D^+` (closed, codimension `≥ 2` in
   fibers). Paper 2 should recall this definition.

4. **`thm:dim` references not independently checked.**
   The theorem is attributed to Ogus, Urbanik–Yang §6.1, and
   Jiang–Shankar–Yang Prop. 2.2.5. The arXiv records
   `2610.08382v2` (Urbanik–Yang) and `2603.22678v1`
   (Jiang–Shankar–Yang) exist and match the titles; the specific theorem
   numbers were not checked against full texts because the source download
   timed out. NVW (Ann. Sci. ENS 43 (2010), 925–955, DOI
   `10.24033/asens.2136`), Vasiu (`arXiv:0712.1840`) and Viehmann
   (`arXiv:1511.03156`) exist; NVW Thm. 1.2 was not checked full-text.

5. **Verified arithmetic/lattice steps.** `dim M = 2 + (4+6) = 12`,
   `dim E ≤ 4`, `codim E ≥ 8`, signature `(3,11)` and `(2,10)`,
   `codim S^{ss} ∈ {5,6}`, `6 < 8`, and the Schur-complement unimodularity
   are Lean-checked.

## Paper 3: `finite_height.tex`

### Citation checks against IIK v2 source

The following IIK numbers match arXiv:`1809.09604v2`:

- `Thm. 1.1` (`\label{Theorem:CMlifting}`): finite-height K3 has a CM
  lifting after finite extension;
- `Thm. 1.7` (`\label{Theorem:LiftingTorusAction}`): torus-preserving lift;
- `Thm. 7.1` (`\label{Theorem:CMliftingAbelianVariety}`): lift of an
  `O_K`-point on the orthogonal Shimura variety with prescribed Hodge
  filtration;
- `Cor. 7.8` (`\label{Corollary:adapted}`): adapted p-divisible group;
- `Prop. 7.7(4)` (`\label{Proposition:LiftingCrisLattice}`): compatibility
  diagram used in §7.4 to identify the Hodge filtration;
- `Lem. 8.3` (`\label{Lemma:ActionFormalBrauerGroup}`): action of `I_{Q_p}`
  on the formal Brauer group;
- `Prop. 8.2(2)` (`\label{Proposition:KisinGroup(I)}`): rank equality
  `rk I = rk GSpin`, proved via semisimplicity of Frobenius and a split
  maximal torus;
- `Def. 8.1` (`\label{Definition: algebraic group I}`);
- `Lem. 9.6` (`\label{Lemma:FormalGroupLifting}`): lifting the torus action
  to a formal group;
- `Thm. 9.7` (`\label{Theorem:LiftingTorusAction:Restate}`);
- `Props. 9.1` and `9.3`: CM K3 defined over a number field and
  K3 has CM iff Kuga–Satake abelian variety has CM (9.2 is a remark);
- `Prop. 5.2` (`\label{Proposition:KugaSatakeMap}`): étaleness of the
  Kuga–Satake morphism (Madapusi Pera);
- `Prop. 6.4` (`\label{Proposition:CrisOrthogonal}`): identification of
  primitive crystalline cohomology with the orthogonal complement.

### Port issues

1. **IIK is not stated for a general quadratic lattice of arbitrary rank.**
   In IIK §2 the lattice data are fixed as follows:
   - `Λ_K3 = E_8² ⊕ U³` of rank `22`, signature `(19,3)`;
   - `L = E_8² ⊕ U² ⊕ ⟨x+dy⟩` of rank `21`, signature `(19,2)`;
   - `L̃` of rank `22`, signature `(20,2)`, self-dual at `p`, containing `L`
     as a direct summand (IIK Lemma 2.1).
   The general spin group `GSpin(L)` is used for this specific lattice.
   Paper 3's claim that “from §2 on IIK fix a general quadratic lattice `L`”
   overstates IIK's generality. For the `p_g = q = 1` case one must build the
   analogous rank-12/13 lattice data, check evenness/parity, self-duality at
   `p`, and the signature condition. Paper 3 only checks rank, signature, and
   discriminant; parity/evenness is not addressed. This is a substantive
   burden of the port, not a footnote.

2. **GY citation for `D(Br) ⊂ L_crys`.**
   Paper 3 cites GY `Thm. 3.4` for the rank-twelve analogue of IIK
   Prop. 6.4. As in Paper 2, GY `Thm. 3.4` is the period morphism; the
   crystalline comparison is **GY Prop. 3.11**. In addition, extracting
   `D(Br)` inside the primitive cohomology uses the K3-specific
   Hodge–Newton decomposition of IIK `Prop. 6.6`, which itself would need
   adaptation.

3. **Rank-12 Lemma 7.4 trace.**
   IIK Lemma 7.4 (`\label{Lemma:admissible}`) computes
   `t_H(B) = t_N(B) = -2^{10}` for the K3 lattice, using
   `Cl_{F_p} ≅ M_n(F_p)` with `n = 2^{11}`. For a rank-12 lattice the
   Clifford algebra has dimension `2^{12}`, so `n = 2^6` and the
   corresponding value is `-2^5`; this is consistent with IIK's calculation
   but is **not** a direct citation to IIK. The paper's own arithmetic value
   `-2^5 = -32` is Lean-checked; the trace-additivity derivation remains to
   be written out.

4. **Sign/convention.** Same issue as Papers 1–2:
   `deg(R¹π_*O_X) = 1` should be `deg((R¹π_*O_X)^∨) = 1` (GY's height
   normalization).

5. **Minor numbering.** “Props. 9.1–9.3” includes Remark 9.2; the actual
   propositions used are 9.1 and 9.3.

## What is verified by Lean, and what is not

- **Lean-verified:** all arithmetic, signature/lattice/Schur-complement
  calculations, the abstract upper-semicontinuity closedness lemma, the
  dimension-monotonicity contradiction, the period–index unboundedness
  argument, the weight-one purity scalar contradiction, and the conditional
  proof skeletons (with external inputs as explicit hypotheses).
- **Not verified by Lean:** the geometric definitions, the external
  theorems, and the paper-specific adaptation arguments flagged above
  (especially the IIK port and the Paper 1 supersingularity/moduli gap).
- The conditional skeletons in
  `lean/FunctionFieldBSD/ConditionalSkeleton.lean` make the logical status
  explicit: no `sorry`, no project axioms, and the unused/missing hypotheses
  are visible as fields of the `Setup` structures.

## Repairs applied after this audit

The following manuscript and Lean changes were made in response to the findings above:

- **Paper 1:** added the supersingularity hypothesis to `prop:construct`; added the analog of
  Artin's Lemma (1.8) as `lem:jacobian` (`ρ` and formal Brauer group are unchanged under passing
  to the minimal model of the Jacobian fibration); used it in `thm:main` to deduce that the
  torsors `X_ν` are supersingular, then applied closedness of the supersingular locus and
  `lem:multi`; clarified that the homogeneous spaces lie in the finite-type moduli of genus-one
  fibrations of type `(1,1)` (not requiring a section); corrected the Shioda–Tate citation to
  Artin Lemma 1.8; updated the matching Lean skeleton `Paper1Setup` so `h_construct` takes
  `Supersingular X`. Also clarified the Kummer argument and the saturated-line-bundle wording in
  `lem:torsor`.
- **Paper 2:** defined `D^-`; corrected `thm:crys` to work on the smooth locus `M°` with a
  finite étale cover and to cite GY `Thm. 3.4 and Prop. 3.11` including the `(-1)` twist, with
  boundary handled by GY’s extended period morphisms (§1.2 Case `D^-` and §4); isolated the
  purity/equidimensionality transfer as explicit Assumption `assump:equidim` and used it in
  `prop:codim` and `thm:main2`; updated the input table, README conditionality table, and the
  Lean `Paper2Outside`/`Paper2Local` split (`IsComponent`, `h_through`, `h_equidim`, derived
  `h_purity`).
- **Paper 3:** rewrote the IIK generality paragraph to state IIK's actual rank-22/21 lattice
  data and the required rank-12 parity/self-duality check; corrected the GY citations to
  `Prop. 3.11` (and the IIK `Prop. 6.6` decomposition reference); added the rank-12 trace
  scaling detail; fixed `Props. 9.1 and 9.3`; updated the input table.
- **All papers:** corrected `deg(R¹π_*O_X)=1` to `deg((R¹π_*O_X)^∨)=1`.
- **Lean:** `ConditionalSkeleton.lean` matches the corrected Paper 1 statement and retains the
  explicit component/purity hypothesis for Paper 2; `ConditionalOnOutside.lean` separates
  outside-paper inputs from the remaining local geometry; `Cohomology.lean` adds Kummer/Leray
  linear algebra; `LEAN_PACKAGES.md` surveys available packages.

Remaining unverified full-text items (retrieval attempted unsuccessfully):
Artin–Swinnerton-Dyer (Lemma 5.18 is confirmed indirectly through Artin 1974, but the
paper was not read in full) and Borel §5(b). Both are treated as accepted external
inputs in Paper 1 and flagged as such in `VERIFICATION.md`.

For Paper 3, the parity/evenness of the rank-12 primitive lattice remains a genuine
open point of the port: `I_{2,10}` (odd unimodular) and `II_{2,10}` (even unimodular)
have the same rank and signature, while IIK's auxiliary lattice `L̃` is even. The
existing manuscripts/Lean formalisation check the rank, signature, determinant `±1`,
Clifford dimension `2^{12}`, matrix size `n = 2^6`, and the trace scaling `-2^5`, but do
not settle this parity question.
