# Lean 4 verification ledger

This repository contains a Lean 4 project under `lean/` that machine-checks
the elementary, arithmetic, lattice-theoretic, dimension-theoretic,
period-index, and weight-theoretic parts of the three papers.

## Toolchain

- Lean `v4.36.0` (via elan)
- Mathlib `v4.36.0` at `D:\Lean\mathlib4` (local path requirement in
  `lean/lakefile.lean`, so no network access is needed to build)
- Module system: every Lean source starts with `module`

## How to verify

```bash
cd lean
./verify.sh
```

`verify.sh`:

1. runs `lake build` for the `FunctionFieldBSD` library;
2. fails if the build reports any `sorry` declaration;
3. fails if any `axiom`/`constant` is declared in the project;
4. runs `lake env lean Audit.lean`, which prints the axioms used by every
   headline theorem.

Last verified run: `LEAN VERIFICATION PASSED`. Every audited theorem depends
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
there is no `sorryAx` and no project-specific axiom.

See `AUDIT.md` for the citation and internal-deduction audit of the three
papers against the arXiv source of Guo–Yang v2 and Ito–Ito–Koshikawa v2,
including the gaps found (Paper 1 supersingularity/moduli issue, Paper 2
purity/equidimensionality step, Paper 3 IIK port / lattice generality and
GY citation corrections).

Individual builds also work:

```bash
cd lean
lake build FunctionFieldBSD
lake build FunctionFieldBSD.Lattice
```

## What is machine-checked

| File | Contents |
|---|---|
| `lean/FunctionFieldBSD/Arithmetic.lean` | `b₂ = 1+1+12 = 14`, `rank Λ^⊥ = 14-2 = 12`, `dim M = 2+4+6 = 12`, `codim E ≥ 12-4 = 8`, signature arithmetic `(2p_g+1,h^{1,1}-1)=(3,11)`, `(3,11)-(1,1)=(2,10)`, basic-locus dimension arithmetic `b=10=2·5` and codimension `5` or `6`, `6<8`, K3 calibration `19=2·10-1 ⇒ 9`, discriminant congruences mod 2 and mod 3, `disc Λ = -1` and no prime divides `±1`, Kuga–Satake dimensions `2^11`, `2^21`, and trace `-2^5 = -32`. |
| `lean/FunctionFieldBSD/Lattice.lean` | Gram matrix `[[-1,1],[1,0]]` of `Λ = <e,f>`, its determinant `-1`, its explicit inverse `[[0,1],[1,1]]`, diagonalisation `Q(x) = -x₀²+2x₀x₁ ≡ -u²+v²`, signature `(1,1)` of `Λ`; additivity of signatures under orthogonal direct sums; the signature-complement formula `(3,11)-(1,1)=(2,10)`; integer Schur complement `C - Bᵀ A⁻¹ B` and proof that the orthogonal complement of a unimodular block in a unimodular integer Gram matrix is unimodular; corollary for `Λ^⊥`. |
| `lean/FunctionFieldBSD/OrthogonalComplement.lean` | Explicit description of the orthogonal complement in coordinates: vectors orthogonal to the first block are exactly `orthEmbed Ainv B c = (-A⁻¹ B c, c)`, and their Gram matrix is exactly the Schur complement. This justifies identifying `schur` with the Gram matrix of `Λ^⊥`. |
| `lean/FunctionFieldBSD/Dimension.lean` | Upper semicontinuity ⇒ closedness of the maximal (supersingular) stratum; dimension-monotonicity contradiction `dim S ≥ 6 > 4 ≥ dim E ⇒ S ⊄ E`; codimension-bound version used for Paper 2; existence of a uniform bound over a finite family. |
| `lean/FunctionFieldBSD/Period.lean` | Period `∣` index `∣` multisection degree; `ℓ^ν` grows unboundedly (`n+1 ≤ ℓ^n` for `ℓ ≥ 2`); impossibility of a uniform multisection degree bound when torsors of every order `ℓ^ν` exist. |
| `lean/FunctionFieldBSD/Weight.lean` | Weight-one Frobenius invariance contradicts triviality over a finite field with `q > 1`; `finrank NS = finrank H² ⇒ NS = H²` (Tate conclusion from `ρ = b₂`). |
| `lean/FunctionFieldBSD/PaperStatements.lean` | Paper-level named assemblies of the above lemmas, including the basis-form statement of unimodularity of `Λ^⊥` (Paper 2/3 `lem:unimodular`). |
| `lean/FunctionFieldBSD/Cohomology.lean` | Linear-algebra cores of cohomological steps: `kummer_nonzero_image`, `exists_not_mem_of_finrank_lt`, `kummer_linear_core`, `KummerLinearModel.exists_nonzero_class`, and `finrank_eq_of_equiv_prod_subsingleton` (Leray decomposition with vanishing summand). |
| `lean/FunctionFieldBSD/ConditionalOnOutside.lean` | Splits Paper 1/2 hypotheses into `Outside` structures (standard/cited outside-paper inputs) and `Local` structures (remaining paper-local geometric inputs). Paper 1 uses `AbstractFormalGroup`/height (supersingularity is `height = ⊤`), derives Jacobian invariance (`paper1_jacobian_height`, `paper1_supersingular_jacobian_of_height`), defines torsors by equal Jacobian model, derives Kummer (`paper1_kummer_of_standard`), and derives the finite-family uniform bound (`paper1_uniform_bound_of_finite_family`). Paper 2 derives `h_codim_transfer` (`paper2_codim_transfer_of_fiber`) and component dimension (`paper2_component_dim_of_equidim`). Proves `Outside + Local ⇒ conclusions`. |
| `lean/FunctionFieldBSD/ConditionalSkeleton.lean` | Conditional proof skeletons for Papers 1–3: every external input is an explicit field of a `Setup` structure (no axioms), and the internal deductions to the main conclusions and BSD corollaries are proved. Paper 1 keeps Kummer (`h_kummer`), Artin construction (`h_artin_construct`), Jacobian/torsor supersingularity (`paper1_torsor_supersingular`), and uniform bound on the supersingular subfamily. Paper 2 keeps `paper2_codim_M`, component exploration, and main theorem fields (`IsComponent`, `h_purity`, `h_through`). |
| `lean/Audit.lean` | `#print axioms` audit of the headline declarations. |

## Paper-by-paper coverage

### Paper 1 — `supersingular.tex`

| Paper item | Status in Lean |
|---|---|
| Theorem `thm:main` (`h=∞ ⇒ ρ=14 ⇒ Tate`) | **Conditionally formalised**: `paper1_main_outside_local` proves the theorem from `Paper1Outside + Paper1Local`. Core arithmetic/period-index argument is fully checked; geometry remains in the explicit local fields. |
| Corollary `cor:bsd` | **Conditionally formalised**: `paper1_bsd_outside_local` derives BSD from the theorem and Kato–Trihan (outside field). |
| Lemma `lem:kummer` (`H³ ≅ H¹(C)(-1)`, `Br(C)=0`) | **Partially formalised**: weight contradiction `weight_one_cannot_be_trivial`, Leray/dimension core `finrank_eq_of_equiv_prod_subsingleton`, and Kummer linear core `kummer_linear_core`; geometric core isolated in `h_kummer_ℓ`/`h_kummer_br`. |
| Lemma `lem:torsor` (homogeneous spaces stay in the moduli, `b₂=14`) | **Partially formalised**: Hodge/Betti arithmetic `b2_eq_fourteen`, `rank_primitive_lattice`; `TorsorInFamily` is defined by equal Jacobian model; geometric moduli/Hodge-bundle part remains manuscript-level. |
| Lemma `lem:multi` (bounded multisections) | **Partially formalised**: uniform maximum derived by `paper1_uniform_bound_of_finite_family` from per-surface bounds and finite family parametrization; Borel/ASD per-surface geometry is outside input. |
| Lemma `lem:closed` | **Formalised abstractly**: `isClosed_eq_top_of_upperSemicont`. Upper semicontinuity of `Φ` is an external geometric input. |
| Proposition `prop:construct` (Artin/ASD construction of homogeneous spaces) | **Outside input** `h_artin_construct`, with supersingularity hypothesis; used in conditional main theorem. |
| `b₂=14`, `dim M=12`, codim arithmetic, signature counts | **Formalised** in `Arithmetic.lean` and `Lattice.lean`. |

### Paper 2 — `tate_genus_one_exceptional_cases.tex`

| Paper item | Status in Lean |
|---|---|
| Theorem `thm:main` / Theorem `thm:main2` | **Conditionally formalised**: `paper2_main_outside_local` proves the theorem from `Paper2Outside + Paper2Local`; dimension/codimension steps are derived. |
| Theorem `thm:purity` (NVW/Vasiu/Viehmann purity) | **External input**; on `M` its transfer is isolated as `h_equidim` in `Paper2Local`. |
| Theorem `thm:crys` (Guo–Yang period morphism and `F`-crystal comparison) | **External input** (`Paper2Outside` fields); period-morphism/codimension use in `h_dimM`, `h_preimage_dim` local fibre data. |
| Theorem `thm:dim` (basic-locus dimension formula) | **Arithmetic consequences formalised**: `basic_locus_codim`, `basic_locus_codim_le_six`, K3 calibration `k3_supersingular_dimension`, and `paper2_codim_M`; the general Shimura-variety theorem is outside input. |
| Remark `rmk:cal` | **Formalised**: `k3_supersingular_dimension`. |
| Lemma `lem:sig` (signature `(3,11)`, `sig(Λ^⊥)=(2,10)`) | **Formalised**: signature arithmetic, diagonalisation of `Λ`, additivity `sigPos_prod`, and `signature_complement`. |
| Lemma `lem:unimodular` (`Λ^⊥` unimodular, `disc` prime to `p`) | **Formalised**: `paper23_lambda_perp_unimodular` (coordinate description of `Λ^⊥` + Schur complement determinant), plus `no_prime_dvd_unit`. |
| Proposition `prop:codim` (`codim S^{ss} ≤ 6`) | **Conditionally formalised**: arithmetic core `paper2_codim_bound`, fibre transfer `paper2_codim_transfer_of_fiber`, and `paper2_codim_M`; fibre-dimension geometry is in `Paper2Local`. |
| Corollary `cor:bsd` | **Not formalised in the Paper 2 skeleton** (depends on Guo–Yang and Kato–Trihan); Kato–Trihan is available as a field in Paper 1/3 skeletons. |
| Scope remark: discriminant congruences at `p=2,3` | **Formalised**: `discr_mod_two`, `discr_mod_three`. |
| `dim M=12`, `dim E≤4`, `codim E≥8` arithmetic | **Formalised**. |

### Paper 3 — `finite_height.tex`

| Paper item | Status in Lean |
|---|---|
| Theorem `thm:main` (finite height at `p=2,3` ⇒ Tate) | **Not fully formalised** (depends on the IIK port, Mazur–Ogus, Lefschetz (1,1), and Kato–Trihan). The logical assembly "unit-root classes of type (1,1) + Lefschetz ⇒ algebraic" is checked in `paper3_unit_root_algebraic`. |
| Proposition `prop:port` (port of IIK) | **External input**, not formalised. |
| Lemma `lem:unit` (Mazur–Ogus, CM case) | **External input**, not formalised. |
| Lefschetz `(1,1)` | **External input**, not formalised. |
| Rank-12 trace `t_H = t_N = -2^5` | **Arithmetic value formalised** (`trace_rank_twelve`); the trace-additivity/Clifford argument is not formalised. |
| Three K3-data replacements (rank `12`, `disc Λ=-1`, Kuga–Satake dim `2^11`) | **Formalised**: `paper3_k3_data_replacements`, `paper23_lambda_perp_unimodular`. |
| Signature `(1,1)` of `Λ`, `(3,11)` of `H²`, `(2,10)` of `Λ^⊥` | **Formalised** in `Lattice.lean` / `Arithmetic.lean`. |
| Corollary (BSD at `p=2,3`) | **Not formalised** (Kato–Trihan). |


## Provenance of conditional-skeleton hypotheses

The current Lean theorems are conditional on the fields of the `Outside` /
`Local` structures in `ConditionalOnOutside.lean` (which assemble
`Paper1Setup` / `Paper2Setup`). Those fields are not all literally “outside
papers”; the following separates external inputs from paper-local geometric
inputs.

### Paper 1 (`Paper1Setup`)

| Field | Source |
|---|---|
| `h_rho_le_b2` | standard Hodge-index bound (`ρ ≤ b₂`) |
| `h_tate_of_max` | standard Galois descent / paper introduction |
| `h_kato_trihan` | outside paper: Kato–Trihan |
| `h_kummer_ℓ` + `h_kummer_br` | **paper-local geometric core** (`Paper1Local`) split into existence of a `KummerLinearModel` and the identification “nonzero Kummer image ⇒ `Br(X)[ℓ]`”; the linear-algebra existence is proved in Lean by `paper1_kummer_of_standard` |
| `formalHeight` (`Paper1Data.formalGroup`) | geometric base data; `Supersingular X` is *defined* as `formalHeight X = ⊤` |
| `h_artin_construct` | outside input: Artin Thm. 1.7 / ASD §5, plus supersingularity of torsors |
| `h_jacobian_group` | **paper-local** (`Paper1Local`) `lem:jacobian` reduced to equality of abstract formal Brauer groups; height equality and `h_supersingular_jacobian` are derived in Lean (`paper1_jacobian_height`, `paper1_supersingular_jacobian_of_height`) |
| — | `TorsorInFamily` is now defined as equality of Jacobian models, so `h_torsor_jacobian` is no longer an independent local hypothesis |
| `h_per_surface_bound` + `familySize`/`familySurj`/`h_family_surj` | outside input (`Paper1Outside`): ASD Lemma 5.18 + Borel §5(b) + Artin Lemma 1.6 (per-surface bound) plus finite parametrization of the limited family; the uniform maximum is derived in Lean by `paper1_uniform_bound_of_finite_family` |
| `h_period_dvd_index` | standard torsor period–index divisibility |
| `h_index_dvd_degree` | elementary geometry of a multisection as a zero-cycle |

### Paper 2 (`Paper2Setup`)

| Field | Source |
|---|---|
| `h_dim_mono` | standard monotonicity of dimension |
| `h_s0S`, `h_s0E` | setup of the exceptional case |
| `dimSh`, `basicDim`, `h_dimSh`, `h_basicDim` | outside input: basic-locus dimension formula (Ogus / Spec / PRJ) |
| `h_dimM`, `h_preimage_dim` (via `fibreDim`) | **paper-local** (`Paper2Local`) `prop:codim` fibre-dimension data; `h_codim_transfer` is derived in Lean by `paper2_codim_transfer_of_fiber` |
| `h_equidim` | **paper-local** (`Paper2Local`) Assumption `assump:equidim` in codimension form; `6 ≤ dim C` is derived in Lean by `paper2_component_dim_of_equidim` |
| `h_dimE_le` | outside input: GY Cor. 2.24 + dimension arithmetic |
| `IsComponent`, `h_through` | standard decomposition into irreducible components |
| `h_purity` | derived from `h_equidim` and `paper2_codim_transfer_of_fiber` by `paper2_component_dim_of_equidim` |
| `h_tate_complement` | outside input: GY Thm. 4.2(iii) + Thm. 2.22 / isotrivial case |
| `h_deform` | outside input: GY Rmk. 4.35 / Morrow deformation theorem |

Thus Lean currently verifies the implication from **these fields** to the
Paper 1–2 conclusions, not yet the implication from *only* the cited outside
papers: the paper-local fields listed in bold still need either formalisation
or explicit acceptance as hypotheses.

See `LEAN_PACKAGES.md` for a survey of existing Lean algebraic-geometry packages and why none eliminates the remaining local geometric inputs.

## External mathematical inputs not in Mathlib

The following published results are used by the papers and are **not**
formalised in this Lean project; no Lean axiom is introduced for them, so they
are simply outside the verified fragment:

- Artin's supersingular K3 argument and Artin–Swinnerton-Dyer's construction
  and bounded-multisection lemma;
- Borel finiteness of cusps;
- upper semicontinuity of the Newton polygon (Guo–Yang Prop. 2.8);
- Guo–Yang period morphism, `F`-crystal comparison, deformation of line
  bundles, and the reduction of the three exceptional cases;
- purity of Newton strata (Vasiu, Nicole–Vasiu–Wedhorn, Viehmann);
- the dimension formula for the basic locus of orthogonal Shimura varieties
  (Ogus, Urbanik–Yang, Jiang–Shankar–Yang);
- the IIK CM-lifting theorem and its port to `p_g=q=1`, Kisin's group,
  Kuga–Satake theory;
- Mazur–Ogus (CM case) and the Lefschetz `(1,1)` theorem;
- Kato–Trihan's equivalence of the Tate conjecture and BSD over function
  fields;
- all étale/crystalline cohomology, formal Brauer groups, and moduli-space
  geometry.

Accordingly, the Lean project **verifies** the elementary proofs and the
logical/arithmetic skeleton listed above, but it does **not** claim a
complete formalisation of the three research papers.
