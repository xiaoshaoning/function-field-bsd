/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Paper-level statements and assemblies

This file records, in Lean, the parts of the proofs of the three papers that
reduce to the checked arithmetic, lattice, dimension, period-index, and
weight lemmas.

The deep geometric inputs of the papers (Artin's construction, the
Artin--Swinnerton-Dyer bounded-multisection theorem, upper semicontinuity of
the Newton polygon, Guo--Yang's period morphism and $F$-crystal comparison,
purity of Newton strata, the dimension formula for the basic locus, the
Ito--Ito--Koshikawa CM lifting port, Mazur--Ogus, Lefschetz (1,1), and
Kato--Trihan) are **not** formalised here; see `VERIFICATION.md` at the
repository root for the explicit ledger.
-/
module

public import FunctionFieldBSD.Arithmetic
public import FunctionFieldBSD.Lattice
public import FunctionFieldBSD.Dimension
public import FunctionFieldBSD.Period
public import FunctionFieldBSD.Weight
public import FunctionFieldBSD.OrthogonalComplement

@[expose] public section

open Matrix

namespace FunctionFieldBSD

/-! ## Paper 1: `supersingular.tex` -/

/-- Paper 1, Lemma `lem:closed`: the supersingular locus is closed, being the
locus where a function `Φ` assumes its maximal value. -/
theorem paper1_closed_supersingular_locus {X P : Type*} [TopologicalSpace X]
    [PartialOrder P] [OrderTop P] {Φ : X → P}
    (h : ∀ ν : P, IsClosed {x : X | ν ≤ Φ x}) :
    IsClosed {x : X | Φ x = ⊤} :=
  isClosed_eq_top_of_upperSemicont h

/-- Paper 1, final period-index contradiction in the proof of Theorem
`thm:main`: a uniform bound on multisection degrees is incompatible with
torsors of arbitrarily high order `ℓ^ν`. -/
theorem paper1_period_index_contradiction {ℓ N : ℕ} (hℓ : 2 ≤ ℓ)
    (torsors : ∀ ν : ℕ, ∃ d : ℕ, 0 < d ∧ d < N ∧ ℓ ^ ν ∣ d) : False :=
  no_uniform_multisection_bound hℓ torsors

/-- Paper 1, Theorem `thm:main` (linear-algebraic conclusion): if the Picard
number equals `b₂`, then the Neron--Severi space exhausts `H²`. -/
theorem paper1_tate_of_picard_max {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {NS : Submodule K V} (h : Module.finrank K NS = Module.finrank K V) :
    NS = ⊤ :=
  eq_top_of_finrank_eq_of_submodule h

/-! ## Paper 2: `tate_genus_one_exceptional_cases.tex` -/

/-- Paper 2, Lemma `lem:sig` and Proposition `prop:codim`: the signature and
dimension arithmetic yielding `codim S^{ss} ≤ 6`, together with
`codim E ≥ 8`, forces `S^{ss}` to acquire a point outside `E`. -/
theorem paper2_exceptional_locus_avoided {X : Type*} {S E : Set X}
    (dim : Set X → ℕ)
    (hdim : ∀ A B : Set X, A ⊆ B → dim A ≤ dim B)
    (hdimM : dim Set.univ = 12)
    (hcodimS : 12 - dim S ≤ 6)
    (hcodimE : 8 ≤ 12 - dim E) : ∃ x ∈ S, x ∉ E :=
  exists_point_of_codim_bounds dim hdim hdimM hcodimS hcodimE

/-- Paper 2, the signature and basic-locus dimension package:
`sig(Λ^⊥) = (2,10)`, `b = 10 = 2·5`, so the basic locus has dimension `5`
or `4` and codimension `5` or `6`; the bound `6` beats the exceptional
codimension `8`. -/
theorem paper2_numerical_package :
    ((3 : ℤ) - 1, (11 : ℤ) - 1) = (2, 10) ∧
    (2 : ℕ) * 5 = 10 ∧
    ((10 : ℕ) - 5 ≤ 6 ∧ (10 : ℕ) - 4 ≤ 6) ∧
    (6 : ℕ) < 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Paper 2, Remark `rmk:cal`: calibration of the basic-locus dimension
formula against polarized K3 surfaces (`b = 19 = 2·10 - 1`, dimension `9`). -/
theorem paper2_k3_calibration :
    (2 : ℕ) * 10 - 1 = 19 ∧ (10 : ℕ) - 1 = 9 :=
  k3_supersingular_dimension

/-- Paper 2, discriminant congruences at the excluded small characteristics. -/
theorem paper2_discriminant_congruences :
    (∀ a₄ a₆ : ZMod 2, (4 : ZMod 2) * a₄ ^ 3 - 27 * a₆ ^ 2 = a₆ ^ 2) ∧
    (∀ a₄ a₆ : ZMod 3, (4 : ZMod 3) * a₄ ^ 3 - 27 * a₆ ^ 2 = a₄ ^ 3) :=
  ⟨discr_mod_two, discr_mod_three⟩

/-! ## Paper 3: `finite_height.tex` -/

/-- Paper 3, the three K3-specific entries replaced in the port:
primitive rank `12`, `disc(Λ) = -1`, and the Kuga--Satake dimension `2^11`
(instead of the K3 value `2^21`). -/
theorem paper3_k3_data_replacements :
    ((14 : ℕ) - 2 = 12) ∧
    (gramLambda.det = -1) ∧
    ((2 : ℕ) ^ (12 - 1) = 2048) ∧
    ((2 : ℕ) ^ 21 = 2097152) ∧
    ((-(2 ^ 5 : ℤ)) = -32) := by
  refine ⟨by norm_num, det_gramLambda, by norm_num, by norm_num, by norm_num⟩

/-- Paper 3 rank-12 Clifford/trace package: the rank-12 Clifford algebra has
dimension `2^{12}`, so the matrix algebra is `M_n` with `n = 2^6`; the
Kuga–Satake abelian variety has dimension `2^{11}` and the trace value is
`-2^5`. -/
theorem paper3_rank_twelve_clifford_package :
    ((2 : ℕ) ^ 12 = 4096) ∧
    ((2 : ℕ) ^ 6 = 64) ∧
    ((2 : ℕ) ^ 6 * (2 : ℕ) ^ 6 = 2 ^ 12) ∧
    ((2 : ℕ) ^ 12 / 2 = 2 ^ 11) ∧
    ((-(2 ^ 5 : ℤ)) = -32) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Paper 3, Lemma `lem:unimodular`: `disc(Λ^⊥) = ±1`, hence no prime divides
it. -/
theorem paper3_primitive_lattice_unimodular :
    gramLambda.det = -1 ∧
    (∀ p : ℕ, 2 ≤ p → ¬ ((p : ℤ) ∣ (1 : ℤ)) ∧ ¬ ((p : ℤ) ∣ (-1 : ℤ))) :=
  ⟨det_gramLambda, no_prime_dvd_unit⟩

/-- Paper 2 and Paper 3, Lemma `lem:unimodular` in basis form: in a basis
completing `e, f` (with Gram matrix `fromBlocks gramLambda B Bᵀ C`), the
orthogonal complement `Λ^⊥` consists exactly of the vectors `orthEmbed B c`,
with Gram matrix the Schur complement `schur gramLambda gramLambdaInv B C`;
this complement is unimodular whenever the ambient lattice is. -/
theorem paper23_lambda_perp_unimodular {n : ℕ}
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hG : (Matrix.fromBlocks gramLambda B Bᵀ C).det = 1 ∨
      (Matrix.fromBlocks gramLambda B Bᵀ C).det = -1) :
    (∀ v : Fin 2 ⊕ Fin n → ℤ,
      (∀ i : Fin 2, ((Matrix.fromBlocks gramLambda B Bᵀ C) *ᵥ v) (Sum.inl i) = 0) ↔
        ∃ c : Fin n → ℤ, v = orthEmbed gramLambdaInv B c) ∧
    (∀ i j : Fin n,
      orthEmbed gramLambdaInv B (Pi.single i 1) ⬝ᵥ
        ((Matrix.fromBlocks gramLambda B Bᵀ C) *ᵥ
          orthEmbed gramLambdaInv B (Pi.single j 1)) =
        schur gramLambda gramLambdaInv B C i j) ∧
    ((schur gramLambda gramLambdaInv B C).det = 1 ∨
      (schur gramLambda gramLambdaInv B C).det = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact mem_orthogonal_complement_iff gramLambda gramLambdaInv B C
      gramLambda_mul_inv gramLambdaInv_mul v
  · intro i j
    exact gram_orthEmbed gramLambda gramLambdaInv B C gramLambda_mul_inv i j
  · exact orth_complement_lambda_unimodular B C hG

/-- Paper 3, diagonalising `Λ` shows its signature is `(1,1)`. -/
theorem paper3_signature_lambda :
    sigPos ((gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm') = 1 ∧
    sigNeg ((gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm') = 1 :=
  signature_lambda

/-- Paper 3, `lem:unit` plus Lefschetz `(1,1)` (assembly of the two classical
inputs): if every unit-root class is of Hodge type `(1,1)` and every Hodge
`(1,1)` class is algebraic, then every unit-root class is algebraic. -/
theorem paper3_unit_root_algebraic {α : Type*}
    (UnitRoot Hodge11 Algebraic : α → Prop)
    (h_unit : ∀ x, UnitRoot x → Hodge11 x)
    (h_lefschetz : ∀ x, Hodge11 x → Algebraic x) :
    ∀ x, UnitRoot x → Algebraic x := by
  intro x hx
  exact h_lefschetz x (h_unit x hx)

/-- Paper 3, the weight statement underlying the Kummer step: a weight-one
Frobenius eigenvalue cannot be trivial over a finite field with `q > 1`. -/
theorem paper1_kummer_weight_statement {q : ℝ} (hq : 1 < q) (lam : ℂ)
    (hpure : lam.re ^ 2 + lam.im ^ 2 = q) (htriv : lam = 1) : False :=
  weight_one_cannot_be_trivial hq lam hpure htriv

end FunctionFieldBSD
