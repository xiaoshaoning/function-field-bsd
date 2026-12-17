/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Lattice and signature computations

This file machine-checks the lattice-theoretic content of the papers:

* the Gram matrix `[[-1,1],[1,0]]` of `Λ = <e,f>` has determinant `-1` and
  signature `(1,1)` (Paper 2, `lem:sig`; Paper 3, `lem:unimodular`);
* signatures add under orthogonal direct sums, hence from
  `sig(H²) = (3,11)` and `sig(Λ) = (1,1)` one gets `sig(Λ^⊥) = (2,10)`;
* the Schur complement of a unimodular block in a unimodular integer Gram
  matrix is again unimodular (Paper 3, `lem:unimodular`; Paper 2,
  `lem:unimodular`).
-/
module

public import Mathlib

@[expose] public section

namespace FunctionFieldBSD

open Matrix QuadraticForm QuadraticMap

/-! ## The lattice `Λ = <e,f>` -/

/-- The Gram matrix of `Λ = <e,f>`: `e² = e·f = ...` with
`e² = -1`, `e·f = 1`, `f² = 0`. -/
def gramLambda : Matrix (Fin 2) (Fin 2) ℤ := !![(-1 : ℤ), 1; 1, 0]

/-- The determinant of the Gram matrix of `Λ` is `-1`. -/
theorem det_gramLambda : gramLambda.det = -1 := by
  decide

/-- The matrix of `Λ` is invertible over `ℤ`, with explicit inverse
`[[0,1],[1,1]]`. -/
def gramLambdaInv : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]

theorem gramLambda_mul_inv : gramLambda * gramLambdaInv = 1 := by
  decide

theorem gramLambdaInv_mul : gramLambdaInv * gramLambda = 1 := by
  decide

theorem gramLambda_transpose : gramLambdaᵀ = gramLambda := by
  decide

theorem gramLambdaInv_transpose : gramLambdaInvᵀ = gramLambdaInv := by
  decide

/-- The real quadratic form attached to `Λ` is `Q(x) = -x₀² + 2 x₀ x₁`. -/
theorem toQuadraticForm_gramLambda (x : Fin 2 → ℝ) :
    (gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm' x =
      -(x 0) ^ 2 + 2 * x 0 * x 1 := by
  simp [Matrix.toQuadraticForm', gramLambda, Fin.sum_univ_two,
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply]
  ring

/-- The linear change of variables `(u,v) ↦ (u+v, v)` puts the quadratic form
`-x₀² + 2x₀x₁` into diagonal form `-u² + v²`. -/
noncomputable def lambdaDiagonalEquiv :
    (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := fun i => if i = 0 then x 0 - x 1 else x 1
  invFun x := fun i => if i = 0 then x 0 + x 1 else x 1
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_sub_add_comm]
  map_smul' a x := by
    ext i; fin_cases i <;> simp [mul_sub]
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext i; fin_cases i <;> simp

theorem lambda_equivalent_weighted (x : Fin 2 → ℝ) :
    (weightedSumSquares ℝ (fun i : Fin 2 => if i = 0 then (-1 : ℝ) else 1))
        (lambdaDiagonalEquiv x) =
      (gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm' x := by
  rw [toQuadraticForm_gramLambda]
  simp [QuadraticMap.weightedSumSquares_apply, lambdaDiagonalEquiv, Fin.sum_univ_two]
  ring

theorem signature_lambda :
    sigPos ((gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm') = 1 ∧
      sigNeg ((gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm') = 1 := by
  let Q : QuadraticForm ℝ (Fin 2 → ℝ) :=
    (gramLambda.map (Int.castRingHom ℝ)).toQuadraticForm'
  let w : Fin 2 → ℝ := fun i => if i = 0 then (-1 : ℝ) else 1
  have hw : (weightedSumSquares ℝ w) = (weightedSumSquares ℝ w) := rfl
  let e : Q.IsometryEquiv (weightedSumSquares ℝ w) :=
    { toLinearEquiv := lambdaDiagonalEquiv
      map_app' := lambda_equivalent_weighted }
  have hEq : Q.Equivalent (weightedSumSquares ℝ w) := ⟨e⟩
  have hpos : sigPos Q = ({i : Fin 2 | 0 < w i}).ncard :=
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hEq
  have hneg : sigNeg Q = ({i : Fin 2 | w i < 0}).ncard :=
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares hEq
  constructor
  · change sigPos Q = 1
    rw [hpos]
    have hset : {i : Fin 2 | 0 < w i} = {1} := by
      ext i; fin_cases i <;> simp [w]
    rw [hset, Set.ncard_singleton]
  · change sigNeg Q = 1
    rw [hneg]
    have hset : {i : Fin 2 | w i < 0} = {0} := by
      ext i; fin_cases i <;> simp [w]
    rw [hset, Set.ncard_singleton]

/-! ## Signatures of products (orthogonal direct sums) -/

/-- The obvious linear equivalence `(ι₁ → ℝ) × (ι₂ → ℝ) ≃ (ι₁ ⊕ ι₂ → ℝ)`. -/
noncomputable def sumArrowProdEquiv (ι₁ ι₂ : Type*) :
    ((ι₁ → ℝ) × (ι₂ → ℝ)) ≃ₗ[ℝ] (ι₁ ⊕ ι₂ → ℝ) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
  map_add' p q := by ext i; cases i <;> rfl
  map_smul' a p := by ext i; cases i <;> rfl
  left_inv p := by ext i <;> cases p <;> rfl
  right_inv f := by ext i; cases i <;> rfl

/-- `weightedSumSquares` commutes with the product decomposition. -/
theorem weightedSumSquares_prod_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) :
    ((weightedSumSquares ℝ w₁).prod (weightedSumSquares ℝ w₂)).Equivalent
      (weightedSumSquares ℝ (Sum.elim w₁ w₂)) := by
  refine ⟨{ toLinearEquiv := sumArrowProdEquiv ι₁ ι₂, map_app' := ?_ }⟩
  intro p
  simp [sumArrowProdEquiv, QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply,
    Fintype.sum_sum_type]

/-- Signatures add under orthogonal direct sums of real quadratic forms
on finite-dimensional spaces. -/
theorem sigPos_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    [Module ℝ V₁] [Module ℝ V₂] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (Q₁ : QuadraticForm ℝ V₁) (Q₂ : QuadraticForm ℝ V₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  obtain ⟨w₁, ⟨e₁⟩⟩ := Q₁.equivalent_weightedSumSquares
  obtain ⟨w₂, ⟨e₂⟩⟩ := Q₂.equivalent_weightedSumSquares
  have hprod : (Q₁.prod Q₂).Equivalent
      ((weightedSumSquares ℝ w₁).prod (weightedSumSquares ℝ w₂)) := ⟨e₁.prod e₂⟩
  have hall : (Q₁.prod Q₂).Equivalent (weightedSumSquares ℝ (Sum.elim w₁ w₂)) :=
    hprod.trans (weightedSumSquares_prod_equiv w₁ w₂)
  have h1 : sigPos (Q₁.prod Q₂) = sigPos (weightedSumSquares ℝ (Sum.elim w₁ w₂)) :=
    QuadraticMap.Equivalent.sigPos_eq hall
  have h2 : sigPos Q₁ = ({i : _ | 0 < w₁ i}).ncard :=
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e₁⟩
  have h3 : sigPos Q₂ = ({j : _ | 0 < w₂ j}).ncard :=
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e₂⟩
  have h4 : sigPos (weightedSumSquares ℝ (Sum.elim w₁ w₂)) =
      ({i : _ ⊕ _ | 0 < Sum.elim w₁ w₂ i}).ncard := by
    simpa using QuadraticForm.sigPos_weightedSumSquares (𝕜 := ℝ) (w := Sum.elim w₁ w₂)
  rw [h1, h4, h2, h3]
  -- ncard of a sum of sets
  have heq : ({i : _ ⊕ _ | 0 < Sum.elim w₁ w₂ i}).ncard =
      ({i : _ | 0 < w₁ i}).ncard + ({j : _ | 0 < w₂ j}).ncard := by
    have e : {i : _ ⊕ _ // 0 < Sum.elim w₁ w₂ i} ≃
        {i : _ // 0 < w₁ i} ⊕ {j : _ // 0 < w₂ j} :=
      { toFun := fun x => match hx : x.1 with
          | Sum.inl i => Sum.inl ⟨i, by simpa [hx] using x.2⟩
          | Sum.inr j => Sum.inr ⟨j, by simpa [hx] using x.2⟩
        invFun := fun y => match y with
          | Sum.inl i => ⟨Sum.inl i.1, by simpa using i.2⟩
          | Sum.inr j => ⟨Sum.inr j.1, by simpa using j.2⟩
        left_inv := by rintro ⟨i, hi⟩; cases i <;> rfl
        right_inv := by rintro (i | j) <;> rfl }
    calc {i : _ ⊕ _ | 0 < Sum.elim w₁ w₂ i}.ncard
        = Nat.card {i : _ ⊕ _ // 0 < Sum.elim w₁ w₂ i} :=
          (Nat.card_coe_set_eq _).symm
      _ = Nat.card ({i : _ // 0 < w₁ i} ⊕ {j : _ // 0 < w₂ j}) := Nat.card_congr e
      _ = Nat.card {i : _ // 0 < w₁ i} + Nat.card {j : _ // 0 < w₂ j} := Nat.card_sum
      _ = {i : _ | 0 < w₁ i}.ncard + {j : _ | 0 < w₂ j}.ncard := by
          rw [← Nat.card_coe_set_eq ({i : _ | 0 < w₁ i}),
            ← Nat.card_coe_set_eq ({j : _ | 0 < w₂ j})]
          rfl
  exact heq

theorem sigNeg_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    [Module ℝ V₁] [Module ℝ V₂] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (Q₁ : QuadraticForm ℝ V₁) (Q₂ : QuadraticForm ℝ V₂) :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have h1 : sigNeg (Q₁.prod Q₂) = sigPos (-(Q₁.prod Q₂)) := by simp
  have h2 : sigNeg Q₁ = sigPos (-Q₁) := by simp
  have h3 : sigNeg Q₂ = sigPos (-Q₂) := by simp
  have hneg : -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
    ext x; simp [QuadraticMap.prod_apply, add_comm]
  rw [h1, hneg, sigPos_prod, ← h2, ← h3]

/-- Orthogonal decomposition formula for signatures. -/
theorem signature_complement
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} {Q₁ : QuadraticForm ℝ (Fin 2 → ℝ)} {Q₂ : QuadraticForm ℝ V}
    (e : Q.Equivalent (Q₁.prod Q₂))
    (hQ : sigPos Q = 3 ∧ sigNeg Q = 11)
    (hQ₁ : sigPos Q₁ = 1 ∧ sigNeg Q₁ = 1) :
    sigPos Q₂ = 2 ∧ sigNeg Q₂ = 10 := by
  have hp : sigPos Q = sigPos Q₁ + sigPos Q₂ := by
    rw [QuadraticMap.Equivalent.sigPos_eq e, sigPos_prod]
  have hn : sigNeg Q = sigNeg Q₁ + sigNeg Q₂ := by
    rw [QuadraticMap.Equivalent.sigNeg_eq e, sigNeg_prod]
  constructor <;> omega

/-! ## Schur complements and unimodularity of the orthogonal complement -/

/-- Integer Schur complement. Given a block Gram matrix
`fromBlocks A B Bᵀ C` and an inverse `Ainv` of `A` over `ℤ`, this is the
Gram matrix of the orthogonal complement of the first block. -/
def schur {n : ℕ} (_A : Matrix (Fin 2) (Fin 2) ℤ) (Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  C - Bᵀ * Ainv * B

/-- The Schur complement of a unimodular top-left block in a unimodular
Gram matrix is unimodular (has determinant `±1`). -/
theorem det_schur_unimodular {n : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℤ) (Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hAinv : A * Ainv = 1)
    (hG : (Matrix.fromBlocks A B Bᵀ C).det = 1 ∨
      (Matrix.fromBlocks A B Bᵀ C).det = -1) :
    (schur A Ainv B C).det = 1 ∨ (schur A Ainv B C).det = -1 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let Aq : Matrix (Fin 2) (Fin 2) ℚ := A.map f
  let Bq : Matrix (Fin 2) (Fin n) ℚ := B.map f
  let Cq : Matrix (Fin n) (Fin n) ℚ := C.map f
  let Ainvq : Matrix (Fin 2) (Fin 2) ℚ := Ainv.map f
  let Sq : Matrix (Fin n) (Fin n) ℚ := Cq - Bqᵀ * Ainvq * Bq
  have hA_det : A.det = 1 ∨ A.det = -1 := by
    have h : A.det * Ainv.det = 1 := by
      rw [← Matrix.det_mul, hAinv, Matrix.det_one]
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  have hAq_mul : Aq * Ainvq = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map f) hAinv
    simpa [Aq, Ainvq, Matrix.map_mul, Matrix.map_one] using h
  have hAq_det : Aq.det = 1 ∨ Aq.det = -1 := by
    have hdet : Aq.det = f A.det := by
      simpa [Aq, f] using (RingHom.map_det f A).symm
    rw [hdet]
    rcases hA_det with h | h <;> simp [h]
  have hAq_det_ne : Aq.det ≠ 0 := by
    rcases hAq_det with h | h <;> simp [h]
  haveI : Invertible Aq.det := invertibleOfNonzero hAq_det_ne
  haveI : Invertible Aq := Matrix.invertibleOfDetInvertible Aq
  have hinv : ⅟Aq = Ainvq := invOf_eq_right_inv hAq_mul
  let Gq : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℚ :=
    Matrix.fromBlocks Aq Bq Bqᵀ Cq
  have hGq_eq : Gq = (Matrix.fromBlocks A B Bᵀ C).map f := by
    ext i j
    cases i <;> cases j <;> rfl
  have hGq_det : Gq.det = ((Matrix.fromBlocks A B Bᵀ C).det : ℚ) := by
    rw [hGq_eq]
    simpa [f] using (RingHom.map_det f (Matrix.fromBlocks A B Bᵀ C)).symm
  have hGq_sign : Gq.det = 1 ∨ Gq.det = -1 := by
    rcases hG with h | h
    · left; rw [hGq_det, h]; norm_num
    · right; rw [hGq_det, h]; norm_num
  have hformula : Gq.det = Aq.det * Sq.det := by
    have h := Matrix.det_fromBlocks₁₁ Aq Bq Bqᵀ Cq
    rw [hinv] at h
    exact h
  have hSq_det : Sq.det = 1 ∨ Sq.det = -1 := by
    rcases hGq_sign with hg | hg <;> rcases hAq_det with ha | ha
    · left
      have h := hformula
      rw [hg, ha, one_mul] at h
      exact h.symm
    · right
      have h := hformula
      rw [hg, ha] at h
      norm_num at h
      linarith
    · right
      have h := hformula
      rw [hg, ha] at h
      norm_num at h
      linarith
    · left
      have h := hformula
      rw [hg, ha] at h
      norm_num at h
      linarith
  have hSq_map : Sq = (schur A Ainv B C).map f := by
    ext i j
    simp [Sq, schur, Bq, Cq, Ainvq, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, map_sub]
  have hS_det_map : ((schur A Ainv B C).det : ℚ) = Sq.det := by
    have h := RingHom.map_det f (schur A Ainv B C)
    change f (schur A Ainv B C).det = ((schur A Ainv B C).map f).det at h
    rw [← hSq_map] at h
    simpa [f] using h
  have hInt : ((schur A Ainv B C).det : ℚ) = 1 ∨
      ((schur A Ainv B C).det : ℚ) = -1 := by
    rw [hS_det_map]
    exact hSq_det
  rcases hInt with h | h
  · left
    exact_mod_cast h
  · right
    exact_mod_cast h

/-- Corollary for the lattice `Λ = <e,f>` of the papers: in any block Gram
matrix with top-left block `gramLambda`, the Schur complement (the Gram matrix
of the orthogonal complement `Λ^⊥`) is unimodular whenever the whole Gram
matrix is. -/
theorem orth_complement_lambda_unimodular {n : ℕ}
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hG : (Matrix.fromBlocks gramLambda B Bᵀ C).det = 1 ∨
      (Matrix.fromBlocks gramLambda B Bᵀ C).det = -1) :
    (schur gramLambda gramLambdaInv B C).det = 1 ∨
      (schur gramLambda gramLambdaInv B C).det = -1 :=
  det_schur_unimodular gramLambda gramLambdaInv B C gramLambda_mul_inv hG

end FunctionFieldBSD
