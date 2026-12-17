/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# The orthogonal complement of the first block in a Gram matrix

Given a block Gram matrix `fromBlocks A B Bᵀ C` with `A` invertible over `ℤ`,
the vectors of the orthogonal complement of the first block are the image of
the linear embedding
`c ↦ (-A⁻¹ B c, c)`.
The Gram matrix of this image is the integer Schur complement
`C - Bᵀ A⁻¹ B` from `FunctionFieldBSD.Lattice`.

These lemmas justify calling `schur A Ainv B C` the Gram matrix of `Λ^⊥`
in Paper 2 (`lem:unimodular`) and Paper 3 (`lem:unimodular`).
-/
module

public import FunctionFieldBSD.Lattice

@[expose] public section

namespace FunctionFieldBSD

open Matrix

/-- The embedding of the complement coordinates `c` into the ambient
coordinates `(u, c)` by `u = -A⁻¹ B c`. -/
def orthEmbed {n : ℕ} (Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (c : Fin n → ℤ) : Fin 2 ⊕ Fin n → ℤ :=
  Sum.elim (fun i => -(Ainv *ᵥ (B *ᵥ c)) i) c

/-- Applying the block Gram matrix to an `orthEmbed` vector gives zero in the
first block and the Schur complement applied to `c` in the second block. -/
theorem fromBlocks_mulVec_orthEmbed {n : ℕ}
    (A Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hA : A * Ainv = 1) (c : Fin n → ℤ) :
    (Matrix.fromBlocks A B Bᵀ C) *ᵥ orthEmbed Ainv B c =
      Sum.elim (0 : Fin 2 → ℤ) (schur A Ainv B C *ᵥ c) := by
  have hinl : (orthEmbed Ainv B c) ∘ Sum.inl =
      fun i => -(Ainv *ᵥ (B *ᵥ c)) i := rfl
  have hinr : (orthEmbed Ainv B c) ∘ Sum.inr = c := rfl
  rw [Matrix.fromBlocks_mulVec, hinl, hinr]
  funext x
  cases x with
  | inl i =>
      simp only [Sum.elim_inl]
      have hneg : A *ᵥ (fun i => -(Ainv *ᵥ (B *ᵥ c)) i) =
          A *ᵥ (-(Ainv *ᵥ (B *ᵥ c))) := rfl
      rw [Pi.add_apply, hneg, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      simp [hA]
  | inr j =>
      simp only [Sum.elim_inr]
      have hneg : Bᵀ *ᵥ (fun i => -(Ainv *ᵥ (B *ᵥ c)) i) =
          Bᵀ *ᵥ (-(Ainv *ᵥ (B *ᵥ c))) := rfl
      rw [Pi.add_apply, hneg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [schur, Matrix.sub_mulVec]
      simp [sub_eq_add_neg, add_comm]

/-- The first block of `G *ᵥ orthEmbed` is zero: `orthEmbed` lands in the
orthogonal complement of the first block. -/
theorem fromBlocks_mulVec_orthEmbed_inl {n : ℕ}
    (A Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hA : A * Ainv = 1) (c : Fin n → ℤ) (i : Fin 2) :
    ((Matrix.fromBlocks A B Bᵀ C) *ᵥ orthEmbed Ainv B c) (Sum.inl i) = 0 := by
  rw [fromBlocks_mulVec_orthEmbed A Ainv B C hA]
  simp

/-- Every vector orthogonal to the first block is uniquely of the form
`orthEmbed Ainv B c`, provided `A` and `Ainv` are mutually inverse. -/
theorem mem_orthogonal_complement_iff {n : ℕ}
    (A Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hA : A * Ainv = 1) (hA' : Ainv * A = 1) (v : Fin 2 ⊕ Fin n → ℤ) :
    (∀ i : Fin 2, ((Matrix.fromBlocks A B Bᵀ C) *ᵥ v) (Sum.inl i) = 0) ↔
      ∃ c : Fin n → ℤ, v = orthEmbed Ainv B c := by
  constructor
  · intro hv
    let u : Fin 2 → ℤ := fun i => v (Sum.inl i)
    let c : Fin n → ℤ := fun j => v (Sum.inr j)
    have hcomp : v = Sum.elim u c := by
      funext x
      cases x <;> rfl
    have hzero : A *ᵥ u + B *ᵥ c = 0 := by
      funext i
      have hi := hv i
      have h1 : ((Matrix.fromBlocks A B Bᵀ C) *ᵥ v) (Sum.inl i) =
          (A *ᵥ u + B *ᵥ c) i := by
        rw [hcomp, Matrix.fromBlocks_mulVec]
        rfl
      rw [h1] at hi
      exact hi
    have hAu : Ainv *ᵥ (A *ᵥ u + B *ᵥ c) = u + Ainv *ᵥ (B *ᵥ c) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hA', Matrix.one_mulVec]
    have hzero' := congrArg (fun w => Ainv *ᵥ w) hzero
    rw [hAu, Matrix.mulVec_zero] at hzero'
    have hu : u = -(Ainv *ᵥ (B *ᵥ c)) :=
      eq_neg_iff_add_eq_zero.mpr hzero'
    refine ⟨c, ?_⟩
    rw [hcomp]
    funext x
    cases x with
    | inl i => simp [orthEmbed, u, hu]
    | inr j => simp [orthEmbed, c]
  · rintro ⟨c, rfl⟩ i
    exact fromBlocks_mulVec_orthEmbed_inl A Ainv B C hA c i

/-- The Gram matrix of the vectors `orthEmbed Ainv B (e_j)` is the integer
Schur complement `schur A Ainv B C`. -/
theorem gram_orthEmbed {n : ℕ}
    (A Ainv : Matrix (Fin 2) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (hA : A * Ainv = 1) (i j : Fin n) :
    orthEmbed Ainv B (Pi.single i 1) ⬝ᵥ
        ((Matrix.fromBlocks A B Bᵀ C) *ᵥ orthEmbed Ainv B (Pi.single j 1)) =
      schur A Ainv B C i j := by
  rw [fromBlocks_mulVec_orthEmbed A Ainv B C hA]
  have hdot : orthEmbed Ainv B (Pi.single i 1) ⬝ᵥ
      Sum.elim (0 : Fin 2 → ℤ) (schur A Ainv B C *ᵥ Pi.single j 1) =
      (Pi.single i 1 : Fin n → ℤ) ⬝ᵥ
        (schur A Ainv B C *ᵥ Pi.single j 1) := by
    simp [dotProduct, Fintype.sum_sum_type, orthEmbed]
  rw [hdot, Matrix.mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

end FunctionFieldBSD
