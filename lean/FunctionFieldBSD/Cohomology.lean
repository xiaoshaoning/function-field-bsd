/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Finite-dimensional linear-algebra cores of cohomological steps

These lemmas formalise the purely linear-algebra content of:

* the Kummer exact-sequence step: a class not in the image of
  `Pic/ℓ` has nonzero image in `Br[ℓ]`;
* the Leray decomposition step in Paper 1's Kummer lemma: if
  `H¹(X) ≅ H¹(C) ⊕ H⁰(C,V)` and `H⁰(C,V)` vanishes, then
  `H¹(X)` and `H¹(C)` have the same finite dimension.
-/
module

public import Mathlib

@[expose] public section

namespace FunctionFieldBSD

/-- Kummer linear algebra: if `f : V → W` is a linear map with kernel `A`,
then any class `c ∉ A` has nonzero image `f c ≠ 0`. -/
theorem kummer_nonzero_image {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (A : Submodule K V) (hker : LinearMap.ker f = A)
    {c : V} (hc : c ∉ A) : f c ≠ 0 := by
  intro h0
  apply hc
  rw [← hker]
  exact LinearMap.mem_ker.mpr h0

/-- Leray decomposition: if `V ≃ C × D` linearly and `D` is trivial,
then `finrank V = finrank C`. -/
theorem finrank_eq_of_equiv_prod_subsingleton {K V C D : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup D] [Module K D] [Subsingleton D]
    (e : V ≃ₗ[K] C × D) : Module.finrank K V = Module.finrank K C := by
  rw [e.finrank_eq, Module.finrank_prod]
  have hD : Module.finrank K D = 0 := Module.finrank_zero_of_subsingleton
  rw [hD, add_zero]

/-- Existence of a class outside a proper subspace, from strict dimension. -/
theorem exists_not_mem_of_finrank_lt {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Submodule K V) (h : Module.finrank K A < Module.finrank K V) :
    ∃ c : V, c ∉ A := by
  by_contra h'
  push_neg at h'
  have htop : A = ⊤ := by
    ext v
    exact ⟨fun _ => Submodule.mem_top, fun _ => h' v⟩
  rw [htop] at h
  simp at h

/-- Combined linear-algebra core of the Kummer step: a proper subspace gives
a class whose image under the Kummer map to `Br[ℓ]` is nonzero. -/
theorem kummer_linear_core {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (A : Submodule K V) (hker : LinearMap.ker f = A)
    (hlt : Module.finrank K A < Module.finrank K V) :
    ∃ c : V, c ∉ A ∧ f c ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_not_mem_of_finrank_lt A hlt
  exact ⟨c, hc, kummer_nonzero_image f A hker hc⟩

/-- A concrete abstract model of the Kummer linear-algebra data over `ℚ`. -/
structure KummerLinearModel where
  n : ℕ
  m : ℕ
  pic : Submodule ℚ (Fin n → ℚ)
  kummer : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ)
  hker : LinearMap.ker kummer = pic
  hlt : Module.finrank ℚ pic < Module.finrank ℚ (Fin n → ℚ)

/-- Every `KummerLinearModel` has a class with nonzero Kummer image. -/
theorem KummerLinearModel.exists_nonzero_class (k : KummerLinearModel) :
    ∃ c : Fin k.n → ℚ, k.kummer c ≠ 0 := by
  obtain ⟨c, _, hc⟩ := kummer_linear_core k.kummer k.pic k.hker k.hlt
  exact ⟨c, hc⟩

end FunctionFieldBSD
