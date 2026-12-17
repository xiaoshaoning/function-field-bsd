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

end FunctionFieldBSD
