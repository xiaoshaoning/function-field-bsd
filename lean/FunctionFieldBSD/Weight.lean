/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Weight and linear-algebra steps

Two elementary pieces used in the papers:

* Paper 1, Lemma `lem:kummer`: the weight-one sheaf `R¹π_*Q_ℓ` has no nonzero
  global sections because a trivial weight-zero subrepresentation cannot be
  pure of weight one (checked as a scalar Frobenius-eigenvalue statement);
* Paper 1, Theorem `thm:main`: if the Picard number equals `b₂`, then the
  Neron–Severi space exhausts `H²` (finite-dimensional linear algebra).
-/
module

public import Mathlib

@[expose] public section

namespace FunctionFieldBSD

/-- A Frobenius eigenvalue of weight `1` over `F_q` satisfies `|λ|² = q`.
If the corresponding representation is trivial, then `λ = 1`, giving
`q = 1`. For a curve over a finite field `q > 1`, so this is impossible. -/
theorem weight_one_cannot_be_trivial {q : ℝ} (hq : 1 < q) (lam : ℂ)
    (hpure : lam.re ^ 2 + lam.im ^ 2 = q) (htriv : lam = 1) : False := by
  subst htriv
  norm_num at hpure
  linarith

/-- If a subspace `W` of a finite-dimensional `K`-vector space `V` has the same
finite dimension as `V`, then `W = V`. Applied to `NS ⊗ Q_ℓ ⊆ H²`: the
condition `ρ = b₂` forces the algebraic classes to span all of `H²`. -/
theorem eq_top_of_finrank_eq_of_submodule {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {W : Submodule K V} (h : Module.finrank K W = Module.finrank K V) :
    W = ⊤ :=
  Submodule.eq_top_of_finrank_eq h

/-- Contrapositive form: if `W` is a proper subspace of a finite-dimensional
space `V`, then its dimension is strictly smaller than `dim V`. -/
theorem finrank_lt_of_ne_top {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {W : Submodule K V} (h : W ≠ ⊤) : Module.finrank K W < Module.finrank K V := by
  have hle : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
  have hne : Module.finrank K W ≠ Module.finrank K V := by
    intro heq
    exact h (Submodule.eq_top_of_finrank_eq heq)
  omega

end FunctionFieldBSD
