/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Period, index, and multisection degree

The final contradiction in Paper 1 (Theorem `thm:main`, proof):

* a homogeneous space of order `ℓ^ν` has period `ℓ^ν`;
* period divides index (gcd of degrees of zero-cycles);
* a multisection of degree `d` gives a zero-cycle of degree `d`, so index divides `d`;
* hence `ℓ^ν ∣ d`, so the degree of a multisection is unbounded, contradicting a
  uniform bound.

All divisibility and unboundedness statements are checked here.
-/
module

public import Mathlib

@[expose] public section

namespace FunctionFieldBSD

/-- Transitivity of divisibility, specialised to period, index, and
multisection degree. -/
theorem period_dvd_multisection_degree {period index d : ℕ}
    (h_period_index : period ∣ index) (h_index_degree : index ∣ d) :
    period ∣ d :=
  dvd_trans h_period_index h_index_degree

/-- If the period is `ℓ^ν` and the index divides the multisection degree `d`,
then `ℓ^ν` divides `d`. -/
theorem pow_period_dvd_degree {ℓ ν index d : ℕ}
    (h_period_index : ℓ ^ ν ∣ index) (h_index_degree : index ∣ d) :
    ℓ ^ ν ∣ d :=
  dvd_trans h_period_index h_index_degree

/-- For `ℓ ≥ 2`, powers of `ℓ` dominate every natural number:
`n + 1 ≤ ℓ^n`. -/
theorem le_pow_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) : n + 1 ≤ ℓ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc n + 2 ≤ 2 * (n + 1) := by omega
        _ ≤ ℓ * (n + 1) := Nat.mul_le_mul_right _ hℓ
        _ ≤ ℓ * ℓ ^ n := Nat.mul_le_mul_left _ ih
        _ = ℓ ^ (n + 1) := by ring

/-- There are arbitrarily large powers of any integer `ℓ ≥ 2`. -/
theorem exists_pow_gt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (D : ℕ) : ∃ ν : ℕ, D < ℓ ^ ν := by
  refine ⟨D, ?_⟩
  have h := le_pow_of_two_le hℓ D
  omega

/-- There is no uniform bound on the degrees of multisections of torsors of
arbitrarily high order: if for every `ν` there is a multisection of degree
`d_ν` with `ℓ^ν ∣ d_ν` and `d_ν < N`, we get a contradiction. -/
theorem no_uniform_multisection_bound {ℓ N : ℕ} (hℓ : 2 ≤ ℓ)
    (hcons : ∀ ν : ℕ, ∃ d : ℕ, 0 < d ∧ d < N ∧ ℓ ^ ν ∣ d) : False := by
  obtain ⟨ν, hν⟩ := exists_pow_gt hℓ N
  obtain ⟨d, hdpos, hdN, hdvd⟩ := hcons ν
  have hle : ℓ ^ ν ≤ d := Nat.le_of_dvd hdpos hdvd
  omega

end FunctionFieldBSD
