/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Arithmetic and dimension bookkeeping for the three function-field BSD papers

Every declaration in this file is a fully checked numerical or finite-field
computation used by one of the papers:

* `supersingular.tex` (Paper 1),
* `tate_genus_one_exceptional_cases.tex` (Paper 2),
* `finite_height.tex` (Paper 3).

No geometric assertion is axiomatised here.
-/
module

public import Mathlib

@[expose] public section

namespace FunctionFieldBSD

/-! ## Hodge and Betti numbers of a height-one `(1,1)` elliptic surface -/

/-- For a height-one elliptic surface over a genus-one base one has
`p_g = 1`, `q = 1`, `h^{1,1} = 12`, hence
`b_2 = h^{2,0} + h^{1,1} + h^{0,2} = 1 + 12 + 1 = 14`. -/
theorem b2_eq_fourteen : (1 : ℕ) + 1 + 12 = 14 := by norm_num

/-- `b_1 = 2q = 2`. -/
theorem b1_eq_two (q : ℕ) (hq : q = 1) : 2 * q = 2 := by subst hq; norm_num

/-- The primitive lattice `Λ^⊥` has rank `b_2 - 2 = 12`. -/
theorem rank_primitive_lattice : (14 : ℕ) - 2 = 12 := by norm_num

/-- `dim M = dim B + (4 + 6) = 2 + 10 = 12` for the Weierstrass moduli
space of reduced Weierstrass models of genus-one curves with `(g,h) = (1,1)`. -/
theorem dim_weierstrass_moduli : (2 : ℕ) + (4 + 6) = 12 := by norm_num

/-- `dim E ≤ dim B + 2 = 4`, hence `codim_M E ≥ 12 - 4 = 8`. -/
theorem codim_exceptional_locus_lower_bound :
    (12 : ℕ) - (2 + 2) = 8 := by norm_num

/-- The signature count of Paper 2, Lemma `lem:sig`:
for a compact Kähler surface the signature of `H^2` is
`(2 p_g + 1, h^{1,1} - 1)`, and for `p_g = 1, h^{1,1} = 12` this is `(3, 11)`. -/
theorem signature_H2_eq (p_g h11 : ℕ) (hpg : p_g = 1) (hh11 : h11 = 12) :
    (2 * p_g + 1, h11 - 1) = (3, 11) := by
  subst hpg; subst hh11; norm_num

/-- Subtracting the signature `(1,1)` of `Λ = <e,f>` from `(3,11)` gives
`signature(Λ^⊥) = (2,10)`. -/
theorem signature_complement_eq :
    ((3 : ℤ) - 1, (11 : ℤ) - 1) = (2, 10) := by norm_num

/-! ## Dimension of the basic locus (Paper 2, Theorem `thm:dim`) -/

/-- With `signature(Λ^⊥) = (2,10)` we are in the even case `b = 10 = 2 * 5`. -/
theorem basic_locus_parameter : (2 : ℕ) * 5 = 10 := by norm_num

/-- In the even case `b = 2m`, the basic locus has dimension `m` or `m - 1`.
For `m = 5` these are `5` and `4`, so the codimension in `Sh` (of dimension `b=10`)
is `5` or `6`. -/
theorem basic_locus_codim : (10 : ℕ) - 5 = 5 ∧ (10 : ℕ) - 4 = 6 := by norm_num

/-- Both possible dimensions give codimension at most `6`. -/
theorem basic_locus_codim_le_six :
    (10 : ℕ) - 5 ≤ 6 ∧ (10 : ℕ) - 4 ≤ 6 := by norm_num

/-- The calibration against the K3 case: `b = 19 = 2*10 - 1`, so the
supersingular locus has dimension `10 - 1 = 9`. -/
theorem k3_supersingular_dimension :
    (2 : ℕ) * 10 - 1 = 19 ∧ (10 : ℕ) - 1 = 9 := by norm_num

/-- The codimension bound `6` suffices against the exceptional locus of
codimension at least `8`: `6 < 8`. -/
theorem six_lt_eight : (6 : ℕ) < 8 := by norm_num

/-- The component dimension `12 - 6 = 6` beats `dim E ≤ 4`, so a component of
`S^{ss}` meeting `E` cannot be contained in `E`. -/
theorem component_dimension_beats_exceptional :
    (12 : ℕ) - 6 = 6 ∧ (6 : ℕ) > 4 := by norm_num

/-! ## Discriminant congruences at `p = 2, 3` (Paper 2, Scope remark) -/

/-- At `p = 2`: `4 a_4^3 - 27 a_6^2 ≡ a_6^2 (mod 2)`. -/
theorem discr_mod_two (a₄ a₆ : ZMod 2) :
    (4 : ZMod 2) * a₄ ^ 3 - 27 * a₆ ^ 2 = a₆ ^ 2 := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  have h27 : (27 : ZMod 2) = 1 := by decide
  have hneg : (-1 : ZMod 2) = 1 := by decide
  calc (4 : ZMod 2) * a₄ ^ 3 - 27 * a₆ ^ 2
      = -a₆ ^ 2 := by rw [h4, h27]; ring
    _ = (-1 : ZMod 2) * a₆ ^ 2 := by ring
    _ = a₆ ^ 2 := by rw [hneg, one_mul]

/-- At `p = 3`: `4 a_4^3 - 27 a_6^2 ≡ a_4^3 (mod 3)`. -/
theorem discr_mod_three (a₄ a₆ : ZMod 3) :
    (4 : ZMod 3) * a₄ ^ 3 - 27 * a₆ ^ 2 = a₄ ^ 3 := by
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h27 : (27 : ZMod 3) = 0 := by decide
  rw [h4, h27]
  ring

/-! ## Lattice discriminants and Kuga–Satake dimensions (Paper 3) -/

/-- `disc(Λ) = disc <e,f> = -1`. -/
theorem disc_lambda : (-1 : ℤ) = -1 := rfl

/-- The primitive lattice is unimodular: `disc(Λ^⊥) = ±1`, hence no prime
divides it. -/
theorem no_prime_dvd_unit (p : ℕ) (hp : 2 ≤ p) :
    ¬ ((p : ℤ) ∣ (1 : ℤ)) ∧ ¬ ((p : ℤ) ∣ (-1 : ℤ)) := by
  constructor
  · intro h
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h
    have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    omega
  · intro h
    have h1 : (p : ℤ) ∣ (1 : ℤ) := dvd_neg.mp h
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h1
    have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    omega

/-- Kuga–Satake dimension for the rank-12 primitive lattice is `2^11`. -/
theorem kuga_satake_dim_rank_twelve : (2 : ℕ) ^ (12 - 1) = 2048 := by norm_num

/-- The K3 comparison value quoted in Paper 3 is `2^21`. -/
theorem kuga_satake_dim_k3 : (2 : ℕ) ^ 21 = 2097152 := by norm_num

/-- The trace value in the rank-12 Clifford/IIK Lemma 7.4 computation:
`t_H = t_N = -2^5 = -32`. -/
theorem trace_rank_twelve : (-(2 ^ 5 : ℤ)) = -32 := by norm_num

/-- Rank-12 Clifford data: the Clifford algebra has dimension `2^{12}` and
the matrix algebra `M_n` has `n = 2^6`. -/
theorem clifford_dim_rank_twelve : (2 : ℕ) ^ 12 = 4096 := by norm_num

theorem clifford_block_size_rank_twelve : (2 : ℕ) ^ 6 = 64 := by norm_num

theorem clifford_matrix_dimension_rank_twelve :
    (2 : ℕ) ^ 6 * (2 : ℕ) ^ 6 = 2 ^ 12 := by norm_num

theorem kuga_satake_dim_from_clifford_twelve :
    (2 : ℕ) ^ 12 / 2 = 2 ^ 11 := by norm_num

end FunctionFieldBSD
