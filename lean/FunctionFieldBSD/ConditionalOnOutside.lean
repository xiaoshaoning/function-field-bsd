/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Explicit outside-paper vs paper-local hypotheses

This file splits the conditional setups of Papers 1 and 2 into:

* `Outside` structures: hypotheses that are either standard facts or direct
  consequences of cited outside papers (Kato--Trihan, Artin/ASD/Borel,
  Guo--Yang, NVW/Ogus/PRJ, Morrow);
* `Local` structures: the remaining paper-local geometric hypotheses that are
  not yet formalised in Mathlib (e.g. Paper 1's Kummer/Jacobian/torsor steps
  and Paper 2's codimension transfer and equidimensionality assumption).

The theorems at the bottom state exactly what follows from
`Outside + Local`, making the remaining gap to “outside papers only”
machine-visible.  See `VERIFICATION.md` for the field-by-field provenance.
-/
module

public import FunctionFieldBSD.ConditionalSkeleton

@[expose] public section

namespace FunctionFieldBSD.ConditionalOnOutside

/-! ## Paper 1 -/

/-- Underlying data for Paper 1's conditional proof. -/
structure Paper1Data (Surface : Type*) where
  Supersingular : Surface → Prop
  b2 : Surface → ℕ
  rho : Surface → ℕ
  Tate : Surface → Prop
  BSD : Surface → Prop
  InFamily : Surface → Prop
  jacobian : Surface → Surface
  TorsorInFamily : Surface → Surface → Prop
  BrauerTorsion : Surface → ℕ → Prop
  period : Surface → ℕ
  index : Surface → ℕ
  multisectionDegree : Surface → ℕ

/-- Paper 1 hypotheses that are standard or follow from cited outside papers. -/
structure Paper1Outside (Surface : Type*) (D : Paper1Data Surface) where
  h_rho_le_b2 : ∀ X : Surface, D.rho X ≤ D.b2 X
  h_tate_of_max : ∀ X : Surface, D.rho X = D.b2 X → D.Tate X
  h_kato_trihan : ∀ X : Surface, D.Tate X → D.BSD X
  h_artin_construct : ∀ (X : Surface) (ℓ : ℕ), D.Supersingular X → 2 ≤ ℓ →
    D.BrauerTorsion X ℓ → ∀ ν : ℕ, ∃ Y : Surface,
      D.InFamily Y ∧ D.TorsorInFamily Y X ∧ D.period Y = ℓ ^ ν
  h_uniform_bound : ∃ N : ℕ, ∀ Y : Surface, D.InFamily Y → D.Supersingular Y →
    0 < D.multisectionDegree Y ∧ D.multisectionDegree Y < N
  h_period_dvd_index : ∀ Y : Surface, D.period Y ∣ D.index Y
  h_index_dvd_degree : ∀ Y : Surface, D.index Y ∣ D.multisectionDegree Y

/-- Paper 1 paper-local geometric hypotheses not yet formalised in Mathlib.
The supersingularity/Jacobian statement is reduced to equality of formal
Brauer heights (`h_jacobian_height`), matching the content of `lem:jacobian`. -/
structure Paper1Local (Surface : Type*) (D : Paper1Data Surface) where
  /-- Height of the formal Brauer group (∞ is `⊤`). -/
  formalHeight : Surface → ENat
  h_supersingular_iff : ∀ X : Surface,
    D.Supersingular X ↔ formalHeight X = ⊤
  h_kummer : ∀ X : Surface, D.rho X < D.b2 X →
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ D.BrauerTorsion X ℓ
  h_jacobian_height : ∀ X : Surface,
    formalHeight (D.jacobian X) = formalHeight X
  h_torsor_jacobian : ∀ X Y : Surface, D.TorsorInFamily Y X →
    D.jacobian Y = D.jacobian X

/-- Supersingularity is invariant under the Jacobian minimal model, derived
from equality of formal Brauer heights. -/
theorem paper1_supersingular_jacobian_of_height {Surface : Type*}
    (D : Paper1Data Surface) (L : Paper1Local Surface D) :
    ∀ X : Surface, D.Supersingular X ↔ D.Supersingular (D.jacobian X) := by
  intro X
  rw [L.h_supersingular_iff X, L.h_supersingular_iff (D.jacobian X),
    L.h_jacobian_height X]

/-- Assemble the full `Paper1Setup` from its outside and local parts. -/
def paper1SetupOf {Surface : Type*} (D : Paper1Data Surface)
    (O : Paper1Outside Surface D) (L : Paper1Local Surface D) :
    FunctionFieldBSD.ConditionalSkeleton.Paper1Setup Surface where
  Supersingular := D.Supersingular
  b2 := D.b2
  rho := D.rho
  Tate := D.Tate
  BSD := D.BSD
  InFamily := D.InFamily
  jacobian := D.jacobian
  TorsorInFamily := D.TorsorInFamily
  BrauerTorsion := D.BrauerTorsion
  period := D.period
  index := D.index
  multisectionDegree := D.multisectionDegree
  h_rho_le_b2 := O.h_rho_le_b2
  h_tate_of_max := O.h_tate_of_max
  h_kato_trihan := O.h_kato_trihan
  h_supersingular_jacobian := paper1_supersingular_jacobian_of_height D L
  h_torsor_jacobian := L.h_torsor_jacobian
  h_kummer := L.h_kummer
  h_artin_construct := O.h_artin_construct
  h_uniform_bound := O.h_uniform_bound
  h_period_dvd_index := O.h_period_dvd_index
  h_index_dvd_degree := O.h_index_dvd_degree

/-- Paper 1 main theorem from `Outside + Local`. -/
theorem paper1_main_outside_local {Surface : Type*} (D : Paper1Data Surface)
    (O : Paper1Outside Surface D) (L : Paper1Local Surface D)
    (X : Surface) (hX : D.Supersingular X) : D.Tate X :=
  FunctionFieldBSD.ConditionalSkeleton.paper1_main (paper1SetupOf D O L) X hX

/-- Paper 1 BSD corollary from `Outside + Local`. -/
theorem paper1_bsd_outside_local {Surface : Type*} (D : Paper1Data Surface)
    (O : Paper1Outside Surface D) (L : Paper1Local Surface D)
    (X : Surface) (hX : D.Supersingular X) : D.BSD X :=
  O.h_kato_trihan X (paper1_main_outside_local D O L X hX)

/-! ## Paper 2 -/

/-- Underlying data for Paper 2's conditional proof. -/
structure Paper2Data (Moduli : Type*) where
  S : Set Moduli
  E : Set Moduli
  dim : Set Moduli → ℕ
  dimSh : ℕ
  basicDim : ℕ
  s0 : Moduli
  Tate : Moduli → Prop
  IsComponent : Set Moduli → Prop

/-- Paper 2 hypotheses coming from standard facts or cited outside papers. -/
structure Paper2Outside (Moduli : Type*) (D : Paper2Data Moduli) where
  h_dimSh : D.dimSh = 10
  h_basicDim : D.basicDim = 5 ∨ D.basicDim = 4
  h_dim_mono : ∀ A B : Set Moduli, A ⊆ B → D.dim A ≤ D.dim B
  h_s0S : D.s0 ∈ D.S
  h_s0E : D.s0 ∈ D.E
  h_dimE_le : D.dim D.E ≤ 4
  h_through : ∃ C : Set Moduli, D.IsComponent C ∧ D.s0 ∈ C ∧ C ⊆ D.S
  h_tate_complement : ∀ s : Moduli, s ∈ D.S → s ∉ D.E → D.Tate s
  h_deform : ∀ s0 s1 : Moduli, s0 ∈ D.S → s0 ∈ D.E → s1 ∈ D.S → s1 ∉ D.E →
    (∃ C : Set Moduli, D.IsComponent C ∧ s0 ∈ C ∧ s1 ∈ C) →
    D.Tate s1 → D.Tate s0

/-- Paper 2 paper-local hypotheses, reduced to the geometric fibre-dimension
data: `fibreDim` is the generic fibre dimension of the period morphism, `12 =
dimSh + fibreDim`, and the preimage has dimension at least `basicDim +
fibreDim`. -/
structure Paper2Local (Moduli : Type*) (D : Paper2Data Moduli) where
  fibreDim : ℕ
  h_dimM : 12 = D.dimSh + fibreDim
  h_preimage_dim : D.basicDim + fibreDim ≤ D.dim D.S
  h_purity : ∀ C : Set Moduli, D.IsComponent C → C ⊆ D.S → 6 ≤ D.dim C

/-- The codimension transfer (`prop:codim`) follows from the fibre-dimension
data in `Paper2Local`. -/
theorem paper2_codim_transfer_of_fiber {Moduli : Type*} (D : Paper2Data Moduli)
    (L : Paper2Local Moduli D) :
    12 - D.dim D.S ≤ D.dimSh - D.basicDim := by
  have h1 := L.h_dimM
  have h2 := L.h_preimage_dim
  omega

/-- Assemble the full `Paper2Setup` from its outside and local parts. -/
def paper2SetupOf {Moduli : Type*} (D : Paper2Data Moduli)
    (O : Paper2Outside Moduli D) (L : Paper2Local Moduli D) :
    FunctionFieldBSD.ConditionalSkeleton.Paper2Setup Moduli where
  S := D.S
  E := D.E
  dim := D.dim
  dimSh := D.dimSh
  basicDim := D.basicDim
  h_dimSh := O.h_dimSh
  h_basicDim := O.h_basicDim
  h_codim_transfer := paper2_codim_transfer_of_fiber D L
  s0 := D.s0
  Tate := D.Tate
  h_dim_mono := O.h_dim_mono
  h_s0S := O.h_s0S
  h_s0E := O.h_s0E
  h_dimE_le := O.h_dimE_le
  IsComponent := D.IsComponent
  h_purity := L.h_purity
  h_through := O.h_through
  h_tate_complement := O.h_tate_complement
  h_deform := O.h_deform

/-- Paper 2 codimension bound from `Outside + Local`. -/
theorem paper2_codim_M_outside_local {Moduli : Type*} (D : Paper2Data Moduli)
    (O : Paper2Outside Moduli D) (L : Paper2Local Moduli D) :
    12 - D.dim D.S ≤ 6 :=
  FunctionFieldBSD.ConditionalSkeleton.paper2_codim_M (paper2SetupOf D O L)

/-- Paper 2 main theorem from `Outside + Local`. -/
theorem paper2_main_outside_local {Moduli : Type*} (D : Paper2Data Moduli)
    (O : Paper2Outside Moduli D) (L : Paper2Local Moduli D) : D.Tate D.s0 :=
  FunctionFieldBSD.ConditionalSkeleton.paper2_main (paper2SetupOf D O L)

end FunctionFieldBSD.ConditionalOnOutside
