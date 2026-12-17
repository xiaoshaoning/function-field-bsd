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
public import FunctionFieldBSD.Cohomology

@[expose] public section

namespace FunctionFieldBSD.ConditionalOnOutside

/-! ## Paper 1 -/

/-- Abstract one-dimensional formal group, carrying only its height. -/
structure AbstractFormalGroup where
  height : ENat

/-- Underlying data for Paper 1's conditional proof. -/
structure Paper1Data (Surface : Type*) where
  formalGroup : Surface → AbstractFormalGroup
  b2 : Surface → ℕ
  rho : Surface → ℕ
  Tate : Surface → Prop
  BSD : Surface → Prop
  InFamily : Surface → Prop
  jacobian : Surface → Surface
  BrauerTorsion : Surface → ℕ → Prop
  period : Surface → ℕ
  index : Surface → ℕ
  multisectionDegree : Surface → ℕ

/-- Height of the formal Brauer group. -/
def Paper1Data.formalHeight (D : Paper1Data Surface) (X : Surface) : ENat :=
  (D.formalGroup X).height

/-- A surface is supersingular when the formal Brauer group has infinite height. -/
def Paper1Data.Supersingular (D : Paper1Data Surface) (X : Surface) : Prop :=
  D.formalHeight X = ⊤

/-- Paper 1 hypotheses that are standard or follow from cited outside papers. -/
structure Paper1Outside (Surface : Type*) (D : Paper1Data Surface) where
  h_rho_le_b2 : ∀ X : Surface, D.rho X ≤ D.b2 X
  h_tate_of_max : ∀ X : Surface, D.rho X = D.b2 X → D.Tate X
  h_kato_trihan : ∀ X : Surface, D.Tate X → D.BSD X
  h_artin_construct : ∀ (X : Surface) (ℓ : ℕ), D.Supersingular X → 2 ≤ ℓ →
    D.BrauerTorsion X ℓ → ∀ ν : ℕ, ∃ Y : Surface,
      D.InFamily Y ∧ D.jacobian Y = D.jacobian X ∧ D.period Y = ℓ ^ ν
  h_per_surface_bound : ∀ Y : Surface, D.InFamily Y → D.Supersingular Y →
    ∃ N_Y : ℕ, 0 < D.multisectionDegree Y ∧ D.multisectionDegree Y < N_Y
  familySize : ℕ
  familySurj : Fin familySize → Surface
  h_family_surj : ∀ Y : Surface, D.InFamily Y → D.Supersingular Y →
    ∃ i : Fin familySize, familySurj i = Y
  h_period_dvd_index : ∀ Y : Surface, D.period Y ∣ D.index Y
  h_index_dvd_degree : ∀ Y : Surface, D.index Y ∣ D.multisectionDegree Y

/-- Paper 1 paper-local geometric hypotheses not yet formalised in Mathlib.
The supersingularity/Jacobian statement is reduced to equality of formal
Brauer heights (`h_jacobian_height`), matching the content of `lem:jacobian`. -/
structure Paper1Local (Surface : Type*) (D : Paper1Data Surface) where
  h_kummer_ℓ : ∀ X : Surface, D.rho X < D.b2 X →
    ∃ (ℓ : ℕ) (k : KummerLinearModel), 2 ≤ ℓ
  h_kummer_br : ∀ (X : Surface) (ℓ : ℕ) (k : KummerLinearModel),
    (∃ c : Fin k.n → ℚ, k.kummer c ≠ 0) → D.BrauerTorsion X ℓ
  h_jacobian_group : ∀ X : Surface,
    D.formalGroup (D.jacobian X) = D.formalGroup X

/-- The uniform bounded-multisection statement is derived from the per-surface
bound and the finite parametrization of the family. -/
theorem paper1_uniform_bound_of_finite_family {Surface : Type*}
    (D : Paper1Data Surface) (O : Paper1Outside Surface D) :
    ∃ N : ℕ, ∀ Y : Surface, D.InFamily Y → D.Supersingular Y →
      0 < D.multisectionDegree Y ∧ D.multisectionDegree Y < N := by
  classical
  let N_of : Surface → ℕ := fun Y =>
    if h : D.InFamily Y ∧ D.Supersingular Y then
      Classical.choose (O.h_per_surface_bound Y h.1 h.2)
    else 0
  have hN_of_eq : ∀ Y (hYin : D.InFamily Y) (hYsup : D.Supersingular Y),
      N_of Y = Classical.choose (O.h_per_surface_bound Y hYin hYsup) := by
    intro Y hYin hYsup
    simp only [N_of]
    rw [dif_pos (show D.InFamily Y ∧ D.Supersingular Y from ⟨hYin, hYsup⟩)]
  have hN_of_pos : ∀ Y, D.InFamily Y → D.Supersingular Y →
      0 < D.multisectionDegree Y := by
    intro Y hYin hYsup
    exact (Classical.choose_spec (O.h_per_surface_bound Y hYin hYsup)).1
  have hN_of_lt : ∀ Y, D.InFamily Y → D.Supersingular Y →
      D.multisectionDegree Y < N_of Y := by
    intro Y hYin hYsup
    rw [hN_of_eq Y hYin hYsup]
    exact (Classical.choose_spec (O.h_per_surface_bound Y hYin hYsup)).2
  let b : Fin O.familySize → ℕ := fun i => N_of (O.familySurj i)
  refine ⟨Finset.univ.sup b + 1, ?_⟩
  intro Y hYin hYsup
  obtain ⟨i, hi⟩ := O.h_family_surj Y hYin hYsup
  constructor
  · exact hN_of_pos Y hYin hYsup
  · have hlt : D.multisectionDegree Y < b i := by
      rw [← hi]
      exact hN_of_lt (O.familySurj i) (by simpa [hi] using hYin) (by simpa [hi] using hYsup)
    have hle : b i ≤ Finset.univ.sup b :=
      Finset.le_sup (f := b) (Finset.mem_univ i)
    omega

/-- The Kummer step follows from the standard linear-algebra model and the
zero-implication to `Br(X)[ℓ]`. -/
theorem paper1_kummer_of_standard {Surface : Type*}
    (D : Paper1Data Surface) (L : Paper1Local Surface D) :
    ∀ X : Surface, D.rho X < D.b2 X →
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ D.BrauerTorsion X ℓ := by
  intro X hlt
  obtain ⟨ℓ, k, hℓ⟩ := L.h_kummer_ℓ X hlt
  exact ⟨ℓ, hℓ, L.h_kummer_br X ℓ k k.exists_nonzero_class⟩

/-- Passing to the Jacobian minimal model preserves the formal Brauer height. -/
theorem paper1_jacobian_height {Surface : Type*}
    (D : Paper1Data Surface) (L : Paper1Local Surface D) :
    ∀ X : Surface, D.formalHeight (D.jacobian X) = D.formalHeight X := by
  intro X
  unfold Paper1Data.formalHeight
  rw [L.h_jacobian_group X]

/-- Supersingularity is invariant under the Jacobian minimal model, derived
from equality of formal Brauer heights. -/
theorem paper1_supersingular_jacobian_of_height {Surface : Type*}
    (D : Paper1Data Surface) (L : Paper1Local Surface D) :
    ∀ X : Surface, D.Supersingular X ↔ D.Supersingular (D.jacobian X) := by
  intro X
  unfold Paper1Data.Supersingular
  rw [paper1_jacobian_height D L X]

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
  TorsorInFamily := fun Y X => D.jacobian Y = D.jacobian X
  BrauerTorsion := D.BrauerTorsion
  period := D.period
  index := D.index
  multisectionDegree := D.multisectionDegree
  h_rho_le_b2 := O.h_rho_le_b2
  h_tate_of_max := O.h_tate_of_max
  h_kato_trihan := O.h_kato_trihan
  h_supersingular_jacobian := paper1_supersingular_jacobian_of_height D L
  h_torsor_jacobian := fun _ _ h => h
  h_kummer := paper1_kummer_of_standard D L
  h_artin_construct := O.h_artin_construct
  h_uniform_bound := paper1_uniform_bound_of_finite_family D O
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
  /-- Equidimensionality (Assumption `assump:equidim`): every component of
  `S` has the same codimension as `S` itself. -/
  h_equidim : ∀ C : Set Moduli, D.IsComponent C → C ⊆ D.S →
    12 - D.dim C ≤ 12 - D.dim D.S

/-- The codimension transfer (`prop:codim`) follows from the fibre-dimension
data in `Paper2Local`. -/
theorem paper2_codim_transfer_of_fiber {Moduli : Type*} (D : Paper2Data Moduli)
    (L : Paper2Local Moduli D) :
    12 - D.dim D.S ≤ D.dimSh - D.basicDim := by
  have h1 := L.h_dimM
  have h2 := L.h_preimage_dim
  omega

/-- Equidimensionality together with the codimension bound implies that every
component of `S` has dimension at least `6`. -/
theorem paper2_component_dim_of_equidim {Moduli : Type*} (D : Paper2Data Moduli)
    (O : Paper2Outside Moduli D) (L : Paper2Local Moduli D) :
    ∀ C : Set Moduli, D.IsComponent C → C ⊆ D.S → 6 ≤ D.dim C := by
  intro C hC hCS
  have hcodS : 12 - D.dim D.S ≤ 6 :=
    FunctionFieldBSD.ConditionalSkeleton.paper2_codim_bound (D.dim D.S) D.basicDim D.dimSh O.h_dimSh O.h_basicDim
      (paper2_codim_transfer_of_fiber D L)
  have hcodC : 12 - D.dim C ≤ 12 - D.dim D.S := L.h_equidim C hC hCS
  have hle : 12 - D.dim C ≤ 6 := le_trans hcodC hcodS
  by_contra hC6
  have hClt : D.dim C < 6 := by omega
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
  h_purity := paper2_component_dim_of_equidim D O L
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
