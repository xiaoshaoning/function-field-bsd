/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Conditional proof skeletons for the three papers

This file formalises the **internal logical structure** of the main proofs of
Papers 1--3, with every external mathematical input recorded as an explicit
field of a `Setup` structure (never as a Lean `axiom`).

This is deliberately *not* a formalisation of algebraic geometry: the
geometric objects are represented by abstract types and predicates.  Its
purpose is to check that, once the cited external results are accepted, the
deductions in the papers are logically valid, and to make every hypothesis
(and every unused hypothesis) visible.

See `AUDIT.md` for the citation-level audit and the gaps this skeleton
exposes.
-/
module

public import FunctionFieldBSD.PaperStatements

@[expose] public section

namespace FunctionFieldBSD.ConditionalSkeleton

/-! ## Paper 1: `supersingular.tex` -/

/-- Explicit hypotheses for the proof by contradiction in Paper 1.

In the corrected text, Artin's construction (Proposition `prop:construct`)
requires the surface to be supersingular (`h = ∞`); the corresponding field
`h_construct` therefore takes `Supersingular X` as an explicit hypothesis.
See `AUDIT.md` for the original gap and its repair. -/
structure Paper1Setup (Surface : Type*) where
  Supersingular : Surface → Prop
  b2 : Surface → ℕ
  rho : Surface → ℕ
  Tate : Surface → Prop
  BSD : Surface → Prop
  /-- Membership in the limited family of surfaces produced by Artin's
  construction. -/
  InFamily : Surface → Prop
  /-- Minimal model of the Jacobian fibration of a surface. -/
  jacobian : Surface → Surface
  /-- `Y` is a torsor (homogeneous space) in the Jacobian fibration of `X`. -/
  TorsorInFamily : Surface → Surface → Prop
  period : Surface → ℕ
  index : Surface → ℕ
  multisectionDegree : Surface → ℕ
  /-- `Br(X)` has nonzero `ℓ`-torsion (the output of the Kummer step). -/
  BrauerTorsion : Surface → ℕ → Prop
  /-- `ρ ≤ b₂` always. -/
  h_rho_le_b2 : ∀ X : Surface, rho X ≤ b2 X
  /-- `ρ = b₂` implies the Tate conjecture for divisors (Galois descent). -/
  h_tate_of_max : ∀ X : Surface, rho X = b2 X → Tate X
  /-- Kato--Trihan: Tate for divisors implies BSD over the function field. -/
  h_kato_trihan : ∀ X : Surface, Tate X → BSD X
  /-- Artin Lemma 1.8 (`lem:jacobian`): passing to the minimal model of the
  Jacobian fibration preserves supersingularity (equivalently, the formal
  Brauer group). -/
  h_supersingular_jacobian : ∀ X : Surface,
    Supersingular X ↔ Supersingular (jacobian X)
  /-- Torsors in the Jacobian fibration have the same Jacobian fibration. -/
  h_torsor_jacobian : ∀ X Y : Surface, TorsorInFamily Y X →
    jacobian Y = jacobian X
  /-- Kummer step (`lem:kummer`): a non-maximal Picard number produces
  nonzero `ℓ`-torsion in `Br(X)` for some prime `ℓ ≥ 2`. -/
  h_kummer : ∀ X : Surface, rho X < b2 X →
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ BrauerTorsion X ℓ
  /-- Artin's construction (Proposition `prop:construct`): for a
  supersingular surface with `ℓ`-torsion in `Br`, there are homogeneous
  spaces of every order `ℓ^ν`, all lying in a limited family. -/
  h_artin_construct : ∀ (X : Surface) (ℓ : ℕ), Supersingular X → 2 ≤ ℓ →
    BrauerTorsion X ℓ → ∀ ν : ℕ, ∃ Y : Surface,
      InFamily Y ∧ TorsorInFamily Y X ∧ period Y = ℓ ^ ν
  /-- Uniform bound on multisection degrees in the limited family of
  supersingular surfaces (Lemma `lem:multi` + `lem:closed`). -/
  h_uniform_bound : ∃ N : ℕ, ∀ Y : Surface, InFamily Y → Supersingular Y →
    0 < multisectionDegree Y ∧ multisectionDegree Y < N
  /-- Period divides the index of an elliptic torsor. -/
  h_period_dvd_index : ∀ Y : Surface, period Y ∣ index Y
  /-- A multisection of degree `d` gives a zero-cycle of degree `d`, so the
  index divides `d`. -/
  h_index_dvd_degree : ∀ Y : Surface, index Y ∣ multisectionDegree Y

/-- Paper 1, derivation of supersingularity of all torsors from
`lem:jacobian` (Artin Lemma 1.8). -/
theorem paper1_torsor_supersingular {Surface : Type*} (S : Paper1Setup Surface)
    {X Y : Surface} (hX : S.Supersingular X) (hT : S.TorsorInFamily Y X) :
    S.Supersingular Y := by
  have hA : S.Supersingular (S.jacobian X) :=
    (S.h_supersingular_jacobian X).mp hX
  have hJac : S.jacobian Y = S.jacobian X := S.h_torsor_jacobian X Y hT
  exact (S.h_supersingular_jacobian Y).mpr (hJac ▸ hA)

theorem paper1_main {Surface : Type*} (S : Paper1Setup Surface)
    (X : Surface) (hX : S.Supersingular X) : S.Tate X := by
  by_contra hT
  have hne : S.rho X ≠ S.b2 X := fun h => hT (S.h_tate_of_max X h)
  have hlt : S.rho X < S.b2 X := lt_of_le_of_ne (S.h_rho_le_b2 X) hne
  obtain ⟨ℓ, hℓ, hbr⟩ := S.h_kummer X hlt
  have hfam := S.h_artin_construct X ℓ hX hℓ hbr
  obtain ⟨N, hN⟩ := S.h_uniform_bound
  obtain ⟨ν, hν⟩ := exists_pow_gt hℓ N
  obtain ⟨Y, hYfam, hYtorsor, hYperiod⟩ := hfam ν
  have hYsup : S.Supersingular Y :=
    paper1_torsor_supersingular S hX hYtorsor
  obtain ⟨hdpos, hdlt⟩ := hN Y hYfam hYsup
  have hdvd : S.period Y ∣ S.multisectionDegree Y :=
    period_dvd_multisection_degree (S.h_period_dvd_index Y) (S.h_index_dvd_degree Y)
  have hle : S.period Y ≤ S.multisectionDegree Y := Nat.le_of_dvd hdpos hdvd
  rw [hYperiod] at hle
  omega

/-- Paper 1 Corollary `cor:bsd`, conditional on the setup. -/
theorem paper1_bsd {Surface : Type*} (S : Paper1Setup Surface)
    (X : Surface) (hX : S.Supersingular X) : S.BSD X :=
  S.h_kato_trihan X (paper1_main S X hX)

/-! ## Paper 2: `tate_genus_one_exceptional_cases.tex` -/

/-- The arithmetic part of Proposition `prop:codim`: basic locus of dimension
`5` or `4` in a Shimura variety of dimension `10`, with the period morphism
cancelling the generic fiber dimension, gives `codim_M S^ss ≤ 6`. -/
theorem paper2_codim_bound (dimS dimBasic dimSh : ℕ)
    (h_dimSh : dimSh = 10)
    (h_basic : dimBasic = 5 ∨ dimBasic = 4)
    (h_le : 12 - dimS ≤ dimSh - dimBasic) :
    12 - dimS ≤ 6 := by
  rcases h_basic with h | h <;> omega

/-- Explicit hypotheses for the main deduction of Paper 2.

`C` is a component of the supersingular locus meeting the exceptional locus
`E` and containing the given point `s0`.  The hypothesis `h_purity` records
Assumption `assump:equidim` of the revised Paper 2: every irreducible
component of `S` has dimension at least `6`.  `h_through` supplies a
component through `s0`.  See `AUDIT.md`.

The `SameComponent` relation encodes "deform inside the same component of
`S^{ss}`". -/
structure Paper2Setup (Moduli : Type*) where
  S : Set Moduli
  E : Set Moduli
  dim : Set Moduli → ℕ
  dimSh : ℕ
  basicDim : ℕ
  h_dimSh : dimSh = 10
  h_basicDim : basicDim = 5 ∨ basicDim = 4
  /-- The extended period morphism cancels the generic fibre dimension, so
  `codim_M S ≤ dim Sh - dim basic` (Proposition `prop:codim`). -/
  h_codim_transfer : 12 - dim S ≤ dimSh - basicDim
  s0 : Moduli
  Tate : Moduli → Prop
  SameComponent : Moduli → Moduli → Prop
  h_dim_mono : ∀ A B : Set Moduli, A ⊆ B → dim A ≤ dim B
  h_s0S : s0 ∈ S
  h_s0E : s0 ∈ E
  h_dimE_le : dim E ≤ 4
  /-- Predicate for irreducible components of `S` (Assumption `assump:equidim`). -/
  IsComponent : Set Moduli → Prop
  /-- Purity/equidimensionality: every irreducible component of `S` has
  dimension at least 6 (from codim `S ≤ 6` and Assumption `assump:equidim`). -/
  h_purity : ∀ C : Set Moduli, IsComponent C → C ⊆ S → 6 ≤ dim C
  /-- There is a component of `S` through `s0`. -/
  h_through : ∃ C : Set Moduli, IsComponent C ∧ s0 ∈ C ∧ C ⊆ S
  /-- Elements of the same component are related by `SameComponent`. -/
  h_same_of_mem : ∀ (C : Set Moduli) (x y : Moduli),
    x ∈ C → y ∈ C → SameComponent x y
  /-- Every point of `S^{ss}` outside the exceptional locus satisfies Tate
  (Guo--Yang Thm. 4.2(iii) for separable/constant `j`, plus the isotrivial
  case). -/
  h_tate_complement : ∀ s : Moduli, s ∈ S → s ∉ E → Tate s
  /-- Morrow's deformation theorem (as used in GY Rmk. 4.35): Tate for a
  point `s1` in the same component of `S^{ss}` propagates to `s0`. -/
  h_deform : ∀ s0 s1 : Moduli, s0 ∈ S → s0 ∈ E → s1 ∈ S → s1 ∉ E →
    SameComponent s0 s1 → Tate s1 → Tate s0

/-- Paper 2, Proposition `prop:codim`: the codimension of `S` in the
`12`-dimensional moduli is at most `6`. -/
theorem paper2_codim_M {Moduli : Type*} (P : Paper2Setup Moduli) :
    12 - P.dim P.S ≤ 6 :=
  paper2_codim_bound (P.dim P.S) P.basicDim P.dimSh P.h_dimSh P.h_basicDim
    P.h_codim_transfer

/-- The dimension step of Theorem `thm:main2`: a component of `S^ss` through
`E` is not contained in `E`. -/
theorem paper2_exists_point_outside_exceptional {Moduli : Type*}
    (P : Paper2Setup Moduli) :
    ∃ C : Set Moduli, P.s0 ∈ C ∧ C ⊆ P.S ∧ 6 ≤ P.dim C ∧
      ∃ s : Moduli, s ∈ C ∧ s ∉ P.E := by
  obtain ⟨C, hCcomp, hs0C, hCS⟩ := P.h_through
  have hCdim : 6 ≤ P.dim C := P.h_purity C hCcomp hCS
  have hnot : ¬ C ⊆ P.E :=
    not_subset_of_dimension P.dim P.h_dim_mono hCdim P.h_dimE_le
  obtain ⟨s, hsC, hsE⟩ := Set.not_subset.mp hnot
  exact ⟨C, hs0C, hCS, hCdim, s, hsC, hsE⟩

/-- Paper 2 Theorem `thm:main2` for the point `s0`, conditional on
`Paper2Setup`. -/
theorem paper2_main {Moduli : Type*} (P : Paper2Setup Moduli) : P.Tate P.s0 := by
  obtain ⟨C, hs0C, hCS, _hCdim, s1, hs1C, hs1E⟩ :=
    paper2_exists_point_outside_exceptional P
  have hs1S : s1 ∈ P.S := hCS hs1C
  have hTate1 : P.Tate s1 := P.h_tate_complement s1 hs1S hs1E
  exact P.h_deform P.s0 s1 P.h_s0S P.h_s0E hs1S hs1E
    (P.h_same_of_mem C P.s0 s1 hs0C hs1C) hTate1

/-! ## Paper 3: `finite_height.tex` -/

/-- Explicit hypotheses for the proof of Theorem `thm:main` of Paper 3.

`Class` is the set of relevant cohomology classes; `UnitRoot` is the
unit-root part of `H²_crys(X/W)(1)`; `Hodge11` and `AlgebraicOnGeneric`
refer to the characteristic-zero CM lift; `AlgebraicOnX` is algebraicity on
the special fibre. -/
structure Paper3Setup (Surface Class : Type*) where
  FiniteHeight : Surface → Prop
  HasCMLift : Surface → Prop
  Tate : Surface → Prop
  BSD : Surface → Prop
  UnitRoot : Class → Prop
  Hodge11 : Class → Prop
  AlgebraicOnGeneric : Class → Prop
  AlgebraicOnX : Surface → Class → Prop
  /-- Proposition `prop:port`: every finite-height surface has a CM lift. -/
  h_port_IIK : ∀ X : Surface, FiniteHeight X → HasCMLift X
  /-- Tate for divisors is equivalent to algebraicity of the unit-root
  Frobenius eigenspace. -/
  h_tate_iff : ∀ X : Surface,
    Tate X ↔ ∀ c : Class, UnitRoot c → AlgebraicOnX X c
  /-- Mazur--Ogus (CM case), Lemma `lem:unit`: the unit-root classes on a CM
  lift are Hodge classes of type `(1,1)`. -/
  h_mazur_ogus : ∀ X : Surface, HasCMLift X →
    ∀ c : Class, UnitRoot c → Hodge11 c
  /-- Lefschetz `(1,1)` on the characteristic-zero lift. -/
  h_lefschetz : ∀ X : Surface, HasCMLift X →
    ∀ c : Class, Hodge11 c → AlgebraicOnGeneric c
  /-- Specialisation of divisors from the lift to `X`, compatible with cycle
  classes. -/
  h_specialization : ∀ X : Surface, HasCMLift X →
    ∀ c : Class, AlgebraicOnGeneric c → AlgebraicOnX X c
  /-- Kato--Trihan: Tate for divisors implies BSD over the function field. -/
  h_kato_trihan : ∀ X : Surface, Tate X → BSD X

/-- Paper 3, proof of Lemma `lem:unit` + Lefschetz `(1,1)` + specialisation:
under a CM lift every unit-root class is algebraic on `X`. -/
theorem paper3_unit_root_algebraic {Surface Class : Type*} (P : Paper3Setup Surface Class)
    (X : Surface) (hX : P.HasCMLift X) :
    ∀ c : Class, P.UnitRoot c → P.AlgebraicOnX X c := by
  intro c hc
  exact P.h_specialization X hX c
    (P.h_lefschetz X hX c (P.h_mazur_ogus X hX c hc))

/-- Paper 3 Theorem `thm:main`, conditional on `Paper3Setup`. -/
theorem paper3_main {Surface Class : Type*} (P : Paper3Setup Surface Class)
    (X : Surface) (hX : P.FiniteHeight X) : P.Tate X := by
  rw [P.h_tate_iff X]
  intro c hc
  have hlift : P.HasCMLift X := P.h_port_IIK X hX
  exact paper3_unit_root_algebraic P X hlift c hc

/-- Paper 3 Corollary (BSD at `p = 2, 3`), conditional on `Paper3Setup`. -/
theorem paper3_bsd {Surface Class : Type*} (P : Paper3Setup Surface Class)
    (X : Surface) (hX : P.FiniteHeight X) : P.BSD X :=
  P.h_kato_trihan X (paper3_main P X hX)

end FunctionFieldBSD.ConditionalSkeleton
