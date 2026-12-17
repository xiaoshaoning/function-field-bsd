/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Dimension and closedness arguments

Machine-checked forms of the point-set arguments in the papers:

* Paper 1, Lemma `lem:closed`: upper semicontinuity of the Newton polygon
  makes the maximal (supersingular) stratum closed;
* Paper 2, Proposition `prop:codim` and Theorem `thm:main2`: a closed locus of
  codimension at most `6` in a `12`-dimensional ambient space, meeting a locus
  of dimension at most `4`, cannot be contained in that exceptional locus;
* Paper 1, Lemma `lem:multi`: a bound that holds for each member of a finite
  family admits a uniform bound.
-/
module

public import Mathlib

@[expose] public section

namespace FunctionFieldBSD

/-! ## Upper semicontinuity and closedness of the supersingular locus -/

/-- If `Φ : X → P` is upper semicontinuous in the sense that every superlevel
set `{x | ν ≤ Φ x}` is closed, then the locus where `Φ` takes the maximal value
`⊤` is closed. This is the abstract form of Lemma `lem:closed` of Paper 1. -/
theorem isClosed_eq_top_of_upperSemicont {X P : Type*} [TopologicalSpace X]
    [PartialOrder P] [OrderTop P] {Φ : X → P}
    (h : ∀ ν : P, IsClosed {x : X | ν ≤ Φ x}) :
    IsClosed {x : X | Φ x = ⊤} := by
  have hset : {x : X | Φ x = ⊤} = {x : X | (⊤ : P) ≤ Φ x} := by
    ext x
    exact ⟨fun hx => hx ▸ le_rfl, fun hx => (le_antisymm hx le_top).symm⟩
  rw [hset]
  exact h ⊤

/-- More generally, any intersection of closed superlevel sets is closed
(e.g. the locus `{x | ∀ ν, ν ≤ Φ x}`). -/
theorem isClosed_all_superlevels {X P : Type*} [TopologicalSpace X]
    [Preorder P] {Φ : X → P} (h : ∀ ν : P, IsClosed {x : X | ν ≤ Φ x}) :
    IsClosed {x : X | ∀ ν : P, ν ≤ Φ x} := by
  have hset : {x : X | ∀ ν : P, ν ≤ Φ x} =
      ⋂ ν : P, {x : X | ν ≤ Φ x} := by
    ext x; simp
  rw [hset]
  exact isClosed_iInter h

/-! ## The dimension obstruction in Paper 2 -/

/-- If a set `S` has dimension at least `6` and `E` has dimension at most `4`,
and `dim` is monotone under inclusion, then `S` is not contained in `E`.
In Paper 2, `S` is the supersingular locus (dimension at least `12 - 6 = 6`)
and `E` is the exceptional locus (dimension at most `4`). -/
theorem not_subset_of_dimension {X : Type*} {S E : Set X} (dim : Set X → ℕ)
    (hdim : ∀ A B : Set X, A ⊆ B → dim A ≤ dim B)
    (hS : 6 ≤ dim S) (hE : dim E ≤ 4) : ¬ S ⊆ E := by
  intro hSE
  have hle := hdim S E hSE
  omega

/-- Consequently, if `S` is a subset with `dim S ≥ 6` and `E` has
`dim E ≤ 4`, some point of `S` lies outside `E`. This is the step
`S^{ss} ⊄ E` used in the proof of Theorem `thm:main2` of Paper 2. -/
theorem exists_point_not_mem {X : Type*} {S E : Set X} (dim : Set X → ℕ)
    (hdim : ∀ A B : Set X, A ⊆ B → dim A ≤ dim B)
    (hS : 6 ≤ dim S) (hE : dim E ≤ 4) : ∃ x ∈ S, x ∉ E := by
  have h := not_subset_of_dimension dim hdim hS hE
  exact Set.not_subset.mp h

/-- Numeric form of the orbit-dimensional contradiction: an ambient space of
dimension `12` with `codim E ≥ 8` and `codim S ≤ 6` gives a point of `S`
outside `E`. -/
theorem exists_point_of_codim_bounds {X : Type*} {S E : Set X}
    (dim : Set X → ℕ)
    (hdim : ∀ A B : Set X, A ⊆ B → dim A ≤ dim B)
    (hdimM : dim Set.univ = 12)
    (hcodimS : 12 - dim S ≤ 6)
    (hcodimE : 8 ≤ 12 - dim E) : ∃ x ∈ S, x ∉ E := by
  -- From `12 - dim E ≥ 8` we get `dim E ≤ 4`, and from `12 - dim S ≤ 6`
  -- (with `dim S ≤ 12`) we get `dim S ≥ 6`.
  have hSle : dim S ≤ 12 := by
    simpa [hdimM] using hdim S Set.univ (Set.subset_univ _)
  have hEr : dim E ≤ 4 := by omega
  have hSr : 6 ≤ dim S := by omega
  exact exists_point_not_mem dim hdim hSr hEr

/-! ## Uniform bounds over a finite family -/

/-- A bound that may depend on the member of a finite family admits a uniform
bound. In particular, if a finite-type family over a finite field has finitely
many rational points (as used in Lemma `lem:multi` of Paper 1), the individual
multisection bounds can be maximised. -/
theorem exists_uniform_bound {Y : Type*} (s : Finset Y) (N : Y → ℕ) :
    ∃ N₀ : ℕ, ∀ y ∈ s, N y ≤ N₀ := by
  refine ⟨s.sup N, ?_⟩
  intro y hy
  exact Finset.le_sup (f := N) hy

end FunctionFieldBSD
