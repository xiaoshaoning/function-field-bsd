/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Lean 4 verification project for the function-field BSD papers

This library collects the machine-checked formalisation of the elementary and
combinatorial parts of the three papers in this repository.  It contains no
`sorry` and no new `axiom`: every theorem below depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `VERIFICATION.md` at the repository root for the coverage ledger and the
list of external mathematical inputs that are not formalised in Mathlib.
-/
module

public import FunctionFieldBSD.Cohomology
public import FunctionFieldBSD.ConditionalOnOutside
