# Lean packages relevant to algebraic geometry (web survey)

Survey conducted 2026-12-18 via GitHub repository search and package READMEs.
The question was whether any existing Lean 4 package can eliminate the
remaining paper-local geometric inputs in
`lean/FunctionFieldBSD/ConditionalOnOutside.lean`.

## Main package: Mathlib4

Mathlib already provides schemes, morphisms, sheaves, sites (including
étale/fpqc/proétale sites), quasi-coherent modules, projective spectrum,
elliptic-curve Weierstrass/Jacobian models, and basic sheaf cohomology.
It does not provide the geometric inputs needed here: formal Brauer groups,
crystalline/étale cohomology with Frobenius, Shimura varieties, elliptic
surfaces, Shioda–Tate, Kuga–Satake, purity transfer, or period morphisms.

## Community packages found

| Repository | Scope | Latest toolchain | Relevance / limitation |
|---|---|---|---|
| `daddeziomath/affine-crystalline` | Formalises affine crystalline vs. divided-power de Rham comparison on a bounded infinitesimal site, including divided-power envelopes, in Lean 4. | Lean `v4.33.0-rc1`, Mathlib rev `c026161a` | Closest match to crystalline cohomology, but only **affine** comparison; does not provide surface cohomology, formal Brauer groups, Dieudonné theory, Kummer/weight arguments, or our Jacobian/Shimura inputs. Would require porting from v4.33 to v4.36. |
| `kangxyz/aglib` | General commutative algebra, scheme geometry, coherent cohomology, with reusable curve/degree/Riemann–Roch/Picard/surface interfaces. | Lean `v4.34.1` | Potentially useful algebraic-geometry infrastructure, but README explicitly says arithmetic markings/models and Tate-type endpoints remain downstream. Does not supply our local inputs. |
| `Deicyde/hartshorne` | Lean 4 formalisation roadmap for Hartshorne, *Algebraic Geometry*. | Lean `v4.33.1` | Textbook foundations; no arithmetic-geometry inputs for these papers. |
| `zenith-john/FAGiL` | Foundations of algebraic geometry (Vakil notes), small project. | older Lean 4 | Foundations only; too small and not arithmetic. |
| `hispagui/Lean-topology-geometry` | Personal sandbox for Mathlib algebraic geometry/topology. | current-ish | Not a reusable arithmetic-geometry library. |
| `joelcanary/lean-theorems-around-millennium-problems` | Small self-contained Lean 4 theorems around BSD/Hodge/Euler characteristics. | recent | Elementary/isolated results; no formal Brauer groups, elliptic surfaces, Shimura varieties, or Tate geometry. |

No Lean 4 package was found for:

- formal groups/formal Brauer groups of algebraic varieties;
- crystalline cohomology of surfaces or Dieudonné theory;
- elliptic surfaces, Shioda–Tate, torsors/moduli of genus-one fibrations;
- orthogonal Shimura varieties, Kuga–Satake, extended period morphisms;
- purity transfer or the Tate conjecture for divisors in positive characteristic.

## Conclusion

No currently available Lean package can eliminate the remaining
`Paper1Local` / `Paper2Local` fields. Integrating `affine-crystalline`
or `aglib` would require porting to Lean 4.36 and would still not cover the
needed geometric statements; those remain explicit local hypotheses in
`ConditionalOnOutside.lean`.
