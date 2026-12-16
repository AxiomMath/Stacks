module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import StacksCore.Tactic.StacksAttribute

/-!
# The Stein factorization of a universally closed morphism

Let `f : X ⟶ S` be a universally closed and quasi-separated morphism of schemes.  Then `f` is
quasi-compact, so the normalization `S' = f.normalization` of `S` in `X` is defined and `f`
factors as
`X --f'--> S' --π--> S`
with `f' = f.toNormalization` and `π = f.fromNormalization`.  This module records the elementary
properties of the two factors: `f'` is universally closed, quasi-compact, quasi-separated and
surjective, while `π` is integral.

## Main results

* Mathlib's `AlgebraicGeometry.Scheme.Hom.toNormalization_fromNormalization`, tagged here: the
  factorization itself, with the normalization of `S` in `X` as its intermediate scheme.  A
  proper morphism is quasi-compact and quasi-separated, so this is also the factorization of
  [Stacks Project, Tag 03H2].
* Mathlib's instances `AlgebraicGeometry.Scheme.Hom.instQuasiCompactToNormalization` and
  `AlgebraicGeometry.Scheme.Hom.instQuasiSeparatedToNormalization`, tagged here, and
  `Stacks.SteinFactorization.universallyClosed_toNormalization`,
  `Stacks.SteinFactorization.surjective_toNormalization`: the four properties of the first
  factor.
* Mathlib's instance `AlgebraicGeometry.Scheme.Hom.instIsIntegralHomFromNormalization`, tagged
  here: the second factor is integral.

## Implementation notes

The intermediate scheme is Mathlib's relative normalization
`AlgebraicGeometry.Scheme.Hom.normalization`, which is the object of
[Stacks Project, Tag 035H].

## References

* [Stacks Project, Tag 03GY](https://stacks.math.columbia.edu/tag/03GY)
* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Stacks.SteinFactorization

variable {X S : Scheme.{u}} (f : X ⟶ S)

add_to_stacks 03GY "relative_normalization"
  AlgebraicGeometry.Scheme.Hom.toNormalization_fromNormalization
add_to_stacks 03H2 "normalization" AlgebraicGeometry.Scheme.Hom.toNormalization_fromNormalization

/- **Stacks Project, Tag 03GY.**  For `f` quasi-compact and quasi-separated, the first map of the
factorization is quasi-compact and quasi-separated, and the second map, the structure morphism of
the normalization of `S` in `X`, is integral. These are Mathlib's instances.

A proper morphism is quasi-compact and quasi-separated, so the last one also supplies the
integrality of the second factor in [Stacks Project, Tag 03H2]. -/
add_to_stacks 03GY "first_quasi_compact"
  AlgebraicGeometry.Scheme.Hom.instQuasiCompactToNormalization
add_to_stacks 03GY "first_quasi_separated"
  AlgebraicGeometry.Scheme.Hom.instQuasiSeparatedToNormalization
add_to_stacks 03GY "integral_second_map"
  AlgebraicGeometry.Scheme.Hom.instIsIntegralHomFromNormalization
add_to_stacks 03H2 "integral_second_map"
  AlgebraicGeometry.Scheme.Hom.instIsIntegralHomFromNormalization

section UniversallyClosed

variable [UniversallyClosed f] [QuasiSeparated f]

/-- **Stacks Project, Tag 03GY.**  The first map of the factorization of a universally closed,
quasi-separated morphism is universally closed. -/
@[stacks 03GY "first_universally_closed"]
public theorem universallyClosed_toNormalization : UniversallyClosed f.toNormalization :=
  inferInstance

/-- **Stacks Project, Tag 03GY.**  The first map of the factorization of a universally closed,
quasi-separated morphism is surjective: it is universally closed and dominant. -/
@[stacks 03GY "first_surjective"]
public theorem surjective_toNormalization : Surjective f.toNormalization :=
  inferInstance

end UniversallyClosed

end Stacks.SteinFactorization
