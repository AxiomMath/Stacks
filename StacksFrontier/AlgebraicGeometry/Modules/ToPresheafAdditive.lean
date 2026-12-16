module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The forgetful functor from `𝒪_X`-modules to abelian presheaves is additive

Mathlib's `AlgebraicGeometry.Scheme.Modules.toPresheaf X : X.Modules ⥤ TopCat.Presheaf Ab X` is
`SheafOfModules.forget` followed by `PresheafOfModules.toPresheaf`, and Mathlib makes both of these
additive. `Mathlib/AlgebraicGeometry/Modules/Sheaf.lean` states that `toPresheaf X` is faithful,
preserves limits and reflects isomorphisms, but not that it is additive. Because `toPresheaf` is a
`def`, instance search does not see the two factors, so the instance has to be stated once.

This file is a stopgap until Mathlib has the instance; see the entry in
`docs/upstream-suggestions.md`. Delete it at the bump that brings Mathlib's instance, together
with the lines that import it.

## Main results

* `AlgebraicGeometry.Scheme.Modules.toPresheaf_additive`: `Scheme.Modules.toPresheaf X` is
  additive. It has priority 100, as this repository does for a derived instance with more than
  five uses.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- **The forgetful functor from `𝒪_X`-modules to presheaves of abelian groups is additive.** It
is the composite of `SheafOfModules.forget` and `PresheafOfModules.toPresheaf`, which are additive
in Mathlib. -/
instance (priority := 100) toPresheaf_additive (X : Scheme.{u}) : (toPresheaf X).Additive :=
  inferInstanceAs ((SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.obj).Additive)

end AlgebraicGeometry.Scheme.Modules
