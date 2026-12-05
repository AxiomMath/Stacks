module

public import StacksFrontier.AlgebraicGeometry.Spaces.SchemePointSectionReading

/-!
# Opaque copies of the readings at a scheme point

Let `X` be an algebraic space over a scheme `S` of a big fppf site and `M` an `𝒪_X`-module. At a
scheme point `k : h_T ⟶ X` the module `M` and its global sections are read on the scheme `T`
(`AlgebraicGeometry.Space.pointModule`, `AlgebraicGeometry.Space.pointGlobalSection`), and the
readings along `k` and along `h ≫ k` are compared by
`AlgebraicGeometry.Space.pointModuleComparison`. This file makes opaque copies of the three, in
which `StacksFrontier/AlgebraicGeometry/Spaces/SectionsMorphismToProjectiveSpace.lean` reads the
generating pair at a scheme point.

## Main definitions

* `AlgebraicGeometry.Space.pointBundle`: the read module, as an opaque copy.
* `AlgebraicGeometry.Space.pointBundleSection`: the read global section, on the opaque copy.
* `AlgebraicGeometry.Space.pointBundleComparison`: the comparison of the opaque readings.

## Implementation notes

The three definitions are `@[no_expose]`: a module importing this one sees constants without
values, and reaches the bodies through the defining equations `pointBundle_def`,
`pointBundleSection_def` and `pointBundleComparison_def`. They have a module of their own because
the kernel checks of `SectionsMorphismToProjectiveSpace` rely on that opacity: with the bodies
visible there, the kernel check of
`AlgebraicGeometry.Space.isomorphic_pullbackTuple_pointGeneratingTuple` unfolds the readings and
runs into a deterministic timeout.
-/

@[expose] public noncomputable section

open CategoryTheory
open Stacks.Cohomology.SiteModules (globalSectionsFunctor)
open Stacks.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X : AlgebraicSpaces B S hS} (M : Modules.{u, u} B S hS X.obj X.property)

/-- **The read module, as an opaque copy.** It is `AlgebraicGeometry.Space.pointModule`
(`AlgebraicGeometry.Space.pointBundle_def`); its body is not exported (`@[no_expose]`). -/
@[no_expose]
def pointBundle (T : BigFppfOver B S hS)
    (k : representedAlgebraicSpace B S hS T ⟶ X) : ((BigFppfOver.toScheme B S hS).obj T).Modules :=
  pointModule B S hS M T k

/-- The defining equation of `AlgebraicGeometry.Space.pointBundle`: the read module. -/
theorem pointBundle_def (T : BigFppfOver B S hS) (k : representedAlgebraicSpace B S hS T ⟶ X) :
    pointBundle B S hS M T k = pointModule B S hS M T k :=
  (rfl)

/-- The opaque copy of the read module is the read module. -/
abbrev pointBundleIso (T : BigFppfOver B S hS) (k : representedAlgebraicSpace B S hS T ⟶ X) :
    pointBundle B S hS M T k ≅ pointModule B S hS M T k :=
  eqToIso (pointBundle_def B S hS M T k)

/-- The read global section, on the opaque copy of the read module, itself opaque: its body is not
exported (`@[no_expose]`), `AlgebraicGeometry.Space.pointBundleSection_def` is the defining
equation. -/
@[no_expose]
def pointBundleSection (T : BigFppfOver B S hS)
    (k : representedAlgebraicSpace B S hS T ⟶ X)
    (σ : (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS X.obj X.property).O)).obj M) :
    Γ(pointBundle B S hS M T k, ⊤) :=
  Scheme.Modules.Hom.app (pointBundleIso B S hS M T k).inv ⊤ (pointGlobalSection B S hS M T k σ)

/-- The defining equation of `AlgebraicGeometry.Space.pointBundleSection`: the read global section,
carried to the opaque copy of the read module. -/
theorem pointBundleSection_def (T : BigFppfOver B S hS)
    (k : representedAlgebraicSpace B S hS T ⟶ X)
    (σ : (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS X.obj X.property).O)).obj M) :
    pointBundleSection B S hS M T k σ =
      Scheme.Modules.Hom.app (pointBundleIso B S hS M T k).inv ⊤
        (pointGlobalSection B S hS M T k σ) :=
  (rfl)

/-- **The comparison of the opaque readings along `k` and along `k' = h ≫ k`**, itself opaque: it
is `AlgebraicGeometry.Space.pointModuleComparison` conjugated by the identifications of the opaque
copies with the readings (`AlgebraicGeometry.Space.pointBundleComparison_def`); its body is not
exported (`@[no_expose]`). -/
@[no_expose]
def pointBundleComparison {T T' : BigFppfOver B S hS} (h : T' ⟶ T)
    (k : representedAlgebraicSpace B S hS T ⟶ X) (k' : representedAlgebraicSpace B S hS T' ⟶ X)
    (e : representedMap B S hS h ≫ k = k') :
    (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map h)).obj
      (pointBundle B S hS M T k) ⟶ pointBundle B S hS M T' k' :=
  (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map h)).map
      (pointBundleIso B S hS M T k).hom ≫ pointModuleComparison B S hS M h k k' e ≫
        (pointBundleIso B S hS M T' k').inv

/-- The defining equation of `AlgebraicGeometry.Space.pointBundleComparison`: the comparison of the
readings, conjugated by the identifications of the opaque copies with the readings. -/
theorem pointBundleComparison_def {T T' : BigFppfOver B S hS} (h : T' ⟶ T)
    (k : representedAlgebraicSpace B S hS T ⟶ X) (k' : representedAlgebraicSpace B S hS T' ⟶ X)
    (e : representedMap B S hS h ≫ k = k') :
    pointBundleComparison B S hS M h k k' e =
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map h)).map
          (pointBundleIso B S hS M T k).hom ≫ pointModuleComparison B S hS M h k k' e ≫
        (pointBundleIso B S hS M T' k').inv :=
  (rfl)

end AlgebraicGeometry.Space

end
