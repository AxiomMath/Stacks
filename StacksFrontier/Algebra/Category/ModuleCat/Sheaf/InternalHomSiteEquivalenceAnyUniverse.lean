module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalence

/-!
# Slices and structure maps along an equivalence of ringed sites of different sizes

Let `X` and `Y` be ringed sites whose rings take values in the same universe `w` but whose
underlying categories live in independent universes, and let `e : Y.C ≌ X.C` be an equivalence
continuous in both directions, with a structure map `φ : O_Y ⟶ e_* O_X`. This file states, at
these independent universes, the slice-level constructions of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomSiteEquivalence.lean` (where both sites
live in the same universes): the localized structure maps, the equivalence of module categories
on the slices `Y/W ≌ X/e(W)`, and the inverse structure map `psiOfIso` of an invertible `φ` with
its two compatibilities. They are stated in the namespace
`Stacks.SheafOfModules.InternalHom.AnyUniverse`.

## Main definitions

* `Stacks.SheafOfModules.InternalHom.AnyUniverse.siteEquivPhiOver`,
  `Stacks.SheafOfModules.InternalHom.AnyUniverse.siteEquivPsiOver`: the structure maps localized
  at an object `W`.
* `Stacks.SheafOfModules.InternalHom.AnyUniverse.siteEquivModulesOver`: the equivalence of
  sheaves of modules on the slices.
* `Stacks.SheafOfModules.InternalHom.AnyUniverse.psiOfIso`: the inverse structure map, with
  `psiOfIso_counit` and `psiOfIso_unit`.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.PresheafOfModules.InternalHom

universe u v w m u' v'

namespace Stacks.SheafOfModules.InternalHom.AnyUniverse

section SliceEquivalence

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
  [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
  (φ : (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
    (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
      (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
  (ψ : (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ⟶
    (eqv.inverse.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
      (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))

/-- The structure map `O_C ⟶ e_* O_D` of the equivalence, localized at an object `W` of `C`: it
is `φ` whiskered along the slice projection, which is possible because restricting along the
slice functor `C/W ⥤ D/e(W)` and then along `Over.forget` is restricting along
`Over.forget` and then along `e`. -/
def siteEquivPhiOver {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
    [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
    (φ : (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
    (W : Y.C) :
    ((Stacks.SheafOfModules.Tensor.ringSheaf Y.O).over W) ⟶
      (((Over.postEquiv (X := W) eqv).functor).sheafPushforwardContinuous RingCat.{w}
        (Y.J.over W) (X.J.over (eqv.functor.obj W))).obj
          ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over (eqv.functor.obj W)) :=
  ⟨Functor.whiskerLeft (Over.forget W).op φ.hom⟩

/-- The structure map `O_D ⟶ (e^{-1})_* O_C` of the equivalence, localized at `W`. -/
def siteEquivPsiOver {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
    [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
    (ψ : (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ⟶
      (eqv.inverse.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))
    (W : Y.C) :
    ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over (eqv.functor.obj W)) ⟶
      (((Over.postEquiv (X := W) eqv).inverse).sheafPushforwardContinuous RingCat.{w}
        (X.J.over (eqv.functor.obj W)) (Y.J.over W)).obj
          ((Stacks.SheafOfModules.Tensor.ringSheaf Y.O).over W) :=
  ⟨Functor.whiskerLeft (Over.forget (eqv.functor.obj W)).op ψ.hom⟩

variable
  (H₁ : haveI := Functor.isContinuous_comp eqv.inverse eqv.functor X.J Y.J X.J
    _root_.SheafOfModules.pushforwardIdHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ≫
        (Functor.sheafPushforwardContinuousNatTrans eqv.counit _ _ _).app
          (Stacks.SheafOfModules.Tensor.ringSheaf X.O) =
      _root_.SheafOfModules.pushforwardCompHom ψ φ)
  (H₂ : haveI := Functor.isContinuous_comp eqv.functor eqv.inverse Y.J X.J Y.J
    _root_.SheafOfModules.pushforwardCompHom φ ψ ≫
        (Functor.sheafPushforwardContinuousNatTrans eqv.unit _ _ _).app
          (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) =
      _root_.SheafOfModules.pushforwardIdHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))

/-- Sheaves of modules on the localization `D/e(W)` and on the localization `C/W` agree, along
the equivalence of slices `C/W ≌ D/e(W)` induced by `e`. The two structure maps are `φ` and `ψ`
whiskered along the slice projections, and the two compatibilities they must satisfy are those
of `φ` and `ψ`, read at the underlying object of a slice object. -/
def siteEquivModulesOver (W : Y.C) :
    _root_.SheafOfModules.{m}
        ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over (eqv.functor.obj W)) ≌
      _root_.SheafOfModules.{m} ((Stacks.SheafOfModules.Tensor.ringSheaf Y.O).over W) :=
  _root_.SheafOfModules.pushforwardPushforwardEquivalence (Over.postEquiv (X := W) eqv)
    (siteEquivPhiOver eqv φ W) (siteEquivPsiOver eqv ψ W)
    (by
      ext T : 3
      exact NatTrans.congr_app (Sheaf.hom_ext_iff.mp H₁) (op T.unop.left))
    (by
      ext T : 3
      exact NatTrans.congr_app (Sheaf.hom_ext_iff.mp H₂) (op T.unop.left))

end SliceEquivalence

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous


section PsiOfIso

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
  [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
  (φ : (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
    (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
      (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
  [hφ : IsIso φ]

/-- An invertible structure map of sheaves of rings is invertible on underlying presheaves:
sheaves of rings are a full subcategory of presheaves of rings. -/
instance isIso_hom_of_isIso : IsIso φ.hom :=
  inferInstanceAs (IsIso ((sheafToPresheaf Y.J RingCat.{w}).map φ))

/-- The inverse structure map determined by an invertible `φ`: transport along the counit of the
equivalence of sites, then invert `φ`. -/
def psiOfIso {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
    [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
    (φ : (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
    [hφ : IsIso φ] : (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ⟶
    (eqv.inverse.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
      (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) :=
  ⟨Functor.whiskerRight (NatTrans.op eqv.counit) (Stacks.SheafOfModules.Tensor.ringSheaf X.O).obj ≫
    Functor.whiskerLeft eqv.inverse.op (inv φ.hom)⟩

/-- The first compatibility, for the inverse structure map built from an invertible `φ`, in the
form of `SheafOfModules.pushforwardPushforwardEquivalence`: it is
`Stacks.SheafOfModules.InternalHom.pushforwardIdHom_comp_counit_eq_inverseStructureMapOfIso`. -/
theorem psiOfIso_counit {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
    [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
    (φ : (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
    [hφ : IsIso φ] :
    haveI := Functor.isContinuous_comp eqv.inverse eqv.functor X.J Y.J X.J
    _root_.SheafOfModules.pushforwardIdHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ≫
        (Functor.sheafPushforwardContinuousNatTrans eqv.counit _ _ _).app
          (Stacks.SheafOfModules.Tensor.ringSheaf X.O) =
      _root_.SheafOfModules.pushforwardCompHom (psiOfIso eqv φ) φ :=
  Stacks.SheafOfModules.InternalHom.pushforwardIdHom_comp_counit_eq_inverseStructureMapOfIso eqv φ

/-- The second compatibility, for the inverse structure map built from an invertible `φ`, in the
form of `SheafOfModules.pushforwardPushforwardEquivalence`: it is
`Stacks.SheafOfModules.InternalHom.comp_inverseStructureMapOfIso_unit`, the triangle identity
`e(η_W) ≫ ε_{e(W)} = 𝟙` of the equivalence of sites. -/
theorem psiOfIso_unit {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
    [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
    (φ : (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
    [hφ : IsIso φ] :
    haveI := Functor.isContinuous_comp eqv.functor eqv.inverse Y.J X.J Y.J
    _root_.SheafOfModules.pushforwardCompHom φ (psiOfIso eqv φ) ≫
        (Functor.sheafPushforwardContinuousNatTrans eqv.unit _ _ _).app
          (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) =
      _root_.SheafOfModules.pushforwardIdHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) :=
  Stacks.SheafOfModules.InternalHom.comp_inverseStructureMapOfIso_unit eqv φ

end PsiOfIso

end Stacks.SheafOfModules.InternalHom.AnyUniverse

end
