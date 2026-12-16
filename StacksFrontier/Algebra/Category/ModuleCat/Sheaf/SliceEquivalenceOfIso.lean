module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalence

/-!
# Sheaves of modules on slices along an equivalence of sites with invertible structure map

Let `e : C ≌ D` be an equivalence of sites, continuous in both directions, let `S` be a sheaf of
rings on `C` and `R` a sheaf of rings on `D`, and let `φ : S ⟶ e_* R` be an isomorphism of sheaves
of rings. Then for every object `W` of `C` the categories of sheaves of modules on the slices
`D/e(W)` and `C/W` are equivalent, along the equivalence of slices `C/W ≌ D/e(W)` induced by `e`.

The inverse structure map `R ⟶ (e⁻¹)_* S` is determined by `φ`: it is
`Stacks.SheafOfModules.InternalHom.inverseStructureMapOfIso`, which satisfies the two
compatibilities that `SheafOfModules.pushforwardPushforwardEquivalence` asks for
(`Stacks.SheafOfModules.InternalHom.pushforwardIdHom_comp_counit_eq_inverseStructureMapOfIso` and
`Stacks.SheafOfModules.InternalHom.comp_inverseStructureMapOfIso_unit`), so only `φ` and its
invertibility are needed.

## Main definitions

* `Stacks.SheafOfModules.InternalHom.siteEquivModulesOverOfIso`: the equivalence of categories of
  sheaves of modules on the slices `D/e(W)` and `C/W`.

## Implementation notes

The two sites have independent object and morphism universes, and the sheaves of rings are bare
sheaves rather than the structure sheaves of two ringed sites: nothing here compares an object of
one site with an object of the other, and the only universe the two sides must share is that of
the sections, which `φ` relates. This is the generality in which the small Zariski site of a
scheme, whose objects live one universe up, is compared with the site of opens of the scheme.
`Stacks.SheafOfModules.InternalHom.psiOfIso` and
`Stacks.SheafOfModules.InternalHom.siteEquivModulesOver` are the same constructions for two
ringed sites sharing their universes.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u v u' v' w m

namespace Stacks.SheafOfModules.InternalHom

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (eqv : C ≌ D) [eqv.functor.IsContinuous J K] [eqv.inverse.IsContinuous K J]
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  (φ : S ⟶ (eqv.functor.sheafPushforwardContinuous RingCat.{w} J K).obj R)
  [hφ : IsIso φ]

/-- **Sheaves of modules on the slices agree along an equivalence of sites with an invertible
structure map.** For `W` in `C`, the categories of sheaves of modules on `D/e(W)` and on `C/W`
are equivalent along the equivalence of slices `C/W ≌ D/e(W)` induced by `e`; the two structure
maps are `φ` and `inverseStructureMapOfIso` whiskered along the slice projections. -/
def siteEquivModulesOverOfIso (W : C) :
    _root_.SheafOfModules.{m} (R.over (eqv.functor.obj W)) ≌
      _root_.SheafOfModules.{m} (S.over W) :=
  _root_.SheafOfModules.pushforwardPushforwardEquivalence (Over.postEquiv (X := W) eqv)
    (⟨Functor.whiskerLeft (Over.forget W).op φ.hom⟩ :
      (S.over W) ⟶ (((Over.postEquiv (X := W) eqv).functor).sheafPushforwardContinuous
        RingCat.{w} (J.over W) (K.over (eqv.functor.obj W))).obj (R.over (eqv.functor.obj W)))
    (⟨Functor.whiskerLeft (Over.forget (eqv.functor.obj W)).op
        (inverseStructureMapOfIso eqv φ).hom⟩ :
      (R.over (eqv.functor.obj W)) ⟶
        (((Over.postEquiv (X := W) eqv).inverse).sheafPushforwardContinuous RingCat.{w}
          (K.over (eqv.functor.obj W)) (J.over W)).obj (S.over W))
    (by
      ext T : 3
      exact NatTrans.congr_app
        (Sheaf.hom_ext_iff.mp (pushforwardIdHom_comp_counit_eq_inverseStructureMapOfIso eqv φ))
        (op T.unop.left))
    (by
      ext T : 3
      exact NatTrans.congr_app
        (Sheaf.hom_ext_iff.mp (comp_inverseStructureMapOfIso_unit eqv φ)) (op T.unop.left))

end Stacks.SheafOfModules.InternalHom

end
