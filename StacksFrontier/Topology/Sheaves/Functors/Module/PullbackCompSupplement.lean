module

public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import all StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp

/-!
# Additions to `PullbackComp`

Further declarations supplementing the module above, kept in their own module.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Functor

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y Z : RingedSpace.{u, u}}

/-- **The left unit law of the pullback pseudofunctor**, read on the backward maps: the inverse of
the composition isomorphism at `𝟙 X ≫ g` is the forward map of `modulePullbackId`, taken at the
pullback of `M` along `g`. This is `CategoryTheory.Adjunction.leftAdjointCompIso_comp_id` at the
adjunctions `g^* ⊣ g_*` and `(𝟙 X)^* ⊣ (𝟙 X)_*`; Mathlib's
`CategoryTheory.SheafOfModules.pullback_comp_id` states it with a `pullbackCongr₂` transport,
which is the identity here. Its forward form is
`AlgebraicGeometry.RingedSpaceThickening.modulePullbackComp_id_hom_app`. -/
theorem modulePullbackComp_id_left_inv_app (g : X ⟶ Y)
    (M : SheafOfModules.{u} (structureSheafRing Y)) :
    (modulePullbackComp (𝟙 X) g).inv.app M =
      (modulePullbackId X).hom.app ((modulePullback g).obj M) := by
  have h := congrArg (fun e => e.hom.app M)
    (Adjunction.leftAdjointCompIso_comp_id (modulePullbackPushforwardAdjunction g)
      (modulePullbackPushforwardAdjunction (𝟙 X)) (modulePushforwardComp (𝟙 X) g)
      (modulePushforwardId X) (by ext; rfl))
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
  exact h

/-- **The right unit law of the pullback pseudofunctor.** At the composite `f ≫ 𝟙 Y` the pullback
composition isomorphism is the pullback along `f` of the identification of pullback along `𝟙 Y`
with the identity functor.

This is `CategoryTheory.Adjunction.leftAdjointCompIso_id_comp` at the adjunctions
`(𝟙 Y)^* ⊣ (𝟙 Y)_*` and `f^* ⊣ f_*`, with the whiskering and the unitor of that equation of
isomorphisms read at a component; Mathlib's `CategoryTheory.SheafOfModules.pullback_id_comp`
states it with a `pullbackCongr₂` transport, which is the identity here. -/
theorem modulePullbackComp_id_right_hom_app (f : X ⟶ Y)
    (M : SheafOfModules.{u} (structureSheafRing Y)) :
    (modulePullbackComp f (𝟙 Y)).hom.app M =
      (modulePullback f).map ((modulePullbackId Y).inv.app M) := by
  have h := congrArg (fun e => e.inv.app M)
    (Adjunction.leftAdjointCompIso_id_comp (modulePullbackPushforwardAdjunction (𝟙 Y))
      (modulePullbackPushforwardAdjunction f) (modulePushforwardComp f (𝟙 Y))
      (modulePushforwardId Y) (by ext; rfl))
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.id_comp] at h
  exact h

end RingedSpaceModuleAdjunction

end

