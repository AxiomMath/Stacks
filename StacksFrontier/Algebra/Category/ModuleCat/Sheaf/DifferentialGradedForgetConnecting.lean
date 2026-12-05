module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedForgetHomotopyTriangulated
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedQuasiIsomorphisms
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedShiftFunctor

/-!
# Forgetting the action on the connecting morphism of a short exact sequence

Let `X` be a ringed site, `(A, d)` a sheaf of differential graded algebras on it, and
`0 → K → L → M → 0` a short exact sequence of right differential graded `A`-modules. The
connecting morphism `δ = - p ∘ q⁻¹ : M ⟶ K[1]` of [Stacks, Tag 0FTB] lives in the derived
category `D(A, d)`. Forgetting the action of `A` sends it to a morphism of the derived category
`D(O)` of the underlying complexes of `O`-modules, and the underlying sequence of complexes is
short exact (Tag 0FRK), so it has its own connecting morphism there,
`DerivedCategory.triangleOfSESδ`. This file proves that the two agree: **forgetting the action
commutes with the connecting morphisms**.

## Main results

* `SheafOfModules.toCochainComplex_faithful`: forgetting the action is faithful.
* `SheafOfModules.DifferentialGradedModule.derivedForget_map_shortExactδTranslate`: forgetting
  the action on `δ`, with the translation of `D(A, d)` moved past the forgetful functor, is
  Mathlib's connecting morphism of the underlying short exact sequence of complexes, read through
  the identification `SheafOfModules.DifferentialGradedModule.liftingDerivedForget` of
  `toDerivedCategory A ⋙ derivedForget A` with `homotopyForget A`.

## Implementation notes

Both connecting morphisms are built from the same data. The underlying complex of the cone of
Tag 0FS5 is Mathlib's mapping cone, its comparison `q` with the third term is Mathlib's
`CochainComplex.mappingCone.descShortComplex`, and its projection `p` is, up to the sign the
source attaches to it, the third arrow of Mathlib's mapping-cone triangle. The proof transports
along these identifications of complexes, which are equalities, by `eqToHom`.

## References

* [Stacks Project, Tag 0FTB](https://stacks.math.columbia.edu/tag/0FTB)
* [Stacks Project, Tag 0FRK](https://stacks.math.columbia.edu/tag/0FRK)
-/

@[expose] public section

open CategoryTheory

universe w u

namespace SheafOfModules

/-- **Forgetting the action of a right differential graded module is faithful**: a morphism of
right differential graded modules is its underlying morphism of complexes. -/
instance toCochainComplex_faithful {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (A : DifferentialGradedAlgebra.{u, u} R) :
    (toCochainComplex.{u, u, u} A).Faithful :=
  ⟨fun h => DifferentialGradedModule.Hom.ext fun n => congrArg (fun φ => φ.f n) h⟩

end SheafOfModules

namespace SheafOfModules.DifferentialGradedModule

variable {X : AlgebraicGeometry.RingedSite.{u, u, u}}
  {A : DifferentialGradedAlgebra.{u, u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))]

/-- `derivedForget` lifts `homotopyForget` along the localization functor: the identification
`toDerivedCategory A ⋙ derivedForget A ≅ homotopyForget A` is `Localization.Lifting.iso`. -/
noncomputable instance liftingDerivedForget :
    Localization.Lifting (toDerivedCategory A) (quasiIsomorphisms A) (homotopyForget.{w} A)
      (derivedForget.{w} A) :=
  Localization.liftingConstructionLift _ _

/-- A functor `G` with `α : T ⋙ G ≅ H` sends `T(f)⁻¹ ≫ T(g) ≫ e` to `H(f)⁻¹ ≫ H(g) ≫ e`, for `e` a
transport along an equality of objects, up to the components of `α` at the two ends. -/
private theorem map_inv_comp_map_of_iso {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {T : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : T ⋙ G ≅ H) {P Q Z W : C}
    (f : P ⟶ Q) (g : P ⟶ Z) (e : Z = W) [IsIso (T.map f)] [IsIso (H.map f)] :
    α.inv.app Q ≫ G.map (inv (T.map f) ≫ T.map g ≫ eqToHom (congrArg T.obj e)) ≫ α.hom.app W =
      inv (H.map f) ≫ H.map g ≫ eqToHom (congrArg H.obj e) := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]
  rw [IsIso.eq_inv_comp, NatTrans.naturality_assoc, Functor.comp_map, ← G.map_comp_assoc,
    IsIso.hom_inv_id_assoc, ← Functor.comp_map, NatTrans.naturality, Iso.inv_hom_id_app_assoc]

/-- In the derived category, `Q(q)⁻¹ ≫ Q(p)` only depends on `q` and `p` up to transport along
equalities of their source and target complexes. -/
private theorem inv_Q_map_comp_Q_map_eq {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] {M₃ K K' L L' : CochainComplex C ℤ} (hK : K = K') (hL : L = L')
    (q : K ⟶ M₃) (q' : K' ⟶ M₃) (hq : HEq q q') (p : K ⟶ L) (p' : K' ⟶ L') (hp : HEq p p')
    [IsIso (DerivedCategory.Q.map q)] [i : IsIso (DerivedCategory.Q.map q')] :
    inv (DerivedCategory.Q.map q) ≫ DerivedCategory.Q.map p ≫
        eqToHom (congrArg DerivedCategory.Q.obj hL) =
      inv (DerivedCategory.Q.map q') ≫ DerivedCategory.Q.map p' := by
  subst hK hL
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hp
  simp

/-- **Forgetting the action commutes with the connecting morphisms.** For a short exact sequence
`0 → K → L → M → 0` of right differential graded `A`-modules, the connecting morphism
`δ : M ⟶ K[1]` of `D(A, d)` ([Stacks, Tag 0FTB]), with its action forgotten and the translation
moved past the forgetful functor, is the connecting morphism `M ⟶ K[1]` in `D(O)` of the
underlying short exact sequence of complexes (Tag 0FRK). The two ends are identified with the
underlying complexes by `Localization.Lifting.iso`, the isomorphism
`toDerivedCategory A ⋙ derivedForget A ≅ homotopyForget A`. -/
theorem derivedForget_map_shortExactδTranslate
    {S : ShortComplex (DifferentialGradedModule.{u, u, u} A)} (hS : S.ShortExact) :
    (Localization.Lifting.iso (toDerivedCategory A) (quasiIsomorphisms A)
        (homotopyForget.{w} A) (derivedForget.{w} A)).inv.app
        ((HomotopyCategory.quotient A).obj S.X₃) ≫
      (derivedForget.{w} A).map (shortExactδTranslate hS ≫
        ((toDerivedCategory A).commShiftIso (1 : ℤ)).inv.app
          ((HomotopyCategory.quotient A).obj S.X₁)) ≫
      (Localization.Lifting.iso (toDerivedCategory A) (quasiIsomorphisms A)
        (homotopyForget.{w} A) (derivedForget.{w} A)).hom.app
        (((HomotopyCategory.quotient A).obj S.X₁)⟦(1 : ℤ)⟧) ≫
      eqToHom (congrArg DerivedCategory.Q.obj
        (HomotopyCategory.shiftFunctor_obj_complex A 1 S.X₁)) ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁.complex =
    DerivedCategory.triangleOfSESδ (toCochainComplex_shortExact A S hS) := by
  have : IsIso ((toDerivedCategory A).map ((HomotopyCategory.quotient A).map (coneDescHom S))) :=
    isIso_moduleToDerivedCategory_map_coneDescHom hS
  have : IsIso (DerivedCategory.Q.map (coneDescHom S).toHomologicalComplex) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_coneDescHom hS)
  have : IsIso ((homotopyForget.{w} A).map ((HomotopyCategory.quotient A).map (coneDescHom S))) :=
    inferInstanceAs (IsIso (DerivedCategory.Q.map (coneDescHom S).toHomologicalComplex))
  have h1 : shortExactδTranslate hS ≫ ((toDerivedCategory A).commShiftIso (1 : ℤ)).inv.app
          ((HomotopyCategory.quotient A).obj S.X₁) =
      inv ((toDerivedCategory A).map ((HomotopyCategory.quotient A).map (coneDescHom S))) ≫
        (toDerivedCategory A).map ((HomotopyCategory.quotient A).map
          (-(conePackage S.f).projection)) ≫
          eqToHom (congrArg (toDerivedCategory A).obj
            (HomotopyCategory.shiftFunctor_obj A S.X₁).symm) := by
    simp [shortExactδTranslate, shiftTranslateIso, shortExactδ]
  have hc := (conePackage S.f).cone_complex
  have hs := (shiftPackage S.X₁).shifted_complex
  have hheq : HEq (-(conePackage S.f).projection).toHomologicalComplex
      (CochainComplex.mappingCone.triangle S.f.toHomologicalComplex).mor₃ :=
    (neg_heq hc hs (conePackage S.f).projection_complex).trans
      (heq_of_eq (CochainComplex.mappingCone.triangle_mor₃_eq _).symm)
  have := CochainComplex.mappingCone.quasiIso_descShortComplex
    (toCochainComplex_shortExact A S hS)
  have hqheq : HEq (coneDescHom S).toHomologicalComplex
      (CochainComplex.mappingCone.descShortComplex (S.map (toCochainComplex A))) :=
    (conj_eqToHom_iff_heq (coneDescHom S).toHomologicalComplex (coneDesc S) hc rfl).1
      (Category.comp_id _).symm
  have h3 : eqToHom (congrArg (homotopyForget.{w} A).obj
        (HomotopyCategory.shiftFunctor_obj A S.X₁).symm) ≫
      eqToHom (congrArg DerivedCategory.Q.obj
        (HomotopyCategory.shiftFunctor_obj_complex A 1 S.X₁)) =
      eqToHom (congrArg DerivedCategory.Q.obj hs) :=
    eqToHom_trans _ _
  rw [h1]
  refine ((reassoc_of% map_inv_comp_map_of_iso
    (Localization.Lifting.iso (toDerivedCategory A) (quasiIsomorphisms A)
      (homotopyForget.{w} A) (derivedForget.{w} A))
    ((HomotopyCategory.quotient A).map (coneDescHom S))
    ((HomotopyCategory.quotient A).map (-(conePackage S.f).projection))
    (HomotopyCategory.shiftFunctor_obj A S.X₁).symm) _).trans ?_
  refine (whisker_eq _ (whisker_eq _ ((reassoc_of% h3) _))).trans ?_
  exact (reassoc_of% inv_Q_map_comp_Q_map_eq hc hs _ _ hqheq _ _ hheq
    (i := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this)) _

end SheafOfModules.DifferentialGradedModule
