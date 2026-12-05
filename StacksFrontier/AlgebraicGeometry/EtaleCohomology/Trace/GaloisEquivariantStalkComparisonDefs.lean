module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GaloisActionFibreCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedPushforwardStalkSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.SectionsTransitivityOverBase
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

/-!
# The degree-zero comparison `(α_* ℱ)_{Spec K} ⟶ Γ(X_K, ℱ|_{X_K})`

Let `k` be a field, `K` an algebraically closed extension, `α : X ⟶ Spec k` and `ℱ` an abelian
sheaf on `X_étale`. This file defines the comparison of Étale Cohomology, Theorem 03Q9 in degree
zero at the geometric point `Spec K ⟶ Spec k`,

`(α_* ℱ)_{Spec K} ⟶ Γ(X_K, ℱ|_{X_K})`,

as a natural transformation in `ℱ`, in two ways: through the strict henselization inside a big
étale site, and germwise, independently of any big étale site. Its Galois equivariance and its
form in every degree are in
`StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/GaloisEquivariantStalkComparison.lean`.

## Main definitions

* `Stacks.Frobenius.fieldGeometricPoint` — the geometric point `Spec K ⟶ Spec k`.
* `Stacks.Frobenius.fibreSectionsComparisonAb` — the degree-zero comparison of Stacks 0GIX through
  the strict henselization.
* `Stacks.Frobenius.fibreComparisonNatTrans` — the same natural transformation, built from the
  base's germwise `Stacks.Frobenius.fibreComparison`.

## Main results

* `Stacks.Frobenius.fibreSectionsComparisonAb_app` — the components of the comparison through the
  strict henselization are the germwise comparisons.

## Implementation notes

The two comparisons are `@[no_expose]`: a module importing this one sees constants without values,
and reaches the bodies through the defining equations `fibreSectionsComparisonAb_def` and
`fibreComparisonNatTrans_def`. Both are assembled from definitions of the base in the vocabulary
of the geometric fibre and the strict henselization, and the kernel, when comparing the right
derived functors they induce, otherwise unfolds them, which does not terminate within the budget;
they have a module of their own so that their bodies are hidden from
`GaloisEquivariantStalkComparison`, where those comparisons are made.

## References

* [Stacks Project, Tag 03Q9](https://stacks.math.columbia.edu/tag/03Q9)
* [Stacks Project, Tag 0GIX](https://stacks.math.columbia.edu/tag/0GIX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

universe u

namespace Stacks.Frobenius

section DegreeZero

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
  (X : Over (Spec (.of k))) (B : BigEtaleSite.{u}) (hS : B.Contains (Spec (.of k)))

/-- The geometric point `Spec K ⟶ Spec k` of `Spec k`, its morphism being the structure morphism
`specAlgebraMap k K` on the nose. -/
abbrev fieldGeometricPoint : GeometricPoint (Spec (.of k)) where
  residueField := K
  hom := specAlgebraMap k K

/-- **The degree-zero comparison.** The map `(α_* F)_{Spec K} ⟶ Γ(X_K, F|_{X_K})` of Stacks 0GIX:
the canonical map from the stalk to sections over the base change to the strict henselization,
followed by restriction along `X_K ⟶ X ×_{Spec k} Spec 𝒪^{sh}`.

Its body is not exported (`@[no_expose]`): it is stated in the vocabulary of `X_K` but built in
that of the geometric fibre and the strict henselization, and a kernel check which unfolds it while
comparing the right derived functors it induces does not terminate inside the budget.
`Stacks.Frobenius.fibreSectionsComparisonAb_def` is its defining equation. -/
@[no_expose]
def fibreSectionsComparisonAb :
    smallEtalePushforwardAb X.hom ⋙ smallEtaleStalkAb (specAlgebraMap k K) ⟶
      smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K)) ⋙
        Sheaf.Γ (smallEtaleTopology (fieldBaseChange X K)) Ab.{u + 1} :=
  pushforwardStalkToStrictHenselizationSectionsAb B hS X.hom (fieldGeometricPoint K) ≫
    Functor.whiskerLeft
      (smallEtalePullbackAb
        (strictHenselizationBaseChangeToSource B hS X.hom (fieldGeometricPoint K)))
      (smallEtaleGlobalSectionsRestrictionAb
        (geometricFibreToStrictHenselizationBaseChange B hS X.hom (fieldGeometricPoint K))) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (geometricFibrePullbackAbCompIso B hS X.hom (fieldGeometricPoint K)).hom
      (Sheaf.Γ (smallEtaleTopology (geometricFibre X.hom (fieldGeometricPoint K))) Ab.{u + 1})

/-- The defining equation of `Stacks.Frobenius.fibreSectionsComparisonAb`: the canonical map from
the stalk to sections over the base change to the strict henselization, followed by restriction to
the geometric fibre. -/
theorem fibreSectionsComparisonAb_def :
    fibreSectionsComparisonAb K X B hS =
      (pushforwardStalkToStrictHenselizationSectionsAb B hS X.hom (fieldGeometricPoint K) ≫
          Functor.whiskerLeft
            (smallEtalePullbackAb
              (strictHenselizationBaseChangeToSource B hS X.hom (fieldGeometricPoint K)))
            (smallEtaleGlobalSectionsRestrictionAb
              (geometricFibreToStrictHenselizationBaseChange B hS X.hom
                (fieldGeometricPoint K))) ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight
            (geometricFibrePullbackAbCompIso B hS X.hom (fieldGeometricPoint K)).hom
            (Sheaf.Γ (smallEtaleTopology (geometricFibre X.hom (fieldGeometricPoint K)))
              Ab.{u + 1}) :
        smallEtalePushforwardAb X.hom ⋙ smallEtaleStalkAb (specAlgebraMap k K) ⟶
          smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K)) ⋙
            Sheaf.Γ (smallEtaleTopology (fieldBaseChange X K)) Ab.{u + 1}) :=
  (rfl)

/-- The lift of `X_K` into the base change of an étale neighbourhood, through the strict
henselization, is the morphism `fibreLift`. -/
theorem geometricFibreToStrictHenselizationBaseChange_comp_etaleLift (W : (Spec (.of k)).Etale)
    (u : (Scheme.pointSmallEtale (specAlgebraMap k K)).fiber.obj W) :
    geometricFibreToStrictHenselizationBaseChange B hS X.hom (fieldGeometricPoint K) ≫
        strictHenselizationBaseChangeEtaleLift B hS X.hom (fieldGeometricPoint K) W u =
      fibreLift K X W u := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (geometricFibreToStrictHenselizationBaseChange B hS X.hom
      (fieldGeometricPoint K) ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ strictHenselizationNeighborhoodLift B (Spec (.of k)) hS
      (fieldGeometricPoint K) W u) (pullback.lift_snd _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (geometricFibreToPoint X.hom (fieldGeometricPoint K) ≫ ·)
      (geometricPointToStrictHenselization_comp_neighborhoodLift B (Spec (.of k)) hS
        (fieldGeometricPoint K) W u)).trans ?_
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (geometricFibreToStrictHenselizationBaseChange B hS X.hom
      (fieldGeometricPoint K) ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm

variable (F : Sheaf (smallEtaleTopology X.left) Ab.{u + 1})

/-- **On germs the degree-zero comparison is restriction to the geometric fibre.** -/
theorem toPresheafFiber_comp_fibreSectionsComparisonAb (W : (Spec (.of k)).Etale)
    (u : (Scheme.pointSmallEtale (specAlgebraMap k K)).fiber.obj W) :
    (Scheme.pointSmallEtale (specAlgebraMap k K)).toPresheafFiber W u
          ((sheafToPresheaf _ _).obj ((smallEtalePushforwardAb X.hom).obj F)) ≫
        (fibreSectionsComparisonAb K X B hS).app F =
      fibreGerm K X F W u := by
  rw [fibreSectionsComparisonAb_def]
  have h1 := pushforwardStalkToStrictHenselizationSectionsAb_toPresheafFiber B hS X.hom
    (fieldGeometricPoint K) W u F
  have h2 := smallEtaleSectionsPullbackAb_comp_base
    (strictHenselizationBaseChangeToSource B hS X.hom (fieldGeometricPoint K))
    (geometricFibreToStrictHenselizationBaseChange B hS X.hom (fieldGeometricPoint K))
    ((smallEtaleBaseChange X.hom).obj W)
    (strictHenselizationBaseChangeEtaleLift B hS X.hom (fieldGeometricPoint K) W u)
    (by exact pullback.lift_snd _ _ _)
    (by rw [Category.assoc]; exact congrArg _ (pullback.lift_snd _ _ _))
  have h3 := smallEtaleSectionsPullbackAb_congr_base ((smallEtaleBaseChange X.hom).obj W)
    (geometricFibreToStrictHenselizationBaseChange_comp_toSource B hS X.hom
      (fieldGeometricPoint K))
    (geometricFibreToStrictHenselizationBaseChange_comp_etaleLift K X B hS W u)
    (by rw [Category.assoc]; exact congrArg _ (pullback.lift_snd _ _ _))
    (fibreLift_comp_hom K X W u)
  have key : Functor.whiskerLeft
        (smallEtalePullbackAb
          (strictHenselizationBaseChangeToSource B hS X.hom (fieldGeometricPoint K)))
        (smallEtaleGlobalSectionsRestrictionAb
          (geometricFibreToStrictHenselizationBaseChange B hS X.hom (fieldGeometricPoint K))) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        (geometricFibrePullbackAbCompIso B hS X.hom (fieldGeometricPoint K)).hom
        (Sheaf.Γ (smallEtaleTopology (geometricFibre X.hom (fieldGeometricPoint K)))
          Ab.{u + 1}) =
      Functor.whiskerLeft
        (smallEtalePullbackAb
          (strictHenselizationBaseChangeToSource B hS X.hom (fieldGeometricPoint K)))
        (smallEtaleGlobalSectionsRestrictionAb
          (geometricFibreToStrictHenselizationBaseChange B hS X.hom (fieldGeometricPoint K))) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        (smallEtalePullbackAbCompIso
          (geometricFibreToStrictHenselizationBaseChange B hS X.hom (fieldGeometricPoint K))
          (strictHenselizationBaseChangeToSource B hS X.hom (fieldGeometricPoint K))).hom
        (Sheaf.Γ (smallEtaleTopology (geometricFibre X.hom (fieldGeometricPoint K)))
          Ab.{u + 1}) ≫
      Functor.whiskerRight
        (eqToIso (congrArg (fun m : geometricFibre X.hom (fieldGeometricPoint K) ⟶ X.left =>
          smallEtalePullbackAb m)
          (geometricFibreToStrictHenselizationBaseChange_comp_toSource B hS X.hom
            (fieldGeometricPoint K)))).hom
        (Sheaf.Γ (smallEtaleTopology (geometricFibre X.hom (fieldGeometricPoint K)))
          Ab.{u + 1}) := by
    rw [geometricFibrePullbackAbCompIso_hom, Functor.whiskerRight_comp]
    rfl
  rw [h2] at h3
  simp only [Category.assoc] at h3
  rw [← key] at h3
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1).trans ?_
  exact (congrArg (fun φ => NatTrans.app φ F) h3).symm

/-- The degree-zero comparison is the comparison `fibreComparison` built germwise. -/
theorem fibreSectionsComparisonAb_app :
    (fibreSectionsComparisonAb K X B hS).app F = fibreComparison K X F :=
  (Scheme.pointSmallEtale (specAlgebraMap k K)).presheafFiber_hom_ext fun W u =>
    (toPresheafFiber_comp_fibreSectionsComparisonAb K X B hS F W u).trans
      (toPresheafFiber_comp_fibreComparison K X F W u).symm

end DegreeZero

section ComparisonNatTrans

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
  (X : Over (Spec (.of k)))

/-- A big étale site containing `Spec k`. The comparison of Theorem 03Q9 is built inside a big
étale site, but does not depend on it (`Stacks.Frobenius.fibreSectionsComparisonAb_eq`). -/
noncomputable abbrev fieldBigEtaleSite : BigEtaleSite.{u} :=
  BigEtaleSite.ofSet {Spec (.of k)}

/-- The big étale site `Stacks.Frobenius.fieldBigEtaleSite` contains `Spec k`. -/
theorem fieldBigEtaleSite_contains : (fieldBigEtaleSite (k := k)).Contains (Spec (.of k)) :=
  BigEtaleSite.contains_ofSet _ rfl

/-- **The degree-zero comparison of Étale Cohomology, Theorem 03Q9, at `Spec K ⟶ Spec k`, as a
natural transformation.** Its component at `F` is the comparison
`Stacks.Frobenius.fibreComparison` `(α_* F)_{Spec K} ⟶ Γ(X_K, F|_{X_K})`, which restricts the germ
of a section over an étale neighbourhood `W` of `Spec K` along `X_K ⟶ X_W`.

Its body is not exported (`@[no_expose]`), for the reason given at
`Stacks.Frobenius.fibreSectionsComparisonAb`; `Stacks.Frobenius.fibreComparisonNatTrans_def` is its
defining equation, and its components are `Stacks.Frobenius.fibreComparisonNatTrans_app`. -/
@[no_expose]
def fibreComparisonNatTrans :
    smallEtalePushforwardAb X.hom ⋙ smallEtaleStalkAb (specAlgebraMap k K) ⟶
      smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K)) ⋙
        Sheaf.Γ (smallEtaleTopology (fieldBaseChange X K)) Ab.{u + 1} where
  app F := fibreComparison K X F
  naturality {F F'} φ := by
    have h := (fibreSectionsComparisonAb K X fieldBigEtaleSite
      fieldBigEtaleSite_contains).naturality φ
    rwa [fibreSectionsComparisonAb_app, fibreSectionsComparisonAb_app] at h

/-- The defining equation of `Stacks.Frobenius.fibreComparisonNatTrans`: the natural
transformation with components `Stacks.Frobenius.fibreComparison`. -/
theorem fibreComparisonNatTrans_def :
    fibreComparisonNatTrans K X =
      (({ app F := fibreComparison K X F
          naturality {F F'} φ := by
            have h := (fibreSectionsComparisonAb K X fieldBigEtaleSite
              fieldBigEtaleSite_contains).naturality φ
            rwa [fibreSectionsComparisonAb_app, fibreSectionsComparisonAb_app] at h } :
        smallEtalePushforwardAb X.hom ⋙ smallEtaleStalkAb (specAlgebraMap k K) ⟶
          smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K)) ⋙
            Sheaf.Γ (smallEtaleTopology (fieldBaseChange X K)) Ab.{u + 1})) :=
  (rfl)

end ComparisonNatTrans

end Stacks.Frobenius

end
