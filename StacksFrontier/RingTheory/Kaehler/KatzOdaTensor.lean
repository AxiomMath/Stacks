module

public import StacksFrontier.RingTheory.Kaehler.KatzOdaFunctorial
public import StacksFrontier.Algebra.Module.Projective.Determinant.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange

/-!
# The graded pieces of `Ω^•_{B/R}` as tensor products over `A`

Let `R → A → B` be ring maps with `A → B` formally smooth. The graded pieces of the filtration of
`⋀^• Ω_{B/R}` by the forms pulled back from `A` are, by
`KaehlerDifferential.gradedLeftMul_bijective`, tensor products over `B` with `⋀ᵏ_B(B ⊗_A Ω_{A/R})`.
This file rewrites them as tensor products **over `A`** with `⋀ᵏ_A Ω_{A/R}`, through Mathlib's
comparison `exteriorPower.baseChangeEquiv : B ⊗_A ⋀ᵏ_A M ≅ ⋀ᵏ_B (B ⊗_A M)`:

`⋀ᵏ_A Ω_{A/R} ⊗_A (⋀ᵐ Ω_{B/R} / F^1) ≅ F^k ⋀ᵏ⁺ᵐ Ω_{B/R} / F^{k+1}`,  `a ⊗ [η] ↦ [a ∧ η]`,

which is the shape in which [Stacks, Tag 0FUM] uses them: there the coefficient module
`Ω^k_{A/R}` is fixed and `B` runs over the rings of the members of a Čech covering.

## Main definitions

* `KaehlerDifferential.gradedMul`: the map `a ⊗ [η] ↦ [a ∧ η]` above, `A`-linear.

## Main results

* `KaehlerDifferential.gradedMul_bijective`: it is bijective when `A → B` is formally smooth.

## References

* [Stacks Project, Section 0FMK](https://stacks.math.columbia.edu/tag/0FMK)
* [Stacks Project, Tag 0FUM](https://stacks.math.columbia.edu/tag/0FUM)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace exteriorPower

variable (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M]

/-- Induction on `⋀ᵏ M` from the generators `ιMulti A k m`. -/
private theorem induction_ιMulti {k : ℕ} {P : ⋀[A]^k M → Prop} (x : ⋀[A]^k M)
    (mem : ∀ m, P (ιMulti A k m)) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : A) x, P x → P (c • x)) : P x := by
  refine Submodule.span_induction (fun _ ⟨m, h⟩ => h ▸ mem m) zero (fun x y _ _ => add x y)
    (fun c x _ => smul c x) (?_ : x ∈ Submodule.span A (Set.range (ιMulti A k)))
  rw [ιMulti_span]; trivial

end exteriorPower

namespace KaehlerDifferential

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
  [Algebra R B] [IsScalarTower R A B]

/-- `(⋀ᵏ ι) (1 ⊗ a) = a`, pulled back: the image in `⋀ᵏ_B Ω_{B/R}` of the base change of a form
`a ∈ ⋀ᵏ_A Ω_{A/R}` is its restriction `mapExteriorPower R A B k a`. -/
theorem map_tensorBaseChange_one_tmul (k : ℕ) (a : ⋀[A]^k (Ω[A⁄R])) :
    exteriorPower.map k (mapBaseChange R A B)
        (exteriorPower.baseChangeEquiv A (Ω[A⁄R]) B k (1 ⊗ₜ a)) =
      mapExteriorPower R A B k a := by
  induction a using exteriorPower.induction_ιMulti with
  | mem ω =>
    rw [exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, exteriorPower.map_apply_ιMulti,
      mapExteriorPower_ιMulti]
    congr 1
    funext i
    simp [mapBaseChange_tmul]
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul c x hx =>
    rw [TensorProduct.tmul_smul, ← algebraMap_smul B c ((1 : B) ⊗ₜ[A] x), map_smul, map_smul, hx,
      map_smul, algebraMap_smul]

/-- The rearrangement `⋀ᵏ_A Ω_{A/R} ⊗_A Q ≅ ⋀ᵏ_B (B ⊗_A Ω_{A/R}) ⊗_B Q` for a `B`-module `Q`. -/
noncomputable def gradedMulAux (k : ℕ) (Q : Type u) [AddCommGroup Q] [Module B Q] [Module A Q]
    [IsScalarTower A B Q] :
    ⋀[A]^k (Ω[A⁄R]) ⊗[A] Q ≃ₗ[A] ⋀[B]^k (B ⊗[A] Ω[A⁄R]) ⊗[B] Q :=
  TensorProduct.comm A _ Q ≪≫ₗ
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B B Q
        (⋀[A]^k (Ω[A⁄R]))).symm.restrictScalars A ≪≫ₗ
      ((TensorProduct.comm B Q (B ⊗[A] ⋀[A]^k (Ω[A⁄R]))).restrictScalars A ≪≫ₗ
        (LinearEquiv.rTensor Q
          (exteriorPower.baseChangeEquiv A (Ω[A⁄R]) B k)).restrictScalars A))

omit [Algebra R B] [IsScalarTower R A B] in
/-- `gradedMulAux` sends `a ⊗ q` to `exteriorPower.baseChangeEquiv (1 ⊗ a) ⊗ q`. -/
theorem gradedMulAux_tmul (k : ℕ) (Q : Type u) [AddCommGroup Q] [Module B Q] [Module A Q]
    [IsScalarTower A B Q] (a : ⋀[A]^k (Ω[A⁄R])) (q : Q) :
    gradedMulAux R A B k Q (a ⊗ₜ q) =
      exteriorPower.baseChangeEquiv A (Ω[A⁄R]) B k (1 ⊗ₜ a) ⊗ₜ q := by
  simp [gradedMulAux]

/-- **The graded pieces as tensor products over `A`**: `a ⊗ [η] ↦ [a ∧ η]`,
`⋀ᵏ_A Ω_{A/R} ⊗_A (⋀ᵐ Ω_{B/R} / F^1) ⟶ F^k ⋀ⁿ Ω_{B/R} / F^{k+1}` for `k + m = n`. -/
noncomputable def gradedMul {k m n : ℕ} (h : k + m = n) :
    ⋀[A]^k (Ω[A⁄R]) ⊗[A] exteriorPower.wedgeZeroGraded (mapBaseChange R A B) m →ₗ[A]
      exteriorPower.wedgeGraded (mapBaseChange R A B) k n :=
  ((exteriorPower.gradedLeftMul (mapBaseChange R A B) h).restrictScalars A).comp
    (gradedMulAux R A B k _).toLinearMap

/-- `gradedMul` sends `a ⊗ q` to `gradedLeftMul (baseChangeEquiv (1 ⊗ a) ⊗ q)`. -/
theorem gradedMul_tmul {k m n : ℕ} (h : k + m = n) (a : ⋀[A]^k (Ω[A⁄R]))
    (q : exteriorPower.wedgeZeroGraded (mapBaseChange R A B) m) :
    gradedMul R A B h (a ⊗ₜ q) = exteriorPower.gradedLeftMul (mapBaseChange R A B) h
      (exteriorPower.baseChangeEquiv A (Ω[A⁄R]) B k (1 ⊗ₜ a) ⊗ₜ q) := by
  rw [gradedMul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, gradedMulAux_tmul]
  rfl

/-- **`⋀ᵏ_A Ω_{A/R} ⊗_A gr^0 ≅ gr^k`** for `A → B` formally smooth. -/
theorem gradedMul_bijective [Algebra.FormallySmooth A B] {k m n : ℕ} (h : k + m = n) :
    Function.Bijective (gradedMul R A B h) :=
  (gradedLeftMul_bijective R A B h).comp (gradedMulAux R A B k _).bijective

end KaehlerDifferential
