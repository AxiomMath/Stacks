module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import StacksFrontier.RingTheory.DeRham.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseExteriorSymmetricAlgebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerStalk

/-!
# Exterior powers commute with base change

Let `R` be a commutative ring, `A` a commutative `R`-algebra and `M` an `R`-module. The
comparison

`A ⊗_R ⋀ⁿ_R(M) ≅ ⋀ⁿ_A(A ⊗_R M)`

is Mathlib's `exteriorPower.baseChangeEquiv R M A n`, which needs no flatness hypothesis. This
file adds what is read off it: the `R`-linear map it induces on `⋀ⁿ_R(M)`, the `IsBaseChange`
form of the comparison, its naturality in the algebra `A`, and its `ℤ`-graded spelling.

## Main definitions

* `ExteriorAlgebra.exteriorPowerBaseChangeMap`: the `R`-linear map `⋀ⁿ_R(M) → ⋀ⁿ_A(A ⊗_R M)`,
  `x ↦ exteriorPower.baseChangeEquiv R M A n (1 ⊗ x)`.
* `ExteriorAlgebra.intPieceBaseChange`: the comparison in the `ℤ`-graded spelling.

## Main results

* `ExteriorAlgebra.exteriorPowerBaseChangeMap_ιMulti`: the induced map sends `m₁ ∧ ⋯ ∧ mₙ` to
  `(1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)`.
* `ExteriorAlgebra.isBaseChange_exteriorPowerBaseChangeMap`: the induced map exhibits
  `⋀ⁿ_A(A ⊗_R M)` as the base change of `⋀ⁿ_R(M)`.
* `ExteriorAlgebra.exteriorPowerBaseChange_tmul`: the comparison carries `a ⊗ x` to `a` times the
  image of `x` under the induced map.
* `ExteriorAlgebra.exteriorPowerBaseChange_naturality`: for a ring map `φ : A →+* B` over `R`
  and a `φ`-semilinear map `u : A ⊗_R M → B ⊗_R M` fixing the elements `1 ⊗ m`, the comparisons
  for `A` and for `B` agree, read inside the exterior algebras.

## Implementation notes

**The ℤ-graded reading.** `ExteriorAlgebra.intPiece R M (n : ℤ)` is `⋀[R]^n M` definitionally
for `n ≥ 0` (`ExteriorAlgebra.intPiece_natCast`); `ExteriorAlgebra.intPieceBaseChange` states the
comparison in that spelling, in which the modules on the two sides are syntactically equal.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open scoped TensorProduct

namespace ExteriorAlgebra

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- The `R`-linear map `⋀ⁿ_R(M) → ⋀ⁿ_A(A ⊗_R M)`, `x ↦ 1 ⊗ x` followed by the comparison
`exteriorPower.baseChangeEquiv`. -/
noncomputable def exteriorPowerBaseChangeMap (n : ℕ) :
    ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[A]^n (A ⊗[R] M)) :=
  (exteriorPower.baseChangeEquiv R M A n).toLinearMap.restrictScalars R ∘ₗ
    TensorProduct.mk R A _ 1

theorem exteriorPowerBaseChangeMap_apply (n : ℕ) (x : ↥(⋀[R]^n M)) :
    exteriorPowerBaseChangeMap R A M n x = exteriorPower.baseChangeEquiv R M A n (1 ⊗ₜ[R] x) :=
  rfl

/-- The induced map sends `m₁ ∧ ⋯ ∧ mₙ` to `(1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)`. -/
@[simp]
theorem exteriorPowerBaseChangeMap_ιMulti (n : ℕ) (v : Fin n → M) :
    exteriorPowerBaseChangeMap R A M n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti A n fun i => (1 : A) ⊗ₜ[R] v i := by
  rw [exteriorPowerBaseChangeMap_apply, exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul]

/-- **The `n`-th exterior power of the base change is the base change of the `n`-th exterior
power.** -/
theorem isBaseChange_exteriorPowerBaseChangeMap (n : ℕ) :
    IsBaseChange A (exteriorPowerBaseChangeMap R A M n) :=
  IsBaseChange.of_equiv (exteriorPower.baseChangeEquiv R M A n) fun _ => rfl

/-- The comparison `exteriorPower.baseChangeEquiv` carries `a ⊗ x` to `a` times the image of `x`
under `ExteriorAlgebra.exteriorPowerBaseChangeMap`. -/
theorem exteriorPowerBaseChange_tmul (n : ℕ) (a : A) (x : ↥(⋀[R]^n M)) :
    exteriorPower.baseChangeEquiv R M A n (a ⊗ₜ[R] x) =
      a • exteriorPowerBaseChangeMap R A M n x := by
  rw [exteriorPowerBaseChangeMap_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

/-! ### Naturality in the algebra -/

section Naturality

variable {B : Type*} [CommRing B] [Algebra R B]

/-- **The comparison map is natural in the algebra.** A ring map `φ : A →+* B` over `R`, together
with a `φ`-semilinear map `u` on the base changes of `M` fixing the elements `1 ⊗ m`, carries the
comparison for `A` to the comparison for `B`. -/
theorem powMapₛₗ_exteriorPowerBaseChangeMap (φ : A →+* B)
    (hφ : ∀ r : R, φ (algebraMap R A r) = algebraMap R B r)
    (u : A ⊗[R] M →ₛₗ[φ] B ⊗[R] M) (hu : ∀ m : M, u ((1 : A) ⊗ₜ[R] m) = (1 : B) ⊗ₜ[R] m)
    (n : ℕ) (x : ↥(⋀[R]^n M)) :
    powMapₛₗ n φ u (exteriorPowerBaseChangeMap R A M n x) =
      exteriorPowerBaseChangeMap R B M n x := by
  let G : ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[B]^n (B ⊗[R] M)) :=
    { toFun := fun y => powMapₛₗ n φ u (exteriorPowerBaseChangeMap R A M n y)
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun r y => by
        change powMapₛₗ n φ u (exteriorPowerBaseChangeMap R A M n (r • y)) =
          r • powMapₛₗ n φ u (exteriorPowerBaseChangeMap R A M n y)
        have h1 : exteriorPowerBaseChangeMap R A M n (r • y) =
            (algebraMap R A r) • exteriorPowerBaseChangeMap R A M n y := by
          rw [map_smul, algebraMap_smul]
        rw [h1, map_smulₛₗ, hφ, algebraMap_smul] }
  have hG : G = exteriorPowerBaseChangeMap R B M n := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change powMapₛₗ n φ u (exteriorPowerBaseChangeMap R A M n (exteriorPower.ιMulti R n v)) =
      exteriorPowerBaseChangeMap R B M n (exteriorPower.ιMulti R n v)
    rw [exteriorPowerBaseChangeMap_ιMulti, exteriorPowerBaseChangeMap_ιMulti,
      powMapₛₗ_ιMulti (R := A) (M := A ⊗[R] M) n φ u]
    exact congrArg (exteriorPower.ιMulti B n) (funext fun i => hu (v i))
  exact congrArg (fun k : ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[B]^n (B ⊗[R] M)) => k x) hG

/-- **Naturality of the base-change comparison `exteriorPower.baseChangeEquiv`**, read inside the
exterior algebra of the base change. -/
theorem exteriorPowerBaseChange_naturality (φ : A →+* B)
    (hφ : ∀ r : R, φ (algebraMap R A r) = algebraMap R B r)
    (u : A ⊗[R] M →ₛₗ[φ] B ⊗[R] M) (hu : ∀ m : M, u ((1 : A) ⊗ₜ[R] m) = (1 : B) ⊗ₜ[R] m)
    (n : ℕ) (a : A) (x : ↥(⋀[R]^n M)) :
    mapₛₗ φ u (exteriorPower.baseChangeEquiv R M A n (a ⊗ₜ[R] x) :
        ExteriorAlgebra A (A ⊗[R] M)) =
      (exteriorPower.baseChangeEquiv R M B n (φ a ⊗ₜ[R] x) : ExteriorAlgebra B (B ⊗[R] M)) := by
  rw [exteriorPowerBaseChange_tmul, exteriorPowerBaseChange_tmul, Submodule.coe_smul,
    Submodule.coe_smul, mapₛₗ_smul]
  exact congrArg (fun y : ExteriorAlgebra B (B ⊗[R] M) => φ a • y)
    (congrArg Subtype.val (powMapₛₗ_exteriorPowerBaseChangeMap R A M φ hφ u hu n x))

end Naturality

/-! ### The ℤ-graded spelling -/

/-- The comparison `A ⊗_R ⋀ⁿ_R(M) ≃ₗ[A] ⋀ⁿ_A(A ⊗_R M)` of `exteriorPower.baseChangeEquiv` in the
`ℤ`-graded spelling `ExteriorAlgebra.intPiece`. -/
noncomputable def intPieceBaseChange (n : ℕ) :
    A ⊗[R] ↥(intPiece R M (n : ℤ)) ≃ₗ[A] ↥(intPiece A (A ⊗[R] M) (n : ℤ)) :=
  exteriorPower.baseChangeEquiv R M A n

/-- The `ℤ`-graded comparison carries `a ⊗ x` to `a` times the image of `x` under
`ExteriorAlgebra.exteriorPowerBaseChangeMap`, as elements of the exterior algebra. -/
theorem intPieceBaseChange_tmul (n : ℕ) (a : A) (x : ↥(intPiece R M (n : ℤ))) :
    (intPieceBaseChange R A M n (a ⊗ₜ[R] x) : ExteriorAlgebra A (A ⊗[R] M)) =
      (a • exteriorPowerBaseChangeMap R A M n x : ↥(⋀[A]^n (A ⊗[R] M))) :=
  congrArg Subtype.val (exteriorPowerBaseChange_tmul R A M n a x)

/-- **Naturality in the `ℤ`-graded spelling.** Same statement as
`ExteriorAlgebra.exteriorPowerBaseChange_naturality`, with the comparison written as
`ExteriorAlgebra.intPieceBaseChange`. -/
theorem intPieceBaseChange_naturality {B : Type*} [CommRing B] [Algebra R B] (φ : A →+* B)
    (hφ : ∀ r : R, φ (algebraMap R A r) = algebraMap R B r)
    (u : A ⊗[R] M →ₛₗ[φ] B ⊗[R] M) (hu : ∀ m : M, u ((1 : A) ⊗ₜ[R] m) = (1 : B) ⊗ₜ[R] m)
    (n : ℕ) (a : A) (x : ↥(intPiece R M (n : ℤ))) :
    mapₛₗ φ u (intPieceBaseChange R A M n (a ⊗ₜ[R] x) : ExteriorAlgebra A (A ⊗[R] M)) =
      (intPieceBaseChange R B M n (φ a ⊗ₜ[R] x) : ExteriorAlgebra B (B ⊗[R] M)) :=
  exteriorPowerBaseChange_naturality R A M φ hφ u hu n a x

end ExteriorAlgebra

end
