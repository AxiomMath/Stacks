module

import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import StacksCore.Tactic.StacksAttribute

/-!
# Tensor, symmetric and exterior algebras commute with base change

Let `R` be a commutative semiring, `A` a commutative `R`-algebra and `M` an `R`-module (rings
and an additive group for the exterior algebra). Forming the tensor, symmetric and exterior
algebras commutes with base change along `R → A`, sending `ι (a ⊗ₜ m)` to `a ⊗ₜ ι m`.

Taking `A = S⁻¹R` (any `A` with `IsLocalization S A`) gives Stacks 0C6F: `A ⊗[R] M` is a model of
`S⁻¹M` by `IsLocalization.tensorProduct_isLocalizedModule`, and `A ⊗[R] B` is the localization of
an `R`-algebra `B`.

For the exterior algebra, 0C6F (3), the comparison is Mathlib's `ExteriorAlgebra.baseChangeEquiv`,
which is registered here.
-/

@[expose] public section

open scoped TensorProduct

section Semiring

variable (R : Type*) [CommSemiring R] (A : Type*) [CommSemiring A] [Algebra R A]
    (M : Type*) [AddCommMonoid M] [Module R M]

/-- The tensor algebra of a base change is isomorphic to the base change of the tensor
algebra, sending `ι (1 ⊗ₜ m)` to `1 ⊗ₜ ι m`.
Taking `A = S⁻¹R` gives compatibility with localization. -/
@[stacks 0C6F "(1)"]
theorem TensorAlgebra.exists_algEquiv_baseChange :
    ∃ e : TensorAlgebra A (A ⊗[R] M) ≃ₐ[A] A ⊗[R] TensorAlgebra R M,
      ∀ m : M, e (ι A (1 ⊗ₜ[R] m)) = 1 ⊗ₜ[R] ι R m :=
  ⟨.ofAlgHom (lift A ((ι R).baseChange A))
      (AlgHom.liftEquiv R A _ _ (lift R ((ι A).restrictScalars R ∘ₗ TensorProduct.mk R A M 1)))
      (by ext; simp) (by ext; simp), fun m => by simp⟩

/-- The symmetric algebra of a base change is isomorphic to the base change of the symmetric
algebra, sending `ι (1 ⊗ₜ m)` to `1 ⊗ₜ ι m`.
Taking `A = S⁻¹R` gives compatibility with localization. -/
@[stacks 0C6F "(2)"]
theorem SymmetricAlgebra.exists_algEquiv_baseChange :
    ∃ e : SymmetricAlgebra A (A ⊗[R] M) ≃ₐ[A] A ⊗[R] SymmetricAlgebra R M,
      ∀ m : M, e (ι A (A ⊗[R] M) (1 ⊗ₜ[R] m)) = 1 ⊗ₜ[R] ι R M m :=
  ⟨.ofAlgHom (lift ((ι R M).baseChange A))
      (AlgHom.liftEquiv R A _ _
        (lift ((ι A (A ⊗[R] M)).restrictScalars R ∘ₗ TensorProduct.mk R A M 1)))
      (by ext; simp) (by ext; simp), fun m => by simp⟩

end Semiring

add_to_stacks 0C6F "(3)" ExteriorAlgebra.baseChangeEquiv
