import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

namespace StacksFrontier.FiniteCounting

variable {A B C M : Type*} [AddCommMonoid M]

/-- Push each cell's weight to its image, adding collisions. -/
noncomputable def marginal [Fintype A] (f : A → B) (w : A → M) (b : B) : M := by
  classical
  exact ∑ a, if f a = b then w a else 0

theorem marginal_comp [Fintype A] [Fintype B] (f : A → B) (g : B → C) (w : A → M) :
    marginal g (marginal f w) = marginal (g ∘ f) w := by
  classical
  funext c
  unfold marginal
  calc
    (∑ b : B, if g b = c then ∑ a, if f a = b then w a else 0 else 0) =
        ∑ b : B, ∑ a, if g b = c ∧ f a = b then w a else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : g b = c <;> simp [h]
    _ = ∑ a, ∑ b : B, if g b = c ∧ f a = b then w a else 0 :=
      Finset.sum_comm
    _ = ∑ a, if (g ∘ f) a = c then w a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

theorem marginal_id [Fintype A] (w : A → M) : marginal id w = w := by
  classical
  funext a
  unfold marginal
  simp

theorem marginal_add [Fintype A] (f : A → B) (w v : A → M) :
    marginal f (fun a => w a + v a) = fun b => marginal f w b + marginal f v b := by
  classical
  funext b
  unfold marginal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b <;> simp [h]

theorem marginal_preserves_total [Fintype A] [Fintype B] (f : A → B) (w : A → M) :
    ∑ b, marginal f w b = ∑ a, w a := by
  classical
  unfold marginal
  rw [Finset.sum_comm]
  simp

#print axioms marginal_comp
#print axioms marginal_id
#print axioms marginal_add
#print axioms marginal_preserves_total

end StacksFrontier.FiniteCounting
