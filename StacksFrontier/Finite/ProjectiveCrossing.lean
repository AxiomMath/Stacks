import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Projective seam changes act on every marked point, including infinity
represented by a nonzero point with second coordinate zero. None of the
algebraic identities declare a motion, a braid relation, or a knot isotopy. -/
noncomputable section
namespace StacksFrontier.ProjectiveCrossing

abbrev Point (K : Type*) := K × K
structure Chart (K : Type*) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type*} [Field K]
def Chart.det (M : Chart K) := M.a*M.d-M.b*M.c
def Chart.act (M : Chart K) (x : Point K) : Point K :=
  (M.a*x.1+M.b*x.2, M.c*x.1+M.d*x.2)

def Chart.comp (M N : Chart K) : Chart K :=
  ⟨M.a*N.a+M.b*N.c, M.a*N.b+M.b*N.d, M.c*N.a+M.d*N.c, M.c*N.b+M.d*N.d⟩

def wedge (x y : Point K) : K := x.1*y.2-x.2*y.1

theorem compose_transport (M N : Chart K) (x : Point K) :
    (M.comp N).act x = M.act (N.act x) := by
  ext <;> simp [Chart.comp, Chart.act] <;> ring

theorem wedge_transport (M : Chart K) (x y : Point K) :
    wedge (M.act x) (M.act y) = M.det * wedge x y := by
  unfold wedge Chart.act Chart.det
  ring

theorem collision_iff (M : Chart K) (h : M.det ≠ 0) (x y : Point K) :
    wedge (M.act x) (M.act y) = 0 ↔ wedge x y = 0 := by
  rw [wedge_transport, mul_eq_zero]
  simp [h]

def ratio (x y z w : Point K) : K := wedge x z * wedge y w / (wedge x w * wedge y z)

/-- Determinant factors all cancel; the actual ratio uses a nonzero
denominator (rather than relying on Lean's totalized division at zero). -/
theorem ratio_invariant (M : Chart K) (h : M.det ≠ 0) (x y z w : Point K)
    (h₁ : wedge x w ≠ 0) (h₂ : wedge y z ≠ 0) :
    ratio (M.act x) (M.act y) (M.act z) (M.act w) = ratio x y z w := by
  simp only [ratio, wedge_transport]
  field_simp

def Chart.affine (M : Chart K) (z : K) : K := (M.a*z+M.b)/(M.c*z+M.d)

/-- When both points stay in the affine chart, a pole can change the
conditioning of a separation without changing a projective collision. -/
theorem affine_gap (M : Chart K) (z w : K)
    (hz : M.c * z + M.d ≠ 0) (hw : M.c * w + M.d ≠ 0) :
    M.affine z - M.affine w = M.det*(z-w)/((M.c*z+M.d)*(M.c*w+M.d)) := by
  unfold Chart.affine Chart.det
  rw [div_sub_div _ _ hz hw]
  congr 1
  ring


def scale (t : K) (x : Point K) : Point K := (t*x.1,t*x.2)

theorem wedge_scale (r s : K) (x y : Point K) :
    wedge (scale r x) (scale s y) = r*s*wedge x y := by
  unfold wedge scale
  ring

theorem ratio_independent_representatives (r s t u : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (x y z w : Point K) (h₁ : wedge x w ≠ 0) (h₂ : wedge y z ≠ 0) :
    ratio (scale r x) (scale s y) (scale t z) (scale u w) = ratio x y z w := by
  simp only [ratio, wedge_scale]
  field_simp

/-- The exact gain of a calibrated affine seam. A pole enters the denominator
explicitly; it cannot be silently hidden by normalizing coordinates. -/
theorem affine_norm_gap (M : Chart ℂ) (z w : ℂ)
    (hz : M.c * z + M.d ≠ 0) (hw : M.c * w + M.d ≠ 0) :
    ‖M.affine z - M.affine w‖ =
      ‖M.det‖ * ‖z-w‖ / (‖M.c*z+M.d‖ * ‖M.c*w+M.d‖) := by
  rw [affine_gap M z w hz hw, norm_div, norm_mul, norm_mul]

/-- For a two-time/two-variable kernel, a nonzero minor certifies a
different obstruction: failure of row×column factorization. -/
theorem rectangular_minor_obstructs_factors {A B : Type*} (W : A → B → K)
    (x y : A) (z w : B)
    (minor : W x z * W y w ≠ W x w * W y z) :
    ¬ ∃ (f : A → K) (g : B → K), ∀ a b, W a b = f a * g b := by
  rintro ⟨f,g,hh⟩
  apply minor
  simp_rw [hh]
  ring

/-- Positive half twist in an affine plane; t is measured in half-turns. -/
def twist (z w : ℂ) (t : ℝ) : Point ℂ :=
  let m := (z+w)/2
  let r := Complex.exp ((t : ℂ) * ((Real.pi : ℂ)*Complex.I))
  (m + r*((z-w)/2), m - r*((z-w)/2))

theorem twist_separation (z w : ℂ) (t : ℝ) :
    (twist z w t).1 - (twist z w t).2 =
      Complex.exp ((t : ℂ) * ((Real.pi : ℂ)*Complex.I)) * (z-w) := by
  unfold twist
  ring

theorem twist_no_collision (z w : ℂ) (ne : z ≠ w) (t : ℝ) :
    (twist z w t).1 ≠ (twist z w t).2 := by
  apply sub_ne_zero.mp
  rw [twist_separation]
  exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr ne)

theorem half_twist_swaps (z w : ℂ) : twist z w 1 = (w,z) := by
  ext <;> simp [twist, Complex.exp_pi_mul_I] <;> ring

/-- The square removes endpoint order but retains the circular path of
the discriminant. This states the path exactly, not an inferred knot type. -/
theorem twist_discriminant (z w : ℂ) (t : ℝ) :
    ((twist z w t).1 - (twist z w t).2)^2 =
      Complex.exp (2*(t : ℂ)*((Real.pi : ℂ)*Complex.I)) * (z-w)^2 := by
  rw [twist_separation, mul_pow, pow_two (Complex.exp _), ← Complex.exp_add]
  congr 2
  ring

end StacksFrontier.ProjectiveCrossing

#print axioms StacksFrontier.ProjectiveCrossing.compose_transport
#print axioms StacksFrontier.ProjectiveCrossing.wedge_transport
#print axioms StacksFrontier.ProjectiveCrossing.collision_iff
#print axioms StacksFrontier.ProjectiveCrossing.ratio_invariant
#print axioms StacksFrontier.ProjectiveCrossing.affine_gap
#print axioms StacksFrontier.ProjectiveCrossing.rectangular_minor_obstructs_factors
#print axioms StacksFrontier.ProjectiveCrossing.twist_separation
#print axioms StacksFrontier.ProjectiveCrossing.twist_no_collision
#print axioms StacksFrontier.ProjectiveCrossing.half_twist_swaps
#print axioms StacksFrontier.ProjectiveCrossing.twist_discriminant
#print axioms StacksFrontier.ProjectiveCrossing.wedge_scale
#print axioms StacksFrontier.ProjectiveCrossing.ratio_independent_representatives
#print axioms StacksFrontier.ProjectiveCrossing.affine_norm_gap
