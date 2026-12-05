module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import StacksCore.Tactic.EgaSgaAttribute

@[expose] public section

/-!
# Base change of submodules

Lemmas about `Submodule.baseChange` along an algebra `A → B`: base change of `I • ⊤` for an
ideal `I`, base change of multiplication by a scalar, and the fact that flat base change commutes
with intersections of submodules. Monotonicity, compatibility with suprema, with `Submodule.map`
and with `LinearMap.range` are Mathlib's `Submodule.baseChange_mono`, `Submodule.baseChange_iSup`,
`Submodule.baseChange_map` and `LinearMap.range_baseChange`.
-/

open scoped TensorProduct

namespace ArtinReesBaseChange

/-- For `a ∈ J`, the multiple `a • z` of any `z : B ⊗[A] N` lies in the base change of `J • ⊤`. -/
theorem smul_mem_baseChange {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (J : Ideal A) (a : A) (ha : a ∈ J) (z : B ⊗[A] N) :
    a • z ∈ Submodule.baseChange B (J • (⊤ : Submodule A N)) := by
  induction z using TensorProduct.inductionOn with
  | tmul b n =>
      rw [← TensorProduct.tmul_smul]
      exact Submodule.tmul_mem_baseChange_of_mem b (Submodule.smul_mem_smul ha Submodule.mem_top)
  | add x y hx hy =>
      rw [smul_add]
      exact (Submodule.baseChange B _).add_mem hx hy

/-- For the extension `J.map (algebraMap A B)` of `J`, its action on `⊤ : Submodule B (B ⊗[A] N)`
equals the base change of `J • ⊤`. -/
theorem ideal_smul_top {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (J : Ideal A) :
    (Ideal.map (algebraMap A B) J) • (⊤ : Submodule B (B ⊗[A] N))
      = Submodule.baseChange B (J • (⊤ : Submodule A N)) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro b' hb' z _
    have hspan : Ideal.map (algebraMap A B) J = Ideal.span ((algebraMap A B) '' J) := rfl
    rw [hspan] at hb'
    induction hb' using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        rw [algebraMap_smul]
        exact smul_mem_baseChange J a ha z
    | zero => simp
    | add x y _ _ ihx ihy =>
        rw [add_smul]
        exact (Submodule.baseChange B _).add_mem ihx ihy
    | smul b x _ ih =>
        rw [smul_assoc]
        exact (Submodule.baseChange B _).smul_mem b ih
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    intro w hw
    simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr n _
      change (TensorProduct.mk A B N 1) (r • n) ∈ _
      rw [map_smul, ← algebraMap_smul B r ((TensorProduct.mk A B N 1) n)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
    · intro x y hx hy
      rw [map_add]
      exact (Ideal.map (algebraMap A B) J • (⊤ : Submodule B (B ⊗[A] N))).add_mem hx hy

/-- The range of `p.subtype.baseChange B` is `p.baseChange B`. -/
theorem range_subtype_baseChange {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (p : Submodule A N) :
    LinearMap.range (LinearMap.baseChange B p.subtype) = Submodule.baseChange B p := by
  rfl

/-- The base change of multiplication by a scalar `a : A` is multiplication by its image in `B`. -/
theorem baseChange_smul_id {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (a : A) :
    LinearMap.baseChange B (a • (LinearMap.id : M →ₗ[A] M)) =
      (algebraMap A B a) • (LinearMap.id : B ⊗[A] M →ₗ[B] B ⊗[A] M) := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
      simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def]
      rw [TensorProduct.smul_tmul]
  | add x y hx hy => simp

/-- For a flat `A`-algebra `B`, base change commutes with intersections of submodules: write
`p ⊓ q` as the image of `q.comap p.subtype` and use Mathlib's `Submodule.baseChange_comap`. -/
@[ega "0 6.1.3" "special case"]
theorem baseChange_inf {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [AddCommGroup N] [Module A N] (p q : Submodule A N) :
    Submodule.baseChange B (p ⊓ q)
      = Submodule.baseChange B p ⊓ Submodule.baseChange B q := by
  rw [← Submodule.map_comap_subtype p q, Submodule.baseChange_map, Submodule.baseChange_comap,
    Submodule.map_comap_eq, LinearMap.range_baseChange, Submodule.range_subtype]

end ArtinReesBaseChange
