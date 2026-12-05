module

public import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageAlgebraMorphism

/-!
# The two algebra maps of the kernel pair of a morphism of algebraic spaces

Let `g : Y ⟶ X` be a morphism of algebraic spaces over `S`, `R = Y ×_X Y` its kernel pair with
projections `s, t : R ⟶ Y`, and `h = s ≫ g : R ⟶ X`. This file defines the two `𝒪_X`-algebra maps

`s♯, t♯ : g_* 𝒪_Y ⟶ h_* 𝒪_R`

whose equalizer is the algebra `𝒜` of Stacks 0AGG
(`StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/ProperKernelPairSpec.lean`).

## Main definitions

* `AlgebraicGeometry.Space.kernelPairOver`: the kernel pair `R`, as an algebraic space over `X`.
* `AlgebraicGeometry.Space.kernelPairFstMap`, `AlgebraicGeometry.Space.kernelPairSndMap`: the maps
  `s♯` and `t♯`.

## Implementation notes

`kernelPairFstMap` and `kernelPairSndMap` are `@[no_expose]`: a module importing this one sees
constants without values, and reaches the bodies through the defining equations
`kernelPairFstMap_def` and `kernelPairSndMap_def`. They have a module of their own so that the
kernel does not unfold the direct-image maps when it checks the statements about their equalizer
in `ProperKernelPairSpec` and the files built on it.

## References

* [Stacks Project, Tag 0AGG](https://stacks.math.columbia.edu/tag/0AGG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (g : Y ⟶ X)

/-- The kernel pair `R = Y ×_X Y` of `g`, as an algebraic space over `X` through
`h = s ≫ g`. -/
abbrev kernelPairOver : Over X :=
  Over.mk (pullback.fst g g ≫ g)

/-- The first projection `s : R ⟶ Y`, as a morphism over `X`. -/
def kernelPairFstOver : kernelPairOver g ⟶ Over.mk g :=
  Over.homMk (pullback.fst g g)

/-- The second projection `t : R ⟶ Y`, as a morphism over `X`. -/
def kernelPairSndOver : kernelPairOver g ⟶ Over.mk g :=
  Over.homMk (pullback.snd g g) pullback.condition.symm

/-- The `𝒪_X`-algebra map `s♯ : g_* 𝒪_Y ⟶ h_* 𝒪_R` induced by the first projection. Its body is
not exported (`@[no_expose]`), so that the kernel does not unfold the direct-image map when it
checks statements about the equalizer; `AlgebraicGeometry.Space.kernelPairFstMap_def` is the
defining equation. -/
@[no_expose]
def kernelPairFstMap :
    pushforwardAlgebra B S hS (Over.mk g) ⟶ pushforwardAlgebra B S hS (kernelPairOver g) :=
  pushforwardAlgebraMap B S hS (kernelPairFstOver g)

/-- The defining equation of `AlgebraicGeometry.Space.kernelPairFstMap`: the direct-image map of
the first projection. -/
theorem kernelPairFstMap_def :
    kernelPairFstMap g = pushforwardAlgebraMap B S hS (kernelPairFstOver g) :=
  (rfl)

/-- The `𝒪_X`-algebra map `t♯ : g_* 𝒪_Y ⟶ h_* 𝒪_R` induced by the second projection. Its body is
not exported (`@[no_expose]`); `AlgebraicGeometry.Space.kernelPairSndMap_def` is the defining
equation. -/
@[no_expose]
def kernelPairSndMap :
    pushforwardAlgebra B S hS (Over.mk g) ⟶ pushforwardAlgebra B S hS (kernelPairOver g) :=
  pushforwardAlgebraMap B S hS (kernelPairSndOver g)

/-- The defining equation of `AlgebraicGeometry.Space.kernelPairSndMap`: the direct-image map of
the second projection. -/
theorem kernelPairSndMap_def :
    kernelPairSndMap g = pushforwardAlgebraMap B S hS (kernelPairSndOver g) :=
  (rfl)

end AlgebraicGeometry.Space

end
