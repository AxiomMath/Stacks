module

public import Mathlib.FieldTheory.SeparablyGenerated
public import StacksFrontier.FieldTheory.Separable.Defs

/-!
# Extensions of a perfect field are separable

Every field extension of a perfect field is separable in the sense of
`Algebra.IsTranscendentalSeparable`, transcendental extensions included: a subextension of finite
type has a transcendence basis over which it is separably generated. This is Mathlib's instance
`instIsTranscendentalSeparableOfPerfectField`, which instance search finds, so the file states
nothing of its own.
-/
