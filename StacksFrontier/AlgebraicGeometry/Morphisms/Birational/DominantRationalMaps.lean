module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Birational.IrreducibleDominantRat
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericStalkCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.BirationalOpenIso

/-!
# Birationality through birational maps

Two irreducible schemes are *birational* (respectively *`S`-birational*) in the sense of
[Stacks, Tag 0A20] when they are isomorphic in the category of irreducible schemes and dominant
rational maps, `AlgebraicGeometry.IrreducibleDominantRat` (respectively in the category of
irreducible schemes over `S` and dominant `S`-rational maps,
`AlgebraicGeometry.IrreducibleDominantRatOver`). Such an isomorphism is a pair of mutually
inverse dominant (`S`-)rational maps, that is, the library's birational map
`AlgebraicGeometry.Scheme.BirationalMap` (defined over `S` in the sense of
`AlgebraicGeometry.Scheme.BirationalMap.IsOver`).

We show that a birational map (defined over `S`) exists exactly when the schemes have
(`S`-)isomorphic nonempty open subschemes, which is [Stacks, Tag 0BAA], and that its existence
agrees with `AlgebraicGeometry.Scheme.Birational` and `AlgebraicGeometry.Scheme.BirationalOver`,
which are defined through isomorphisms of dense open subschemes.

## Main results

* `AlgebraicGeometry.Scheme.nonempty_birationalMap_iff_birational` and
  `AlgebraicGeometry.Scheme.exists_birationalMap_isOver_iff_birationalOver`: the comparison with
  the library's notions.
* `AlgebraicGeometry.Scheme.nonempty_birationalMap_iff_exists_nonempty_open_iso`: Tag 0BAA (1).
* `AlgebraicGeometry.Scheme.exists_birationalMap_isOver_iff_exists_nonempty_open_iso`:
  Tag 0BAA (2).
* `AlgebraicGeometry.Scheme.exists_birationalMap_isOver_of_isBirational`: the final assertion of
  Tag 0BAC, a birational morphism over `S` of finite type with reduced target, or of finite
  presentation, between irreducible schemes makes them `S`-birational.

## Implementation notes

The 'if' parts of Tag 0BAA are the library's
`AlgebraicGeometry.Scheme.PartialIso.toBirationalMap` and
`AlgebraicGeometry.Scheme.PartialIso.isOver_toBirationalMap`. The 'only if' parts come from
`AlgebraicGeometry.Scheme.PartialMap.exists_partialIso_of_comp_equiv_id`, through Tag 0A20 in
the form of `AlgebraicGeometry.IrreducibleDominantRat.nonempty_iso_iff_birational` and
`AlgebraicGeometry.IrreducibleDominantRatOver.nonempty_iso_iff_birationalOver`.

## References

* [Stacks Project, Tag 0A20](https://stacks.math.columbia.edu/tag/0A20)
* [Stacks Project, Tag 0BAA](https://stacks.math.columbia.edu/tag/0BAA)
* [Stacks Project, Tag 0BAC](https://stacks.math.columbia.edu/tag/0BAC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace Scheme

variable {S X Y : Scheme.{u}}

/-- Two irreducible schemes admit a birational map, a pair of mutually inverse dominant rational
maps, if and only if they admit an isomorphism of dense open subschemes
(`AlgebraicGeometry.Scheme.Birational`). -/
theorem nonempty_birationalMap_iff_birational [IrreducibleSpace X] [IrreducibleSpace Y] :
    Nonempty (X.BirationalMap Y) ↔ Birational X Y :=
  IrreducibleDominantRat.nonempty_iso_iff_nonempty_birationalMap.symm.trans
    IrreducibleDominantRat.nonempty_iso_iff_birational

/-- Two irreducible schemes over `S` admit a birational map defined over `S` if and only if they
admit an isomorphism of dense open subschemes over `S`
(`AlgebraicGeometry.Scheme.BirationalOver`). -/
theorem exists_birationalMap_isOver_iff_birationalOver [X.Over S] [Y.Over S]
    [IrreducibleSpace X] [IrreducibleSpace Y] :
    (∃ f : X.BirationalMap Y, f.IsOver (X ↘ S) (Y ↘ S)) ↔ BirationalOver (X ↘ S) (Y ↘ S) :=
  IrreducibleDominantRatOver.nonempty_iso_iff_exists_birationalMap.symm.trans
    IrreducibleDominantRatOver.nonempty_iso_iff_birationalOver

/-- Two irreducible schemes are birational in the sense of [Stacks, Tag 0A20] (1), that is, there
is a birational map between them (an isomorphism in the category of irreducible schemes and
dominant rational maps), if and only if they have isomorphic nonempty open subschemes. -/
@[stacks 0BAA "(1)"]
theorem nonempty_birationalMap_iff_exists_nonempty_open_iso [IrreducibleSpace X]
    [IrreducibleSpace Y] :
    Nonempty (X.BirationalMap Y) ↔
      ∃ (U : X.Opens) (V : Y.Opens),
        (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧ Nonempty (U.toScheme ≅ V.toScheme) :=
  nonempty_birationalMap_iff_birational.trans birational_iff_exists_nonempty_open_iso

/-- Two irreducible schemes over `S` are `S`-birational in the sense of [Stacks, Tag 0A20] (2),
that is, there is a birational map between them defined over `S` (an isomorphism in the category
of irreducible schemes over `S` and dominant `S`-rational maps), if and only if there are
nonempty opens `U ⊆ X` and `V ⊆ Y` which are isomorphic over `S`. -/
@[stacks 0BAA "(2)"]
theorem exists_birationalMap_isOver_iff_exists_nonempty_open_iso [X.Over S] [Y.Over S]
    [IrreducibleSpace X] [IrreducibleSpace Y] :
    (∃ f : X.BirationalMap Y, f.IsOver (X ↘ S) (Y ↘ S)) ↔
      ∃ (U : X.Opens) (V : Y.Opens),
        (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
          ∃ e : U.toScheme ≅ V.toScheme, e.hom ≫ V.ι ≫ Y ↘ S = U.ι ≫ X ↘ S :=
  exists_birationalMap_isOver_iff_birationalOver.trans
    (birationalOver_iff_exists_nonempty_open_iso _ _)

/-- **Stacks 0BAC**, the final assertion: a birational morphism `f : X ⟶ Y` over `S` between
irreducible schemes, locally of finite type with `Y` reduced or locally of finite presentation,
makes `X` and `Y` `S`-birational in the sense of [Stacks, Tag 0A20] (2): there is a birational
map from `X` to `Y` defined over `S`, that is, an isomorphism in the category of irreducible
schemes over `S` and dominant `S`-rational maps. -/
@[stacks 0BAC "in particular: irreducible X, Y are S-birational in the sense of 0A20"]
theorem exists_birationalMap_isOver_of_isBirational [X.Over S] [Y.Over S] (f : X ⟶ Y)
    [f.IsOver S] [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    [IrreducibleSpace X] [IrreducibleSpace Y] (hf : IsBirational f)
    (hfin : (LocallyOfFiniteType f ∧ IsReduced Y) ∨ LocallyOfFinitePresentation f) :
    ∃ g : X.BirationalMap Y, g.IsOver (X ↘ S) (Y ↘ S) := by
  obtain ⟨p, hp⟩ := birationalOver_of_isBirational (X ↘ S) (Y ↘ S) f hf (comp_over f S) hfin
  exact ⟨p.toBirationalMap, p.isOver_toBirationalMap _ _ hp⟩

end Scheme

end AlgebraicGeometry

end
