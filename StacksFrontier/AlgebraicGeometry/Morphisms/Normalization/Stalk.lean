module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.Algebra
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
public import StacksFrontier.AlgebraicGeometry.NormalizationStalkAmbient.Reduction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.TotalFractionRing
public import StacksFrontier.RingTheory.IntegralClosure.Defs
public import StacksFrontier.RingTheory.MinimalPrimes.Localization
public import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleComponents

/-!
# Stalk of the normalization

Let `X` be a scheme such that every quasi-compact open has finitely many irreducible
components, and let `Xⁿ ⟶ X` be its normalization. This module collects the ring theory and
the localization statements from which the stalks of the pushforward of `𝒪_{Xⁿ}` are computed:
the local rings of `X` have finitely many minimal primes, the stalk of a quasi-compact
quasi-separated pushforward is a localization of its sections over an affine open, and both the
total ring of fractions of the reduction and the integral closure commute with localization.
The identification of the stalk itself with an integral closure, [Stacks, Tag 0C3B], is
`Stacks.NormalizationStalkAmbient.normalizationStalkAlgEquivIntegralClosureFractionRing` and
`Stacks.NormalizationStalkAmbient.normalizationStalkAlgEquivIntegralClosureMinimalPrimes`.

## Main definitions

* `minimalPrimes.reductionFractionRingAlgEquivResidueFieldProduct`: the total ring of fractions
  of the reduction of a ring with finitely many minimal primes, written as the product of the
  residue fields of its minimal primes.

## Main results

* `isFractionRing_localization_of_artinian`: a localization of a ring has for its total ring of
  fractions the localization of the ring's own total ring of fractions, provided the latter is
  Artinian.

The remaining results live in the `AlgebraicGeometry.Scheme` namespace.

* `finite_minimalPrimes_stalk`: the local rings of `X` have finitely many minimal primes.
* `pushforwardStalk_isLocalization`: for an affine open `U` containing `x` and a quasi-compact
  quasi-separated `f : Y ⟶ X`, the stalk at `x` of `f _* 𝒪_Y` is the localization of
  `Γ(Y, f ⁻¹ᵁ U)` at the image of the prime of `x`.
* `fractionRingReductionLocalizationEquiv`: the total ring of fractions of the reduction of a
  localization is the localization of the total ring of fractions of the reduction.
* `integralClosureLocalizationEquiv`: taking the integral closure commutes with localization.

## Implementation notes

The reduction of a ring `A` is represented by `A ⧸ nilradical A`, and the residue field at a
prime `p` by `Ideal.ResidueField p`. The subalgebra form of the integral closure is Mathlib's
`integralClosure`.

## References

* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace minimalPrimes

/-- The total fraction ring of a ring's reduction, written as the product of the residue
fields at the ring's minimal primes. -/
@[no_expose] public noncomputable def reductionFractionRingAlgEquivResidueFieldProduct
    (A : Type*) [CommRing A] (hA : (minimalPrimes A).Finite) :
    letI (p : minimalPrimes A) : p.val.IsPrime := p.property.1.1
    FractionRing (A ⧸ nilradical A) ≃ₐ[A] residueFieldProduct A :=
  Stacks.NormalizationStalkAmbient.fractionRingReductionAlgEquivMinimalPrimeResidueFields A hA

end minimalPrimes

/-- A localization of a ring at a submonoid has for its total ring of fractions the
localization at the image of that submonoid of the total ring of fractions of the ring,
provided the latter is Artinian. -/
public theorem isFractionRing_localization_of_artinian
    {R Q A B : Type*} [CommRing R] [CommRing Q] [CommRing A] [CommRing B]
    [Algebra R Q] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra Q B]
    [IsScalarTower R A B] [IsScalarTower R Q B]
    (M : Submonoid R) [IsLocalization M A] [IsFractionRing R Q]
    [IsLocalization (Algebra.algebraMapSubmonoid Q M) B] [IsArtinianRing Q] :
    IsFractionRing A B := by
  have := IsLocalization.commutes A Q B M (nonZeroDivisors R)
  have : IsArtinianRing B := IsArtinianRing.localization_artinian
    (Algebra.algebraMapSubmonoid Q M) B
  exact IsLocalization.of_le (Algebra.algebraMapSubmonoid A (nonZeroDivisors R))
    (nonZeroDivisors A) (IsLocalization.map_nonZeroDivisors_le M A) fun _ ha =>
      IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (IsLocalization.nonZeroDivisors_le_comap
          (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) B ha)

namespace AlgebraicGeometry.Scheme

/-- The local ring of `X` at `x` has only finitely many minimal primes. -/
public theorem finite_minimalPrimes_stalk (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (x : X) : (minimalPrimes (X.presheaf.stalk x)).Finite := by
  classical
  obtain ⟨U, hU, hxU, hUtop⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let xU : U := ⟨x, hxU⟩
  let R := X.presheaf.obj (.op U)
  have hR : (minimalPrimes R).Finite :=
    finite_minimalPrimes_of_affine_open hX U hU.isoSpec.symm
  have hcomp : (irreducibleComponents (PrimeSpectrum R)).Finite :=
    have := hR.to_subtype
    Set.finite_coe_iff.mp (.of_equiv _ (minimalPrimes.equivIrreducibleComponents R).toEquiv)
  let p := hU.primeIdealOf xU
  have hthrough : (PrimeSpectrum.irreducibleComponentsThrough R p.asIdeal).Finite :=
    hcomp.subset fun _ hC => hC.1
  have : Finite (minimalPrimes (Localization.AtPrime p.asIdeal)) := by
    let e := PrimeSpectrum.irreducibleComponentsThroughEquiv R p.asIdeal
      (Localization.AtPrime p.asIdeal)
    have : Finite ↑(PrimeSpectrum.irreducibleComponentsThrough R p.asIdeal) := hthrough.to_subtype
    exact Finite.of_equiv _ e
  let : Algebra (X.presheaf.obj (.op U)) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk xU
  let : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk xU
  let eLoc : Localization.AtPrime p.asIdeal ≃ₐ[R] X.presheaf.stalk x :=
    IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      (X.presheaf.stalk x)
  let g : X.presheaf.stalk x →+* Localization.AtPrime p.asIdeal :=
    eLoc.toRingEquiv.symm.toRingHom
  change ((⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes).Finite
  have hEq : (⊥ : Ideal (Localization.AtPrime p.asIdeal)).comap g = ⊥ := by
    ext a
    simp [g]
  have hSurj : Function.Surjective g := eLoc.toRingEquiv.symm.surjective
  rw [← hEq, Ideal.comap_minimalPrimes_eq_of_surjective hSurj (⊥ : Ideal _)]
  exact (Set.toFinite _).image (Ideal.comap g)

/-- The stalk at `x` of the pushforward `f _* 𝒪_Y` along a quasi-compact quasi-separated
morphism is the localization of `Γ(Y, f ⁻¹ᵁ U)`, for an affine open `U` containing `x`, at the
image of the complement of the prime corresponding to `x`. -/
public lemma pushforwardStalk_isLocalization {Y X : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] (U : X.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    let F := f.base _* Y.presheaf
    letI : Algebra Γ(Y, f ⁻¹ᵁ U) (F.stalk x) := (F.germ U x hx).hom.toAlgebra
    IsLocalization (((hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl).map (f.app U).hom)
      (F.stalk x) := by
  let F := f.base _* Y.presheaf
  let S := Γ(Y, f ⁻¹ᵁ U)
  let p := hU.primeIdealOf ⟨x, hx⟩
  let : Algebra S (F.stalk x) := (F.germ U x hx).hom.toAlgebra
  have hloc (r : Γ(X, U)) :
      let : Algebra S Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
        (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
      IsLocalization.Away (f.app U r) Γ(Y, f ⁻¹ᵁ X.basicOpen r) := by
    dsimp +instances [F, S]
    rw! (castMode := .all) [f.preimage_basicOpen r]
    exact isLocalization_basicOpen_of_qcqs (f.isCompact_preimage hU.isCompact)
      (f.isQuasiSeparated_preimage hU.isQuasiSeparated) (f.app U r)
  have hpr (r : Γ(X, U)) (hr : x ∈ X.basicOpen r) : r ∈ p.asIdeal.primeCompl := by
    change p ∈ PrimeSpectrum.basicOpen r
    rw [← hU.fromSpec_preimage_basicOpen r]
    change hU.fromSpec p ∈ X.basicOpen r
    rwa [hU.fromSpec_primeIdealOf]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, r, hr, rfl⟩
    change IsUnit ((F.germ U x hx) (f.app U r))
    change IsUnit ((f.c.app (op U) ≫ F.germ U x hx) r)
    rw [← TopCat.Presheaf.stalkFunctor_map_germ]
    let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact (IsLocalization.map_units (X.presheaf.stalk x) ⟨r, hr⟩).map
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.c).hom
  · intro z
    obtain ⟨V, hxV, s, hs⟩ := F.exists_germ_eq z
    obtain ⟨r, hrV, hr⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    let s' : Γ(Y, f ⁻¹ᵁ X.basicOpen r) := F.map (homOfLE hrV).op s
    have hs' : F.germ (X.basicOpen r) x hr s' = z :=
      (F.germ_res_apply (homOfLE hrV) x hr s).trans hs
    let : Algebra S Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
      (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    have := hloc r
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (.powers (f.app U r)) s'
    refine ⟨⟨a, ⟨f.app U r ^ n, ⟨r ^ n, p.asIdeal.primeCompl.pow_mem (hpr r hr) n,
      map_pow _ _ _⟩⟩⟩, ?_⟩
    change z * F.germ U x hx (f.app U r ^ n) = F.germ U x hx a
    rw [← hs', ← F.germ_res_apply (homOfLE (X.basicOpen_le r)) x hr,
      ← F.germ_res_apply (homOfLE (X.basicOpen_le r)) x hr, ← map_mul]
    exact congrArg (F.germ (X.basicOpen r) x hr) ha
  · intro a b hab
    change F.germ U x hx a = F.germ U x hx b at hab
    obtain ⟨V, hxV, i, j, hij⟩ := F.germ_eq x hx hx a b hab
    obtain ⟨r, hrV, hr⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    let : Algebra S Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
      (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    have := hloc r
    have hab' : algebraMap S Γ(Y, f ⁻¹ᵁ X.basicOpen r) a =
        algebraMap S Γ(Y, f ⁻¹ᵁ X.basicOpen r) b := by
      have := congrArg (F.map (homOfLE hrV).op) hij
      change F.map (homOfLE (X.basicOpen_le r)).op a =
        F.map (homOfLE (X.basicOpen_le r)).op b
      simpa only [← CommRingCat.comp_apply, ← Functor.map_comp,
        show i.op ≫ (homOfLE hrV).op = (homOfLE (X.basicOpen_le r)).op from
          Subsingleton.elim _ _,
        show j.op ≫ (homOfLE hrV).op = (homOfLE (X.basicOpen_le r)).op from
          Subsingleton.elim _ _] using this
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := .powers (f.app U r)) hab'
    exact ⟨⟨f.app U r ^ n, ⟨r ^ n, p.asIdeal.primeCompl.pow_mem (hpr r hr) n,
      map_pow _ _ _⟩⟩, hn⟩

/-- The total ring of fractions of the reduction of a localization of `R` at `M`, written as
the localization at the image of `M` of the total ring of fractions of the reduction of `R`. -/
@[no_expose] public noncomputable def fractionRingReductionLocalizationEquiv
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A]
    [IsArtinianRing (FractionRing (R ⧸ _root_.nilradical R))] :
    let S := FractionRing (R ⧸ _root_.nilradical R)
    let L := Localization (Algebra.algebraMapSubmonoid S M)
    letI : Algebra A L := localizationAlgebra M S
    L ≃ₐ[A] FractionRing (A ⧸ _root_.nilradical A) := by
  let R₀ := R ⧸ _root_.nilradical R
  let A₀ := A ⧸ _root_.nilradical A
  let S := FractionRing R₀
  let L := Localization (Algebra.algebraMapSubmonoid S M)
  let M₀ := Algebra.algebraMapSubmonoid R₀ M
  have hn : (_root_.nilradical R).map (algebraMap R A) = _root_.nilradical A := by
    simpa only [_root_.nilradical, Ideal.zero_eq_bot, Ideal.map_bot] using
      IsLocalization.map_radical M A (⊥ : Ideal R)
  let : Algebra R₀ A₀ := Ideal.Quotient.algebraQuotientOfLEComap
    (show _root_.nilradical R ≤ (_root_.nilradical A).comap (algebraMap R A) from
      Ideal.map_le_iff_le_comap.mp hn.le)
  have : IsLocalization M₀ A₀ :=
    IsLocalization.of_surjective M A (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl (by
        rw [Ideal.mk_ker, Ideal.mk_ker]
        exact hn.ge)
  have : IsLocalization (Algebra.algebraMapSubmonoid S M₀) L := by
    change IsLocalization ((M.map (algebraMap R R₀)).map (algebraMap R₀ S)) L
    convert (Localization.isLocalization (M := Algebra.algebraMapSubmonoid S M)) using 1
    ext s
    simp only [Submonoid.mem_map]
    constructor
    · rintro ⟨r₀, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨algebraMap R R₀ r, ⟨r, hr, rfl⟩, rfl⟩
  let : Algebra A₀ L := localizationAlgebra M₀ S
  let : Algebra A L := localizationAlgebra M S
  have : IsScalarTower R A L := isScalarTower_localizationAlgebra M S
  have : IsScalarTower R₀ A₀ L := isScalarTower_localizationAlgebra M₀ S
  have : IsFractionRing A₀ L := isFractionRing_localization_of_artinian (Q := S) M₀
  let e := IsLocalization.algEquiv (nonZeroDivisors A₀) L (FractionRing A₀)
  have ht : (algebraMap A₀ L).comp (algebraMap A A₀) = algebraMap A L := by
    apply IsLocalization.ringHom_ext M
    ext r
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R A L]
    change algebraMap A₀ L (algebraMap R₀ A₀ (Ideal.Quotient.mk _ r)) = _
    rw [← IsScalarTower.algebraMap_apply R₀ A₀ L]
    rfl
  exact AlgEquiv.ofCommutes e.toRingEquiv fun a => by
    change e (algebraMap A L a) = _
    rw [← DFunLike.congr_fun ht a, RingHom.comp_apply, e.commutes]
    rfl

/-- Taking the integral closure commutes with localization: if `C` is the localization at `M`
of a ring `T` identified with the integral closure of `R` in `S`, and `A` and `L` are the
localizations at `M` of `R` and of `S`, then `C` is the integral closure of `A` in `L`. -/
@[no_expose] public noncomputable def integralClosureLocalizationEquiv
    {R A S T C L : Type*} [CommRing R] [CommRing A] [CommRing S]
    [CommRing T] [CommRing C] [CommRing L]
    [Algebra R A] [Algebra R S] [Algebra R T] [Algebra R C] [Algebra R L]
    [Algebra T C] [Algebra A C] [Algebra A L] [Algebra S L]
    [IsScalarTower R T C] [IsScalarTower R A C]
    [IsScalarTower R A L] [IsScalarTower R S L]
    (M : Submonoid R) [IsLocalization M A]
    [IsLocalization (Algebra.algebraMapSubmonoid T M) C]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) L]
    (e : T ≃ₐ[R] integralClosure R S) : C ≃ₐ[A] integralClosure A L := by
  let φ : integralClosure R S →+* integralClosure A L :=
    { toFun := fun s => ⟨algebraMap S L s,
        (s.property.map (IsScalarTower.toAlgHom R S L)).tower_top⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  let : Algebra (integralClosure R S) (integralClosure A L) := φ.toAlgebra
  have : IsScalarTower (integralClosure R S) (integralClosure A L) L :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower R (integralClosure R S) (integralClosure A L) :=
    .of_algebraMap_eq' (by ext r; exact IsScalarTower.algebraMap_apply R S L r)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R S) M)
      (integralClosure A L) := IsLocalization.integralClosure M
  let e' : C ≃ₐ[R] integralClosure A L :=
    IsLocalization.algEquivOfAlgEquiv C (integralClosure A L) e
      (Algebra.algebraMapSubmonoid_map_eq M e.toAlgHom)
  apply AlgEquiv.ofCommutes e'.toRingEquiv
  have h : e'.toRingHom.comp (algebraMap A C) = algebraMap A (integralClosure A L) := by
    apply IsLocalization.ringHom_ext M
    ext r
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R A C,
      ← IsScalarTower.algebraMap_apply R A (integralClosure A L)]
    exact congrArg Subtype.val (e'.commutes r)
  exact DFunLike.congr_fun h

end AlgebraicGeometry.Scheme
