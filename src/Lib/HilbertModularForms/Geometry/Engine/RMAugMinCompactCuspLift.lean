module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.RMAugNullCuspBase
public import Lib.HilbertModularForms.Geometry.Engine.RMAugNullCuspStalk
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Concrete Cusp Point and Stalk Lift `ψ` on `rmMinCompactAug X C_aug`

Given a compatible generic-point formal `q`-expansion homomorphism
`qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O)`,
constructs:
1. `rmMinCompactAugCuspSectionHom`: injective ring homomorphism
   `Γ(rmMinCompactAug X C_aug, rmMinCompactAugToNull X C_aug ⁻¹ᵁ V₀) →+*`
   `RMAugDualLatRing P he hn hr O`
   via `D.genMap.normalizationObjIso` and `isIntegrallyClosed_formalRingQ0Lat_of_dvr`.
2. `rmMinCompactAugCuspPoint : rmMinCompactAug X C_aug` lying over `rmAugNullCuspPoint`.
3. `rmMinCompactAugCuspStalkHom` (`ψ`): local injective stalk hom at `rmMinCompactAugCuspPoint`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section AugMinCompactCuspLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Preimage of the principal chart `V₀` under `D.genMap : Spec K(C_aug) ⟶ C0` is `⊤`. -/
theorem genMap_preimage_rmAugC0Bundle_eq_top
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    let : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    (rmAugMinCompactData X C_aug).genMap ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0) = ⊤ := by
  intro _
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  have : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmAugNullClosure X C_aug
  have : Nonempty V₀ := ⟨⟨rmAugNullCuspPoint hιO ζ hζ C0, rmAugNullCuspPoint_mem hιO ζ hζ C0⟩⟩
  have hη : genericPoint C0.scheme.left ∈ V₀ :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀
  have : IsDominant D.π.left := D.dominant_π
  have h_gen : D.π.left (genericPoint D.X_up.left) = genericPoint D.X_lo.left :=
    D.π.left.genericPoint_eq_of_isDominant
  ext z
  refine iff_of_true ?_ trivial
  have hz : z = IsLocalRing.closedPoint C_aug.scheme.left.functionField := Subsingleton.elim _ _
  subst hz
  change D.π.left (C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left)
    (IsLocalRing.closedPoint C_aug.scheme.left.functionField)) ∈ V₀
  rw [Scheme.fromSpecStalk_closedPoint]
  change D.π.left (genericPoint D.X_up.left) ∈ V₀
  rw [h_gen]
  exact hη

/-- Canonical `RingEquiv` identifying `Γ(Spec K(C_aug), D.genMap ⁻¹ᵁ V₀)` with
`C_aug.scheme.left.functionField`. -/
def genMapAppPreimageEquiv
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left] :
    Γ(Spec C_aug.scheme.left.functionField,
        (rmAugMinCompactData X C_aug).genMap ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) ≃+*
      C_aug.scheme.left.functionField :=
  let htop := genMap_preimage_rmAugC0Bundle_eq_top hιO ζ hζ X C_aug
  let e1 : Γ(Spec C_aug.scheme.left.functionField,
      (rmAugMinCompactData X C_aug).genMap ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) ≅
      Γ(Spec C_aug.scheme.left.functionField, ⊤) :=
    (Spec C_aug.scheme.left.functionField).presheaf.mapIso (eqToIso htop.symm).op
  (e1 ≪≫ Scheme.ΓSpecIso C_aug.scheme.left.functionField).commRingCatIsoToRingEquiv

/-- Canonical homomorphism `Γ(C0, V₀) →+* K(C_aug)`. -/
def augC0ToFuncField {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left] :
    Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) →+*
      C_aug.scheme.left.functionField :=
  (genMapAppPreimageEquiv hιO ζ hζ X C_aug).toRingHom.comp
    ((rmAugMinCompactData X C_aug).genMap.app ((rmAugC0Bundle C0).opens (Sum.inl 0))).hom

lemma qExpK_integral_mem_range {R S L : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing L] [IsDomain L] [IsIntegrallyClosed L] (φ : R →+* L) (ψ : S →+* FractionRing L)
    (hcomp : ∀ b : R, ψ (algebraMap R S b) = algebraMap L (FractionRing L) (φ b))
    (a : integralClosure R S) :
    ψ a.1 ∈ Set.range (algebraMap L (FractionRing L)) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := a.2
  have hint : IsIntegral L (ψ a.1) := by
    refine ⟨p.map φ, hp_monic.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have heq : (algebraMap L (FractionRing L)).comp φ = ψ.comp (algebraMap R S) :=
      RingHom.ext fun b ↦ (hcomp b).symm
    rw [heq, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  exact (isIntegrallyClosed_iff (FractionRing L)).mp inferInstance hint

def liftIntegralClosureHom {R S L : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing L] [IsDomain L] [IsIntegrallyClosed L] (φ : R →+* L) (ψ : S →+* FractionRing L)
    (hcomp : ∀ b : R, ψ (algebraMap R S b) = algebraMap L (FractionRing L) (φ b)) :
    integralClosure R S →+* L :=
  have hinj_alg := IsFractionRing.injective L (FractionRing L)
  { toFun a := Classical.choose (qExpK_integral_mem_range φ ψ hcomp a)
    map_one' := hinj_alg <| by
      rw [Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp 1),
        map_one, OneMemClass.coe_one, map_one]
    map_zero' := hinj_alg <| by
      rw [Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp 0),
        map_zero, ZeroMemClass.coe_zero, map_zero]
    map_add' a b := hinj_alg <| by
      rw [map_add,
        Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp (a + b)),
        Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp a),
        Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp b),
        show (↑(a + b) : S) = ↑a + ↑b from rfl, map_add]
    map_mul' a b := hinj_alg <| by
      rw [map_mul,
        Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp (a * b)),
        Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp a),
        Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp b),
        show (↑(a * b) : S) = ↑a * ↑b from rfl, map_mul] }

lemma liftIntegralClosureHom_spec {R S L : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing L] [IsDomain L] [IsIntegrallyClosed L] (φ : R →+* L) (ψ : S →+* FractionRing L)
    (hcomp : ∀ b : R, ψ (algebraMap R S b) = algebraMap L (FractionRing L) (φ b))
    (a : integralClosure R S) :
    algebraMap L (FractionRing L) (liftIntegralClosureHom φ ψ hcomp a) = ψ a.1 :=
  Classical.choose_spec (qExpK_integral_mem_range φ ψ hcomp a)

/-- Given a compatible function-field `q`-expansion `qExpK : K(C_aug) →+* Frac(RMAugDualLatRing)`,
normalizes it over `Γ(C0, V₀)` via `isIntegrallyClosed_formalRingQ0Lat_of_dvr` to produce an
injective ring hom `Γ(rmMinCompactAug, ν ⁻¹ᵁ V₀) →+* RMAugDualLatRing`. -/
def rmMinCompactAugCuspSectionHom
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    Γ(rmMinCompactAug X C_aug,
        (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) →+*
      RMAugDualLatRing P he hn hr O :=
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hU : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let : Algebra Γ(C0.scheme.left, V₀)
      Γ(Spec C_aug.scheme.left.functionField, D.genMap ⁻¹ᵁ V₀) :=
    (D.genMap.app V₀).hom.toAlgebra
  have : IsDomain (RMAugDualLatRing P he hn hr O) := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed (RMAugDualLatRing P he hn hr O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  (liftIntegralClosureHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0)
    (qExpK.comp (genMapAppPreimageEquiv hιO ζ hζ X C_aug).toRingHom) hqExpK).comp
    (D.genMap.normalizationObjIso hU).hom.hom

theorem rmMinCompactAugCuspSectionHom_comp_toNull
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b))
    (b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))) :
    rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK
        ((rmMinCompactAugToNull X C_aug).app ((rmAugC0Bundle C0).opens (Sum.inl 0)) b) =
      rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b := by
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hU : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let : Algebra Γ(C0.scheme.left, V₀)
      Γ(Spec C_aug.scheme.left.functionField, D.genMap ⁻¹ᵁ V₀) :=
    (D.genMap.app V₀).hom.toAlgebra
  have : IsDomain (RMAugDualLatRing P he hn hr O) := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed (RMAugDualLatRing P he hn hr O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  refine IsFractionRing.injective (RMAugDualLatRing P he hn hr O)
    (FractionRing (RMAugDualLatRing P he hn hr O)) ?_
  dsimp only [rmMinCompactAugCuspSectionHom]
  have hs := liftIntegralClosureHom_spec (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0)
    (qExpK.comp (genMapAppPreimageEquiv hιO ζ hζ X C_aug).toRingHom) hqExpK
    ((D.genMap.normalizationObjIso hU).hom ((rmMinCompactAugToNull X C_aug).app V₀ b))
  have happ := D.genMap.fromNormalization_app hU
  have heq : ((D.genMap.normalizationObjIso hU).hom
      ((rmMinCompactAugToNull X C_aug).app V₀ b)).1 = (D.genMap.app V₀).hom b := by
    have hcomp := congrArg (· ≫ (D.genMap.normalizationObjIso hU).hom) happ
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hcomp
    have happ_b := congrArg (fun φ ↦ (φ b).1) hcomp
    exact happ_b
  refine hs.trans ?_
  change qExpK ((genMapAppPreimageEquiv hιO ζ hζ X C_aug) _) = _
  rw [heq]; exact hqExpK b

theorem rmMinCompactAugCuspSectionHom_injective
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    Function.Injective (rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK) := by
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hU : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let : Algebra Γ(C0.scheme.left, V₀)
      Γ(Spec C_aug.scheme.left.functionField, D.genMap ⁻¹ᵁ V₀) :=
    (D.genMap.app V₀).hom.toAlgebra
  have : IsDomain (RMAugDualLatRing P he hn hr O) := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed (RMAugDualLatRing P he hn hr O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  intro x y hxy
  have h1 := liftIntegralClosureHom_spec (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0)
    (qExpK.comp (genMapAppPreimageEquiv hιO ζ hζ X C_aug).toRingHom) hqExpK
    ((D.genMap.normalizationObjIso hU).hom x)
  have h2 := liftIntegralClosureHom_spec (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0)
    (qExpK.comp (genMapAppPreimageEquiv hιO ζ hζ X C_aug).toRingHom) hqExpK
    ((D.genMap.normalizationObjIso hU).hom y)
  have hxy' : algebraMap _ (FractionRing (RMAugDualLatRing P he hn hr O))
      (rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK x) =
      algebraMap _ _ (rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK y) :=
    congrArg (algebraMap _ _) hxy
  change algebraMap _ _ (liftIntegralClosureHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0)
    (qExpK.comp (genMapAppPreimageEquiv hιO ζ hζ X C_aug).toRingHom) hqExpK
    ((D.genMap.normalizationObjIso hU).hom x)) = _ at hxy'
  have hval : ((D.genMap.normalizationObjIso hU).hom x).1 =
      ((D.genMap.normalizationObjIso hU).hom y).1 :=
    (genMapAppPreimageEquiv hιO ζ hζ X C_aug).injective
      (qExpK.injective (h1.symm.trans (hxy'.trans h2)))
  exact (ConcreteCategory.bijective_of_isIso (D.genMap.normalizationObjIso hU).hom).1
    (Subtype.ext hval)

/-- Concrete cusp prime ideal on `ν ⁻¹ᵁ V₀` lying over `rmAugNullCuspPrime`. -/
def rmMinCompactAugCuspPrime
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    PrimeSpectrum Γ(rmMinCompactAug X C_aug,
      (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
  let : IsLocalRing (RMAugDualLatRing P he hn hr O) := isLocalRing_formalRingQ0Lat
  ⟨Ideal.comap (rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK) (maximalIdeal _),
    inferInstance⟩

/-- Concrete cusp point `x_cusp : rmMinCompactAug X C_aug` lying over `rmAugNullCuspPoint`. -/
def rmMinCompactAugCuspPoint
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    rmMinCompactAug X C_aug :=
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let hU : IsAffineOpen ((rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  (hU.preimage (rmMinCompactAugToNull X C_aug)).fromSpec
    (rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK)

/-- Concrete local injective cusp stalk hom `ψ : 𝒪_{M^min_aug, x_cusp} →+* RMAugDualLatRing`. -/
def rmMinCompactAugCuspStalkHom
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    (rmMinCompactAug X C_aug).presheaf.stalk
        (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK) →+*
      RMAugDualLatRing P he hn hr O := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let hU : IsAffineOpen ((rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
  let p_Y := rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK
  let x := rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK
  have hx : x ∈ (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0) := by
    change hV.fromSpec p_Y ∈
      (((rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) : Set _)
    rw [← hV.range_fromSpec]
    exact ⟨p_Y, rfl⟩
  let : Algebra Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk (rmMinCompactAug X C_aug).presheaf ⟨x, hx⟩
  have : IsLocalization p_Y.asIdeal.primeCompl ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    hV.isLocalization_stalk' p_Y hx
  let : IsLocalRing (RMAugDualLatRing P he hn hr O) := isLocalRing_formalRingQ0Lat
  exact IsLocalization.lift (M := p_Y.asIdeal.primeCompl)
    (S := (rmMinCompactAug X C_aug).presheaf.stalk x)
    (g := rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK)
    fun s ↦ notMem_maximalIdeal.mp s.2

end AugMinCompactCuspLift

end Lib.HilbertModularForms.Geometry.Engine
