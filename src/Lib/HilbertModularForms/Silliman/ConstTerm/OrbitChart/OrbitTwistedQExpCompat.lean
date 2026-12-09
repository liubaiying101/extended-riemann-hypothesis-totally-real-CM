module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFormAlgebraicity
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSpeiserDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# `OrbitTwistedField` `q`-Expansion Compatibility (`OrbitTwistedQExpCompat`)

1. `CompatQFrac` & `td_qExpO_compat`: extends `qd_qExp_toFrac_compat_chart` to all of
   `OrbitTwistedField M 𝔫 c₀`.
2. `compatQFrac_eq_div`: identifies a formal `q`-series fraction with `Q₁ / Q₂` whenever the
   matching meromorphic function equals `f₁ / f₂` for convergent `q`-series `Q₁, Q₂`.
3. `orbitTwistedToFracℂ_zero_of_linIndep`: any `M.KGlob`-linearly independent `ℂ`-linear relation
   among images of `orbitTwistedToFracℂ` is trivial.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter IsDedekindDomain IsLocalRing NumberField
  NumberField.InfinitePlace TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section CompatQFrac

/-- A formal `q`-series fraction `q` and a meromorphic function `u` agree via a common pair of
convergent `q`-series `N / D` and `fN / fD`. -/
def CompatQFrac (M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (q : FractionRing (FormalQSeries F M_q ℂ))
    (u : FractionRing (HolomorphicHalfSpaceRing F)) : Prop :=
  ∃ (N D : FormalQSeries F M_q ℂ) (fN fD : HolomorphicHalfSpaceRing F),
    D ≠ 0 ∧ fD ≠ 0 ∧ IsConvergentQSeries N fN.1 ∧ IsConvergentQSeries D fD.1 ∧
    q = algebraMap _ _ N / algebraMap _ _ D ∧ u = algebraMap _ _ fN / algebraMap _ _ fD

private lemma compatQFrac_const {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ) :
    CompatQFrac M_q
      (algebraMap (FormalQSeries F M_q ℂ) _ (FormalQSeries.constHom c))
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) c) :=
  ⟨FormalQSeries.constHom c, 1, algebraMap ℂ (HolomorphicHalfSpaceRing F) c, 1,
    one_ne_zero, one_ne_zero, isConvergentQSeries_constHom c, isConvergentQSeries_one,
    by rw [map_one, div_one], by rw [map_one, div_one]; rfl⟩

private lemma compatQFrac_add {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ + q₂) (u₁ + u₂) := by
  let : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, hu₁⟩ := h₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, hu₂⟩ := h₂
  have hD₁' : algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ)) D₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₁
  have hD₂' : algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ)) D₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₂
  have hfD₁' : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) fD₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD₁
  have hfD₂' : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) fD₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD₂
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, fN₁ * fD₂ + fN₂ * fD₁, fD₁ * fD₂,
    mul_ne_zero hD₁ hD₂, mul_ne_zero hfD₁ hfD₂,
    (hasSum_formalQSeries_mul hcN₁ hcD₂).add (hasSum_formalQSeries_mul hcN₂ hcD₁),
    hasSum_formalQSeries_mul hcD₁ hcD₂, ?_, ?_⟩
  · rw [hq₁, hq₂, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]
    field_simp [hD₁', hD₂']
  · rw [hu₁, hu₂, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]
    field_simp [hfD₁', hfD₂']

private lemma compatQFrac_mul {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ * q₂) (u₁ * u₂) := by
  let : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, hu₁⟩ := h₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, hu₂⟩ := h₂
  refine ⟨N₁ * N₂, D₁ * D₂, fN₁ * fN₂, fD₁ * fD₂,
    mul_ne_zero hD₁ hD₂, mul_ne_zero hfD₁ hfD₂,
    hasSum_formalQSeries_mul hcN₁ hcN₂, hasSum_formalQSeries_mul hcD₁ hcD₂, ?_, ?_⟩
  · rw [hq₁, hq₂, map_mul, map_mul, div_mul_div_comm]
  · rw [hu₁, hu₂, map_mul, map_mul, div_mul_div_comm]

private lemma qseries_eq_zero_iff_hol_eq_zero {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {Q : FormalQSeries F M_q ℂ} {f : HolomorphicHalfSpaceRing F}
    (hc : IsConvergentQSeries Q f.1) : Q = 0 ↔ f = 0 := by
  constructor
  · rintro rfl; apply Subtype.ext; funext τ
    exact (hc τ).2.unique (isConvergentQSeries_zero (M := M_q) τ).2
  · rintro rfl
    exact formalQSeries_eq_zero_of_isConvergentQSeries_zero hc

private lemma compatQFrac_div {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ / q₂) (u₁ / u₂) := by
  let : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, hu₁⟩ := h₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, hu₂⟩ := h₂
  by_cases hN₂ : N₂ = 0
  · have hfN₂ : fN₂ = 0 := (qseries_eq_zero_iff_hol_eq_zero hcN₂).mp hN₂
    rw [hq₂, hu₂, hN₂, hfN₂, map_zero, map_zero, zero_div, zero_div, div_zero, div_zero]
    simpa only [map_zero] using compatQFrac_const (M_q := M_q) 0
  · have hfN₂ : fN₂ ≠ 0 := mt (qseries_eq_zero_iff_hol_eq_zero hcN₂).mpr hN₂
    refine ⟨N₁ * D₂, D₁ * N₂, fN₁ * fD₂, fD₁ * fN₂,
      mul_ne_zero hD₁ hN₂, mul_ne_zero hfD₁ hfN₂,
      hasSum_formalQSeries_mul hcN₁ hcD₂, hasSum_formalQSeries_mul hcD₁ hcN₂, ?_, ?_⟩
    · rw [hq₁, hq₂, div_div_div_eq, map_mul, map_mul]
    · rw [hu₁, hu₂, div_div_div_eq, map_mul, map_mul]

lemma compatQFrac_eq_zero_iff {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q u}
    (h : CompatQFrac M_q q u) : q = 0 ↔ u = 0 := by
  let : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N, D, fN, fD, hD, hfD, hcN, -, hq, hu⟩ := h
  have hD' : algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ)) D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD
  have hfD' : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) fD ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD
  rw [hq, hu, div_eq_zero_iff, div_eq_zero_iff, or_iff_left hD', or_iff_left hfD',
    map_eq_zero_iff _ (IsFractionRing.injective _ _),
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact qseries_eq_zero_iff_hol_eq_zero hcN

lemma compatQFrac_eq_div {M_q M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M_q : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup) {q u} (h : CompatQFrac M_q q u)
    {Q₁ Q₂ : FormalQSeries F M_sup ℂ} {f₁ f₂ : HolomorphicHalfSpaceRing F}
    (hf₂ : f₂ ≠ 0) (hc₁ : IsConvergentQSeries Q₁ f₁.1) (hc₂ : IsConvergentQSeries Q₂ f₂.1)
    (hu : u = algebraMap (HolomorphicHalfSpaceRing F) _ f₁ / algebraMap _ _ f₂) :
    formalQSeriesFracOfLe hle ℂ q =
      algebraMap (FormalQSeries F M_sup ℂ) _ Q₁ / algebraMap _ _ Q₂ := by
  let : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_sup ℂ) := isDomain_formalQSeries
  obtain ⟨N, D, fN, fD, hD, hfD, hcN, hcD, hq, hu'⟩ := h
  let N' := formalQSeriesOfLe hle ℂ N; let D' := formalQSeriesOfLe hle ℂ D
  have hD' : D' ≠ 0 :=
    mt (qseries_eq_zero_iff_hol_eq_zero (isConvergentQSeries_formalQSeriesOfLe hle hcD)).mp hfD
  have hQ₂ : Q₂ ≠ 0 := mt (qseries_eq_zero_iff_hol_eq_zero hc₂).mp hf₂
  have hhol_eq : fN * f₂ - fD * f₁ = 0 := by
    have heq := hu'.symm.trans hu
    rw [div_eq_div_iff
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₂),
      ← map_mul, ← map_mul] at heq
    exact sub_eq_zero.mpr ((IsFractionRing.injective _ _ heq).trans (mul_comm f₁ fD))
  have hq_sub : N' * Q₂ - D' * Q₁ = 0 :=
    (qseries_eq_zero_iff_hol_eq_zero (f := fN * f₂ - fD * f₁)
      ((hasSum_formalQSeries_mul (isConvergentQSeries_formalQSeriesOfLe hle hcN) hc₂).sub
        (hasSum_formalQSeries_mul (isConvergentQSeries_formalQSeriesOfLe hle hcD) hc₁))).mpr hhol_eq
  rw [hq, map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap,
    div_eq_div_iff
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD')
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₂),
    ← map_mul, ← map_mul, sub_eq_zero.mp hq_sub, mul_comm D' Q₁]

/-- Compatibility between `td.qExpO` and `gl2SmulFracℂ hg ∘ orbitTwistedToFracℂ` on all of
`OrbitTwistedField M 𝔫 c₀`. -/
theorem td_qExpO_compat (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams M 𝔫 c₀ g} (td : OrbitTwistedQExpData M 𝔫 c₀ cp)
    (x : OrbitTwistedField M 𝔫 c₀) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    CompatQFrac cp.M_big
      (mapFracFormalQSeriesRing cp.M_big M.hιO (td.qExpO x))
      (gl2SmulFracℂ hg (orbitTwistedToFracℂ M 𝔫 c₀ x)) := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Nonempty td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
      td.qd.ch.hW_K1_pt trivial⟩⟩
  let ιℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  have hk1 (a : U'.functionField) :
      CompatQFrac cp.M_big (mapFracFormalQSeriesRing cp.M_big ιℂ.injective (td.qd.qExp a))
        (gl2SmulFracℂ hg (orbitK1ToFracℂ M 𝔫 c₀ a)) := by
    let : IsDomain Γ(U', td.qd.ch.W_K1) :=
      Function.Injective.isDomain (U'.germToFunctionField td.qd.ch.W_K1).hom
        (U'.germToFunctionField_injective td.qd.ch.W_K1)
    let : Algebra Γ(U', td.qd.ch.W_K1) U'.functionField :=
      (U'.germToFunctionField td.qd.ch.W_K1).hom.toAlgebra
    have : IsFractionRing Γ(U', td.qd.ch.W_K1) U'.functionField :=
      functionField_isFractionRing_of_isAffineOpen U' td.qd.ch.W_K1 td.qd.ch.hW_K1_aff
    obtain ⟨⟨b₁, b₂⟩, hb⟩ := IsLocalization.mk'_surjective (Γ(U', td.qd.ch.W_K1))⁰ a
    have ha : a = (U'.germToFunctionField td.qd.ch.W_K1).hom b₁ /
        (U'.germToFunctionField td.qd.ch.W_K1).hom b₂.1 := by
      rw [← hb]; exact IsFractionRing.mk'_eq_div b₂
    rw [ha, map_div₀, map_div₀, map_div₀, map_div₀]
    exact compatQFrac_div (qd_qExp_toFrac_compat_chart M 𝔫 c₀ hg td.qd b₁)
      (qd_qExp_toFrac_compat_chart M 𝔫 c₀ hg td.qd b₂.1)
  have hcomp_eq : ιℂ.comp (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) = M.ιO := by
    ext r
    change (ιℂ.comp (kGlobToBigCyc M 𝔫 cp.D cp.hD_div)) (algebraMap M.OGlob M.KGlob r) = M.ιO r
    rw [bigCycToComplex_comp_kGlobToBigCyc M 𝔫 cp.D cp.hD_div]
    exact IsFractionRing.lift_algebraMap M.hιO r
  have hιOD : Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)
  have hmap_eq : mapFracFormalQSeriesRing cp.M_big M.hιO =
      (mapFracFormalQSeriesRing cp.M_big ιℂ.injective).comp
        (mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD) := by
    refine IsFractionRing.ringHom_ext (A := FormalQSeries F cp.M_big M.OGlob)
      (K := FractionRing (FormalQSeries F cp.M_big M.OGlob)) fun f ↦ ?_
    change mapFracFormalQSeriesRing cp.M_big M.hιO (algebraMap _ _ f) =
      mapFracFormalQSeriesRing cp.M_big ιℂ.injective
        (mapFracFormalQSeriesRing cp.M_big hιOD (algebraMap _ _ f))
    rw [mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap,
      mapFracFormalQSeriesRing_algebraMap]
    congr 1; ext ν; exact (RingHom.congr_fun hcomp_eq (f.coeff ν)).symm
  have hcomp (w : OrbitCompositumRing M 𝔫 c₀) :
      CompatQFrac cp.M_big (mapFracFormalQSeriesRing cp.M_big ιℂ.injective (orbitCompQExp td.qd w))
        (gl2SmulFracℂ hg (orbitCompToFracℂ M 𝔫 c₀ w)) := by
    let : Algebra M.KGlob U'.functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    induction w using TensorProduct.inductionOn with
    | add u v ihu ihv =>
      rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, RingEquiv.map_add]
      exact compatQFrac_add ihu ihv
    | tmul a c =>
      rw [orbitCompQExp_tmul, orbitCompToFracℂ_tmul, map_mul, map_mul, gl2SmulFracℂ_complex,
        mapFracFormalQSeriesRing_algebraMap]
      have hconst : TateCuspData.mapFormalQSeries ιℂ
          (FormalQSeries.constHom (M := cp.M_big) (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div c)) =
          FormalQSeries.constHom (orbitEcycToComplex M 𝔫 c) := by
        ext ν
        change ιℂ (if ν = PosSupport.zero _ then _ else 0) = if ν = PosSupport.zero _ then _ else 0
        split_ifs
        · exact RingHom.congr_fun (bigCycToComplex_comp_orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div) c
        · exact map_zero ιℂ
      rw [hconst]
      exact compatQFrac_mul (hk1 a) (compatQFrac_const (orbitEcycToComplex M 𝔫 c))
  rw [hmap_eq, RingHom.comp_apply, td.hqExpO_comp]
  exact hcomp (orbitTwistedValHom M 𝔫 c₀ x)

end CompatQFrac

section TensorInjective

private lemma constHom_mul_coeff {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ)
    (f : FormalQSeries F M_q ℂ) (ν : PosSupport M_q) :
    (FormalQSeries.constHom c * f).coeff ν = c * f.coeff ν := by
  change ∑ p ∈ posPairs M_q ν,
    (if p.1 = PosSupport.zero M_q then c else 0) * f.coeff p.2 = c * f.coeff ν
  have hmem : (PosSupport.zero M_q, ν) ∈ posPairs M_q ν :=
    FormalQSeries.mem_posPairs.mpr (zero_add ν.1)
  rw [Finset.sum_eq_single (PosSupport.zero M_q, ν)]
  · simp
  · intro p hp hne
    split_ifs with h1
    · exfalso; apply hne; ext
      · exact congrArg Subtype.val h1
      · have hsum := FormalQSeries.mem_posPairs.mp hp
        rw [h1] at hsum; simpa [PosSupport.zero] using hsum
    · simp
  · intro h; exact (h hmem).elim

private lemma compatQFrac_sum {ι : Type*} (s : Finset ι) {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : ι → FractionRing (FormalQSeries F M_q ℂ)}
    {u : ι → FractionRing (HolomorphicHalfSpaceRing F)}
    (h : ∀ i ∈ s, CompatQFrac M_q (q i) (u i)) :
    CompatQFrac M_q (∑ i ∈ s, q i) (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simpa using compatQFrac_const (M_q := M_q) 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact compatQFrac_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any `M.KGlob`-linearly independent `ℂ`-linear relation among images of `orbitTwistedToFracℂ`
is trivial (proven via `q`-expansion coefficients of `td.qExpO`). -/
theorem orbitTwistedToFracℂ_zero_of_linIndep (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams M 𝔫 c₀ g} (td : OrbitTwistedQExpData M 𝔫 c₀ cp)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → OrbitTwistedField M 𝔫 c₀)
    (hc : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob ℂ := (IsFractionRing.lift M.hιO).toAlgebra
      LinearIndependent M.KGlob c)
    (hsum : ∑ i ∈ s, algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (c i) *
      orbitTwistedToFracℂ M 𝔫 c₀ (x i) = 0) :
    ∀ i ∈ s, x i = 0 := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob ℂ := (IsFractionRing.lift M.hιO).toAlgebra
  let QO := FormalQSeries F cp.M_big M.OGlob
  let QC := FormalQSeries F cp.M_big ℂ
  let : IsDomain QO := isDomain_formalQSeries
  let : IsDomain QC := isDomain_formalQSeries
  have hsum_g : ∑ i ∈ s, algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (c i) *
      gl2SmulFracℂ hg (orbitTwistedToFracℂ M 𝔫 c₀ (x i)) = 0 := by
    have := congrArg (gl2SmulFracℂ hg) hsum
    simpa only [map_zero, map_sum, map_mul, gl2SmulFracℂ_complex] using this
  have hcompat := compatQFrac_sum s fun i _ ↦
    compatQFrac_mul (compatQFrac_const (M_q := cp.M_big) (c i))
      (td_qExpO_compat M 𝔫 c₀ hg td (x i))
  have hq0 : ∑ i ∈ s, algebraMap QC (FractionRing QC) (FormalQSeries.constHom (c i)) *
      mapFracFormalQSeriesRing cp.M_big M.hιO (td.qExpO (x i)) = 0 :=
    (compatQFrac_eq_zero_iff hcompat).mpr hsum_g
  have hfrac (i : ι) : ∃ (N D : QO), D ≠ 0 ∧
      td.qExpO (x i) = algebraMap QO (FractionRing QO) N / algebraMap QO (FractionRing QO) D := by
    obtain ⟨⟨N, D⟩, hND⟩ := IsLocalization.mk'_surjective QO⁰ (td.qExpO (x i))
    exact ⟨N, D.1, nonZeroDivisors.ne_zero D.2, by rw [← hND]; exact IsFractionRing.mk'_eq_div D⟩
  choose N D hD hND using hfrac
  let P_i (i : ι) : QO := N i * ∏ j ∈ s.erase i, D j
  have hmap_inj : Function.Injective (TateCuspData.mapFormalQSeries (M := cp.M_big) M.ιO) :=
    fun a b hab ↦ FormalQSeries.ext (funext fun ν ↦ M.hιO (congrArg (fun f : QC ↦ f.coeff ν) hab))
  have hQ_eq : ∑ i ∈ s, FormalQSeries.constHom (c i) *
      TateCuspData.mapFormalQSeries M.ιO (P_i i) = 0 := by
    apply IsFractionRing.injective QC (FractionRing QC)
    rw [map_zero, map_sum]
    have hmul := congrArg (· * algebraMap QC (FractionRing QC)
      (∏ j ∈ s, TateCuspData.mapFormalQSeries M.ιO (D j))) hq0
    rw [zero_mul, Finset.sum_mul] at hmul
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hmul
    rw [hND i, map_div₀, mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap]
    have hDi_ne : algebraMap QC (FractionRing QC) (TateCuspData.mapFormalQSeries M.ιO (D i)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ((map_ne_zero_iff _ hmap_inj).mpr (hD i))
    rw [← Finset.mul_prod_erase s (fun j ↦ TateCuspData.mapFormalQSeries M.ιO (D j)) hi]
    simp only [P_i, map_mul, map_prod]
    dsimp only [QC] at hDi_ne ⊢
    field_simp [hDi_ne]
  intro i hi
  have hPi_zero : P_i i = 0 := by
    apply FormalQSeries.ext; funext ν
    have hcoeff : ∑ j ∈ s, (algebraMap M.OGlob M.KGlob ((P_i j).coeff ν)) • c j = 0 := by
      have h0 := congrArg (fun f : QC ↦ f.coeff ν) hQ_eq
      change (∑ j ∈ s, FormalQSeries.constHom (c j) * TateCuspData.mapFormalQSeries M.ιO (P_i j)).coeff ν = 0 at h0
      have hcs : ∀ (T : Finset ι), (∑ j ∈ T, FormalQSeries.constHom (c j) *
          TateCuspData.mapFormalQSeries M.ιO (P_i j)).coeff ν =
          ∑ j ∈ T, c j * M.ιO ((P_i j).coeff ν) := by
        intro T; induction T using Finset.induction_on with
        | empty => rfl
        | @insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg₂ (· + ·) (constHom_mul_coeff (c a) _ ν) ih
      rw [hcs s] at h0
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
      rw [Algebra.smul_def, show algebraMap M.KGlob ℂ (algebraMap M.OGlob M.KGlob _) = M.ιO _ from
        IsFractionRing.lift_algebraMap M.hιO _, mul_comm]
    have hk0 := linearIndependent_iff'.mp hc s (fun j ↦ algebraMap M.OGlob M.KGlob ((P_i j).coeff ν)) hcoeff i hi
    exact (map_eq_zero_iff _ (IsFractionRing.injective M.OGlob M.KGlob)).mp hk0
  have hNi_zero : N i = 0 :=
    (mul_eq_zero.mp hPi_zero).resolve_right (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hD j)
  have htd0 : td.qExpO (x i) = 0 := by rw [hND i, hNi_zero, map_zero, zero_div]
  exact td.qExpO.injective (htd0.trans (map_zero _).symm)

end TensorInjective

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
