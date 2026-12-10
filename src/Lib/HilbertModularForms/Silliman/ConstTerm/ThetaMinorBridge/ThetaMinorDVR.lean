module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorPowerRoot
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDedekindQNormal
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Valuation

/-!
# DVR Integrality Descent and Primitive Normalization

1. `exists_integral_dvr_of_pow_and_dedekind_ratio`: descends a single `q`-series from `ℂ` to `O`
   (up to `C : ℂˣ`) given an `N`-th power over `O` and a rational representation over a Dedekind
   domain `R` satisfying `R ∩ Frac(O) = O`.
2. `propagate_and_normalize_dvr_family`: given one nonzero member `i₀` in `FormalQSeries F M O`,
   cross-relations `b m * f m = a m * f i₀` (`b m ≠ 0`), and `N`-th powers `f m ^ N = c₁ * F_m m`,
   descends the full family into `FormalQSeries F M O` with a single `C_minor : ℂˣ` and factors out
   the minimal `ϖ`-valuation so that some `(i₃, μ)` has `(h_T i₃).coeff μ ∉ Ideal.span {ϖ}`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section DVRDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma constCoeffHom_constHom_eq {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) : FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) = r := by
  classical
  change (if PosSupport.zero M = PosSupport.zero M then r else 0) = r
  exact ite_eq_left rfl

private lemma mapFormalQSeries_constHom_eq {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (r : R) :
    TateCuspData.mapFormalQSeries (M := M) φ (FormalQSeries.constHom r) =
      FormalQSeries.constHom (φ r) := by
  classical
  apply FormalQSeries.ext; funext ν
  change φ (if ν = PosSupport.zero M then r else 0) = if ν = PosSupport.zero M then φ r else 0
  split_ifs <;> simp

private lemma mapFormalQSeries_inj {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R S : Type*}
    [CommRing R] [CommRing S] {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (TateCuspData.mapFormalQSeries (M := M) φ) := fun _ _ h ↦
  FormalQSeries.ext (funext fun ν ↦ hφ (congrArg (fun q ↦ q.coeff ν) h))

/-- Integrality descent of a single `q`-series from `ℂ` to `O` given an `N`-th power over `O` and a
rational representation over a Dedekind domain `R` with `R ∩ Frac(O) = O`. -/
theorem exists_integral_dvr_of_pow_and_dedekind_ratio {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O R : Type} [CommRing O] [IsDomain O] [CommRing R] [IsDedekindDomain R]
    (φ : O →+* ℂ) (hφ : Function.Injective φ)
    (toR : O →+* R) (ιR : R →+* ℂ) (hιR : Function.Injective ιR) (hcomp : ιR.comp toR = φ)
    (hcap : ∀ z : ℂ, (∃ r : R, ιR r = z) →
      (∃ a b : O, b ≠ 0 ∧ z * φ b = φ a) → ∃ o : O, φ o = z)
    {f : FormalQSeries F M ℂ} (hf : f ≠ 0) {N : ℕ} (hN : 0 < N)
    {c₁ c_b : ℂ}
    {F₀ : FormalQSeries F M O}
    (hpow : f ^ N = FormalQSeries.constHom c₁ * TateCuspData.mapFormalQSeries φ F₀)
    {N₀ D₀ : FormalQSeries F M R} (hD₀ : D₀ ≠ 0)
    (hrat : TateCuspData.mapFormalQSeries ιR D₀ * f =
      FormalQSeries.constHom c_b * TateCuspData.mapFormalQSeries ιR N₀) :
    ∃ (C : ℂˣ) (h : FormalQSeries F M O), h ≠ 0 ∧
      f = FormalQSeries.constHom (C : ℂ) * TateCuspData.mapFormalQSeries φ h := by
  classical
  let : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  let : IsIntegrallyClosed (FormalQSeries F M R) := isIntegrallyClosed_formalQSeries_of_dedekind
  let φK : FractionRing O →+* ℂ :=
    IsFractionRing.lift (K := FractionRing O) (g := φ) hφ
  have hφK_alg (a : O) : φK (algebraMap O (FractionRing O) a) = φ a :=
    IsFractionRing.lift_algebraMap _ a
  let S_K : Subfield ℂ := φK.fieldRange
  have hF₀_S (μ) : (TateCuspData.mapFormalQSeries φ F₀).coeff μ ∈ S_K :=
    ⟨algebraMap O (FractionRing O) (F₀.coeff μ), hφK_alg _⟩
  obtain ⟨ν₀, μ₀, hfν₀, hF₀μ₀, hcoeff_S, hgN⟩ :=
    exists_coeff_mem_subfield_of_pow S_K hf hN hpow hF₀_S
  have hd₀_ne : F₀.coeff μ₀ ≠ 0 := fun h0 ↦ hF₀μ₀ (by change φ (F₀.coeff μ₀) = 0; rw [h0, map_zero])
  let d₀ : O := F₀.coeff μ₀
  let h_norm := FormalQSeries.constHom (f.coeff ν₀)⁻¹ * f
  let y : FormalQSeries F M ℂ := FormalQSeries.constHom (φ d₀) * h_norm
  let mapR := TateCuspData.mapFormalQSeries (M := M) ιR
  have hmapR_inj : Function.Injective mapR := mapFormalQSeries_inj hιR
  let ιKR : FractionRing R →+* ℂ :=
    IsFractionRing.lift (K := FractionRing R) (g := ιR) hιR
  have hιKR_alg (r : R) : ιKR (algebraMap R (FractionRing R) r) = ιR r :=
    IsFractionRing.lift_algebraMap _ r
  let S_R : Subfield ℂ := ιKR.fieldRange
  have hS_le : ∀ z ∈ S_K, z ∈ S_R := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) q
    refine ⟨algebraMap R _ (toR a) / algebraMap R _ (toR b), ?_⟩
    rw [map_div₀, map_div₀, hιKR_alg, hιKR_alg, hφK_alg, hφK_alg]
    change (ιR.comp toR) a / (ιR.comp toR) b = _; rw [hcomp]
  have hD₀h : mapR D₀ * h_norm =
      FormalQSeries.constHom ((f.coeff ν₀)⁻¹ * c_b) * mapR N₀ := by
    dsimp only [h_norm]
    rw [mul_left_comm, hrat, ← mul_assoc, ← map_mul]
  have hN₀_ne : N₀ ≠ 0 := by
    intro h0; rw [h0, map_zero, mul_zero] at hrat
    exact (mul_eq_zero.mp hrat).elim
      (fun h ↦ hD₀ (hmapR_inj (h.trans (map_zero _).symm))) hf
  obtain ⟨α₀, hN₀α⟩ : ∃ α, N₀.coeff α ≠ 0 := by
    by_contra! h; exact hN₀_ne (FormalQSeries.ext (funext h))
  have hβ_mem : (f.coeff ν₀)⁻¹ * c_b ∈ S_R := by
    have hc := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff α₀) hD₀h
    rw [coeff_constHom_mul_q] at hc
    have hlhs : (mapR D₀ * h_norm).coeff α₀ ∈ S_R :=
      S_R.sum_mem fun p _ ↦ S_R.mul_mem
        ⟨algebraMap R _ (D₀.coeff p.1), hιKR_alg _⟩
        (hS_le _ (by rw [coeff_constHom_mul_q]; exact hcoeff_S p.2))
    rw [hc] at hlhs
    have hα_ne : ιR (N₀.coeff α₀) ≠ 0 := (map_ne_zero_iff ιR hιR).mpr hN₀α
    have hα_mem : ιR (N₀.coeff α₀) ∈ S_R := ⟨algebraMap R _ (N₀.coeff α₀), hιKR_alg _⟩
    change (f.coeff ν₀)⁻¹ * c_b * ιR (N₀.coeff α₀) ∈ S_R at hlhs
    simpa only [mul_inv_cancel_right₀ hα_ne] using S_R.mul_mem hlhs (S_R.inv_mem hα_mem)
  obtain ⟨qβ, hqβ⟩ := hβ_mem
  obtain ⟨r₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := R) qβ
  have hr₂_ne : r₂ ≠ 0 := nonZeroDivisors.ne_zero hr₂
  have hβ_eq : ιR r₂ * ((f.coeff ν₀)⁻¹ * c_b) = ιR r₁ := by
    rw [← hqβ, map_div₀, hιKR_alg, hιKR_alg,
      mul_div_cancel₀ _ ((map_ne_zero_iff ιR hιR).mpr hr₂_ne)]
  let aR : FormalQSeries F M R := FormalQSeries.constHom (toR d₀ * r₁) * N₀
  let bR : FormalQSeries F M R := FormalQSeries.constHom r₂ * D₀
  have hbR_ne : bR ≠ 0 := mul_ne_zero (fun h ↦ hr₂_ne (by
    have := congrArg FormalQSeries.constCoeffHom h
    rwa [constCoeffHom_constHom_eq, map_zero] at this)) hD₀
  have hby : mapR bR * y = mapR aR := by
    dsimp only [bR, aR, y]
    rw [map_mul, mapFormalQSeries_constHom_eq, map_mul, mapFormalQSeries_constHom_eq, map_mul,
      show ιR (toR d₀) = φ d₀ from RingHom.congr_fun hcomp d₀, ← hβ_eq]
    calc FormalQSeries.constHom (ιR r₂) * mapR D₀ * (FormalQSeries.constHom (φ d₀) * h_norm)
        = FormalQSeries.constHom (φ d₀) * FormalQSeries.constHom (ιR r₂) * (mapR D₀ * h_norm) := by
          ring
      _ = FormalQSeries.constHom (φ d₀) * FormalQSeries.constHom (ιR r₂) *
            (FormalQSeries.constHom ((f.coeff ν₀)⁻¹ * c_b) * mapR N₀) := by rw [hD₀h]
      _ = FormalQSeries.constHom (φ d₀ * (ιR r₂ * ((f.coeff ν₀)⁻¹ * c_b))) * mapR N₀ := by
          rw [← map_mul, ← mul_assoc, ← map_mul, mul_assoc (φ d₀)]
  let F_R : FormalQSeries F M R :=
    FormalQSeries.constHom (toR (d₀ ^ (N - 1))) * TateCuspData.mapFormalQSeries toR F₀
  have hyN : y ^ N = mapR F_R := by
    have hmap_F₀ : mapR (TateCuspData.mapFormalQSeries toR F₀) =
        TateCuspData.mapFormalQSeries φ F₀ :=
      FormalQSeries.ext (funext fun ν ↦ RingHom.congr_fun hcomp (F₀.coeff ν))
    dsimp only [y, F_R]
    rw [mul_pow, ← map_pow, hgN, map_mul, mapFormalQSeries_constHom_eq, hmap_F₀,
      ← mul_assoc, ← map_mul]
    have hcd : φ d₀ ^ N * ((TateCuspData.mapFormalQSeries φ F₀).coeff μ₀)⁻¹ =
        ιR (toR (d₀ ^ (N - 1))) := by
      rw [show ιR (toR (d₀ ^ (N - 1))) = φ (d₀ ^ (N - 1)) from RingHom.congr_fun hcomp _,
        map_pow, show (TateCuspData.mapFormalQSeries φ F₀).coeff μ₀ = φ d₀ from rfl]
      conv_lhs => rw [show N = (N - 1) + 1 from (Nat.sub_add_cancel hN).symm]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ ((map_ne_zero_iff φ hφ).mpr hd₀_ne), mul_one]
    rw [hcd]
  let algC : FormalQSeries F M R →+* FractionRing (FormalQSeries F M ℂ) :=
    (algebraMap (FormalQSeries F M ℂ) _).comp mapR
  let liftF : FractionRing (FormalQSeries F M R) →+* FractionRing (FormalQSeries F M ℂ) :=
    IsFractionRing.lift (K := FractionRing (FormalQSeries F M R)) (g := algC)
      ((IsFractionRing.injective _ _).comp hmapR_inj)
  have hlift_alg (z : FormalQSeries F M R) :
      liftF (algebraMap (FormalQSeries F M R) _ z) = algebraMap _ _ (mapR z) :=
    IsFractionRing.lift_algebraMap _ z
  let xR : FractionRing (FormalQSeries F M R) := algebraMap _ _ aR / algebraMap _ _ bR
  have hlift_x : liftF xR = algebraMap _ _ y := by
    dsimp only [xR]
    rw [map_div₀, hlift_alg, hlift_alg, ← hby, map_mul,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        ((map_ne_zero_iff mapR hmapR_inj).mpr hbR_ne))]
  have hxR_int : IsIntegral (FormalQSeries F M R) xR := by
    refine ⟨Polynomial.X ^ N - Polynomial.C F_R, Polynomial.monic_X_pow_sub_C _ hN.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]
    apply liftF.injective
    rw [map_pow, hlift_x, ← map_pow, hyN, hlift_alg]
  obtain ⟨yR, hyR⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxR_int
  have hy_eq : mapR yR = y := by
    apply IsFractionRing.injective (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ))
    rw [← hlift_x, ← hyR, hlift_alg]
  have hy_in_O (ν : PosSupport M) : ∃ o : O, φ o = y.coeff ν := by
    refine hcap (y.coeff ν) ⟨yR.coeff ν, congrArg (fun q ↦ q.coeff ν) hy_eq⟩ ?_
    have hyS : y.coeff ν ∈ S_K := by
      rw [coeff_constHom_mul_q, coeff_constHom_mul_q]
      exact S_K.mul_mem ⟨algebraMap O _ d₀, hφK_alg d₀⟩ (hcoeff_S ν)
    obtain ⟨q, hq⟩ := hyS
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) q
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨a, b, hb_ne, ?_⟩
    rw [← hq, map_div₀, hφK_alg, hφK_alg, div_mul_cancel₀ _ ((map_ne_zero_iff φ hφ).mpr hb_ne)]
  choose ho hho using hy_in_O
  let h : FormalQSeries F M O := ⟨ho⟩
  have hmap_h : TateCuspData.mapFormalQSeries φ h = y := FormalQSeries.ext (funext hho)
  let C : ℂˣ := Units.mk0 (f.coeff ν₀ * (φ d₀)⁻¹)
    (mul_ne_zero hfν₀ (inv_ne_zero ((map_ne_zero_iff φ hφ).mpr hd₀_ne)))
  have hf_eq : f = FormalQSeries.constHom (C : ℂ) * TateCuspData.mapFormalQSeries φ h := by
    rw [hmap_h]; dsimp only [y, h_norm, C, Units.val_mk0]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have hc1 : f.coeff ν₀ * (φ d₀)⁻¹ * φ d₀ * (f.coeff ν₀)⁻¹ = 1 := by
      rw [mul_assoc (f.coeff ν₀), inv_mul_cancel₀ ((map_ne_zero_iff φ hφ).mpr hd₀_ne), mul_one,
        mul_inv_cancel₀ hfν₀]
    rw [hc1, map_one, one_mul]
  exact ⟨C, h, fun h0 ↦ hf (by rw [hf_eq, h0, map_zero, mul_zero]), hf_eq⟩

/-- Propagates `O`-integrality from one nonzero member `i₀` across an entire family `f : ι → _`
using cross-relations and `N`-th powers, then factors out the minimal `ϖ`-valuation to obtain a
primitive witness `i₃` with some coefficient `∉ Ideal.span {ϖ}`. -/
theorem propagate_and_normalize_dvr_family {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ)
    (φ : O →+* ℂ) (hφ : Function.Injective φ)
    {ι : Type*} (f : ι → FormalQSeries F M ℂ)
    {i₀ : ι} {C₀ : ℂˣ} {h₀ : FormalQSeries F M O} (hh₀ : h₀ ≠ 0)
    (hfi₀ : f i₀ = FormalQSeries.constHom (C₀ : ℂ) * TateCuspData.mapFormalQSeries φ h₀)
    {N : ℕ} (hN : 0 < N) {c₁ : ℂ}
    (F_m : ι → FormalQSeries F M O)
    (hpow : ∀ m, f m ^ N = FormalQSeries.constHom c₁ * TateCuspData.mapFormalQSeries φ (F_m m))
    (hrel : ∀ m, ∃ (a b : FormalQSeries F M O), b ≠ 0 ∧
      TateCuspData.mapFormalQSeries φ b * f m = TateCuspData.mapFormalQSeries φ a * f i₀) :
    ∃ (C_minor : ℂˣ) (h_T : ι → FormalQSeries F M O) (i₃ : ι) (μ₃ : PosSupport M),
      (h_T i₃).coeff μ₃ ∉ Ideal.span {ϖ} ∧
      ∀ m, f m = FormalQSeries.constHom (C_minor : ℂ) * TateCuspData.mapFormalQSeries φ (h_T m) := by
  classical
  let : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  let : IsIntegrallyClosed (FormalQSeries F M O) := isIntegrallyClosed_formalQSeries_of_dvr
  let mapO := TateCuspData.mapFormalQSeries (M := M) φ
  have hmapO_inj : Function.Injective mapO := mapFormalQSeries_inj hφ
  have hh0N_ne : h₀ ^ N ≠ 0 := pow_ne_zero N hh₀
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ, (h₀ ^ N).coeff μ ≠ 0 := by
    by_contra! h; exact hh0N_ne (FormalQSeries.ext (funext h))
  let n₁ : O := (h₀ ^ N).coeff μ₁
  let d₁ : O := (F_m i₀).coeff μ₁
  have hc_rel : (C₀ : ℂ) ^ N * φ n₁ = c₁ * φ d₁ := by
    have h1 := hpow i₀
    rw [hfi₀, mul_pow, ← map_pow, ← map_pow] at h1
    have h2 := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff μ₁) h1
    rw [coeff_constHom_mul_q, coeff_constHom_mul_q] at h2; exact h2
  have hφn₁ : φ n₁ ≠ 0 := (map_ne_zero_iff φ hφ).mpr hμ₁
  have hφd₁ : φ d₁ ≠ 0 := right_ne_zero_of_mul (hc_rel ▸ mul_ne_zero (pow_ne_zero N C₀.ne_zero) hφn₁)
  have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ hφd₁ (by rw [h0, map_zero])
  have hc1_eq : (φ d₁ * (C₀ : ℂ)⁻¹) ^ N * c₁ = φ (d₁ ^ (N - 1) * n₁) := by
    rw [map_mul, map_pow]
    have hC0 : (C₀ : ℂ) ≠ 0 := C₀.ne_zero
    have hpow_d : φ d₁ ^ N = φ d₁ ^ (N - 1) * φ d₁ := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    rw [mul_pow, inv_pow, hpow_d]
    calc φ d₁ ^ (N - 1) * φ d₁ * ((C₀ : ℂ) ^ N)⁻¹ * c₁
        = φ d₁ ^ (N - 1) * ((C₀ : ℂ) ^ N)⁻¹ * (c₁ * φ d₁) := by ring
      _ = φ d₁ ^ (N - 1) * ((C₀ : ℂ) ^ N)⁻¹ * ((C₀ : ℂ) ^ N * φ n₁) := by rw [← hc_rel]
      _ = φ d₁ ^ (N - 1) * φ n₁ := by field_simp [hC0]
  let algC : FormalQSeries F M O →+* FractionRing (FormalQSeries F M ℂ) :=
    (algebraMap (FormalQSeries F M ℂ) _).comp mapO
  let liftF : FractionRing (FormalQSeries F M O) →+* FractionRing (FormalQSeries F M ℂ) :=
    IsFractionRing.lift (K := FractionRing (FormalQSeries F M O)) (g := algC)
      ((IsFractionRing.injective _ _).comp hmapO_inj)
  have hlift_alg (z : FormalQSeries F M O) :
      liftF (algebraMap (FormalQSeries F M O) _ z) = algebraMap _ _ (mapO z) :=
    IsFractionRing.lift_algebraMap _ z
  have hex_raw (m : ι) : ∃ h : FormalQSeries F M O,
      mapO h = FormalQSeries.constHom (φ d₁ * (C₀ : ℂ)⁻¹) * f m := by
    let ym := FormalQSeries.constHom (φ d₁ * (C₀ : ℂ)⁻¹) * f m
    obtain ⟨a, b, hb_ne, hab⟩ := hrel m
    let a' : FormalQSeries F M O := FormalQSeries.constHom d₁ * a * h₀
    have hby : mapO b * ym = mapO a' := by
      dsimp only [ym, a', mapO]
      rw [mul_left_comm, hab, hfi₀, map_mul (TateCuspData.mapFormalQSeries φ),
        map_mul (TateCuspData.mapFormalQSeries φ), mapFormalQSeries_constHom_eq,
        map_mul (FormalQSeries.constHom (M := M))]
      calc FormalQSeries.constHom (φ d₁) * FormalQSeries.constHom (C₀ : ℂ)⁻¹ *
            (mapO a * (FormalQSeries.constHom (C₀ : ℂ) * mapO h₀))
          = FormalQSeries.constHom (φ d₁) *
              (FormalQSeries.constHom (C₀ : ℂ)⁻¹ * FormalQSeries.constHom (C₀ : ℂ)) *
              mapO a * mapO h₀ := by ring
        _ = FormalQSeries.constHom (φ d₁) * mapO a * mapO h₀ := by
            rw [← map_mul, inv_mul_cancel₀ C₀.ne_zero, map_one, mul_one]
    let Fm' : FormalQSeries F M O := FormalQSeries.constHom (d₁ ^ (N - 1) * n₁) * F_m m
    have hymN : ym ^ N = mapO Fm' := by
      dsimp only [ym, Fm', mapO]
      rw [mul_pow, ← map_pow, hpow m, ← mul_assoc, ← map_mul, hc1_eq,
        map_mul (TateCuspData.mapFormalQSeries φ), mapFormalQSeries_constHom_eq]
    let xm : FractionRing (FormalQSeries F M O) := algebraMap _ _ a' / algebraMap _ _ b
    have hlift_x : liftF xm = algebraMap _ _ ym := by
      dsimp only [xm]
      rw [map_div₀, hlift_alg, hlift_alg, ← hby, map_mul,
        mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          ((map_ne_zero_iff mapO hmapO_inj).mpr hb_ne))]
    have hxm_int : IsIntegral (FormalQSeries F M O) xm := by
      refine ⟨Polynomial.X ^ N - Polynomial.C Fm', Polynomial.monic_X_pow_sub_C _ hN.ne', ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]
      apply liftF.injective
      rw [map_pow, hlift_x, ← map_pow, hymN, hlift_alg]
    obtain ⟨hm, hhm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxm_int
    refine ⟨hm, IsFractionRing.injective (FormalQSeries F M ℂ)
      (FractionRing (FormalQSeries F M ℂ)) ?_⟩
    rw [← hlift_x, ← hhm, hlift_alg]
  choose h_raw hh_raw using hex_raw
  have hraw_i0_ne : h_raw i₀ ≠ 0 := fun h0 ↦ by
    have h1 := hh_raw i₀
    rw [h0, map_zero, hfi₀, ← mul_assoc, ← map_mul, mul_assoc,
      inv_mul_cancel₀ C₀.ne_zero, mul_one] at h1
    exact (mul_eq_zero.mp h1.symm).elim
      (fun hc ↦ hφd₁ (by simpa [constCoeffHom_constHom_eq] using congrArg FormalQSeries.constCoeffHom hc))
      (fun hh ↦ hh₀ (hmapO_inj (hh.trans (map_zero _).symm)))
  obtain ⟨μ_ne, hμ_ne⟩ : ∃ μ, (h_raw i₀).coeff μ ≠ 0 := by
    by_contra! h; exact hraw_i0_ne (FormalQSeries.ext (funext h))
  have hex_v : ∃ v : ℕ, ∃ (m : ι) (μ : PosSupport M), ¬ ϖ ^ (v + 1) ∣ (h_raw m).coeff μ := by
    by_contra! hall
    let q (v : ℕ) : O := (hall v i₀ μ_ne).choose
    have hq (v : ℕ) : (h_raw i₀).coeff μ_ne = ϖ ^ (v + 1) * q v := (hall v i₀ μ_ne).choose_spec
    have hmono : Monotone (fun v : ℕ ↦ Ideal.span ({q v} : Set O)) :=
      monotone_nat_of_le_succ fun v ↦ Ideal.span_singleton_le_span_singleton.mpr
        ⟨ϖ, mul_left_cancel₀ (pow_ne_zero (v + 1) hϖ.ne_zero) <| by
          have := (hq v).symm.trans (hq (v + 1))
          rw [pow_succ ϖ (v + 1)] at this; linear_combination this⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, hmono⟩
    have hle : Ideal.span ({q (n + 1)} : Set O) ≤ Ideal.span ({q n} : Set O) := (hn (n + 1) (Nat.le_succ n)).ge
    obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp hle
    have hqn_ne : q n ≠ 0 := fun h0 ↦ hμ_ne (by rw [hq n, h0, mul_zero])
    have heq : q n = q (n + 1) * ϖ := mul_left_cancel₀ (pow_ne_zero (n + 1) hϖ.ne_zero) <| by
      have := (hq n).symm.trans (hq (n + 1))
      rw [pow_succ ϖ (n + 1)] at this; linear_combination this
    have h1 : (1 : O) = c * ϖ := mul_left_cancel₀ hqn_ne (by
      rw [mul_one, ← mul_assoc, ← hc]; exact heq)
    exact hϖ.not_isUnit ⟨⟨ϖ, c, by rw [mul_comm]; exact h1.symm, h1.symm⟩, rfl⟩
  let v_min := Nat.find hex_v
  have hall_dvd (m : ι) (μ : PosSupport M) : ϖ ^ v_min ∣ (h_raw m).coeff μ := by
    cases hv : v_min with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k =>
      have hlt : k < v_min := by omega
      have hnot := Nat.find_min hex_v hlt
      push Not at hnot; exact hnot m μ
  let h_T (m : ι) : FormalQSeries F M O := ⟨fun μ ↦ (hall_dvd m μ).choose⟩
  have hh_T_mul (m : ι) (μ : PosSupport M) : ϖ ^ v_min * (h_T m).coeff μ = (h_raw m).coeff μ :=
    (hall_dvd m μ).choose_spec.symm
  obtain ⟨i₃, μ₃, hnot₃⟩ := Nat.find_spec hex_v
  have hprim : (h_T i₃).coeff μ₃ ∉ Ideal.span {ϖ} := by
    rw [Ideal.mem_span_singleton]
    intro ⟨q, hq⟩
    exact hnot₃ ⟨q, by rw [← hh_T_mul i₃ μ₃, hq, pow_succ, mul_assoc]⟩
  have hφϖ : φ ϖ ≠ 0 := (map_ne_zero_iff φ hφ).mpr hϖ.ne_zero
  let C_minor : ℂˣ := Units.mk0 ((C₀ : ℂ) * (φ d₁)⁻¹ * φ ϖ ^ v_min)
    (mul_ne_zero (mul_ne_zero C₀.ne_zero (inv_ne_zero hφd₁)) (pow_ne_zero _ hφϖ))
  refine ⟨C_minor, h_T, i₃, μ₃, hprim, fun m ↦ ?_⟩
  apply FormalQSeries.ext; funext μ
  rw [coeff_constHom_mul_q]
  have hm := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff μ) (hh_raw m)
  rw [coeff_constHom_mul_q] at hm
  change (f m).coeff μ = ((C₀ : ℂ) * (φ d₁)⁻¹ * φ ϖ ^ v_min) * φ ((h_T m).coeff μ)
  have hϖm : φ ϖ ^ v_min * φ ((h_T m).coeff μ) = φ ((h_raw m).coeff μ) := by
    rw [← map_pow, ← map_mul, hh_T_mul m μ]
  rw [mul_assoc, hϖm]
  change (f m).coeff μ = (C₀ : ℂ) * (φ d₁)⁻¹ * (mapO (h_raw m)).coeff μ
  rw [hm]; have hC0 := C₀.ne_zero; field_simp [hC0, hφd₁]

end DVRDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
