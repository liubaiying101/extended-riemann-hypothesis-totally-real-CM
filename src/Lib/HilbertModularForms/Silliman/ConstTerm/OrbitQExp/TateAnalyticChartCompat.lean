module

public import Lib.HilbertModularForms.FiniteDim.FourierTail
public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelModelBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateHodgeNorm
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.QExpNorm
import Mathlib.Tactic.HaveI

/-!
# Chart ↔ Complex Uniformization Comparison Core (`TateAnalyticChartCompat`, T1)

1. `modularForm_isConvergentQSeries`: unit-free convergent Fourier expansion of any
   `f ∈ ModularForms k (K1 𝔫)` at any adelic cusp `g₀ ∈ GL₂(𝔸ᶠ)`.
2. `TateAnalyticChartCompat` & `rawConstTerm_eq_evalHom_of_tateAnalyticChartCompat`: proves
   `rawConstTerm 𝔫 f g₀ = twoPiIPow F k * φO (D.evalHom s)` (matching `hraw` of `htate_norm_unr`
   verbatim, with exact `(2πi)^{kg}` normalization and NO `√N`), plus direct corollary
   `htate_norm_unr_of_tateAnalyticChartCompat`.
3. `isConvergentQSeries_of_cleared_denom_modularForm` & `tateAnalyticChartCompat_of_mul_eq`:
   derives `TateAnalyticChartCompat` from a cleared-denominator identity `D_s * q = N_s` and
   neighborhood evaluation equality.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section AnalyticChartCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Trace-dual fractional ideal `I^∨` as a unit in `(FractionalIdeal (𝓞 F)⁰ F)ˣ`. -/
def dualFracUnit (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) (by
    intro h0
    have h1 : (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := I.ne_zero
    have h2 := FractionalIdeal.dual_ne_zero (A := ℤ) (K := ℚ) h1
    exact h2 h0)

/-- Complex formal Fourier `q`-series of `f` at adelic cusp `g₀` on `(cuspPeriodIdeal 𝔫 g₀)^∨`. -/
def fourierFormalQSeries (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F)
    (g₀ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) : FormalQSeries F (dualFracUnit (cuspPeriodIdeal 𝔫 g₀)) ℂ :=
  ⟨fun ν ↦ fourierCoeff (cuspPeriodIdeal 𝔫 g₀) (fun τ ↦ f τ g₀) ν.1⟩

/-- Every `f ∈ ModularForms k (K1 𝔫)` has a convergent Fourier `q`-series at EVERY adelic cusp `g₀`. -/
theorem modularForm_isConvergentQSeries {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (g₀ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
    IsConvergentQSeries (fourierFormalQSeries 𝔫 f g₀) (fun τ ↦ f τ g₀) := fun τ ↦ by
  let I := cuspPeriodIdeal 𝔫 g₀
  let M_f := dualFracUnit I
  have hsum_full := hasSum_fourier_of_isBigO (hf.1.2 g₀) (isPeriodic_at_cusp hf g₀) (hf.2 g₀) τ
  let ι : PosSupport M_f → {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun ν ↦ ⟨ν.1, ν.2.1⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (fun x : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦ x.1) hab)
  have hzero : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range ι → fourierCoeff I (fun z ↦ f z g₀) b.1 * eF b.1 τ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I (fun z ↦ f z g₀) b.1 = 0
    · rw [h0, zero_mul]
    · have htp := fourierCoeff_support_totallyPositive_of_isBigO (hf.1.2 g₀)
        (isPeriodic_at_cusp hf g₀) (hf.2 g₀) h0
      exact absurd ⟨⟨b.1, b.2, htp⟩, Subtype.ext rfl⟩ hb
  have hsum : HasSum (fun ν : PosSupport M_f ↦
      (fourierFormalQSeries 𝔫 f g₀).coeff ν * eF ν.1 τ) (f τ g₀) :=
    (Function.Injective.hasSum_iff hι_inj hzero).mpr hsum_full
  have hre : Summable fun ν : PosSupport M_f ↦
      |((fourierFormalQSeries 𝔫 f g₀).coeff ν * eF ν.1 τ).re| :=
    (Complex.reCLM.summable hsum.summable).abs
  have him : Summable fun ν : PosSupport M_f ↦
      |((fourierFormalQSeries 𝔫 f g₀).coeff ν * eF ν.1 τ).im| :=
    (Complex.imCLM.summable hsum.summable).abs
  have hnorm : Summable fun ν : PosSupport M_f ↦
      ‖(fourierFormalQSeries 𝔫 f g₀).coeff ν * eF ν.1 τ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ν ↦ Complex.norm_le_abs_re_add_abs_im _) (hre.add him)
  exact ⟨hnorm, hsum⟩

/-- Reverse lattice restriction for `IsConvergentQSeries`: if `formalQSeriesOfLe hM ℂ q` converges
to `Ffn`, then `q` itself converges to `Ffn`. -/
theorem isConvergentQSeries_of_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {q : FormalQSeries F M₁ ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hq : IsConvergentQSeries (formalQSeriesOfLe hM ℂ q) Ffn) :
    IsConvergentQSeries q Ffn := fun τ ↦ by
  let ι : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hM ν.2.1, ν.2.2⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (fun x : PosSupport M₂ ↦ x.1) hab)
  have hzero : ∀ ν : PosSupport M₂, ν ∉ Set.range ι →
      (formalQSeriesOfLe hM ℂ q).coeff ν * eF ν.1 τ = 0 := fun ν hν ↦ by
    have hnot : ν.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) :=
      fun hm ↦ hν ⟨⟨ν.1, hm, ν.2.2⟩, Subtype.ext rfl⟩
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * eF ν.1 τ = 0
    rw [dite_eq_right hnot, zero_mul]
  have hval : ∀ ν : PosSupport M₁,
      (formalQSeriesOfLe hM ℂ q).coeff (ι ν) * eF (ι ν).1 τ = q.coeff ν * eF ν.1 τ := fun ν ↦ by
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * eF ν.1 τ = _
    rw [dite_eq_left ν.2.1]
  refine ⟨?_, ?_⟩
  · have h1 := (Function.Injective.summable_iff hι_inj fun ν hν ↦ by rw [hzero ν hν, norm_zero]).mpr (hq τ).1
    simpa only [Function.comp_def, hval] using h1
  · have h2 := (Function.Injective.hasSum_iff hι_inj hzero).mpr (hq τ).2
    simpa only [Function.comp_def, hval] using h2

/-- **T1 (Chart ↔ Complex Uniformization Comparison):** a section `s` on the cusp chart `D.W`
agrees with the Tate-normalized analytic form `twoPiIPow F (-k) * f τ g₀` (exact `(2πi)^g`
normalization per weight 1, NO `√N`) under `φO : O →+* ℂ`. -/
def TateAnalyticChartCompat {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (φO : O →+* ℂ)
    (g₀ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) (k : ℤ) (s : Γ(Y, D.W)) (f : AdelicFn F) : Prop :=
  IsConvergentQSeries (TateCuspData.mapFormalQSeries φO (D.φ s).1.1)
    (fun τ ↦ twoPiIPow F (-k) * f τ g₀)

/-- **Exact `hraw` deduction from `TateAnalyticChartCompat`:** matches the `hraw` hypothesis of
`htate_norm_unr` (`Design2ModelBridge.lean:343-347`) verbatim! -/
theorem rawConstTerm_eq_evalHom_of_tateAnalyticChartCompat
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (φO : O →+* ℂ)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {g₀ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)} {s : Γ(Y, D.W)}
    (hcompat : TateAnalyticChartCompat D φO g₀ k s f) :
    rawConstTerm 𝔫 f g₀ = twoPiIPow F k * φO (D.evalHom s) := by
  have ht1 := tendsto_atImInfty_of_isConvergentQSeries hcompat
  have ht2 : Tendsto (fun τ ↦ f τ g₀) atImInfty (𝓝 (twoPiIPow F k * φO (D.evalHom s))) := by
    have hmul := ht1.const_mul (twoPiIPow F k)
    have hfn : (fun τ ↦ twoPiIPow F k * (twoPiIPow F (-k) * f τ g₀)) = fun τ ↦ f τ g₀ :=
      funext fun τ ↦ by rw [← mul_assoc, twoPiIPow_mul_inv, one_mul]
    rw [hfn] at hmul; exact hmul
  exact rawConstTerm_eq_of_tendsto hf ht2

/-- Direct `htate_norm_unr` corollary discharging `hraw` from `TateAnalyticChartCompat`. -/
theorem htate_norm_unr_of_tateAnalyticChartCompat
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (M : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      MultiCuspTateModel P p 𝔫 U.S.OUnr)
    (pkg : PrimeToPCuspPackage F p 𝔫) (φ : U.S.OUnr →+* ℂ) (m q : ℕ) (k₀ : ℤ) {f : AdelicFn F}
    (hf : f ∈ ModularForms (2 * (m : ℤ) * q + k₀) (K1 𝔫)) (c : CuspPUnramFin p 𝔫)
    (s : Γ(M.Y, (M.chart (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)))).W))
    (hcompat :
      let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
      let g₀ := cuspRepToGL pkg.P' (pkg.rep ⟦c⟧)
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      TateAnalyticChartCompat (M.chart c₀) φ g₀ (2 * (m : ℤ) * q + k₀) s f) :
    let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
    let 𝒜 := pkg.rep ⟦c⟧
    let g₀ := cuspRepToGL pkg.P' 𝒜
    M.sec c = M.sec c₀ ∧
    tateUNorm_unr U pkg m U.S.OUnr g₀ = tateU₀_unr U pkg m c ∧
    constTermMap P p (2 * (m : ℤ) * q + k₀) 𝔫 f g₀ =
      twoPiIPow F (2 * (m : ℤ) * q + k₀) *
        (normFactor pkg.P' k₀ 𝒜.cl *
          ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (-(k₀ : ℝ)) : ℝ) : ℂ)) *
        φ (((tateU₀_unr U pkg m c ^ q : U.S.OUnrˣ) : U.S.OUnr) * (M.chart c₀).evalHom s) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  htate_norm_unr U M pkg φ m q k₀ hf c s
    (rawConstTerm_eq_evalHom_of_tateAnalyticChartCompat (M.chart _) φ hf hcompat)

/-- Derives `IsConvergentQSeries (mapFormalQSeries φO q) (fun τ ↦ twoPiIPow F (-k) * f τ g₀)`
from a cleared-denominator identity `D_s * q_ℂ = N_s` and neighborhood evaluation equality. -/
theorem isConvergentQSeries_of_cleared_denom_modularForm
    {O : Type} [CommRing O] {M₁ M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi) (φO : O →+* ℂ)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {g₀ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)} (q : FormalQSeries F M₁ O)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0) (hD_conv : IsConvergentQSeries D_s fD) (hN_conv : IsConvergentQSeries N_s fN)
    (hmul : D_s * formalQSeriesOfLe hM₁ ℂ (TateCuspData.mapFormalQSeries φO q) = N_s)
    {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      fD τ * (twoPiIPow F (-k) * f τ g₀) = fN τ) :
    IsConvergentQSeries (TateCuspData.mapFormalQSeries φO q) (fun τ ↦ twoPiIPow F (-k) * f τ g₀) := by
  let M_f := dualFracUnit (cuspPeriodIdeal 𝔫 g₀)
  obtain ⟨_, M_sup, _, hMhi_le, hMf_le, _⟩ := exists_commonLatticeRefinement M_hi M_f
  have hM₁_sup : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := hM₁.trans hMhi_le
  have hD_sup_ne : formalQSeriesOfLe hMhi_le ℂ D_s ≠ 0 := fun h0 ↦
    hD_ne (formalQSeriesOfLe_inj hMhi_le ℂ (h0.trans (map_zero _).symm))
  have hmul_sup : formalQSeriesOfLe hMhi_le ℂ D_s *
        formalQSeriesOfLe hM₁_sup ℂ (TateCuspData.mapFormalQSeries φO q) =
      formalQSeriesOfLe hMhi_le ℂ N_s := by
    have hcomp : formalQSeriesOfLe hMhi_le ℂ (formalQSeriesOfLe hM₁ ℂ (TateCuspData.mapFormalQSeries φO q)) =
        formalQSeriesOfLe hM₁_sup ℂ (TateCuspData.mapFormalQSeries φO q) := by
      apply FormalQSeries.ext; funext ν
      change (if h : ν.1 ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) then
          (if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then φO (q.coeff ⟨ν.1, h', ν.2.2⟩) else 0) else 0) =
        if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then φO (q.coeff ⟨ν.1, h', ν.2.2⟩) else 0
      by_cases h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
      · rw [dite_eq_left (hM₁ h'), dite_eq_left h']
      · by_cases h : ν.1 ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F)
        · rw [dite_eq_left h, dite_eq_right h']
        · rw [dite_eq_right h, dite_eq_right h']
    rw [← hcomp, ← map_mul, hmul]
  have hf_conv : IsConvergentQSeries
      (formalQSeriesOfLe hMf_le ℂ (FormalQSeries.constHom (twoPiIPow F (-k)) * fourierFormalQSeries 𝔫 f g₀))
      (fun τ ↦ twoPiIPow F (-k) * f τ g₀) :=
    OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hMf_le
      (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (twoPiIPow F (-k)))
        (modularForm_isConvergentQSeries hf g₀))
  have hres := isConvergentQSeries_of_mul_eq_cancel hD_sup_ne
    (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hMhi_le hD_conv)
    (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hMhi_le hN_conv)
    hf_conv hmul_sup hev
  exact isConvergentQSeries_of_formalQSeriesOfLe hM₁_sup hres.2

/-- Cleared-denominator criterion for `TateAnalyticChartCompat`. -/
theorem tateAnalyticChartCompat_of_mul_eq
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (φO : O →+* ℂ)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {g₀ : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)} {s : Γ(Y, D.W)}
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM : (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {D_s N_s : FormalQSeries F M_hi ℂ} {fD fN : HilbertHalfSpace F → ℂ}
    (hD_ne : D_s ≠ 0) (hD_conv : IsConvergentQSeries D_s fD) (hN_conv : IsConvergentQSeries N_s fN)
    (hmul : D_s * formalQSeriesOfLe hM ℂ (TateCuspData.mapFormalQSeries φO (D.φ s).1.1) = N_s)
    {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      fD τ * (twoPiIPow F (-k) * f τ g₀) = fN τ) :
    TateAnalyticChartCompat D φO g₀ k s f :=
  isConvergentQSeries_of_cleared_denom_modularForm hM φO hf (D.φ s).1.1 hD_ne hD_conv hN_conv hmul hev

end AnalyticChartCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
