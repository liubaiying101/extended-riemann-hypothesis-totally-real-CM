module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.OddRankGlue
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.AdelicKernelCuspForm
import Lib.HilbertGalois.Rational.Gamma0UnfoldingDomain
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelLiftProps
import Lib.HilbertGalois.Rational.KernelLiftSeries
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.KernelOmegaMHolomorphic
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelOmegaTauProps
import Lib.HilbertGalois.Rational.PoincareCuspBound
import Lib.HilbertGalois.Rational.PoincareUnfolding
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertGalois.Rational.RatClassicalBounds
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.SaitoShintaniOfKernel
import Lib.HilbertGalois.Rational.ShiftedLatticeAction
import Lib.HilbertGalois.Rational.ShiftedOmegaFourier
import Lib.HilbertGalois.Rational.SquareClassMatrixProps
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.Analytic.QExpansion
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Proofs of `KernelLiftProp`, `SaitoShintaniLiftProp`, and `RationalOrdinaryGaloisRepProp`

* `qExp_kernelLiftAdelic_coeff`: Fubini on `unitCube (shiftedPeriod d 𝔟_c) × gamma0FundDom N` +
  `fourierCoeff_scale_pos` + `peterssonGamma0_poincareSeries` proves
  `(qExp P' k (kernelLiftAdelic ... g)).coeff 𝔪 = kernelLiftConst · bcCoeff ... 𝔪`
  for every nonzero integral ideal `𝔪` of `𝓞 (realQuadField d)` (principal and non-principal).
* `kernelLiftProp_proved`: proves `KernelLiftProp`.
* `saitoShintaniLiftProp_proved`: proves `SaitoShintaniLiftProp`.
* `rationalOrdinaryGaloisRepProp_of_higherDegree_proved`: proves
  `HigherDegreeOrdinaryGaloisRepProp → RationalOrdinaryGaloisRepProp`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

open scoped MatrixGroups

private abbrev FQ (d : ℕ) := FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)

private lemma dual_shiftedPeriod_eq_local {d : ℕ} (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    FractionalIdeal.dual ℤ ℚ (shiftedPeriod d 𝔟 : FQ d) = (shiftedIdeal d 𝔟 : FQ d) := by
  rw [shiftedPeriod, Units.val_mul, Units.val_inv_eq_inv_val, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal,
    FractionalIdeal.dual_eq_mul_inv, mul_inv, inv_inv, Units.val_one, inv_one, one_mul, mul_left_comm,
    mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one]

private lemma measurableSet_gamma0FundDom {N : ℕ} (hN : 1 ≤ N) : MeasurableSet (gamma0FundDom N) := by
  have : Finite (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter) := by
    have : NeZero N := ⟨by omega⟩; have := Subgroup.instFiniteIndexWithCenter (CongruenceSubgroup.Gamma0 N)
    exact Subgroup.finite_quotient_of_finiteIndex
  exact (isOpen_iUnion fun q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter ↦
    ModularGroup.isOpen_smul_fdo ((q.out : SL(2, ℤ)))⁻¹).measurableSet

private lemma diagGLF_inv_mul_cancel {F : Type*} [Field F] (α : Fˣ) : diagGLF α⁻¹ 1 * diagGLF α 1 = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGLF]

private lemma norm_petersson_sl_smul_fdo_le {k : ℕ} (hk3 : 3 ≤ k) {f g : ℍ → ℂ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) {γ : SL(2, ℤ)} {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo)
    (hf : ‖(((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) * f (γ • τ)‖ ≤ C * τ.im ^ (1 - (k : ℝ)))
    (hg : ‖g (γ • τ)‖ * (γ • τ).im ^ ((k : ℝ) / 2) ≤ M) :
    ‖UpperHalfPlane.petersson (k : ℤ) f g (γ • τ)‖ ≤ C * M * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2) := by
  set j : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hj0 : j ≠ 0 := by simpa [j, UpperHalfPlane.denom, algebraMap_int_eq] using
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hj_pos : 0 < ‖j‖ := norm_pos_iff.mpr hj0
  have him : (γ • τ).im = τ.im / ‖j‖ ^ 2 := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    change (γ • τ).im = _; rw [MulAction.compHom_smul_def, h1]
    simp [j, UpperHalfPlane.denom, algebraMap_int_eq, Complex.normSq_eq_norm_sq]
  have hf_le : ‖f (γ • τ)‖ ≤ ‖j‖ ^ (k : ℝ) * C * τ.im ^ (1 - (k : ℝ)) := by
    rw [show f (γ • τ) = j ^ (k : ℤ) * (j ^ (-(k : ℤ)) * f (γ • τ)) by
      rw [← mul_assoc, ← zpow_add₀ hj0, add_neg_cancel, zpow_zero, one_mul], norm_mul, norm_zpow,
      ← Real.rpow_intCast ‖j‖ (k : ℤ), Int.cast_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have hg_im : ‖g (γ • τ)‖ * (γ • τ).im ^ (k : ℝ) ≤ M * (γ • τ).im ^ ((k : ℝ) / 2) := by
    rw [show (γ • τ).im ^ (k : ℝ) = (γ • τ).im ^ ((k : ℝ) / 2) * (γ • τ).im ^ ((k : ℝ) / 2) by
      rw [← Real.rpow_add (γ • τ).im_pos]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (γ • τ).im_pos.le _)
  have him_pow : ‖j‖ ^ (k : ℝ) * (γ • τ).im ^ ((k : ℝ) / 2) = τ.im ^ ((k : ℝ) / 2) := by
    rw [him, Real.div_rpow τ.im_pos.le (sq_nonneg ‖j‖), ← Real.rpow_natCast ‖j‖ 2, ← Real.rpow_mul hj_pos.le,
      show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hj_pos _).ne']
  have hτ_im_ge : Real.sqrt 3 / 2 ≤ τ.im := (abs_le_of_sq_le_sq' (by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (ModularGroup.fdo_subset_fd hτ)
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num; linarith) τ.im_pos.le).2
  have hτ_pow := Real.rpow_le_rpow_of_nonpos (by positivity) hτ_im_ge
    (show 1 - (k : ℝ) / 2 ≤ 0 by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk3; linarith)
  rw [UpperHalfPlane.petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (γ • τ).im_pos.le, ← Real.rpow_intCast, Int.cast_natCast, mul_assoc]
  calc ‖f (γ • τ)‖ * (‖g (γ • τ)‖ * (γ • τ).im ^ (k : ℝ))
      ≤ (‖j‖ ^ (k : ℝ) * C * τ.im ^ (1 - (k : ℝ))) * (M * (γ • τ).im ^ ((k : ℝ) / 2)) := mul_le_mul hf_le hg_im (by positivity) (by positivity)
    _ = C * M * ((‖j‖ ^ (k : ℝ) * (γ • τ).im ^ ((k : ℝ) / 2)) * τ.im ^ (1 - (k : ℝ))) := by ring
    _ = C * M * τ.im ^ (1 - (k : ℝ) / 2) := by rw [him_pow, ← Real.rpow_add τ.im_pos]; congr 2; ring
    _ ≤ C * M * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2) := mul_le_mul_of_nonneg_left hτ_pow (mul_nonneg hC hM)

private lemma fourierCoeff_shiftedLiftFun {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b, b⁻¹ ^ 2 = c)
    (P : PolarizationData ℚ) {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ)
    (c : NarrowClassGroup (realQuadField d)) (νB : 𝓞 (realQuadField d))
    (hνB_mem : νB ∈ shiftedSqConjIdeal d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c))
    (hνB_pos : NumberField.IsTotallyPositive (νB : realQuadField d))
    (hb_dual : ((νB : realQuadField d) / (Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 : realQuadField d)) ∈
      FractionalIdeal.dual ℤ ℚ (shiftedPeriod d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c) : FQ d))
    (hdvd_r : ∀ r ∈ (Nat.divisors ((realQuadNorm d νB).natAbs / (Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1) ^ 2)).filter
      (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c)),
      1 ≤ ((realQuadNorm d νB).natAbs / (Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1) ^ 2) / r ^ 2) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
    let B := Ideal.absNorm 𝔟.1; let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
    fourierCoeff (shiftedPeriod d 𝔟) (shiftedLiftFun d k 𝔫 ψ 𝔟 g) ((νB : realQuadField d) / (B : realQuadField d)) =
      kernelLiftConst d k 𝔫 ψ * ∑ r ∈ (Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span
        {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
        kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ratCoeff P (k : ℤ) g (N𝔪 / r ^ 2) := by
  let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; let B := Ideal.absNorm 𝔟.1
  let N := Ideal.absNorm 𝔫.1; let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
  let I := shiftedPeriod d 𝔟; let b : realQuadField d := (νB : realQuadField d) / (B : realQuadField d)
  let γ := squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); have hB0 : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟
  let αB : (realQuadField d)ˣ := Units.mk0 (B : realQuadField d) (Nat.cast_ne_zero.mpr hB0)
  have hscale_inv : ∀ w : HilbertHalfSpace (realQuadField d), scaleByAbsNormInv d 𝔟 (diagGLF αB 1 • w) = w := fun w ↦ by
    change diagGLF αB⁻¹ 1 • (diagGLF αB 1 • w) = w; rw [← mul_smul, diagGLF_inv_mul_cancel, one_smul]
  let zOf : (Module.Free.ChooseBasisIndex ℤ (I : FQ d) → ℝ) → HilbertHalfSpace (realQuadField d) := fun t ↦ diagGLF αB 1 • realLinComb I t
  let C_char : ℂ := ((B : ℕ) : ℂ) ^ (k : ℤ) * charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1
  let conjTau (τ : ℍ) : ℍ := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩
  have hshift_eq : ∀ t τ, starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 (realLinComb I t) τ) =
      C_char * automorphyFactor (k : ℤ) γ⁻¹ (zOf t) * kernelOmega d k 𝔫 ψ (γ⁻¹ • zOf t) (conjTau τ) := fun t τ ↦ by
    have h1 := shiftedOmegaConj_eq_slash_kernelOmegaConj hd8 hk3 𝔫 hdN ψ hsurj c (zOf t) τ
    dsimp only at h1; rw [hscale_inv] at h1; rw [h1, slash, conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ]; dsimp only [C_char]; ring
  have hrl_cont : Continuous (realLinComb I) := continuous_pi fun w ↦ continuous_induced_rng.mpr <| by
    dsimp only [Function.comp_def]; rw [show (fun t ↦ (realLinComb I t w : ℂ)) = fun t ↦ (↑(∑ j, t j * realEmb w (basisOfFractionalIdeal (realQuadField d) I j)) : ℂ) + Complex.I from rfl]; fun_prop
  have hsmul_cont : ∀ g' : GL (Fin 2) (realQuadField d), Continuous fun z : HilbertHalfSpace (realQuadField d) ↦ g' • z :=
    fun g' ↦ continuous_pi fun w ↦ (continuous_const_smul (toGLReal w g')).comp (continuous_apply w)
  have hz_cont := (hsmul_cont (diagGLF αB 1)).comp hrl_cont; have hγz_cont := (hsmul_cont γ⁻¹).comp hz_cont
  have haut_cont : Continuous (fun t ↦ automorphyFactor (k : ℤ) γ⁻¹ (zOf t)) := continuous_const.mul (continuous_finsetProd Finset.univ fun w _ ↦
    ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp ((continuous_apply w).comp hz_cont))).add continuous_const).zpow₀ _ fun t ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _))
  have hg_cont := continuous_ratClassical (ModularFormsChar_le (k : ℤ) 𝔫 ψ (CuspFormsChar_le_ModularFormsChar _ _ _ hg))
  have him_cont : Continuous (fun τ : ℍ ↦ (τ.im : ℂ) ^ (k : ℤ)) := (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).zpow₀ (k : ℤ) fun τ ↦ Or.inl (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')
  have heF_cont : Continuous (fun t ↦ (eF b (realLinComb I t))⁻¹) := Continuous.inv₀ (Complex.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum Finset.univ fun w _ ↦ continuous_const.mul (UpperHalfPlane.continuous_coe.comp ((continuous_apply w).comp hrl_cont))))) fun _ ↦ Complex.exp_ne_zero _
  have homegaM_cont : ∀ m : ℕ, Continuous (fun z' : HilbertHalfSpace (realQuadField d) ↦ kernelOmegaM d k 𝔫 ψ (m + 1) z') := fun m ↦
    ((isHolomorphic_kernelOmegaM hd8 hk3 𝔫 ψ (Nat.succ_pos m)).continuousOn.comp_continuous (continuous_pi fun w ↦
      UpperHalfPlane.continuous_coe.comp (continuous_apply w)) fun z w ↦ (z w).im_pos).congr fun z ↦ by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z _).im_pos]
  let μ₁ := (volume : Measure _).restrict (unitCube I); let μ₂ := (volume : Measure ℍ).restrict (gamma0FundDom N)
  have hint_fub : Integrable (Function.uncurry fun t τ ↦ UpperHalfPlane.petersson (k : ℤ)
      (shiftedOmegaConj d k 𝔫 ψ 𝔟 (realLinComb I t)) (ratClassical g) τ * (eF b (realLinComb I t))⁻¹) (μ₁.prod μ₂) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun t (τ : ℍ) ↦ UpperHalfPlane.petersson (k : ℤ)
        (shiftedOmegaConj d k 𝔫 ψ 𝔟 (realLinComb I t)) (ratClassical g) τ * (eF b (realLinComb I t))⁻¹) (μ₁.prod μ₂) := by
      let Fn : ℕ → (_ × ℍ) → ℂ := fun n p ↦ (C_char * automorphyFactor (k : ℤ) γ⁻¹ (zOf p.1) *
        ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) (γ⁻¹ • zOf p.1) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (-starRingEnd ℂ (p.2 : ℂ)))) *
        ratClassical g p.2 * (p.2.im : ℂ) ^ (k : ℤ) * (eF b (realLinComb I p.1))⁻¹
      have hfn_cont : ∀ n : ℕ, Continuous (Fn n) := fun n ↦ (((((continuous_const.mul (haut_cont.comp continuous_fst)).mul
        (continuous_finsetSum (Finset.range n) fun m _ ↦ (continuous_const.mul ((homegaM_cont m).comp (hγz_cont.comp continuous_fst))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (continuous_neg.comp (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp continuous_snd))))))).mul
        (hg_cont.comp continuous_snd)).mul (him_cont.comp continuous_snd)).mul (heF_cont.comp continuous_fst))
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n ↦ (hfn_cont n).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
      have hhs_tend := (((((summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ (γ⁻¹ • zOf p.1) (conjTau p.2)).1.of_norm).hasSum.mul_left
        (C_char * automorphyFactor (k : ℤ) γ⁻¹ (zOf p.1))).mul_right (ratClassical g p.2 * (p.2.im : ℂ) ^ (k : ℤ))).mul_right
        (eF b (realLinComb I p.1))⁻¹).tendsto_sum_nat
      convert hhs_tend using 1
      · ext n; simp only [Fn, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      · congr 1; simp only [Function.uncurry, UpperHalfPlane.petersson, hshift_eq p.1 p.2, kernelOmega]; ring
    have hK_comp : IsCompact (unitCube I) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmin_im : ∀ w, ∃ δw : ℝ, 0 < δw ∧ ∀ t ∈ unitCube I, δw ≤ ((γ⁻¹ • zOf t) w).im := fun w ↦ by
      obtain ⟨t₀, _, hmin⟩ := hK_comp.exists_isMinOn ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
        (UpperHalfPlane.continuous_im.comp ((continuous_apply w).comp hγz_cont)).continuousOn
      exact ⟨((γ⁻¹ • zOf t₀) w).im, ((γ⁻¹ • zOf t₀) w).im_pos, fun t ht ↦ hmin ht⟩
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := hmin_im (realQuadPosPlace d); obtain ⟨δ₂, hδ₂, hbd₂⟩ := hmin_im (realQuadNegPlace d)
    have hδ_all : ∀ t ∈ unitCube I, ∀ w, min δ₁ δ₂ ≤ ((γ⁻¹ • zOf t) w).im := fun t ht w ↦ by
      have hw := (realQuad_places_univ (Fact.out : d.Prime)).2 ▸ Finset.mem_univ w; rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (min_le_left _ _).trans (hbd₁ t ht)
      · exact (min_le_right _ _).trans (hbd₂ t ht)
    obtain ⟨A₁, hA₁⟩ := hK_comp.exists_bound_of_continuousOn haut_cont.continuousOn
    obtain ⟨C_Ω, hC_Ω, hΩ_bd⟩ := exists_kernelOmegaConj_slash_bound hd8 hk hk3 𝔫 hdN ψ hodd
      (squareClassPolarization d (liftLevel d (dLevel d 𝔫)) hsurj) (squareClassPolarization_t_one d (liftLevel d (dLevel d 𝔫)) hsurj) (lt_min hδ₁ hδ₂)
    obtain ⟨M_g, hM_g, hg_bd⟩ := exists_bound_ratClassical hg
    let C_b : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w b)
    have hC_b : ∀ t, ‖(eF b (realLinComb I t))⁻¹‖ = C_b := fun t ↦ by rw [norm_inv, eF, Complex.norm_exp, ← Real.exp_neg]; congr 1; simp [realLinComb, UpperHalfPlane.coe_vadd, Complex.mul_re, Finset.mul_sum]
    have : IsFiniteMeasure μ₁ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure μ₂ := ⟨by rw [Measure.restrict_apply_univ]; exact volume_gamma0FundDom_lt_top hN1⟩
    refine Integrable.of_bound hmeas (‖C_char‖ * max A₁ 0 * (C_Ω * M_g * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2)) * C_b) ?_
    rw [show μ₁.prod μ₂ = (volume.prod volume).restrict (unitCube I ×ˢ gamma0FundDom N) from by dsimp only [μ₁, μ₂]; rw [Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod (measurableSet_gamma0FundDom hN1))] with p ⟨ht, hτ⟩
    rcases Set.mem_iUnion.mp hτ with ⟨q, τ₀, hτ₀, hp2⟩; dsimp only at hp2
    have hshift_le : ‖UpperHalfPlane.petersson (k : ℤ) (shiftedOmegaConj d k 𝔫 ψ 𝔟 (realLinComb I p.1))
        (ratClassical g) (((q.out : SL(2, ℤ)))⁻¹ • τ₀)‖ ≤ ‖C_char‖ * max A₁ 0 * (C_Ω * M_g * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2)) := by
      have hpet_eq : ‖kernelOmega d k 𝔫 ψ (γ⁻¹ • zOf p.1) (conjTau (((q.out : SL(2, ℤ)))⁻¹ • τ₀))‖ *
          ‖ratClassical g (((q.out : SL(2, ℤ)))⁻¹ • τ₀)‖ * ‖((((q.out : SL(2, ℤ)))⁻¹ • τ₀).im : ℂ) ^ (k : ℤ)‖ =
          ‖UpperHalfPlane.petersson (k : ℤ) (kernelOmegaConj d k 𝔫 ψ (γ⁻¹ • zOf p.1)) (ratClassical g) (((q.out : SL(2, ℤ)))⁻¹ • τ₀)‖ := by
        rw [← conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ, UpperHalfPlane.petersson, norm_mul, norm_mul]
      rw [UpperHalfPlane.petersson, hshift_eq, norm_mul, norm_mul, norm_mul, norm_mul,
        mul_assoc (‖C_char‖ * ‖automorphyFactor (k : ℤ) γ⁻¹ (zOf p.1)‖), mul_assoc (‖C_char‖ * ‖automorphyFactor (k : ℤ) γ⁻¹ (zOf p.1)‖), hpet_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hA₁ p.1 ht).trans (le_max_left _ _)) (norm_nonneg _))
        (norm_petersson_sl_smul_fdo_le hk3 hC_Ω.le hM_g hτ₀ (hΩ_bd _ (hδ_all p.1 ht) ((q.out : SL(2, ℤ)))⁻¹ τ₀ hτ₀) (hg_bd _)) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ _))
    change ‖UpperHalfPlane.petersson (k : ℤ) (shiftedOmegaConj d k 𝔫 ψ 𝔟 (realLinComb I p.1)) (ratClassical g) p.2 * (eF b (realLinComb I p.1))⁻¹‖ ≤ _
    rw [← hp2, norm_mul, hC_b]; exact mul_le_mul_of_nonneg_right hshift_le (Real.exp_pos _).le
  have hfc_eq : fourierCoeff I (shiftedLiftFun d k 𝔫 ψ 𝔟 g) b = ∫ τ in gamma0FundDom N,
      fourierCoeff I (fun w ↦ starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 w τ)) b * (ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)) := by
    rw [fourierCoeff_of_mem_dual _ hb_dual]
    calc _ = ∫ t in unitCube I, ∫ τ in gamma0FundDom N, UpperHalfPlane.petersson (k : ℤ)
          (shiftedOmegaConj d k 𝔫 ψ 𝔟 (realLinComb I t)) (ratClassical g) τ * (eF b (realLinComb I t))⁻¹ :=
          setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ by
            dsimp only [N]; simp only [shiftedLiftFun, peterssonGamma0, UpperHalfPlane.peterssonInner_def, ← integral_mul_const]; rfl
      _ = _ := by
          rw [MeasureTheory.integral_integral_swap hint_fub]; refine setIntegral_congr_fun (measurableSet_gamma0FundDom hN1) fun τ _ ↦ ?_
          rw [fourierCoeff_of_mem_dual _ hb_dual, ← integral_mul_const]
          exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ by simp only [UpperHalfPlane.petersson]; ring
  dsimp only; rw [hfc_eq]
  simp_rw [show ∀ τ, fourierCoeff I (fun w ↦ starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 w τ)) b * (ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)) =
      ∑ r ∈ (Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
        (kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1)) *
          UpperHalfPlane.petersson (k : ℤ) (poincareSeries k N (⇑(ratDirichletChar 𝔫 ψ)) (N𝔪 / r ^ 2)) (ratClassical g) τ from fun τ ↦ by
    rw [fourierCoeff_shiftedOmegaConj_conj hd8 hk hk3 𝔫 hdN ψ hodd hsurj c νB hνB_mem hνB_pos τ, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [UpperHalfPlane.petersson]; ring]
  rw [integral_finsetSum _ fun r hr ↦ (integrableOn_petersson_poincare_gamma0FundDom hk3 hN1 (ratDirichletChar 𝔫 ψ) (hdvd_r r hr) hg_cont (exists_bound_ratClassical hg)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [integral_const_mul]
  have hpet := peterssonGamma0_poincareSeries hk3 (hdvd_r r hr) 𝔫 ψ P hg
  rw [peterssonGamma0, UpperHalfPlane.peterssonInner_def] at hpet; dsimp only [N]; rw [hpet]
  have hnr_ne : ((N𝔪 / r ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdvd_r r hr))
  have hpi_ne : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show ((4 * Real.pi * ((N𝔪 / r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) ^ (k - 1) = ((4 * Real.pi : ℝ) : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) by push_cast; rw [mul_pow]]
  dsimp only [kernelLiftConst]; field_simp [hnr_ne, hpi_ne]

/-- Exact DK `q`-expansion coefficient of `kernelLiftAdelic` at EVERY nonzero integral ideal `𝔪`
(both principal and non-principal narrow ideal classes). -/
theorem qExp_kernelLiftAdelic_coeff {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (P : PolarizationData ℚ) {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ)
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (qExp (squareClassPolarization d (liftLevel d (dLevel d 𝔫)) hsurj) (k : ℤ)
        (kernelLiftAdelic d k 𝔫 ψ hsurj g)).coeff 𝔪 =
      kernelLiftConst d k 𝔫 ψ *
        bcCoeff d k (kernelBCChar d 𝔫 ψ) (ratCoeff P (k : ℤ) g) 𝔪 := by
  let 𝔫' := liftLevel d (dLevel d 𝔫); let P' := squareClassPolarization d 𝔫' hsurj
  let F := kernelLiftAdelic d k 𝔫 ψ hsurj g; let c := posGeneratorClass 𝔪
  let 𝔟 := squareClassIdeal d 𝔫' hsurj c; let B := Ideal.absNorm 𝔟.1
  let 𝔟F : FQ d := FractionalIdeal.mk0 (realQuadField d) 𝔟; let 𝔟cF : FQ d := FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟)
  have hB0 : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟; have hB_pos : 0 < B := Nat.pos_of_ne_zero hB0
  have hF_mod : F ∈ ModularForms (k : ℤ) (K1 𝔫') := CuspForms_le_ModularForms _ _ (kernelLiftAdelic_mem_CuspForms hd8 hk hk3 𝔫 hdN ψ hodd hsurj hg)
  have hconj_mul : 𝔟.1 * (conjIdeal d 𝔟).1 = Ideal.span {(B : 𝓞 (realQuadField d))} := mul_conjIdeal_eq_span_absNorm hd8 𝔟
  have hconj_frac : 𝔟F * 𝔟cF = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (B : realQuadField d) := by
    rw [show 𝔟F = (𝔟.1 : FQ d) from rfl, show 𝔟cF = ((conjIdeal d 𝔟).1 : FQ d) from rfl, ← FractionalIdeal.coeIdeal_mul, hconj_mul, FractionalIdeal.coeIdeal_span_singleton]; simp
  let αB : (realQuadField d)ˣ := Units.mk0 (B : realQuadField d) (Nat.cast_ne_zero.mpr hB0)
  have hαB_pos : NumberField.IsTotallyPositive (αB : realQuadField d) := NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by simpa [αB] using (Nat.cast_pos.mpr hB_pos : (0 : ℝ) < B)
  have hPt : (P'.t c : FQ d) = 𝔟F⁻¹ ^ 2 := by change (((FractionalIdeal.mk0 (realQuadField d) 𝔟)⁻¹ ^ 2 : (FQ d)ˣ).val) = _; rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  have hmul_inv : 𝔟F⁻¹ * 𝔟F ^ 2 = 𝔟F := by rw [sq, ← mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hIJ : (shiftedPeriod d 𝔟 : FQ d) = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((αB⁻¹ : (realQuadField d)ˣ) : realQuadField d) * (periodIdeal P' c : FQ d) := by
    have hspan_inv : FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((αB⁻¹ : (realQuadField d)ˣ) : realQuadField d) = 𝔟F⁻¹ * 𝔟cF⁻¹ := by
      rw [Units.val_inv_eq_inv_val, show (αB : realQuadField d) = B from rfl, ← FractionalIdeal.spanSingleton_inv, ← hconj_frac, mul_inv]
    rw [shiftedPeriod, periodIdeal, Units.val_mul, Units.val_inv_eq_inv_val, shiftedIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_inv, inv_inv, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal,
      Units.val_one, inv_one, one_mul, show (P'.t c : FQ d)⁻¹ = 𝔟F ^ 2 by rw [hPt, inv_pow, inv_inv], hspan_inv, ← mul_assoc (𝔟F⁻¹ * 𝔟cF⁻¹) (𝔟F ^ 2)]
    congr 1; exact (by rw [mul_right_comm, hmul_inv, mul_comm] : 𝔟F * 𝔟cF⁻¹ = 𝔟F⁻¹ * 𝔟cF⁻¹ * 𝔟F ^ 2)
  have hcomp_eq : ∀ w : HilbertHalfSpace (realQuadField d), shiftedLiftFun d k 𝔫 ψ 𝔟 g w = ((B : ℕ) : ℂ) ^ (k : ℤ) * component P' c F (diagGLF αB 1 • w) := fun w ↦ by
    have h1 := component_kernelLiftAdelic_eq_shifted hd8 hk hk3 𝔫 hdN ψ hodd hsurj hg c (diagGLF αB 1 • w); dsimp only at h1
    rw [show scaleByAbsNormInv d 𝔟 (diagGLF αB 1 • w) = w by change diagGLF αB⁻¹ 1 • (diagGLF αB 1 • w) = w; rw [← mul_smul, diagGLF_inv_mul_cancel, one_smul]] at h1
    change component P' c F (diagGLF αB 1 • w) = ((B : ℕ) : ℂ) ^ (-(k : ℤ)) * shiftedLiftFun d k 𝔫 ψ 𝔟 g w at h1
    rw [h1, ← mul_assoc, ← zpow_add₀ (Nat.cast_ne_zero.mpr hB0), add_neg_cancel, zpow_zero, one_mul]
  have hhol_shift : IsHolomorphic (shiftedLiftFun d k 𝔫 ψ 𝔟 g) := by
    have hαB_mem : diagGLF αB 1 ∈ GL2Plus (realQuadField d) := by simpa [mem_GL2Plus_iff, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two] using hαB_pos
    have hnorm_pos : 0 < (Algebra.norm ℚ (B : realQuadField d) : ℝ) := by exact_mod_cast NumberField.norm_pos_of_isTotallyPositive αB.ne_zero hαB_pos
    let R : ℝ := (Algebra.norm ℚ (B : realQuadField d) : ℚ)
    have hne : ((R ^ ((k : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnorm_pos _).ne'
    have hsl : ∀ w, slash (k : ℤ) (diagGLF αB 1) (component P' c F) w = ((R ^ ((k : ℝ) / 2) : ℝ) : ℂ) * component P' c F (diagGLF αB 1 • w) := fun w ↦ by
      have hdet : (diagGLF αB 1).det = αB := Units.ext <| by simp [diagGLF]
      have hnorm : detNormFactor (k : ℤ) (diagGLF αB 1) = ((R ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by rw [detNormFactor, hdet, show (αB : realQuadField d) = B from rfl, abs_of_pos hnorm_pos]; rfl
      rw [slash, automorphyFactor, hnorm]; simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
    let C₀ : ℂ := ((B : ℕ) : ℂ) ^ (k : ℤ) / ((R ^ ((k : ℝ) / 2) : ℝ) : ℂ)
    rw [show shiftedLiftFun d k 𝔫 ψ 𝔟 g = C₀ • slash (k : ℤ) (diagGLF αB 1) (component P' c F) by ext w; simp only [Pi.smul_apply, smul_eq_mul, hsl, hcomp_eq, C₀]; field_simp [hne]]
    exact ((component_isHolomorphic P' c hF_mod).slash (k : ℤ) hαB_mem).smul C₀
  have hper_shift : IsPeriodic (shiftedPeriod d 𝔟) (shiftedLiftFun d k 𝔫 ψ 𝔟 g) := fun β hβ w ↦ by
    have hβ' : (B : realQuadField d) * β ∈ (periodIdeal P' c : FQ d) := by
      have hmem := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 (realQuadField d))⁰ (B : realQuadField d)) hβ
      rwa [hIJ, ← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰),
        show (B : realQuadField d) * ((αB⁻¹ : (realQuadField d)ˣ) : realQuadField d) = 1 from by rw [Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB0),
        map_one (FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰), one_mul] at hmem
    have hsmul_add : diagGLF αB 1 • addReal β w = addReal ((B : realQuadField d) * β) (diagGLF αB 1 • w) := by
      ext v; have hdet : 0 < ((toGLReal v (diagGLF αB 1)).det : ℝ) := by simpa [toGLReal, diagGLF, αB] using (Nat.cast_pos.mpr hB_pos : (0 : ℝ) < B)
      simp only [HilbertModularForms.smul_apply, addReal]
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, diagGLF, show (αB : realQuadField d) = B from rfl, map_mul]; ring
    have hper_c : IsPeriodic (periodIdeal P' c) (component P' c F) := fun γ hγ z ↦
      (slash_upperRightHom (k : ℤ) γ (component P' c F) z).symm.trans (congrFun (component_slash_eq P' hF_mod ((unipotentAdd_mem_Gamma_iff P' 𝔫' c γ).mpr hγ)) z)
    rw [hcomp_eq, hcomp_eq, hsmul_add, hper_c _ hβ']
  have hgen := posGenerator_spec P' 𝔪; let b_𝔪 := posGenerator P' 𝔪
  have hspan_nu : FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((B : realQuadField d) ^ 2 * b_𝔪) = ((𝔪.1 * shiftedSqConjIdeal d 𝔟 : Ideal (𝓞 (realQuadField d))) : FQ d) := by
    rw [map_mul, show FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((B : realQuadField d) ^ 2) = 𝔟F ^ 2 * 𝔟cF ^ 2 by rw [map_pow, ← hconj_frac, mul_pow],
      hgen.2, hPt, show (𝔟F ^ 2 * 𝔟cF ^ 2) * ((𝔪.1 : FQ d) * 𝔟F⁻¹ ^ 2) = (𝔪.1 : FQ d) * (𝔟F * 𝔟F⁻¹) ^ 2 * 𝔟cF ^ 2 by ring,
      ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one, FractionalIdeal.coeIdeal_mul, shiftedSqConjIdeal, FractionalIdeal.coeIdeal_pow]
    dsimp only [𝔟cF]; rw [FractionalIdeal.coe_mk0]
  obtain ⟨νB, hνB_eq⟩ := (FractionalIdeal.mem_one_iff (𝓞 (realQuadField d))⁰).mp
    ((show FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((B : realQuadField d) ^ 2 * b_𝔪) ≤ 1 by rw [hspan_nu]; exact FractionalIdeal.coeIdeal_le_one) (FractionalIdeal.mem_spanSingleton_self _ _))
  have hνB_span : Ideal.span {νB} = 𝔪.1 * shiftedSqConjIdeal d 𝔟 := by apply FractionalIdeal.coeIdeal_injective (K := realQuadField d); dsimp only; rw [FractionalIdeal.coeIdeal_span_singleton, ← hspan_nu, hνB_eq]
  have hνB_mem : νB ∈ shiftedSqConjIdeal d 𝔟 := (show Ideal.span {νB} ≤ shiftedSqConjIdeal d 𝔟 by rw [hνB_span]; exact Ideal.mul_le_right) (Ideal.mem_span_singleton_self νB)
  have hνB_pos : NumberField.IsTotallyPositive (νB : realQuadField d) := by change NumberField.IsTotallyPositive (algebraMap (𝓞 (realQuadField d)) (realQuadField d) νB); rw [hνB_eq, sq]; exact (hαB_pos.mul hαB_pos).mul hgen.1
  have hconj_norm : Ideal.absNorm (conjIdeal d 𝔟).1 = B := by
    have h1 := congrArg Ideal.absNorm hconj_mul
    rw [map_mul, Ideal.absNorm_span_singleton, show (B : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) B by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime Fact.out, ← Nat.cast_pow, Int.natAbs_natCast, sq] at h1
    exact Nat.mul_left_cancel hB_pos h1
  have hN𝔪_eq : (realQuadNorm d νB).natAbs / B ^ 2 = Ideal.absNorm 𝔪.1 := by
    rw [show (realQuadNorm d νB).natAbs = Ideal.absNorm 𝔪.1 * B ^ 2 by rw [show (realQuadNorm d νB).natAbs = Ideal.absNorm (Ideal.span {νB}) from
      (Ideal.absNorm_span_singleton νB).symm, hνB_span, shiftedSqConjIdeal, map_mul, map_pow, hconj_norm], Nat.mul_div_cancel _ (pow_pos hB_pos 2)]
  have hfilter : (Nat.divisors ((realQuadNorm d νB).natAbs / B ^ 2)).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟) =
      (Nat.divisors (Ideal.absNorm 𝔪.1)).filter (fun r : ℕ ↦ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1) := by
    rw [hN𝔪_eq]; ext r; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; rw [← Ideal.span_singleton_le_iff_mem, hνB_span, Ideal.dvd_iff_le]
    let U := (FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟)) ^ 2
    have hU : (U : FQ d) = (shiftedSqConjIdeal d 𝔟 : FQ d) := by change ((FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) ^ 2 : (FQ d)ˣ) : FQ d) = _; rw [Units.val_pow_eq_pow_val, FractionalIdeal.coe_mk0, shiftedSqConjIdeal, FractionalIdeal.coeIdeal_pow]
    constructor
    · intro hle; have hmul_inv := mul_le_mul_of_nonneg_right (show (𝔪.1 : FQ d) * (U : FQ d) ≤ (Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} : FQ d) * (U : FQ d) by
        rw [hU, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]; exact (FractionalIdeal.coeIdeal_le_coeIdeal (realQuadField d)).mpr hle) (zero_le : (0 : FQ d) ≤ (U⁻¹ : FQ d))
      simp only [mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul_inv; exact (FractionalIdeal.coeIdeal_le_coeIdeal (realQuadField d)).mp hmul_inv
    · intro hle; rw [← FractionalIdeal.coeIdeal_le_coeIdeal (realQuadField d), FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
      exact mul_le_mul_of_nonneg_right ((FractionalIdeal.coeIdeal_le_coeIdeal (realQuadField d)).mpr hle) (zero_le : (0 : FQ d) ≤ _)
  have hdvd_r : ∀ r ∈ (Nat.divisors ((realQuadNorm d νB).natAbs / B ^ 2)).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
      1 ≤ ((realQuadNorm d νB).natAbs / B ^ 2) / r ^ 2 := fun r hr ↦ by
    rw [hfilter, Finset.mem_filter] at hr
    have hsq : r ^ 2 ∣ Ideal.absNorm 𝔪.1 := by
      have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hr.2)
      rwa [Ideal.absNorm_span_singleton, show ((r : ℕ) : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) r by simp,
        Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime Fact.out, ← Nat.cast_pow, Int.natAbs_natCast] at h
    rw [hN𝔪_eq]; exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2))) hsq) (pow_pos (Nat.pos_of_mem_divisors hr.1) 2)
  have hνB_div : (νB : realQuadField d) / (B : realQuadField d) = (B : realQuadField d) * b_𝔪 := by
    change (algebraMap (𝓞 (realQuadField d)) (realQuadField d) νB) / _ = _; rw [hνB_eq, sq, mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hB0)]
  have hb_dual : ((νB : realQuadField d) / (B : realQuadField d)) ∈ FractionalIdeal.dual ℤ ℚ (shiftedPeriod d 𝔟 : FQ d) := by
    rw [dual_shiftedPeriod_eq_local]
    have hle : FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((νB : realQuadField d) / (B : realQuadField d)) ≤ (shiftedIdeal d 𝔟 : FQ d) := by
      rw [hνB_div, map_mul, ← hconj_frac, hgen.2, hPt, shiftedIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
        show (𝔟F * 𝔟cF) * ((𝔪.1 : FQ d) * 𝔟F⁻¹ ^ 2) = (𝔪.1 : FQ d) * (𝔟F * 𝔟F⁻¹) * (𝔟F⁻¹ * 𝔟cF) by ring,
        ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      change (𝔪.1 : FQ d) * (𝔟F⁻¹ * 𝔟cF) ≤ 𝔟F⁻¹ * 𝔟cF; simpa using mul_le_mul_of_nonneg_right (FractionalIdeal.coeIdeal_le_one (I := 𝔪.1)) (zero_le : (0 : FQ d) ≤ _)
    exact hle (FractionalIdeal.mem_spanSingleton_self _ _)
  have hnf : normFactor P' (k : ℤ) c = ((B : ℕ) : ℂ) ^ (k : ℤ) := by
    rw [normFactor, show FractionalIdeal.absNorm (P'.t c : FQ d) = ((B : ℚ) ^ 2)⁻¹ by rw [hPt, map_pow, map_inv₀]; dsimp only [𝔟F]; rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, inv_pow]]
    push_cast; rw [Real.inv_rpow (sq_nonneg _), neg_div, Real.rpow_neg (sq_nonneg _), inv_inv, ← Real.rpow_natCast (B : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg B), show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]; simp
  have hfc_comp : fourierCoeff (periodIdeal P' c) (component P' c F) b_𝔪 = ((B : ℕ) : ℂ) ^ (-(k : ℤ)) *
      fourierCoeff (shiftedPeriod d 𝔟) (shiftedLiftFun d k 𝔫 ψ 𝔟 g) ((νB : realQuadField d) / (B : realQuadField d)) := by
    rw [show component P' c F = ((B : ℕ) : ℂ) ^ (-(k : ℤ)) • fun z ↦ shiftedLiftFun d k 𝔫 ψ 𝔟 g (diagGLF αB⁻¹ 1 • z) by ext z; exact component_kernelLiftAdelic_eq_shifted hd8 hk hk3 𝔫 hdN ψ hodd hsurj hg c z,
      fourierCoeff_smul, fourierCoeff_scale_pos hαB_pos.inv hIJ hhol_shift hper_shift b_𝔪]
    congr 2; change ((αB⁻¹ : (realQuadField d)ˣ) : realQuadField d)⁻¹ * b_𝔪 = _; rw [Units.val_inv_eq_inv_val, inv_inv, show (αB : realQuadField d) = B from rfl, hνB_div]
  change fourierCoeff (periodIdeal P' c) (component P' c F) b_𝔪 * normFactor P' (k : ℤ) c = _
  rw [hfc_comp, hnf, fourierCoeff_shiftedLiftFun hd8 hk hk3 𝔫 hdN ψ hodd hsurj P hg c νB hνB_mem hνB_pos hb_dual hdvd_r,
    hfilter, hN𝔪_eq, show ∀ x y z w : ℂ, (y * (x * z)) * w = x * (y * w) * z by intros; ring, ← zpow_add₀ (Nat.cast_ne_zero.mpr hB0), neg_add_cancel, zpow_zero, mul_one, bcCoeff]

/-- **Unconditional discharge of `KernelLiftProp` (`T-Q1` Stage 2):** explicit Saito–Shintani
theta-kernel base change over `K_d = ℚ(√d)` at level `𝔫 d 𝓞_{K_d}` with `C₂ = 0`. -/
theorem kernelLiftProp_proved : KernelLiftProp := by
  intro d ℓ k T _ _ _ hk_odd hk3 𝔫 hℓ_dvd hsplit O' _ _ _ _ _ ι _ ψ P g hg a α _ _
  have : Fact d.Prime := ⟨hsplit.1⟩; have hd8 := hsplit.2.2.1; have hdN := hsplit.2.2.2.1
  let ψℂ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map ι.toMonoidHom).comp ψ
  have hsurj := exists_inv_sq_eq_narrowClass (d := d) hd8; let P' := squareClassPolarization d (liftLevel d (dLevel d 𝔫)) hsurj
  obtain ⟨wd, hwd⟩ := exists_prime_above_d (d := d)
  have hε := isBCChar_kernelBCChar hd8 𝔫 ι ψ; have hεℓ := kernelBCChar_ell (d := d) 𝔫 hℓ_dvd ψℂ
  have hC₁ := kernelLiftConst_ne_zero hd8 hk3 𝔫 hdN ψℂ
  by_cases hg0 : g = 0
  · refine ⟨P', kernelBCChar d 𝔫 ψℂ, kernelLiftConst d k 𝔫 ψℂ, 0, wd, 0, hε, hεℓ, hwd, Or.inl hC₁, Submodule.zero_mem _, fun 𝔪 ↦ ?_⟩
    have hrat0 : ∀ n, ratCoeff P (k : ℤ) g n = 0 := fun n ↦ by
      rw [hg0]; unfold ratCoeff; split_ifs <;> [rfl; simp [qExp, QExpansion.coeff, component, show (fun _ : HilbertHalfSpace ℚ ↦ (0 : ℂ)) = 0 from rfl]]
    simp [qExp, QExpansion.coeff, component, show (fun _ : HilbertHalfSpace (realQuadField d) ↦ (0 : ℂ)) = 0 from rfl, bcCoeff, hrat0]
  · refine ⟨P', kernelBCChar d 𝔫 ψℂ, kernelLiftConst d k 𝔫 ψℂ, 0, wd, kernelLiftAdelic d k 𝔫 ψℂ hsurj g, hε, hεℓ, hwd, Or.inl hC₁, ?_, fun 𝔪 ↦ ?_⟩
    · rw [show (Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ)) = liftNebentypus d 𝔫 ψℂ by ext; rfl]
      exact kernelLiftAdelic_mem_CuspFormsChar hd8 hk_odd hk3 𝔫 hdN ψℂ (ratDirichletChar_neg_one_of_ne_zero hk_odd hg hg0) hsurj hg
    · rw [zero_mul, add_zero]; exact qExp_kernelLiftAdelic_coeff hd8 hk_odd hk3 𝔫 hdN ψℂ (ratDirichletChar_neg_one_of_ne_zero hk_odd hg hg0) hsurj P hg 𝔪

/-- **Unconditional discharge of `SaitoShintaniLiftProp` (`T-Q1` Stage 2).** -/
theorem saitoShintaniLiftProp_proved : SaitoShintaniLiftProp := by
  exact saitoShintaniLiftProp_of_kernelLift kernelLiftProp_proved

/-- **Final discharge of Track `T-Q1` (Seam `G-#5`):** `HigherDegreeOrdinaryGaloisRepProp` implies
`RationalOrdinaryGaloisRepProp` unconditionally via `saitoShintaniLiftProp_proved`. -/
theorem rationalOrdinaryGaloisRepProp_of_higherDegree_proved
    (hHigh : HigherDegreeOrdinaryGaloisRepProp) : RationalOrdinaryGaloisRepProp :=
  rationalOrdinaryGaloisRepProp_of_higherDegree saitoShintaniLiftProp_proved hHigh

end Lib.HilbertGalois.Rational
