module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertGalois.Rational.RatClassicalBounds
import Lib.Speed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Vertical-strip integral evaluation via `Γ(k - 1) = (k - 2)!`

* `integral_exp_mul_pow_Ioi`: `∫ y ∈ (0, ∞), exp(-a y) y^m = m! / a^{m + 1}` (`a > 0`).
* `integrableOn_petersson_exp_verticalStrip`: integrability of `petersson k (e_n) g` on
  `verticalStrip` for `3 ≤ k`, `1 ≤ n`, and continuous `g` with `‖g τ‖ · (Im τ)^{k/2} ≤ M`.
* `setIntegral_petersson_exp_verticalStrip`: evaluates `∫_{verticalStrip} petersson k (e_n) g_cl`
  as `((k - 2)! / (4π n)^{k - 1}) · ratCoeff P k g n`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Elementary Gamma integral `∫_{y > 0} exp(-a y) y^m dy = m! / a^{m + 1}` (`0 < a`). -/
theorem integral_exp_mul_pow_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-a * y) * y ^ m =
      (Nat.factorial m : ℝ) / a ^ (m + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hGamma : (Nat.factorial m : ℝ) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ m := by
    rw [← Real.Gamma_nat_eq_factorial m, Real.Gamma_eq_integral hm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hscale := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ Real.exp (-x) * x ^ m) 0 ha
  rw [mul_zero, smul_eq_mul, ← hGamma] at hscale
  have hpow : (fun y : ℝ ↦ Real.exp (-a * y) * y ^ m) =
      fun y : ℝ ↦ (a ^ m)⁻¹ * (Real.exp (-(a * y)) * (a * y) ^ m) := by
    ext y
    rw [mul_pow, neg_mul]
    have ha0 : a ^ m ≠ 0 := pow_ne_zero m ha.ne'
    field_simp [ha0]
  rw [hpow, integral_const_mul, hscale]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [ha0]
  ring

private lemma measurableSet_verticalStrip : MeasurableSet verticalStrip :=
  measurableSet_Ico.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable

private lemma continuousOn_ofComplex :
    ContinuousOn UpperHalfPlane.ofComplex upperHalfPlaneSet := by
  rw [continuousOn_iff_continuous_domRestrict,
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
  refine continuous_subtypeVal.congr fun w ↦ ?_
  exact congr_arg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos w.2).symm

private lemma indicator_verticalStrip_eqOn (φ : UpperHalfPlane → ℂ) :
    Set.EqOn
      (fun p : ℝ × ℝ ↦
        (p.2 ^ 2)⁻¹ • verticalStrip.indicator φ
          (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)))
      ((Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ ↦
          (p.2 ^ 2)⁻¹ • φ (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p))))
      (Set.univ ×ˢ Set.Ioi 0) := by
  intro p hp
  have hy : 0 < p.2 := hp.2
  have hmem : UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p) ∈
      verticalStrip ↔ p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)]
    simp [verticalStrip, hy]
  by_cases hp' : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)
  · dsimp only
    rw [Set.indicator_of_mem (hmem.mpr hp'), Set.indicator_of_mem hp']
  · dsimp only
    rw [Set.indicator_of_notMem (mt hmem.mp hp'), Set.indicator_of_notMem hp', smul_zero]

private lemma integrableOn_verticalStrip_iff (φ : UpperHalfPlane → ℂ) :
    IntegrableOn φ verticalStrip ↔
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          (p.2 ^ 2)⁻¹ • φ (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)))
        (Set.Ico 0 1 ×ˢ Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_verticalStrip, UpperHalfPlane.volume_def,
    integrable_withDensity_iff_integrable_coe_smul
      (f := fun z : UpperHalfPlane ↦ (1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) (by fun_prop)]
  let g : ℂ → ℂ := fun w ↦ (w.im ^ 2)⁻¹ • verticalStrip.indicator φ (UpperHalfPlane.ofComplex w)
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict upperHalfPlaneSet) :=
    ⟨UpperHalfPlane.measurable_coe, by
      rw [UpperHalfPlane.measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]⟩
  have h1 : Integrable
      (fun z : UpperHalfPlane ↦
        ((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : ℝ) • verticalStrip.indicator φ z)
      (volume.comap UpperHalfPlane.coe) ↔ IntegrableOn g upperHalfPlaneSet := by
    have hcomp : (fun z : UpperHalfPlane ↦
        ((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : ℝ) • verticalStrip.indicator φ z) =
        g ∘ UpperHalfPlane.coe := by
      ext z; simp [g, UpperHalfPlane.ofComplex_apply, one_div]
    rw [hcomp]
    exact hmp.integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe
  let G : ℝ × ℝ → ℂ := fun p ↦
    (p.2 ^ 2)⁻¹ • verticalStrip.indicator φ
      (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p))
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      upperHalfPlaneSet := by
    ext w; simp [upperHalfPlaneSet]
  have h2 : IntegrableOn g upperHalfPlaneSet ↔ IntegrableOn G (Set.univ ×ˢ Set.Ioi 0) := by
    have hcomp : g = G ∘ Complex.measurableEquivRealProd := by ext w; simp [G, g]
    rw [← hpre, hcomp]
    exact Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding
  have h3 : IntegrableOn G (Set.univ ×ˢ Set.Ioi 0) ↔
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          (p.2 ^ 2)⁻¹ • φ (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)))
        (Set.Ico 0 1 ×ˢ Set.Ioi 0) := by
    rw [integrableOn_congr_fun (indicator_verticalStrip_eqOn φ)
        (MeasurableSet.univ.prod measurableSet_Ioi),
      IntegrableOn, integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ioi)]
    simp only [IntegrableOn, Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Ioi),
      show (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
        Set.Ico 0 1 ×ˢ Set.Ioi 0 by ext p; simp]
  exact h1.trans (h2.trans h3)

private lemma ico_prod_ioi_ae_eq_icc_prod_ioi :
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
  have hnull : volume (({1} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null ?_ hnull
    rintro p ⟨⟨hp1, hp2⟩, hnp⟩
    exact False.elim (hnp ⟨Set.Ico_subset_Icc_self hp1, hp2⟩)
  · refine measure_mono_null ?_ hnull
    rintro p ⟨⟨⟨hp1a, hp1b⟩, hp2⟩, hnp⟩
    refine ⟨?_, trivial⟩
    by_contra hne
    exact hnp ⟨⟨hp1a, lt_of_le_of_ne hp1b hne⟩, hp2⟩

private lemma setIntegral_verticalStrip_eq (φ : UpperHalfPlane → ℂ) :
    ∫ τ in verticalStrip, φ τ =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
        (p.2 ^ 2)⁻¹ • φ (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)) := by
  rw [← integral_indicator measurableSet_verticalStrip,
    UpperHalfPlane.integral_eq_setIntegral_inv_im_sq_smul]
  let G : ℝ × ℝ → ℂ := fun p ↦
    (p.2 ^ 2)⁻¹ • verticalStrip.indicator φ
      (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p))
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      upperHalfPlaneSet := by
    ext w; simp [upperHalfPlaneSet]
  have hcomp : (fun w : ℂ ↦
      (w.im ^ 2)⁻¹ • verticalStrip.indicator φ (UpperHalfPlane.ofComplex w)) =
      fun w ↦ G (Complex.measurableEquivRealProd w) := by
    ext w; simp [G]
  rw [hcomp, ← hpre, Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding G,
    setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi)
      (indicator_verticalStrip_eqOn φ),
    setIntegral_indicator (measurableSet_Ico.prod measurableSet_Ioi),
    show (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∩ (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) =
      Set.Ico 0 1 ×ˢ Set.Ioi 0 by ext p; simp]
  exact setIntegral_congr_set ico_prod_ioi_ae_eq_icc_prod_ioi

/-- Integrability of `petersson k (fun τ ↦ e(n τ)) g` over `verticalStrip` (`3 ≤ k`, `1 ≤ n`). -/
theorem integrableOn_petersson_exp_verticalStrip {k n : ℕ} (hk3 : 3 ≤ k) (hn : 1 ≤ n)
    {g : UpperHalfPlane → ℂ} (hg_cont : Continuous g)
    (hg_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : UpperHalfPlane, ‖g τ‖ * τ.im ^ ((k : ℝ) / 2) ≤ M) :
    IntegrableOn
      (UpperHalfPlane.petersson (k : ℤ)
        (fun τ : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) g)
      verticalStrip := by
  rw [integrableOn_verticalStrip_iff]
  obtain ⟨M, hM0, hM⟩ := hg_bd
  let F_y : ℝ → ℝ := fun y ↦ Real.exp (-2 * Real.pi * (n : ℝ) * y) * y ^ ((k : ℝ) / 2 - 2)
  have ha : (0 : ℝ) < 2 * Real.pi * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hint_y : IntegrableOn F_y (Set.Ioi 0) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) / 2 - 1 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have hG := Real.GammaIntegral_convergent hk_pos
    rw [← mul_zero (2 * Real.pi * (n : ℝ)), ← integrableOn_Ioi_comp_mul_left_iff _ 0 ha] at hG
    refine IntegrableOn.congr_fun (hG.const_mul ((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2 - 2))⁻¹)
      (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only [F_y]
    rw [show (k : ℝ) / 2 - 1 - 1 = (k : ℝ) / 2 - 2 by ring,
      Real.mul_rpow ha.le hy.le, neg_mul, neg_mul, neg_mul]
    have hpos : (2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2 - 2) ≠ 0 :=
      (Real.rpow_pos_of_pos ha _).ne'
    field_simp [hpos]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ M * F_y p.2) (Set.Ico 0 1 ×ˢ Set.Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_const (measure_Ico_lt_top.ne)).mul_prod hint_y
  have hcont_pet : Continuous
      (UpperHalfPlane.petersson (k : ℤ)
        (fun τ : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) g) :=
    UpperHalfPlane.petersson_continuous (k : ℤ)
      (Complex.continuous_exp.comp (continuous_const.mul UpperHalfPlane.continuous_coe)) hg_cont
  have hs1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹) (Set.Ico 0 1 ×ˢ Set.Ioi 0) :=
    continuousOn_inv₀.comp (continuous_snd.pow 2).continuousOn fun p hp ↦ pow_ne_zero 2 hp.2.ne'
  have hs2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ UpperHalfPlane.petersson (k : ℤ)
        (fun τ : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))
        g (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)))
      (Set.Ico 0 1 ×ˢ Set.Ioi 0) :=
    hcont_pet.comp_continuousOn (continuousOn_ofComplex.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun p hp ↦ by
      simpa [upperHalfPlaneSet] using hp.2)
  have hcont_on : ContinuousOn
      (fun p : ℝ × ℝ ↦
        (p.2 ^ 2)⁻¹ • UpperHalfPlane.petersson (k : ℤ)
          (fun τ : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))
          g (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)))
      (Set.Ico 0 1 ×ˢ Set.Ioi 0) := hs1.smul hs2
  refine hint_prod.mono' (hcont_on.aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with p hp
  have hy : 0 < p.2 := hp.2
  have him_pos : 0 < (Complex.measurableEquivRealProd.symm p).im := by simpa using hy
  set τ := UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)
  have hτ_coe : (τ : ℂ) = Complex.measurableEquivRealProd.symm p :=
    congr_arg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him_pos)
  have hτ_im : τ.im = p.2 := by
    change (τ : ℂ).im = p.2
    rw [hτ_coe]
    rfl
  have hre : (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)).re =
      -2 * Real.pi * (n : ℝ) * p.2 := by
    rw [hτ_coe]
    simp [Complex.mul_re]
  have hg_le : ‖g τ‖ ≤ M * p.2 ^ (-((k : ℝ) / 2)) := by
    have h1 := hM τ
    rw [hτ_im] at h1
    have hpow : 0 < p.2 ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hy _
    rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ hpow]
    exact h1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg p.2)),
    UpperHalfPlane.petersson, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp, hre,
    Complex.norm_zpow, Complex.norm_real, Real.norm_of_nonneg (UpperHalfPlane.im_pos τ).le,
    hτ_im]
  calc (p.2 ^ 2)⁻¹ * (Real.exp (-2 * Real.pi * (n : ℝ) * p.2) * ‖g τ‖ * p.2 ^ (k : ℤ))
      ≤ (p.2 ^ 2)⁻¹ * (Real.exp (-2 * Real.pi * (n : ℝ) * p.2) *
          (M * p.2 ^ (-((k : ℝ) / 2))) * p.2 ^ (k : ℤ)) := by
        gcongr
    _ = M * F_y p.2 := by
        dsimp only [F_y]
        rw [← Real.rpow_intCast p.2 k, Int.cast_natCast, ← Real.rpow_natCast p.2 2,
          ← Real.rpow_neg hy.le]
        calc p.2 ^ (-(2 : ℕ) : ℝ) * (Real.exp (-2 * Real.pi * (n : ℝ) * p.2) *
              (M * p.2 ^ (-((k : ℝ) / 2))) * p.2 ^ (k : ℝ))
            = M * (Real.exp (-2 * Real.pi * (n : ℝ) * p.2) *
                (p.2 ^ (-((k : ℝ) / 2)) * (p.2 ^ (k : ℝ) * p.2 ^ (-(2 : ℝ))))) := by
              norm_num; ring
          _ = M * (Real.exp (-2 * Real.pi * (n : ℝ) * p.2) * p.2 ^ ((k : ℝ) / 2 - 2)) := by
              rw [← Real.rpow_add hy, ← Real.rpow_add hy]
              congr 3; ring

/-- Unfolded vertical-strip integral equals `((k - 2)! / (4π n)^{k - 1}) · ratCoeff P k g n`. -/
theorem setIntegral_petersson_exp_verticalStrip {k n : ℕ} (hk3 : 3 ≤ k) (hn : 1 ≤ n)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (P : PolarizationData ℚ)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    ∫ τ in verticalStrip,
        UpperHalfPlane.petersson (k : ℤ)
          (fun w : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ)))
          (ratClassical g) τ =
      ((Nat.factorial (k - 2) : ℂ) / ((4 * Real.pi * (n : ℝ) : ℝ) : ℂ) ^ (k - 1)) *
        ratCoeff P (k : ℤ) g n := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    (p.2 ^ 2)⁻¹ • UpperHalfPlane.petersson (k : ℤ)
      (fun w : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ)))
      (ratClassical g) (UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p))
  have hint_vs : IntegrableOn
      (UpperHalfPlane.petersson (k : ℤ)
        (fun w : UpperHalfPlane ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (w : ℂ)))
        (ratClassical g))
      verticalStrip :=
    integrableOn_petersson_exp_verticalStrip hk3 hn
      (continuous_ratClassical hg.1.1) (exists_bound_ratClassical hg)
  have hint_Ico : IntegrableOn F (Set.Ico 0 1 ×ˢ Set.Ioi 0) :=
    (integrableOn_verticalStrip_iff _).mp hint_vs
  have hint_Icc : IntegrableOn F (Set.Icc 0 1 ×ˢ Set.Ioi 0) :=
    hint_Ico.congr_set_ae ico_prod_ioi_ae_eq_icc_prod_ioi.symm
  have hint_swap : IntegrableOn (fun z : ℝ × ℝ ↦ F z.swap)
      (Set.Ioi 0 ×ˢ Set.Icc 0 1) (volume.prod volume) := by
    have hpre : Prod.swap ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) =
        Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p; simp
    rw [Measure.volume_eq_prod] at hint_Icc
    rw [← hpre]
    exact (Measure.measurePreserving_swap.integrableOn_comp_preimage
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_Icc
  rw [setIntegral_verticalStrip_eq, Measure.volume_eq_prod,
    ← setIntegral_prod_swap (Set.Icc (0 : ℝ) 1) (Set.Ioi (0 : ℝ)) F,
    setIntegral_prod (fun z : ℝ × ℝ ↦ F z.swap) hint_swap]
  dsimp only [Prod.swap]
  have hinner : Set.EqOn
      (fun y : ℝ ↦ ∫ x in Set.Icc (0 : ℝ) 1, F (x, y))
      (fun y : ℝ ↦ ratCoeff P (k : ℤ) g n *
        ((Real.exp (-(4 * Real.pi * (n : ℝ)) * y) * y ^ (k - 2) : ℝ) : ℂ))
      (Set.Ioi 0) := by
    intro y (hy : 0 < y)
    have hxy_eq : Set.EqOn (fun x : ℝ ↦ F (x, y))
        (fun x : ℝ ↦
          ((Real.exp (-2 * Real.pi * (n : ℝ) * y) * y ^ (k - 2) : ℝ) : ℂ) *
            (ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))))
        (Set.Icc 0 1) := by
      intro x _
      have him_pos : 0 < (Complex.measurableEquivRealProd.symm (x, y)).im := by simpa using hy
      have hτ_eq : UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm (x, y)) =
          ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos him_pos]
        apply UpperHalfPlane.ext
        apply Complex.ext <;> simp
      have hexp_conj : starRingEnd ℂ
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) =
          ((Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hy_pow : ((y ^ 2)⁻¹ : ℂ) * ((y : ℂ) ^ (k : ℤ)) = (y : ℂ) ^ (k - 2) := by
        have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have hk2 : (k : ℤ) = ((k - 2 : ℕ) : ℤ) + 2 := by omega
        rw [hk2, zpow_add₀ hy0, zpow_natCast, show (y : ℂ) ^ (2 : ℤ) = (y : ℂ) ^ 2 by rfl]
        field_simp [hy0]
      have him : ((((x : ℂ) + (y : ℂ) * Complex.I).im : ℝ) : ℂ) = (y : ℂ) := by simp
      dsimp only [F]
      rw [hτ_eq, UpperHalfPlane.petersson, Complex.real_smul, UpperHalfPlane.mk_im, him,
        hexp_conj, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_pow]
      calc ((y : ℂ) ^ 2)⁻¹ *
            ((Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
              ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
              (y : ℂ) ^ (k : ℤ))
          = (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
              (((y : ℂ) ^ 2)⁻¹ * (y : ℂ) ^ (k : ℤ)) *
              (ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
                Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by ring
        _ = (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (k - 2) *
              (ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
                Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by rw [hy_pow]
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Icc hxy_eq, integral_const_mul,
      integral_ratClassical_mul_exp P hg hn hy]
    have hexp_mul : ((Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * (n : ℝ) * y) =
        ((Real.exp (-(4 * Real.pi * (n : ℝ)) * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    calc ((Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℝ) : ℂ) * (y : ℂ) ^ (k - 2) *
          (ratCoeff P (k : ℤ) g n * Complex.exp (-2 * Real.pi * (n : ℝ) * y))
        = ratCoeff P (k : ℤ) g n *
            ((((Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * (n : ℝ) * y)) * (y : ℂ) ^ (k - 2)) := by ring
      _ = ratCoeff P (k : ℤ) g n *
            (((Real.exp (-(4 * Real.pi * (n : ℝ)) * y) : ℝ) : ℂ) * (y : ℂ) ^ (k - 2)) := by
          rw [hexp_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  have ha : (0 : ℝ) < 4 * Real.pi * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hreal : ∫ y in Set.Ioi (0 : ℝ),
      ((Real.exp (-(4 * Real.pi * (n : ℝ)) * y) * y ^ (k - 2) : ℝ) : ℂ) =
      ((Nat.factorial (k - 2) : ℂ) / ((4 * Real.pi * (n : ℝ) : ℝ) : ℂ) ^ (k - 1)) := by
    rw [integral_complex_ofReal, integral_exp_mul_pow_Ioi (k - 2) ha,
      show k - 2 + 1 = k - 1 by omega]
    push_cast
    rfl
  rw [hreal, mul_comm]

end Lib.HilbertGalois.Rational
