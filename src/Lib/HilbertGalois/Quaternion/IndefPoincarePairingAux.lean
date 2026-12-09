module

public import Lib.HilbertGalois.Quaternion.IndefPoincareTerm
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.HilbertGalois.Quaternion.BergmanKernel1D
import Lib.HilbertGalois.Quaternion.IndefPeterssonCore
import Lib.HilbertGalois.Quaternion.IndefPoincareConv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def poincarePairingG (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ)
    (q' q'' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (f : IndefQuatFn D τ₀ w)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) (y : UpperHalfPlane) : ℂ :=
  ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
    indefWeightInner D τ₀ w (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y)
      (f y q''.out) * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ)

lemma poincarePairingG_integrable (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' q'' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) :
    Integrable (poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀) volume := by
  let _ := indefProjGammaAction D τ₀ hsplit K q''.out
  let e := plusGroupQuotEquiv D τ₀ K q''.out
  let w_q₀ : UpperHalfPlane := (D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z
  have hcont : Continuous (poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀) := by
    have cf := continuous_indefQuatForm D τ₀ hsplit w K hf q''.out
    have hpoin : Continuous (fun y : UpperHalfPlane ↦
        poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y) := by
      have hden_ne : ∀ y : UpperHalfPlane, UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit q₀.out.1) y ≠ 0 :=
        fun y ↦ UpperHalfPlane.denom_ne_zero _ _
      have hbf : Continuous (fun y : UpperHalfPlane ↦
          bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit q₀.out.1) • y)) :=
        Continuous.zpow₀ (((continuous_const.sub (Complex.continuous_conj.comp
          (UpperHalfPlane.continuous_coe.comp (continuous_const_smul _)))).div_const _)) _
          fun y ↦ Or.inl (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
      have hden : Continuous (fun y : UpperHalfPlane ↦
          (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit q₀.out.1) y) ^ (-(w.k τ₀ : ℤ))) :=
        Continuous.zpow₀ ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const) _
          fun y ↦ Or.inl (hden_ne y)
      unfold poincareRawTerm
      exact (((continuous_const.mul (Complex.continuous_conj.comp
        (((continuous_const.mul (Complex.continuous_conj.comp hden)).mul hbf).mul continuous_const)))).smul
        continuous_const)
    unfold poincarePairingG indefWeightInner
    fun_prop
  obtain ⟨M_f, hMf_nn, hbd_f⟩ := indefQuatForm_weighted_bound D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt
    hf q''.out
  let D_sum : ℝ := ∑ idx : IndefWeightIdx τ₀ w, indefWeightDiag D τ₀ w idx
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun idx _ ↦ (indefWeightDiag_pos D τ₀ w idx).le
  let M_q₀ : ℝ := indefWeightNormConst D τ₀ w * finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) *
    ‖φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out)‖ *
    ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ *
    (finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1))) ^ (((2 : ℝ) - (k₀ : ℝ)) / 2) *
    w_q₀.im ^ ((w.k τ₀ : ℝ) / 2) * z.im ^ (-((w.k τ₀ : ℝ) / 2))
  let C_G : ℝ := finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) * D_sum * M_q₀ * M_f
  refine ((integrable_bergmanFactor1D_norm (w.k τ₀) hw₀ w_q₀).const_mul C_G).mono
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hraw1 := poincareRawTerm_norm_le D τ₀ hsplit hcurve w k₀ hconst hw K hcpt hφ
    q'.out q''.out z α q₀ (1 : indefProjGamma D τ₀ K q''.out) y
  obtain ⟨a₁, ha₁⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K)
    (q₀.out * (1 : indefProjGamma D τ₀ K q''.out).out.1)
  have he1_eq : (e (q₀, (1 : indefProjGamma D τ₀ K q''.out))).out =
      (q₀.out * (1 : indefProjGamma D τ₀ K q''.out).out.1) * a₁.1 := ha₁
  have hδ1_smul : (D.toGL2Real τ₀ hsplit (1 : indefProjGamma D τ₀ K q''.out).out.1.1) • y = y := by
    rw [← (indefProjGamma_smul_val D τ₀ hsplit K q''.out 1 y).1, one_smul]
  have hraw_q₀ : ‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y‖ ≤
      M_q₀ * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
        (‖bergmanFactor1D (w.k τ₀) w_q₀ y‖ * y.im ^ ((w.k τ₀ : ℝ) / 2)) := by
    rw [show poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y =
          poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α
            (plusGroupQuotEquiv D τ₀ K q''.out (q₀, 1)).out y by
        rw [he1_eq, poincareRawTerm_mul_center D τ₀ hsplit hcurve w k₀ hconst K hcpt hZ hφ
          q'.out q''.out z α _ a₁.2 y]
        have h1_mem : (1 : indefProjGamma D τ₀ K q''.out).out.1 ∈ D.indefCenterUnitsIn τ₀ K := by
          have hq : (QuotientGroup.mk (1 : D.indefCosetStab τ₀ K q''.out) : indefProjGamma D τ₀ K q''.out) =
              QuotientGroup.mk (1 : indefProjGamma D τ₀ K q''.out).out :=
            (QuotientGroup.out_eq' (1 : indefProjGamma D τ₀ K q''.out)).symm
          have h := QuotientGroup.eq.mp hq
          simpa only [inv_one, one_mul, Subgroup.mem_subgroupOf] using h
        exact (poincareRawTerm_mul_center D τ₀ hsplit hcurve w k₀ hconst K hcpt hZ hφ
          q'.out q''.out z α q₀.out h1_mem y).symm]
    rw [hδ1_smul] at hraw1
    exact hraw1
  have hinner_bd : ‖indefWeightInner D τ₀ w
        (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y) (f y q''.out)‖ ≤
      D_sum * (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y‖ * ‖f y q''.out‖) := by
    calc ‖∑ idx, (indefWeightDiag D τ₀ w idx : ℂ) *
          conj (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y idx) *
            f y q''.out idx‖
        ≤ ∑ idx, ‖(indefWeightDiag D τ₀ w idx : ℂ) *
            conj (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y idx) *
            f y q''.out idx‖ := norm_sum_le _ _
      _ ≤ ∑ idx, indefWeightDiag D τ₀ w idx *
            (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y‖ * ‖f y q''.out‖) :=
          Finset.sum_le_sum fun idx _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (indefWeightDiag_pos D τ₀ w idx).le, Complex.norm_conj, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm _ idx) (norm_le_pi_norm _ idx)
              (norm_nonneg _) (norm_nonneg _)) (indefWeightDiag_pos D τ₀ w idx).le
      _ = D_sum * (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y‖ * ‖f y q''.out‖) :=
          (Finset.sum_mul _ _ _).symm
  have him_p : y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (w.k τ₀) = 1 := by
    rw [← Real.rpow_add y.im_pos, ← Real.rpow_natCast y.im (w.k τ₀), ← Real.rpow_add y.im_pos,
      show -((w.k τ₀ : ℝ) / 2) + -((w.k τ₀ : ℝ) / 2) + (w.k τ₀ : ℝ) = 0 by ring, Real.rpow_zero]
  have hMq₀_nn : 0 ≤ M_q₀ := by
    have h0 := (indefWeightNormConst_pos D τ₀ w).le
    have hf1 := (finIdeleNorm_pos (D.adelicNrd q''.out)).le
    have hf2 := (finIdeleNorm_pos (D.adelicNrd (D.diagEmb q₀.out.1))).le
    have hwq₀ := w_q₀.im_pos.le
    have hz := z.im_pos.le
    positivity
  have hCG_nn : 0 ≤ C_G := mul_nonneg (mul_nonneg (mul_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _) hD_nn) hMq₀_nn) hMf_nn
  have hnorm_G : ‖poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀ y‖ ≤
      C_G * (‖bergmanFactor1D (w.k τ₀) w_q₀ y‖ * y.im ^ ((w.k τ₀ : ℝ) / 2)) := by
    calc ‖poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀ y‖
        = finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) *
            ‖indefWeightInner D τ₀ w
              (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y) (f y q''.out)‖ *
            y.im ^ (w.k τ₀) := by
          simp only [poincarePairingG, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _),
            norm_pow, Real.norm_of_nonneg y.im_pos.le]
      _ ≤ finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) *
            (D_sum * (‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q''.out z α q₀.out y‖ * ‖f y q''.out‖)) *
            y.im ^ (w.k τ₀) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner_bd
            (zpow_nonneg (finIdeleNorm_pos _).le _)) (pow_nonneg y.im_pos.le _)
      _ ≤ finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) *
            (D_sum * ((M_q₀ * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
                (‖bergmanFactor1D (w.k τ₀) w_q₀ y‖ * y.im ^ ((w.k τ₀ : ℝ) / 2))) * ‖f y q''.out‖)) *
            y.im ^ (w.k τ₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hraw_q₀ (norm_nonneg _)) hD_nn)
            (zpow_nonneg (finIdeleNorm_pos _).le _)) (pow_nonneg y.im_pos.le _)
      _ = finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) * D_sum * M_q₀ *
            (y.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f y q''.out‖) *
            (y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (w.k τ₀)) *
            (‖bergmanFactor1D (w.k τ₀) w_q₀ y‖ * y.im ^ ((w.k τ₀ : ℝ) / 2)) := by
          have him_sq : y.im ^ ((w.k τ₀ : ℝ) / 2) * y.im ^ (-((w.k τ₀ : ℝ) / 2)) = 1 := by
            rw [← Real.rpow_add y.im_pos, add_neg_cancel, Real.rpow_zero]
          calc _ = finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) * D_sum * M_q₀ *
                  ((y.im ^ ((w.k τ₀ : ℝ) / 2) * y.im ^ (-((w.k τ₀ : ℝ) / 2))) * ‖f y q''.out‖) *
                  y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ (w.k τ₀) *
                  (‖bergmanFactor1D (w.k τ₀) w_q₀ y‖ * y.im ^ ((w.k τ₀ : ℝ) / 2)) := by
                rw [him_sq]; ring
            _ = _ := by ring
      _ ≤ C_G * (‖bergmanFactor1D (w.k τ₀) w_q₀ y‖ * y.im ^ ((w.k τ₀ : ℝ) / 2)) := by
          rw [him_p, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd_f y)
            (mul_nonneg (mul_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _) hD_nn) hMq₀_nn))
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg y.im_pos.le _))
  rwa [Real.norm_of_nonneg (mul_nonneg hCG_nn (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg y.im_pos.le _)))]

private lemma poincarePairingG_bf (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (q'' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) (y : UpperHalfPlane) :
    ((realEmb τ₀ (D.nrd q₀.out.1.val) : ℂ) ^ (w.k τ₀ : ℤ)) *
      conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit q₀.out.1) y) ^ (-(w.k τ₀ : ℤ))) *
      bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit q₀.out.1) • y) =
      ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit q₀.out.1⁻¹) z) ^ (-(w.k τ₀ : ℤ))) *
        bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z) y := by
  rw [map_inv (D.toGL2Real τ₀ hsplit)]
  set g₀ : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit q₀.out.1
  set det₀ : ℝ := realEmb τ₀ (D.nrd q₀.out.1.val)
  have hdet₀_pos : 0 < det₀ := q₀.out.2
  have hg₀_pos : 0 < (g₀.det : ℝ) := toGL2Real_det_pos D τ₀ hsplit q₀.out.2
  have hg₀_inv_pos : 0 < (g₀⁻¹.det : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.mpr hg₀_pos
  have hden_coc : UpperHalfPlane.denom g₀ (((g₀⁻¹ • z : UpperHalfPlane) : ℂ)) *
      UpperHalfPlane.denom g₀⁻¹ z = 1 := by
    have hσ_inv : UpperHalfPlane.σ g₀⁻¹ = .refl ℝ ℂ := by rw [UpperHalfPlane.σ, ite_eq_left hg₀_inv_pos]
    have h1 := UpperHalfPlane.denom_cocycle_σ g₀ g₀⁻¹ z
    rw [mul_inv_cancel, hσ_inv, ContinuousAlgEquiv.refl_apply] at h1
    simpa [UpperHalfPlane.denom] using h1.symm
  have hden_g0_inv : (UpperHalfPlane.denom g₀⁻¹ z) ^ (-(w.k τ₀ : ℤ)) =
      ((UpperHalfPlane.denom g₀ (((g₀⁻¹ • z : UpperHalfPlane) : ℂ))) ^ (-(w.k τ₀ : ℤ)))⁻¹ := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inv]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← mul_pow, hden_coc, one_pow]
  have hsm_bf := bergmanFactor1D_smul (w.k τ₀) hg₀_pos (g₀⁻¹ • z) y
  rw [smul_inv_smul] at hsm_bf
  have hdet_eq0 : (g₀.det : ℝ) = det₀ := by
    change (Classical.choice hsplit (quatMap (realEmb τ₀) q₀.out.1.val)).det = _
    rw [algEquiv_det_eq_quatNrd']; simp [det₀, QuatAlg.nrd, quatNrd, quatMap]
  rw [hdet_eq0] at hsm_bf
  have hdet_half : (((det₀ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ)) *
      conj (((det₀ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ)) = (det₀ : ℂ) ^ (w.k τ₀ : ℤ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hdet₀_pos, add_halves,
      Real.rpow_natCast, Complex.ofReal_pow, zpow_natCast]
  have hden_inv_ne : (UpperHalfPlane.denom g₀ (((g₀⁻¹ • z : UpperHalfPlane) : ℂ))) ^ (-(w.k τ₀ : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)
  rw [hden_g0_inv]
  calc (det₀ : ℂ) ^ (w.k τ₀ : ℤ) * conj ((UpperHalfPlane.denom g₀ y) ^ (-(w.k τ₀ : ℤ))) *
        bergmanFactor1D (w.k τ₀) z (g₀ • y)
      = ((UpperHalfPlane.denom g₀ (((g₀⁻¹ • z : UpperHalfPlane) : ℂ))) ^ (-(w.k τ₀ : ℤ)))⁻¹ *
          (bergmanFactor1D (w.k τ₀) z (g₀ • y) *
            (((det₀ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ) *
              (UpperHalfPlane.denom g₀ (((g₀⁻¹ • z : UpperHalfPlane) : ℂ))) ^ (-(w.k τ₀ : ℤ))) *
            conj (((det₀ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ) *
              (UpperHalfPlane.denom g₀ y) ^ (-(w.k τ₀ : ℤ)))) := by
        simp only [map_mul]; rw [← hdet_half]; field_simp [hden_inv_ne]
    _ = _ := by rw [hsm_bf]

private lemma poincarePairingG_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (k₀ : ℤ) (_hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic)
    (q' q'' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (φ : D.QuatAdelic → ℂ) (f : IndefQuatFn D τ₀ w)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) (y : UpperHalfPlane) :
    poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀ y =
      (φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
        (((realEmb τ₀ (D.nrd q₀.out.1.val))⁻¹ : ℂ) ^ (1 - w.detPow τ₀)) *
        ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit q₀.out.1⁻¹) z) ^ (-(w.k τ₀ : ℤ)))) *
      ((((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
        (bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z) y *
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (D.indefWeightRep τ₀ w q₀.out.1 (f y q''.out)) *
          (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ))) := by
  let g₀ : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit q₀.out.1
  let det₀ : ℝ := realEmb τ₀ (D.nrd q₀.out.1.val)
  let c_k : ℂ := (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)
  let ψ : UpperHalfPlane → ℂ := fun y ↦
    indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (D.indefWeightRep τ₀ w q₀.out.1 (f y q''.out))
  have hdet₀_C_ne : (det₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q₀.out.2.ne'
  have hfin_canc : ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
      ((finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ (finIdeleNorm_pos _).ne',
      show (k₀ - 2) + (2 - k₀) = 0 by ring, zpow_zero, Complex.ofReal_one]
  have hinner_q0 : (indefWeightScale D τ₀ w q₀.out.1 : ℂ) *
      indefWeightInner D τ₀ w (D.indefWeightRep τ₀ w q₀.out.1⁻¹ (indefWeightBasis D τ₀ w α)) (f y q''.out) =
      ψ y := by
    have hrep := indefWeightInner_rep D τ₀ hcurve w hw q₀.out.1
      (D.indefWeightRep τ₀ w q₀.out.1⁻¹ (indefWeightBasis D τ₀ w α)) (f y q''.out)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hrep
    rw [show (1 : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w)
        (indefWeightBasis D τ₀ w α) = indefWeightBasis D τ₀ w α from rfl] at hrep
    exact hrep.symm
  have hbf_step := poincarePairingG_bf D τ₀ hsplit w K q'' z q₀ y
  have hdet_split : (det₀ : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) =
      ((det₀⁻¹ : ℂ) ^ (1 - w.detPow τ₀)) * (det₀ : ℂ) ^ (w.k τ₀ : ℤ) := by
    rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hdet₀_C_ne]; congr 1; ring
  have hG_expand : poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀ y =
      ((finIdeleNorm (D.adelicNrd q''.out) ^ (k₀ - 2) : ℝ) : ℂ) *
        ((finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) : ℝ) : ℂ) *
        (φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) * c_k *
          ((det₀ : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
          conj ((UpperHalfPlane.denom g₀ y) ^ (-(w.k τ₀ : ℤ))) *
          bergmanFactor1D (w.k τ₀) z (g₀ • y)) *
        ((indefWeightScale D τ₀ w q₀.out.1 : ℂ) *
          indefWeightInner D τ₀ w (D.indefWeightRep τ₀ w q₀.out.1⁻¹ (indefWeightBasis D τ₀ w α))
            (f y q''.out)) *
        (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
    have hinner_smul : ∀ (s : ℂ) (u v : IndefWeightSpace F τ₀ w),
        indefWeightInner D τ₀ w (s • u) v = conj s * indefWeightInner D τ₀ w u v := by
      intro s u v; simp only [indefWeightInner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [poincarePairingG, poincareRawTerm, det₀, g₀, c_k]
    rw [hinner_smul]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  rw [hG_expand, hfin_canc, one_mul, hinner_q0, hdet_split,
    show (φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) * c_k *
        (((det₀⁻¹ : ℂ) ^ (1 - w.detPow τ₀)) * (det₀ : ℂ) ^ (w.k τ₀ : ℤ)) *
        conj ((UpperHalfPlane.denom g₀ y) ^ (-(w.k τ₀ : ℤ))) *
        bergmanFactor1D (w.k τ₀) z (g₀ • y)) * ψ y * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) =
      φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) * ((det₀⁻¹ : ℂ) ^ (1 - w.detPow τ₀)) *
        ((det₀ : ℂ) ^ (w.k τ₀ : ℤ) * conj ((UpperHalfPlane.denom g₀ y) ^ (-(w.k τ₀ : ℤ))) *
          bergmanFactor1D (w.k τ₀) z (g₀ • y)) *
        c_k * ψ y * (((y.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) by ring]
  dsimp only [det₀, g₀] at hbf_step ⊢; rw [hbf_step]; dsimp only [c_k, ψ]; ring

lemma poincarePairingG_reprod (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q' q'' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (φ : D.QuatAdelic → ℂ)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K)
    (q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) :
    ∫ y : UpperHalfPlane, poincarePairingG D τ₀ hsplit w k₀ K φ q' q'' z α f q₀ y ∂volume =
      φ (q'.out⁻¹ * D.diagEmb q₀.out.1 * q''.out) *
        indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) := by
  let c_k : ℂ := (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)
  let ψ : UpperHalfPlane → ℂ := fun y ↦
    indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (D.indefWeightRep τ₀ w q₀.out.1 (f y q''.out))
  have hψ_hol : DifferentiableOn ℂ (fun y : ℂ ↦ ψ (UpperHalfPlane.ofComplex y)) {y : ℂ | 0 < y.im} := by
    have hlin : ∀ y : UpperHalfPlane, ψ y = ∑ idx : IndefWeightIdx τ₀ w,
        ((indefWeightDiag D τ₀ w idx : ℂ) * conj (indefWeightBasis D τ₀ w α idx)) *
          (∑ idx' : IndefWeightIdx τ₀ w,
            (D.indefWeightRep τ₀ w q₀.out.1 (Pi.single idx' 1) idx) * f y q''.out idx') := fun y ↦ by
      dsimp [ψ, indefWeightInner]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1
      have hvec : f y q''.out = ∑ idx' : IndefWeightIdx τ₀ w, f y q''.out idx' • Pi.single idx' (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hrep : D.indefWeightRep τ₀ w q₀.out.1 (f y q''.out) =
          ∑ idx', f y q''.out idx' • D.indefWeightRep τ₀ w q₀.out.1 (Pi.single idx' 1) := by
        conv_lhs => rw [hvec]
        simp [map_sum, map_smul]
      rw [hrep, Finset.sum_apply]
      refine Finset.sum_congr rfl fun idx' _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    simp_rw [hlin]
    refine DifferentiableOn.fun_sum fun idx _ ↦ DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun idx' _ ↦ DifferentiableOn.const_mul (hf.2.2 q''.out idx') _) _
  obtain ⟨M_f, hMf_nn, hbd_f⟩ := indefQuatForm_weighted_bound D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt
    hf q''.out
  let D_sum : ℝ := ∑ idx : IndefWeightIdx τ₀ w, indefWeightDiag D τ₀ w idx
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun idx _ ↦ (indefWeightDiag_pos D τ₀ w idx).le
  let L_op : IndefWeightSpace F τ₀ w →L[ℂ] IndefWeightSpace F τ₀ w :=
    (D.indefWeightRep τ₀ w q₀.out.1).toContinuousLinearMap
  let M_ψ : ℝ := D_sum * ‖indefWeightBasis D τ₀ w α‖ * ‖L_op‖ * M_f
  have hψ_bdd : ∀ y : UpperHalfPlane, y.im ^ ((w.k τ₀ : ℝ) / 2) * ‖ψ y‖ ≤ M_ψ := fun y ↦ by
    have hψ_le : ‖ψ y‖ ≤ D_sum * ‖indefWeightBasis D τ₀ w α‖ * (‖L_op‖ * ‖f y q''.out‖) := by
      calc ‖∑ idx, (indefWeightDiag D τ₀ w idx : ℂ) * conj (indefWeightBasis D τ₀ w α idx) *
              (L_op (f y q''.out) idx)‖
          ≤ ∑ idx, ‖(indefWeightDiag D τ₀ w idx : ℂ) * conj (indefWeightBasis D τ₀ w α idx) *
              (L_op (f y q''.out) idx)‖ := norm_sum_le _ _
        _ ≤ ∑ idx, indefWeightDiag D τ₀ w idx *
              (‖indefWeightBasis D τ₀ w α‖ * (‖L_op‖ * ‖f y q''.out‖)) :=
            Finset.sum_le_sum fun idx _ ↦ by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (indefWeightDiag_pos D τ₀ w idx).le, Complex.norm_conj, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm _ idx)
                ((norm_le_pi_norm _ idx).trans (L_op.le_opNorm _)) (norm_nonneg _) (norm_nonneg _))
                (indefWeightDiag_pos D τ₀ w idx).le
        _ = D_sum * ‖indefWeightBasis D τ₀ w α‖ * (‖L_op‖ * ‖f y q''.out‖) := by
            rw [← Finset.sum_mul]; ring
    calc y.im ^ ((w.k τ₀ : ℝ) / 2) * ‖ψ y‖
        ≤ y.im ^ ((w.k τ₀ : ℝ) / 2) * (D_sum * ‖indefWeightBasis D τ₀ w α‖ * (‖L_op‖ * ‖f y q''.out‖)) :=
          mul_le_mul_of_nonneg_left hψ_le (Real.rpow_nonneg y.im_pos.le _)
      _ = D_sum * ‖indefWeightBasis D τ₀ w α‖ * ‖L_op‖ * (y.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f y q''.out‖) := by ring
      _ ≤ M_ψ := mul_le_mul_of_nonneg_left (hbd_f y)
          (mul_nonneg (mul_nonneg hD_nn (norm_nonneg _)) (norm_nonneg _))
  let g₀ : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit q₀.out.1
  let det₀ : ℝ := realEmb τ₀ (D.nrd q₀.out.1.val)
  have hdet_inv : realEmb τ₀ (D.nrd (q₀.out.1⁻¹ : D.Carrierˣ).val) = det₀⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [det₀, QuatAlg.nrd, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hG_simp (y : UpperHalfPlane) :=
    poincarePairingG_eq D τ₀ hsplit hcurve w hw k₀ hconst K q' q'' z α φ f q₀ y
  rw [integral_congr_ae (ae_of_all _ hG_simp), integral_const_mul, integral_const_mul, mul_assoc]
  rw [bergman_reproducing_1D (w.k τ₀) hw₀ hψ_hol hψ_bdd (g₀⁻¹ • z)]
  have hf_sl := hf.1 q₀.out.1⁻¹ ((D.plusGroup τ₀).inv_mem q₀.out.2) (D.diagEmb q₀.out.1 * q''.out) z
  have hf_sl2 : D.indefWeightRep τ₀ w q₀.out.1
      (indefSlash D τ₀ hsplit w q₀.out.1⁻¹ (fun v ↦ f v q''.out) z) =
      f z (D.diagEmb q₀.out.1 * q''.out) := by
    have h1 : D.diagEmb q₀.out.1⁻¹ * (D.diagEmb q₀.out.1 * q''.out) = q''.out := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [h1] at hf_sl
    rw [hf_sl, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    simp
  have hpsi_sc : ((det₀⁻¹ : ℂ) ^ (1 - w.detPow τ₀)) *
      ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit q₀.out.1⁻¹) z) ^ (-(w.k τ₀ : ℤ))) *
      ψ (g₀⁻¹ • z) =
      indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f z (D.diagEmb q₀.out.1 * q''.out)) := by
    have hlin_smul : ∀ (c : ℂ) (u v : IndefWeightSpace F τ₀ w),
        c * indefWeightInner D τ₀ w u v = indefWeightInner D τ₀ w u (c • v) := by
      intro c u v; simp only [indefWeightInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [ψ]
    rw [hlin_smul, ← map_smul]
    congr 1
    refine (congrArg (D.indefWeightRep τ₀ w q₀.out.1) ?_).trans hf_sl2
    simp only [indefSlash, hdet_inv, Complex.ofReal_inv, map_inv, g₀]
  dsimp only [det₀] at hpsi_sc
  rw [mul_assoc (φ _), ← mul_assoc _ _ (ψ (g₀⁻¹ • z)), hpsi_sc]

end Lib.HilbertGalois
