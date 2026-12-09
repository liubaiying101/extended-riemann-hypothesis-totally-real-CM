module

public import Lib.HilbertGalois.Quaternion.IndefCompactBase
public import Lib.HilbertGalois.Quaternion.IndefPeterssonInner
public import Lib.HilbertGalois.Quaternion.IndefQuotMeasureVol
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma continuous_indefQuatForm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) (g : D.QuatAdelic) :
    Continuous (fun z : UpperHalfPlane ↦ f z g) := by
  refine continuous_pi_iff.mpr fun i ↦ ?_
  have hc : ContinuousOn (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z) g i) {z : ℂ | 0 < z.im} :=
    (hf.2.2 g i).continuousOn
  have hisOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_Ioi.preimage Complex.continuous_im
  have hfun : (fun z : UpperHalfPlane ↦ f z g i) =
      fun z : UpperHalfPlane ↦ f (UpperHalfPlane.ofComplex (z : ℂ)) g i := by
    ext z; rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
  rw [hfun]
  exact continuous_iff_continuousAt.mpr fun z ↦
    (hc.continuousAt (hisOpen.mem_nhds z.im_pos)).comp UpperHalfPlane.continuous_coe.continuousAt

lemma indefQuatForm_weighted_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) {f : IndefQuatFn D τ₀ w}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) (g : D.QuatAdelic) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : UpperHalfPlane, (z.im) ^ ((w.k τ₀ : ℝ) / 2) * ‖f z g‖ ≤ M := by
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt g
  have hcont_P : Continuous (fun z : UpperHalfPlane ↦ (peterssonIntegrandIndef D τ₀ w k₀ f f z g).re) := by
    have h1 : (fun z : UpperHalfPlane ↦ (peterssonIntegrandIndef D τ₀ w k₀ f f z g).re) =
        fun z ↦ (finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2)) *
          (∑ idx, indefWeightDiag D τ₀ w idx * Complex.normSq (f z g idx)) * (z.im ^ (w.k τ₀)) :=
      funext fun z ↦ peterssonIntegrandIndef_self_re D τ₀ w k₀ f z g
    rw [h1]
    have hcf := continuous_indefQuatForm D τ₀ hsplit w K hf g
    exact ((continuous_const.mul (by fun_prop)).mul (UpperHalfPlane.continuous_im.pow _))
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · obtain ⟨_, _, hz⟩ := hC_cov UpperHalfPlane.I; exact absurd hz (Set.notMem_empty _)
  obtain ⟨z_m, -, hz_m⟩ := hC_cpt.exists_isMaxOn hC_ne hcont_P.continuousOn
  let M₀ := (peterssonIntegrandIndef D τ₀ w k₀ f f z_m g).re
  have hM₀_bd (z : UpperHalfPlane) : (peterssonIntegrandIndef D τ₀ w k₀ f f z g).re ≤ M₀ := by
    obtain ⟨γ, hγ, hzC⟩ := hC_cov z
    obtain ⟨k, hk, hkeq⟩ := hγ
    have hmul : g * k = D.diagEmb γ.1 * g := by
      change MulAut.conj g k = D.diagEmb γ.1 at hkeq; rw [← hkeq, MulAut.conj_apply]; group
    have hinv := peterssonIntegrandIndef_smul D τ₀ hsplit hcurve w hw k₀ hconst K hcpt hf hf
      (γ := γ) (u := ⟨k⁻¹, K.inv_mem hk⟩) z g
    rw [← hmul, show (g * k) * (k⁻¹ : D.QuatAdelic) = g by group] at hinv
    rw [← hinv]; exact hz_m hzC
  have hfin_pos : 0 < finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) := zpow_pos (finIdeleNorm_pos _) _
  let d_min := Finset.univ.inf' Finset.univ_nonempty (indefWeightDiag D τ₀ w)
  have hd_pos : 0 < d_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun idx _ ↦
    indefWeightDiag_pos D τ₀ w idx
  let M : ℝ := √(max 0 M₀ / (finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) * d_min))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨M, hM_nn, fun z ↦ ?_⟩
  have hz_pos : 0 < (z.im) ^ ((w.k τ₀ : ℝ) / 2) := Real.rpow_pos_of_pos z.im_pos _
  rw [mul_comm, ← le_div_iff₀ hz_pos]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hM_nn hz_pos.le)).mpr fun idx ↦ (le_div_iff₀ hz_pos).mpr ?_
  rw [mul_comm]
  refine Real.le_sqrt_of_sq_le ?_
  have hsq_im : ((z.im) ^ ((w.k τ₀ : ℝ) / 2)) ^ 2 = z.im ^ (w.k τ₀) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul z.im_pos.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hd_le : d_min ≤ indefWeightDiag D τ₀ w idx := Finset.inf'_le _ (Finset.mem_univ idx)
  have hnsq_le : d_min * Complex.normSq (f z g idx) ≤
      ∑ idx', indefWeightDiag D τ₀ w idx' * Complex.normSq (f z g idx') :=
    (mul_le_mul_of_nonneg_right hd_le (Complex.normSq_nonneg _)).trans
      (Finset.single_le_sum (fun idx' _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx').le
        (Complex.normSq_nonneg _)) (Finset.mem_univ idx))
  have hre_eq : (peterssonIntegrandIndef D τ₀ w k₀ f f z g).re =
      (finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2)) *
        (∑ idx', indefWeightDiag D τ₀ w idx' * Complex.normSq (f z g idx')) * (z.im ^ (w.k τ₀)) :=
    peterssonIntegrandIndef_self_re D τ₀ w k₀ f z g
  have hprod_pos : 0 < finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) * d_min := mul_pos hfin_pos hd_pos
  have hle_re : (finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) * d_min) *
      (Complex.normSq (f z g idx) * z.im ^ (w.k τ₀)) ≤ M₀ := by
    have h1 : (finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) * d_min) *
        (Complex.normSq (f z g idx) * z.im ^ (w.k τ₀)) ≤
        (peterssonIntegrandIndef D τ₀ w k₀ f f z g).re := by
      rw [hre_eq]
      calc (finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) * d_min) * (Complex.normSq (f z g idx) * z.im ^ (w.k τ₀))
          = finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) * (d_min * Complex.normSq (f z g idx)) * z.im ^ (w.k τ₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq_le hfin_pos.le)
            (pow_nonneg z.im_pos.le _)
    exact h1.trans (hM₀_bd z)
  rw [mul_pow, hsq_im, ← Complex.normSq_eq_norm_sq, mul_comm (z.im ^ (w.k τ₀))]
  exact (le_div_iff₀' hprod_pos).mpr (hle_re.trans (le_max_right 0 M₀))

lemma integrable_peterssonIntegrandIndef (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {f₁ f₂ : IndefQuatFn D τ₀ w}
    (hf₁ : f₁ ∈ IndefQuatForms D τ₀ hsplit w K) (hf₂ : f₂ ∈ IndefQuatForms D τ₀ hsplit w K)
    (q : IndefDoubleCoset D τ₀ K) :
    Integrable (fun z : UpperHalfPlane ↦ peterssonIntegrandIndef D τ₀ w k₀ f₁ f₂ z q.out)
      (indefQuotMeasure D τ₀ hsplit K q) := by
  have : IsFiniteMeasure (indefQuotMeasure D τ₀ hsplit K q) :=
    isFiniteMeasure_indefQuotMeasure D τ₀ hsplit hcurve hg K hopen hcpt q
  obtain ⟨M₁, hM₁, hbd₁⟩ := indefQuatForm_weighted_bound D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt hf₁ q.out
  obtain ⟨M₂, hM₂, hbd₂⟩ := indefQuatForm_weighted_bound D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt hf₂ q.out
  let D_sum : ℝ := ∑ idx, indefWeightDiag D τ₀ w idx
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun idx _ ↦ (indefWeightDiag_pos D τ₀ w idx).le
  let C_bd : ℝ := finIdeleNorm (D.adelicNrd q.out) ^ (k₀ - 2) * D_sum * M₁ * M₂
  have hC_nn : 0 ≤ C_bd := mul_nonneg (mul_nonneg (mul_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _) hD_nn) hM₁) hM₂
  have hcont : Continuous (fun z : UpperHalfPlane ↦ peterssonIntegrandIndef D τ₀ w k₀ f₁ f₂ z q.out) := by
    have cf₁ := continuous_indefQuatForm D τ₀ hsplit w K hf₁ q.out
    have cf₂ := continuous_indefQuatForm D τ₀ hsplit w K hf₂ q.out
    unfold peterssonIntegrandIndef indefWeightInner
    fun_prop
  refine (integrable_const C_bd).mono hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have him_sq : ((z.im) ^ ((w.k τ₀ : ℝ) / 2)) * ((z.im) ^ ((w.k τ₀ : ℝ) / 2)) = z.im ^ (w.k τ₀) := by
    rw [← Real.rpow_add z.im_pos, add_halves, Real.rpow_natCast]
  have hinner_bd : ‖indefWeightInner D τ₀ w (f₁ z q.out) (f₂ z q.out)‖ * z.im ^ (w.k τ₀) ≤
      D_sum * M₁ * M₂ := by
    have hsum : ‖indefWeightInner D τ₀ w (f₁ z q.out) (f₂ z q.out)‖ ≤
        D_sum * (‖f₁ z q.out‖ * ‖f₂ z q.out‖) := by
      calc ‖∑ idx, (indefWeightDiag D τ₀ w idx : ℂ) * conj (f₁ z q.out idx) * f₂ z q.out idx‖
          ≤ ∑ idx, ‖(indefWeightDiag D τ₀ w idx : ℂ) * conj (f₁ z q.out idx) * f₂ z q.out idx‖ := norm_sum_le _ _
        _ ≤ ∑ idx, indefWeightDiag D τ₀ w idx * (‖f₁ z q.out‖ * ‖f₂ z q.out‖) :=
            Finset.sum_le_sum fun idx _ ↦ by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (indefWeightDiag_pos D τ₀ w idx).le, Complex.norm_conj, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm _ idx) (norm_le_pi_norm _ idx)
                (norm_nonneg _) (norm_nonneg _)) (indefWeightDiag_pos D τ₀ w idx).le
        _ = D_sum * (‖f₁ z q.out‖ * ‖f₂ z q.out‖) := (Finset.sum_mul _ _ _).symm
    calc ‖indefWeightInner D τ₀ w (f₁ z q.out) (f₂ z q.out)‖ * z.im ^ (w.k τ₀)
        ≤ D_sum * (‖f₁ z q.out‖ * ‖f₂ z q.out‖) * z.im ^ (w.k τ₀) :=
          mul_le_mul_of_nonneg_right hsum (pow_nonneg z.im_pos.le _)
      _ = D_sum * ((z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f₁ z q.out‖) * (z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f₂ z q.out‖)) := by
          rw [← him_sq]; ring
      _ ≤ D_sum * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hbd₁ z) (hbd₂ z) (by positivity) hM₁) hD_nn
      _ = D_sum * M₁ * M₂ := by ring
  rw [Real.norm_of_nonneg hC_nn]
  calc ‖peterssonIntegrandIndef D τ₀ w k₀ f₁ f₂ z q.out‖
      = finIdeleNorm (D.adelicNrd q.out) ^ (k₀ - 2) *
          (‖indefWeightInner D τ₀ w (f₁ z q.out) (f₂ z q.out)‖ * z.im ^ (w.k τ₀)) := by
        simp only [peterssonIntegrandIndef, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _), norm_pow,
          Real.norm_of_nonneg z.im_pos.le, mul_assoc]
    _ ≤ finIdeleNorm (D.adelicNrd q.out) ^ (k₀ - 2) * (D_sum * M₁ * M₂) :=
        mul_le_mul_of_nonneg_left hinner_bd (zpow_nonneg (finIdeleNorm_pos _).le _)
    _ = C_bd := by dsimp [C_bd]; ring

def indefPetersson (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (f₁ f₂ : IndefQuatForms D τ₀ hsplit w K) : ℂ :=
  ∑' q : IndefDoubleCoset D τ₀ K,
    ∫ z : UpperHalfPlane, peterssonIntegrandIndef D τ₀ w k₀ f₁.1 f₂.1 z q.out
      ∂(indefQuotMeasure D τ₀ hsplit K q)

@[instance_reducible]
def indefPeterssonCore (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) :
    InnerProductSpace.Core ℂ (IndefQuatForms D τ₀ hsplit w K) :=
  haveI : Finite (IndefDoubleCoset D τ₀ K) := finite_indefDoubleCoset D τ₀ hcurve hg K hopen
  let _ : Fintype (IndefDoubleCoset D τ₀ K) := Fintype.ofFinite _
  have hint := fun (f₁ f₂ : IndefQuatForms D τ₀ hsplit w K) (q : IndefDoubleCoset D τ₀ K) ↦
    integrable_peterssonIntegrandIndef D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt f₁.2 f₂.2 q
  { inner := indefPetersson D τ₀ hsplit w k₀ K
    conj_inner_symm f g := by
      simp only [indefPetersson, tsum_fintype, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [peterssonIntegrandIndef, map_mul, map_pow, Complex.conj_ofReal, indefWeightInner,
        map_sum, starRingEnd_self_apply]
      congr 2; refine Finset.sum_congr rfl fun idx _ ↦ by ring
    re_inner_nonneg f := by
      simp only [RCLike.re_to_complex, indefPetersson, tsum_fintype, Complex.re_sum]
      refine Finset.sum_nonneg fun q _ ↦ ?_
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint f f q)]
      refine integral_nonneg fun z ↦ ?_
      simp only [Complex.reCLM_apply]; rw [peterssonIntegrandIndef_self_re]
      exact mul_nonneg (mul_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _)
        (Finset.sum_nonneg fun idx _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx).le
          (Complex.normSq_nonneg _))) (pow_nonneg z.im_pos.le _)
    definite f hf := by
      by_contra hne
      have hne1 : f.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
      obtain ⟨z₀, g₀, hfz₀⟩ : ∃ z₀ g₀, f.1 z₀ g₀ ≠ 0 := by
        by_contra! hall; apply hne1; ext z g idx; simp [hall z g]
      let q₀ := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g₀
      obtain ⟨γ, u, hg₀⟩ := Quotient.exact (Quotient.out_eq q₀)
      let z₁ := (D.toGL2Real τ₀ hsplit γ.1)⁻¹ • z₀
      have hfz₁ : f.1 z₁ q₀.out ≠ 0 := fun h0 ↦ hfz₀ <| by
        have hs := f.2.1 γ.1 γ.2 q₀.out z₁
        rw [h0, map_zero] at hs
        have hnz : (((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (1 - w.detPow τ₀)) *
            (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) z₁) ^ (-(w.k τ₀ : ℤ))) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt γ.2)))
            (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))
        have hz0 : (D.toGL2Real τ₀ hsplit γ.1) • z₁ = z₀ := smul_inv_smul _ _
        have h1 : f.1 z₀ (D.diagEmb γ.1 * q₀.out) = 0 := by
          simpa [indefSlash, hz0] using (smul_eq_zero.mp hs).resolve_left hnz
        rwa [hg₀, f.2.2.1 u.1 u.2 z₀]
      let g_real (z : UpperHalfPlane) : ℝ := (peterssonIntegrandIndef D τ₀ w k₀ f.1 f.1 z q₀.out).re
      have hg_cont : Continuous g_real := by
        have cf := continuous_indefQuatForm D τ₀ hsplit w K f.2 q₀.out
        have heq : g_real = fun z ↦ (finIdeleNorm (D.adelicNrd q₀.out) ^ (k₀ - 2)) *
            (∑ idx, indefWeightDiag D τ₀ w idx * Complex.normSq (f.1 z q₀.out idx)) * z.im ^ (w.k τ₀) :=
          funext fun z ↦ peterssonIntegrandIndef_self_re D τ₀ w k₀ f.1 z q₀.out
        rw [heq]
        exact (continuous_const.mul (by fun_prop)).mul (UpperHalfPlane.continuous_im.pow _)
      have hg_nn (z : UpperHalfPlane) : 0 ≤ g_real z := by
        dsimp only [g_real]; rw [peterssonIntegrandIndef_self_re]
        exact mul_nonneg (mul_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _)
          (Finset.sum_nonneg fun idx _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx).le
            (Complex.normSq_nonneg _))) (pow_nonneg z.im_pos.le _)
      have hg_pos : 0 < g_real z₁ := by
        obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hfz₁
        dsimp only [g_real]; rw [peterssonIntegrandIndef_self_re]
        refine mul_pos (mul_pos (zpow_pos (finIdeleNorm_pos _) _)
          (lt_of_lt_of_le (mul_pos (indefWeightDiag_pos D τ₀ w idx₀) (Complex.normSq_pos.mpr hidx₀))
            (Finset.single_le_sum (fun idx _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx).le
              (Complex.normSq_nonneg _)) (Finset.mem_univ idx₀)))) (pow_pos z₁.im_pos _)
      let c := g_real z₁ / 2; have hc : 0 < c := half_pos hg_pos
      let s : Set UpperHalfPlane := g_real ⁻¹' Set.Ioi c
      have hs_inv : ∀ γ' ∈ D.indefCosetStab τ₀ K q₀.out, ∀ z ∈ s, (D.toGL2Real τ₀ hsplit γ'.1) • z ∈ s :=
        fun γ' hγ' z hz ↦ by
          obtain ⟨k, hk, hkeq⟩ := hγ'
          have hmul : q₀.out * k = D.diagEmb γ'.1 * q₀.out := by
            change MulAut.conj q₀.out k = D.diagEmb γ'.1 at hkeq; rw [← hkeq, MulAut.conj_apply]; group
          have hinv := peterssonIntegrandIndef_smul D τ₀ hsplit hcurve w hw k₀ hconst K hcpt f.2 f.2
            (γ := γ') (u := ⟨k⁻¹, K.inv_mem hk⟩) z q₀.out
          rw [← hmul, show (q₀.out * k) * (k⁻¹ : D.QuatAdelic) = q₀.out by group] at hinv
          change c < g_real z at hz
          change c < g_real ((D.toGL2Real τ₀ hsplit γ'.1) • z)
          dsimp only [g_real] at hz ⊢; rwa [hinv]
      let μ := indefQuotMeasure D τ₀ hsplit K q₀
      have : IsFiniteMeasure μ := isFiniteMeasure_indefQuotMeasure D τ₀ hsplit hcurve hg K hopen hcpt q₀
      have hμs : 0 < μ s := indefQuotMeasure_pos_of_isOpen D τ₀ hsplit hcurve hg K hopen hcpt q₀
        (isOpen_Ioi.preimage hg_cont) ⟨z₁, by simp [s, c, half_lt_self_iff.mpr hg_pos]⟩ hs_inv
      have hint_g : Integrable g_real μ := by
        convert (hint f f q₀).re using 1
      have hset_le : c * (μ s).toReal ≤ ∫ z, g_real z ∂μ := by
        have hle : ∫ _ in s, c ∂μ ≤ ∫ z in s, g_real z ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_lt_top μ s).ne) hint_g.integrableOn
            (isOpen_Ioi.preimage hg_cont).measurableSet fun z hz ↦ le_of_lt hz
        rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
        exact hle.trans (setIntegral_le_integral hint_g (ae_of_all _ hg_nn))
      have hq₀_pos : 0 < (∫ z, peterssonIntegrandIndef D τ₀ w k₀ f.1 f.1 z q₀.out ∂(indefQuotMeasure D τ₀ hsplit K q₀)).re := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint f f q₀)]
        exact lt_of_lt_of_le (mul_pos hc (ENNReal.toReal_pos hμs.ne' (measure_ne_top μ s))) hset_le
      have hre_pos : 0 < (indefPetersson D τ₀ hsplit w k₀ K f f).re := by
        simp only [indefPetersson, tsum_fintype, Complex.re_sum]
        refine lt_of_lt_of_le hq₀_pos (Finset.single_le_sum
          (f := fun q ↦ (∫ z, peterssonIntegrandIndef D τ₀ w k₀ f.1 f.1 z q.out
            ∂(indefQuotMeasure D τ₀ hsplit K q)).re)
          (fun q _ ↦ ?_) (Finset.mem_univ q₀))
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint f f q)]
        refine integral_nonneg fun z ↦ ?_
        simp only [Complex.reCLM_apply]; rw [peterssonIntegrandIndef_self_re]
        exact mul_nonneg (mul_nonneg (zpow_nonneg (finIdeleNorm_pos _).le _)
          (Finset.sum_nonneg fun idx _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx).le
            (Complex.normSq_nonneg _))) (pow_nonneg z.im_pos.le _)
      exact hre_pos.ne' (by simp [hf])
    add_left f₁ f₂ g := by
      simp only [indefPetersson, tsum_fintype]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← integral_add (hint f₁ g q) (hint f₂ g q)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [peterssonIntegrandIndef, indefWeightInner, Submodule.coe_add,
        Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]
    smul_left f g a := by
      simp only [indefPetersson, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [peterssonIntegrandIndef, indefWeightInner, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, map_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ by ring }

end Lib.HilbertGalois
