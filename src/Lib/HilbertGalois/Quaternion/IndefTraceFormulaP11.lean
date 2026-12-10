module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP10
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP07
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma orbit_integral_eq_zero_of_hyperbolic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K)
    (μ : Measure UpperHalfPlane)
    (hunfold : ∀ G : UpperHalfPlane → ℂ, Integrable G volume →
      ∫ z : UpperHalfPlane,
        (∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ =
        ∫ z : UpperHalfPlane, G z ∂volume)
    (γ₀ : D.plusGroup τ₀) (hγ₀_nc : γ₀.1 ∉ D.centerUnits) (hγ₀_nh : ¬ IsIndefElliptic D τ₀ γ₀.1)
    (instConj : MulAction (indefProjGamma' D τ₀ K q.out) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (hinst_eq : instConj = indefProjGammaConjAction D τ₀ K q.out) :
    let _ := instConj
    ∫ z : UpperHalfPlane,
        (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
              Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
                (QuotientGroup.mk γ₀)},
          indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ = 0 := by
  subst hinst_eq
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  obtain ⟨gen⟩ := exists_hyperbolic_stab_generator D τ₀ hsplit hcurve hg K hopen hcpt q γ₀ hγ₀_nc hγ₀_nh
  let h := gen.h; let a := gen.a; let b := gen.b; have ha := gen.ha; have hb := gen.hb
  let S₀ := gen.S₀; let s_min := gen.s_min; let L_min := gen.L_min
  have hh_det := gen.hh_det; have hab_pos := gen.hab_pos; have hab_ne := gen.hab_ne
  have hconj := gen.hconj; have hS₀_le := gen.hS₀_le; have hfin_idx := gen.hfin_idx
  have hL_min_pos := gen.hL_min_pos; have hgen := gen.hgen; have hsmul_n := gen.hsmul_n
  let e_smul : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
    { toFun z := h⁻¹ • z
      invFun z := h • z
      left_inv z := by simp
      right_inv z := by simp
      measurable_toFun := measurable_const_smul h⁻¹
      measurable_invFun := measurable_const_smul h }
  let e_ut : ℝ × ℝ ≃ᵐ UpperHalfPlane := uhpUTEquiv.trans e_smul
  have hmp_ut : MeasurePreserving e_ut (volume.prod volume) volume :=
    (measurePreserving_smul h⁻¹ volume).comp measurePreserving_uhpUTEquiv
  let B_ut : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico 0 L_min
  let D_hyp : Set UpperHalfPlane := e_ut.symm ⁻¹' B_ut
  let f₀ : UpperHalfPlane → ℂ := fun z ↦ indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z
  let C₀ : ℂ :=
    φ (q.out⁻¹ * D.diagEmb γ₀.1 * q.out) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀.1) *
      (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
      (((realEmb τ₀ (D.nrd γ₀.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)
  let C_ut : ℂ :=
    C₀ * (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ (w.k τ₀)) *
      (((a / b) ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ)
  have hf₀_ut (u t : ℝ) : f₀ (e_ut (u, t)) = C_ut * hypKernel1D (w.k τ₀) (a / b) u := by
    have heq : e_ut (u, t) = h⁻¹ • uhpUTEquiv (u, t) := rfl
    dsimp only [f₀, C_ut, C₀]
    rw [indefBergmanDiagTerm_eq_bergmanDiag1D, heq,
      bergmanDiag1D_conj_smul (w.k τ₀) (by rw [toGL2Real_det_eq]; exact γ₀.2) hh_det hconj
        (uhpUTEquiv (u, t)),
      bergmanDiag1D_diag_eq_hypKernel1D hab_pos u t]
    ring
  let f₁ : ℝ → ℂ := hypKernel1D (w.k τ₀) (a / b)
  let f₂ : ℝ → ℂ := (Set.Ico 0 L_min).indicator fun _ ↦ C_ut
  have hab_div_pos : 0 < a / b := by
    rcases mul_pos_iff.mp hab_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2
  have hab_div_ne : a / b ≠ 1 := fun h1 ↦ hab_ne (eq_of_div_eq_one h1)
  have hf₁_int : Integrable f₁ volume := integrable_hypKernel1D (by omega) hab_div_pos hab_div_ne
  have hf₂_int : Integrable f₂ volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) (volume.prod volume) :=
    hf₁_int.mul_prod hf₂_int
  have hcomp_eq : (D_hyp.indicator f₀) ∘ e_ut = fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    ext ⟨u, t⟩
    have hmem : e_ut (u, t) ∈ D_hyp ↔ (u, t) ∈ B_ut := by
      simp [D_hyp, e_ut.symm_apply_apply (u, t)]
    change D_hyp.indicator f₀ (e_ut (u, t)) = f₁ u * f₂ t
    by_cases ht : t ∈ Set.Ico 0 L_min
    · have hB : (u, t) ∈ B_ut := ⟨Set.mem_univ u, ht⟩
      rw [Set.indicator_of_mem (hmem.mpr hB), hf₀_ut u t]
      dsimp only [f₂]; rw [Set.indicator_of_mem ht]; simp only [f₁]; ring
    · have hB : (u, t) ∉ B_ut := fun h ↦ ht h.2
      rw [Set.indicator_of_notMem (mt hmem.mp hB)]
      dsimp only [f₂]; rw [Set.indicator_of_notMem ht, mul_zero]
  have hD_int : Integrable (D_hyp.indicator f₀) volume :=
    (hmp_ut.integrable_comp_emb e_ut.measurableEmbedding).mp (hcomp_eq ▸ hprod_int)
  have hD_zero : ∫ z : UpperHalfPlane, D_hyp.indicator f₀ z ∂volume = 0 := by
    rw [← hmp_ut.integral_comp e_ut.measurableEmbedding (D_hyp.indicator f₀)]
    change ∫ p : ℝ × ℝ, ((D_hyp.indicator f₀) ∘ e_ut) p ∂(volume.prod volume) = 0
    rw [hcomp_eq, integral_prod_mul (f := f₁) (g := f₂),
      integral_hypKernel1D_eq_zero (by omega) hab_div_pos hab_div_ne, zero_mul]
  have h_tile (z : UpperHalfPlane) :
      ∃ s_z : S₀, (∀ s : S₀, s.1 • z ∈ D_hyp ↔ s = s_z) := by
    let p := uhpUTEquiv.symm (h • z)
    have hz_eq : z = h⁻¹ • uhpUTEquiv (p.1, p.2) := by
      have : h • z = uhpUTEquiv (p.1, p.2) := (uhpUTEquiv.apply_symm_apply (h • z)).symm
      rw [← this, inv_smul_smul]
    let n_z : ℤ := -⌊p.2 / L_min⌋
    have hn_iff (n : ℤ) : p.2 + (n : ℝ) * L_min ∈ Set.Ico 0 L_min ↔ n = n_z := by
      constructor
      · rintro ⟨h0, h1⟩
        have hle1 : (-(n : ℝ)) ≤ p.2 / L_min := (le_div_iff₀ hL_min_pos).mpr (by linarith)
        have hlt1 : p.2 / L_min < -(n : ℝ) + 1 := (div_lt_iff₀ hL_min_pos).mpr (by linarith)
        have hfl_eq : (-n) = ⌊p.2 / L_min⌋ :=
          (Int.floor_eq_iff.mpr (by push_cast; exact ⟨hle1, hlt1⟩)).symm
        omega
      · rintro rfl
        have h1 : (n_z : ℝ) = -(⌊p.2 / L_min⌋ : ℝ) := by simp [n_z]
        rw [h1]
        constructor
        · have h1 := (le_div_iff₀ hL_min_pos).mp (Int.floor_le (p.2 / L_min)); linarith only [h1]
        · have h1 := (div_lt_iff₀ hL_min_pos).mp (Int.lt_floor_add_one (p.2 / L_min)); linarith only [h1]
    refine ⟨s_min ^ n_z, fun s ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hgen s
    have hsmul : (s_min ^ n).1 • z = e_ut (p.1, p.2 + (n : ℝ) * L_min) := by
      conv_lhs => rw [hz_eq]
      rw [hsmul_n n p.1 p.2]; rfl
    have hmem_iff : (s_min ^ n).1 • z ∈ D_hyp ↔ n = n_z := by
      rw [hsmul]
      change e_ut.symm (e_ut (p.1, p.2 + (n : ℝ) * L_min)) ∈ B_ut ↔ _
      rw [MeasurableEquiv.symm_apply_apply]
      exact ⟨fun hb ↦ (hn_iff n).mp hb.2, fun hn ↦ ⟨Set.mem_univ _, (hn_iff n).mpr hn⟩⟩
    refine hmem_iff.trans ⟨fun hn ↦ by rw [hn], fun hs_eq ↦ ?_⟩
    have h1 := congrArg (fun x : S₀ ↦ x) hs_eq
    have h2 : (n : ℝ) * L_min = (n_z : ℝ) * L_min := by
      have hsm := congrArg (fun x : S₀ ↦ x.1 • (h⁻¹ • uhpUTEquiv (0, 0))) h1
      rw [hsmul_n n 0 0, hsmul_n n_z 0 0] at hsm
      have h3 := congrArg Prod.snd (uhpUTEquiv.injective (smul_left_cancel h⁻¹ hsm))
      simpa using h3
    exact_mod_cast mul_right_cancel₀ hL_min_pos.ne' h2
  have hF_sum (z : UpperHalfPlane) :
      Summable (fun s : S₀ ↦ ‖D_hyp.indicator f₀ ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ∧
      (∑' s : S₀, ‖D_hyp.indicator f₀ ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ≤ ‖f₀ z‖ ∧
      (∑' s : S₀, D_hyp.indicator f₀ ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)) = f₀ z := by
    have hsmul_s (s : S₀) : (D.toGL2Real τ₀ hsplit s.1.out.1.1) • z = s.1 • z :=
      (indefProjGamma_smul_out' D τ₀ hsplit K q.out s.1 z).symm
    simp_rw [hsmul_s]
    obtain ⟨s_z, hs_z⟩ := h_tile z
    have hsupp_norm : ∀ s : S₀, s ≠ s_z → ‖D_hyp.indicator f₀ (s.1 • z)‖ = 0 := fun s hs ↦ by
      rw [Set.indicator_of_notMem ((hs_z s).not.mpr hs) f₀, norm_zero]
    have hsupp_val : ∀ s : S₀, s ≠ s_z → D_hyp.indicator f₀ (s.1 • z) = 0 := fun s hs ↦
      Set.indicator_of_notMem ((hs_z s).not.mpr hs) f₀
    have hconj_z : QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K)
        (s_z.1.out.1 * γ₀ * s_z.1.out.1⁻¹) = QuotientGroup.mk γ₀ := by
      have hm := (MulAction.mem_stabilizer_iff).mp (hS₀_le s_z.2)
      conv_lhs at hm => arg 1; rw [← QuotientGroup.out_eq' s_z.1]
      exact hm
    have hinv_z : f₀ (s_z.1 • z) = f₀ z := by
      rw [indefProjGamma_smul_out']
      exact indefBergmanDiagTerm_stab_smul D τ₀ hsplit w K hZ hφ q.out γ₀ hconj_z z
    refine ⟨summable_of_ne_finset_zero (s := {s_z}) fun s hs ↦ hsupp_norm s (by simpa using hs), ?_, ?_⟩
    · rw [tsum_eq_single s_z hsupp_norm, Set.indicator_of_mem ((hs_z s_z).mpr rfl), hinv_z]
    · rw [tsum_eq_single s_z hsupp_val, Set.indicator_of_mem ((hs_z s_z).mpr rfl), hinv_z]
  dsimp only
  rw [indef_orbit_unfold_integral D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q μ
    hunfold γ₀ (indefProjGammaConjAction D τ₀ K q.out) rfl S₀ hS₀_le hfin_idx
    (D_hyp.indicator f₀) hD_int hF_sum, hD_zero, mul_zero]

/-! ### Part D1: Elliptic orbit stabilizer finiteness and 1D orbital integral evaluation -/

lemma real_elliptic_one_zero_ne_zero {M : GL (Fin 2) ℝ} (_hM : 0 < (M.det : ℝ))
    (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) : M.1 1 0 ≠ 0 := fun h0 ↦ by
  have htr' : M.1 0 0 + M.1 1 1 = Matrix.trace M.val := (Matrix.trace_fin_two M.val).symm
  have hdet' : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = (M.det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hsq : (M.1 0 0 - M.1 1 1) ^ 2 = (Matrix.trace M.val) ^ 2 - 4 * (M.det : ℝ) := by
    rw [← htr', ← hdet', h0]; ring
  linarith only [htr, hsq, sq_nonneg (M.1 0 0 - M.1 1 1)]

def realEllFixedPoint {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨(M.1 0 0 - M.1 1 1) / (2 * M.1 1 0),
    Real.sqrt (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) / (2 * |M.1 1 0|)⟩ <|
    div_pos (Real.sqrt_pos.mpr (by linarith only [htr]))
      (mul_pos two_pos (abs_pos.mpr (real_elliptic_one_zero_ne_zero hM htr)))

lemma realEllFixedPoint_smul {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) :
    M • realEllFixedPoint hM htr = realEllFixedPoint hM htr := by
  apply UpperHalfPlane.ext
  have hdz : UpperHalfPlane.denom M (realEllFixedPoint hM htr) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero M _
  rw [UpperHalfPlane.coe_smul_of_det_pos hM, div_eq_iff hdz]
  have hc := real_elliptic_one_zero_ne_zero hM htr
  have hdisc : 0 ≤ 4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2 := by linarith only [htr]
  have htr' : Matrix.trace M.val = M.1 0 0 + M.1 1 1 := Matrix.trace_fin_two M.val
  have hdet' : (M.det : ℝ) = M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  set x : ℝ := (M.1 0 0 - M.1 1 1) / (2 * M.1 1 0)
  set y : ℝ := Real.sqrt (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) / (2 * |M.1 1 0|)
  have hy2 : y ^ 2 = (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) / (4 * (M.1 1 0) ^ 2) := by
    dsimp [y]; rw [div_pow, mul_pow, Real.sq_sqrt hdisc, sq_abs]; ring
  have hre_z : ((realEllFixedPoint hM htr : ℂ)).re = x := rfl
  have him_z : ((realEllFixedPoint hM htr : ℂ)).im = y := rfl
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hre_z, him_z]
    rw [show y * (M.1 1 0 * y) = M.1 1 0 * y ^ 2 by ring, hy2, htr', hdet']
    dsimp [x]; field_simp [hc]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hre_z, him_z]
    dsimp [x]; field_simp [hc]; ring

lemma realEllFixedPoint_unique {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) {z : UpperHalfPlane}
    (hz : M • z = z) : z = realEllFixedPoint hM htr := by
  let z₀ := realEllFixedPoint hM htr
  have hz₀ : M • z₀ = z₀ := realEllFixedPoint_smul hM htr
  have hquad (w : UpperHalfPlane) (hw : M • w = w) :
      (M.1 1 0 : ℂ) * (w : ℂ) ^ 2 + ((M.1 1 1 - M.1 0 0 : ℝ) : ℂ) * (w : ℂ) - M.1 0 1 = 0 := by
    have hdz := UpperHalfPlane.denom_ne_zero M w
    have h1 := congrArg UpperHalfPlane.coe hw
    rw [UpperHalfPlane.coe_smul_of_det_pos hM, div_eq_iff hdz] at h1
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.ofReal_sub] at h1 ⊢
    linear_combination -h1
  have h1 := hquad z hz
  have h2 := hquad z₀ hz₀
  have hsub : ((M.1 1 0 : ℂ) * ((z : ℂ) + (z₀ : ℂ)) + ((M.1 1 1 - M.1 0 0 : ℝ) : ℂ)) *
      ((z : ℂ) - (z₀ : ℂ)) = 0 := by linear_combination h1 - h2
  have hne : (M.1 1 0 : ℂ) * ((z : ℂ) + (z₀ : ℂ)) + ((M.1 1 1 - M.1 0 0 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, UpperHalfPlane.coe_im] at him
    exact absurd (mul_eq_zero.mp him) (not_or.mpr ⟨real_elliptic_one_zero_ne_zero hM htr,
      (add_pos z.im_pos z₀.im_pos).ne'⟩)
  exact UpperHalfPlane.coe_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne))

lemma exists_conj_rotGL2_real {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) :
    let r : ℝ := Real.sqrt (M.det : ℝ)
    let θ : ℝ := Real.arccos (Matrix.trace M.val / (2 * r))
    let s : ℝ := if 0 < M.1 1 0 then 1 else -1
    Real.sin θ ≠ 0 ∧ ∃ h : GL (Fin 2) ℝ, 0 < (h.det : ℝ) ∧
      h * M * h⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 r (Real.sqrt_pos.mpr hM).ne') * rotGL2 (s * θ) := by
  set T : ℝ := Matrix.trace M.val; set D : ℝ := (M.det : ℝ)
  set r : ℝ := Real.sqrt D
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hM
  have hr2 : r ^ 2 = D := Real.sq_sqrt hM.le
  set θ : ℝ := Real.arccos (T / (2 * r)); set x : ℝ := T / (2 * r)
  have hx2 : x ^ 2 < 1 := by rw [div_pow, mul_pow, hr2, div_lt_one (by positivity)]; nlinarith only [htr]
  have hcos : Real.cos θ = x := Real.cos_arccos (by nlinarith only [hx2]) (by nlinarith only [hx2])
  have hsin_pos : 0 < Real.sin θ := by
    rw [show θ = Real.arccos x from rfl, Real.sin_arccos]; exact Real.sqrt_pos.mpr (by linarith only [hx2])
  have htrM : M.1 0 0 + M.1 1 1 = T := (Matrix.trace_fin_two M.val).symm
  have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = D := by
    dsimp [D]; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hc_ne : M.1 1 0 ≠ 0 := real_elliptic_one_zero_ne_zero hM htr
  let s : ℝ := if 0 < M.1 1 0 then 1 else -1
  have hs_or : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  set ω : ℝ := r * Real.sin θ; have hω_pos : 0 < ω := mul_pos hr_pos hsin_pos
  have hω2 : ω ^ 2 = D - T ^ 2 / 4 := by
    have hsin2 : Real.sin θ ^ 2 = 1 - x ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq θ - hcos * (Real.cos θ + x)
    rw [mul_pow, hr2, hsin2]; dsimp [x]; field_simp [hr_pos.ne']; rw [hr2]; ring
  have hcs_pos : 0 < M.1 1 0 / (s * ω) := by
    rw [div_mul_eq_div_div]; refine div_pos ?_ hω_pos
    dsimp [s]; split_ifs with hc
    · simpa using hc
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hc) hc_ne) (by norm_num)
  let K_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, (M.1 0 0 - T / 2) / (s * ω); 0, M.1 1 0 / (s * ω)]
  have hK_det : K_mat.det = M.1 1 0 / (s * ω) := by simp [K_mat, Matrix.det_fin_two]
  let K : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mk'' K_mat (hK_det ▸ isUnit_iff_ne_zero.mpr hcs_pos.ne')
  refine ⟨hsin_pos.ne', K⁻¹, by simpa [K, hK_det] using inv_pos.mpr hcs_pos, ?_⟩
  rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; ext i j
  have hs_ne : s ≠ 0 := by rcases hs_or with h | h <;> rw [h] <;> norm_num
  have hcos_s : Real.cos (s * θ) = T / (2 * r) := by
    rcases hs_or with h | h <;> simp [h, Real.cos_neg, hcos, x]
  have hsin_s : Real.sin (s * θ) = s * ω / r := by
    rw [show Real.sin (s * θ) = s * Real.sin θ from by rcases hs_or with h | h <;> simp [h, Real.sin_neg]]
    dsimp [ω]; field_simp [hr_pos.ne']
  change (M.1 * K_mat) i j =
    (K_mat * (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr_pos.ne') * rotGL2 (s * θ) :
      GL (Fin 2) ℝ)) i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, rotGL2,
    Matrix.GeneralLinearGroup.val_mk'', Units.val_mk0, Matrix.mul_apply, Fin.sum_univ_two, K_mat,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcos_s, hsin_s]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs_ne, hω_pos.ne', hr_pos.ne']
  · ring
  · have hsω2 : (s * ω) ^ 2 = D - T ^ 2 / 4 := by rw [mul_pow, hs2, one_mul, hω2]
    dsimp only [ω] at hsω2; linear_combination 4 * M.1 0 0 * htrM - 4 * hdetM + 4 * hsω2
  · linear_combination 2 * htrM

lemma bergmanDiag1D_elliptic_integral {k : ℕ} (hk : 3 ≤ k) {M : GL (Fin 2) ℝ}
    (hM : 0 < (M.det : ℝ)) (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) :
    let θ : ℝ := Real.arccos (Matrix.trace M.val / (2 * Real.sqrt (M.det : ℝ)))
    let s : ℝ := if 0 < M.1 1 0 then 1 else -1
    Integrable (bergmanDiag1D k M) volume ∧
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) * ∫ z : UpperHalfPlane, bergmanDiag1D k M z ∂volume =
        ellOrbital1D k (s * θ) := by
  set r : ℝ := Real.sqrt (M.det : ℝ)
  set θ : ℝ := Real.arccos (Matrix.trace M.val / (2 * r))
  set s : ℝ := if 0 < M.1 1 0 then 1 else -1
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hM
  obtain ⟨hsin, h, hh_det, hconj⟩ := exists_conj_rotGL2_real hM htr
  let R : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr_pos.ne') * rotGL2 (s * θ)
  have hR_smul (u : UpperHalfPlane) : R • u = rotGL2 (s * θ) • u := by
    rw [mul_smul, UpperHalfPlane.glScalar_smul]
  have hR_den (u : UpperHalfPlane) :
      ((((R.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom R u) ^ (-(k : ℤ))) =
        (UpperHalfPlane.denom (rotGL2 (s * θ)) u) ^ (-(k : ℤ)) := by
    have hrdet : (R.det : ℝ) = r ^ 2 := by
      simp [R, rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
    have hden : UpperHalfPlane.denom R u = (r : ℂ) * UpperHalfPlane.denom (rotGL2 (s * θ)) u := by
      simp [R, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_mul]; ring
    have hrpow : (((R.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (r : ℂ) ^ k := by
      rw [hrdet, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, Complex.ofReal_pow]
    rw [hrpow, hden, mul_zpow, zpow_neg, zpow_natCast, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr_pos.ne')), one_mul, zpow_neg, zpow_natCast]
  let g : UpperHalfPlane → ℂ := fun u ↦
    bergmanFactor1D k u (rotGL2 (s * θ) • u) *
      conj ((UpperHalfPlane.denom (rotGL2 (s * θ)) u) ^ (-(k : ℤ))) * ((u.im : ℝ) ^ k : ℂ)
  have hcomp_eq : (fun z : UpperHalfPlane ↦ bergmanDiag1D k M z) ∘ (fun u : UpperHalfPlane ↦ h⁻¹ • u) = g := by
    ext u
    change bergmanDiag1D k M (h⁻¹ • u) = g u
    rw [bergmanDiag1D_conj_smul k hM hh_det hconj u]
    change bergmanDiag1D k R u = g u
    simp only [bergmanDiag1D, hR_smul, hR_den, g]
  have hs_or : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hsin_s : Real.sin (s * θ) ≠ 0 := by
    rcases hs_or with h1 | h1
    · rw [h1]; simpa [θ, r] using hsin
    · rw [h1]; simpa [θ, r, Real.sin_neg] using hsin
  have hg_int : Integrable g volume := integrable_ellOrbital1D_integrand hk hsin_s
  have hmp : MeasurePreserving (fun u : UpperHalfPlane ↦ h⁻¹ • u) volume volume :=
    measurePreserving_smul h⁻¹ volume
  have hf_int : Integrable (bergmanDiag1D k M) volume :=
    (hmp.integrable_comp_emb (measurableEmbedding_const_smul h⁻¹)).mp (hcomp_eq ▸ hg_int)
  refine ⟨hf_int, ?_⟩
  rw [← hmp.integral_comp (measurableEmbedding_const_smul h⁻¹) (bergmanDiag1D k M)]
  change _ * ∫ u, ((bergmanDiag1D k M) ∘ (fun u ↦ h⁻¹ • u)) u ∂volume = _
  rw [hcomp_eq]; rfl

end Lib.HilbertGalois.ITF
