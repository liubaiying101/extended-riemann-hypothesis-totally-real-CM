module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP04
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma gl2_conj_diag_mat_bound {a b A_bd y_min y_max : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy_min : 0 < y_min) {M_n : GL (Fin 2) ℝ} (hM_det : (M_n.det : ℝ) = 1)
    {w : UpperHalfPlane} (hM_smul : M_n • UpperHalfPlane.I = w)
    (hw_lo : y_min ≤ w.im) (hw_hi : w.im ≤ y_max) (hw_re : |w.re| ≤ A_bd)
    (r c : Fin 2) :
    |(M_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * M_n⁻¹).1 r c| ≤
      2 * max |a| |b| * ((A_bd ^ 2 + y_max ^ 2 + 1) / y_min) := by
  let R_M : ℝ := (A_bd ^ 2 + y_max ^ 2 + 1) / y_min
  let M_mat : ℝ := 2 * max |a| |b| * R_M
  have hM_sq_sum : (M_n.1 0 0 ^ 2 + M_n.1 0 1 ^ 2) + (M_n.1 1 0 ^ 2 + M_n.1 1 1 ^ 2) ≤ R_M := by
    have him_w : w.im = (1 : ℝ) / (M_n.1 1 0 ^ 2 + M_n.1 1 1 ^ 2) := by
      have him := UpperHalfPlane.im_smul_eq_div_normSq (g := M_n) (z := UpperHalfPlane.I)
      rw [hM_smul, hM_det, abs_one, UpperHalfPlane.I_im, mul_one] at him
      have hden_sq : Complex.normSq (UpperHalfPlane.denom M_n UpperHalfPlane.I) =
          M_n.1 1 0 ^ 2 + M_n.1 1 1 ^ 2 := by
        rw [Complex.normSq_apply]; simp [UpperHalfPlane.denom]; ring
      rwa [hden_sq] at him
    have hbot : M_n.1 1 0 ^ 2 + M_n.1 1 1 ^ 2 = w.im⁻¹ := by rw [him_w, one_div, inv_inv]
    have hnum_sq : M_n.1 0 0 ^ 2 + M_n.1 0 1 ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.im := by
      have hcoe := UpperHalfPlane.coe_smul_of_det_pos (by linarith only [hM_det] : 0 < (M_n.det : ℝ)) UpperHalfPlane.I
      rw [hM_smul] at hcoe
      have hn1 : ‖(w : ℂ)‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; change w.re * w.re + w.im * w.im = _; ring
      have hn2 : ‖UpperHalfPlane.num M_n UpperHalfPlane.I‖ ^ 2 = M_n.1 0 0 ^ 2 + M_n.1 0 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [UpperHalfPlane.num]; ring
      have hn3 : ‖UpperHalfPlane.denom M_n UpperHalfPlane.I‖ ^ 2 = M_n.1 1 0 ^ 2 + M_n.1 1 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [UpperHalfPlane.denom]; ring
      have hdiv := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hcoe
      rw [norm_div, div_pow, hn1, hn2, hn3, hbot, eq_div_iff (inv_ne_zero w.im_pos.ne')] at hdiv
      rw [← hdiv]; field_simp [w.im_pos.ne']
    have hre_sq : w.re ^ 2 ≤ A_bd ^ 2 := by simpa [sq_abs] using sq_le_sq' (abs_le.mp hw_re).1 (abs_le.mp hw_re).2
    have him_sq : w.im ^ 2 ≤ y_max ^ 2 := sq_le_sq' (by linarith only [w.im_pos, hw_hi]) hw_hi
    calc (M_n.1 0 0 ^ 2 + M_n.1 0 1 ^ 2) + (M_n.1 1 0 ^ 2 + M_n.1 1 1 ^ 2)
        = (w.re ^ 2 + w.im ^ 2 + 1) / w.im := by rw [hnum_sq, hbot]; field_simp [w.im_pos.ne']
      _ ≤ (A_bd ^ 2 + y_max ^ 2 + 1) / y_min := by gcongr
  have hM_inv : M_n.inv = !![M_n.1 1 1, -M_n.1 0 1; -M_n.1 1 0, M_n.1 0 0] := by
    have hmul : M_n.1 * !![M_n.1 1 1, -M_n.1 0 1; -M_n.1 1 0, M_n.1 0 0] = 1 := by
      have hd : M_n.1 0 0 * M_n.1 1 1 - M_n.1 0 1 * M_n.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hM_det]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · exact hd
      · ring
      · ring
      · linear_combination hd
    have hinv := congrArg (M_n.inv * ·) hmul
    rw [← Matrix.mul_assoc, M_n.inv_val, Matrix.one_mul, Matrix.mul_one] at hinv
    exact hinv.symm
  have hentry_le (i j : Fin 2) : M_n.1 i j ^ 2 ≤ R_M := by
    fin_cases i <;> fin_cases j <;> dsimp <;>
      linarith only [hM_sq_sum, sq_nonneg (M_n.1 0 0), sq_nonneg (M_n.1 0 1),
        sq_nonneg (M_n.1 1 0), sq_nonneg (M_n.1 1 1)]
  have hprod_le (i₁ j₁ i₂ j₂ : Fin 2) : |M_n.1 i₁ j₁ * M_n.1 i₂ j₂| ≤ R_M := by
    have h1 := hentry_le i₁ j₁; have h2 := hentry_le i₂ j₂
    have hsq : (M_n.1 i₁ j₁ * M_n.1 i₂ j₂) ^ 2 ≤ R_M ^ 2 := by
      nlinarith only [h1, h2, sq_nonneg (M_n.1 i₁ j₁), sq_nonneg (M_n.1 i₂ j₂)]
    rw [← Real.sqrt_sq (by linarith only [sq_nonneg (M_n.1 0 0), hentry_le 0 0] : 0 ≤ R_M),
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hmat : (M_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * M_n⁻¹).val =
      M_n.1 * !![a, 0; 0, b] * M_n.inv := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
    congr 1; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat, hM_inv]
  have ha_le : |a| ≤ max |a| |b| := le_max_left _ _
  have hb_le : |b| ≤ max |a| |b| := le_max_right _ _
  have hterm (x y c : ℝ) (hc : |c| ≤ max |a| |b|) (hxy : |x * y| ≤ R_M) :
      |x * c * y| ≤ max |a| |b| * R_M := by
    rw [show x * c * y = c * (x * y) by ring, abs_mul]
    exact mul_le_mul hc hxy (abs_nonneg _) (by positivity)
  have hterm_neg (x y c : ℝ) (hc : |c| ≤ max |a| |b|) (hxy : |x * y| ≤ R_M) :
      |x * c * -y| ≤ max |a| |b| * R_M := by
    rw [show x * c * -y = -(c * (x * y)) by ring, abs_neg, abs_mul]
    exact mul_le_mul hc hxy (abs_nonneg _) (by positivity)
  have hMmat_eq : max |a| |b| * R_M + max |a| |b| * R_M = M_mat := by dsimp [M_mat]; ring
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add] <;>
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hMmat_eq.le)
  · exact hterm _ _ _ ha_le (hprod_le 0 0 1 1)
  · exact hterm_neg _ _ _ hb_le (hprod_le 0 1 1 0)
  · exact hterm_neg _ _ _ ha_le (hprod_le 0 0 0 1)
  · exact hterm _ _ _ hb_le (hprod_le 0 1 0 0)
  · exact hterm _ _ _ ha_le (hprod_le 1 0 1 1)
  · exact hterm_neg _ _ _ hb_le (hprod_le 1 1 1 0)
  · exact hterm_neg _ _ _ ha_le (hprod_le 1 0 0 1)
  · exact hterm _ _ _ hb_le (hprod_le 1 1 0 0)

structure HypS0Data (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic)
    (q : IndefDoubleCoset D τ₀ K) (γ₀ : D.plusGroup τ₀) where
  h : GL (Fin 2) ℝ
  a : ℝ
  b : ℝ
  ha : a ≠ 0
  hb : b ≠ 0
  S₀ : Subgroup (indefProjGamma' D τ₀ K q.out)
  ψ : S₀ → ℝ
  hh_det : 0 < (h.det : ℝ)
  hab_pos : 0 < a * b
  hab_ne : a ≠ b
  hconj : h * D.toGL2Real τ₀ hsplit γ₀.1 * h⁻¹ = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb]
  hS₀_le : let _ := indefProjGammaConjAction D τ₀ K q.out
    S₀ ≤ MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
  hfin_idx : let _ := indefProjGammaConjAction D τ₀ K q.out
    Finite (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ⧸
      S₀.subgroupOf (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)))
  hS₀_comm : let _ := indefProjGammaConjAction D τ₀ K q.out
    ∀ s : MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K),
      s.1.out.1 * γ₀ * s.1.out.1⁻¹ = γ₀ → s.1 ∈ S₀
  hψ_one : ψ 1 = 0
  hψ_mul : ∀ s₁ s₂ : S₀, ψ (s₁ * s₂) = ψ s₁ + ψ s₂
  hψ_inv : ∀ s : S₀, ψ s⁻¹ = -ψ s
  hψ_zpow : ∀ (s : S₀) (n : ℤ), ψ (s ^ n) = (n : ℝ) * ψ s
  hψ_inj : ∀ s : S₀, ψ s = 0 → s = 1
  hψ_smul : let _ := indefProjGammaAction' D τ₀ hsplit K q.out
    ∀ (s : S₀) (u t : ℝ), s.1 • (h⁻¹ • uhpUTEquiv (u, t)) = h⁻¹ • uhpUTEquiv (u, t + ψ s)
  hψ_disc : ∀ B : ℝ, {s : S₀ | |ψ s| ≤ B}.Finite

end Lib.HilbertGalois.ITF
