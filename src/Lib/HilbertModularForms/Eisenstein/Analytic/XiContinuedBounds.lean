module

public import Lib.HilbertModularForms.Eisenstein.Analytic.XiIntegralEval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Lemma

/-!
# Uniform exponential decay bounds on `xiContinued`

Proves `norm_xiContinued_le` over compact subsets `{s | σ₀ ≤ s.re ∧ ‖s‖ ≤ R}` of
`{Re s > -1/2}`, used for locally uniform convergence of `partialEisNonconstCont`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Lib.HilbertModularForms

private lemma rpow_le_rpow_add_rpow {σ₁ : ℝ} {M : ℕ} {v p : ℝ} (hv : 0 < v)
    (hp₁ : σ₁ ≤ p) (hpM : p ≤ (M : ℝ)) : v ^ p ≤ v ^ σ₁ + v ^ (M : ℝ) := by
  rcases le_or_gt v 1 with hv1 | hv1
  · exact (Real.rpow_le_rpow_of_exponent_ge hv hv1 hp₁).trans (le_add_of_nonneg_right (Real.rpow_nonneg hv.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le hv1.le hpM).trans (le_add_of_nonneg_left (Real.rpow_nonneg hv.le _))

private lemma integrableOn_rpow_mul_exp {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun v : ℝ ↦ v ^ r * Real.exp (-v)) (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := r + 1) (by linarith)).congr_fun
    (fun _ _ ↦ by simp [mul_comm, add_sub_cancel_right]) measurableSet_Ioi

private lemma integrableOn_rpow_add_rpow_exp {lam p q : ℝ} (hlam : 0 < lam) (hp : -1 < p) :
    IntegrableOn (fun v : ℝ ↦ v ^ p * (lam + v) ^ q * Real.exp (-v)) (Ioi 0) := by
  set C₁ := max (lam ^ q) ((lam + 1) ^ q); set C₂ := (lam + 1) ^ max q 0
  have hG₁ : IntegrableOn (fun v : ℝ ↦ C₁ * (Real.exp (-v) * v ^ p)) (Ioi 0) :=
    ((Real.GammaIntegral_convergent (s := p + 1) (by linarith)).congr_fun
      (fun _ _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi).const_mul C₁
  have hG₂ : IntegrableOn (fun v : ℝ ↦ C₂ * (Real.exp (-v) * v ^ (p + max q 0))) (Ioi 0) :=
    ((Real.GammaIntegral_convergent (s := p + max q 0 + 1) (by linarith [le_max_right q 0])).congr_fun
      (fun _ _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi).const_mul C₂
  refine (hG₁.add hG₂).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := mem_Ioi.mp hv
  have hlv : (lam + v) ^ q ≤ C₁ + C₂ * v ^ max q 0 := by
    rcases le_or_gt v 1 with h1 | h1
    · rcases le_or_gt q 0 with hq | hq
      · exact (Real.rpow_le_rpow_of_nonpos hlam (by linarith) hq).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      · exact (Real.rpow_le_rpow (by linarith) (by linarith) hq.le).trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
    · have h2 := Real.rpow_le_rpow (z := max q 0) (by linarith) (show lam + v ≤ (lam + 1) * v by nlinarith) (le_max_right _ _)
      rw [Real.mul_rpow (by linarith) hv'.le] at h2
      exact ((Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left q 0)).trans h2).trans
        (le_add_of_nonneg_left (le_trans (Real.rpow_nonneg hlam.le q) (le_max_left _ _)))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv'.le _) (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le)]
  calc v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ v ^ p * (C₁ + C₂ * v ^ max q 0) * Real.exp (-v) := by gcongr
    _ = C₁ * (Real.exp (-v) * v ^ p) + C₂ * (Real.exp (-v) * v ^ (p + max q 0)) := by rw [Real.rpow_add hv']; ring

private lemma integral_rpow_add_rpow_exp_le (σ₁ : ℝ) (hσ₁_lo : -(1 / 2 : ℝ) < σ₁) (hσ₁_hi : σ₁ < 0) (M : ℕ) :
    ∃ C₀ > 0, ∀ {lam p q : ℝ}, 0 < lam → σ₁ ≤ p → 2 * σ₁ - 1 ≤ p + q → p ≤ (M : ℝ) → q ≤ (M : ℝ) →
      ∫ v in Ioi (0 : ℝ), v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ C₀ * (1 + lam⁻¹) * (1 + lam) ^ M := by
  have hint_s := integrableOn_rpow_mul_exp (r := σ₁) (by linarith)
  have hint_sM := integrableOn_rpow_mul_exp (r := σ₁ + (M : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hint_M := integrableOn_rpow_mul_exp (r := (M : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hint_2M := integrableOn_rpow_mul_exp (r := ((2 * M : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * M)])
  set A₁ : ℝ := ∫ v in Ioi (0 : ℝ), (v ^ σ₁ + v ^ (M : ℝ)) * Real.exp (-v)
  set A₂ : ℝ := (2 : ℝ) ^ M * ∫ v in Ioi (0 : ℝ), (v ^ σ₁ + v ^ (σ₁ + (M : ℝ)) + v ^ (M : ℝ) + v ^ ((2 * M : ℕ) : ℝ)) * Real.exp (-v)
  set A₃ : ℝ := (σ₁ + 1)⁻¹ + (-2 * σ₁)⁻¹ + ∫ v in Ioi (0 : ℝ), v ^ (M : ℝ) * Real.exp (-v)
  have hA₃ : 0 < A₃ := by
    have hnn : 0 ≤ ∫ v in Ioi (0 : ℝ), v ^ (M : ℝ) * Real.exp (-v) :=
      setIntegral_nonneg measurableSet_Ioi fun v hv ↦ mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Real.exp_pos _).le
    have h1 : 0 < (σ₁ + 1)⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 < (-2 * σ₁)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  refine ⟨max A₁ (max A₂ A₃), lt_of_lt_of_le hA₃ (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro lam p q hlam hp₁ hpq hpM hqM
  have h1lam : 1 ≤ (1 + lam) ^ M := one_le_pow₀ (by linarith)
  have h1inv : 1 ≤ 1 + lam⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hlam.le)
  have hint_f := integrableOn_rpow_add_rpow_exp (q := q) hlam (by linarith : -1 < p)
  rcases lt_or_ge 0 q with hq | hq
  · have hint_g : IntegrableOn (fun v : ℝ ↦ (1 + lam) ^ M * (2 : ℝ) ^ M *
        ((v ^ σ₁ + v ^ (σ₁ + (M : ℝ)) + v ^ (M : ℝ) + v ^ ((2 * M : ℕ) : ℝ)) * Real.exp (-v))) (Ioi 0) :=
      ((((hint_s.add hint_sM).add hint_M).add hint_2M).congr_fun
        (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi).const_mul _
    have hmono : ∫ v in Ioi (0 : ℝ), v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (1 + lam) ^ M * A₂ := by
      rw [← mul_assoc ((1 + lam) ^ M), ← integral_const_mul]
      refine setIntegral_mono_on hint_f hint_g measurableSet_Ioi fun v hv ↦ ?_
      have hv' : 0 < v := mem_Ioi.mp hv
      have hlv_q : (lam + v) ^ q ≤ (1 + lam) ^ M * (2 : ℝ) ^ M * (1 + v ^ (M : ℝ)) := by
        have h1 : (lam + v) ^ q ≤ ((1 + lam) * (1 + v)) ^ (M : ℝ) :=
          (Real.rpow_le_rpow (by linarith) (by nlinarith) hq.le).trans (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hqM)
        have h2 : 1 + v ≤ 2 * max 1 v := by rcases le_max_iff.mp (le_refl (max 1 v)) with _ | _ <;> linarith [le_max_left 1 v, le_max_right 1 v]
        have hm : (max 1 v) ^ M ≤ 1 + v ^ (M : ℝ) := by
          rcases le_or_gt v 1 with hv1 | hv1
          · rw [max_eq_left hv1, one_pow]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv'.le _)
          · rw [max_eq_right hv1.le, ← Real.rpow_natCast]; exact le_add_of_nonneg_left zero_le_one
        have h3 : (1 + v) ^ (M : ℝ) ≤ (2 : ℝ) ^ M * (1 + v ^ (M : ℝ)) := by
          rw [Real.rpow_natCast]; exact (pow_le_pow_left₀ (by linarith) h2 M).trans ((mul_pow _ _ _).le.trans (by gcongr))
        calc (lam + v) ^ q ≤ ((1 + lam) * (1 + v)) ^ (M : ℝ) := h1
          _ = (1 + lam) ^ M * (1 + v) ^ (M : ℝ) := by rw [Real.mul_rpow (by linarith) (by linarith), Real.rpow_natCast]
          _ ≤ (1 + lam) ^ M * ((2 : ℝ) ^ M * (1 + v ^ (M : ℝ))) := by gcongr
          _ = (1 + lam) ^ M * (2 : ℝ) ^ M * (1 + v ^ (M : ℝ)) := by ring
      have hvp := rpow_le_rpow_add_rpow hv' hp₁ hpM
      have hexp : (v ^ σ₁ + v ^ (M : ℝ)) * (1 + v ^ (M : ℝ)) =
          v ^ σ₁ + v ^ (σ₁ + (M : ℝ)) + v ^ (M : ℝ) + v ^ ((2 * M : ℕ) : ℝ) := by
        have h1 : v ^ σ₁ * v ^ (M : ℝ) = v ^ (σ₁ + (M : ℝ)) := (Real.rpow_add hv' σ₁ M).symm
        have h2 : v ^ (M : ℝ) * v ^ (M : ℝ) = v ^ ((2 * M : ℕ) : ℝ) := by rw [Real.rpow_natCast, Real.rpow_natCast, ← pow_add, two_mul]
        linear_combination h1 + h2
      calc v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (v ^ σ₁ + v ^ (M : ℝ)) * ((1 + lam) ^ M * (2 : ℝ) ^ M * (1 + v ^ (M : ℝ))) * Real.exp (-v) := by gcongr
        _ = (1 + lam) ^ M * (2 : ℝ) ^ M * ((v ^ σ₁ + v ^ (σ₁ + (M : ℝ)) + v ^ (M : ℝ) + v ^ ((2 * M : ℕ) : ℝ)) * Real.exp (-v)) := by
            linear_combination (1 + lam) ^ M * (2 : ℝ) ^ M * Real.exp (-v) * hexp
    have hA₂_nn : 0 ≤ A₂ := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun v hv ↦ by
      have hv' := (mem_Ioi.mp hv).le
      exact mul_nonneg (add_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg hv' _) (Real.rpow_nonneg hv' _))
        (Real.rpow_nonneg hv' _)) (Real.rpow_nonneg hv' _)) (Real.exp_pos _).le)
    calc ∫ v in Ioi (0 : ℝ), v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (1 + lam) ^ M * A₂ := hmono
      _ ≤ (1 + lam) ^ M * (A₂ * (1 + lam⁻¹)) := by gcongr; exact le_mul_of_one_le_right hA₂_nn h1inv
      _ ≤ max A₁ (max A₂ A₃) * (1 + lam⁻¹) * (1 + lam) ^ M := by
          rw [show (1 + lam) ^ M * (A₂ * (1 + lam⁻¹)) = A₂ * (1 + lam⁻¹) * (1 + lam) ^ M by ring]
          gcongr; exact le_trans (le_max_left A₂ A₃) (le_max_right A₁ _)
  · rcases le_or_gt 1 lam with hlam1 | hlam1
    · have hint_g : IntegrableOn (fun v : ℝ ↦ (v ^ σ₁ + v ^ (M : ℝ)) * Real.exp (-v)) (Ioi 0) :=
        (hint_s.add hint_M).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hmono : ∫ v in Ioi (0 : ℝ), v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ A₁ := by
        refine setIntegral_mono_on hint_f hint_g measurableSet_Ioi fun v hv ↦ ?_
        have hv' : 0 < v := mem_Ioi.mp hv
        exact (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_rpow_add_rpow hv' hp₁ hpM)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq) (Real.rpow_nonneg (by linarith) _)
          (add_nonneg (Real.rpow_nonneg hv'.le _) (Real.rpow_nonneg hv'.le _))) (Real.exp_pos _).le).trans_eq (by ring)
      have hA₁_nn : 0 ≤ A₁ := setIntegral_nonneg measurableSet_Ioi fun v hv ↦
        mul_nonneg (add_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Real.rpow_nonneg (mem_Ioi.mp hv).le _)) (Real.exp_pos _).le
      calc ∫ v in Ioi (0 : ℝ), v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ A₁ := hmono
        _ ≤ A₁ * (1 + lam⁻¹) * (1 + lam) ^ M := by
            rw [mul_assoc]; exact le_mul_of_one_le_right hA₁_nn (one_le_mul_of_one_le_of_one_le h1inv h1lam)
        _ ≤ max A₁ (max A₂ A₃) * (1 + lam⁻¹) * (1 + lam) ^ M := by gcongr; exact le_max_left _ _
    · have hi1 : IntegrableOn (fun v : ℝ ↦ v ^ p * (lam + v) ^ q * Real.exp (-v)) (Ioc 0 1) := hint_f.mono_set Set.Ioc_subset_Ioi_self
      have hi2 : IntegrableOn (fun v : ℝ ↦ v ^ p * (lam + v) ^ q * Real.exp (-v)) (Ioi 1) := hint_f.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have hi1a := hi1.mono_set (Set.Ioc_subset_Ioc_right hlam1.le); have hi1b := hi1.mono_set (Set.Ioc_subset_Ioc_left hlam.le)
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2,
        ← Set.Ioc_union_Ioc_eq_Ioc hlam.le hlam1.le, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1a hi1b]
      have hlam_pow_gen : ∀ {r : ℝ}, -1 ≤ r → lam ^ r ≤ 1 + lam⁻¹ := fun {r} hr ↦ by
        have h1 : lam ^ r ≤ lam ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hlam hlam1.le hr
        rw [Real.rpow_neg_one] at h1; exact h1.trans (le_add_of_nonneg_left zero_le_one)
      have hpiece1 : ∫ v in Ioc 0 lam, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (σ₁ + 1)⁻¹ * (1 + lam⁻¹) := by
        have hint_p : IntegrableOn (fun v : ℝ ↦ lam ^ q * v ^ p) (Ioc 0 lam) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p)).1.const_mul _
        have hmono1 : ∫ v in Ioc 0 lam, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ ∫ v in Ioc 0 lam, lam ^ q * v ^ p := by
          refine setIntegral_mono_on hi1a hint_p measurableSet_Ioc fun v hv ↦ ?_
          have hv0 : 0 < v := hv.1
          have hlv : (lam + v) ^ q ≤ lam ^ q := Real.rpow_le_rpow_of_nonpos hlam (by linarith) hq
          have hexp : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          calc v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ v ^ p * lam ^ q * 1 := by gcongr
            _ = lam ^ q * v ^ p := by ring
        have hI1_val : ∫ v in Ioc 0 lam, lam ^ q * v ^ p = lam ^ (p + q + 1) / (p + 1) := by
          rw [← intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < p)), Real.zero_rpow (by linarith), sub_zero,
            mul_div_assoc', ← Real.rpow_add hlam]; congr 2; ring
        have hinv : (p + 1)⁻¹ ≤ (σ₁ + 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        have hlp : lam ^ (p + q + 1) ≤ 1 + lam⁻¹ := hlam_pow_gen (by linarith)
        calc ∫ v in Ioc 0 lam, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (p + 1)⁻¹ * lam ^ (p + q + 1) := by
              rw [← div_eq_inv_mul, ← hI1_val]; exact hmono1
          _ ≤ (σ₁ + 1)⁻¹ * (1 + lam⁻¹) := by gcongr; exact inv_nonneg.mpr (by linarith)
      have hpiece2 : ∫ v in Ioc lam 1, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (-2 * σ₁)⁻¹ * (1 + lam⁻¹) := by
        have h0_not_mem : (0 : ℝ) ∉ uIcc lam 1 := by rw [Set.uIcc_of_le hlam1.le]; rintro ⟨h1, _⟩; linarith
        have hint_2s : IntegrableOn (fun v : ℝ ↦ v ^ (2 * σ₁ - 1)) (Ioc lam 1) :=
          (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_not_mem)).1
        have hmono2 : ∫ v in Ioc lam 1, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ ∫ v in Ioc lam 1, v ^ (2 * σ₁ - 1) := by
          refine setIntegral_mono_on hi1b hint_2s measurableSet_Ioc fun v hv ↦ ?_
          have hv0 : 0 < v := lt_trans hlam hv.1
          have hlv : (lam + v) ^ q ≤ v ^ q := Real.rpow_le_rpow_of_nonpos hv0 (by linarith) hq
          have hexp : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          calc v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ v ^ p * v ^ q * 1 := by gcongr
            _ = v ^ (p + q) := by rw [mul_one, ← Real.rpow_add hv0]
            _ ≤ v ^ (2 * σ₁ - 1) := Real.rpow_le_rpow_of_exponent_ge hv0 hv.2 hpq
        have hI2_val : ∫ v in Ioc lam 1, v ^ (2 * σ₁ - 1) = (lam ^ (2 * σ₁) - 1) / (-2 * σ₁) := by
          rw [← intervalIntegral.integral_of_le hlam1.le, integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩),
            Real.one_rpow, show 2 * σ₁ - 1 + 1 = 2 * σ₁ by ring]; ring
        have hlp : lam ^ (2 * σ₁) ≤ 1 + lam⁻¹ := hlam_pow_gen (by linarith)
        calc ∫ v in Ioc lam 1, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ (lam ^ (2 * σ₁) - 1) / (-2 * σ₁) := hI2_val ▸ hmono2
          _ ≤ (-2 * σ₁)⁻¹ * lam ^ (2 * σ₁) := by rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)
          _ ≤ (-2 * σ₁)⁻¹ * (1 + lam⁻¹) := by gcongr; exact inv_nonneg.mpr (by linarith)
      have hpiece3 : ∫ v in Ioi 1, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ ∫ v in Ioi (0 : ℝ), v ^ (M : ℝ) * Real.exp (-v) := by
        have h1 : ∫ v in Ioi 1, v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ ∫ v in Ioi 1, v ^ (M : ℝ) * Real.exp (-v) := by
          refine setIntegral_mono_on hi2 (hint_M.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun v hv ↦ ?_
          have hv' : 1 < v := mem_Ioi.mp hv
          have hlv : (lam + v) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq
          have hvp : v ^ p ≤ v ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le hv'.le hpM
          have hnn1 : 0 ≤ (lam + v) ^ q := Real.rpow_nonneg (by linarith) _; have hnn2 : 0 ≤ v ^ (M : ℝ) := Real.rpow_nonneg (by linarith) _
          calc v ^ p * (lam + v) ^ q * Real.exp (-v) ≤ v ^ (M : ℝ) * 1 * Real.exp (-v) := by gcongr
            _ = v ^ (M : ℝ) * Real.exp (-v) := by ring
        refine h1.trans (setIntegral_mono_set hint_M ?_ (Eventually.of_forall fun v hv ↦ Set.Ioi_subset_Ioi zero_le_one hv))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Real.exp_pos _).le
      have hint_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), v ^ (M : ℝ) * Real.exp (-v) :=
        setIntegral_nonneg measurableSet_Ioi fun v hv ↦ mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Real.exp_pos _).le
      have hsum : (∫ v in Ioc 0 lam, v ^ p * (lam + v) ^ q * Real.exp (-v)) +
          (∫ v in Ioc lam 1, v ^ p * (lam + v) ^ q * Real.exp (-v)) +
          (∫ v in Ioi 1, v ^ p * (lam + v) ^ q * Real.exp (-v)) ≤ A₃ * (1 + lam⁻¹) := by
        have h3 := le_mul_of_one_le_right hint_nn h1inv
        have hA₃_eq : A₃ * (1 + lam⁻¹) = (σ₁ + 1)⁻¹ * (1 + lam⁻¹) + (-2 * σ₁)⁻¹ * (1 + lam⁻¹) +
            (∫ v in Ioi (0 : ℝ), v ^ (M : ℝ) * Real.exp (-v)) * (1 + lam⁻¹) := by dsimp only [A₃]; ring
        linarith
      calc _ ≤ A₃ * (1 + lam⁻¹) := hsum
        _ ≤ A₃ * (1 + lam⁻¹) * (1 + lam) ^ M := le_mul_of_one_le_right (by positivity) h1lam
        _ ≤ max A₁ (max A₂ A₃) * (1 + lam⁻¹) * (1 + lam) ^ M := by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma exists_bound_inv_gamma_add (σ₀ R a : ℝ) (ha : 0 < a + σ₀) :
    ∃ G ≥ 0, ∀ s : ℂ, σ₀ ≤ s.re → ‖s‖ ≤ R → ‖(Complex.Gamma ((a : ℂ) + s))⁻¹‖ ≤ G := by
  have hK : IsCompact {s : ℂ | σ₀ ≤ s.re ∧ ‖s‖ ≤ R} := by
    rw [show {s : ℂ | σ₀ ≤ s.re ∧ ‖s‖ ≤ R} = Metric.closedBall 0 R ∩ {s : ℂ | σ₀ ≤ s.re} by
      ext s; simp [Metric.mem_closedBall, dist_zero_right, and_comm]]
    exact (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hcont : ContinuousOn (fun s : ℂ ↦ (Complex.Gamma ((a : ℂ) + s))⁻¹) {s : ℂ | σ₀ ≤ s.re ∧ ‖s‖ ≤ R} := fun s hs ↦ by
    have hre : 0 < ((a : ℂ) + s).re := by simp only [add_re, ofReal_re]; linarith [hs.1]
    have hd := Complex.differentiableAt_Gamma ((a : ℂ) + s) fun m hm ↦ by
      have hre_eq := congr_arg Complex.re hm; simp only [add_re, ofReal_re, neg_re, natCast_re] at hre_eq
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
    exact ((hd.continuousAt.comp (continuous_const.add continuous_id).continuousAt).inv₀
      (Complex.Gamma_ne_zero_of_re_pos hre)).continuousWithinAt
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨max G 0, le_max_right _ _, fun s h1 h2 ↦ (hG s ⟨h1, h2⟩).trans (le_max_left _ _)⟩

/-- Uniform exponential decay bound on `xiContinued` over compact subsets of `{Re s > -1/2}`. -/
theorem norm_xiContinued_le {k : ℤ} (hk : 1 ≤ k) {σ₀ R : ℝ}
    (hσ₀ : -(1 / 2 : ℝ) < σ₀) :
    ∃ C > 0, ∀ (s : ℂ) (y t : ℝ), σ₀ ≤ s.re → ‖s‖ ≤ R → y ≠ 0 → t ≠ 0 →
      ‖xiContinued k s y t‖ ≤
        C * |y| ^ (1 - (k : ℝ) - 2 * s.re) *
          (1 + (|y * t|)⁻¹) * (1 + |y * t|) ^ (k.toNat + ⌈R⌉₊ + 2) *
          Real.exp (-2 * Real.pi * |y * t|) := by
  obtain ⟨G₁, hG1_nn, hG₁⟩ := exists_bound_inv_gamma_add σ₀ R (k : ℝ)
    (by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk])
  obtain ⟨G₂, hG2_nn, hG₂⟩ := exists_bound_inv_gamma_add σ₀ R 1 (by linarith)
  let σ₁ : ℝ := min σ₀ (-(1 / 4 : ℝ)); let M : ℕ := k.toNat + ⌈R⌉₊
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := integral_rpow_add_rpow_exp_le σ₁
    (lt_min hσ₀ (by norm_num)) (min_lt_iff.mpr (Or.inr (by norm_num))) M
  let R' := max R 0; let P₁ := (2 * Real.pi) ^ ((k : ℝ) + 2 * R)
  let P₂ := (4 * Real.pi) ^ (1 - (k : ℝ) - 2 * σ₀); let P₃ := (4 * Real.pi) ^ M
  let C : ℝ := P₁ * P₂ * P₃ * G₁ * G₂ * C₀ * ((k : ℝ) + 2 * R' + 2) + 1
  have hP1_nn : 0 ≤ P₁ := Real.rpow_nonneg Real.two_pi_pos.le _; have hP2_nn : 0 ≤ P₂ := Real.rpow_nonneg (by positivity) _
  have hR'_nn : 0 ≤ R' := le_max_right R 0; have hk_nn : 0 ≤ (k : ℝ) := by exact_mod_cast (by linarith : 0 ≤ k)
  have hnn_pref : 0 ≤ P₁ * P₂ * P₃ * G₁ * G₂ * C₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP1_nn hP2_nn) (by positivity)) hG1_nn) hG2_nn) hC₀_pos.le
  refine ⟨C, by have : 0 ≤ P₁ * P₂ * P₃ * G₁ * G₂ * C₀ * ((k : ℝ) + 2 * R' + 2) := mul_nonneg hnn_pref (by linarith); linarith,
    fun s y t hs_re hs_norm hy ht ↦ ?_⟩
  have hpos_y : ∀ (y' t' : ℝ), 0 < y' → t' ≠ 0 →
      ‖xiContinued k s y' t'‖ ≤ C * |y'| ^ (1 - (k : ℝ) - 2 * s.re) *
        (1 + (|y' * t'|)⁻¹) * (1 + |y' * t'|) ^ (k.toNat + ⌈R⌉₊ + 2) * Real.exp (-2 * Real.pi * |y' * t'|) := by
    intro y' t' hy' ht'
    have hs_re_le : s.re ≤ R := (Complex.re_le_norm s).trans hs_norm
    have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by linarith : 0 ≤ k)
    have hM_ge : (k : ℝ) + s.re ≤ (M : ℝ) := by simp only [M, Nat.cast_add, hk_cast]; linarith [Nat.le_ceil R]
    have hs_M : s.re ≤ (M : ℝ) := by linarith
    have hσ₁_le : σ₁ ≤ s.re := (min_le_left σ₀ _).trans hs_re
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_pi_pos, Real.pi_gt_three]
    have h4pi_ge1 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_pi_pos, Real.pi_gt_three]
    have hG1_bd : ‖(Complex.Gamma ((k : ℂ) + s))⁻¹‖ ≤ G₁ := by simpa using hG₁ s hs_re hs_norm
    have hG2_bd : ‖(Complex.Gamma (s + 1))⁻¹‖ ≤ G₂ := by simpa [add_comm] using hG₂ s hs_re hs_norm
    have hpref_base : ‖(-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) /
          Complex.Gamma ((k : ℂ) + s) * ((4 * Real.pi * y' : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s)‖ ≤
        P₁ * G₁ * P₂ * |y'| ^ (1 - (k : ℝ) - 2 * s.re) := by
      have hP1_bd : ‖((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)‖ ≤ P₁ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.two_pi_pos]; simp only [add_re, intCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
        exact Real.rpow_le_rpow_of_exponent_le h2pi_ge1 (by linarith)
      have hP2_bd : ‖((4 * Real.pi * y' : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s)‖ ≤ P₂ * |y'| ^ (1 - (k : ℝ) - 2 * s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp only [sub_re, one_re, intCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
        rw [Real.mul_rpow (by positivity) hy'.le, abs_of_pos hy']
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h4pi_ge1 (by linarith)) (Real.rpow_nonneg hy'.le _)
      simp only [norm_mul, norm_zpow, norm_neg, Complex.norm_I, one_zpow, one_mul, div_eq_mul_inv]
      have hy_nn : 0 ≤ |y'| ^ (1 - (k : ℝ) - 2 * s.re) := Real.rpow_nonneg (abs_nonneg _) _
      calc _ ≤ P₁ * G₁ * (P₂ * |y'| ^ (1 - (k : ℝ) - 2 * s.re)) := by gcongr
        _ = P₁ * G₁ * P₂ * |y'| ^ (1 - (k : ℝ) - 2 * s.re) := by ring
    set u : ℝ := |y' * t'|; have hu : 0 < u := abs_pos.mpr (mul_ne_zero hy'.ne' ht')
    set lam : ℝ := 4 * Real.pi * u; have hlam : 0 < lam := by positivity
    have hlam_inv : 1 + lam⁻¹ ≤ 1 + u⁻¹ := by gcongr; exact le_mul_of_one_le_left hu.le h4pi_ge1
    have hlam_pow : (1 + lam) ^ M ≤ P₃ * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2) := by
      calc (1 + lam) ^ M ≤ ((4 * Real.pi) * (1 + u)) ^ M := pow_le_pow_left₀ (by linarith) (by dsimp only [lam]; nlinarith [h4pi_ge1]) M
        _ = P₃ * (1 + u) ^ M := mul_pow _ _ _
        _ ≤ P₃ * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by dsimp only [M]; omega)) (by positivity)
    have hcoeff_bd : P₁ * P₂ * P₃ * G₁ * G₂ * C₀ * ((k : ℝ) + R' + 2) ≤ C :=
      (mul_le_mul_of_nonneg_left (by linarith) hnn_pref).trans (le_add_of_nonneg_right zero_le_one)
    rcases lt_or_gt_of_ne ht' with ht_neg | ht_pos
    · have hxi : xiContinued k s y' t' = xiMinusCont k s y' t' := by simp [xiContinued, hy'.ne', hy', ht', not_lt.mpr ht_neg.le]
      rw [hxi]; dsimp only [xiMinusCont]
      have hlam_eq : 4 * Real.pi * (-t') * y' = lam := by dsimp only [lam, u]; rw [abs_mul, abs_of_pos hy', abs_of_neg ht_neg]; ring
      have hexp_eq : ‖Complex.exp ((-2 * Real.pi * (-t') * y' : ℝ) : ℂ)‖ = Real.exp (-2 * Real.pi * u) := by
        rw [Complex.norm_exp]; simp only [ofReal_re]; congr 1; dsimp only [u]; rw [abs_mul, abs_of_pos hy', abs_of_neg ht_neg]; ring
      have hΓs_bd : ‖(Complex.Gamma s)⁻¹‖ ≤ R' * G₂ := by
        rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, norm_mul]
        exact mul_le_mul (hs_norm.trans (le_max_left R 0)) hG2_bd (norm_nonneg _) hR'_nn
      have hint_bd : ‖∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((k : ℂ) + s - 1) * ((4 * Real.pi * (-t') * y' + v : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(v : ℂ))‖ ≤
          C₀ * (1 + lam⁻¹) * (1 + lam) ^ M := by
        rw [hlam_eq]
        have hint_dom := integrableOn_rpow_add_rpow_exp (p := (k : ℝ) + s.re - 1) (q := s.re - 1)
          hlam (by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk])
        refine (norm_integral_le_of_norm_le hint_dom ?_).trans (hC₀ hlam
          (by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk])
          (by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk]) (by linarith) (by linarith))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv' : 0 < v := mem_Ioi.mp hv
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv', Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
        simp [sub_re, add_re, intCast_re, one_re, neg_re, ofReal_re]
      have hcoeff : P₁ * G₁ * (R' * G₂) * P₂ * C₀ * P₃ ≤ C := by
        have hnn : 0 ≤ P₁ * P₂ * P₃ * G₁ * G₂ * C₀ :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP1_nn hP2_nn) (by positivity)) hG1_nn) hG2_nn) hC₀_pos.le
        calc P₁ * G₁ * (R' * G₂) * P₂ * C₀ * P₃ = (P₁ * P₂ * P₃ * G₁ * G₂ * C₀) * R' := by ring
          _ ≤ (P₁ * P₂ * P₃ * G₁ * G₂ * C₀) * ((k : ℝ) + R' + 2) := mul_le_mul_of_nonneg_left (by linarith) hnn
          _ ≤ C := hcoeff_bd
      rw [show (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) / (Complex.Gamma ((k : ℂ) + s) * Complex.Gamma s) *
          ((4 * Real.pi * y' : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) = ((-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) /
          Complex.Gamma ((k : ℂ) + s) * ((4 * Real.pi * y' : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s)) * (Complex.Gamma s)⁻¹ by
          rw [div_eq_mul_inv, mul_inv]; ring, norm_mul, norm_mul, norm_mul, hexp_eq]
      have hint_bd2 : ‖∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((k : ℂ) + s - 1) * ((4 * Real.pi * (-t') * y' + v : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(v : ℂ))‖ ≤
          C₀ * (1 + u⁻¹) * (P₃ * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2)) := hint_bd.trans (by gcongr)
      calc ‖_‖ * ‖(Complex.Gamma s)⁻¹‖ * Real.exp (-2 * Real.pi * u) * ‖∫ v in Ioi (0 : ℝ), _‖
          ≤ (P₁ * G₁ * P₂ * |y'| ^ (1 - (k : ℝ) - 2 * s.re)) * (R' * G₂) * Real.exp (-2 * Real.pi * u) * (C₀ * (1 + u⁻¹) * (P₃ * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2))) := by
            have hy_nn : 0 ≤ |y'| ^ (1 - (k : ℝ) - 2 * s.re) := Real.rpow_nonneg (abs_nonneg _) _
            gcongr
        _ = (P₁ * G₁ * (R' * G₂) * P₂ * C₀ * P₃) * |y'| ^ (1 - (k : ℝ) - 2 * s.re) * (1 + u⁻¹) * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2) * Real.exp (-2 * Real.pi * u) := by ring
        _ ≤ C * |y'| ^ (1 - (k : ℝ) - 2 * s.re) * (1 + u⁻¹) * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2) * Real.exp (-2 * Real.pi * u) := by gcongr
    · have hxi : xiContinued k s y' t' = xiPlusCont k s y' t' := by simp [xiContinued, hy'.ne', hy', ht', ht_pos]
      rw [hxi]; dsimp only [xiPlusCont]
      have hlam_eq : 4 * Real.pi * t' * y' = lam := by dsimp only [lam, u]; rw [abs_mul, abs_of_pos hy', abs_of_pos ht_pos]; ring
      have hexp_eq : ‖Complex.exp ((-2 * Real.pi * t' * y' : ℝ) : ℂ)‖ = Real.exp (-2 * Real.pi * u) := by
        rw [Complex.norm_exp]; simp only [ofReal_re]; congr 1; dsimp only [u]; rw [abs_mul, abs_of_pos hy', abs_of_pos ht_pos]; ring
      have hks1_bd : ‖(k : ℂ) + s - 1‖ ≤ (k : ℝ) + R' + 1 := by
        calc ‖(k : ℂ) + s - 1‖ ≤ ‖(k : ℂ) + s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖(k : ℂ)‖ + ‖s‖ + 1 := by simpa using add_le_add_right (norm_add_le (k : ℂ) s) 1
          _ = (k : ℝ) + ‖s‖ + 1 := by simp [abs_of_nonneg hk_nn]
          _ ≤ (k : ℝ) + R' + 1 := by linarith [hs_norm.trans (le_max_left R 0)]
      have hint_bd : ‖-(Complex.Gamma (s + 1))⁻¹ * ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ s * (((k : ℂ) + s - 1) * ((4 * Real.pi * t' * y' + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) -
              ((4 * Real.pi * t' * y' + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) * Complex.exp (-(v : ℂ))‖ ≤
          G₂ * ((k : ℝ) + R' + 2) * (C₀ * (1 + lam⁻¹) * (1 + lam) ^ M) := by
        rw [norm_mul, norm_neg, hlam_eq]
        have hd1 := (integrableOn_rpow_add_rpow_exp (p := s.re) (q := (k : ℝ) + s.re - 2) hlam (by linarith)).const_mul ((k : ℝ) + R' + 1)
        have hd2 := integrableOn_rpow_add_rpow_exp (p := s.re) (q := (k : ℝ) + s.re - 1) hlam (by linarith)
        have hmono := norm_integral_le_of_norm_le (hd1.add hd2) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv' : 0 < v := mem_Ioi.mp hv
          have hlv1 : ‖((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2)‖ = (lam + v) ^ ((k : ℝ) + s.re - 2) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp [add_re, sub_re, intCast_re]
          have hlv2 : ‖((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)‖ = (lam + v) ^ ((k : ℝ) + s.re - 1) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp [add_re, sub_re, intCast_re]
          have htri : ‖((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) - ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)‖ ≤
              ((k : ℝ) + R' + 1) * (lam + v) ^ ((k : ℝ) + s.re - 2) + (lam + v) ^ ((k : ℝ) + s.re - 1) := by
            calc ‖_ - _‖ ≤ ‖((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2)‖ + ‖((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)‖ := norm_sub_le _ _
              _ = ‖(k : ℂ) + s - 1‖ * (lam + v) ^ ((k : ℝ) + s.re - 2) + (lam + v) ^ ((k : ℝ) + s.re - 1) := by rw [norm_mul, hlv1, hlv2]
              _ ≤ ((k : ℝ) + R' + 1) * (lam + v) ^ ((k : ℝ) + s.re - 2) + (lam + v) ^ ((k : ℝ) + s.re - 1) := by gcongr
          calc ‖(v : ℂ) ^ s * (((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) - ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) * Complex.exp (-(v : ℂ))‖
              = v ^ s.re * ‖((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) - ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)‖ * Real.exp (-v) := by
                rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv' s, Complex.norm_exp]; simp only [neg_re, ofReal_re]
            _ ≤ v ^ s.re * (((k : ℝ) + R' + 1) * (lam + v) ^ ((k : ℝ) + s.re - 2) + (lam + v) ^ ((k : ℝ) + s.re - 1)) * Real.exp (-v) := by gcongr
            _ = ((k : ℝ) + R' + 1) * (v ^ s.re * (lam + v) ^ ((k : ℝ) + s.re - 2) * Real.exp (-v)) + v ^ s.re * (lam + v) ^ ((k : ℝ) + s.re - 1) * Real.exp (-v) := by ring)
        dsimp only [Pi.add_apply] at hmono; rw [integral_add hd1 hd2, integral_const_mul] at hmono
        have hI1 := hC₀ (p := s.re) (q := (k : ℝ) + s.re - 2) hlam hσ₁_le (by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk]) hs_M (by linarith)
        have hI2 := hC₀ (p := s.re) (q := (k : ℝ) + s.re - 1) hlam hσ₁_le (by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk]) hs_M (by linarith)
        have hI : ‖∫ v in Ioi (0 : ℝ), _‖ ≤ ((k : ℝ) + R' + 2) * (C₀ * (1 + lam⁻¹) * (1 + lam) ^ M) :=
          hmono.trans (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) + R' + 1 by linarith])
        calc ‖(Complex.Gamma (s + 1))⁻¹‖ * ‖∫ v in Ioi (0 : ℝ), _‖ ≤ G₂ * (((k : ℝ) + R' + 2) * (C₀ * (1 + lam⁻¹) * (1 + lam) ^ M)) :=
              mul_le_mul hG2_bd hI (norm_nonneg _) hG2_nn
          _ = G₂ * ((k : ℝ) + R' + 2) * (C₀ * (1 + lam⁻¹) * (1 + lam) ^ M) := by ring
      have hcoeff : P₁ * G₁ * P₂ * G₂ * C₀ * P₃ * ((k : ℝ) + R' + 2) ≤ C := by
        calc P₁ * G₁ * P₂ * G₂ * C₀ * P₃ * ((k : ℝ) + R' + 2) = P₁ * P₂ * P₃ * G₁ * G₂ * C₀ * ((k : ℝ) + R' + 2) := by ring
          _ ≤ C := hcoeff_bd
      rw [norm_mul, norm_mul, hexp_eq]
      calc ‖_‖ * Real.exp (-2 * Real.pi * u) * ‖-(Complex.Gamma (s + 1))⁻¹ * _‖
          ≤ (P₁ * G₁ * P₂ * |y'| ^ (1 - (k : ℝ) - 2 * s.re)) * Real.exp (-2 * Real.pi * u) * (G₂ * ((k : ℝ) + R' + 2) * (C₀ * (1 + u⁻¹) * (P₃ * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2)))) := by
            exact mul_le_mul (mul_le_mul hpref_base le_rfl (Real.exp_pos _).le (by positivity)) (hint_bd.trans (by gcongr)) (norm_nonneg _) (by positivity)
        _ = (P₁ * G₁ * P₂ * G₂ * C₀ * P₃ * ((k : ℝ) + R' + 2)) * |y'| ^ (1 - (k : ℝ) - 2 * s.re) * (1 + u⁻¹) * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2) * Real.exp (-2 * Real.pi * u) := by ring
        _ ≤ C * |y'| ^ (1 - (k : ℝ) - 2 * s.re) * (1 + u⁻¹) * (1 + u) ^ (k.toNat + ⌈R⌉₊ + 2) * Real.exp (-2 * Real.pi * u) := by gcongr
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have hny : 0 < -y := neg_pos.mpr hy_neg
    have hxi_neg : ‖xiContinued k s y t‖ = ‖xiContinued k s (-y) (-t)‖ := by
      have h1 : xiContinued k s y t = (-1 : ℂ) ^ k * xiContinued k s (-y) (-t) := by
        simp only [xiContinued, hy, not_lt.mpr hy_neg.le, hny.ne', hny, neg_eq_zero, ht, ↓reduceIte]
      rw [h1, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    rw [hxi_neg]
    simpa [abs_neg, neg_mul_neg] using hpos_y (-y) (-t) hny (neg_ne_zero.mpr ht)
  · exact hpos_y y t hy_pos ht

end Lib.HilbertModularForms
