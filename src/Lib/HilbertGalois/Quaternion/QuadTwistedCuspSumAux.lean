module

public import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
import Lib.HilbertGalois.Quaternion.GL2CuspLattice
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Analytic and coordinate-change helpers for Twisted Shimizu Lemma 5 (`QuadTwistedCuspSumAux`) -/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

private lemma lintegral_inv_one_add_mul_sq_le_QTCSA {b : ℝ} (hb : b ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) ≤ ENNReal.ofReal (Real.pi / |b|) := by
  refine lintegral_Ioc_bound (Measurable.ennreal_ofReal (Measurable.inv (by fun_prop))) fun N ↦ ?_
  rw [show ∫⁻ x in Set.Ioc (-(N : ℝ)) N, ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) = ENNReal.ofReal (∫ x in (-(N : ℝ))..(N : ℝ), (1 + (b * x) ^ 2)⁻¹) by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (ofReal_integral_eq_lintegral_ofReal (((Continuous.inv₀ (by fun_prop) (fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _)))).symm]
  apply ENNReal.ofReal_le_ofReal
  have hsub : ∫ x in (-(N : ℝ))..(N : ℝ), (1 + (b * x) ^ 2)⁻¹ = (∫ u in (b * -(N : ℝ))..(b * (N : ℝ)), (1 + u ^ 2)⁻¹) / b := by
    rw [← intervalIntegral.mul_integral_comp_mul_left b (f := fun u ↦ (1 + u ^ 2)⁻¹)]; field_simp
  rw [hsub, integral_inv_one_add_sq]
  have h1 : Real.arctan (b * (N : ℝ)) - Real.arctan (b * -(N : ℝ)) ≤ Real.pi := by linarith [Real.arctan_lt_pi_div_two (b * (N : ℝ)), Real.neg_pi_div_two_lt_arctan (b * -(N : ℝ))]
  have h2 : -(Real.pi) ≤ Real.arctan (b * (N : ℝ)) - Real.arctan (b * -(N : ℝ)) := by linarith [Real.neg_pi_div_two_lt_arctan (b * (N : ℝ)), Real.arctan_lt_pi_div_two (b * -(N : ℝ))]
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · rw [abs_of_neg hb_neg, ← neg_div_neg_eq _ b]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [abs_of_pos hb_pos]; exact div_le_div_of_nonneg_right h1 (by positivity)

lemma lintegral_rpow_denom_x_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {A c : ℝ} (hA : 0 < A) (hc : c ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((A + c ^ 2 * x ^ 2) ^ (-q)) ≤ ENNReal.ofReal (Real.pi / (|c| * A ^ (q - 1 / 2))) := by
  let b : ℝ := c / Real.sqrt A; have hb : b ≠ 0 := div_ne_zero hc (Real.sqrt_pos.mpr hA).ne'
  have hpt (x : ℝ) : (A + c ^ 2 * x ^ 2) ^ (-q) ≤ A ^ (-q) * (1 + (b * x) ^ 2)⁻¹ := by
    have heq : A + c ^ 2 * x ^ 2 = A * (1 + (b * x) ^ 2) := by simp only [b, div_pow, mul_pow, Real.sq_sqrt hA.le]; field_simp
    rw [heq, Real.mul_rpow hA.le (by positivity), ← Real.rpow_neg_one (1 + (b * x) ^ 2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)) (by positivity)
  calc ∫⁻ x : ℝ, ENNReal.ofReal ((A + c ^ 2 * x ^ 2) ^ (-q))
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (A ^ (-q)) * ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) :=
        lintegral_mono fun x ↦ by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (A ^ (-q)) * ∫⁻ x : ℝ, ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) :=
        lintegral_const_mul _ (Measurable.ennreal_ofReal (Measurable.inv (by fun_prop)))
    _ ≤ ENNReal.ofReal (A ^ (-q)) * ENNReal.ofReal (Real.pi / |b|) := by gcongr; exact lintegral_inv_one_add_mul_sq_le_QTCSA hb
    _ = ENNReal.ofReal (Real.pi / (|c| * A ^ (q - 1 / 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show |b| = |c| / A ^ ((1 : ℝ) / 2) by rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hA), Real.sqrt_eq_rpow],
          div_div_eq_mul_div, mul_div_assoc', div_eq_mul_inv,
          show A ^ (-q) * (Real.pi * A ^ ((1 : ℝ) / 2)) * |c|⁻¹ = Real.pi * |c|⁻¹ * (A ^ (-q) * A ^ ((1 : ℝ) / 2)) by ring,
          ← Real.rpow_add hA, show -q + (1 : ℝ) / 2 = -(q - 1 / 2) by ring, Real.rpow_neg hA.le,
          ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, mul_comm]

lemma quadTwisted_x_inner_le (k : ℕ) (hk : 3 ≤ k)
    {D_w c_w c_bal_w R δ_ρ c_bal₀ L_w sh : ℝ}
    (hD_w : 0 < D_w) (hc_w : c_w ≠ 0) (hc_bal_w : 0 < c_bal_w) (hR : 0 < R)
    (hδ_ρ : 0 < δ_ρ) (hc_bal₀ : 0 < c_bal₀) (hbal_inv : c_bal_w⁻¹ ≤ c_bal₀⁻¹ * R⁻¹) :
    ∫⁻ u : ℝ, ENNReal.ofReal (D_w ^ ((k : ℝ) / 2) *
        ((c_w ^ 2 * Real.exp L_w + 2 * D_w + δ_ρ * c_w ^ 2 * (u + sh) ^ 2) ^ (-(k : ℝ) / 2) +
          (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ *
            (c_w ^ 2 * Real.exp L_w + 2 * D_w + δ_ρ * c_w ^ 2 * (u + sh) ^ 2) ^ (-(((k : ℝ) - 1) / 2)))) ∂volume ≤
      ENNReal.ofReal (Real.pi * max (δ_ρ ^ (-(1 / 2 : ℝ))) (δ_ρ⁻¹ * c_bal₀⁻¹) * |c_w|⁻¹ *
        (D_w ^ ((1 : ℝ) / 2) * (((|c_w| / D_w ^ ((1 : ℝ) / 2)) * Real.exp (L_w / 2)) ^ 2 + 1) ^ (-(((k : ℝ) - 1) / 2)) +
          R⁻¹ * D_w * (((|c_w| / D_w ^ ((1 : ℝ) / 2)) * Real.exp (L_w / 2)) ^ 2 + 1) ^ (-((((k : ℝ) - 1) / 2) - 1 / 2)))) := by
  let p : ℝ := ((k : ℝ) - 1) / 2; let A₀ : ℝ := c_w ^ 2 * Real.exp L_w + 2 * D_w
  let A_u (u : ℝ) : ℝ := A₀ + δ_ρ * c_w ^ 2 * (u + sh) ^ 2
  let C_x' : ℝ := Real.pi * max (δ_ρ ^ (-(1 / 2 : ℝ))) (δ_ρ⁻¹ * c_bal₀⁻¹)
  let X_w : ℝ := (|c_w| / D_w ^ ((1 : ℝ) / 2)) * Real.exp (L_w / 2)
  change ∫⁻ u : ℝ, ENNReal.ofReal (D_w ^ ((k : ℝ) / 2) * (A_u u ^ (-(k : ℝ) / 2) + (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ * A_u u ^ (-p))) ∂volume ≤
    ENNReal.ofReal (C_x' * |c_w|⁻¹ * (D_w ^ ((1 : ℝ) / 2) * (X_w ^ 2 + 1) ^ (-p) + R⁻¹ * D_w * (X_w ^ 2 + 1) ^ (-(p - 1 / 2))))
  have hA₀ : 0 < A₀ := by positivity
  have hcw : 0 < |c_w| := abs_pos.mpr hc_w
  let c_eff : ℝ := δ_ρ ^ ((1 : ℝ) / 2) * c_w
  have hc_eff_sq : δ_ρ * c_w ^ 2 = c_eff ^ 2 := by dsimp [c_eff]; rw [mul_pow, ← Real.rpow_natCast (δ_ρ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hδ_ρ.le]; norm_num
  have hc_eff_ne : c_eff ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hδ_ρ _).ne' hc_w
  have hc_eff_abs : |c_eff| = δ_ρ ^ ((1 : ℝ) / 2) * |c_w| := by dsimp [c_eff]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ_ρ _)]
  have hshift := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) sh).lintegral_comp_emb (MeasurableEquiv.addRight sh).measurableEmbedding
    (fun u : ℝ ↦ ENNReal.ofReal (D_w ^ ((k : ℝ) / 2)) * ENNReal.ofReal ((A₀ + c_eff ^ 2 * u ^ 2) ^ (-(k : ℝ) / 2)) +
      ENNReal.ofReal (D_w ^ ((k : ℝ) / 2) * (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹) * ENNReal.ofReal ((A₀ + c_eff ^ 2 * u ^ 2) ^ (-p)))
  have hcongr : (∫⁻ u : ℝ, ENNReal.ofReal (D_w ^ ((k : ℝ) / 2) * (A_u u ^ (-(k : ℝ) / 2) + (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ * A_u u ^ (-p))) ∂volume) =
      ∫⁻ u : ℝ, (ENNReal.ofReal (D_w ^ ((k : ℝ) / 2)) * ENNReal.ofReal ((A₀ + c_eff ^ 2 * (u + sh) ^ 2) ^ (-(k : ℝ) / 2)) +
        ENNReal.ofReal (D_w ^ ((k : ℝ) / 2) * (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹) * ENNReal.ofReal ((A₀ + c_eff ^ 2 * (u + sh) ^ 2) ^ (-p))) ∂volume :=
    lintegral_congr fun u ↦ by dsimp [A_u]; rw [hc_eff_sq, mul_add, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ← mul_assoc (D_w ^ ((k : ℝ) / 2)), ENNReal.ofReal_mul (by positivity)]
  rw [hcongr, hshift, lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hI1 := lintegral_rpow_denom_x_le_of_one_le (q := (k : ℝ) / 2) (by linarith) hA₀ hc_eff_ne
  simp only [← neg_div] at hI1
  have hI2 := lintegral_rpow_denom_x_le_of_one_le (q := p) (by dsimp [p]; linarith) hA₀ hc_eff_ne
  refine (add_le_add (mul_le_mul_of_nonneg_left hI1 bot_le) (mul_le_mul_of_nonneg_left hI2 bot_le)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA₀_ge : D_w * (X_w ^ 2 + 1) ≤ A₀ := by
    have hsqD : (D_w ^ ((1 : ℝ) / 2)) ^ 2 = D_w := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_w.le]; norm_num
    have hexp2 : (Real.exp (L_w / 2)) ^ 2 = Real.exp L_w := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hEq : A₀ = D_w * (X_w ^ 2 + 2) := by
      dsimp [A₀, X_w]; rw [mul_pow, div_pow, hsqD, sq_abs, hexp2]; field_simp [hD_w.ne']
    rw [hEq]; linarith
  have hA_rpow1 : D_w ^ p * (X_w ^ 2 + 1) ^ p ≤ A₀ ^ ((k : ℝ) / 2 - 1 / 2) := by
    rw [show (k : ℝ) / 2 - 1 / 2 = p by dsimp [p]; ring, ← Real.mul_rpow hD_w.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hA₀_ge (by dsimp [p]; linarith)
  have hA_rpow2 : D_w ^ (p - 1 / 2) * (X_w ^ 2 + 1) ^ (p - 1 / 2) ≤ A₀ ^ (p - 1 / 2) := by
    rw [← Real.mul_rpow hD_w.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hA₀_ge (by dsimp [p]; linarith)
  have ht1 : D_w ^ ((k : ℝ) / 2) * (Real.pi / (|c_eff| * A₀ ^ ((k : ℝ) / 2 - 1 / 2))) ≤
      C_x' * |c_w|⁻¹ * (D_w ^ ((1 : ℝ) / 2) * (X_w ^ 2 + 1) ^ (-p)) := by
    have hsub : D_w ^ ((k : ℝ) / 2) / D_w ^ p = D_w ^ ((1 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hD_w.le, ← Real.rpow_add hD_w]; congr 1; dsimp [p]; ring
    have h1 : Real.pi / (|c_eff| * A₀ ^ ((k : ℝ) / 2 - 1 / 2)) ≤
        Real.pi * δ_ρ ^ (-(1 / 2 : ℝ)) * |c_w|⁻¹ * (D_w ^ p)⁻¹ * (X_w ^ 2 + 1) ^ (-p) := by
      rw [hc_eff_abs, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      refine (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left hA_rpow1 (by positivity))).trans_eq ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    calc D_w ^ ((k : ℝ) / 2) * (Real.pi / (|c_eff| * A₀ ^ ((k : ℝ) / 2 - 1 / 2)))
        ≤ D_w ^ ((k : ℝ) / 2) * (Real.pi * δ_ρ ^ (-(1 / 2 : ℝ)) * |c_w|⁻¹ * (D_w ^ p)⁻¹ * (X_w ^ 2 + 1) ^ (-p)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi * δ_ρ ^ (-(1 / 2 : ℝ)) * |c_w|⁻¹ * (D_w ^ ((k : ℝ) / 2) / D_w ^ p * (X_w ^ 2 + 1) ^ (-p)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ C_x' * |c_w|⁻¹ * (D_w ^ ((1 : ℝ) / 2) * (X_w ^ 2 + 1) ^ (-p)) := by
          rw [hsub]; dsimp [C_x']; gcongr; exact le_max_left _ _
  have ht2 : D_w ^ ((k : ℝ) / 2) * (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ * (Real.pi / (|c_eff| * A₀ ^ (p - 1 / 2))) ≤
      C_x' * |c_w|⁻¹ * (R⁻¹ * D_w * (X_w ^ 2 + 1) ^ (-(p - 1 / 2))) := by
    have hsub : D_w ^ ((k : ℝ) / 2) / D_w ^ (p - 1 / 2) = D_w := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hD_w.le, ← Real.rpow_add hD_w,
        show (k : ℝ) / 2 + -(p - 1 / 2) = 1 by dsimp [p]; ring, Real.rpow_one]
    have hδ_inv : (δ_ρ ^ ((1 : ℝ) / 2))⁻¹ * (δ_ρ ^ ((1 : ℝ) / 2))⁻¹ = δ_ρ⁻¹ := by
      rw [← mul_inv, ← Real.rpow_add hδ_ρ]; norm_num
    have hbal' : (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ ≤ (δ_ρ ^ ((1 : ℝ) / 2))⁻¹ * (c_bal₀⁻¹ * R⁻¹) := by
      rw [mul_inv]; gcongr
    have hpi : Real.pi / (|c_eff| * A₀ ^ (p - 1 / 2)) ≤
        Real.pi / ((δ_ρ ^ ((1 : ℝ) / 2) * |c_w|) * (D_w ^ (p - 1 / 2) * (X_w ^ 2 + 1) ^ (p - 1 / 2))) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by rw [hc_eff_abs]; exact mul_le_mul_of_nonneg_left hA_rpow2 (by positivity))
    have h1 : (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ * (Real.pi / (|c_eff| * A₀ ^ (p - 1 / 2))) ≤
        Real.pi * (δ_ρ⁻¹ * c_bal₀⁻¹) * |c_w|⁻¹ * R⁻¹ * (D_w ^ (p - 1 / 2))⁻¹ * (X_w ^ 2 + 1) ^ (-(p - 1 / 2)) := by
      refine (mul_le_mul hbal' hpi (by positivity) (by positivity)).trans_eq ?_
      simp only [div_eq_mul_inv, mul_inv]; rw [Real.rpow_neg (by positivity)]
      calc (δ_ρ ^ ((1 : ℝ) / 2))⁻¹ * (c_bal₀⁻¹ * R⁻¹) * _ =
            Real.pi * (((δ_ρ ^ ((1 : ℝ) / 2))⁻¹ * (δ_ρ ^ ((1 : ℝ) / 2))⁻¹) * c_bal₀⁻¹) * |c_w|⁻¹ * R⁻¹ *
              (D_w ^ (p - 1 / 2))⁻¹ * ((X_w ^ 2 + 1) ^ (p - 1 / 2))⁻¹ := by ring_nf
        _ = _ := by rw [hδ_inv, show (1 : ℝ) * 2⁻¹ = 1 / 2 by norm_num]
    calc D_w ^ ((k : ℝ) / 2) * (δ_ρ ^ ((1 : ℝ) / 2) * c_bal_w)⁻¹ * (Real.pi / (|c_eff| * A₀ ^ (p - 1 / 2)))
        ≤ D_w ^ ((k : ℝ) / 2) * (Real.pi * (δ_ρ⁻¹ * c_bal₀⁻¹) * |c_w|⁻¹ * R⁻¹ *
            (D_w ^ (p - 1 / 2))⁻¹ * (X_w ^ 2 + 1) ^ (-(p - 1 / 2))) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi * (δ_ρ⁻¹ * c_bal₀⁻¹) * |c_w|⁻¹ * (R⁻¹ * (D_w ^ ((k : ℝ) / 2) / D_w ^ (p - 1 / 2)) * (X_w ^ 2 + 1) ^ (-(p - 1 / 2))) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ C_x' * |c_w|⁻¹ * (R⁻¹ * D_w * (X_w ^ 2 + 1) ^ (-(p - 1 / 2))) := by rw [hsub]; dsimp [C_x']; gcongr; exact le_max_right _ _
  exact (add_le_add ht1 ht2).trans_eq (by ring)

def qtcA₀ {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (σ_inf : InfinitePlace K → InfinitePlace K) (c_val D : K) (l : InfinitePlace K → ℝ) (w : InfinitePlace K) : ℝ :=
  (realEmb w c_val) ^ 2 * Real.exp (l w + l (σ_inf w)) + 2 * realEmb w D

def qtcA {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (σ_inf : InfinitePlace K → InfinitePlace K) (c_val d₀_val D : K) (δ_ρ : ℝ) (l : InfinitePlace K → ℝ) (w : InfinitePlace K) (u : ℝ) : ℝ :=
  qtcA₀ σ_inf c_val D l w + δ_ρ * (realEmb w c_val) ^ 2 * (u + realEmb w d₀_val / realEmb w c_val) ^ 2

def qtcB {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (σ_inf : InfinitePlace K → InfinitePlace K) (c_val d₀_val D c_bal : K) (δ_ρ : ℝ) (l : InfinitePlace K → ℝ) (w : InfinitePlace K) (u : ℝ) : ℝ :=
  Real.sqrt (qtcA σ_inf c_val d₀_val D δ_ρ l w u / (δ_ρ * (realEmb w c_bal) ^ 2))

private lemma qtc_pointwise_m_sum_le {F₀ : Type*} [Field F₀] [NumberField F₀] [NumberField.IsTotallyReal F₀]
    (σ_inf : InfinitePlace F₀ → InfinitePlace F₀) (k : ℕ) {C_arch C_lat δ_ρ : ℝ}
    (hC_arch : 0 < C_arch) (hC_lat0 : 0 < C_lat) (hδ_ρ : 0 < δ_ρ)
    (b : Module.Basis (InfinitePlace F₀) ℝ (InfinitePlace F₀ → ℝ)) (toZ : 𝓞 F₀ → InfinitePlace F₀ → ℤ) (htoZ_inj : Function.Injective toZ)
    (hC_lat : ∀ (B : InfinitePlace F₀ → ℝ), (∀ w, 0 < B w) → ∀ α : InfinitePlace F₀ → ℝ,
      ∑' m : InfinitePlace F₀ → ℤ, ENNReal.ofReal (∏ w, (B w ^ 2 + (α w + (∑ i, (m i : ℝ) • b i) w) ^ 2) ^ (-((k : ℝ) / 2))) ≤
        ENNReal.ofReal (C_lat * ∏ w, (B w ^ (-2 * ((k : ℝ) / 2)) + B w ^ (-(2 * ((k : ℝ) / 2) - 1)))))
    {D c_val c_bal_val a₀_val d₀_val : F₀} (hD_emb : ∀ w, 0 < realEmb w D) (hc_bal_emb : ∀ w, realEmb w c_bal_val ≠ 0)
    (l x : InfinitePlace F₀ → ℝ) :
    (∑' m : 𝓞 F₀, ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch *
      ∏ w, (realEmb w D) ^ ((k : ℝ) / 2) * (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2) *
        (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 +
          (-(realEmb w c_val / realEmb w c_bal_val) * (x (σ_inf w) - realEmb w a₀_val / realEmb w c_val) +
            (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ^ (-(k : ℝ) / 2))) ≤
    ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch * C_lat) *
      ∏ w : InfinitePlace F₀, ENNReal.ofReal ((realEmb w D) ^ ((k : ℝ) / 2) *
        (qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-(k : ℝ) / 2) +
          (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-(((k : ℝ) - 1) / 2)))) := by
  let p : ℝ := ((k : ℝ) - 1) / 2
  have hA₀ (w : InfinitePlace F₀) : 0 < qtcA₀ σ_inf c_val D l w := by have := hD_emb w; dsimp [qtcA₀]; positivity
  have hB (w : InfinitePlace F₀) (u : ℝ) : 0 < qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w u := by have := hA₀ w; have := hc_bal_emb w; exact Real.sqrt_pos.mpr (by dsimp [qtcB, qtcA]; positivity)
  let pre := Real.exp (-∑ w, l w) * C_arch * ∏ w, (realEmb w D) ^ ((k : ℝ) / 2) * (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2)
  have hpre_nn : 0 ≤ pre := mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦ mul_nonneg (Real.rpow_nonneg (hD_emb w).le _) (by positivity))
  let αx (w : InfinitePlace F₀) : ℝ := -(realEmb w c_val / realEmb w c_bal_val) * (x (σ_inf w) - realEmb w a₀_val / realEmb w c_val)
  have hsplit (m : 𝓞 F₀) : ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch *
        ∏ w, (realEmb w D) ^ ((k : ℝ) / 2) * (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2) *
          (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 +
            (-(realEmb w c_val / realEmb w c_bal_val) * (x (σ_inf w) - realEmb w a₀_val / realEmb w c_val) +
              (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ^ (-(k : ℝ) / 2)) =
      ENNReal.ofReal pre * ENNReal.ofReal (∏ w, (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 + (αx w + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ^ (-((k : ℝ) / 2))) := by
    rw [← ENNReal.ofReal_mul hpre_nn]; congr 1; dsimp only [pre, αx]; simp only [Finset.prod_mul_distrib, neg_div]; rw [← mul_assoc (Real.exp (-∑ w, l w) * C_arch)]
  simp_rw [hsplit, ENNReal.tsum_mul_left]
  have hlat := (tsum_comp_le_tsum_of_injective htoZ_inj _).trans (hC_lat (fun w ↦ qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w)) (fun w ↦ hB w (x w)) αx)
  refine (mul_le_mul_of_nonneg_left hlat bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hpre_nn, ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg (Real.rpow_nonneg (hD_emb w).le _) (by have := hA₀ w; dsimp [qtcA]; positivity)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hfac (w : InfinitePlace F₀) :
      (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2) * (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-2 * ((k : ℝ) / 2)) +
          qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-(2 * ((k : ℝ) / 2) - 1))) =
      qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-(k : ℝ) / 2) + (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-p) := by
    let d_w := δ_ρ * (realEmb w c_bal_val) ^ 2; have hd_w : 0 < d_w := by have := hc_bal_emb w; positivity
    have hB_sq : qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 = qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) / d_w := by have := hA₀ w; dsimp [qtcB, d_w]; exact Real.sq_sqrt (by dsimp [qtcA]; positivity)
    have hA_pos' : 0 < qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) := by have := hA₀ w; dsimp [qtcA]; positivity
    have hB_rpow (r : ℝ) : qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-2 * r) = d_w ^ r * qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-r) := by
      rw [show qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-2 * r) = (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2) ^ (-r) by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hB w (x w)).le]; congr 1; ring,
        hB_sq, Real.div_rpow hA_pos'.le hd_w.le, div_eq_mul_inv, ← Real.rpow_neg hd_w.le, neg_neg, mul_comm]
    have hd_sqrt : d_w ^ (-(1 : ℝ) / 2) = (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ := by
      dsimp [d_w]; rw [Real.mul_rpow hδ_ρ.le (sq_nonneg _), ← sq_abs (realEmb w c_bal_val), ← Real.rpow_natCast |realEmb w c_bal_val| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by ring, Real.rpow_neg_one, neg_div, Real.rpow_neg hδ_ρ.le, ← mul_inv]
    rw [hB_rpow ((k : ℝ) / 2), show -(2 * ((k : ℝ) / 2) - 1) = -2 * p by dsimp [p]; ring, hB_rpow p,
      mul_add, ← mul_assoc, ← Real.rpow_add hd_w, neg_div, neg_add_cancel, Real.rpow_zero, one_mul, ← mul_assoc, ← Real.rpow_add hd_w, show -((k : ℝ) / 2) + p = -(1 : ℝ) / 2 by dsimp [p]; ring, hd_sqrt]
  calc pre * (C_lat * ∏ w, (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-2 * ((k : ℝ) / 2)) + qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-(2 * ((k : ℝ) / 2) - 1))))
      = (Real.exp (-∑ w, l w) * C_arch * C_lat) * ∏ w, (realEmb w D ^ ((k : ℝ) / 2) * ((δ_ρ * realEmb w c_bal_val ^ 2) ^ (-(k : ℝ) / 2) *
          (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-2 * ((k : ℝ) / 2)) + qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ (-(2 * ((k : ℝ) / 2) - 1))))) := by
          dsimp [pre]; simp only [Finset.prod_mul_distrib]
          have hr (a b c d e f : ℝ) : (a * b * (c * d)) * (e * f) = (a * b * e) * (c * (d * f)) := by ring
          exact hr _ _ _ _ _ _
    _ = _ := by simp_rw [hfac]; rfl

lemma qtc_m_sum_at_l_le {F₀ : Type*} [Field F₀] [NumberField F₀] [NumberField.IsTotallyReal F₀]
    (σ_inf : InfinitePlace F₀ → InfinitePlace F₀) (k : ℕ) (hk : 3 ≤ k)
    {C_arch C_lat δ_ρ c_bal₀ : ℝ} (hC_arch : 0 < C_arch) (hC_lat0 : 0 < C_lat)
    (hδ_ρ : 0 < δ_ρ) (hc_bal₀ : 0 < c_bal₀)
    (b : Module.Basis (InfinitePlace F₀) ℝ (InfinitePlace F₀ → ℝ)) (toZ : 𝓞 F₀ → InfinitePlace F₀ → ℤ)
    (htoZ_inj : Function.Injective toZ)
    (hC_lat : ∀ (B : InfinitePlace F₀ → ℝ), (∀ w, 0 < B w) → ∀ α : InfinitePlace F₀ → ℝ,
      ∑' m : InfinitePlace F₀ → ℤ, ENNReal.ofReal (∏ w, (B w ^ 2 + (α w + (∑ i, (m i : ℝ) • b i) w) ^ 2) ^ (-((k : ℝ) / 2))) ≤
        ENNReal.ofReal (C_lat * ∏ w, (B w ^ (-2 * ((k : ℝ) / 2)) + B w ^ (-(2 * ((k : ℝ) / 2) - 1)))))
    {D c_val c_bal_val a₀_val d₀_val : F₀} {p R C_x' : ℝ}
    (hp_eq : p = ((k : ℝ) - 1) / 2)
    (hR_eq : R = |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F₀) : ℝ)))
    (hC_x'_eq : C_x' = Real.pi * max (δ_ρ ^ (-(1 / 2 : ℝ))) (δ_ρ⁻¹ * c_bal₀⁻¹))
    (hc0 : c_val ≠ 0) (hD_emb : ∀ w, 0 < realEmb w D) (hc_bal_emb : ∀ w, realEmb w c_bal_val ≠ 0)
    (hc_bal_inv : ∀ w, |realEmb w c_bal_val|⁻¹ ≤ c_bal₀⁻¹ * (|(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F₀) : ℝ)))⁻¹)
    (l : InfinitePlace F₀ → ℝ) :
    (∑' m : 𝓞 F₀, ∫⁻ x : InfinitePlace F₀ → ℝ,
      ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch *
        ∏ w, (realEmb w D) ^ ((k : ℝ) / 2) * (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2) *
          (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 +
            (-(realEmb w c_val / realEmb w c_bal_val) * (x (σ_inf w) - realEmb w a₀_val / realEmb w c_val) +
              (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ^ (-(k : ℝ) / 2)) ∂volume) ≤
    ENNReal.ofReal (C_arch * C_lat * C_x' ^ Fintype.card (InfinitePlace F₀) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
      ENNReal.ofReal (Real.exp (-∑ w, l w) * ∏ w : InfinitePlace F₀,
        ((realEmb w D) ^ ((1 : ℝ) / 2) * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) *
          Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-p) + R⁻¹ * realEmb w D *
          (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) *
            Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-(p - 1 / 2)))) := by
  have hc_emb (w : InfinitePlace F₀) : realEmb w c_val ≠ 0 := (map_ne_zero (realEmb w)).mpr hc0
  have hc_prod : ∏ w : InfinitePlace F₀, |realEmb w c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  have hc_norm_pos : 0 < |(Algebra.norm ℚ c_val : ℝ)| := by rw [← hc_prod]; exact Finset.prod_pos fun w _ ↦ abs_pos.mpr (hc_emb w)
  have hR_pos : 0 < R := by rw [hR_eq]; exact Real.rpow_pos_of_pos hc_norm_pos _
  have hC_x'0 : 0 < C_x' := by rw [hC_x'_eq]; exact mul_pos Real.pi_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos hδ_ρ _))
  have hCountO : Countable (𝓞 F₀) := Function.Injective.countable ((Module.Free.chooseBasis ℚ F₀).equivFun.injective.comp Subtype.coe_injective)
  have hmeas_m (m : 𝓞 F₀) : AEMeasurable (fun x : InfinitePlace F₀ → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch *
      ∏ w, (realEmb w D) ^ ((k : ℝ) / 2) * (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2) *
        (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 + (-(realEmb w c_val / realEmb w c_bal_val) * (x (σ_inf w) - realEmb w a₀_val / realEmb w c_val) + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ^ (-(k : ℝ) / 2))) volume := by
    have _ (w : InfinitePlace F₀) : Measurable fun x : InfinitePlace F₀ → ℝ ↦ qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) := by dsimp [qtcB, qtcA, qtcA₀]; fun_prop
    exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  rw [← lintegral_tsum hmeas_m]
  have hm_w (w : InfinitePlace F₀) : Measurable fun u : ℝ ↦ ENNReal.ofReal ((realEmb w D) ^ ((k : ℝ) / 2) *
      (qtcA σ_inf c_val d₀_val D δ_ρ l w u ^ (-(k : ℝ) / 2) + (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w u ^ (-p))) := by dsimp [qtcA, qtcA₀]; fun_prop
  have hinner (w : InfinitePlace F₀) :
      (∫⁻ u : ℝ, ENNReal.ofReal ((realEmb w D) ^ ((k : ℝ) / 2) * (qtcA σ_inf c_val d₀_val D δ_ρ l w u ^ (-(k : ℝ) / 2) +
        (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w u ^ (-p)))) ≤
      ENNReal.ofReal (C_x' * |realEmb w c_val|⁻¹ * ((realEmb w D) ^ ((1 : ℝ) / 2) *
        (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-p) + R⁻¹ * realEmb w D *
          (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-(p - 1 / 2)))) := by
    rw [hp_eq, hR_eq, hC_x'_eq]; dsimp only [qtcA, qtcA₀]
    exact quadTwisted_x_inner_le k hk (L_w := l w + l (σ_inf w)) (sh := realEmb w d₀_val / realEmb w c_val)
      (hD_emb w) (hc_emb w) (abs_pos.mpr (hc_bal_emb w)) (Real.rpow_pos_of_pos hc_norm_pos _) hδ_ρ hc_bal₀ (hc_bal_inv w)
  calc ∫⁻ x, ∑' m : 𝓞 F₀, _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch * C_lat) *
        ∏ w, ENNReal.ofReal ((realEmb w D) ^ ((k : ℝ) / 2) * (qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-(k : ℝ) / 2) +
          (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-p))) ∂volume :=
        lintegral_mono fun x ↦ by simpa only [hp_eq] using qtc_pointwise_m_sum_le σ_inf k hC_arch hC_lat0 hδ_ρ b toZ htoZ_inj hC_lat hD_emb hc_bal_emb l x
    _ = ENNReal.ofReal (Real.exp (-∑ w, l w) * C_arch * C_lat) *
        ∏ w, ∫⁻ u : ℝ, ENNReal.ofReal ((realEmb w D) ^ ((k : ℝ) / 2) * (qtcA σ_inf c_val d₀_val D δ_ρ l w u ^ (-(k : ℝ) / 2) +
          (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w u ^ (-p))) ∂volume := by
      have hm_prod : Measurable fun x : InfinitePlace F₀ → ℝ ↦ ∏ w, ENNReal.ofReal ((realEmb w D) ^ ((k : ℝ) / 2) *
          (qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-(k : ℝ) / 2) + (δ_ρ ^ ((1 : ℝ) / 2) * |realEmb w c_bal_val|)⁻¹ * qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) ^ (-p))) :=
        Finset.measurable_prod Finset.univ fun w _ ↦ (hm_w w).comp (measurable_pi_apply w)
      rw [lintegral_const_mul _ hm_prod, lintegral_pi_prod _ hm_w]
    _ ≤ ENNReal.ofReal (C_arch * C_lat * C_x' ^ Fintype.card (InfinitePlace F₀) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
        ENNReal.ofReal (Real.exp (-∑ w, l w) * ∏ w : InfinitePlace F₀,
          ((realEmb w D) ^ ((1 : ℝ) / 2) * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-p) +
            R⁻¹ * realEmb w D * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-(p - 1 / 2)))) := by
      refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun w _ ↦ hinner w) bot_le).trans_eq ?_
      let Pw (w : InfinitePlace F₀) : ℝ := (realEmb w D) ^ ((1 : ℝ) / 2) * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-p) +
        R⁻¹ * realEmb w D * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-(p - 1 / 2))
      have hPw_nn (w : InfinitePlace F₀) : 0 ≤ Pw w := add_nonneg (by have := hD_emb w; positivity) (by have := hD_emb w; positivity)
      rw [show (∏ w : InfinitePlace F₀, ENNReal.ofReal (C_x' * |realEmb w c_val|⁻¹ * _)) = ∏ w : InfinitePlace F₀, ENNReal.ofReal (C_x' * |realEmb w c_val|⁻¹ * Pw w) from rfl,
        ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg (mul_nonneg hC_x'0.le (inv_nonneg.mpr (abs_nonneg _))) (hPw_nn w)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hprod_split : (∏ w : InfinitePlace F₀, C_x' * |realEmb w c_val|⁻¹ * Pw w) = C_x' ^ Fintype.card (InfinitePlace F₀) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * ∏ w : InfinitePlace F₀, Pw w := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_inv_distrib, hc_prod, Real.rpow_neg_one]
      have hmul (a b c d e f : ℝ) : (a * b * c) * (d * e * f) = (b * c * d * e) * (a * f) := by ring
      rw [hprod_split, hmul]

def pairShear1D : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2 / 2, p.1 + p.2 / 2)
  invFun q := ((q.1 + q.2) / 2, q.2 - q.1)
  left_inv p := Prod.ext (by dsimp; ring) (by dsimp; ring)
  right_inv q := Prod.ext (by dsimp; ring) (by dsimp; ring)
  measurable_toFun := (measurable_fst.sub (measurable_snd.div_const _)).prodMk (measurable_fst.add (measurable_snd.div_const _))
  measurable_invFun := ((measurable_fst.add measurable_snd).div_const _).prodMk (measurable_snd.sub measurable_fst)

lemma measurePreserving_pairShear1D : MeasurePreserving pairShear1D (volume : Measure (ℝ × ℝ)) volume := by
  let e₁ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.1 + p.2), invFun := fun q ↦ (q.1, q.2 - q.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  let e₂ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 - p.2 / 2, p.2), invFun := fun q ↦ (q.1 + q.2 / 2, q.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl, right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl
      measurable_toFun := (measurable_fst.sub (measurable_snd.div_const _)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add (measurable_snd.div_const _)).prodMk measurable_snd }
  have hmp₁ : MeasurePreserving e₁ (volume.prod volume) (volume.prod volume) :=
    ⟨e₁.measurable, Measure.ext fun S hS ↦ by
      rw [Measure.map_apply e₁.measurable hS, Measure.prod_apply (e₁.measurable hS), Measure.prod_apply hS]
      exact lintegral_congr fun u ↦ by rw [show (Prod.mk u ⁻¹' (e₁ ⁻¹' S)) = (u + ·) ⁻¹' (Prod.mk u ⁻¹' S) from rfl, ← Measure.map_apply (measurable_const_add u) (measurable_prodMk_left hS), (measurePreserving_add_left volume u).map_eq]⟩
  have hmp₂ : MeasurePreserving e₂ (volume.prod volume) (volume.prod volume) :=
    ⟨e₂.measurable, Measure.ext fun S hS ↦ by
      rw [Measure.map_apply e₂.measurable hS, Measure.prod_apply_symm (e₂.measurable hS), Measure.prod_apply_symm hS]
      exact lintegral_congr fun y ↦ by rw [show ((·, y) ⁻¹' (e₂ ⁻¹' S)) = (· - y / 2) ⁻¹' ((·, y) ⁻¹' S) from rfl, ← Measure.map_apply (measurable_sub_const (y / 2)) (measurable_prodMk_right hS), (measurePreserving_sub_right volume (y / 2)).map_eq]⟩
  have hcomp : (pairShear1D : ℝ × ℝ → ℝ × ℝ) = e₁ ∘ e₂ := funext fun ⟨s, y⟩ ↦ Prod.ext rfl (by dsimp [pairShear1D, e₁, e₂]; ring)
  rw [Measure.volume_eq_prod]; exact ⟨pairShear1D.measurable, by rw [hcomp]; exact (hmp₁.comp hmp₂).map_eq⟩

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

lemma continuous_quadTwistedArch (k : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Continuous fun z ↦ quadTwistedArch F k γ z := by
  simp only [quadTwistedArch, bergmanKernel, automorphyFactor, bergmanFactor1D, prodIm, quadSigmaHalfSpace, HilbertModularForms.smul_apply]
  have _ (w : InfinitePlace (quadExtField F d)) : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      (((z (quadSigmaInfPlace F d w) : ℂ) - conj ((toGLReal w γ • z w : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ (((UpperHalfPlane.continuous_coe.comp (continuous_apply (quadSigmaInfPlace F d w))).sub
      (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul (toGLReal w γ)).comp (continuous_apply w))))).div_const _) _
      fun z ↦ Or.inl (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have _ (w : InfinitePlace (quadExtField F d)) : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp (continuous_apply w))).add continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have _ : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ ((∏ w, (z w).im : ℝ) : ℂ) ^ k := by
    simp_rw [Complex.ofReal_prod]; have _ (w : InfinitePlace (quadExtField F d)) : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ ((z w).im : ℂ) := Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp (continuous_apply w)); fun_prop
  fun_prop

variable [NumberField.IsTotallyReal F]
def pairSRToInfPlace (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ≃ᵐ (InfinitePlace (quadExtField F d) → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)).symm.trans ((MeasurableEquiv.piCongrRight fun _ ↦ pairShear1D).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ : InfinitePlace F ⊕ InfinitePlace F ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace (quadExtField F d) ↦ ℝ) (quadPlacePairEquiv F h2 hσ)))))

lemma measurePreserving_pairSRToInfPlace (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    MeasurePreserving (pairSRToInfPlace F h2 hσ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)).symm.trans ((volume_preserving_pi fun _ ↦ measurePreserving_pairShear1D).trans
    ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)).trans ((volume_measurePreserving_sumPiEquivProdPi_symm _).trans
      (volume_measurePreserving_piCongrLeft _ (quadPlacePairEquiv F h2 hσ))))))

lemma pairSRToInfPlace_section (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (s y : InfinitePlace F → ℝ) (τ : InfinitePlace F) : pairSRToInfPlace F h2 hσ (s, y) (quadPlaceSection F d τ) = s τ - y τ / 2 :=
  (quadPlacePairEquiv_inl F h2 hσ τ) ▸ MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (quadPlacePairEquiv F h2 hσ) _ (Sum.inl τ)

lemma pairSRToInfPlace_sigma_section (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (s y : InfinitePlace F → ℝ) (τ : InfinitePlace F) : pairSRToInfPlace F h2 hσ (s, y) (quadSigmaInfPlace F d (quadPlaceSection F d τ)) = s τ + y τ / 2 :=
  (quadPlacePairEquiv_inr F h2 hσ τ) ▸ MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (quadPlacePairEquiv F h2 hσ) _ (Sum.inr τ)

end Lib.HilbertGalois
