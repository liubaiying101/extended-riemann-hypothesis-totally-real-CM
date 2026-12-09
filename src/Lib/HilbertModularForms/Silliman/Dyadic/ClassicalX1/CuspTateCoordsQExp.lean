module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspAnalyticQExp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateSeriesO
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspLaurentMatch
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateCurveQExp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open Complex Filter Topology PowerSeries

section Helpers

lemma taylorSeriesAtZero_congr_nhds {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) :
    taylorSeriesAtZero f = taylorSeriesAtZero g := by
  ext n
  simp only [taylorSeriesAtZero, PowerSeries.coeff_mk]
  exact congrArg (fun x ↦ ((n.factorial : ℂ)⁻¹) * x)
    (Filter.EventuallyEq.iteratedDeriv_eq n hfg)

lemma taylorSeriesAtZero_id_pow (k : ℕ) :
    taylorSeriesAtZero (fun w : ℂ ↦ w ^ k) = PowerSeries.X ^ k := by
  have h := taylorSeriesAtZero_pow (n := k) analyticAt_id
  rw [show (fun w : ℂ ↦ w ^ k) = fun w ↦ id w ^ k from rfl, h,
    show (id : ℂ → ℂ) = fun w ↦ w from rfl, taylorSeriesAtZero_id]

lemma taylorSeriesAtZero_inv_unit {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0)
    (u : (PowerSeries ℂ)ˣ) (hu : (u : PowerSeries ℂ) = taylorSeriesAtZero f) :
    taylorSeriesAtZero (fun w ↦ (f w)⁻¹) = (u⁻¹ : (PowerSeries ℂ)ˣ) := by
  have hf_inv : AnalyticAt ℂ (fun w ↦ (f w)⁻¹) 0 := hf.inv hf0
  have hmul : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 0] (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hf0] with w hw
    exact mul_inv_cancel₀ hw
  have h1 : taylorSeriesAtZero f * taylorSeriesAtZero (fun w ↦ (f w)⁻¹) = 1 := by
    rw [← taylorSeriesAtZero_mul hf hf_inv]
    change taylorSeriesAtZero (fun w ↦ f w * (f w)⁻¹) = 1
    rw [taylorSeriesAtZero_congr_nhds hmul, taylorSeriesAtZero_const, map_one]
  rw [← hu] at h1
  calc taylorSeriesAtZero (fun w ↦ (f w)⁻¹)
      = ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((u : PowerSeries ℂ) * taylorSeriesAtZero (fun w ↦ (f w)⁻¹)) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by rw [h1, mul_one]

lemma map_unit_inv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a : R} (ha : IsUnit a) :
    f ((ha.unit⁻¹ : Rˣ) : R) = (((ha.map f).unit⁻¹ : Sˣ) : S) := by
  have h1 : f a * f ((ha.unit⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul]; simp
  calc f ((ha.unit⁻¹ : Rˣ) : R)
      = (((ha.map f).unit⁻¹ : Sˣ) : S) * ((ha.map f).unit * f ((ha.unit⁻¹ : Rˣ) : R)) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = _ := by rw [IsUnit.unit_spec, h1, mul_one]

lemma map_mkOneSidedSum {O R : Type} [CommRing O] [CommRing R] (f : O →+* R)
    (g : ℕ → PowerSeries O) :
    (mkOneSidedSum g).map f = mkOneSidedSum (fun n ↦ (g n).map f) := by
  ext k
  change f (PowerSeries.coeff k (mkOneSidedSum g)) =
    PowerSeries.coeff k (mkOneSidedSum (fun n ↦ (g n).map f))
  dsimp only [mkOneSidedSum]
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ PowerSeries.coeff_map f k (g n)

lemma one_sub_pow_mul_ne_zero {w ω : ℂ} (hw : ‖w‖ < 1) (hω : ‖ω‖ = 1)
    {k : ℕ} (hk : 0 < k) : 1 - w ^ k * ω ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  have hn : ‖w ^ k * ω‖ = 1 := by rw [← h0, norm_one]
  rw [norm_mul, norm_pow, hω, mul_one] at hn
  exact (pow_lt_one₀ (norm_nonneg w) hw hk.ne').ne hn

lemma one_sub_pow_mul_ne_zero' {w ω : ℂ} (hw : ‖w‖ < 1) (hω : ‖ω‖ = 1)
    {δ : ℕ} (h0 : δ = 0 → ω ≠ 1) : 1 - w ^ δ * ω ≠ 0 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hpos
  · simpa using sub_ne_zero.mpr (h0 rfl).symm
  · exact one_sub_pow_mul_ne_zero hw hω hpos

lemma taylorSeriesAtZero_tsum_bound {F_n : ℕ → ℂ → ℂ} {g : ℕ → PowerSeries ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hAn : AnalyticOnNhd ℂ (fun w ↦ ∑' n : ℕ, F_n n w) (Metric.ball (0 : ℂ) 1))
    (hFn : ∀ n, AnalyticAt ℂ (F_n n) 0 ∧ taylorSeriesAtZero (F_n n) = g n)
    (hnorm : ∀ n (w : ℂ), ‖w‖ < (1 / 2 : ℝ) → ‖F_n n w‖ ≤ C * ‖w‖ ^ (n + 1)) :
    taylorSeriesAtZero (fun w ↦ ∑' n : ℕ, F_n n w) = mkOneSidedSum g := by
  refine taylorSeriesAtZero_tsum_eq_mkOneSidedSum (by norm_num : (0 : ℝ) < 1 / 2) hFn
    (hAn 0 (Metric.mem_ball_self zero_lt_one)) fun M ↦ ?_
  have hgeom : Summable (fun j : ℕ ↦ C * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  refine ⟨∑' j : ℕ, C * (1 / 2 : ℝ) ^ j, fun w hw ↦ ?_⟩
  have hsum_w : Summable (fun n ↦ F_n n w) :=
    Summable.of_norm_bounded (((summable_geometric_of_lt_one (norm_nonneg w)
      (hw.trans (by norm_num))).comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left C)
      (fun n ↦ hnorm n w hw)
  rw [← hsum_w.sum_add_tsum_nat_add M, add_sub_cancel_left]
  have htail : Summable (fun j ↦ ‖F_n (j + M) w‖) :=
    (hsum_w.comp_injective (add_left_injective M)).norm
  calc ‖∑' j : ℕ, F_n (j + M) w‖
      ≤ ∑' j : ℕ, ‖F_n (j + M) w‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' j : ℕ, C * (1 / 2 : ℝ) ^ j * ‖w‖ ^ M := by
        refine htail.tsum_le_tsum (fun j ↦ ?_) (hgeom.mul_right _)
        calc ‖F_n (j + M) w‖ ≤ C * ‖w‖ ^ (j + M + 1) := hnorm (j + M) w hw
          _ ≤ C * ‖w‖ ^ (j + M) := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg w) (hw.trans (by norm_num)).le (by omega)) hC
          _ = C * ‖w‖ ^ j * ‖w‖ ^ M := by rw [pow_add]; ring
          _ ≤ C * (1 / 2 : ℝ) ^ j * ‖w‖ ^ M := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le j) hC)
              (pow_nonneg (norm_nonneg w) M)
    _ = (∑' j : ℕ, C * (1 / 2 : ℝ) ^ j) * ‖w‖ ^ M := tsum_mul_right

end Helpers

section TateCoordsAnalytic

def tateTermXAnalytic (e δ : ℕ) (ω : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  w ^ (e * (n + 1) + δ) * ω / (1 - w ^ (e * (n + 1) + δ) * ω) ^ 2 +
  w ^ (e * (n + 1) - δ) * ω⁻¹ / (1 - w ^ (e * (n + 1) - δ) * ω⁻¹) ^ 2

def tateTermYAnalytic (e δ : ℕ) (ω : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (w ^ (e * (n + 1) + δ) * ω) ^ 2 / (1 - w ^ (e * (n + 1) + δ) * ω) ^ 3 -
  w ^ (e * (n + 1) - δ) * ω⁻¹ / (1 - w ^ (e * (n + 1) - δ) * ω⁻¹) ^ 3

def tateEvalXAnalytic (e δ : ℕ) (ω : ℂ) (w : ℂ) : ℂ :=
  (w ^ δ * ω) / (1 - w ^ δ * ω) ^ 2 + (∑' n : ℕ, tateTermXAnalytic e δ ω n w) -
    2 * TauCeti.divisorSumAt 1 (w ^ e)

def tateEvalYAnalytic (e δ : ℕ) (ω : ℂ) (w : ℂ) : ℂ :=
  (w ^ δ * ω) ^ 2 / (1 - w ^ δ * ω) ^ 3 + (∑' n : ℕ, tateTermYAnalytic e δ ω n w) +
    TauCeti.divisorSumAt 1 (w ^ e)

private lemma norm_tateRatio_le {k p q : ℕ} {w c : ℂ} {ρ : ℝ} (hc : ‖c‖ = 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hw : ‖w‖ ≤ ρ) (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ p * k) :
    ‖(w ^ k * c) ^ p / (1 - w ^ k * c) ^ q‖ ≤ ρ ^ m / (1 - ρ) ^ q := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have ha : ‖w ^ k * c‖ ≤ ρ := by
    rw [norm_mul, norm_pow, hc, mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw k).trans
      ((pow_le_pow_of_le_one hρ0 hρ1.le hk).trans_eq (pow_one ρ))
  have h1a : 1 - ρ ≤ ‖1 - w ^ k * c‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (w ^ k * c); rw [norm_one] at h; linarith
  have hap : ‖(w ^ k * c) ^ p‖ ≤ ρ ^ m := by
    rw [norm_pow, norm_mul, norm_pow, hc, mul_one, ← pow_mul, mul_comm k p]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw _).trans (pow_le_pow_of_le_one hρ0 hρ1.le hm)
  rw [norm_div, norm_pow (1 - _)]
  exact div_le_div₀ (pow_nonneg hρ0 _) hap (pow_pos h1ρ q) (pow_le_pow_left₀ h1ρ.le h1a q)

private lemma tateTermX_norm_le {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖tateTermXAnalytic e δ ω n w‖ ≤ 2 / (1 - ρ) ^ 2 * ρ ^ (n + 1) := by
  have hsub := tate_sub_le (n := n) heδ
  have hm1 : n + 1 ≤ e * (n + 1) + δ := by linarith
  have hm2 : n + 1 ≤ e * (n + 1) - δ := Nat.le_sub_of_add_le (by linarith)
  have h1 := norm_tateRatio_le (k := e * (n + 1) + δ) (p := 1) (q := 2) (m := n + 1) hω hρ0 hρ1 hw
    (by linarith) (by simpa only [one_mul] using hm1)
  have h2 := norm_tateRatio_le (k := e * (n + 1) - δ) (p := 1) (q := 2) (m := n + 1)
    (by rw [norm_inv, hω, inv_one]) hρ0 hρ1 hw (by linarith) (by simpa only [one_mul] using hm2)
  simp only [pow_one] at h1 h2
  calc ‖tateTermXAnalytic e δ ω n w‖ ≤ _ := norm_add_le _ _
    _ ≤ ρ ^ (n + 1) / (1 - ρ) ^ 2 + ρ ^ (n + 1) / (1 - ρ) ^ 2 := add_le_add h1 h2
    _ = 2 / (1 - ρ) ^ 2 * ρ ^ (n + 1) := by ring

private lemma tateTermY_norm_le {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖tateTermYAnalytic e δ ω n w‖ ≤ 2 / (1 - ρ) ^ 3 * ρ ^ (n + 1) := by
  have hsub := tate_sub_le (n := n) heδ
  have hm1 : n + 1 ≤ 2 * (e * (n + 1) + δ) := by linarith
  have hm2 : n + 1 ≤ e * (n + 1) - δ := Nat.le_sub_of_add_le (by linarith)
  have h1 := norm_tateRatio_le (k := e * (n + 1) + δ) (p := 2) (q := 3) (m := n + 1) hω hρ0 hρ1 hw
    (by linarith) hm1
  have h2 := norm_tateRatio_le (k := e * (n + 1) - δ) (p := 1) (q := 3) (m := n + 1)
    (by rw [norm_inv, hω, inv_one]) hρ0 hρ1 hw (by linarith) (by simpa only [one_mul] using hm2)
  simp only [pow_one] at h2
  calc ‖tateTermYAnalytic e δ ω n w‖ ≤ _ := norm_sub_le _ _
    _ ≤ ρ ^ (n + 1) / (1 - ρ) ^ 3 + ρ ^ (n + 1) / (1 - ρ) ^ 3 := add_le_add h1 h2
    _ = 2 / (1 - ρ) ^ 3 * ρ ^ (n + 1) := by ring

lemma tateSumX_analyticOnNhd {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' n : ℕ, tateTermXAnalytic e δ ω n w) (Metric.ball (0 : ℂ) 1) := by
  refine analyticOnNhd_tsum_of_bound (fun n w hw ↦ ?_) fun ρ hρ0 hρ1 ↦
    ⟨fun n ↦ 2 / (1 - ρ) ^ 2 * ρ ^ (n + 1),
      ((summable_geometric_of_lt_one hρ0.le hρ1).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)).mul_left _,
      fun n _ hw ↦ tateTermX_norm_le heδ hω hρ0.le hρ1 n hw.le⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hsub := tate_sub_le (n := n) heδ
  have hω' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  exact (((((analyticAt_id.pow _).mul analyticAt_const).div
      ((analyticAt_const.sub ((analyticAt_id.pow _).mul analyticAt_const)).pow 2)
      (pow_ne_zero 2 (one_sub_pow_mul_ne_zero hw hω (by linarith)))).add
    (((analyticAt_id.pow _).mul analyticAt_const).div
      ((analyticAt_const.sub ((analyticAt_id.pow _).mul analyticAt_const)).pow 2)
      (pow_ne_zero 2 (one_sub_pow_mul_ne_zero hw hω' (Nat.sub_pos_of_lt (by linarith)))))).differentiableAt).differentiableWithinAt

lemma tateSumY_analyticOnNhd {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' n : ℕ, tateTermYAnalytic e δ ω n w) (Metric.ball (0 : ℂ) 1) := by
  refine analyticOnNhd_tsum_of_bound (fun n w hw ↦ ?_) fun ρ hρ0 hρ1 ↦
    ⟨fun n ↦ 2 / (1 - ρ) ^ 3 * ρ ^ (n + 1),
      ((summable_geometric_of_lt_one hρ0.le hρ1).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)).mul_left _,
      fun n _ hw ↦ tateTermY_norm_le heδ hω hρ0.le hρ1 n hw.le⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hsub := tate_sub_le (n := n) heδ
  have hω' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  exact ((((((analyticAt_id.pow _).mul analyticAt_const).pow 2).div
      ((analyticAt_const.sub ((analyticAt_id.pow _).mul analyticAt_const)).pow 3)
      (pow_ne_zero 3 (one_sub_pow_mul_ne_zero hw hω (by linarith)))).sub
    (((analyticAt_id.pow _).mul analyticAt_const).div
      ((analyticAt_const.sub ((analyticAt_id.pow _).mul analyticAt_const)).pow 3)
      (pow_ne_zero 3 (one_sub_pow_mul_ne_zero hw hω' (Nat.sub_pos_of_lt (by linarith)))))).differentiableAt).differentiableWithinAt

lemma tateEvalXAnalytic_analyticOnNhd {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1)
    (h0 : δ = 0 → ω ≠ 1) :
    AnalyticOnNhd ℂ (tateEvalXAnalytic e δ ω) (Metric.ball (0 : ℂ) 1) := by
  have hlead : AnalyticOnNhd ℂ (fun w : ℂ ↦ (w ^ δ * ω) / (1 - w ^ δ * ω) ^ 2)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ((analyticAt_id.pow δ).mul analyticAt_const).div
      ((analyticAt_const.sub ((analyticAt_id.pow δ).mul analyticAt_const)).pow 2)
      (pow_ne_zero 2 (one_sub_pow_mul_ne_zero' hw hω h0))
  exact (hlead.add (tateSumX_analyticOnNhd heδ hω)).sub
    (analyticOnNhd_const.mul (divisorSumAt_pow_analyticOnNhd 1 (by omega)))

lemma tateEvalYAnalytic_analyticOnNhd {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1)
    (h0 : δ = 0 → ω ≠ 1) :
    AnalyticOnNhd ℂ (tateEvalYAnalytic e δ ω) (Metric.ball (0 : ℂ) 1) := by
  have hlead : AnalyticOnNhd ℂ (fun w : ℂ ↦ (w ^ δ * ω) ^ 2 / (1 - w ^ δ * ω) ^ 3)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (((analyticAt_id.pow δ).mul analyticAt_const).pow 2).div
      ((analyticAt_const.sub ((analyticAt_id.pow δ).mul analyticAt_const)).pow 3)
      (pow_ne_zero 3 (one_sub_pow_mul_ne_zero' hw hω h0))
  exact (hlead.add (tateSumY_analyticOnNhd heδ hω)).add
    (divisorSumAt_pow_analyticOnNhd 1 (by omega))

end TateCoordsAnalytic

section TaylorSeriesMatch

private lemma taylorSeriesAtZero_tateRatio {O : Type} [CommRing O] (ιK : FractionRing O →+* ℂ)
    {k p q : ℕ} (c : O) (hω : ‖ιK (algebraMap O (FractionRing O) c)‖ = 1)
    (h0ℂ : k = 0 → ιK (algebraMap O (FractionRing O) c) ≠ 1)
    (ha : IsUnit (1 - PowerSeries.X ^ k * PowerSeries.C c)) :
    AnalyticAt ℂ (fun w : ℂ ↦ (w ^ k * ιK (algebraMap O (FractionRing O) c)) ^ p /
        (1 - w ^ k * ιK (algebraMap O (FractionRing O) c)) ^ q) 0 ∧
    taylorSeriesAtZero (fun w : ℂ ↦ (w ^ k * ιK (algebraMap O (FractionRing O) c)) ^ p /
        (1 - w ^ k * ιK (algebraMap O (FractionRing O) c)) ^ q) =
      (PowerSeries.X ^ k * PowerSeries.C (ιK (algebraMap O (FractionRing O) c))) ^ p *
        ((PowerSeries.map (ιK.comp (algebraMap O (FractionRing O)))
          ((ha.unit⁻¹ : (PowerSeries O)ˣ) : PowerSeries O)) ^ q) := by
  let f : O →+* ℂ := ιK.comp (algebraMap O (FractionRing O))
  let ω : ℂ := f c
  change AnalyticAt ℂ (fun w : ℂ ↦ (w ^ k * ω) ^ p / (1 - w ^ k * ω) ^ q) 0 ∧
    taylorSeriesAtZero (fun w : ℂ ↦ (w ^ k * ω) ^ p / (1 - w ^ k * ω) ^ q) =
      (PowerSeries.X ^ k * PowerSeries.C ω) ^ p *
        ((PowerSeries.map f ((ha.unit⁻¹ : (PowerSeries O)ˣ) : PowerSeries O)) ^ q)
  have hf : AnalyticAt ℂ (fun w : ℂ ↦ w ^ k * ω) 0 := (analyticAt_id.pow k).mul analyticAt_const
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ k * ω) 0 := analyticAt_const.sub hf
  have hg0 : 1 - (0 : ℂ) ^ k * ω ≠ 0 := one_sub_pow_mul_ne_zero' (by norm_num) hω h0ℂ
  have htf : taylorSeriesAtZero (fun w : ℂ ↦ w ^ k * ω) = PowerSeries.X ^ k * PowerSeries.C ω := by
    have hk : AnalyticAt ℂ (fun w : ℂ ↦ w ^ k) 0 := analyticAt_id.pow k
    rw [show (fun w : ℂ ↦ w ^ k * ω) = (fun w ↦ w ^ k) * (fun _ ↦ ω) from rfl,
      taylorSeriesAtZero_mul hk analyticAt_const,
      taylorSeriesAtZero_id_pow, taylorSeriesAtZero_const]
  have htg : taylorSeriesAtZero (fun w : ℂ ↦ 1 - w ^ k * ω) = 1 - PowerSeries.X ^ k * PowerSeries.C ω := by
    rw [show (fun w : ℂ ↦ 1 - w ^ k * ω) = (fun _ ↦ 1) - (fun w ↦ w ^ k * ω) from rfl,
      taylorSeriesAtZero_sub analyticAt_const hf, taylorSeriesAtZero_const, map_one, htf]
  let u := (ha.map (PowerSeries.map f)).unit
  have hu : (u : PowerSeries ℂ) = taylorSeriesAtZero (fun w : ℂ ↦ 1 - w ^ k * ω) := by
    rw [htg]; simp [u]; rfl
  have hinv := taylorSeriesAtZero_inv_unit hg hg0 u hu
  have hinv_an : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w ^ k * ω)⁻¹) 0 := hg.inv hg0
  refine ⟨(hf.pow p).div (hg.pow q) (pow_ne_zero q hg0), ?_⟩
  have hmul_ts := taylorSeriesAtZero_mul (hf.pow p) (hinv_an.pow q)
  change taylorSeriesAtZero ((fun w : ℂ ↦ (w ^ k * ω) ^ p) * (fun w ↦ (1 - w ^ k * ω)⁻¹ ^ q)) = _ at hmul_ts
  rw [show (fun w : ℂ ↦ (w ^ k * ω) ^ p / (1 - w ^ k * ω) ^ q) =
      (fun w ↦ (w ^ k * ω) ^ p) * (fun w ↦ (1 - w ^ k * ω)⁻¹ ^ q) from by ext w; simp [div_eq_mul_inv, inv_pow],
    hmul_ts,
    show ((fun w : ℂ ↦ w ^ k * ω) ^ p) = fun w ↦ (fun y ↦ y ^ k * ω) w ^ p from rfl,
    taylorSeriesAtZero_pow hf, htf,
    show ((fun w : ℂ ↦ (1 - w ^ k * ω)⁻¹) ^ q) = fun w ↦ ((fun y ↦ (1 - y ^ k * ω)⁻¹) w) ^ q from rfl,
    taylorSeriesAtZero_pow hinv_an, hinv, map_unit_inv (PowerSeries.map f) ha]

lemma taylorSeriesAtZero_tateEvalX {O : Type} [CommRing O] (ιK : FractionRing O →+* ℂ)
    {e δ : ℕ} (heδ : δ < e) (ζ : Oˣ) (h0 : IsUnit (1 - PowerSeries.X ^ δ * PowerSeries.C (ζ : O)))
    (hω : ‖ιK (algebraMap O (FractionRing O) (ζ : O))‖ = 1)
    (h0ℂ : δ = 0 → ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 1) :
    taylorSeriesAtZero (tateEvalXAnalytic e δ (ιK (algebraMap O (FractionRing O) (ζ : O)))) =
      (tateXPowO e δ heδ ζ h0).map (ιK.comp (algebraMap O (FractionRing O))) := by
  let f : O →+* ℂ := ιK.comp (algebraMap O (FractionRing O))
  let ω : ℂ := ιK (algebraMap O (FractionRing O) (ζ : O))
  let g : ℕ → PowerSeries ℂ := fun n ↦ (tateSeriesTermX e δ heδ ζ n).map f
  have hω_eq : ιK (algebraMap O (FractionRing O) (ζ : O)) = ω := rfl
  have hω'_eq : ιK (algebraMap O (FractionRing O) ((ζ⁻¹ : Oˣ) : O)) = ω⁻¹ := by
    change f ((ζ⁻¹ : Oˣ) : O) = (f (ζ : O))⁻¹; exact map_units_inv f ζ
  have hω' : ‖ιK (algebraMap O (FractionRing O) ((ζ⁻¹ : Oˣ) : O))‖ = 1 := by simpa [hω'_eq, norm_inv] using hω
  have hFn : ∀ n, AnalyticAt ℂ (tateTermXAnalytic e δ ω n) 0 ∧
      taylorSeriesAtZero (tateTermXAnalytic e δ ω n) = g n := by
    intro n
    have hsub := tate_sub_le (n := n) heδ
    have ha₁ := invOneSub_powerSeries (PowerSeries.X ^ (e * (n + 1) + δ) * PowerSeries.C (ζ : O))
      (by simp [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : e * (n + 1) + δ ≠ 0)])
    let ha₂ := invOneSub_powerSeries (PowerSeries.X ^ (e * (n + 1) - δ) * PowerSeries.C ((ζ⁻¹ : Oˣ) : O))
      (by simp [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : e * (n + 1) - δ ≠ 0)])
    have r1 := taylorSeriesAtZero_tateRatio (p := 1) (q := 2) ιK (ζ : O) hω (fun h ↦ by omega) ha₁
    have r2 := taylorSeriesAtZero_tateRatio (p := 1) (q := 2) ιK ((ζ⁻¹ : Oˣ) : O) hω' (fun h ↦ by omega) ha₂
    simp only [pow_one, hω_eq, hω'_eq] at r1 r2
    refine ⟨r1.1.add r2.1, ?_⟩
    rw [show tateTermXAnalytic e δ ω n =
        (fun w ↦ (w ^ (e * (n + 1) + δ) * ω) / (1 - w ^ (e * (n + 1) + δ) * ω) ^ 2) +
        (fun w ↦ (w ^ (e * (n + 1) - δ) * ω⁻¹) / (1 - w ^ (e * (n + 1) - δ) * ω⁻¹) ^ 2) from rfl,
      taylorSeriesAtZero_add r1.1 r2.1, r1.2, r2.2]
    simp [g, tateSeriesTermX, map_add, map_mul, map_pow, ω, f]
  have hsum_ts : taylorSeriesAtZero (fun w ↦ ∑' n : ℕ, tateTermXAnalytic e δ ω n w) =
      mkOneSidedSum g :=
    taylorSeriesAtZero_tsum_bound (C := 8) (by norm_num) (tateSumX_analyticOnNhd heδ hω) hFn
      fun n w hw ↦ by
        have h := tateTermX_norm_le heδ hω (norm_nonneg w) (hw.trans (by norm_num)) n le_rfl
        have h1w : (1 / 2 : ℝ) ≤ 1 - ‖w‖ := by linarith
        have hdiv : 2 / (1 - ‖w‖) ^ 2 ≤ 8 := by
          rw [div_le_iff₀ (pow_pos (by linarith) 2)]; nlinarith [sq_nonneg (1 - ‖w‖ - 1 / 2)]
        exact h.trans (mul_le_mul_of_nonneg_right hdiv (pow_nonneg (norm_nonneg w) _))
  have r0 := taylorSeriesAtZero_tateRatio (p := 1) (q := 2) ιK (ζ : O) hω h0ℂ h0
  simp only [pow_one, hω_eq] at r0
  have hs1_an : AnalyticAt ℂ (fun w : ℂ ↦ 2 * TauCeti.divisorSumAt 1 (w ^ e)) 0 :=
    analyticAt_const.mul (divisorSumAt_pow_analyticOnNhd 1 (by omega) 0 (Metric.mem_ball_self zero_lt_one))
  change taylorSeriesAtZero (tateEvalXAnalytic e δ ω) = _
  rw [show tateEvalXAnalytic e δ ω =
      ((fun w ↦ (w ^ δ * ω) / (1 - w ^ δ * ω) ^ 2) +
        (fun w ↦ ∑' n : ℕ, tateTermXAnalytic e δ ω n w)) -
      (fun w ↦ 2 * TauCeti.divisorSumAt 1 (w ^ e)) from rfl,
    taylorSeriesAtZero_sub (r0.1.add (tateSumX_analyticOnNhd heδ hω 0 (Metric.mem_ball_self zero_lt_one))) hs1_an,
    taylorSeriesAtZero_add r0.1 (tateSumX_analyticOnNhd heδ hω 0 (Metric.mem_ball_self zero_lt_one)),
    r0.2, hsum_ts,
    show (fun w : ℂ ↦ 2 * TauCeti.divisorSumAt 1 (w ^ e)) = (fun _ ↦ 2) * _ from rfl,
    taylorSeriesAtZero_mul analyticAt_const
      (divisorSumAt_pow_analyticOnNhd 1 (by omega) 0 (Metric.mem_ball_self zero_lt_one)),
    taylorSeriesAtZero_const, taylorSeriesAtZero_divisorSumAt_pow 1 (by omega)]
  simp only [tateXPowO, map_sub, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
    map_ofNat, map_mkOneSidedSum, powSubstRingHom_map]
  simp only [g, ω, f]; rfl

lemma taylorSeriesAtZero_tateEvalY {O : Type} [CommRing O] (ιK : FractionRing O →+* ℂ)
    {e δ : ℕ} (heδ : δ < e) (ζ : Oˣ) (h0 : IsUnit (1 - PowerSeries.X ^ δ * PowerSeries.C (ζ : O)))
    (hω : ‖ιK (algebraMap O (FractionRing O) (ζ : O))‖ = 1)
    (h0ℂ : δ = 0 → ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 1) :
    taylorSeriesAtZero (tateEvalYAnalytic e δ (ιK (algebraMap O (FractionRing O) (ζ : O)))) =
      (tateYPowO e δ heδ ζ h0).map (ιK.comp (algebraMap O (FractionRing O))) := by
  let f : O →+* ℂ := ιK.comp (algebraMap O (FractionRing O))
  let ω : ℂ := ιK (algebraMap O (FractionRing O) (ζ : O))
  let g : ℕ → PowerSeries ℂ := fun n ↦ (tateSeriesTermY e δ heδ ζ n).map f
  have hω_eq : ιK (algebraMap O (FractionRing O) (ζ : O)) = ω := rfl
  have hω'_eq : ιK (algebraMap O (FractionRing O) ((ζ⁻¹ : Oˣ) : O)) = ω⁻¹ := by
    change f ((ζ⁻¹ : Oˣ) : O) = (f (ζ : O))⁻¹; exact map_units_inv f ζ
  have hω' : ‖ιK (algebraMap O (FractionRing O) ((ζ⁻¹ : Oˣ) : O))‖ = 1 := by simpa [hω'_eq, norm_inv] using hω
  have hFn : ∀ n, AnalyticAt ℂ (tateTermYAnalytic e δ ω n) 0 ∧
      taylorSeriesAtZero (tateTermYAnalytic e δ ω n) = g n := by
    intro n
    have hsub := tate_sub_le (n := n) heδ
    have ha₁ := invOneSub_powerSeries (PowerSeries.X ^ (e * (n + 1) + δ) * PowerSeries.C (ζ : O))
      (by simp [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : e * (n + 1) + δ ≠ 0)])
    let ha₂ := invOneSub_powerSeries (PowerSeries.X ^ (e * (n + 1) - δ) * PowerSeries.C ((ζ⁻¹ : Oˣ) : O))
      (by simp [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : e * (n + 1) - δ ≠ 0)])
    have r1 := taylorSeriesAtZero_tateRatio (p := 2) (q := 3) ιK (ζ : O) hω (fun h ↦ by omega) ha₁
    have r2 := taylorSeriesAtZero_tateRatio (p := 1) (q := 3) ιK ((ζ⁻¹ : Oˣ) : O) hω' (fun h ↦ by omega) ha₂
    simp only [pow_one, hω_eq, hω'_eq] at r1 r2
    refine ⟨r1.1.sub r2.1, ?_⟩
    rw [show tateTermYAnalytic e δ ω n =
        (fun w ↦ (w ^ (e * (n + 1) + δ) * ω) ^ 2 / (1 - w ^ (e * (n + 1) + δ) * ω) ^ 3) -
        (fun w ↦ (w ^ (e * (n + 1) - δ) * ω⁻¹) / (1 - w ^ (e * (n + 1) - δ) * ω⁻¹) ^ 3) from rfl,
      taylorSeriesAtZero_sub r1.1 r2.1, r1.2, r2.2]
    simp [g, tateSeriesTermY, map_sub, map_mul, map_pow, ω, f]
  have hsum_ts : taylorSeriesAtZero (fun w ↦ ∑' n : ℕ, tateTermYAnalytic e δ ω n w) =
      mkOneSidedSum g :=
    taylorSeriesAtZero_tsum_bound (C := 16) (by norm_num) (tateSumY_analyticOnNhd heδ hω) hFn
      fun n w hw ↦ by
        have h := tateTermY_norm_le heδ hω (norm_nonneg w) (hw.trans (by norm_num)) n le_rfl
        have h1w : (1 / 2 : ℝ) ≤ 1 - ‖w‖ := by linarith
        have hdiv : 2 / (1 - ‖w‖) ^ 3 ≤ 16 := by
          have : (1 / 8 : ℝ) ≤ (1 - ‖w‖) ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1w 3; linarith
          rw [div_le_iff₀ (by linarith)]; linarith
        exact h.trans (mul_le_mul_of_nonneg_right hdiv (pow_nonneg (norm_nonneg w) _))
  have r0 := taylorSeriesAtZero_tateRatio (p := 2) (q := 3) ιK (ζ : O) hω h0ℂ h0
  rw [hω_eq] at r0
  have hs1_an : AnalyticAt ℂ (fun w : ℂ ↦ TauCeti.divisorSumAt 1 (w ^ e)) 0 :=
    divisorSumAt_pow_analyticOnNhd 1 (by omega) 0 (Metric.mem_ball_self zero_lt_one)
  change taylorSeriesAtZero (tateEvalYAnalytic e δ ω) = _
  rw [show tateEvalYAnalytic e δ ω =
      ((fun w ↦ (w ^ δ * ω) ^ 2 / (1 - w ^ δ * ω) ^ 3) +
        (fun w ↦ ∑' n : ℕ, tateTermYAnalytic e δ ω n w)) +
      (fun w ↦ TauCeti.divisorSumAt 1 (w ^ e)) from rfl,
    taylorSeriesAtZero_add (r0.1.add (tateSumY_analyticOnNhd heδ hω 0 (Metric.mem_ball_self zero_lt_one))) hs1_an,
    taylorSeriesAtZero_add r0.1 (tateSumY_analyticOnNhd heδ hω 0 (Metric.mem_ball_self zero_lt_one)),
    r0.2, hsum_ts, taylorSeriesAtZero_divisorSumAt_pow 1 (by omega)]
  simp only [tateYPowO, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
    map_mkOneSidedSum, powSubstRingHom_map]
  simp only [g, f]; rfl

end TaylorSeriesMatch

end Lib.HilbertModularForms.Geometry.Classical.X1
