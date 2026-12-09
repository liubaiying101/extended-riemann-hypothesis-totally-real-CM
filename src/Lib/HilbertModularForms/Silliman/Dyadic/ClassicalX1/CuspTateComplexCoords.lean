module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateCoordsQExp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateCurveQExp
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspLaurentMatch
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open Complex Filter Topology PowerSeries

section ComplexTateSplit

private lemma inv_ratio_sq {b : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    b⁻¹ / (1 - b⁻¹) ^ 2 = b / (1 - b) ^ 2 := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have h1b' : 1 - b⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hb1).symm
  field_simp
  ring

private lemma inv_ratio_cube {b : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    b⁻¹ ^ 2 / (1 - b⁻¹) ^ 3 = -(b / (1 - b) ^ 3) := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have h1b' : 1 - b⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hb1).symm
  field_simp
  ring

private lemma zpow_negSucc_mul {w ω : ℂ} (hw : w ≠ 0) (hω : ω ≠ 0)
    {e δ n : ℕ} (hle : δ ≤ e * (n + 1)) :
    (w ^ e) ^ Int.negSucc n * (w ^ δ * ω) = (w ^ (e * (n + 1) - δ) * ω⁻¹)⁻¹ := by
  rw [zpow_negSucc, ← pow_mul, mul_inv, inv_inv]
  have heq : w ^ (e * (n + 1)) = w ^ (e * (n + 1) - δ) * w ^ δ := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [heq]
  field_simp [pow_ne_zero _ hw, hω]

private lemma norm_tateRatio_le' {k p q : ℕ} {w c : ℂ} {ρ : ℝ} (hc : ‖c‖ = 1)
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

private lemma tate_summable_of_norm {f : ℕ → ℂ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n : ℕ, ‖f n‖ ≤ C * r ^ (n + 1)) : Summable f :=
  Summable.of_norm_bounded (((summable_geometric_of_lt_one hr0 hr1).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)).mul_left C) h

private lemma tate_int_tsum_split {f : ℤ → ℂ} {g : ℕ → ℂ}
    (hs_pos : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)))
    (hs_neg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))))
    (hg : ∀ n : ℕ, f ((n : ℤ) + 1) + f (-((n : ℤ) + 1)) = g n) :
    ∑' n : ℤ, f n = f 0 + ∑' n : ℕ, g n := by
  calc ∑' n : ℤ, f n
      = (∑' n : ℕ, f ((n : ℤ) + 1)) + f 0 + ∑' n : ℕ, f (-((n : ℤ) + 1)) :=
        tsum_of_add_one_of_neg_add_one hs_pos hs_neg
    _ = f 0 + ((∑' n : ℕ, f ((n : ℤ) + 1)) + ∑' n : ℕ, f (-((n : ℤ) + 1))) := by ring
    _ = f 0 + ∑' n : ℕ, g n := by rw [← hs_pos.tsum_add hs_neg, tsum_congr hg]

lemma tateEvalX_eq_tateUniformizationX {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) (hu : w ^ δ * ω ≠ 0) :
    tateEvalXAnalytic e δ ω w =
      TauCeti.tateUniformizationX (Units.mk0 (w ^ e) (pow_ne_zero e hw0)) (Units.mk0 (w ^ δ * ω) hu) := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; norm_num at hω
  have hpos_sub (n : ℕ) : δ ≤ e * (n + 1) := by have := tate_sub_le (n := n) heδ; omega
  have hneg (n : ℕ) :
      ((w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) /
          (1 - (w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) ^ 2 =
        (w ^ (e * (n + 1) - δ) * ω⁻¹) / (1 - w ^ (e * (n + 1) - δ) * ω⁻¹) ^ 2 := by
    rw [← Int.negSucc_eq, zpow_negSucc_mul hw0 hω0 (hpos_sub n)]
    have hb0 : w ^ (e * (n + 1) - δ) * ω⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hw0) (inv_ne_zero hω0)
    have hb1 : w ^ (e * (n + 1) - δ) * ω⁻¹ ≠ 1 := by
      have hk : 0 < e * (n + 1) - δ := by have := tate_sub_le (n := n) heδ; omega
      intro h
      exact one_sub_pow_mul_ne_zero hw1 (by rw [norm_inv, hω, inv_one]) hk (by rw [h, sub_self])
    exact inv_ratio_sq hb0 hb1
  have hpos (n : ℕ) :
      ((w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) / (1 - (w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) ^ 2 =
        (w ^ (e * (n + 1) + δ) * ω) / (1 - w ^ (e * (n + 1) + δ) * ω) ^ 2 := by
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul,
      show w ^ (e * (n + 1)) * (w ^ δ * ω) = w ^ (e * (n + 1) + δ) * ω from by rw [pow_add]; ring]
  have hr1 : ‖w‖ < 1 := hw1
  have hr0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hs_pos : Summable (fun n : ℕ ↦
      ((w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) / (1 - (w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) ^ 2) := by
    refine tate_summable_of_norm (C := 1 / (1 - ‖w‖) ^ 2) hr0 hr1 fun n ↦ ?_
    rw [hpos n]
    have hm : n + 1 ≤ e * (n + 1) + δ := by have := tate_sub_le (n := n) heδ; omega
    have h1 := norm_tateRatio_le' (k := e * (n + 1) + δ) (p := 1) (q := 2) (m := n + 1)
      hω hr0 hr1 le_rfl (by omega) (by simpa only [one_mul] using hm)
    simpa only [pow_one] using h1.trans_eq (by ring)
  have hs_neg : Summable (fun n : ℕ ↦
      ((w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) /
        (1 - (w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) ^ 2) := by
    refine tate_summable_of_norm (C := 1 / (1 - ‖w‖) ^ 2) hr0 hr1 fun n ↦ ?_
    rw [hneg n]
    have hm : n + 1 ≤ e * (n + 1) - δ := by have := tate_sub_le (n := n) heδ; omega
    have h2 := norm_tateRatio_le' (k := e * (n + 1) - δ) (p := 1) (q := 2) (m := n + 1)
      (by rw [norm_inv, hω, inv_one]) hr0 hr1 le_rfl (by omega) (by simpa only [one_mul] using hm)
    simpa only [pow_one] using h2.trans_eq (by ring)
  rw [TauCeti.tateUniformizationX_def]
  have hsplit := tate_int_tsum_split (f := fun k : ℤ ↦
      ((w ^ e) ^ k * (w ^ δ * ω)) / (1 - (w ^ e) ^ k * (w ^ δ * ω)) ^ 2) hs_pos hs_neg fun n ↦ by
    rw [hpos n, hneg n]
  simp only [Units.val_mk0, zpow_zero, one_mul] at hsplit ⊢
  rw [hsplit]; rfl

lemma tateEvalY_eq_tateUniformizationY {e δ : ℕ} (heδ : δ < e) {ω : ℂ} (hω : ‖ω‖ = 1)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) (hu : w ^ δ * ω ≠ 0) :
    tateEvalYAnalytic e δ ω w =
      TauCeti.tateUniformizationY (Units.mk0 (w ^ e) (pow_ne_zero e hw0)) (Units.mk0 (w ^ δ * ω) hu) := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; norm_num at hω
  have hpos_sub (n : ℕ) : δ ≤ e * (n + 1) := by have := tate_sub_le (n := n) heδ; omega
  have hneg (n : ℕ) :
      ((w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) ^ 2 /
          (1 - (w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) ^ 3 =
        -(w ^ (e * (n + 1) - δ) * ω⁻¹ / (1 - w ^ (e * (n + 1) - δ) * ω⁻¹) ^ 3) := by
    rw [← Int.negSucc_eq, zpow_negSucc_mul hw0 hω0 (hpos_sub n)]
    have hb0 : w ^ (e * (n + 1) - δ) * ω⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hw0) (inv_ne_zero hω0)
    have hb1 : w ^ (e * (n + 1) - δ) * ω⁻¹ ≠ 1 := by
      have hk : 0 < e * (n + 1) - δ := by have := tate_sub_le (n := n) heδ; omega
      intro h
      exact one_sub_pow_mul_ne_zero hw1 (by rw [norm_inv, hω, inv_one]) hk (by rw [h, sub_self])
    exact inv_ratio_cube hb0 hb1
  have hpos (n : ℕ) :
      ((w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) ^ 2 /
          (1 - (w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) ^ 3 =
        (w ^ (e * (n + 1) + δ) * ω) ^ 2 / (1 - w ^ (e * (n + 1) + δ) * ω) ^ 3 := by
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul,
      show w ^ (e * (n + 1)) * (w ^ δ * ω) = w ^ (e * (n + 1) + δ) * ω from by rw [pow_add]; ring]
  have hr1 : ‖w‖ < 1 := hw1
  have hr0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hs_pos : Summable (fun n : ℕ ↦
      ((w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) ^ 2 /
        (1 - (w ^ e) ^ ((n : ℤ) + 1) * (w ^ δ * ω)) ^ 3) := by
    refine tate_summable_of_norm (C := 1 / (1 - ‖w‖) ^ 3) hr0 hr1 fun n ↦ ?_
    rw [hpos n]
    have hm : n + 1 ≤ 2 * (e * (n + 1) + δ) := by have := tate_sub_le (n := n) heδ; omega
    exact (norm_tateRatio_le' (k := e * (n + 1) + δ) (p := 2) (q := 3) (m := n + 1)
      hω hr0 hr1 le_rfl (by omega) hm).trans_eq (by ring)
  have hs_neg : Summable (fun n : ℕ ↦
      ((w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) ^ 2 /
        (1 - (w ^ e) ^ (-((n : ℤ) + 1)) * (w ^ δ * ω)) ^ 3) := by
    refine tate_summable_of_norm (C := 1 / (1 - ‖w‖) ^ 3) hr0 hr1 fun n ↦ ?_
    rw [hneg n, norm_neg]
    have hm : n + 1 ≤ e * (n + 1) - δ := by have := tate_sub_le (n := n) heδ; omega
    have h2 := norm_tateRatio_le' (k := e * (n + 1) - δ) (p := 1) (q := 3) (m := n + 1)
      (by rw [norm_inv, hω, inv_one]) hr0 hr1 le_rfl (by omega) (by simpa only [one_mul] using hm)
    simpa only [pow_one] using h2.trans_eq (by ring)
  rw [TauCeti.tateUniformizationY_def]
  have hsplit := tate_int_tsum_split (f := fun k : ℤ ↦
      ((w ^ e) ^ k * (w ^ δ * ω)) ^ 2 / (1 - (w ^ e) ^ k * (w ^ δ * ω)) ^ 3) hs_pos hs_neg fun n ↦ by
    rw [hpos n, hneg n, ← sub_eq_add_neg]
  simp only [Units.val_mk0, zpow_zero, one_mul] at hsplit ⊢
  rw [hsplit]; rfl

end ComplexTateSplit

section LaurentQExpCoords

lemma tateXPowO_qExp {O : Type} [CommRing O] [IsDomain O] (ιK : FractionRing O →+* ℂ)
    {h m e δ : ℕ} (hh : 0 < h) (hm : m ≠ 0) (heδ : δ < e)
    (ζ : Oˣ) (h0 : IsUnit (1 - PowerSeries.X ^ δ * PowerSeries.C (ζ : O)))
    (hω : ‖ιK (algebraMap O (FractionRing O) (ζ : O))‖ = 1)
    (h0ℂ : δ = 0 → ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 1) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((m * h : ℕ) : ℝ)
        (fun z : _root_.UpperHalfPlane ↦
          let w := Function.Periodic.qParam (h : ℝ) z
          let ω := ιK (algebraMap O (FractionRing O) (ζ : O))
          have hw0 : w ≠ 0 := Complex.exp_ne_zero _
          have hω0 : ω ≠ 0 := by
            intro h0'; dsimp only [ω] at h0'; rw [h0', norm_zero] at hω; norm_num at hω
          TauCeti.tateUniformizationX (Units.mk0 (w ^ e) (pow_ne_zero e hw0))
            (Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0))) =
      expandLaurent m hm (powOToLaurentℂ ιK
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (tateXPowO e δ heδ ζ h0))) := by
  have hω0 : ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 0 := by
    intro h0'; rw [h0', norm_zero] at hω; norm_num at hω
  have hAn := tateEvalXAnalytic_analyticOnNhd heδ hω h0ℂ
  have hEq : ∀ z : _root_.UpperHalfPlane,
      (let w := Function.Periodic.qParam (h : ℝ) z
        let ω := ιK (algebraMap O (FractionRing O) (ζ : O))
        have hw0 : w ≠ 0 := Complex.exp_ne_zero _
        TauCeti.tateUniformizationX (Units.mk0 (w ^ e) (pow_ne_zero e hw0))
          (Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0))) =
      tateEvalXAnalytic e δ (ιK (algebraMap O (FractionRing O) (ζ : O)))
        (Function.Periodic.qParam (h : ℝ) z) := fun z ↦
    (tateEvalX_eq_tateUniformizationX heδ hω (Complex.exp_ne_zero _)
      (Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos) _).symm
  rw [laurentQExpansion_eq_expand_of_analyticOnNhd hh hm hAn hEq,
    taylorSeriesAtZero_tateEvalX ιK heδ ζ h0 hω h0ℂ, powOToLaurentℂ_algebraMap,
    expandLaurent_powerSeries]

lemma tateYPowO_qExp {O : Type} [CommRing O] [IsDomain O] (ιK : FractionRing O →+* ℂ)
    {h m e δ : ℕ} (hh : 0 < h) (hm : m ≠ 0) (heδ : δ < e)
    (ζ : Oˣ) (h0 : IsUnit (1 - PowerSeries.X ^ δ * PowerSeries.C (ζ : O)))
    (hω : ‖ιK (algebraMap O (FractionRing O) (ζ : O))‖ = 1)
    (h0ℂ : δ = 0 → ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 1) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((m * h : ℕ) : ℝ)
        (fun z : _root_.UpperHalfPlane ↦
          let w := Function.Periodic.qParam (h : ℝ) z
          let ω := ιK (algebraMap O (FractionRing O) (ζ : O))
          have hw0 : w ≠ 0 := Complex.exp_ne_zero _
          have hω0 : ω ≠ 0 := by
            intro h0'; dsimp only [ω] at h0'; rw [h0', norm_zero] at hω; norm_num at hω
          TauCeti.tateUniformizationY (Units.mk0 (w ^ e) (pow_ne_zero e hw0))
            (Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0))) =
      expandLaurent m hm (powOToLaurentℂ ιK
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (tateYPowO e δ heδ ζ h0))) := by
  have hω0 : ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 0 := by
    intro h0'; rw [h0', norm_zero] at hω; norm_num at hω
  have hAn := tateEvalYAnalytic_analyticOnNhd heδ hω h0ℂ
  have hEq : ∀ z : _root_.UpperHalfPlane,
      (let w := Function.Periodic.qParam (h : ℝ) z
        let ω := ιK (algebraMap O (FractionRing O) (ζ : O))
        have hw0 : w ≠ 0 := Complex.exp_ne_zero _
        TauCeti.tateUniformizationY (Units.mk0 (w ^ e) (pow_ne_zero e hw0))
          (Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0))) =
      tateEvalYAnalytic e δ (ιK (algebraMap O (FractionRing O) (ζ : O)))
        (Function.Periodic.qParam (h : ℝ) z) := fun z ↦
    (tateEvalY_eq_tateUniformizationY heδ hω (Complex.exp_ne_zero _)
      (Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos) _).symm
  rw [laurentQExpansion_eq_expand_of_analyticOnNhd hh hm hAn hEq,
    taylorSeriesAtZero_tateEvalY ιK heδ ζ h0 hω h0ℂ, powOToLaurentℂ_algebraMap,
    expandLaurent_powerSeries]

end LaurentQExpCoords

end Lib.HilbertModularForms.Geometry.Classical.X1
