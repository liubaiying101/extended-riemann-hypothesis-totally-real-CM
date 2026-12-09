module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeShift
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-! # Newton Slope Extraction Dichotomy and Case 1 Power-Series Regularity -/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

universe u

section NewtonSlopeDichotomy

variable {K : Type u} [Field K]

private lemma ringInverse_eq_invOfUnit {h : PowerSeries (LaurentSeries K)} (hh0 : h.constantCoeff = 1) :
    Ring.inverse h = PowerSeries.invOfUnit h 1 := by
  let u : (PowerSeries (LaurentSeries K))ˣ :=
    ⟨h, PowerSeries.invOfUnit h 1, PowerSeries.mul_invOfUnit h 1 hh0, PowerSeries.invOfUnit_mul h 1 hh0⟩
  exact Ring.inverse_unit u

private lemma gaussVal_h_eq_d {h : BivBounded K} (hh_ne : h.1 ≠ 0) {r s : ℕ} (hs : 0 < s) :
    ∃ d : ℤ, gaussVal h.1 ((r : ℚ) / s) = (((d : ℚ) / s : ℚ) : WithTop ℚ) := by
  obtain ⟨αh, βh, _, hvh⟩ := exists_coeff_eq_gaussVal h.2 hh_ne ((r : ℚ) / s)
  refine ⟨(αh : ℤ) * r + βh * s, ?_⟩
  rw [hvh]; congr 1; field_simp [show (s : ℚ) ≠ 0 by positivity]; push_cast; ring

private lemma nsmul_gaussVal_eq_div (s : ℕ) (d : ℤ) (m : ℕ) {r : ℕ}
    {S : PowerSeries (LaurentSeries K)} (hS : gaussVal S ((r : ℚ) / s) = (((d : ℚ) / s : ℚ) : WithTop ℚ)) :
    m • gaussVal S ((r : ℚ) / s) = ((((m : ℤ) * d : ℤ) : ℚ) / s : ℚ) := by
  rw [hS, ← WithTop.coe_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring

private lemma minTOrder_le_of_lt_gaussVal {h : PowerSeries (LaurentSeries K)} (hh : HasBoundedTOrder h) (hh_ne : h ≠ 0)
    {q : PowerSeries (LaurentSeries K)} (hq : HasBoundedTOrder q) (hq_ne : q ≠ 0) {e : ℕ}
    (hlt : ∀ w : ℚ, 0 < w → e • gaussVal h w < gaussVal q w) :
    (e : ℤ) * minTOrder h ≤ minTOrder q := by
  obtain ⟨α, hα⟩ := exists_coeff_minTOrder_ne_zero hq hq_ne
  by_contra! hlt_min
  let w : ℚ := 1 / ((α : ℚ) + 1)
  have hw : 0 < w := by positivity
  obtain ⟨ah, bh, hbh, hvh⟩ := exists_coeff_eq_gaussVal hh hh_ne w
  have h2 : (((e : ℤ) * minTOrder h : ℚ) : WithTop ℚ) ≤ e • gaussVal h w := by
    rw [hvh, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    have hnn : (0 : ℚ) ≤ (ah : ℚ) * w := by positivity
    have hbh' : (minTOrder h : ℚ) ≤ bh := Int.cast_le.mpr (minTOrder_le_of_coeff_ne_zero hh hbh)
    exact_mod_cast mul_le_mul_of_nonneg_left (by linarith : (minTOrder h : ℚ) ≤ (ah : ℚ) * w + bh) (Nat.cast_nonneg e)
  have h4 := WithTop.coe_lt_coe.mp (lt_of_le_of_lt h2 (lt_of_lt_of_le (hlt w hw) (gaussVal_le_of_coeff_ne_zero hq hw hα)))
  have h5 : (α : ℚ) * w < 1 := by simp only [w, mul_one_div]; rw [div_lt_one (by positivity)]; linarith
  have h6 : (minTOrder q : ℚ) + 1 ≤ ((e : ℤ) * minTOrder h : ℚ) := by exact_mod_cast (show minTOrder q + 1 ≤ (e : ℤ) * minTOrder h by omega)
  linarith

/-- **Newton Slope Extraction Dichotomy (`exists_newton_slope_dichotomy`).**
Either `e j • gaussVal h.1 w < gaussVal (q j).1 w` for all `j` and `w > 0` (with
`e j * minTOrder h.1 ≤ minTOrder (q j).1` when `(q j).1 ≠ 0`), or there is a maximal positive
rational slope `w = r / s` where some `(q j₀).1 ≠ 0` achieves `gaussVal (q j₀).1 w = e j₀ • gaussVal h.1 w`
while all `j` satisfy `e j • gaussVal h.1 w ≤ gaussVal (q j).1 w` (and strictly above `w`). -/
theorem exists_newton_slope_dichotomy {M : ℕ} (h : BivBounded K) (hh0 : h.1.constantCoeff = 1)
    (q : Fin M → BivBounded K) (hq0 : ∀ j, (q j).1.constantCoeff = 0) (e : Fin M → ℕ) :
    ((∀ j : Fin M, ∀ w : ℚ, 0 < w → e j • gaussVal h.1 w < gaussVal (q j).1 w) ∧
      (∀ j : Fin M, (q j).1 ≠ 0 → (e j : ℤ) * minTOrder h.1 ≤ minTOrder (q j).1)) ∨
    (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ j₀ : Fin M,
      let w : ℚ := (r : ℚ) / (s : ℚ)
      (∀ j : Fin M, e j • gaussVal h.1 w ≤ gaussVal (q j).1 w) ∧
      gaussVal (q j₀).1 w = e j₀ • gaussVal h.1 w ∧ (q j₀).1 ≠ 0 ∧
      (∀ j : Fin M, ∀ w' : ℚ, w < w' → e j • gaussVal h.1 w' < gaussVal (q j).1 w')) := by
  have hh_ne : h.1 ≠ 0 := fun h0 ↦ by simp [h0] at hh0
  by_cases hcase1 : ∀ j : Fin M, ∀ w : ℚ, 0 < w → e j • gaussVal h.1 w < gaussVal (q j).1 w
  · exact Or.inl ⟨hcase1, fun j hqj ↦ minTOrder_le_of_lt_gaussVal h.2 hh_ne (q j).2 hqj (hcase1 j)⟩
  · right; push Not at hcase1
    have h00_mem : (0, (0 : ℤ)) ∈ supportCand h.1 := by
      have h0c : (h.1.coeff 0).coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0]; simp
      rw [supportCand, dite_eq_left ⟨h.2, hh_ne⟩]; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨0, ⟨Nat.zero_lt_succ _, fun hz ↦ by rw [hz] at h0c; simp at h0c⟩, by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0]; simp⟩
    have hq_pos : ∀ j p, (q j).1 ≠ 0 → p ∈ supportCand (q j).1 → 0 < p.1 := fun j p hqj hp ↦
      Nat.pos_of_ne_zero fun hp0 ↦ mem_supportCand_coeff_ne_zero (q j).2 hqj hp (by rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0 j]; simp)
    let U (j : Fin M) (p : ℕ × ℤ) := (supportCand h.1).filter fun p' ↦ e j * p'.1 < p.1
    have hU_ne : ∀ j p, (q j).1 ≠ 0 → p ∈ supportCand (q j).1 → (U j p).Nonempty := fun j p hqj hp ↦
      ⟨(0, 0), Finset.mem_filter.mpr ⟨h00_mem, by simpa using hq_pos j p hqj hp⟩⟩
    let wmax (j : Fin M) (p : ℕ × ℤ) : ℚ :=
      if hU : (U j p).Nonempty then (U j p).inf' hU fun p' ↦ ((e j : ℚ) * p'.2 - p.2) / ((p.1 : ℚ) - e j * p'.1) else 0
    let ok (j : Fin M) (p : ℕ × ℤ) : Prop :=
      (q j).1 ≠ 0 ∧ p ∈ supportCand (q j).1 ∧ ∃ w : ℚ, 0 < w ∧ ∀ p' ∈ supportCand h.1, (p.1 : ℚ) * w + p.2 ≤ e j * ((p'.1 : ℚ) * w + p'.2)
    let pairs := ((Finset.univ.sigma fun j : Fin M ↦ supportCand (q j).1).image fun x ↦ (x.1, x.2)).filter fun jp ↦ ok jp.1 jp.2
    have hpairs_ne : pairs.Nonempty := by
      obtain ⟨j₁, w₁, hw₁, hle₁⟩ := hcase1
      have hqj₁ : (q j₁).1 ≠ 0 := fun h0 ↦ by
        rw [h0, gaussVal_zero, gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, ← WithTop.coe_nsmul] at hle₁; exact not_le_of_gt (WithTop.coe_lt_top _) hle₁
      obtain ⟨p₁, hp₁, hpeq₁⟩ := Finset.exists_mem_eq_inf' (supportCand_nonempty (q j₁).2 hqj₁) (fun p ↦ (p.1 : ℚ) * w₁ + p.2)
      refine ⟨(j₁, p₁), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨j₁, p₁⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hp₁⟩, rfl⟩, hqj₁, hp₁, w₁, hw₁, fun p' hp' ↦ ?_⟩⟩
      rw [gaussVal, dite_eq_left ⟨(q j₁).2, hqj₁⟩, gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hle₁
      exact le_trans (le_of_eq hpeq₁.symm) (le_trans hle₁ (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun p ↦ (p.1 : ℚ) * w₁ + p.2) hp') (Nat.cast_nonneg _)))
    obtain ⟨⟨j₀, p₀⟩, hjp₀, hjp₀_max⟩ := Finset.exists_max_image pairs (fun jp ↦ wmax jp.1 jp.2) hpairs_ne
    let wstar := wmax j₀ p₀
    have hwmax_ok : ∀ j p, ok j p → 0 < wmax j p ∧ (∀ w : ℚ, (∀ p' ∈ supportCand h.1, (p.1 : ℚ) * w + p.2 ≤ e j * ((p'.1 : ℚ) * w + p'.2)) → w ≤ wmax j p) ∧
        (∀ p' ∈ supportCand h.1, (p.1 : ℚ) * wmax j p + p.2 ≤ e j * ((p'.1 : ℚ) * wmax j p + p'.2)) := by
      intro j p ⟨hqj, hp, w₀, hw₀, hle₀⟩; have hne := hU_ne j p hqj hp
      have hle_any : ∀ w : ℚ, (∀ p' ∈ supportCand h.1, (p.1 : ℚ) * w + p.2 ≤ e j * ((p'.1 : ℚ) * w + p'.2)) → w ≤ wmax j p := fun w hw ↦ by
        simp only [wmax]; rw [dite_eq_left hne]; refine Finset.le_inf' _ _ fun p' hp' ↦ (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hp').2))).mpr (by linarith only [hw p' (Finset.mem_filter.mp hp').1])
      refine ⟨lt_of_lt_of_le hw₀ (hle_any w₀ hle₀), hle_any, fun p' hp' ↦ ?_⟩
      by_cases hlt : e j * p'.1 < p.1
      · have hwm : wmax j p ≤ ((e j : ℚ) * p'.2 - p.2) / ((p.1 : ℚ) - e j * p'.1) := by
          simp only [wmax]; rw [dite_eq_left hne]; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hp', hlt⟩)
        linarith only [(le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hlt))).mp hwm]
      · have hge_p : (p.1 : ℚ) ≤ e j * p'.1 := by exact_mod_cast (not_lt.mp hlt)
        have hle_w := hle_any w₀ hle₀; have h0 := hle₀ p' hp'; nlinarith only [hge_p, hle_w, h0]
    have hok₀ : ok j₀ p₀ := (Finset.mem_filter.mp hjp₀).2
    have hwstar_pos : 0 < wstar := (hwmax_ok j₀ p₀ hok₀).1
    have hstrict_gt : ∀ j w, wstar < w → e j • gaussVal h.1 w < gaussVal (q j).1 w := by
      intro j w hw_gt; by_cases hqj : (q j).1 = 0
      · rw [hqj, gaussVal_zero, gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, ← WithTop.coe_nsmul]; exact WithTop.coe_lt_top _
      by_contra! hle; obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (supportCand_nonempty (q j).2 hqj) (fun p ↦ (p.1 : ℚ) * w + p.2)
      have hpw : ∀ p' ∈ supportCand h.1, (p.1 : ℚ) * w + p.2 ≤ e j * ((p'.1 : ℚ) * w + p'.2) := fun p' hp' ↦ by
        rw [gaussVal, dite_eq_left ⟨(q j).2, hqj⟩, gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hle
        exact le_trans (le_of_eq hpeq.symm) (le_trans hle (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun p ↦ (p.1 : ℚ) * w + p.2) hp') (Nat.cast_nonneg _)))
      have hok_jp : ok j p := ⟨hqj, hp, w, lt_trans hwstar_pos hw_gt, hpw⟩
      have hm1 := (hwmax_ok j p hok_jp).2.1 w hpw
      have hm2 := hjp₀_max (j, p) (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨j, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩, hok_jp⟩)
      exact not_lt_of_ge (le_trans hm1 hm2) hw_gt
    have hge_all : ∀ j, e j • gaussVal h.1 wstar ≤ gaussVal (q j).1 wstar := by
      intro j; by_cases hqj : (q j).1 = 0; · simp [hqj]
      by_contra! hlt; obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (supportCand_nonempty (q j).2 hqj) (fun p ↦ (p.1 : ℚ) * wstar + p.2)
      rw [gaussVal, dite_eq_left ⟨(q j).2, hqj⟩, gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul] at hlt
      have hst : ∀ p' ∈ supportCand h.1, (p.1 : ℚ) * wstar + p.2 < e j * ((p'.1 : ℚ) * wstar + p'.2) := fun p' hp' ↦
        lt_of_lt_of_le (by rw [hpeq] at hlt; exact hlt) (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun p ↦ (p.1 : ℚ) * wstar + p.2) hp') (Nat.cast_nonneg _))
      have hgt : wstar < wmax j p := by
        simp only [wmax]; rw [dite_eq_left (hU_ne j p hqj hp)]
        exact (Finset.lt_inf'_iff _).mpr fun p' hp' ↦ (lt_div_iff₀ (sub_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hp').2))).mpr (by linarith only [hst p' (Finset.mem_filter.mp hp').1])
      have hm2 := hjp₀_max (j, p) (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨j, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩, ⟨hqj, hp, wstar, hwstar_pos, fun p' hp' ↦ le_of_lt (hst p' hp')⟩⟩)
      exact not_lt_of_ge hm2 hgt
    have heq₀ : gaussVal (q j₀).1 wstar = e j₀ • gaussVal h.1 wstar := by
      refine le_antisymm ?_ (hge_all j₀)
      obtain ⟨p', hp', hpeq'⟩ := Finset.exists_mem_eq_inf' (supportCand_nonempty h.2 hh_ne) (fun p ↦ (p.1 : ℚ) * wstar + p.2)
      have hvh : gaussVal h.1 wstar = ((p'.1 : ℚ) * wstar + p'.2 : ℚ) := by
        rw [gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, hpeq']
      have hq_le := gaussVal_le_of_coeff_ne_zero (q j₀).2 hwstar_pos (mem_supportCand_coeff_ne_zero (q j₀).2 hok₀.1 hok₀.2.1)
      have hmid : (((p₀.1 : ℚ) * wstar + p₀.2 : ℚ) : WithTop ℚ) ≤ e j₀ • gaussVal h.1 wstar := by
        rw [hvh, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
        exact (hwmax_ok j₀ p₀ hok₀).2.2 p' hp'
      exact le_trans hq_le hmid
    have hres : ∃ w : ℚ, 0 < w ∧ ∃ j : Fin M, (∀ j', e j' • gaussVal h.1 w ≤ gaussVal (q j').1 w) ∧
        gaussVal (q j).1 w = e j • gaussVal h.1 w ∧ (q j).1 ≠ 0 ∧
        (∀ j' w', w < w' → e j' • gaussVal h.1 w' < gaussVal (q j').1 w') :=
      ⟨wstar, hwstar_pos, j₀, hge_all, heq₀, hok₀.1, hstrict_gt⟩
    obtain ⟨w, hw_pos, j₁, h1, h2, h3, h4⟩ := hres
    refine ⟨w.num.toNat, w.den, Int.lt_toNat.mpr (Rat.num_pos.mpr hw_pos), w.pos, j₁, ?_⟩
    dsimp only; rw [← rat_eq_div_nat hw_pos]; exact ⟨h1, h2, h3, h4⟩

/-- **Case 2 `substLead` corollary:** at a Case 2 slope `w = r / s`, `d_h = (substLead r s hr hs h).order`,
`H_lead = weightPoly h r s d_h ≠ 0`, `Q_lead j₀ = weightPoly (q j₀) r s (e j₀ * d_h) ≠ 0`,
`(Q_lead j₀).coeff 0 = 0`, and all `substLead` coefficients of `q j` below `e j * d_h` vanish. -/
theorem newton_slope_case2_substLead {M : ℕ} (h : BivBounded K) (hh0 : h.1.constantCoeff = 1)
    (q : Fin M → BivBounded K) (hq0 : ∀ j, (q j).1.constantCoeff = 0) (e : Fin M → ℕ)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {j₀ : Fin M}
    (hle : ∀ j : Fin M, e j • gaussVal h.1 ((r : ℚ) / s) ≤ gaussVal (q j).1 ((r : ℚ) / s))
    (heq : gaussVal (q j₀).1 ((r : ℚ) / s) = e j₀ • gaussVal h.1 ((r : ℚ) / s))
    (hqj₀ : (q j₀).1 ≠ 0) :
    let d_h : ℤ := (substLead r s hr hs h).order
    let H_lead := weightPoly h r s d_h
    let Q_lead j := weightPoly (q j) r s ((e j : ℤ) * d_h)
    gaussVal h.1 ((r : ℚ) / s) = (((d_h : ℚ) / s : ℚ) : WithTop ℚ) ∧
    H_lead ≠ 0 ∧ (∀ j : Fin M, ∀ n < (e j : ℤ) * d_h, (substLead r s hr hs (q j)).coeff n = 0) ∧
    (substLead r s hr hs (q j₀)).order = (e j₀ : ℤ) * d_h ∧ Q_lead j₀ ≠ 0 ∧ (Q_lead j₀).coeff 0 = 0 := by
  have hh_ne : h.1 ≠ 0 := fun h0 ↦ by simp [h0] at hh0
  obtain ⟨d₀, hd₀⟩ := gaussVal_h_eq_d hh_ne (r := r) hs
  obtain ⟨hord_h, hH_ne, _⟩ := leadingPoly_subst h hh_ne hr hs hd₀
  have hd_eq : (substLead r s hr hs h).order = d₀ := hord_h
  have hdh : gaussVal h.1 ((r : ℚ) / s) = ((((substLead r s hr hs h).order : ℚ) / s : ℚ) : WithTop ℚ) := by
    rw [hd_eq]; exact hd₀
  have heq₀ : gaussVal (q j₀).1 ((r : ℚ) / s) = ((((e j₀ : ℤ) * (substLead r s hr hs h).order : ℤ) : ℚ) / s : ℚ) := by
    rw [heq, nsmul_gaussVal_eq_div s _ _ hdh]
  obtain ⟨hord_q, hQ_ne, _⟩ := leadingPoly_subst (q j₀) hqj₀ hr hs heq₀
  refine ⟨hdh, hd_eq ▸ hH_ne, fun j n hn ↦ substLead_coeff_eq_zero_of_lt (q j) hr hs ?_ hn, hord_q, hQ_ne, ?_⟩
  · refine le_trans ?_ (hle j); rw [nsmul_gaussVal_eq_div s _ _ hdh]
  · rw [weightPoly_coeff (q j₀) hr hs ((e j₀ : ℤ) * (substLead r s hr hs h).order) 0]
    split_ifs <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0 j₀]

/-- When `w = r / s` is also strictly maximal (`w < w' → e j • gaussVal h.1 w' < gaussVal (q j).1 w'`),
`Q_lead j₀` is not of the form `C c * H_lead ^ (e j₀)` (so `Q_lead j₀ / H_lead ^ (e j₀)` is nonconstant). -/
theorem newton_slope_case2_nonconst {M : ℕ} (h : BivBounded K) (hh0 : h.1.constantCoeff = 1)
    (q : Fin M → BivBounded K) (hq0 : ∀ j, (q j).1.constantCoeff = 0) (e : Fin M → ℕ)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {j₀ : Fin M}
    (hle : ∀ j : Fin M, e j • gaussVal h.1 ((r : ℚ) / s) ≤ gaussVal (q j).1 ((r : ℚ) / s))
    (heq : gaussVal (q j₀).1 ((r : ℚ) / s) = e j₀ • gaussVal h.1 ((r : ℚ) / s))
    (hqj₀ : (q j₀).1 ≠ 0)
    (hstrict : ∀ j : Fin M, ∀ w' : ℚ, (r : ℚ) / s < w' → e j • gaussVal h.1 w' < gaussVal (q j).1 w') :
    let d_h : ℤ := (substLead r s hr hs h).order
    let H_lead := weightPoly h r s d_h
    let Q_lead := weightPoly (q j₀) r s ((e j₀ : ℤ) * d_h)
    (∃ k : ℕ, H_lead.coeff k ≠ 0 ∧ (∀ i < k, H_lead.coeff i = 0) ∧ ∀ i ≤ e j₀ * k, Q_lead.coeff i = 0) ∧
    (∀ c : K, Q_lead ≠ Polynomial.C c * H_lead ^ (e j₀)) := by
  have hh_ne : h.1 ≠ 0 := fun h0 ↦ by simp [h0] at hh0
  obtain ⟨hdh, hH_ne, _, _, hQ_ne, _⟩ := newton_slope_case2_substLead h hh0 q hq0 e hr hs hle heq hqj₀
  let d_h : ℤ := (substLead r s hr hs h).order
  let H_lead := weightPoly h r s d_h; let Q_lead := weightPoly (q j₀) r s ((e j₀ : ℤ) * d_h)
  have hex_k : ∃ k : ℕ, H_lead.coeff k ≠ 0 := by by_contra! hall; exact hH_ne (by ext i; exact hall i)
  let k := Nat.find hex_k; have hk_ne := Nat.find_spec hex_k
  have hk_min : ∀ i < k, H_lead.coeff i = 0 := fun i hi ↦ not_not.mp (Nat.find_min hex_k hi)
  let w : ℚ := (r : ℚ) / s; have hw : 0 < w := by positivity
  have hs0 : (s : ℚ) ≠ 0 := by positivity
  have hsZ : (s : ℤ) ≠ 0 := by omega
  have hQ_le : ∀ i ≤ e j₀ * k, Q_lead.coeff i = 0 := fun i hi ↦ by
    by_contra hi_ne; rw [weightPoly_coeff (q j₀) hr hs ((e j₀ : ℤ) * d_h) i] at hi_ne; split_ifs at hi_ne with hdvd_i
    · rw [weightPoly_coeff h hr hs d_h k] at hk_ne; split_ifs at hk_ne with hdvd_k
      · let βi := ((e j₀ : ℤ) * d_h - (i : ℤ) * r) / s; let βk := (d_h - (k : ℤ) * r) / s
        have hrel_i : (i : ℚ) * w + βi = (e j₀ : ℚ) * d_h / s := by
          obtain ⟨qi, hqi⟩ := hdvd_i; rw [show βi = qi by simp only [βi, hqi]; exact Int.mul_ediv_cancel_left _ hsZ]
          have hqz : (i : ℚ) * r + s * qi = (e j₀ : ℚ) * d_h := by exact_mod_cast (by linarith only [hqi] : (i : ℤ) * r + s * qi = (e j₀ : ℤ) * d_h)
          simp only [w]; field_simp [hs0]; linarith only [hqz]
        have hrel_k : (k : ℚ) * w + βk = (d_h : ℚ) / s := by
          obtain ⟨qk, hqk⟩ := hdvd_k; rw [show βk = qk by simp only [βk, hqk]; exact Int.mul_ediv_cancel_left _ hsZ]
          have hqz : (k : ℚ) * r + s * qk = d_h := by exact_mod_cast (by linarith only [hqk] : (k : ℤ) * r + s * qk = d_h)
          simp only [w]; field_simp [hs0]; linarith only [hqz]
        have hdh' : gaussVal h.1 w = (((d_h : ℚ) / s : ℚ) : WithTop ℚ) := hdh
        let low := (supportCand h.1).filter fun p' ↦ p'.1 < k
        have hge_cand : ∀ p' ∈ supportCand h.1, (d_h : ℚ) / s ≤ (p'.1 : ℚ) * w + p'.2 := fun p' hp' ↦ by
          have hle' := gaussVal_le_of_coeff_ne_zero h.2 hw (mem_supportCand_coeff_ne_zero h.2 hh_ne hp')
          rw [hdh', WithTop.coe_le_coe] at hle'; exact hle'
        have hlow_gt : ∀ p' ∈ low, (d_h : ℚ) / s < (p'.1 : ℚ) * w + p'.2 := fun p' hp' ↦ by
          refine lt_of_le_of_ne (hge_cand p' (Finset.mem_filter.mp hp').1) fun heq' ↦ mem_supportCand_coeff_ne_zero h.2 hh_ne (Finset.mem_filter.mp hp').1 ?_
          have hrp : (p'.1 : ℤ) * r + p'.2 * s = d_h := by
            have hq := congrArg (· * (s : ℚ)) heq'; simp only [w] at hq
            rw [div_mul_cancel₀ _ hs0, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs0] at hq; exact_mod_cast hq.symm
          have hmin := hk_min p'.1 (Finset.mem_filter.mp hp').2
          rw [weightPoly_coeff h hr hs d_h p'.1, ite_eq_left ⟨p'.2, by linarith only [hrp]⟩,
            show (d_h - (p'.1 : ℤ) * r) / s = p'.2 by rw [show d_h - (p'.1 : ℤ) * r = (s : ℤ) * p'.2 by linarith only [hrp], Int.mul_ediv_cancel_left _ hsZ]] at hmin
          exact hmin
        let ε : ℚ := if hlow : low.Nonempty then min 1 (low.inf' hlow fun p' ↦ ((p'.1 : ℚ) * w + p'.2 - (d_h : ℚ) / s) / ((k : ℚ) - p'.1)) else 1
        have hε : 0 < ε := by
          dsimp only [ε]; split_ifs with hlow
          · exact lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun p' hp' ↦ div_pos (sub_pos.mpr (hlow_gt p' hp')) (sub_pos.mpr (Nat.cast_lt.mpr (Finset.mem_filter.mp hp').2)))
          · exact zero_lt_one
        have hvh_eps : (((k : ℚ) * (w + ε) + (βk : ℚ) : ℚ) : WithTop ℚ) ≤ gaussVal h.1 (w + ε) := by
          rw [gaussVal, dite_eq_left ⟨h.2, hh_ne⟩, WithTop.coe_le_coe]; refine Finset.le_inf' _ _ fun p' hp' ↦ ?_
          have hge' := hge_cand p' hp'
          by_cases hkp : k ≤ p'.1
          · have hkp' : (k : ℚ) ≤ p'.1 := Nat.cast_le.mpr hkp; nlinarith only [hge', hrel_k, hkp', hε]
          · have hp'l : p' ∈ low := Finset.mem_filter.mpr ⟨hp', not_le.mp hkp⟩
            have hε_le : ε ≤ ((p'.1 : ℚ) * w + p'.2 - (d_h : ℚ) / s) / ((k : ℚ) - p'.1) := by
              dsimp only [ε]; split_ifs with hlow
              · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hp'l)
              · exact absurd ⟨p', hp'l⟩ hlow
            linarith only [(le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr (not_le.mp hkp)))).mp hε_le, hrel_k]
        have hcontra : (((e j₀ : ℚ) * ((k : ℚ) * (w + ε) + (βk : ℚ)) : ℚ) : WithTop ℚ) < (((i : ℚ) * (w + ε) + (βi : ℚ) : ℚ) : WithTop ℚ) :=
          lt_of_le_of_lt (by rw [show (((e j₀ : ℚ) * ((k : ℚ) * (w + ε) + (βk : ℚ)) : ℚ) : WithTop ℚ) = e j₀ • (((k : ℚ) * (w + ε) + (βk : ℚ) : ℚ) : WithTop ℚ) by rw [← WithTop.coe_nsmul, nsmul_eq_mul]]; exact nsmul_le_nsmul_right hvh_eps _)
            (lt_of_lt_of_le (hstrict j₀ (w + ε) (lt_add_of_pos_right w hε)) (gaussVal_le_of_coeff_ne_zero (q j₀).2 (add_pos hw hε) hi_ne))
        rw [WithTop.coe_lt_coe] at hcontra; have hiq : (i : ℚ) ≤ (e j₀ : ℚ) * k := by exact_mod_cast hi
        have hrel_ek : (e j₀ : ℚ) * (k * w + βk) = (e j₀ : ℚ) * d_h / s := by rw [hrel_k]; ring
        nlinarith only [hcontra, hrel_i, hrel_ek, hiq, hε]
      · exact absurd rfl hk_ne
    · exact absurd rfl hi_ne
  refine ⟨⟨k, hk_ne, hk_min, hQ_le⟩, fun c hc ↦ ?_⟩
  have hpow_lt : ∀ m i, i < m * k → (H_lead ^ m).coeff i = 0 := fun m ↦ by
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi; rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have hxy' : xy.1 + xy.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; rw [Nat.succ_mul] at hi
      by_cases h2 : xy.2 < k
      · simp [hk_min xy.2 h2]
      · simp [ih xy.1 (by omega)]
  have hHpow : ∀ m, (H_lead ^ m).coeff (m * k) = (H_lead.coeff k) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.succ_mul, Polynomial.coeff_mul, Finset.sum_eq_single (m * k, k)]
      · rw [ih, pow_succ]
      · intro ab hab hne; have hab' : ab.1 + ab.2 = m * k + k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases h2 : ab.2 < k
        · simp [hk_min ab.2 h2]
        · simp [hpow_lt m ab.1 (by by_contra hge1; exact hne (Prod.ext (by omega) (by omega)))]
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : m * k + k = m * k + k)) hnot
  have h0 := congrArg (fun p : Polynomial K ↦ p.coeff (e j₀ * k)) hc; rw [hQ_le (e j₀ * k) le_rfl, Polynomial.coeff_C_mul, hHpow] at h0
  rw [(mul_eq_zero.mp h0.symm).resolve_right (pow_ne_zero _ hk_ne), map_zero, zero_mul] at hc; exact hQ_ne hc

/-- In Case 1, if `0 ≤ minTOrder h.1`, then `(q j).1 * (Ring.inverse h.1) ^ (e j)` lies in `K⟦t⟧⟦a⟧`. -/
theorem case1_div_mem_powerSeries {M : ℕ} (h : BivBounded K) (hh0 : h.1.constantCoeff = 1)
    (hh_nn : 0 ≤ minTOrder h.1) (q : Fin M → BivBounded K) (e : Fin M → ℕ)
    (hmin : ∀ j : Fin M, (q j).1 ≠ 0 → (e j : ℤ) * minTOrder h.1 ≤ minTOrder (q j).1) :
    ∀ j : Fin M, ∀ α : ℕ, ∀ β : ℤ, β < 0 → (((q j).1 * (Ring.inverse h.1) ^ (e j)).coeff α).coeff β = 0 := by
  rw [ringInverse_eq_invOfUnit hh0]
  have hinv_nn : ∀ α, ∀ β < 0, ((PowerSeries.invOfUnit h.1 1).coeff α).coeff β = 0 := fun α ↦ by
    induction α using Nat.strong_induction_on with
    | ind n ih =>
      intro β hβ; rw [PowerSeries.coeff_invOfUnit]; split_ifs with hn
      · simp [HahnSeries.coeff_one, ne_of_lt hβ]
      · simp only [Units.val_one, inv_one, neg_mul, one_mul, HahnSeries.coeff_neg, neg_eq_zero, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun ab _ ↦ ?_; split_ifs with hlt
        · rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_; obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
          have : 0 ≤ ij.1 := le_trans hh_nn (minTOrder_le_of_coeff_ne_zero h.2 h1); have : 0 ≤ ij.2 := not_lt.mp fun h2' ↦ h2 (ih ab.2 hlt ij.2 h2'); omega
        · simp
  have hpow_nn : ∀ n α, ∀ β < 0, (((PowerSeries.invOfUnit h.1 1) ^ n).coeff α).coeff β = 0 := fun n ↦ by
    induction n with
    | zero => intro α β hβ; by_cases hα : α = 0 <;> simp [PowerSeries.coeff_one, HahnSeries.coeff_one, hα, ne_of_lt hβ]
    | succ n ih =>
      intro α β hβ; rw [pow_succ, PowerSeries.coeff_mul, HahnSeries.coeff_sum]; refine Finset.sum_eq_zero fun ab _ ↦ ?_
      rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_; obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have : 0 ≤ ij.1 := not_lt.mp fun hlt ↦ h1 (ih ab.1 ij.1 hlt); have : 0 ≤ ij.2 := not_lt.mp fun hlt ↦ h2 (hinv_nn ab.2 ij.2 hlt); omega
  intro j α β hβ; by_cases hqj : (q j).1 = 0; · simp [hqj]
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]; refine Finset.sum_eq_zero fun ab _ ↦ ?_; rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_; obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
  have : 0 ≤ ij.1 := le_trans (mul_nonneg (Int.natCast_nonneg _) hh_nn) (le_trans (hmin j hqj) (minTOrder_le_of_coeff_ne_zero (q j).2 h1))
  have : 0 ≤ ij.2 := not_lt.mp fun hlt ↦ h2 (hpow_nn (e j) ab.2 ij.2 hlt); omega

/-- Characterization of Case 1 when `0 ≤ minTOrder h.1`: `e j • gaussVal h.1 w ≤ gaussVal (q j).1 w`
for all `w > 0` iff `(q j).1 * (Ring.inverse h.1) ^ (e j) ∈ K⟦t⟧⟦a⟧`. -/
theorem case1_gaussVal_iff_mem_powerSeries {M : ℕ} (h : BivBounded K) (hh0 : h.1.constantCoeff = 1)
    (hh_nn : 0 ≤ minTOrder h.1) (q : Fin M → BivBounded K) (e : Fin M → ℕ) :
    (∀ j : Fin M, ∀ w : ℚ, 0 < w → e j • gaussVal h.1 w ≤ gaussVal (q j).1 w) ↔
    (∀ j : Fin M, ∀ α : ℕ, ∀ β : ℤ, β < 0 → (((q j).1 * (Ring.inverse h.1) ^ (e j)).coeff α).coeff β = 0) := by
  have hh_ne : h.1 ≠ 0 := fun h0 ↦ by simp [h0] at hh0
  have hmin0 : minTOrder h.1 = 0 :=
    le_antisymm (minTOrder_le_of_coeff_ne_zero h.2 (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0]; simp)) hh_nn
  have hgv0 : ∀ w : ℚ, 0 < w → gaussVal h.1 w = 0 := fun w hw ↦ by
    refine le_antisymm ?_ ?_
    · simpa using gaussVal_le_of_coeff_ne_zero h.2 hw (α := 0) (β := 0) (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0]; simp)
    · rw [gaussVal, dite_eq_left ⟨h.2, hh_ne⟩]; change ((0 : ℚ) : WithTop ℚ) ≤ _; rw [WithTop.coe_le_coe]
      refine Finset.le_inf' _ _ fun p hp ↦ ?_
      have hp_nn : (0 : ℚ) ≤ p.2 := Int.cast_nonneg (le_trans hh_nn (minTOrder_le_of_coeff_ne_zero h.2 (mem_supportCand_coeff_ne_zero h.2 hh_ne hp)))
      nlinarith [show (0 : ℚ) ≤ p.1 from Nat.cast_nonneg _]
  constructor
  · intro hle
    refine case1_div_mem_powerSeries h hh0 hh_nn q e fun j hqj ↦ ?_
    rw [hmin0, mul_zero]; obtain ⟨α, hα⟩ := exists_coeff_minTOrder_ne_zero (q j).2 hqj
    let w : ℚ := 1 / ((α : ℚ) + 1); have hw : 0 < w := by positivity
    have h1 := le_trans (by rw [hgv0 w hw, nsmul_zero]) (le_trans (hle j w hw) (gaussVal_le_of_coeff_ne_zero (q j).2 hw hα))
    change ((0 : ℚ) : WithTop ℚ) ≤ _ at h1; rw [WithTop.coe_le_coe] at h1
    have h2 : (α : ℚ) * w < 1 := by simp only [w, mul_one_div]; rw [div_lt_one (by positivity)]; linarith
    have hltq : (-1 : ℚ) < minTOrder (q j).1 := by linarith
    have hltz : (-1 : ℤ) < minTOrder (q j).1 := Int.cast_lt (R := ℚ).mp hltq
    omega
  · intro hmem j w hw
    let s : PowerSeries (LaurentSeries K) := (q j).1 * (Ring.inverse h.1) ^ (e j)
    have hs_biv : HasBoundedTOrder s := ⟨0, hmem j⟩
    have hmul : (q j).1 = s * h.1 ^ (e j) := by
      have hu : Ring.inverse h.1 * h.1 = 1 := by rw [ringInverse_eq_invOfUnit hh0, PowerSeries.invOfUnit_mul h.1 1 hh0]
      simp only [s, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    by_cases hs0 : s = 0
    · simp [hmul, hs0]
    · rw [hmul, gaussVal_mul hs_biv (h.2.pow (e j)) hw, gaussVal_pow h.2 hw (e j)]
      have hs_nn : (0 : WithTop ℚ) ≤ gaussVal s w := by
        obtain ⟨α, β, hne, heq⟩ := exists_coeff_eq_gaussVal hs_biv hs0 w
        change ((0 : ℚ) : WithTop ℚ) ≤ _; rw [heq, WithTop.coe_le_coe]
        have hβ : (0 : ℚ) ≤ β := Int.cast_nonneg (not_lt.mp fun hlt ↦ hne (hmem j α β hlt))
        nlinarith [show (0 : ℚ) ≤ α from Nat.cast_nonneg _]
      calc e j • gaussVal h.1 w = 0 + e j • gaussVal h.1 w := (zero_add _).symm
        _ ≤ gaussVal s w + e j • gaussVal h.1 w := add_le_add hs_nn le_rfl

end NewtonSlopeDichotomy

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
