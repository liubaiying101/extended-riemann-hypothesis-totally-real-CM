module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesBasic
import Mathlib.Tactic.Lemma

/-!
# `atImInfty` limit of `thetaAdelic`

Proves `Tendsto (thetaAdelic D Φ) atImInfty (𝓝 (Φ 0))` for all `Φ ∈ TestFn F (m + m)`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn boxIndicator boxIndicator_mem_TestFn
  exists_eq_sum_boxIndicator)

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma tendsto_atImInfty_thetaAdelic_box {m p : ℕ} (D : ThetaLatticeData m p F)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : Fin (m + m) → F) :
    Tendsto (thetaAdelic D (boxIndicator I x₀)) atImInfty (𝓝 (boxIndicator I x₀ 0)) := by
  let g (y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : HilbertHalfSpace F) : ℂ :=
    eF (Q_mat D.G (x₀ + fun i ↦ (y i : F))) z
  let tail (y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : HilbertHalfSpace F) : ℂ :=
    if x₀ + (fun i ↦ (y i : F)) = 0 then 0 else g y z
  have hsum_g (z) : Summable fun y ↦ g y z := by
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ (z w).im
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
    exact Summable.of_norm_bounded (summable_exp_latD D x₀ I hδ) fun y ↦
      norm_eF_Q_mat_le D fun w ↦ Finset.inf'_le (fun v ↦ (z v).im) (Finset.mem_univ w)
  have hsplit (z : HilbertHalfSpace F) :
      thetaAdelic D (boxIndicator I x₀) z = boxIndicator I x₀ 0 + ∑' y, tail y z := by
    rw [thetaAdelic_box_eq]
    by_cases h0 : ∃ y₀ : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F),
        x₀ + (fun i ↦ (y₀ i : F)) = 0
    · obtain ⟨y₀, hy₀⟩ := h0
      have hbox0 : boxIndicator I x₀ 0 = 1 := by
        have hzero : (0 : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = diagVec 0 := by ext i; simp [diagVec]
        rw [hzero, boxIndicator_diagVec_eq_ite, ite_eq_left_iff.mpr fun hn ↦ absurd (fun i ↦ ?_) hn]
        have hi : (0 : Fin (m + m) → F) i - x₀ i = (y₀ i : F) := by
          have := congrFun hy₀ i
          simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
          rw [zero_sub]
          exact (eq_neg_of_add_eq_zero_right this).symm
        rw [hi]; exact (y₀ i).2
      have heq_y0 (y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F)) :
          (x₀ + fun i ↦ (y i : F)) = 0 ↔ y = y₀ := by
        refine ⟨fun h ↦ funext fun i ↦ Subtype.ext ?_, fun h ↦ h ▸ hy₀⟩
        have h1 := congrFun h i; have h2 := congrFun hy₀ i
        simp only [Pi.add_apply] at h1 h2; linear_combination h1 - h2
      have htail : (fun y ↦ tail y z) = fun y ↦ if y = y₀ then 0 else g y z := by
        ext y; simp only [tail, heq_y0]
      have hgy₀ : g y₀ z = 1 := by
        have hQ0 : Q_mat D.G (x₀ + fun i ↦ (y₀ i : F)) = 0 := by rw [hy₀]; simp [Q_mat]
        simp [g, hQ0, eF]
      rw [(hsum_g z).tsum_eq_add_tsum_ite y₀, hbox0, htail, hgy₀]
    · push Not at h0
      have hbox0 : boxIndicator I x₀ 0 = 0 := by
        have hzero : (0 : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = diagVec 0 := by ext i; simp [diagVec]
        rw [hzero, boxIndicator_diagVec_eq_ite, ite_eq_right_iff.mpr fun hmem ↦ False.elim <|
          h0 (fun i ↦ ⟨-x₀ i, by simpa using hmem i⟩) (funext fun i ↦ by simp)]
      have htail : (fun y ↦ tail y z) = fun y ↦ g y z :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (h0 y)
      rw [hbox0, zero_add, htail]
  rw [show thetaAdelic D (boxIndicator I x₀) = fun z ↦ boxIndicator I x₀ 0 + ∑' y, tail y z from
    funext hsplit]
  suffices htail_lim : Tendsto (fun z ↦ ∑' y, tail y z) atImInfty (𝓝 0) by
    simpa using tendsto_const_nhds.add htail_lim
  have hsum1 := summable_exp_latD D x₀ I zero_lt_one
  let S_fin : Set (Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F)) :=
    {y | Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * 1 * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2)}
  have hS_finite : S_fin.Finite := by
    have hlt := hsum1.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-Real.pi)))
    exact (Filter.eventually_cofinite.mp hlt).subset fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢; exact hy
  let S0 : Finset (Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F)) :=
    hS_finite.toFinset.filter fun y ↦ x₀ + (fun i ↦ (y i : F)) ≠ 0
  let c_min : ℝ :=
    if hne : S0.Nonempty then min 1 (S0.inf' hne fun y ↦ ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2)
    else 1
  have hc_pos : 0 < c_min := by
    dsimp [c_min]
    split_ifs with hne
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun y hy ↦ ?_)
      have hne0 : x₀ + (fun i ↦ (y i : F)) ≠ 0 := (Finset.mem_filter.mp hy).2
      have hneLat : toLat D (x₀ + fun i ↦ (y i : F)) ≠ 0 := fun h0 ↦ hne0 <| toLat_injective D <| by
        rw [h0, toLat, show sigmaLat (0 : Fin (m + m) → F) = 0 from by ext q; simp [sigmaLat],
          map_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr hneLat)
    · exact zero_lt_one
  have hc_le (y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F))
      (hy : x₀ + (fun i ↦ (y i : F)) ≠ 0) :
      c_min ≤ ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2 := by
    by_cases hyS : y ∈ S0
    · dsimp [c_min]
      split_ifs with hne
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hyS)
      · exact absurd ⟨y, hyS⟩ hne
    · have hyS' : y ∉ S_fin := fun h ↦
        hyS (Finset.mem_filter.mpr ⟨hS_finite.mem_toFinset.mpr h, hy⟩)
      simp only [S_fin, Set.mem_ofPred_eq, not_le, Real.exp_lt_exp] at hyS'
      have hge1 : (1 : ℝ) ≤ ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2 := by
        have hlt : Real.pi * 1 < Real.pi * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2 := by linarith
        exact (lt_of_mul_lt_mul_left hlt Real.pi_pos.le).le
      dsimp [c_min]
      split_ifs
      · exact (min_le_left _ _).trans hge1
      · exact hge1
  let C : ℝ := ∑' y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F),
    Real.exp (-Real.pi * 1 * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2)
  have hC : 0 ≤ C := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have htend : Tendsto (fun M : ℝ ↦ Real.exp (-Real.pi * (M - 1) * c_min) * C) atTop (𝓝 0) := by
    have hfn : (fun M : ℝ ↦ Real.exp (-Real.pi * (M - 1) * c_min) * C) =
        fun M ↦ Real.exp (c_min * (-Real.pi * (M + (-1 : ℝ)))) * C := by
      ext M; congr 2; ring
    rw [hfn]
    simpa using
      (Real.tendsto_exp_atBot.comp <| Filter.Tendsto.const_mul_atBot hc_pos <|
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).mul_const C
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hε)
  let M : ℝ := max 1 M₀
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici M,
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop M, fun z hz ↦ ?_⟩
  have hzM : ∀ w : InfinitePlace F, M ≤ (z w).im := fun w ↦ hz w (Set.mem_univ w)
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hnorm_bd (y) : ‖tail y z‖ ≤
      Real.exp (-Real.pi * (M - 1) * c_min) *
        Real.exp (-Real.pi * 1 * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2) := by
    by_cases hy0 : x₀ + (fun i ↦ (y i : F)) = 0
    · simp only [tail, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · simp only [tail, ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
      refine (norm_eF_Q_mat_le D hzM).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hc := hc_le y hy0
      have h1 : (M - 1) * c_min ≤ (M - 1) * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hM1)
      have h2 : Real.pi * ((M - 1) * c_min + 1 * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2) ≤
          Real.pi * (M * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
        linarith
      linarith
  have hsum_tail : Summable fun y ↦ ‖tail y z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_bd (hsum1.mul_left _)
  change dist (∑' y, tail y z) 0 < ε
  rw [dist_zero_right]
  have h_le1 : ‖∑' y, tail y z‖ ≤ ∑' y, ‖tail y z‖ := norm_tsum_le_tsum_norm hsum_tail
  have h_le2 : (∑' y, ‖tail y z‖) ≤ Real.exp (-Real.pi * (M - 1) * c_min) * C := by
    have hmul : (∑' y : Fin (m + m) → (I : FractionalIdeal (𝓞 F)⁰ F),
        Real.exp (-Real.pi * (M - 1) * c_min) *
          Real.exp (-Real.pi * 1 * ‖toLat D (x₀ + fun i ↦ (y i : F))‖ ^ 2)) =
        Real.exp (-Real.pi * (M - 1) * c_min) * C := tsum_mul_left
    exact (hsum_tail.tsum_le_tsum hnorm_bd (hsum1.mul_left _)).trans_eq hmul
  have h_lt : Real.exp (-Real.pi * (M - 1) * c_min) * C < ε := by
    have h1 := hM₀ M (le_max_right 1 M₀)
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hC)] using h1
  exact (h_le1.trans h_le2).trans_lt h_lt

theorem tendsto_atImInfty_thetaAdelic {m p : ℕ} (D : ThetaLatticeData m p F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    Tendsto (thetaAdelic D Φ) atImInfty (𝓝 (Φ 0)) := by
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΦ
  have hfn : Φ = ∑ b ∈ s, c b • boxIndicator I b := by
    ext x; simp [Finset.sum_apply, hc x]
  have hsum_fn : (∑ b ∈ s, thetaAdelic D (c b • boxIndicator I b)) =
      fun z ↦ ∑ b ∈ s, c b * thetaAdelic D (boxIndicator I b) z := by
    ext z; simp only [Finset.sum_apply, thetaAdelic_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfn, thetaAdelic_sum D s _ fun b _ ↦ Submodule.smul_mem _ _ (boxIndicator_mem_TestFn I b),
    hsum_fn]
  clear hc hfn hsum_fn
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert b s hb ih =>
    simpa only [Finset.sum_insert hb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using
      ((tendsto_atImInfty_thetaAdelic_box D I b).const_mul (c b)).add ih

end Lib.HilbertModularForms.Silliman.ThetaGeneric
