module

public import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspSum1
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Twisted Shimizu Lemma 5 (Part 2): Hyperplane `s`-integral (`QuadTwistedCuspSum2`) -/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

private lemma qtc_pair_cosh_slice_le {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (τ₀ : InfinitePlace F) {q : ℝ} (hq : (1 : ℝ) / 2 ≤ q) (lam : InfinitePlace F → ℝ) (w : ℝ) :
    ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, ENNReal.ofReal (Real.exp (-2 * ∑ τ, hyperplaneParam τ₀ (w, s) τ) *
        ∏ τ : InfinitePlace F, ((Real.exp (hyperplaneParam τ₀ (w, s) τ + lam τ)) ^ 2 + 1) ^ (-q) *
          ((Real.exp (hyperplaneParam τ₀ (w, s) τ - lam τ)) ^ 2 + 1) ^ (-q)) ∂volume ≤
      ENNReal.ofReal ((2 / (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ)))) ^ (Fintype.card (InfinitePlace F) - 1) *
        (∏ τ, Real.exp (-2 * q * (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |lam τ|)) *
        Real.exp (-qtcGamma (Fintype.card (InfinitePlace F)) q * w)) := by
  have hg_pos : (0 : ℝ) < Fintype.card (InfinitePlace F) := Nat.cast_pos.mpr Fintype.card_pos
  have hε_pos : (0 : ℝ) < 1 / (4 * (Fintype.card (InfinitePlace F) : ℝ)) := by positivity
  have hm_σ : ∀ (_σ : {τ : InfinitePlace F // τ ≠ τ₀}), Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |w / (Fintype.card (InfinitePlace F) : ℝ) + u|)) := fun _ ↦ by fun_prop
  have h1d : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |w / (Fintype.card (InfinitePlace F) : ℝ) + u|)) ∂volume ≤ ENNReal.ofReal (2 / (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ)))) :=
    ((MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (w / (Fintype.card (InfinitePlace F) : ℝ))).lintegral_comp_emb
      (MeasurableEquiv.addLeft _).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |u|)))).trans_le (lintegral_exp_neg_abs_le_QTCS hε_pos)
  have hmeas_prod : Measurable fun s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ ↦ ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, ENNReal.ofReal (Real.exp (-(1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |w / (Fintype.card (InfinitePlace F) : ℝ) + s σ|)) :=
    Finset.measurable_prod Finset.univ fun σ _ ↦ (hm_σ σ).comp (measurable_pi_apply σ)
  have step1 := lintegral_mono (μ := (volume : Measure ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ))) fun s ↦ pair_cosh_hp_QTCS τ₀ hq lam w s
  rw [lintegral_const_mul _ hmeas_prod, lintegral_pi_prod _ hm_σ] at step1
  have step3 : ∏ _σ : {τ : InfinitePlace F // τ ≠ τ₀}, ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |w / (Fintype.card (InfinitePlace F) : ℝ) + u|)) ∂volume ≤
      ENNReal.ofReal ((2 / (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ)))) ^ (Fintype.card (InfinitePlace F) - 1)) := by
    refine (Finset.prod_le_prod fun _ _ ↦ h1d).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, show Fintype.card {x : InfinitePlace F // x = τ₀} = 1 from Fintype.card_unique, ← ENNReal.ofReal_pow (by positivity)]
  refine step1.trans ((mul_le_mul_of_nonneg_left step3 bot_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_comm, ← mul_assoc]

private lemma lintegral_pair_cosh_tail_le_QTCS2 {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (τ₀ : InfinitePlace F) {q : ℝ} (hq : (1 : ℝ) / 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a_c : ℝ) (lam : InfinitePlace F → ℝ),
      ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) *
        ∏ τ : InfinitePlace F, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q)) ∂volume ≤
      ENNReal.ofReal (C * Real.exp (-qtcGamma (Fintype.card (InfinitePlace F)) q * a_c) *
        ∏ τ : InfinitePlace F, Real.exp (-2 * q * (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |lam τ|)) := by
  let g := Fintype.card (InfinitePlace F); let α : ℝ := 1 / (4 * (g : ℝ)); let γ : ℝ := qtcGamma g q
  have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr Fintype.card_pos; have hg_pos : (0 : ℝ) < g := by linarith
  let ε : ℝ := 1 / (4 * (g : ℝ)); have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hγ_pos : 0 < γ := by have hαle : α ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith); dsimp [γ, qtcGamma] at *; nlinarith
  let I₀ := ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-γ * u)) ∂volume
  have hI₀_lt : I₀ < ⊤ := lintegral_exp_neg_Ioi_lt_top hγ_pos 0
  refine ⟨(2 / ε) ^ (g - 1) * (I₀.toReal + 1), by positivity, fun a_c lam ↦ ?_⟩
  let S_a : Set (InfinitePlace F → ℝ) := {t | a_c < ∑ τ, t τ}
  have hS_a : MeasurableSet S_a := measurableSet_lt measurable_const (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ)
  let F_t (t : InfinitePlace F → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) *
    ∏ τ : InfinitePlace F, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q))
  have hF_meas : Measurable F_t := by
    have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q) := by fun_prop
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hsum_hp (w : ℝ) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) : ∑ τ : InfinitePlace F, hyperplaneParam τ₀ (w, s) τ = w := by
    simp only [hyperplaneParam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have heq : ∑ τ ∈ Finset.univ.erase τ₀, extZeroSum τ₀ s τ = ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, s σ :=
      Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun σ _ ↦ ⟨σ.1, Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩, rfl⟩)
        (fun τ hτ ↦ by simp [extZeroSum, (Finset.mem_erase.mp hτ).1])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀), heq]
    simp only [extZeroSum, ↓reduceDIte, neg_add_cancel, add_zero]
    change (g : ℝ) * (w / (g : ℝ)) = w; field_simp [hg_pos.ne']
  rw [← lintegral_indicator hS_a F_t, lintegral_hyperplaneParam τ₀ (hF_meas.indicator hS_a)]
  have hw_eq : (∫⁻ w : ℝ, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, S_a.indicator F_t (hyperplaneParam τ₀ (w, s)) ∂volume ∂volume) =
      ∫⁻ w in Set.Ioi a_c, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, F_t (hyperplaneParam τ₀ (w, s)) ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun w ↦ ?_
    by_cases hw : a_c < w
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]; exact lintegral_congr fun s ↦ Set.indicator_of_mem (by change a_c < ∑ τ, hyperplaneParam τ₀ (w, s) τ; rw [hsum_hp]; exact hw) F_t
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hw)]
      simp_rw [show ∀ s, S_a.indicator F_t (hyperplaneParam τ₀ (w, s)) = 0 from fun s ↦
        Set.indicator_of_notMem (fun hmem ↦ hw (hsum_hp w s ▸ hmem)) F_t]; simp
  rw [hw_eq]; dsimp only [F_t]
  refine (setLIntegral_mono' measurableSet_Ioi fun w _ ↦ qtc_pair_cosh_slice_le τ₀ hq lam w).trans ?_
  calc ∫⁻ w in Set.Ioi a_c, ENNReal.ofReal ((2 / ε) ^ (g - 1) * (∏ τ, Real.exp (-2 * q * α * |lam τ|)) * Real.exp (-γ * w)) ∂volume
      = ENNReal.ofReal ((2 / ε) ^ (g - 1) * (∏ τ, Real.exp (-2 * q * α * |lam τ|))) * ∫⁻ w in Set.Ioi a_c, ENNReal.ofReal (Real.exp (-γ * w)) ∂volume := by
        have hC0 : 0 ≤ (2 / ε) ^ (g - 1) * (∏ τ, Real.exp (-2 * q * α * |lam τ|)) := mul_nonneg (pow_nonneg (by positivity) _) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        simp_rw [ENNReal.ofReal_mul hC0]; exact lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal ((2 / ε) ^ (g - 1) * (∏ τ, Real.exp (-2 * q * α * |lam τ|))) * (ENNReal.ofReal (Real.exp (-γ * a_c)) * ENNReal.ofReal I₀.toReal) := by
        rw [ENNReal.ofReal_toReal hI₀_lt.ne]; congr 1
        have hmp := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a_c).setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft a_c).measurableEmbedding (fun w : ℝ ↦ ENNReal.ofReal (Real.exp (-γ * w))) (Set.Ioi a_c)
        rw [show (fun x ↦ a_c + x) ⁻¹' Set.Ioi a_c = Set.Ioi (0 : ℝ) by ext u; exact lt_add_iff_pos_right a_c] at hmp; rw [← hmp]
        simp_rw [show ∀ u : ℝ, ENNReal.ofReal (Real.exp (-γ * (a_c + u))) = ENNReal.ofReal (Real.exp (-γ * a_c)) * ENNReal.ofReal (Real.exp (-γ * u)) from fun u ↦ by rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]]
        exact lintegral_const_mul _ (by fun_prop)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
        have hI : I₀.toReal ≤ I₀.toReal + 1 := by linarith
        have hnn : 0 ≤ (2 / ε) ^ (g - 1) * ∏ τ, Real.exp (-2 * q * α * |lam τ|) := mul_nonneg (pow_nonneg (by positivity) _) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le) hnn).trans_eq (by dsimp [γ, α, g]; ring)

private def qtcSgn (F : Type) [Field F] [NumberField F] [Algebra F New.Ω] (d : ℕ) (w : InfinitePlace (quadExtField F d)) : ℝ :=
  if w = quadPlaceSection F d (w.comap (algebraMap F (quadExtField F d))) then 1 else -1

private def qtcGW (F : Type) [Field F] [NumberField F] [Algebra F New.Ω] (d : ℕ)
    (lam : InfinitePlace F → ℝ) (e c : ℝ) (w : InfinitePlace (quadExtField F d)) (t : InfinitePlace F → ℝ) : ℝ :=
  c * ((Real.exp (t (w.comap (algebraMap F (quadExtField F d))) + qtcSgn F d w * lam (w.comap (algebraMap F (quadExtField F d))))) ^ 2 + 1) ^ e

private lemma qtcSgn_sec {F : Type} [Field F] [NumberField F] [Algebra F New.Ω] (d : ℕ) [NumberField.IsTotallyReal (quadExtField F d)] [NumberField.IsTotallyReal F] (τ : InfinitePlace F) :
    qtcSgn F d (quadPlaceSection F d τ) = 1 := by dsimp [qtcSgn]; rw [comap_quadPlaceSection]; simp

private lemma qtcSgn_sig {F : Type} [Field F] [NumberField F] [Algebra F New.Ω] {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] [NumberField.IsTotallyReal F]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (τ : InfinitePlace F) :
    qtcSgn F d (quadSigmaInfPlace F d (quadPlaceSection F d τ)) = -1 := by
  dsimp [qtcSgn]; rw [comap_quadSigmaInfPlace, comap_quadPlaceSection]; split_ifs with h <;> [exact absurd h (quadSigmaInfPlace_ne F h2 hσ _); rfl]

private lemma qtc_subset_pt_le {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] [NumberField.IsTotallyReal F]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℕ} (_hk : 3 ≤ k) {q p R D_S : ℝ} (hR_pos : 0 < R) (hp : p = ((k : ℝ) - 1) / 2)
    {D : quadExtField F d} (hD_emb : ∀ w : InfinitePlace (quadExtField F d), 0 < realEmb w D)
    (lam : InfinitePlace F → ℝ) (S : Finset (InfinitePlace (quadExtField F d)))
    (hq_eq : q = if S = Finset.univ then ((k : ℝ) - 1) / 2 else ((k : ℝ) - 1) / 2 - 1 / 2)
    (hD_S : D_S = (∏ w ∈ S, (realEmb w D) ^ ((1 : ℝ) / 2)) * (∏ w ∈ Finset.univ \ S, realEmb w D))
    (t : InfinitePlace F → ℝ) :
    Real.exp (-2 * ∑ τ, t τ) * ((∏ w ∈ S, qtcGW F d lam (-p) ((realEmb w D) ^ ((1 : ℝ) / 2)) w t) *
        (∏ w ∈ Finset.univ \ S, qtcGW F d lam (-(p - 1 / 2)) (R⁻¹ * realEmb w D) w t)) ≤
      D_S * R ^ (-((Finset.univ \ S).card : ℝ)) * (Real.exp (-2 * ∑ τ, t τ) * ∏ τ : InfinitePlace F,
        ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q)) := by
  let H (w : InfinitePlace (quadExtField F d)) : ℝ := (Real.exp (t (w.comap (algebraMap F (quadExtField F d))) + qtcSgn F d w * lam (w.comap (algebraMap F (quadExtField F d))))) ^ 2 + 1
  have hH_ge w : 1 ≤ H w := by dsimp [H]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hS_le : ∏ w ∈ S, qtcGW F d lam (-p) ((realEmb w D) ^ ((1 : ℝ) / 2)) w t ≤ (∏ w ∈ S, (realEmb w D) ^ ((1 : ℝ) / 2)) * ∏ w ∈ S, H w ^ (-q) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_le_prod₀ (fun w _ ↦ by have := hD_emb w; dsimp [qtcGW]; positivity) fun w _ ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hH_ge w) (by rw [hp, hq_eq]; split_ifs <;> linarith)) (by have := hD_emb w; positivity)
  have hSc_le : ∏ w ∈ Finset.univ \ S, qtcGW F d lam (-(p - 1 / 2)) (R⁻¹ * realEmb w D) w t ≤
      R ^ (-((Finset.univ \ S).card : ℝ)) * (∏ w ∈ Finset.univ \ S, realEmb w D) * ∏ w ∈ Finset.univ \ S, H w ^ (-q) := by
    have h1 : ∏ w ∈ Finset.univ \ S, qtcGW F d lam (-(p - 1 / 2)) (R⁻¹ * realEmb w D) w t =
        R ^ (-((Finset.univ \ S).card : ℝ)) * (∏ w ∈ Finset.univ \ S, realEmb w D) * ∏ w ∈ Finset.univ \ S, H w ^ (-(p - 1 / 2)) := by
      simp only [qtcGW, H, Finset.prod_mul_distrib, Finset.prod_const, ← Real.rpow_natCast R⁻¹ _, Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, mul_assoc]
    rw [h1]; refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w _ ↦ Real.rpow_nonneg (by have := hH_ge w; linarith) _) fun w hw ↦
      Real.rpow_le_rpow_of_exponent_le (hH_ge w) (by have hneS : S ≠ Finset.univ := fun h0 ↦ by simp [h0] at hw
                                                     rw [hp, hq_eq]; split_ifs <;> [contradiction; rfl]))
      (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Finset.prod_nonneg fun w _ ↦ (hD_emb w).le))
  have hH_pair : (∏ w ∈ S, H w ^ (-q)) * (∏ w ∈ Finset.univ \ S, H w ^ (-q)) =
      ∏ τ : InfinitePlace F, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S),
      ← (quadPlacePairEquiv F h2 hσ).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    dsimp [H]; simp only [comap_quadPlaceSection, comap_quadSigmaInfPlace, qtcSgn_sec, qtcSgn_sig h2 hσ, one_mul, neg_one_mul, ← sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hS_le hSc_le (Finset.prod_nonneg fun w _ ↦ by have := hD_emb w; dsimp [qtcGW]; positivity)
    (mul_nonneg (Finset.prod_nonneg fun w _ ↦ Real.rpow_nonneg (hD_emb w).le _) (Finset.prod_nonneg fun _ _ ↦ by positivity))) (Real.exp_pos _).le).trans_eq ?_
  have hr (a b c d e f : ℝ) : a * ((b * c) * (d * e * f)) = (b * e) * d * (a * (c * f)) := by ring
  rw [hr, ← hD_S, hH_pair]

private lemma quadTwisted_subset_term_le {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] [NumberField.IsTotallyReal F]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℕ} (hk : 3 ≤ k) {T Cσ a₀ q C_t a_c C_lam : ℝ} (hT : 0 < T) (hCσ : 0 < Cσ) (ha₀ : 0 < a₀) (hC_t : 0 < C_t) (_hC_lam : 0 < C_lam)
    {D c_val : quadExtField F d} (hD_emb : ∀ w : InfinitePlace (quadExtField F d), 0 < realEmb w D)
    (hND_pos : 0 < (Algebra.norm ℚ D : ℝ)) (hc_norm_pos : 0 < |(Algebra.norm ℚ c_val : ℝ)|) (hc_norm_ge : a₀ ≤ |(Algebra.norm ℚ c_val : ℝ)|)
    (lam : InfinitePlace F → ℝ)
    (ha_c_exp : Real.exp (-2 * a_c) = (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ))
    (htail : ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ},
      ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ τ : InfinitePlace F,
        ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q)) ∂volume ≤
      ENNReal.ofReal (C_t * Real.exp (-qtcGamma (Fintype.card (InfinitePlace F)) q * a_c) *
        ∏ τ : InfinitePlace F, Real.exp (-2 * q * (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |lam τ|)))
    (hlam_le : ∏ τ : InfinitePlace F, Real.exp (-2 * q * (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |lam τ|) ≤
      C_lam * ∏ τ : InfinitePlace F, Real.exp (-(1 / (8 * (Fintype.card (InfinitePlace F) : ℝ))) *
        |Real.log (|realEmb (quadPlaceSection F d τ) c_val| / |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) c_val|)|))
    (S : Finset (InfinitePlace (quadExtField F d))) {δ θ p R γ D_S expDiff C_S : ℝ}
    (hq_eq : q = if S = Finset.univ then ((k : ℝ) - 1) / 2 else ((k : ℝ) - 1) / 2 - 1 / 2)
    (hδ : δ = 1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) (hθ : θ = 1 / (8 * (Fintype.card (InfinitePlace F) : ℝ)))
    (hp : p = ((k : ℝ) - 1) / 2) (hR : R = |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (Fintype.card (InfinitePlace (quadExtField F d)) : ℝ)))
    (hγ : γ = qtcGamma (Fintype.card (InfinitePlace F)) q) (hD_S : D_S = (∏ w ∈ S, (realEmb w D) ^ ((1 : ℝ) / 2)) * (∏ w ∈ Finset.univ \ S, realEmb w D))
    (hexpDiff : expDiff = -((Finset.univ \ S).card : ℝ) / (Fintype.card (InfinitePlace (quadExtField F d)) : ℝ) - γ / 2 - (-(2 + δ)))
    (hC_S : C_S = D_S * (Algebra.norm ℚ D : ℝ) ^ (-(1 : ℝ) / 2) * C_t * C_lam * (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-γ / 2) * (1 + a₀ ^ expDiff)) :
    (∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ},
      ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ((∏ w ∈ S, qtcGW F d lam (-p) ((realEmb w D) ^ ((1 : ℝ) / 2)) w t) *
        (∏ w ∈ Finset.univ \ S, qtcGW F d lam (-(p - 1 / 2)) (R⁻¹ * realEmb w D) w t))) ∂volume) ≤
    ENNReal.ofReal (C_S * (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) *
      |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) * ∏ τ : InfinitePlace F, Real.exp (-θ *
        |Real.log (|realEmb (quadPlaceSection F d τ) c_val| / |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) c_val|)|)) := by
  let F₀ := quadExtField F d; let g := Fintype.card (InfinitePlace F); let g₀ := Fintype.card (InfinitePlace F₀)
  let ePair := quadPlacePairEquiv F h2 hσ; have hg₀_eq : g₀ = 2 * g := by dsimp [g₀, g]; rw [← Fintype.card_congr ePair, Fintype.card_sum, two_mul]
  have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr Fintype.card_pos; have hg_pos : (0 : ℝ) < g := by linarith
  have hR_pos : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hc_norm_pos _
  let m := (Finset.univ \ S).card
  have ha_c_rpow : Real.exp (-γ * a_c) = (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-γ / 2) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-γ / 2) := by
    rw [show -γ * a_c = (-2 * a_c) * (γ / 2) by ring, Real.exp_mul, ha_c_exp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hc_norm_pos.le]; congr 2 <;> ring
  have hexp_le : expDiff ≤ 0 := by
    let α : ℝ := 1 / (4 * (g : ℝ)); have hαle : α ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hexpDiff, hγ, hδ, hq_eq]; dsimp [qtcGamma]
    simp_rw [show (1 : ℝ) / (4 * (Fintype.card (InfinitePlace F) : ℝ)) = α from rfl]
    split_ifs with hS
    · have hprod : 2 * (1 - α) ≤ 2 * (((k : ℝ) - 1) / 2) * (1 - α) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [show ((Finset.univ \ S).card : ℝ) = 0 by simp [hS], neg_zero, zero_div]; linarith
    · have hm1 : (1 : ℝ) ≤ (Finset.univ \ S).card := by exact_mod_cast (Finset.ne_empty_iff_nonempty.mp fun h0 ↦ hS (Finset.eq_univ_iff_forall.mpr fun w ↦ by_contra fun hw ↦ by simpa [h0] using Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)).card_pos
      have hm_le : -((Finset.univ \ S).card : ℝ) / (Fintype.card (InfinitePlace (quadExtField F d)) : ℝ) ≤ -(2 * α) := by
        rw [show (Fintype.card (InfinitePlace (quadExtField F d)) : ℝ) = 2 * g by exact_mod_cast hg₀_eq, show -(2 * α) = -1 / (2 * (g : ℝ)) by dsimp [α]; field_simp [hg_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hprod : 1 - α ≤ 2 * (((k : ℝ) - 1) / 2 - 1 / 2) * (1 - α) := (one_mul (1 - α)).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      linarith
  have hnorm_cmp : |(Algebra.norm ℚ c_val : ℝ)| ^ (-((m : ℝ) / (g₀ : ℝ)) - γ / 2) ≤ (1 + a₀ ^ expDiff) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) := by
    rw [show |(Algebra.norm ℚ c_val : ℝ)| ^ (-((m : ℝ) / (g₀ : ℝ)) - γ / 2) = |(Algebra.norm ℚ c_val : ℝ)| ^ expDiff * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) by rw [← Real.rpow_add hc_norm_pos]; congr 1; rw [hexpDiff]; dsimp [m, g₀, F₀]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hc_norm_pos.le _)
    rcases le_or_gt 1 |(Algebra.norm ℚ c_val : ℝ)| with hge1 | hlt1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hge1 hexp_le).trans (by linarith [Real.rpow_pos_of_pos ha₀ expDiff])
    · exact (Real.rpow_le_rpow_of_nonpos ha₀ hc_norm_ge hexp_le).trans (by linarith)
  have hm_q : Measurable fun t : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ τ : InfinitePlace F, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q)) := by
    have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q) := by fun_prop
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hD_S0 : 0 ≤ D_S := by rw [hD_S]; exact mul_nonneg (Finset.prod_nonneg fun w _ ↦ Real.rpow_nonneg (hD_emb w).le _) (Finset.prod_nonneg fun w _ ↦ (hD_emb w).le)
  have step1 := setLIntegral_mono' (s := {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ})
    (measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun τ _ ↦ measurable_pi_apply τ)) (μ := (volume : Measure (InfinitePlace F → ℝ)))
    fun t _ ↦ (ENNReal.ofReal_le_ofReal (qtc_subset_pt_le h2 hσ hk hR_pos hp hD_emb lam S hq_eq hD_S t)).trans_eq (ENNReal.ofReal_mul (mul_nonneg hD_S0 (Real.rpow_nonneg hR_pos.le _)))
  rw [lintegral_const_mul _ hm_q] at step1
  have htail' : (∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ τ : InfinitePlace F, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q)) ∂volume) ≤
      ENNReal.ofReal (C_t * Real.exp (-γ * a_c) * ∏ τ : InfinitePlace F, Real.exp (-2 * q * (1 / (4 * (g : ℝ))) * |lam τ|)) := hγ ▸ htail
  refine (step1.trans (mul_le_mul_of_nonneg_left htail' bot_le)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  have hRm : R ^ (-(m : ℝ)) = |(Algebra.norm ℚ c_val : ℝ)| ^ (-((m : ℝ) / (g₀ : ℝ))) := by rw [hR, ← Real.rpow_mul hc_norm_pos.le]; congr 1; ring
  have hND_id : (Algebra.norm ℚ D : ℝ) ^ (-(1 : ℝ) / 2) * (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) = 1 := by rw [← Real.rpow_add hND_pos]; norm_num
  have hC_eq : D_S * C_t * (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-γ / 2) * (1 + a₀ ^ expDiff) * C_lam = C_S * (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hC_S]; exact (fun (hr : ∀ a c d e f g1 g2 : ℝ, g1 * g2 = 1 → a * c * d * e * f = (a * g1 * c * f * d * e) * g2) ↦ hr _ _ _ _ _ _ _ hND_id) (fun a c d e f g1 g2 hg ↦ by linear_combination -a * c * d * e * f * hg)
  have hmul1 (a b c d e f : ℝ) : a * b * (c * (d * e) * f) = (a * c * d) * (b * e) * f := by ring
  have hmul2 (a b c d e : ℝ) : a * (b * c) * (d * e) = (a * b * d) * c * e := by ring
  have hpre0 : 0 ≤ D_S * C_t * (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-γ / 2) := mul_nonneg (mul_nonneg hD_S0 hC_t.le) (Real.rpow_nonneg (by positivity) _)
  rw [hRm, ha_c_rpow, hmul1, ← Real.rpow_add hc_norm_pos, show -((m : ℝ) / (g₀ : ℝ)) - γ / 2 = -((m : ℝ) / (g₀ : ℝ)) + -γ / 2 by ring] at *
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hnorm_cmp hpre0) hlam_le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (mul_nonneg hpre0 (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg ha₀.le _)) (Real.rpow_nonneg hc_norm_pos.le _)))).trans_eq ?_
  rw [hmul2, hC_eq, ← hθ]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω] {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] [NumberField.IsTotallyReal F]

/-- **Twisted Shimizu Lemma 5 archimedean sum & hyperplane integral bound** (`k ≥ 3`). -/
theorem lintegral_quadTwisted_shimizu_arch_sum_le
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k N₀ N₁ : ℕ) (hk : 3 ≤ k) (hN₀ : N₀ ≠ 0) (hN₁ : 0 < N₁)
    {c_bal_F T Cσ Mρ : ℝ} (hc_bal : 0 < c_bal_F) (hT : 0 < T) (hCσ : 0 < Cσ) (hMρ : 0 ≤ Mρ)
    {D : quadExtField F d} (hD_pos : NumberField.IsTotallyPositive D) :
    ∃ (C_D δ θ : ℝ), 0 < C_D ∧ 0 < δ ∧ 0 < θ ∧
      ∀ (c_val : quadExtField F d) (_hc0 : c_val ≠ 0) (_hc_int : IsIntegral ℤ ((N₀ : quadExtField F d) * c_val))
        (_hc_bal_F : ∀ τ : InfinitePlace F,
          |realEmb (quadPlaceSection F d τ) c_val * realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) c_val| ≤
            c_bal_F * |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)))
        (a₀_val d₀_val : quadExtField F d) (M₂ : 𝓞 (quadExtField F d) → GL (Fin 2) (quadExtField F d))
        (_hM₂_pos : ∀ m, M₂ m ∈ GL2Plus (quadExtField F d)) (_hM₂_det : ∀ m, ((M₂ m).det : quadExtField F d) = D)
        (_hM₂_10 : ∀ m, (M₂ m).1 1 0 = c_val) (_hM₂_11 : ∀ m, (M₂ m).1 1 1 = d₀_val)
        (_hM₂_00 : ∀ m, (M₂ m).1 0 0 = a₀_val + c_val * ((N₁ : quadExtField F d) * (m : quadExtField F d))),
        ∑' m : 𝓞 (quadExtField F d),
          ∫⁻ w : HilbertHalfSpace (quadExtField F d),
            {w : HilbertHalfSpace (quadExtField F d) | T * Cσ < prodIm w ∧ ∀ τ : InfinitePlace F,
                |(Real.log (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log (w (quadPlaceSection F d τ)).im) / 2| ≤ Mρ}.indicator
              (fun w ↦ ‖quadTwistedArch F k (M₂ m) w‖ₑ) w ∂volume ≤
          ENNReal.ofReal (C_D * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) *
            ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) c_val| /
              |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) c_val|)|)) := by
  let _ := hc_bal; let F₀ := quadExtField F d; let σ_inf := quadSigmaInfPlace F d; let s_sec := quadPlaceSection F d
  let ePair := quadPlacePairEquiv F h2 hσ; let g := Fintype.card (InfinitePlace F); let g₀ := Fintype.card (InfinitePlace F₀)
  let τ₀ := Classical.arbitrary (InfinitePlace F); let δ : ℝ := 1 / (4 * (g : ℝ)); let θ : ℝ := 1 / (8 * (g : ℝ))
  let p : ℝ := ((k : ℝ) - 1) / 2; have hp1 : 1 ≤ p := by dsimp [p]; linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨C_pre, hC_pre0, hsum_m⟩ := lintegral_quadTwisted_shimizu_m_sum_le F h2 hσ k N₁ hk hN₁ hT hCσ hMρ hD_pos
  obtain ⟨C_t1, hC_t1, htail1⟩ := lintegral_pair_cosh_tail_le_QTCS2 τ₀ (q := p) (by linarith)
  obtain ⟨C_t2, hC_t2, htail2⟩ := lintegral_pair_cosh_tail_le_QTCS2 τ₀ (q := p - 1 / 2) (by linarith)
  have hD_emb (w : InfinitePlace F₀) : 0 < realEmb w D := NumberField.isTotallyPositive_iff.mp hD_pos w (NumberField.IsTotallyReal.isReal w)
  have hND_pos : 0 < (Algebra.norm ℚ D : ℝ) := by rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun w _ ↦ hD_emb w
  let a₀ : ℝ := ((N₀ : ℝ) ^ g₀)⁻¹; have ha₀ : 0 < a₀ := by positivity
  let d_log (τ : InfinitePlace F) : ℝ := (1 / 2) * Real.log (realEmb (s_sec τ) D / realEmb (σ_inf (s_sec τ)) D)
  let C_lam : ℝ := ∏ τ : InfinitePlace F, Real.exp (θ * |d_log τ|); have hC_lam0 : 0 < C_lam := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  let qOf (S : Finset (InfinitePlace F₀)) : ℝ := if S = Finset.univ then p else p - 1 / 2
  let C_tOf (S : Finset (InfinitePlace F₀)) : ℝ := if S = Finset.univ then C_t1 else C_t2
  let D_S (S : Finset (InfinitePlace F₀)) : ℝ := (∏ w ∈ S, (realEmb w D) ^ ((1 : ℝ) / 2)) * (∏ w ∈ Finset.univ \ S, realEmb w D)
  let expDiff (S : Finset (InfinitePlace F₀)) : ℝ := -((Finset.univ \ S).card : ℝ) / (g₀ : ℝ) - qtcGamma g (qOf S) / 2 - (-(2 + δ))
  let C_S (S : Finset (InfinitePlace F₀)) : ℝ := D_S S * (Algebra.norm ℚ D : ℝ) ^ (-(1 : ℝ) / 2) * C_tOf S * C_lam *
    (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-qtcGamma g (qOf S) / 2) * (1 + a₀ ^ expDiff S)
  have hC_S0 (S : Finset (InfinitePlace F₀)) : 0 ≤ C_S S := by
    have h1 : 0 ≤ D_S S := mul_nonneg (Finset.prod_nonneg fun w _ ↦ Real.rpow_nonneg (hD_emb w).le _) (Finset.prod_nonneg fun w _ ↦ (hD_emb w).le)
    have h2' : 0 < C_tOf S := by dsimp [C_tOf]; split_ifs <;> assumption
    positivity
  let C_D : ℝ := C_pre * (∑ S : Finset (InfinitePlace F₀), C_S S + 1); have hsumS0 : 0 ≤ ∑ S : Finset (InfinitePlace F₀), C_S S := Finset.sum_nonneg fun S _ ↦ hC_S0 S
  refine ⟨C_D, δ, θ, mul_pos hC_pre0 (by linarith), by dsimp [δ]; positivity, by dsimp [θ]; positivity,
    fun c_val hc0 hc_int _ a₀_val d₀_val M₂ hM₂_pos hM₂_det hM₂_10 hM₂_11 hM₂_00 ↦ ?_⟩
  have hc_norm_ge : a₀ ≤ |(Algebra.norm ℚ c_val : ℝ)| := quadTwisted_norm_ge hN₀ hc0 hc_int
  have hc_norm_pos : 0 < |(Algebra.norm ℚ c_val : ℝ)| := lt_of_lt_of_le ha₀ hc_norm_ge
  have hc_emb (w : InfinitePlace F₀) : realEmb w c_val ≠ 0 := (map_ne_zero (realEmb w)).mpr hc0
  have hc_prod : ∏ w : InfinitePlace F₀, |realEmb w c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  let R : ℝ := |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g₀ : ℝ))
  let f₀ (w : InfinitePlace F₀) (s : InfinitePlace F → ℝ) : ℝ := (realEmb w D) ^ ((1 : ℝ) / 2) * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp (s (w.comap (algebraMap F F₀)))) ^ 2 + 1) ^ (-p)
  let f₁ (w : InfinitePlace F₀) (s : InfinitePlace F → ℝ) : ℝ := R⁻¹ * realEmb w D * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp (s (w.comap (algebraMap F F₀)))) ^ 2 + 1) ^ (-(p - 1 / 2))
  let a₁ (τ : InfinitePlace F) : ℝ := |realEmb (s_sec τ) c_val| / (realEmb (s_sec τ) D) ^ ((1 : ℝ) / 2)
  let a₂ (τ : InfinitePlace F) : ℝ := |realEmb (σ_inf (s_sec τ)) c_val| / (realEmb (σ_inf (s_sec τ)) D) ^ ((1 : ℝ) / 2)
  have ha₁_pos (τ : InfinitePlace F) : 0 < a₁ τ := div_pos (abs_pos.mpr (hc_emb _)) (Real.rpow_pos_of_pos (hD_emb _) _); have ha₂_pos (τ : InfinitePlace F) : 0 < a₂ τ := div_pos (abs_pos.mpr (hc_emb _)) (Real.rpow_pos_of_pos (hD_emb _) _)
  let v : InfinitePlace F → ℝ := fun τ ↦ (1 / 2) * Real.log (a₁ τ * a₂ τ); let lam : InfinitePlace F → ℝ := fun τ ↦ (1 / 2) * Real.log (a₁ τ / a₂ τ)
  let lam₀ (τ : InfinitePlace F) : ℝ := Real.log (|realEmb (s_sec τ) c_val| / |realEmb (σ_inf (s_sec τ)) c_val|)
  have hv_sum : 2 * ∑ τ, v τ = Real.log (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hprod_a : ∏ τ : InfinitePlace F, a₁ τ * a₂ τ = |(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) := by
      simp only [a₁, a₂, Finset.prod_mul_distrib, Finset.prod_div_distrib]
      have hc_p : (∏ τ, |realEmb (s_sec τ) c_val|) * ∏ τ, |realEmb (σ_inf (s_sec τ)) c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by rw [← hc_prod, ← ePair.prod_comp, Fintype.prod_sum_type]; rfl
      have hD_p : (∏ τ, (realEmb (s_sec τ) D) ^ ((1 : ℝ) / 2)) * ∏ τ, (realEmb (σ_inf (s_sec τ)) D) ^ ((1 : ℝ) / 2) = (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← prod_realEmb_eq_norm, ← ePair.prod_comp, Fintype.prod_sum_type, ← prod_rpow_eq Finset.univ (fun τ ↦ realEmb (s_sec τ) D) (fun τ _ ↦ (hD_emb _).le),
          ← prod_rpow_eq Finset.univ (fun τ ↦ realEmb (σ_inf (s_sec τ)) D) (fun τ _ ↦ (hD_emb _).le), ← Real.mul_rpow (Finset.prod_nonneg fun τ _ ↦ (hD_emb _).le) (Finset.prod_nonneg fun τ _ ↦ (hD_emb _).le)]; rfl
      rw [div_mul_div_comm, hc_p, hD_p]
    rw [show 2 * ∑ τ, v τ = ∑ τ, Real.log (a₁ τ * a₂ τ) by simp [v, Finset.mul_sum],
      ← Real.log_prod (s := Finset.univ) (f := fun τ ↦ a₁ τ * a₂ τ) (fun τ _ ↦ (mul_pos (ha₁_pos τ) (ha₂_pos τ)).ne'), hprod_a]
  let a_c : ℝ := Real.log (T * Cσ) / 2 + ∑ τ, v τ
  have ha_c_exp : Real.exp (-2 * a_c) = (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) := by
    rw [show -2 * a_c = -(Real.log (T * Cσ) + 2 * ∑ τ, v τ) by dsimp [a_c]; ring, hv_sum,
      ← Real.log_mul (mul_pos hT hCσ).ne' (div_pos hc_norm_pos (Real.rpow_pos_of_pos hND_pos _)).ne', Real.exp_neg, Real.exp_log (by positivity),
      show T * Cσ * (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) =
        (T * Cσ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) * |(Algebra.norm ℚ c_val : ℝ)| by ring, mul_inv, Real.rpow_neg_one, Real.rpow_neg_one]
  let g₀w (w : InfinitePlace F₀) (t : InfinitePlace F → ℝ) : ℝ := qtcGW F d lam (-p) ((realEmb w D) ^ ((1 : ℝ) / 2)) w t
  let g₁w (w : InfinitePlace F₀) (t : InfinitePlace F → ℝ) : ℝ := qtcGW F d lam (-(p - 1 / 2)) (R⁻¹ * realEmb w D) w t
  have hs_shift : (∫⁻ s in {s : InfinitePlace F → ℝ | Real.log (T * Cσ) / 2 < ∑ τ, s τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, s τ) * ∏ w : InfinitePlace F₀, (f₀ w s + f₁ w s)) ∂volume) =
      ENNReal.ofReal (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) *
        ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ w : InfinitePlace F₀, (g₀w w t + g₁w w t)) ∂volume := by
    have hmp := (MeasureTheory.measurePreserving_add_right (volume : Measure (InfinitePlace F → ℝ)) (-v)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (-v)).measurableEmbedding (fun s : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-2 * ∑ τ, s τ) * ∏ w : InfinitePlace F₀, (f₀ w s + f₁ w s))) {s | Real.log (T * Cσ) / 2 < ∑ τ, s τ}
    rw [show (fun t : InfinitePlace F → ℝ ↦ t + -v) ⁻¹' {s | Real.log (T * Cσ) / 2 < ∑ τ, s τ} = {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ} by
      ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, a_c]
      rw [show ∑ τ, (t τ + -v τ) = ∑ τ, t τ - ∑ τ, v τ by simp [Finset.sum_add_distrib, sub_eq_add_neg]]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hmp; rw [← hmp]
    have harg_eq (w : InfinitePlace F₀) (t : InfinitePlace F → ℝ) :
        (|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((t + -v) (w.comap (algebraMap F F₀))) =
          Real.exp (t (w.comap (algebraMap F F₀)) + qtcSgn F d w * lam (w.comap (algebraMap F F₀))) := by
      let τ := w.comap (algebraMap F F₀); obtain ⟨p0, hp0⟩ := ePair.surjective w; rcases p0 with τ' | τ'
      · have hτ : τ' = τ := by dsimp [τ]; rw [← hp0, quadPlacePairEquiv_inl, comap_quadPlaceSection]
        have hτ' : w = s_sec τ := by rw [← hp0, quadPlacePairEquiv_inl, hτ]
        have hsgn : qtcSgn F d w = 1 := by dsimp [qtcSgn]; rw [hτ']; dsimp [s_sec]; rw [comap_quadPlaceSection]; split_ifs with h <;> [rfl; exact absurd rfl h]
        rw [hsgn, one_mul, Pi.add_apply, Pi.neg_apply]; dsimp [v, lam]
        rw [show |realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2) = Real.exp (Real.log (a₁ τ)) by rw [hτ']; exact (Real.exp_log (ha₁_pos τ)).symm,
          ← Real.exp_add, Real.log_mul (ha₁_pos τ).ne' (ha₂_pos τ).ne', Real.log_div (ha₁_pos τ).ne' (ha₂_pos τ).ne']; congr 1; linarith
      · have hτ : τ' = τ := by dsimp [τ]; rw [← hp0, quadPlacePairEquiv_inr, comap_quadSigmaInfPlace, comap_quadPlaceSection]
        have hτ' : w = σ_inf (s_sec τ) := by rw [← hp0, quadPlacePairEquiv_inr, hτ]
        have hne : w ≠ s_sec τ := by rw [hτ']; exact quadSigmaInfPlace_ne F h2 hσ _
        have hsgn : qtcSgn F d w = -1 := by dsimp [qtcSgn]; split_ifs with h <;> [exact absurd h hne; rfl]
        rw [hsgn, neg_one_mul, Pi.add_apply, Pi.neg_apply]; dsimp [v, lam]
        rw [show |realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2) = Real.exp (Real.log (a₂ τ)) by rw [hτ']; exact (Real.exp_log (ha₂_pos τ)).symm,
          ← Real.exp_add, Real.log_mul (ha₁_pos τ).ne' (ha₂_pos τ).ne', Real.log_div (ha₁_pos τ).ne' (ha₂_pos τ).ne']; congr 1; linarith
    have hfac (t : InfinitePlace F → ℝ) : ENNReal.ofReal (Real.exp (-2 * ∑ τ, (t + -v) τ) * ∏ w : InfinitePlace F₀, (f₀ w (t + -v) + f₁ w (t + -v))) =
        ENNReal.ofReal (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) * ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ w : InfinitePlace F₀, (g₀w w t + g₁w w t)) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hc_norm_pos.le (Real.rpow_nonneg hND_pos.le _))]; congr 1
      have hexp_s : Real.exp (-2 * ∑ τ, (t + -v) τ) = (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) * Real.exp (-2 * ∑ τ, t τ) := by
        rw [show -2 * ∑ τ, (t + -v) τ = 2 * ∑ τ, v τ + (-2 * ∑ τ, t τ) by simp [Finset.sum_add_distrib]; ring, Real.exp_add, hv_sum, Real.exp_log (div_pos hc_norm_pos (Real.rpow_pos_of_pos hND_pos _))]
      simp_rw [show ∀ w, f₀ w (t + -v) + f₁ w (t + -v) = g₀w w t + g₁w w t from fun w ↦ by dsimp only [f₀, f₁, g₀w, g₁w, qtcGW]; rw [harg_eq w t], hexp_s]; ring
    have hg_meas : Measurable fun t : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ w : InfinitePlace F₀, (g₀w w t + g₁w w t)) := by
      have _ (w : InfinitePlace F₀) : Measurable fun t : InfinitePlace F → ℝ ↦ g₀w w t + g₁w w t := by dsimp [g₀w, g₁w, qtcGW]; fun_prop
      exact Measurable.ennreal_ofReal (by fun_prop)
    change ∫⁻ t in {t | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, (t + -v) τ) * ∏ w : InfinitePlace F₀, (f₀ w (t + -v) + f₁ w (t + -v))) ∂volume = _
    simp_rw [hfac]; exact lintegral_const_mul _ hg_meas
  have hlam_bound (q : ℝ) (hq : (1 : ℝ) / 2 ≤ q) : ∏ τ : InfinitePlace F, Real.exp (-2 * q * (1 / (4 * (g : ℝ))) * |lam τ|) ≤ C_lam * ∏ τ, Real.exp (-θ * |lam₀ τ|) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun τ _ ↦ ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have ha12 : a₁ τ / a₂ τ = (|realEmb (s_sec τ) c_val| / |realEmb (σ_inf (s_sec τ)) c_val|) / (realEmb (s_sec τ) D / realEmb (σ_inf (s_sec τ)) D) ^ ((1 : ℝ) / 2) := by
      dsimp [a₁, a₂]; rw [Real.div_rpow (hD_emb _).le (hD_emb _).le]; field_simp [(hD_emb _).ne']
    have h2l : 2 * |lam τ| = |lam₀ τ - d_log τ| := by
      rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, show 2 * lam τ = Real.log (a₁ τ / a₂ τ) by dsimp [lam]; ring, ha12,
        Real.log_div (div_pos (abs_pos.mpr (hc_emb _)) (abs_pos.mpr (hc_emb _))).ne' (Real.rpow_pos_of_pos (div_pos (hD_emb _) (hD_emb _)) _).ne',
        Real.log_rpow (div_pos (hD_emb _) (hD_emb _))]
    have hqα : θ ≤ q * (1 / (4 * (g : ℝ))) := calc
      θ = (1 / 2) * (1 / (4 * (g : ℝ))) := by dsimp [θ]; ring
      _ ≤ q * (1 / (4 * (g : ℝ))) := mul_le_mul_of_nonneg_right hq (by positivity)
    have htri : |lam₀ τ| - |d_log τ| ≤ |lam₀ τ - d_log τ| := by linarith [abs_sub_abs_le_abs_sub (lam₀ τ) (d_log τ)]
    have h1 : θ * |lam₀ τ| ≤ θ * |d_log τ| + 2 * q * (1 / (4 * (g : ℝ))) * |lam τ| := by
      nlinarith [htri, h2l, hqα, abs_nonneg (lam τ), show (0 : ℝ) ≤ θ by dsimp [θ]; positivity]
    linarith
  have hprod_exp (t : InfinitePlace F → ℝ) : ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ w : InfinitePlace F₀, (g₀w w t + g₁w w t)) =
      ∑' S : Finset (InfinitePlace F₀), ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ((∏ w ∈ S, g₀w w t) * (∏ w ∈ Finset.univ \ S, g₁w w t))) := by
    rw [tsum_fintype, Finset.prod_add, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (Finset.prod_nonneg fun w _ ↦ by dsimp [g₀w, qtcGW]; have := hD_emb w; positivity) (Finset.prod_nonneg fun w _ ↦ by dsimp [g₁w, qtcGW]; have := hD_emb w; positivity)))]; rfl
  have hS_meas (S : Finset (InfinitePlace F₀)) : Measurable fun t : InfinitePlace F → ℝ ↦
      ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ((∏ w ∈ S, g₀w w t) * (∏ w ∈ Finset.univ \ S, g₁w w t))) := by
    have _ (w : InfinitePlace F₀) : Measurable fun t : InfinitePlace F → ℝ ↦ g₀w w t := by dsimp [g₀w, qtcGW]; fun_prop
    have _ (w : InfinitePlace F₀) : Measurable fun t : InfinitePlace F → ℝ ↦ g₁w w t := by dsimp [g₁w, qtcGW]; fun_prop
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hS_bound : (∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ w : InfinitePlace F₀, (g₀w w t + g₁w w t)) ∂volume) ≤
      ENNReal.ofReal ((∑ S : Finset (InfinitePlace F₀), C_S S) * (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) * ∏ τ, Real.exp (-θ * |lam₀ τ|)) := by
    calc ∫⁻ t in {t | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ∏ w : InfinitePlace F₀, (g₀w w t + g₁w w t)) ∂volume
        = ∑ S : Finset (InfinitePlace F₀), ∫⁻ t in {t | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-2 * ∑ τ, t τ) * ((∏ w ∈ S, g₀w w t) * (∏ w ∈ Finset.univ \ S, g₁w w t))) ∂volume := by
          simp_rw [hprod_exp]; rw [lintegral_tsum (fun S ↦ (hS_meas S).aemeasurable.restrict), tsum_fintype]
      _ ≤ ∑ S : Finset (InfinitePlace F₀), ENNReal.ofReal (C_S S * (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) * ∏ τ, Real.exp (-θ * |lam₀ τ|)) :=
          Finset.sum_le_sum fun S _ ↦ by
            by_cases hS : S = Finset.univ
            · exact quadTwisted_subset_term_le h2 hσ hk hT hCσ ha₀ hC_t1 hC_lam0 hD_emb hND_pos hc_norm_pos hc_norm_ge lam ha_c_exp (htail1 a_c lam) (hlam_bound p (by linarith)) S (by dsimp [p, qOf]; simp only [hS, ↓reduceIte]) rfl rfl rfl rfl rfl rfl rfl (by dsimp only [C_S, C_tOf, qOf, D_S, expDiff, δ, g₀, F₀, g]; simp only [hS, ↓reduceIte])
            · exact quadTwisted_subset_term_le h2 hσ hk hT hCσ ha₀ hC_t2 hC_lam0 hD_emb hND_pos hc_norm_pos hc_norm_ge lam ha_c_exp (htail2 a_c lam) (hlam_bound (p - 1 / 2) (by linarith)) S (by dsimp [p, qOf]; simp only [hS, ↓reduceIte]) rfl rfl rfl rfl rfl rfl rfl (by dsimp only [C_S, C_tOf, qOf, D_S, expDiff, δ, g₀, F₀, g]; simp only [hS, ↓reduceIte])
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hC_S0 S) (Real.rpow_nonneg hND_pos.le _)) (Real.rpow_nonneg hc_norm_pos.le _)) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)), ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  calc ∑' m : 𝓞 F₀, ∫⁻ w, _ ≤ ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
        (ENNReal.ofReal (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) *
          ENNReal.ofReal ((∑ S : Finset (InfinitePlace F₀), C_S S) * (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) * ∏ τ, Real.exp (-θ * |lam₀ τ|))) :=
        (hsum_m c_val hc0 a₀_val d₀_val M₂ hM₂_pos hM₂_det hM₂_10 hM₂_11 hM₂_00).trans (mul_le_mul_of_nonneg_left (hs_shift ▸ mul_le_mul_of_nonneg_left hS_bound bot_le) bot_le)
    _ ≤ ENNReal.ofReal (C_D * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) * ∏ τ, Real.exp (-θ * |lam₀ τ|)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hc_norm_pos.le (Real.rpow_nonneg hND_pos.le _)), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := C_pre * (∑ S : Finset (InfinitePlace F₀), C_S S) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 + δ)) * ∏ τ, Real.exp (-θ * |lam₀ τ|)) ?_ (by dsimp [C_D]; gcongr; linarith))
        rw [Real.rpow_neg_one]; field_simp [hc_norm_pos.ne', (Real.rpow_pos_of_pos hND_pos _).ne']

end Lib.HilbertGalois
