module

public import Lib.HilbertGalois.Quaternion.GL2CuspLattice
public import Lib.HilbertModularForms.Analytic.HalfSpace
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma lintegral_exp_neg_abs_le {ε : ℝ} (hε0 : 0 < ε) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-ε * |u|)) ≤ ENNReal.ofReal (2 / ε) := by
  refine lintegral_Ioc_bound (Measurable.ennreal_ofReal (Real.measurable_exp.comp
    (measurable_const.mul continuous_abs.measurable))) fun N ↦ ?_
  have hint : ∀ (c a b : ℝ), a ≤ b → ∫⁻ u in Set.Ioc a b, ENNReal.ofReal (Real.exp (c * u)) =
      ENNReal.ofReal (∫ u in a..b, Real.exp (c * u)) := fun c a b hab ↦ by
    rw [intervalIntegral.integral_of_le hab]
    exact (ofReal_integral_eq_lintegral_ofReal (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have hL : ∫⁻ u in Set.Ioc (-(N : ℝ)) 0, ENNReal.ofReal (Real.exp (ε * u)) ≤ ENNReal.ofReal (1 / ε) := by
    rw [hint ε (-(N : ℝ)) 0 (by linarith)]; apply ENNReal.ofReal_le_ofReal
    have hm := intervalIntegral.mul_integral_comp_mul_left ε (a := -(N : ℝ)) (b := 0) (f := Real.exp)
    rw [integral_exp, mul_zero, Real.exp_zero] at hm
    rw [show ∫ x in (-(N : ℝ))..0, Real.exp (ε * x) = (1 - Real.exp (ε * -(N : ℝ))) / ε from
      eq_div_of_mul_eq hε0.ne' (by linarith [hm])]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ε * -(N : ℝ))]) hε0.le
  have hR : ∫⁻ u in Set.Ioc 0 (N : ℝ), ENNReal.ofReal (Real.exp (-ε * u)) ≤ ENNReal.ofReal (1 / ε) := by
    rw [hint (-ε) 0 (N : ℝ) (by positivity)]; apply ENNReal.ofReal_le_ofReal
    have hm := intervalIntegral.mul_integral_comp_mul_left (-ε) (a := 0) (b := (N : ℝ)) (f := Real.exp)
    rw [integral_exp, mul_zero, Real.exp_zero] at hm
    have hm' : (-ε) * ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-ε * x) = Real.exp (-ε * (N : ℝ)) - 1 := by
      simpa [neg_mul] using hm
    rw [show ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-ε * x) = (1 - Real.exp (-ε * (N : ℝ))) / ε from
      eq_div_of_mul_eq hε0.ne' (by linarith [hm'])]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-ε * (N : ℝ))]) hε0.le
  calc ∫⁻ u in Set.Ioc (-(N : ℝ)) N, ENNReal.ofReal (Real.exp (-ε * |u|))
      = (∫⁻ u in Set.Ioc (-(N : ℝ)) 0, ENNReal.ofReal (Real.exp (ε * u))) +
        (∫⁻ u in Set.Ioc 0 (N : ℝ), ENNReal.ofReal (Real.exp (-ε * u))) := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : -(N : ℝ) ≤ 0) (by positivity),
          lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le (le_refl 0))]
        congr 1
        · exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [abs_of_nonpos hu.2]; ring_nf
        · exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [abs_of_pos hu.1]
    _ ≤ ENNReal.ofReal (1 / ε) + ENNReal.ofReal (1 / ε) := add_le_add hL hR
    _ = ENNReal.ofReal (2 / ε) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

omit [IsTotallyReal F] in
private lemma cosh_hyperplane_pt (τ₀ : InfinitePlace F) {p ε W : ℝ} (hε0 : 0 < ε) (hεp : ε < p)
    (hW : 1 ≤ W) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :
    ∏ τ : InfinitePlace F,
      ((W ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) ≤
    W ^ (-(2 * p - ε)) * ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀},
      Real.exp (-ε * |(1 / (Fintype.card (InfinitePlace F) : ℝ)) * Real.log W + s σ|) := by
  let g := Fintype.card (InfinitePlace F)
  have hg_pos : 0 < (g : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨τ₀⟩)
  have hW_pos : 0 < W := by linarith
  let a : ℝ := (1 / (g : ℝ)) * Real.log W
  let v (τ : InfinitePlace F) : ℝ := W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)
  have hv_pos : ∀ τ, 0 < v τ := fun τ ↦ by positivity
  have hsum_zero : ∑ τ : InfinitePlace F, extZeroSum τ₀ s τ = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀)]
    have heq : ∑ τ ∈ Finset.univ.erase τ₀, extZeroSum τ₀ s τ = ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, s σ :=
      Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun σ _ ↦ ⟨σ.1, Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩, rfl⟩)
        (fun τ hτ ↦ by simp [extZeroSum, (Finset.mem_erase.mp hτ).1])
    rw [heq]; simp only [extZeroSum, ↓reduceDIte, neg_add_cancel]
  have hprod_vp : ∏ τ : InfinitePlace F, v τ ^ (-p) = W ^ (-p) := by
    have hv_eq : ∀ τ, v τ ^ (-p) = (W ^ (1 / (g : ℝ))) ^ (-p) * Real.exp (-p * extZeroSum τ₀ s τ) :=
      fun τ ↦ by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]; ring_nf
    simp_rw [hv_eq]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.mul_sum, hsum_zero, mul_zero, Real.exp_zero, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hW_pos.le]
    congr 1; dsimp only [g]; field_simp [hg_pos.ne']
  have hlog_v : ∀ τ, Real.log (v τ) = a + extZeroSum τ₀ s τ := fun τ ↦ by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hW_pos, Real.log_exp]
  have hsum_log : Real.log W ≤ ∑ τ : InfinitePlace F, |Real.log (v τ)| := by
    have hsum : ∑ τ : InfinitePlace F, Real.log (v τ) = Real.log W := by
      simp_rw [hlog_v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hsum_zero, add_zero, a]
      dsimp only [g]; field_simp [hg_pos.ne']
    exact (le_abs_self _).trans (hsum ▸ Finset.abs_sum_le_sum_abs _ _)
  have hsub_log : ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, |a + s σ| ≤ ∑ τ : InfinitePlace F, |Real.log (v τ)| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀)]
    have heq : ∑ τ ∈ Finset.univ.erase τ₀, |Real.log (v τ)| = ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, |a + s σ| :=
      Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun σ _ ↦ ⟨σ.1, Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩, rfl⟩)
        (fun τ hτ ↦ by simp [hlog_v, extZeroSum, (Finset.mem_erase.mp hτ).1])
    rw [← heq]; exact le_add_of_nonneg_left (abs_nonneg _)
  have hfac : ∀ τ, ((v τ) ^ 2 + 1) ^ (-p) ≤ v τ ^ (-p) * Real.exp (-p * |Real.log (v τ)|) := fun τ ↦ by
    have h1 : v τ * Real.exp |Real.log (v τ)| ≤ (v τ) ^ 2 + 1 := by
      rcases le_total 1 (v τ) with hge | hle
      · rw [abs_of_nonneg (Real.log_nonneg hge), Real.exp_log (hv_pos τ), ← sq]; linarith
      · rw [abs_of_nonpos (Real.log_nonpos (hv_pos τ).le hle), Real.exp_neg, Real.exp_log (hv_pos τ),
          mul_inv_cancel₀ (hv_pos τ).ne']; linarith [sq_nonneg (v τ)]
    calc ((v τ) ^ 2 + 1) ^ (-p) ≤ (v τ * Real.exp |Real.log (v τ)|) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = v τ ^ (-p) * Real.exp (-p * |Real.log (v τ)|) := by
          rw [Real.mul_rpow (hv_pos τ).le (by positivity), ← Real.exp_mul]; ring_nf
  calc ∏ τ : InfinitePlace F, ((v τ) ^ 2 + 1) ^ (-p)
      ≤ ∏ τ : InfinitePlace F, (v τ ^ (-p) * Real.exp (-p * |Real.log (v τ)|)) := by gcongr with τ _; exact hfac τ
    _ = W ^ (-p) * (Real.exp (-(p - ε) * ∑ τ : InfinitePlace F, |Real.log (v τ)|) *
          Real.exp (-ε * ∑ τ : InfinitePlace F, |Real.log (v τ)|)) := by
        rw [Finset.prod_mul_distrib, hprod_vp, ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]; congr 2; ring
    _ ≤ W ^ (-p) * (Real.exp (-(p - ε) * Real.log W) *
          ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, Real.exp (-ε * |a + s σ|)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
        · exact Real.exp_le_exp.mpr (by nlinarith)
        · rw [← Real.exp_sum, ← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by nlinarith)
    _ = W ^ (-(2 * p - ε)) * ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, Real.exp (-ε * |a + s σ|) := by
        rw [mul_comm (-(p - ε)), Real.exp_mul, Real.exp_log hW_pos, ← mul_assoc, ← Real.rpow_add hW_pos]; congr 2; ring

/-- Hyperplane integral bound `∫_{∑ s_τ = 0} ∏ ((W^{1/g} e^{s_τ})² + 1)^{-p} ds ≤ C W^{-(2p - ε)}`
for `p ≥ 1/2`, `0 < ε < p`, and `W ≥ 1`. -/
theorem lintegral_cosh_hyperplane_le (τ₀ : InfinitePlace F) {p ε : ℝ} (hp : (1 : ℝ) / 2 ≤ p)
    (hε0 : 0 < ε) (hεp : ε < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W →
      ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
        ENNReal.ofReal (∏ τ : InfinitePlace F,
          ((W ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ≤
        ENNReal.ofReal (C * W ^ (-(2 * p - ε))) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := hp
  let g := Fintype.card (InfinitePlace F)
  refine ⟨(2 / ε) ^ (g - 1), by positivity, fun W hW ↦ ?_⟩
  let a : ℝ := (1 / (g : ℝ)) * Real.log W
  have hmeas : ∀ σ : {τ : InfinitePlace F // τ ≠ τ₀},
      Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-ε * |a + u|)) := fun _ ↦
    Measurable.ennreal_ofReal (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp (measurable_const.add measurable_id))))
  have hprod_meas : Measurable fun s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ ↦
      ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, ENNReal.ofReal (Real.exp (-ε * |a + s σ|)) :=
    Finset.measurable_prod Finset.univ fun σ _ ↦ (hmeas σ).comp (measurable_pi_apply σ)
  calc ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
        ENNReal.ofReal (∏ τ : InfinitePlace F,
          ((W ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p))
      ≤ ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, ENNReal.ofReal (W ^ (-(2 * p - ε))) *
          ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, ENNReal.ofReal (Real.exp (-ε * |a + s σ|)) :=
        lintegral_mono fun s ↦ (ENNReal.ofReal_le_ofReal (cosh_hyperplane_pt τ₀ hε0 hεp hW s)).trans_eq
          (by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)])
    _ = ENNReal.ofReal (W ^ (-(2 * p - ε))) *
          ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
            ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, ENNReal.ofReal (Real.exp (-ε * |a + s σ|)) :=
        lintegral_const_mul _ hprod_meas
    _ = ENNReal.ofReal (W ^ (-(2 * p - ε))) *
          ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-ε * |a + u|)) := by
        rw [lintegral_pi_prod (fun _ u ↦ ENNReal.ofReal (Real.exp (-ε * |a + u|))) hmeas]
    _ ≤ ENNReal.ofReal (W ^ (-(2 * p - ε))) * ∏ _σ : {τ : InfinitePlace F // τ ≠ τ₀}, ENNReal.ofReal (2 / ε) := by
        gcongr with σ _
        have hshift := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a).lintegral_comp_emb
          (MeasurableEquiv.addLeft a).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-ε * |u|)))
        exact hshift.trans_le (lintegral_exp_neg_abs_le hε0)
    _ = ENNReal.ofReal ((2 / ε) ^ (g - 1) * W ^ (-(2 * p - ε))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
          show Fintype.card {x : InfinitePlace F // x = τ₀} = 1 from Fintype.card_unique,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Dyadic box-counting summability of `|N(x)|^{-s}` (`s > 1`) over balanced nonzero elements of
`(1 / N₀) 𝓞_F`. -/
theorem tsum_balanced_norm_rpow_lt_top (N₀ : ℕ) (hN₀ : N₀ ≠ 0) {c_bal s : ℝ}
    (hc : 0 < c_bal) (hs : 1 < s) :
    ∑' x : {x : F // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F) * x) ∧
        ∀ τ : InfinitePlace F,
          |realEmb τ x| ≤ c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))},
      ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-s)) < ⊤ := by
  let S := {x : F // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F) * x) ∧
    ∀ τ : InfinitePlace F, |realEmb τ x| ≤ c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))}
  let g := Fintype.card (InfinitePlace F); have hg_pos' : 0 < (g : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfinrank : Module.finrank ℚ F = g := by
    dsimp only [g]; rw [NumberField.IsTotallyReal.finrank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₀)
  let a₀ : ℝ := ((N₀ : ℝ) ^ g)⁻¹; have ha₀_pos : 0 < a₀ := by positivity
  have hempty : ∀ w : {w : InfinitePlace F // w.IsComplex}, False :=
    fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)
  let eR : (InfinitePlace F → ℝ) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
    { toFun := fun f ↦ (fun w ↦ f w.1, 0), invFun := fun x w ↦ x.1 ⟨w, NumberField.IsTotallyReal.isReal w⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      continuous_toFun := (continuous_pi fun w ↦ continuous_apply w.1).prodMk continuous_const
      continuous_invFun := continuous_pi fun w ↦ (continuous_apply _).comp continuous_fst }
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let bF : Module.Basis ι ℝ (InfinitePlace F → ℝ) := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm.toLinearEquiv
  have hcard_ι : Fintype.card ι = g := by rw [← Module.finrank_eq_card_basis bF, Module.finrank_fintype_fun_eq_card]
  let T : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) := bF.equivFun.toContinuousLinearMap
  let M : ℝ := ‖T‖ + 1; have hM_pos : 0 < M := by positivity
  have hspan_coord : ∀ (y : F) (hy : IsIntegral ℤ y),
      ∃ m : ι → ℤ, ∀ i : ι, bF.equivFun (fun τ ↦ realEmb τ y) i = (m i : ℝ) := fun y hy ↦ by
    have hz_eq : (fun τ ↦ realEmb τ y) = eR.symm (NumberField.mixedEmbedding F y) := by
      ext τ; change realEmb τ y = (NumberField.mixedEmbedding F y).1 ⟨τ, NumberField.IsTotallyReal.isReal τ⟩
      rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal]; rfl
    have hmem : NumberField.mixedEmbedding F y ∈ Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis F)) := by
      rw [NumberField.mixedEmbedding.mem_span_latticeBasis]; exact ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    have hm' : (fun τ ↦ realEmb τ y) = ∑ k, (m k : ℝ) • bF k := by
      rw [hz_eq, ← hm, map_sum]; simp_rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; rfl
    exact ⟨m, fun i ↦ by rw [hm', map_sum]; simp [bF.equivFun_apply, Finsupp.single_apply]⟩
  have hy_norm_ge : ∀ x : S, a₀ ≤ |(Algebra.norm ℚ x.1 : ℝ)| := fun x ↦ by
    have hy_ne : (N₀ : F) * x.1 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN₀) x.2.1
    have hnorm_y : Algebra.norm ℚ ((N₀ : F) * x.1) = (N₀ : ℚ) ^ g * Algebra.norm ℚ x.1 := by
      calc Algebra.norm ℚ ((N₀ : F) * x.1) = Algebra.norm ℚ (algebraMap ℚ F (N₀ : ℚ) * x.1) := by congr 1; norm_cast
        _ = (N₀ : ℚ) ^ g * Algebra.norm ℚ x.1 := by rw [map_mul, Algebra.norm_algebraMap, hfinrank]
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ x.2.2.1)
    have hn_ne : n ≠ 0 := fun h0 ↦ hy_ne (Algebra.norm_eq_zero_iff.mp (by rw [← hn, h0]; simp))
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ ((N₀ : F) * x.1) : ℝ)| := by
      rw [← hn, show ((algebraMap ℤ ℚ n : ℚ) : ℝ) = (n : ℝ) by norm_cast, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn_ne
    have h2 : |(Algebra.norm ℚ ((N₀ : F) * x.1) : ℝ)| = (N₀ : ℝ) ^ g * |(Algebra.norm ℚ x.1 : ℝ)| := by
      rw [hnorm_y]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    calc a₀ = ((N₀ : ℝ) ^ g)⁻¹ * 1 := by simp [a₀]
      _ ≤ ((N₀ : ℝ) ^ g)⁻¹ * ((N₀ : ℝ) ^ g * |(Algebra.norm ℚ x.1 : ℝ)|) := mul_le_mul_of_nonneg_left (h2 ▸ h1) (by positivity)
      _ = |(Algebra.norm ℚ x.1 : ℝ)| := by field_simp
  let Shell (j : ℕ) := {x : S // a₀ * 2 ^ j ≤ |(Algebra.norm ℚ x.1 : ℝ)| ∧ |(Algebra.norm ℚ x.1 : ℝ)| < a₀ * 2 ^ (j + 1)}
  let jOf (x : S) : ℕ := Nat.log 2 ⌊|(Algebra.norm ℚ x.1 : ℝ)| / a₀⌋₊
  have hx_mem : ∀ x : S, a₀ * 2 ^ jOf x ≤ |(Algebra.norm ℚ x.1 : ℝ)| ∧ |(Algebra.norm ℚ x.1 : ℝ)| < a₀ * 2 ^ (jOf x + 1) := fun x ↦ by
    have hq : 1 ≤ |(Algebra.norm ℚ x.1 : ℝ)| / a₀ := (one_le_div ha₀_pos).mpr (hy_norm_ge x)
    have hn : 1 ≤ ⌊|(Algebra.norm ℚ x.1 : ℝ)| / a₀⌋₊ := Nat.le_floor (by norm_num; exact hq)
    have hpow1 : (2 ^ jOf x : ℝ) ≤ |(Algebra.norm ℚ x.1 : ℝ)| / a₀ := by
      dsimp only [jOf]
      have h1 : 2 ^ Nat.log 2 ⌊|(Algebra.norm ℚ x.1 : ℝ)| / a₀⌋₊ ≤ ⌊|(Algebra.norm ℚ x.1 : ℝ)| / a₀⌋₊ :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
      exact (show (2 ^ Nat.log 2 ⌊|(Algebra.norm ℚ x.1 : ℝ)| / a₀⌋₊ : ℝ) ≤ ⌊|(Algebra.norm ℚ x.1 : ℝ)| / a₀⌋₊ from by
        exact_mod_cast h1).trans (Nat.floor_le (by linarith))
    have hpow2 : |(Algebra.norm ℚ x.1 : ℝ)| / a₀ < 2 ^ (jOf x + 1) := by
      dsimp only [jOf]
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _)
    exact ⟨(le_div_iff₀' ha₀_pos).mp hpow1, (div_lt_iff₀' ha₀_pos).mp hpow2⟩
  let C_bal : ℝ := (N₀ : ℝ) * c_bal * a₀ ^ (1 / (g : ℝ)); have hC_bal_pos : 0 < C_bal := by positivity
  let C_count : ℝ := ((2 * M + C_bal⁻¹) * C_bal) ^ g * 2
  have hshell_bound : ∀ j : ℕ, ∑' x : Shell j, ENNReal.ofReal (|(Algebra.norm ℚ x.1.1 : ℝ)| ^ (-s)) ≤
      ENNReal.ofReal (C_count * a₀ ^ (-s)) * (ENNReal.ofReal (2 ^ (1 - s))) ^ j := fun j ↦ by
    let R : ℝ := C_bal * (2 ^ (j + 1 : ℕ) : ℝ) ^ (1 / (g : ℝ))
    have hR_ge : C_bal ≤ R := by
      simpa [R] using mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_cast; exact Nat.one_le_pow _ _ (by norm_num))
        (by positivity)) hC_bal_pos.le
    let B : ℤ := ⌊M * R⌋
    let box : Finset (ι → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-B) B
    let toBox (x : Shell j) : ι → ℤ := fun i ↦ ⌊bF.equivFun (fun τ ↦ realEmb τ ((N₀ : F) * x.1.1)) i⌋
    have htoBox_mem : ∀ x : Shell j, toBox x ∈ box := fun x ↦ by
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      let z : InfinitePlace F → ℝ := fun τ ↦ realEmb τ ((N₀ : F) * x.1.1)
      obtain ⟨m, hm⟩ := hspan_coord ((N₀ : F) * x.1.1) x.1.2.2.1
      have htoBox_eq : toBox x i = m i := by change ⌊bF.equivFun z i⌋ = m i; rw [hm i, Int.floor_intCast]
      have hz_le : ‖z‖ ≤ R := by
        rw [pi_norm_le_iff_of_nonneg (by linarith)]; intro τ
        calc ‖z τ‖ = (N₀ : ℝ) * |realEmb τ x.1.1| := by
              change |realEmb τ ((N₀ : F) * x.1.1)| = _; rw [map_mul, map_natCast, abs_mul, abs_of_pos hN₀_pos]
          _ ≤ (N₀ : ℝ) * (c_bal * |(Algebra.norm ℚ x.1.1 : ℝ)| ^ (1 / (g : ℝ))) := mul_le_mul_of_nonneg_left (x.1.2.2.2 τ) hN₀_pos.le
          _ ≤ (N₀ : ℝ) * (c_bal * (a₀ * 2 ^ (j + 1)) ^ (1 / (g : ℝ))) := by gcongr; exact x.2.2.le
          _ = R := by rw [Real.mul_rpow ha₀_pos.le (by positivity)]; simp [R, C_bal, mul_assoc]
      have hcoord : |(m i : ℝ)| ≤ M * R := by
        rw [← hm i]; calc |bF.equivFun z i| = ‖T z i‖ := rfl
          _ ≤ ‖T z‖ := norm_le_pi_norm (T z) i
          _ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
          _ ≤ M * R := mul_le_mul (by linarith) hz_le (norm_nonneg z) hM_pos.le
      rw [htoBox_eq]
      exact ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hcoord).1])),
        Int.le_floor.mpr (abs_le.mp hcoord).2⟩
    have htoBox_inj : Function.Injective toBox := fun x₁ x₂ heq ↦ by
      obtain ⟨m₁, hm₁⟩ := hspan_coord ((N₀ : F) * x₁.1.1) x₁.1.2.2.1
      obtain ⟨m₂, hm₂⟩ := hspan_coord ((N₀ : F) * x₂.1.1) x₂.1.2.2.1
      have hcoord_eq : ∀ i, bF.equivFun (fun τ ↦ realEmb τ ((N₀ : F) * x₁.1.1)) i =
          bF.equivFun (fun τ ↦ realEmb τ ((N₀ : F) * x₂.1.1)) i := fun i ↦ by
        have h1 : toBox x₁ i = m₁ i := by change ⌊bF.equivFun _ i⌋ = _; rw [hm₁ i, Int.floor_intCast]
        have h2 : toBox x₂ i = m₂ i := by change ⌊bF.equivFun _ i⌋ = _; rw [hm₂ i, Int.floor_intCast]
        rw [hm₁ i, hm₂ i, ← h1, ← h2, heq]
      have h_emb := bF.equivFun.injective (funext hcoord_eq)
      let τ₀ := Classical.arbitrary (InfinitePlace F)
      exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) ((realEmb τ₀).injective (congrFun h_emb τ₀))))
    have hfinite : Finite (Shell j) := Finite.of_injective (fun x ↦ (⟨toBox x, htoBox_mem x⟩ : box))
      (fun _ _ h ↦ htoBox_inj (congrArg Subtype.val h))
    let _ : Fintype (Shell j) := Fintype.ofFinite (Shell j)
    have hcard_le : (Fintype.card (Shell j) : ℝ) ≤ C_count * (2 : ℝ) ^ j := by
      have h1 : Fintype.card (Shell j) ≤ box.card := by
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective
          (fun x : Shell j ↦ (⟨toBox x, htoBox_mem x⟩ : box)) (fun _ _ h ↦ htoBox_inj (congrArg Subtype.val h))
      have hbox_card : (box.card : ℝ) ≤ (2 * M * R + 1) ^ g := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_ι, Int.card_Icc]; push_cast
        have hB0 : 0 ≤ B := Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (le_trans hC_bal_pos.le hR_ge))
        have hnat : ((B + 1 - -B).toNat : ℤ) = B + 1 - -B := Int.toNat_of_nonneg (by omega)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [← Int.cast_natCast, hnat]; push_cast; linarith [Int.floor_le (M * R)]) g
      have h2 : (2 * M * R + 1) ^ g ≤ ((2 * M + C_bal⁻¹) * R) ^ g := by
        refine pow_le_pow_left₀ (by positivity) ?_ g
        have hinv : 1 ≤ C_bal⁻¹ * R := (inv_mul_cancel₀ hC_bal_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hR_ge (by positivity))
        linarith [show (2 * M + C_bal⁻¹) * R = 2 * M * R + C_bal⁻¹ * R by ring]
      have h3 : ((2 * M + C_bal⁻¹) * R) ^ g = C_count * (2 : ℝ) ^ j := by
        have hrpow : ((2 ^ (j + 1 : ℕ) : ℝ) ^ (1 / (g : ℝ))) ^ g = (2 : ℝ) ^ (j + 1) := by
          rw [← Real.rpow_natCast _ g, ← Real.rpow_mul (by positivity), one_div_mul_cancel hg_pos'.ne', Real.rpow_one]
        rw [mul_pow, show R ^ g = C_bal ^ g * ((2 ^ (j + 1 : ℕ) : ℝ) ^ (1 / (g : ℝ))) ^ g by dsimp [R]; rw [mul_pow],
          hrpow, pow_succ, ← mul_assoc ((2 * M + C_bal⁻¹) ^ g), ← mul_pow]
        dsimp [C_count]; ring
      exact le_trans (by exact_mod_cast h1) (hbox_card.trans (h2.trans h3.le))
    calc ∑' x : Shell j, ENNReal.ofReal (|(Algebra.norm ℚ x.1.1 : ℝ)| ^ (-s))
        = ∑ x : Shell j, ENNReal.ofReal (|(Algebra.norm ℚ x.1.1 : ℝ)| ^ (-s)) := tsum_fintype _
      _ ≤ ∑ _x : Shell j, ENNReal.ofReal (a₀ ^ (-s) * (2 : ℝ) ^ (-s * (j : ℝ))) := by
          refine Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
          calc |(Algebra.norm ℚ x.1.1 : ℝ)| ^ (-s) ≤ (a₀ * 2 ^ j) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) x.2.1 (by linarith)
            _ = a₀ ^ (-s) * (2 : ℝ) ^ (-s * (j : ℝ)) := by
                rw [Real.mul_rpow ha₀_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]; ring_nf
      _ = (Fintype.card (Shell j) : ENNReal) * ENNReal.ofReal (a₀ ^ (-s) * (2 : ℝ) ^ (-s * (j : ℝ))) := by simp
      _ ≤ ENNReal.ofReal (C_count * (2 : ℝ) ^ j) * ENNReal.ofReal (a₀ ^ (-s) * (2 : ℝ) ^ (-s * (j : ℝ))) := by
          gcongr; simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard_le
      _ = ENNReal.ofReal (C_count * a₀ ^ (-s)) * (ENNReal.ofReal ((2 : ℝ) ^ (1 - s))) ^ j := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) j, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) j]
          calc C_count * (2 : ℝ) ^ (j : ℝ) * (a₀ ^ (-s) * (2 : ℝ) ^ (-s * (j : ℝ)))
              = C_count * a₀ ^ (-s) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-s * (j : ℝ))) := by ring
            _ = C_count * a₀ ^ (-s) * (2 : ℝ) ^ ((1 - s) * (j : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  have hinj : Function.Injective (fun x : S ↦ (⟨jOf x, ⟨x, hx_mem x⟩⟩ : Σ j : ℕ, Shell j)) :=
    fun _ _ h ↦ congrArg (fun p : (Σ j : ℕ, Shell j) ↦ p.2.1) h
  let Φ (p : Σ j : ℕ, Shell j) : ℝ≥0∞ := ENNReal.ofReal (|(Algebra.norm ℚ p.2.1.1 : ℝ)| ^ (-s))
  calc ∑' x : S, ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-s))
      ≤ ∑' p : (Σ j : ℕ, Shell j), Φ p := tsum_comp_le_tsum_of_injective hinj Φ
    _ = ∑' j : ℕ, ∑' x : Shell j, ENNReal.ofReal (|(Algebra.norm ℚ x.1.1 : ℝ)| ^ (-s)) := tsum_sigma' Φ
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (C_count * a₀ ^ (-s)) * (ENNReal.ofReal ((2 : ℝ) ^ (1 - s))) ^ j := tsum_le_tsum hshell_bound
    _ = ENNReal.ofReal (C_count * a₀ ^ (-s)) * ∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (1 - s))) ^ j := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [tsum_geometric_lt_top, ENNReal.ofReal_lt_one]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

end Lib.HilbertGalois
