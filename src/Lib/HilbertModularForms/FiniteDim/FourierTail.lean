module

public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.TypeStar

/-!
# Unit-free Fourier expansion and exponential trace-tail estimates

At an arbitrary cusp representative `h ∈ GL₂(𝔸ᶠ)`, the slice `z ↦ f(z, h)` of a Hilbert modular
form `f ∈ M_k(K₁(𝔫))` is holomorphic, periodic under a congruence period lattice `I`, and bounded
along `atImInfty`, though not necessarily invariant under the full group of totally positive units.

This file provides:
* `fourierCoeff_support_totallyPositive_of_isBigO`: unit-free Koecher support for bounded periodic
  holomorphic functions.
* `hasSum_fourier_of_isBigO`: unit-free convergent Fourier expansion on `ℍ^F`.
* `finite_dual_pos_trace_le`: finiteness of totally positive (or zero) elements in `I^∨` with
  bounded trace.
* `summable_exp_neg_trace_dual` and `exists_trace_bound_tail_le`: summability and arbitrarily small
  tail bounds for `∑_{b ∈ I^∨, b ≫ 0} exp(-c · Tr(b))`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Module NumberField UpperHalfPlane
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unit-free Koecher support: any holomorphic, `I`-periodic function bounded along `atImInfty`
has Fourier coefficients supported on `{0} ∪ {b ≫ 0}`. -/
theorem fourierCoeff_support_totallyPositive_of_isBigO {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    {b : F} (hb : fourierCoeff I φ b ≠ 0) :
    b = 0 ∨ NumberField.IsTotallyPositive b := by
  classical
  by_contra! h
  obtain ⟨w₀, _, hw₀⟩ := (NumberField.not_isTotallyPositive_iff_exists_lt_zero h.1).mp h.2
  obtain ⟨C, M, _, hMpos, hCM⟩ := exists_atImInfty_bound hbdd
  have hbound : ∀ Y : ℝ, M ≤ Y → ‖fourierCoeff I φ b‖ ≤
      C * Real.exp (2 * Real.pi * (realEmb w₀ b * Y + ∑ w ∈ Finset.univ.erase w₀, realEmb w b * M)) := fun Y hY ↦ by
    let y : InfinitePlace F → ℝ := fun w ↦ if w = w₀ then Y else M
    have hy : ∀ w, 0 < y w := fun w ↦ by dsimp [y]; split_ifs; exacts [hMpos.trans_le hY, hMpos]
    have hle := norm_fourierCoeff_le_exp hhol hper y hy (C := C)
      (fun t _ ↦ hCM _ fun w ↦ by simp only [realLinCombAt_im, y]; split_ifs <;> linarith) b
    have hsum : ∑ w, realEmb w b * y w = realEmb w₀ b * Y + ∑ w ∈ Finset.univ.erase w₀, realEmb w b * M := by
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ realEmb w b * y w) (Finset.mem_univ w₀)]
      exact congrArg₂ (· + ·) (by simp [y]) (Finset.sum_congr rfl fun w hw ↦ by simp [y, (Finset.mem_erase.mp hw).1])
    rwa [hsum] at hle
  have htend : Tendsto (fun Y : ℝ ↦ C * Real.exp (2 * Real.pi * (realEmb w₀ b * Y +
      ∑ w ∈ Finset.univ.erase w₀, realEmb w b * M))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp <| Filter.Tendsto.const_mul_atBot (by positivity) <|
      (Filter.Tendsto.const_mul_atTop_of_neg (show realEmb w₀ b < 0 from hw₀) tendsto_id).atBot_add
        tendsto_const_nhds).const_mul C
  exact hb <| norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.eventually_atTop.mpr ⟨M, hbound⟩)

private theorem sum_abs_dualEquiv_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) → ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w : InfinitePlace F, realEmb w b.1 := by
  let e := basisOfFractionalIdeal F I
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun b hb ↦ ?_⟩
  have hnn (w) : 0 ≤ realEmb w b.1 := hb.elim (fun h ↦ by simp [h]) fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  have htr (j) : ((dualEquiv I b j : ℤ) : ℝ) = ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
    exact_mod_cast (show ((dualEquiv I b j : ℤ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
      rw [← Rat.cast_intCast, dualEquiv_apply I b j, trace_eq_sum_realEmb, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  calc ∑ j, |(dualEquiv I b j : ℝ)| = ∑ j, |∑ w, realEmb w b.1 * realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ by rw [htr]
    _ ≤ ∑ j, ∑ w, realEmb w b.1 * |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)]
    _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w b.1 := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ K * ∑ w, realEmb w b.1 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ((Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)

private theorem summable_exp_neg_abs_pi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ι → ℤ ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|)) := by
  classical
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * |(m : ℝ)|)
  have hfn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) := summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm], hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]; refine summable_of_sum_le (c := (∑' m, f m) ^ Fintype.card ι) (fun n ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ f m), Finset.prod_const, Finset.card_univ])).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

private theorem realLinCombAt_eq_self (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : HilbertHalfSpace F) :
    realLinCombAt I (fun w ↦ (z w).im) (fun w ↦ (z w).im_pos) ((basisEmbRealEquiv I).symm fun w ↦ (z w).re) = z := by
  ext w; simp only [realLinCombAt_coe]
  have hre := congr_fun ((basisEmbRealEquiv I).apply_symm_apply fun w ↦ (z w).re) w; simp only [basisEmbRealEquiv_apply] at hre; rw [hre]; exact Complex.re_add_im (z w)

private theorem norm_fourierCoeff_mul_eF_le {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ) (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    {y₀ : InfinitePlace F → ℝ} (hy₀ : ∀ w, 0 < y₀ w) {C K δ : ℝ} (hC0 : 0 ≤ C) (hK : 0 < K) (hδ : 0 < δ)
    (hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y₀ hy₀ t)‖ ≤ C)
    (hKb : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}, (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) → ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w, realEmb w b.1)
    {z : HilbertHalfSpace F} (hz : ∀ w, y₀ w + δ ≤ (z w).im) (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤ C * Real.exp (-(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
  by_cases h0 : fourierCoeff I φ b.1 = 0
  · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hC0 (Real.exp_pos _).le
  have hbpos := fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd h0
  have hnn (w) : 0 ≤ realEmb w b.1 := hbpos.elim (fun h ↦ by simp [h]) fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  rw [norm_mul, show ‖eF b.1 z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im) from by rw [← realLinCombAt_eq_self I z, norm_eF_realLinCombAt]; simp [realLinCombAt_im]]
  refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y₀ hy₀ hC b.1) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
  have h1 : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hz w]) (hnn w)
  have hck : 2 * Real.pi * δ / K * K = 2 * Real.pi * δ := div_mul_cancel₀ _ hK.ne'
  calc 2 * Real.pi * ∑ w, realEmb w b.1 * y₀ w + -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im = -2 * Real.pi * ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by simp only [mul_sub, Finset.sum_sub_distrib]; ring
    _ ≤ -(2 * Real.pi * (δ * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
    _ = -(2 * Real.pi * δ / K * (K * ∑ w, realEmb w b.1)) := by rw [← mul_assoc (2 * Real.pi * δ / K), hck]; ring
    _ ≤ -(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))

private theorem integral_pi_haarAddCircle_prod_fourier {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (n : ℕ) (g : Fin n → ℤ), ∫ x : Fin n → UnitAddCircle, (∏ i, fourier (g i) (x i)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun n g ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ), integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (ν := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) : (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) = ∏ i, fourier (k (e i)) (x i) :=
    (Fintype.prod_equiv e (fun i ↦ fourier (k (e i)) (x i)) (fun j ↦ fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]; split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

private theorem eq_zero_of_integral_prod_fourier_eq_zero {ι : Type*} [Fintype ι] (h : C(ι → UnitAddCircle, ℂ))
    (hh : ∀ m : ι → ℤ, ∫ x, (∏ j, fourier (m j) (x j)) * h x ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = 0) : h = 0 := by
  classical
  let μ : Measure (ι → UnitAddCircle) := Measure.pi fun _ ↦ AddCircle.haarAddCircle; have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → UnitAddCircle) → E) (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let χ (m : ι → ℤ) : C(ι → UnitAddCircle, ℂ) := ⟨fun x ↦ ∏ j, fourier (m j) (x j), by fun_prop⟩
  let A : StarSubalgebra ℂ C(ι → UnitAddCircle, ℂ) := { toSubalgebra := Algebra.adjoin ℂ (Set.range χ), star_mem' := by change Algebra.adjoin ℂ (Set.range χ) ≤ star (Algebra.adjoin ℂ (Set.range χ)); refine Algebra.adjoin_le ?_; rintro _ ⟨m, rfl⟩; exact Algebra.subset_adjoin ⟨-m, by ext x; simp [χ]⟩ }
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy; refine ⟨_, ⟨χ (Pi.single j₀ 1), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, fun heq ↦ hj₀ ?_⟩
    have hpt (u : ι → UnitAddCircle) : χ (Pi.single j₀ 1) u = AddCircle.toCircle (u j₀) := by simp only [χ, ContinuousMap.coe_mk]; rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp
    dsimp only at heq; rw [hpt x, hpt y, Circle.coe_inj] at heq; exact AddCircle.injective_toCircle one_ne_zero heq
  have hspan : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range χ) := by
    apply Algebra.adjoin_eq_span_of_subset; refine Set.Subset.trans ?_ Submodule.subset_span
    intro _ hx; refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, by ext x; simp [χ]⟩ (fun _ _ _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by subst hm₁ hm₂; ext x; simp [χ, Finset.prod_mul_distrib]⟩) hx
  have hA : ∀ g ∈ A, ∫ x, g x * h x ∂μ = 0 := fun g hg ↦ by
    have hg' : g ∈ Submodule.span ℂ (Set.range χ) := hspan ▸ hg; clear hg; induction hg' using Submodule.span_induction with
    | mem _ hm => obtain ⟨m, rfl⟩ := hm; exact hh m
    | zero => simp
    | add f₁ f₂ _ _ ih1 ih2 => simp only [ContinuousMap.add_apply, add_mul]; rw [integral_add (hi (fun x ↦ f₁ x * h x) ((map_continuous f₁).mul (map_continuous h))) (hi (fun x ↦ f₂ x * h x) ((map_continuous f₂).mul (map_continuous h))), ih1, ih2, add_zero]
    | smul c _ _ ih => simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]; rw [integral_const_mul, ih, mul_zero]
  have hstar : ∫ x, (‖h x‖ ^ 2 : ℂ) ∂μ = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hmem : star h ∈ closure (A : Set C(ι → UnitAddCircle, ℂ)) := StarSubalgebra.topologicalClosure_coe A ▸ (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep ▸ trivial : star h ∈ A.topologicalClosure)
    obtain ⟨g, hgA, hgd⟩ := Metric.mem_closure_iff.mp hmem (ε / (‖h‖ + 1)) (by positivity)
    have hsub : ∫ x, (star h) x * h x ∂μ = ∫ x, (star h - g) x * h x ∂μ := by simp_rw [ContinuousMap.sub_apply, sub_mul]; rw [integral_sub (hi (fun x ↦ (star h) x * h x) ((map_continuous (star h)).mul (map_continuous h))) (hi (fun x ↦ g x * h x) ((map_continuous g).mul (map_continuous h))), hA g hgA, sub_zero]
    simp_rw [← (fun x ↦ by rw [ContinuousMap.star_apply, RCLike.star_def, Complex.conj_mul'] : ∀ x, ((star h) x * h x : ℂ) = (‖h x‖ ^ 2 : ℂ)), hsub, zero_add]
    exact ((norm_integral_le_integral_norm _).trans (integral_mono (hi (fun x ↦ ‖(star h - g) x * h x‖) ((map_continuous (star h - g)).mul (map_continuous h)).norm) (integrable_const ((ε / (‖h‖ + 1)) * ‖h‖)) fun x ↦ by
      rw [norm_mul]; exact mul_le_mul ((ContinuousMap.norm_coe_le_norm (star h - g) x).trans (by rw [← dist_eq_norm]; exact hgd.le)) (ContinuousMap.norm_coe_le_norm h x) (norm_nonneg _) (by positivity))).trans
      (by rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]; exact (mul_le_mul_of_nonneg_left (by linarith : ‖h‖ ≤ ‖h‖ + 1) (by positivity)).trans_eq (div_mul_cancel₀ ε (by positivity)))
  have hre : ∫ x, ‖h x‖ ^ 2 ∂μ = 0 := by have h1 := congrArg RCLike.re hstar; rw [← integral_re (hi _ (by fun_prop : Continuous fun x ↦ (‖h x‖ ^ 2 : ℂ)))] at h1; simpa [← Complex.ofReal_pow] using h1
  ext x₀; by_contra hx₀; have hpos : 0 < ‖h x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀); have hn2 : Continuous (fun x ↦ ‖h x‖ ^ 2) := (map_continuous h).norm.pow 2
  have hnhds := hn2.continuousAt.eventually (le_mem_nhds (half_lt_self hpos)); rw [nhds_pi] at hnhds; obtain ⟨_, U, hU, hsub⟩ := Filter.mem_pi'.mp hnhds; let V j := interior (U j)
  have hμV : 0 < μ.real (Set.pi Set.univ V) := by rw [measureReal_def, Measure.pi_pi]; exact ENNReal.toReal_pos (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (isOpen_interior.measure_pos AddCircle.haarAddCircle ⟨x₀ j, mem_interior_iff_mem_nhds.mpr (hU j)⟩).ne') (ENNReal.prod_lt_top (fun _ _ ↦ measure_lt_top _ _)).ne
  have hle : ‖h x₀‖ ^ 2 / 2 * μ.real (Set.pi Set.univ V) ≤ ∫ x, ‖h x‖ ^ 2 ∂μ := (by rw [setIntegral_const, smul_eq_mul, mul_comm] : ‖h x₀‖ ^ 2 / 2 * μ.real (Set.pi Set.univ V) = ∫ _x in Set.pi Set.univ V, ‖h x₀‖ ^ 2 / 2 ∂μ).trans_le ((setIntegral_mono_on (integrable_const _).integrableOn (hi _ hn2).integrableOn (MeasurableSet.univ_pi fun _ ↦ measurableSet_interior) fun x hx ↦ hsub fun j _ ↦ interior_subset (hx j (Set.mem_univ j))).trans (setIntegral_le_integral (hi _ hn2) (ae_of_all _ fun _ ↦ sq_nonneg _)))
  linarith [mul_pos (half_pos hpos) hμV]

/-- Unit-free convergent Fourier expansion on `ℍ^F` for any holomorphic, `I`-periodic function
bounded along `atImInfty`. -/
theorem hasSum_fourier_of_isBigO {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ)) (z : HilbertHalfSpace F) :
    HasSum
      (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        fourierCoeff I φ b.1 * eF b.1 z)
      (φ z) := by
  classical
  let y : InfinitePlace F → ℝ := fun w ↦ (z w).im; have hy : ∀ w, 0 < y w := fun w ↦ (z w).im_pos
  let t₀ := (basisEmbRealEquiv I).symm fun w ↦ (z w).re; have hz : realLinCombAt I y hy t₀ = z := realLinCombAt_eq_self I z
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let μ : Measure (ι → UnitAddCircle) := Measure.pi fun _ ↦ AddCircle.haarAddCircle; have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let g : (ι → ℝ) → ℂ := fun t ↦ φ (realLinCombAt I y hy t)
  have hg_per (n : ι → ℤ) (t : ι → ℝ) : g (t + fun j ↦ (n j : ℝ)) = g t := by
    dsimp [g]; rw [realLinCombAt_add_int]; exact hper _ ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (n j) (Submodule.subset_span ⟨j, rfl⟩))) _
  let G : C(ι → UnitAddCircle, ℂ) := ⟨periodicLift g, continuous_periodicLift (continuous_comp_realLinCombAt hhol y hy) hg_per⟩
  let χ (m : ι → ℤ) (x : ι → UnitAddCircle) : ℂ := ∏ j, fourier (m j) (x j); let c (m : ι → ℤ) : ℂ := ∫ x, χ (-m) x * G x ∂μ
  have hχ_norm (m x) : ‖χ m x‖ = 1 := by simp [χ, norm_prod]
  have hterm (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
      fourierCoeff I φ b.1 * eF b.1 z = c (dualEquiv I b) * χ (dualEquiv I b) (fun j ↦ (t₀ j : UnitAddCircle)) := by
    have hinv (m x) : (χ m x)⁻¹ = χ (-m) x := by simp only [χ, ← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun j _ ↦ inv_eq_of_mul_eq_one_right (by rw [← fourier_add, Pi.neg_apply, add_neg_cancel, fourier_zero])
    have hcoeff : fourierCoeff I φ b.1 = (Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * y w) : ℂ) * c (dualEquiv I b) := by
      rw [fourierCoeff_eq_integral_shift hhol hper b.2 y hy]
      have hint (t : ι → ℝ) : φ (realLinCombAt I y hy t) * (eF b.1 (realLinCombAt I y hy t))⁻¹ = (Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * y w) : ℂ) * (χ (-dualEquiv I b) (fun j ↦ (t j : UnitAddCircle)) * G (fun j ↦ (t j : UnitAddCircle))) := by
        rw [eF_realLinCombAt_eq, mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, show -(-2 * Real.pi * ∑ w, realEmb w b.1 * y w) = 2 * Real.pi * ∑ w, realEmb w b.1 * y w by ring]
        change g t * (_ * (χ (dualEquiv I b) (fun j ↦ (t j : UnitAddCircle)))⁻¹) = _; rw [hinv, show G (fun j ↦ (t j : UnitAddCircle)) = g t from periodicLift_coe hg_per t]; ring
      simp_rw [hint, integral_const_mul, unitCube]; rw [integral_piIcc_eq_torus ((by fun_prop : Continuous fun x ↦ χ (-dualEquiv I b) x * G x).measurable)]
    rw [hcoeff, ← hz, eF_realLinCombAt_eq, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, show 2 * Real.pi * ∑ w, realEmb w b.1 * y w + -2 * Real.pi * ∑ w, realEmb w b.1 * y w = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hc_sum : Summable (fun m : ι → ℤ ↦ ‖c m‖) := by
    let y' : InfinitePlace F → ℝ := fun w ↦ y w / 2; have hy' (w) : 0 < y' w := half_pos (z w).im_pos
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y' hy').norm.continuousOn
    obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le I; have hδ : 0 < Finset.univ.inf' Finset.univ_nonempty y' := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy' w
    have hb : Summable (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦ ‖fourierCoeff I φ b.1 * eF b.1 z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ norm_fourierCoeff_mul_eF_le hhol hper hbdd hy' (norm_nonneg _) hK hδ (fun _ ht ↦ ht₁ ht) hKb (fun w ↦ by linarith [Finset.inf'_le y' (Finset.mem_univ w), show y' w + y' w = (z w).im from add_halves _]) b)
        (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hδ) hK))).mul_left _)
    exact (dualEquiv I).summable_iff.mp (hb.congr fun b ↦ by change ‖fourierCoeff I φ b.1 * eF b.1 z‖ = ‖c (dualEquiv I b)‖; rw [hterm b, norm_mul, hχ_norm, mul_one])
  let S : C(ι → UnitAddCircle, ℂ) := ⟨fun x ↦ ∑' m, c m * χ m x, continuous_tsum (fun m ↦ by simp only [χ]; fun_prop) hc_sum fun m x ↦ by rw [norm_mul, hχ_norm, mul_one]⟩
  have hS (k : ι → ℤ) : ∫ x, χ k x * (G - S) x ∂μ = 0 := by
    have hint : ∫ x, χ k x * S x ∂μ = c (-k) := by
      have h1 (m : ι → ℤ) (x) : χ k x * (c m * χ m x) = c m * χ (m + k) x := by rw [mul_left_comm]; congr 1; simp only [χ, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by rw [← fourier_add, add_comm, Pi.add_apply]
      have hterm_eq (m : ι → ℤ) : ∫ x, χ k x * (c m * χ m x) ∂μ = c m * if m + k = 0 then 1 else 0 := by simp_rw [h1, integral_const_mul]; dsimp only [χ]; rw [integral_pi_haarAddCircle_prod_fourier]
      calc ∫ x, χ k x * S x ∂μ = ∫ x, ∑' m, χ k x * (c m * χ m x) ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ by change χ k x * ∑' m, c m * χ m x = _; rw [← tsum_mul_left])
        _ = ∑' m, c m * if m + k = 0 then 1 else 0 := by rw [← integral_tsum_of_summable_integral_norm (fun m ↦ Continuous.integrable_of_hasCompactSupport (by simp only [χ]; fun_prop) (HasCompactSupport.of_compactSpace _)) (hc_sum.congr fun m ↦ by simp [hχ_norm])]; simp_rw [hterm_eq]
        _ = c (-k) := by rw [tsum_eq_single (-k) fun m hm ↦ by simp [add_eq_zero_iff_eq_neg.not.mpr hm]]; simp
    rw [show (fun x ↦ χ k x * (G - S) x) = fun x ↦ χ k x * G x - χ k x * S x from funext fun x ↦ by simp [mul_sub], integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)), hint]; simp [c]
  have hval : S (fun j ↦ (t₀ j : UnitAddCircle)) = φ z := by
    have h0 := congr_fun (congrArg DFunLike.coe (eq_zero_of_integral_prod_fourier_eq_zero (G - S) hS)) (fun j ↦ (t₀ j : UnitAddCircle))
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_zero, Pi.zero_apply, sub_eq_zero] at h0; rw [← h0, ← hz]; exact periodicLift_coe hg_per t₀
  have H : HasSum (fun m : ι → ℤ ↦ c m * χ m (fun j ↦ (t₀ j : UnitAddCircle))) (φ z) := by rw [← hval]; exact (Summable.of_norm_bounded hc_sum fun m ↦ by rw [norm_mul, hχ_norm, mul_one]).hasSum
  simpa [Function.comp_def, hterm] using (dualEquiv I).hasSum_iff.mpr H

/-- For any fractional ideal `I` and real bound `B`, only finitely many elements `b ∈ I^∨` are
zero or totally positive with `Tr(b) ≤ B`. -/
theorem finite_dual_pos_trace_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (B : ℝ) :
    {b : F | b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
      (b = 0 ∨ NumberField.IsTotallyPositive b) ∧
      ∑ w : InfinitePlace F, realEmb w b ≤ B}.Finite := by
  classical
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le I
  let N : ℤ := ⌈K * B⌉
  let S : Set (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ) :=
    {g | ∀ j, g j ∈ Set.Icc (-N) N}
  have hS : S.Finite := Set.Finite.pi' fun _ ↦ Set.finite_Icc (-N) N
  let : Finite S := hS.to_subtype
  let f : {b : F | b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
      (b = 0 ∨ NumberField.IsTotallyPositive b) ∧
      ∑ w : InfinitePlace F, realEmb w b ≤ B} → S := fun b ↦
    ⟨dualEquiv I ⟨b.1, b.2.1⟩, fun j ↦ by
      have h1 : |(dualEquiv I ⟨b.1, b.2.1⟩ j : ℝ)| ≤ K * B := by
        calc |(dualEquiv I ⟨b.1, b.2.1⟩ j : ℝ)|
            ≤ ∑ j', |(dualEquiv I ⟨b.1, b.2.1⟩ j' : ℝ)| :=
              Finset.single_le_sum (f := fun j' ↦ |(dualEquiv I ⟨b.1, b.2.1⟩ j' : ℝ)|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          _ ≤ K * ∑ w, realEmb w b.1 := hKb ⟨b.1, b.2.1⟩ b.2.2.1
          _ ≤ K * B := mul_le_mul_of_nonneg_left b.2.2.2 hK.le
      exact_mod_cast abs_le.mp (h1.trans (Int.le_ceil _))⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    have h1 : dualEquiv I ⟨a.1, a.2.1⟩ = dualEquiv I ⟨b.1, b.2.1⟩ := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.mk.inj ((dualEquiv I).injective h1))
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

open Classical in
/-- Summability of the exponential trace series `∑_{b ∈ I^∨, b ≫ 0} exp(-c · Tr(b))` for `c > 0`. -/
theorem summable_exp_neg_trace_dual (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {c : ℝ} (hc : 0 < c) :
    Summable fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      if NumberField.IsTotallyPositive b.1 then
        Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1)
      else 0 := by
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le I
  refine Summable.of_nonneg_of_le (fun b ↦ by split_ifs <;> positivity) (fun b ↦ ?_)
    ((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi (div_pos hc hK)))
  split_ifs with hb
  · refine Real.exp_le_exp.mpr ?_
    have h2 : (1 / K) * ∑ j, |(dualEquiv I b j : ℝ)| ≤ ∑ w, realEmb w b.1 := by
      rw [one_div, inv_mul_le_iff₀ hK]; exact hKb b (Or.inr hb)
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [← mul_assoc, mul_one_div] at h3
    linarith
  · exact (Real.exp_pos _).le

open Classical in
/-- Tail bound for the exponential trace series: for every `c > 0` and `ε > 0`, there is `B ≥ 0`
such that the sum over totally positive `b ∈ I^∨` with `Tr(b) > B` is at most `ε`. -/
theorem exists_trace_bound_tail_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {c : ℝ} (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
        if NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1 then
          Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1)
        else 0) ≤ ε := by
  let f : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} → ℝ := fun b ↦
    if NumberField.IsTotallyPositive b.1 then Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1) else 0
  have hf : Summable f := summable_exp_neg_trace_dual I hc
  have hnn : ∀ b, 0 ≤ f b := fun b ↦ by dsimp [f]; split_ifs <;> positivity
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hf.hasSum ε hε
  let B : ℝ := if h : s.Nonempty then max 0 (s.sup' h fun b ↦ ∑ w : InfinitePlace F, realEmb w b.1) else 0
  have hB0 : 0 ≤ B := by dsimp [B]; split_ifs; exacts [le_max_left _ _, le_rfl]
  have hBs : ∀ b ∈ s, ∑ w : InfinitePlace F, realEmb w b.1 ≤ B := fun b hb ↦ by
    dsimp [B]; split_ifs with h
    · exact (Finset.le_sup' (fun b ↦ ∑ w : InfinitePlace F, realEmb w b.1) hb).trans (le_max_right _ _)
    · exact absurd ⟨b, hb⟩ h
  let g : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} → ℝ := fun b ↦
    if NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1 then
      Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1)
    else 0
  have hgle : ∀ b, g b ≤ if b ∈ s then 0 else f b := fun b ↦ by
    by_cases hbs : b ∈ s
    · simp only [g, hbs, ↓reduceIte, not_lt.mpr (hBs b hbs), and_false, le_rfl]
    · by_cases htp : NumberField.IsTotallyPositive b.1
      · simp only [g, f, hbs, htp, ↓reduceIte, true_and]
        split_ifs <;> linarith [Real.exp_pos (-c * ∑ w : InfinitePlace F, realEmb w b.1)]
      · simp only [g, f, hbs, htp, ↓reduceIte, false_and, le_rfl]
  have hs_sum : Summable (fun b ↦ if b ∈ s then f b else 0) :=
    summable_of_ne_finset_zero (s := s) fun b hb ↦ by simp [hb]
  have hcomp_sum : Summable (fun b ↦ if b ∈ s then 0 else f b) :=
    (hf.sub hs_sum).congr fun b ↦ by split_ifs <;> ring
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun b ↦ by dsimp [g]; split_ifs <;> positivity) hgle hcomp_sum
  have htsum_ite : (∑' b, if b ∈ s then f b else 0) = ∑ b ∈ s, f b :=
    (tsum_eq_sum (s := s) fun b hb ↦ by simp [hb]).trans
      (Finset.sum_congr rfl fun b hb ↦ by simp [hb])
  have htsum_comp : (∑' b, if b ∈ s then 0 else f b) = (∑' b, f b) - ∑ b ∈ s, f b := by
    have hsplit : (fun b ↦ if b ∈ s then 0 else f b) = fun b ↦ f b - if b ∈ s then f b else 0 :=
      funext fun b ↦ by split_ifs <;> ring
    rw [hsplit, hf.tsum_sub hs_sum, htsum_ite]
  have hdist : (∑' b, f b) - ∑ b ∈ s, f b < ε := by
    have hsum_le := hf.sum_le_tsum s fun b _ ↦ hnn b
    have hs' := hs s Finset.Subset.rfl
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsum_le)] at hs'
  refine ⟨B, hB0, ?_⟩
  exact (hg_sum.tsum_le_tsum hgle hcomp_sum).trans (htsum_comp.symm ▸ hdist.le)

end Lib.HilbertModularForms
