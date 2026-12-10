module

public import Lib.ClassField.Places.ProfiniteGalois
public import Lib.HilbertGalois.Rational.SplittingPrimes
public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.NumberTheory.ModularForms.Hilbert.Koecher

/-!
# Koecher's principle and cuspidal vanishing without a priori boundedness

* `fourierCoeff_support_of_unitSubgroup`: for `K_d = ℚ(√d)` (`[K_d : ℚ] = 2`), a holomorphic
  `I`-periodic function invariant under `diag(u², 1)` for a finite-index subgroup `U ≤ (𝓞 K_d)ˣ`
  automatically has Fourier coefficients supported on `{0} ∪ {b ≫ 0}` (no a priori `=O[atImInfty] 1`
  needed!).
* `hasSum_fourier_of_totallyPositive_support`: convergent Fourier series from totally-positive
  support alone (iterated 1D `hasSum_fourier_series_of_summable`).
* `tendsto_atImInfty_of_unitSubgroup_and_zero`: vanishing `φ → 0` along `atImInfty` as soon as
  `fourierCoeff I φ 0 = 0`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois.Rational

private theorem card_infinitePlace_realQuadField (d : ℕ) [Fact d.Prime]
    [NumberField.IsTotallyReal (realQuadField d)] :
    Fintype.card (InfinitePlace (realQuadField d)) = 2 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
    ← NumberField.IsTotallyReal.finrank, finrank_realQuadField_of_prime Fact.out]

private theorem sum_abs_dualEquiv_le {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) →
      ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w : InfinitePlace F, realEmb w b.1 := by
  let e := basisOfFractionalIdeal F I
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun b hb ↦ ?_⟩
  have hnn (w) : 0 ≤ realEmb w b.1 := hb.elim (fun h ↦ by simp [h]) fun hp ↦
    (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  have htr (j) : ((dualEquiv I b j : ℤ) : ℝ) = ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
    exact_mod_cast (show ((dualEquiv I b j : ℤ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
      rw [← Rat.cast_intCast, dualEquiv_apply I b j, trace_eq_sum_realEmb, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  calc ∑ j, |(dualEquiv I b j : ℝ)|
      = ∑ j, |∑ w, realEmb w b.1 * realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ by rw [htr]
    _ ≤ ∑ j, ∑ w, realEmb w b.1 * |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)]
    _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w b.1 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ K * ∑ w, realEmb w b.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)

private theorem summable_exp_neg_abs_pi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ι → ℤ ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|)) := by
  classical
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * |(m : ℝ)|)
  have hfn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm], hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' m, f m) ^ Fintype.card ι) (fun n ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ f m), Finset.prod_const, Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

private theorem realLinCombAt_eq_self {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : HilbertHalfSpace F) :
    realLinCombAt I (fun w ↦ (z w).im) (fun w ↦ (z w).im_pos) ((basisEmbRealEquiv I).symm fun w ↦ (z w).re) = z := by
  ext w; simp only [realLinCombAt_coe]
  have hre := congr_fun ((basisEmbRealEquiv I).apply_symm_apply fun w ↦ (z w).re) w
  simp only [basisEmbRealEquiv_apply] at hre; rw [hre]; exact Complex.re_add_im (z w)

private theorem norm_fourierCoeff_mul_eF_le_of_supp {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hsupp : ∀ b, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b)
    {y₀ : InfinitePlace F → ℝ} (hy₀ : ∀ w, 0 < y₀ w) {C K δ : ℝ} (hC0 : 0 ≤ C) (hK : 0 < K) (hδ : 0 < δ)
    (hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y₀ hy₀ t)‖ ≤ C)
    (hKb : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) → ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w, realEmb w b.1)
    {z : HilbertHalfSpace F} (hz : ∀ w, y₀ w + δ ≤ (z w).im)
    (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤ C * Real.exp (-(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
  by_cases h0 : fourierCoeff I φ b.1 = 0
  · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hC0 (Real.exp_pos _).le
  have hbpos := hsupp b.1 h0
  have hnn (w) : 0 ≤ realEmb w b.1 := hbpos.elim (fun h ↦ by simp [h]) fun hp ↦
    (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  rw [norm_mul, show ‖eF b.1 z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im) from by
    rw [← realLinCombAt_eq_self I z, norm_eF_realLinCombAt]; simp [realLinCombAt_im]]
  refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y₀ hy₀ hC b.1) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
  have h1 : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hz w]) (hnn w)
  have hck : 2 * Real.pi * δ / K * K = 2 * Real.pi * δ := div_mul_cancel₀ _ hK.ne'
  calc 2 * Real.pi * ∑ w, realEmb w b.1 * y₀ w + -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im
      = -2 * Real.pi * ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by simp only [mul_sub, Finset.sum_sub_distrib]; ring
    _ ≤ -(2 * Real.pi * (δ * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
    _ = -(2 * Real.pi * δ / K * (K * ∑ w, realEmb w b.1)) := by rw [← mul_assoc (2 * Real.pi * δ / K), hck]; ring
    _ ≤ -(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))

private theorem hasSum_fourier_2d (F : C(UnitAddCircle × UnitAddCircle, ℂ)) {c : ℤ × ℤ → ℂ}
    (hc_eq : ∀ m : ℤ × ℤ, c m = ∫ p : UnitAddCircle × UnitAddCircle,
      (fourier (-m.1) p.1 * fourier (-m.2) p.2) * F p ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
    (hc_sum : Summable (fun m : ℤ × ℤ ↦ ‖c m‖)) (p : UnitAddCircle × UnitAddCircle) :
    HasSum (fun m : ℤ × ℤ ↦ c m * (fourier m.1 p.1 * fourier m.2 p.2)) (F p) := by
  let μ₁ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let Hfun (m₂ : ℤ) (x₁ : UnitAddCircle) : ℂ := ∫ x₂ : UnitAddCircle, fourier (-m₂) x₂ * F (x₁, x₂) ∂μ₁
  have hH_cont (m₂ : ℤ) : Continuous (Hfun m₂) := by
    rw [continuous_iff_continuousAt]; intro x₀
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖F‖)
      (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun x₂ ↦ fourier (-m₂) x₂ * F (x, x₂)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun x₂ ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]; exact ContinuousMap.norm_coe_le_norm F (x, x₂))
      (integrable_const _) (ae_of_all _ fun x₂ ↦ (by fun_prop : Continuous fun x ↦ fourier (-m₂) x₂ * F (x, x₂)).continuousAt)
  let H (m₂ : ℤ) : C(UnitAddCircle, ℂ) := ⟨Hfun m₂, hH_cont m₂⟩
  have hH_coeff (m₁ m₂ : ℤ) : _root_.fourierCoeff (H m₂) m₁ = c (m₁, m₂) := by
    rw [hc_eq (m₁, m₂)]; change ∫ x₁ : UnitAddCircle, fourier (-m₁) x₁ * Hfun m₂ x₁ ∂μ₁ = _
    simp_rw [Hfun, ← integral_const_mul, ← mul_assoc]
    rw [← integral_prod (fun q : UnitAddCircle × UnitAddCircle ↦ (fourier (-m₁) q.1 * fourier (-m₂) q.2) * F q)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  have hH_val (m₂ : ℤ) (x₁ : UnitAddCircle) : HasSum (fun m₁ : ℤ ↦ c (m₁, m₂) * fourier m₁ x₁) (H m₂ x₁) := by
    have h1 : Summable (_root_.fourierCoeff (H m₂)) :=
      (hc_sum.of_norm.prod_symm.prod_factor m₂).congr fun m₁ ↦ (hH_coeff m₁ m₂).symm
    simpa [hH_coeff, smul_eq_mul] using _root_.has_pointwise_sum_fourier_series_of_summable h1 x₁
  let Gx : C(UnitAddCircle, ℂ) := ⟨fun x₂ ↦ F (p.1, x₂), by fun_prop⟩
  have hGx_coeff (m₂ : ℤ) : _root_.fourierCoeff Gx m₂ = H m₂ p.1 := rfl
  have hGx_sum : Summable (_root_.fourierCoeff Gx) := by
    refine Summable.of_norm_bounded hc_sum.prod_symm.prod fun m₂ ↦ ?_
    rw [hGx_coeff m₂, ← (hH_val m₂ p.1).tsum_eq]
    refine (norm_tsum_le_tsum_norm ((hc_sum.prod_symm.prod_factor m₂).congr fun m₁ ↦ by
      simp [fourier_apply, Circle.norm_coe])).trans_eq ?_
    exact tsum_congr fun m₁ ↦ by simp [fourier_apply, Circle.norm_coe]
  have h2 := _root_.has_pointwise_sum_fourier_series_of_summable hGx_sum p.2
  simp only [Gx, ContinuousMap.coe_mk, smul_eq_mul] at h2
  have hprod_sum : Summable (fun m : ℤ × ℤ ↦ c m * (fourier m.1 p.1 * fourier m.2 p.2)) :=
    Summable.of_norm (hc_sum.congr fun m ↦ by simp [fourier_apply, Circle.norm_coe])
  have hval : ∑' m : ℤ × ℤ, c m * (fourier m.1 p.1 * fourier m.2 p.2) = F p := by
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (fun m : ℤ × ℤ ↦ c m * (fourier m.1 p.1 * fourier m.2 p.2))]
    have hswap : ∑' q : ℤ × ℤ, c ((Equiv.prodComm ℤ ℤ) q) *
        (fourier ((Equiv.prodComm ℤ ℤ) q).1 p.1 * fourier ((Equiv.prodComm ℤ ℤ) q).2 p.2) =
        ∑' m₂ : ℤ, ∑' m₁ : ℤ, c (m₁, m₂) * (fourier m₁ p.1 * fourier m₂ p.2) :=
      hprod_sum.prod_symm.tsum_prod
    have hsum_m₂ (m₂ : ℤ) : ∑' m₁ : ℤ, c (m₁, m₂) * (fourier m₁ p.1 * fourier m₂ p.2) =
        _root_.fourierCoeff Gx m₂ * fourier m₂ p.2 := by
      rw [hGx_coeff m₂, ← (hH_val m₂ p.1).tsum_eq, ← tsum_mul_right]
      exact tsum_congr fun m₁ ↦ by dsimp; ring
    rw [hswap, tsum_congr hsum_m₂]
    exact h2.tsum_eq
  exact hval ▸ hprod_sum.hasSum

/-- Unbounded Koecher support theorem on `K_d = ℚ(√d)`: holomorphy + `I`-periodicity + invariance
under squares of a finite-index unit subgroup `U ≤ (𝓞 K_d)ˣ` forces all nonzero Fourier
coefficients to lie in `{0} ∪ {b ≫ 0}`. -/
theorem fourierCoeff_support_of_unitSubgroup {d : ℕ} [Fact d.Prime]
    [NumberField.IsTotallyReal (realQuadField d)]
    {I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ}
    {φ : HilbertHalfSpace (realQuadField d) → ℂ}
    (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {U : Subgroup (𝓞 (realQuadField d))ˣ} (hU : U.index ≠ 0)
    (hunit : ∀ u ∈ U, ∀ z,
      φ (diagGLF (Units.map (algebraMap (𝓞 (realQuadField d)) (realQuadField d)).toMonoidHom
        (u ^ 2)) 1 • z) = φ z)
    {b : realQuadField d} (hb : fourierCoeff I φ b ≠ 0) :
    b = 0 ∨ NumberField.IsTotallyPositive b := by
  by_contra! h
  have hF : 1 < Fintype.card (InfinitePlace (realQuadField d)) := by rw [card_infinitePlace_realQuadField]; norm_num
  let y : InfinitePlace (realQuadField d) → ℝ := fun _ ↦ 1
  have hy : ∀ w, 0 < y w := fun _ ↦ zero_lt_one
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y hy).norm.continuousOn
  let C : ℝ := max 1 ‖φ (realLinCombAt I y hy t₀)‖
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y hy t)‖ ≤ C := fun _ ht ↦ (ht₀ ht).trans (le_max_right _ _)
  have htend : Tendsto (fun B : ℝ ↦ C * Real.exp (2 * Real.pi * B)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot (by positivity) tendsto_id)).const_mul C
  obtain ⟨B, hB⟩ := (htend.eventually_lt_const (norm_pos_iff.mpr hb)).exists
  obtain ⟨u, hu, hlt⟩ := TauCeti.HilbertCusp.exists_mem_sum_lt_of_not_isTotallyPositive hU hF h.1 h.2 hy B
  have hfc := fourierCoeff_unit_mul hhol hper (NumberField.sq_mem_totallyPositiveIntegerUnits u) (hunit u hu) b
  have hle := norm_fourierCoeff_le_exp hhol hper y hy hC (((u : 𝓞 (realQuadField d)) : realQuadField d) ^ 2 * b)
  have hu_eq : (((u ^ 2 : (𝓞 (realQuadField d))ˣ) : 𝓞 (realQuadField d)) : realQuadField d) * b =
      ((u : 𝓞 (realQuadField d)) : realQuadField d) ^ 2 * b := by simp only [Units.val_pow_eq_pow_val, map_pow]
  rw [← hu_eq, hfc] at hle
  have hlt_exp : C * Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d),
      realEmb w (((u : 𝓞 (realQuadField d)) : realQuadField d) ^ 2 * b) * y w) < C * Real.exp (2 * Real.pi * B) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (by positivity))) hC0
  exact absurd (hle.trans_lt (hlt_exp.trans hB)) (lt_irrefl _)

/-- Convergent Fourier expansion of any holomorphic `I`-periodic function on `ℍ²` whose Fourier
coefficients are supported on `{0} ∪ {b ≫ 0}`. -/
theorem hasSum_fourier_of_totallyPositive_support {d : ℕ} [Fact d.Prime]
    [NumberField.IsTotallyReal (realQuadField d)]
    {I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ}
    {φ : HilbertHalfSpace (realQuadField d) → ℂ}
    (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hsupp : ∀ b, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b)
    (z : HilbertHalfSpace (realQuadField d)) :
    HasSum
      (fun b : {x : realQuadField d //
          x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦
        fourierCoeff I φ b.1 * eF b.1 z)
      (φ z) := by
  classical
  let y : InfinitePlace (realQuadField d) → ℝ := fun w ↦ (z w).im
  have hy : ∀ w, 0 < y w := fun w ↦ (z w).im_pos
  let t₀ := (basisEmbRealEquiv I).symm fun w ↦ (z w).re
  have hz : realLinCombAt I y hy t₀ = z := realLinCombAt_eq_self I z
  let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  let μ : Measure (ι → UnitAddCircle) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let g : (ι → ℝ) → ℂ := fun t ↦ φ (realLinCombAt I y hy t)
  have hg_per (n : ι → ℤ) (t : ι → ℝ) : g (t + fun j ↦ (n j : ℝ)) = g t := by
    dsimp [g]; rw [realLinCombAt_add_int]
    exact hper _ ((mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mp
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (n j) (Submodule.subset_span ⟨j, rfl⟩))) _
  let G : C(ι → UnitAddCircle, ℂ) :=
    ⟨periodicLift g, continuous_periodicLift (continuous_comp_realLinCombAt hhol y hy) hg_per⟩
  let χ (m : ι → ℤ) (x : ι → UnitAddCircle) : ℂ := ∏ j, fourier (m j) (x j)
  let c (m : ι → ℤ) : ℂ := ∫ x, χ (-m) x * G x ∂μ
  have hχ_norm (m x) : ‖χ m x‖ = 1 := by simp [χ, norm_prod]
  have hterm (b : {x : realQuadField d //
      x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))}) :
      fourierCoeff I φ b.1 * eF b.1 z = c (dualEquiv I b) * χ (dualEquiv I b) (fun j ↦ (t₀ j : UnitAddCircle)) := by
    have hinv (m x) : (χ m x)⁻¹ = χ (-m) x := by
      simp only [χ, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ inv_eq_of_mul_eq_one_right (by rw [← fourier_add, Pi.neg_apply, add_neg_cancel, fourier_zero])
    have hcoeff : fourierCoeff I φ b.1 = (Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * y w) : ℂ) * c (dualEquiv I b) := by
      rw [fourierCoeff_eq_integral_shift hhol hper b.2 y hy]
      have hint (t : ι → ℝ) : φ (realLinCombAt I y hy t) * (eF b.1 (realLinCombAt I y hy t))⁻¹ =
          (Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * y w) : ℂ) *
            (χ (-dualEquiv I b) (fun j ↦ (t j : UnitAddCircle)) * G (fun j ↦ (t j : UnitAddCircle))) := by
        rw [eF_realLinCombAt_eq, mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg,
          show -(-2 * Real.pi * ∑ w, realEmb w b.1 * y w) = 2 * Real.pi * ∑ w, realEmb w b.1 * y w by ring]
        change g t * (_ * (χ (dualEquiv I b) (fun j ↦ (t j : UnitAddCircle)))⁻¹) = _
        rw [hinv, show G (fun j ↦ (t j : UnitAddCircle)) = g t from periodicLift_coe hg_per t]; ring
      simp_rw [hint, integral_const_mul, unitCube]
      rw [integral_piIcc_eq_torus ((by fun_prop : Continuous fun x ↦ χ (-dualEquiv I b) x * G x).measurable)]
    rw [hcoeff, ← hz, eF_realLinCombAt_eq, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add,
      show 2 * Real.pi * ∑ w, realEmb w b.1 * y w + -2 * Real.pi * ∑ w, realEmb w b.1 * y w = 0 by ring,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hc_sum : Summable (fun m : ι → ℤ ↦ ‖c m‖) := by
    let y' : InfinitePlace (realQuadField d) → ℝ := fun w ↦ y w / 2
    have hy' (w) : 0 < y' w := half_pos (z w).im_pos
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y' hy').norm.continuousOn
    obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le I
    have hδ : 0 < Finset.univ.inf' Finset.univ_nonempty y' := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy' w
    have hb : Summable (fun b : {x : realQuadField d //
        x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦
        ‖fourierCoeff I φ b.1 * eF b.1 z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun b ↦ norm_fourierCoeff_mul_eF_le_of_supp hhol hper hsupp hy' (norm_nonneg _) hK hδ
          (fun _ ht ↦ ht₁ ht) hKb
          (fun w ↦ by linarith [Finset.inf'_le y' (Finset.mem_univ w), show y' w + y' w = (z w).im from add_halves _]) b)
        (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hδ) hK))).mul_left _)
    exact (dualEquiv I).summable_iff.mp (hb.congr fun b ↦ by
      change ‖fourierCoeff I φ b.1 * eF b.1 z‖ = ‖c (dualEquiv I b)‖; rw [hterm b, norm_mul, hχ_norm, mul_one])
  have hcard : Fintype.card ι = 2 := by rw [card_chooseBasis_eq_card_infinitePlace, card_infinitePlace_realQuadField]
  let e : ι ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hcard])
  let eIdx : (ι → ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun m ↦ (m (e.symm 0), m (e.symm 1))
      invFun := fun p j ↦ if e j = 0 then p.1 else p.2
      left_inv := fun m ↦ funext fun j ↦ by
        rcases (by omega : (e j).val = 0 ∨ (e j).val = 1) with h | h
        · have hej : e j = 0 := Fin.ext h; have hj : e.symm 0 = j := e.symm_apply_eq.mpr hej.symm; simp [hej, hj]
        · have hej : e j = 1 := Fin.ext h; have hj : e.symm 1 = j := e.symm_apply_eq.mpr hej.symm; simp [hej, hj]
      right_inv := fun p ↦ by ext <;> simp }
  let toTorus : UnitAddCircle × UnitAddCircle → (ι → UnitAddCircle) := fun p j ↦ if e j = 0 then p.1 else p.2
  let ofTorus : (ι → UnitAddCircle) → UnitAddCircle × UnitAddCircle := fun x ↦ (x (e.symm 0), x (e.symm 1))
  have hto_of (x) : toTorus (ofTorus x) = x := funext fun j ↦ by
    dsimp [toTorus, ofTorus]
    rcases (by omega : (e j).val = 0 ∨ (e j).val = 1) with h | h
    · have hej : e j = 0 := Fin.ext h; have hj : e.symm 0 = j := e.symm_apply_eq.mpr hej.symm; simp [hej, hj]
    · have hej : e j = 1 := Fin.ext h; have hj : e.symm 1 = j := e.symm_apply_eq.mpr hej.symm; simp [hej, hj]
  have hcont_to : Continuous toTorus := by
    refine continuous_pi fun j ↦ ?_; dsimp [toTorus]; split_ifs <;> [exact continuous_fst; exact continuous_snd]
  have hmp_to : MeasurePreserving toTorus (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) μ := by
    let μ₁ : Measure UnitAddCircle := AddCircle.haarAddCircle
    have h1 := measurePreserving_piCongrLeft (fun _ ↦ μ₁) e.symm
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ₁) 0).symm
    have h3 := (MeasurePreserving.id μ₁).prod (measurePreserving_funUnique μ₁ (Fin 1)).symm
    refine (h1.comp (h2.comp h3)).congr hcont_to.measurable (ae_of_all _ fun p ↦ funext fun j ↦ ?_)
    dsimp [toTorus]
    rcases (by omega : (e j).val = 0 ∨ (e j).val = 1) with h | h
    · have hej : e j = 0 := Fin.ext h
      conv_lhs => rw [← e.symm_apply_apply j, hej]
      simp [hej, MeasurableEquiv.coe_piCongrLeft]
    · have hej : e j = 1 := Fin.ext h
      conv_lhs => rw [← e.symm_apply_apply j, hej]
      simp [hej, MeasurableEquiv.coe_piCongrLeft]
  let G₂ : C(UnitAddCircle × UnitAddCircle, ℂ) := G.comp ⟨toTorus, hcont_to⟩
  have hχ_to (m : ℤ × ℤ) (p : UnitAddCircle × UnitAddCircle) :
      χ (eIdx.symm m) (toTorus p) = fourier m.1 p.1 * fourier m.2 p.2 := by
    dsimp only [χ, eIdx, Equiv.coe_fn_symm_mk, toTorus]
    rw [Fintype.prod_equiv e (fun j ↦ fourier (if e j = 0 then m.1 else m.2) (if e j = 0 then p.1 else p.2))
      (fun k ↦ fourier (if k = 0 then m.1 else m.2) (if k = 0 then p.1 else p.2)) (fun _ ↦ rfl), Fin.prod_univ_two]; simp
  have hc₂_eq (m : ℤ × ℤ) : c (eIdx.symm m) = ∫ p : UnitAddCircle × UnitAddCircle,
      (fourier (-m.1) p.1 * fourier (-m.2) p.2) * G₂ p ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    dsimp only [c]
    rw [← hmp_to.map_eq, integral_map hmp_to.measurable.aemeasurable
      (by fun_prop : Continuous fun x ↦ χ (-eIdx.symm m) x * G x).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hneg : -eIdx.symm m = eIdx.symm (-m) := by ext j; dsimp [eIdx]; split_ifs <;> rfl
    dsimp only; rw [hneg, hχ_to (-m) p]; rfl
  have H₂ := hasSum_fourier_2d G₂ hc₂_eq (eIdx.symm.summable_iff.mpr hc_sum) (ofTorus fun j ↦ (t₀ j : UnitAddCircle))
  have hval_G₂ : G₂ (ofTorus fun j ↦ (t₀ j : UnitAddCircle)) = φ z :=
    (congrArg G (hto_of fun j ↦ (t₀ j : UnitAddCircle))).trans <| by
      rw [← hz]; exact periodicLift_coe hg_per t₀
  have H : HasSum (fun m : ι → ℤ ↦ c m * χ m (fun j ↦ (t₀ j : UnitAddCircle))) (φ z) := by
    refine eIdx.symm.hasSum_iff.mp ?_; rw [← hval_G₂]; refine H₂.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def]; congr 1
    exact ((hχ_to m (ofTorus fun j ↦ (t₀ j : UnitAddCircle))).symm.trans
      (congrArg (χ (eIdx.symm m)) (hto_of fun j ↦ (t₀ j : UnitAddCircle)))).symm
  simpa [Function.comp_def, hterm] using (dualEquiv I).hasSum_iff.mpr H

/-- Cuspidal decay criterion: a holomorphic `I`-periodic function on `ℍ²` invariant under squares
of a finite-index unit subgroup `U ≤ (𝓞 K_d)ˣ` with zero constant term `fourierCoeff I φ 0 = 0`
tends to `0` along `atImInfty`. -/
theorem tendsto_atImInfty_of_unitSubgroup_and_zero {d : ℕ} [Fact d.Prime]
    [NumberField.IsTotallyReal (realQuadField d)]
    {I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ}
    {φ : HilbertHalfSpace (realQuadField d) → ℂ}
    (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {U : Subgroup (𝓞 (realQuadField d))ˣ} (hU : U.index ≠ 0)
    (hunit : ∀ u ∈ U, ∀ z,
      φ (diagGLF (Units.map (algebraMap (𝓞 (realQuadField d)) (realQuadField d)).toMonoidHom
        (u ^ 2)) 1 • z) = φ z)
    (hzero : fourierCoeff I φ 0 = 0) :
    Tendsto φ Lib.HilbertModularForms.atImInfty (𝓝 0) := by
  have hsupp : ∀ b, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b :=
    fun b hb ↦ fourierCoeff_support_of_unitSubgroup hhol hper hU hunit hb
  let y₀ : InfinitePlace (realQuadField d) → ℝ := fun _ ↦ 1
  have hy₀ : ∀ w, 0 < y₀ w := fun _ ↦ zero_lt_one
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y₀ hy₀).norm.continuousOn
  let C : ℝ := ‖φ (realLinCombAt I y₀ hy₀ t₀)‖
  have hC0 : 0 ≤ C := norm_nonneg _
  have hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y₀ hy₀ t)‖ ≤ C := fun _ ht ↦ ht₀ ht
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le I
  let c : ℝ := 2 * Real.pi / K; have hc : 0 < c := by positivity
  let S₀ : ℝ := C * ∑' n : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ,
    Real.exp (-c * ∑ j, |(n j : ℝ)|)
  have htend : Tendsto (fun Y : ℝ ↦ Real.exp (-c * (Y - 2)) * S₀) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp <|
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) (tendsto_id.atTop_add tendsto_const_nhds)).mul_const S₀
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hε)
  let Y : ℝ := max 2 Y₀
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici Y, Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop Y, fun z hz ↦ ?_⟩
  have hsum := hasSum_fourier_of_totallyPositive_support hhol hper hsupp z
  have hbd (b : {x : realQuadField d //
      x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))}) :
      ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤ Real.exp (-c * (Y - 2)) * (C * Real.exp (-c * ∑ j, |(dualEquiv I b j : ℝ)|)) := by
    by_cases hb0 : b.1 = 0
    · simp only [hb0, hzero, zero_mul, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 (Real.exp_pos _).le)
    have hz0 : dualEquiv I ⟨0, Submodule.zero_mem _⟩ = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by simp [dualEquiv_apply]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp fun heq ↦ hb0 (congrArg Subtype.val ((dualEquiv I).injective (heq.trans hz0.symm)))
    have h1j : (1 : ℝ) ≤ ∑ j, |(dualEquiv I b j : ℝ)| := (by exact_mod_cast Int.one_le_abs hj₀ : (1 : ℝ) ≤ |(dualEquiv I b j₀ : ℝ)|).trans
      (Finset.single_le_sum (f := fun j ↦ |(dualEquiv I b j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
    have h1 := norm_fourierCoeff_mul_eF_le_of_supp hhol hper hsupp hy₀ hC0 hK (by linarith [le_max_left 2 Y₀] : 0 < Y - 1) hC hKb
      (z := z) (fun w ↦ by have hzw : Y ≤ (z w).im := hz w (Set.mem_univ w); simp only [y₀]; linarith) b
    refine h1.trans ?_; rw [mul_left_comm, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
    have hY2 : 0 ≤ Y - 2 := sub_nonneg.mpr (le_max_left _ _)
    have hdec : c * (Y - 2) ≤ (2 * Real.pi * (Y - 2) / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by
      have := mul_le_mul_of_nonneg_left h1j (by positivity : 0 ≤ 2 * Real.pi * (Y - 2) / K)
      linarith [show (2 * Real.pi * (Y - 2) / K) * 1 = c * (Y - 2) by simp only [c]; ring]
    linarith [show -(2 * Real.pi * (Y - 1) / K * ∑ j, |(dualEquiv I b j : ℝ)|) =
      -(2 * Real.pi * (Y - 2) / K * ∑ j, |(dualEquiv I b j : ℝ)|) + -(c * ∑ j, |(dualEquiv I b j : ℝ)|) by simp only [c]; ring]
  have hsum_bd : HasSum (fun b : {x : realQuadField d //
      x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦
      Real.exp (-c * (Y - 2)) * (C * Real.exp (-c * ∑ j, |(dualEquiv I b j : ℝ)|))) (Real.exp (-c * (Y - 2)) * S₀) := by
    have ht := (dualEquiv I).tsum_eq (fun n ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|))
    dsimp only [S₀]; rw [← ht]; exact (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi hc)).hasSum.mul_left C).mul_left _
  exact lt_of_le_of_lt (by simpa [dist_zero_right] using hsum.norm_le_of_bounded hsum_bd hbd) (hY₀ Y (le_max_right _ _))

end Lib.HilbertGalois.Rational
