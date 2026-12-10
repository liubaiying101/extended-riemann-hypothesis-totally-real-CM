module

public import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.Tactic.TypeStar

/-!
# Fourier expansions on the Hilbert upper half-space and Koecher's principle

Re-exports `FourierTorus` and `FourierShift`, constructs the trace-dual bijection `dualEquiv`,
proves Koecher support (`fourierCoeff_support_totallyPositive`), the convergent Fourier expansion
(`hasSum_fourier`), vanishing at `∞` (`tendsto_atImInfty_iff_fourierCoeff_zero`), and uniqueness
from Fourier coefficients (`eq_zero_of_fourierCoeff_eq_zero`).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Module NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### Trace-dual bijection and exponential coefficient bounds -/

/-- The trace-dual bijection `I^∨ ≃ (ι → ℤ)` sending `b ↦ (j ↦ Tr_{F/ℚ}(b · e_j))`. -/
def dualEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ≃
      (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ) := by
  let e := basisOfFractionalIdeal F I
  have hI0 : (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero I
  have hme : ∀ j, e j ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := fun j ↦
    (mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩)
  let toF : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} →
      (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ) :=
    fun b j ↦ Classical.choose ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) hI0).mp b.2 (e j) (hme j))
  have htoF : ∀ b j, ((toF b j : ℤ) : ℚ) = Algebra.trace ℚ F (b.1 * e j) := fun b j ↦ by
    simpa [toF, Algebra.traceForm_apply] using
      Classical.choose_spec ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) hI0).mp b.2 (e j) (hme j))
  let invF : (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ) →
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} := fun m ↦
    ⟨((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm (e.constr ℚ fun j ↦ (m j : ℚ)),
      (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) hI0).mpr fun a ha ↦ by
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
          ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr ha)
        refine ⟨c.sum fun j k ↦ k * m j, ?_⟩
        rw [LinearMap.BilinForm.apply_toDual_symm_apply, ← hc]; change ((c.sum fun j k ↦ k * m j : ℤ) : ℚ) = _
        simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Basis.constr_basis, smul_eq_mul]⟩
  exact
    { toFun := toF, invFun := invF
      left_inv := fun b ↦ Subtype.ext <| sub_eq_zero.mp <| (traceForm_nondegenerate ℚ F).1 _ fun y ↦ by
        rw [LinearMap.BilinForm.sub_left, sub_eq_zero]
        change Algebra.traceForm ℚ F (((Algebra.traceForm ℚ F).toDual _).symm _) y = _
        rw [LinearMap.BilinForm.apply_toDual_symm_apply, ← e.sum_repr y, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, map_smul, Basis.constr_basis, Algebra.traceForm_apply, htoF]
      right_inv := fun m ↦ funext fun j ↦ Int.cast_injective (α := ℚ) <| by
        rw [htoF]; change Algebra.traceForm ℚ F (((Algebra.traceForm ℚ F).toDual _).symm _) (e j) = (m j : ℚ)
        rw [LinearMap.BilinForm.apply_toDual_symm_apply, Basis.constr_basis] }

omit [IsTotallyReal F] in
theorem dualEquiv_apply (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (j : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ((dualEquiv I b j : ℤ) : ℚ) = Algebra.trace ℚ F (b.1 * basisOfFractionalIdeal F I j) := by
  simpa [dualEquiv, Algebra.traceForm_apply] using
    Classical.choose_spec ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mp b.2 _
      ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩)))

theorem eF_realLinCombAt_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ)
    (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    eF b.1 (realLinCombAt I y hy t) =
      (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * y w) : ℂ) *
        ∏ j, fourier (dualEquiv I b j) (t j : UnitAddCircle) := by
  have htr (j) : ∑ w : InfinitePlace F, (realEmb w b.1 : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) =
      (dualEquiv I b j : ℂ) := by
    simp_rw [show ∀ w : InfinitePlace F, (realEmb w b.1 : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) =
      (realEmb w (b.1 * basisOfFractionalIdeal F I j) : ℂ) from fun w ↦ by simp [map_mul],
      ← trace_eq_sum_realEmb, ← dualEquiv_apply I b j, Rat.cast_intCast]
  have hfc (n : ℤ) (r : ℝ) : fourier n (r : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * n * r) := by
    rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  simp_rw [hfc, ← Complex.exp_sum, Complex.ofReal_exp, ← Complex.exp_add]; unfold eF; congr 1
  simp only [realLinCombAt_coe, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [add_comm]
  have hre : ∑ w : InfinitePlace F, ∑ j, 2 * ↑Real.pi * Complex.I *
      ((realEmb w b.1 : ℂ) * ((t j : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ))) =
      ∑ j, 2 * ↑Real.pi * Complex.I * (dualEquiv I b j : ℂ) * (t j : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc _ = 2 * ↑Real.pi * Complex.I * (t j : ℂ) *
            ∑ w : InfinitePlace F, (realEmb w b.1 : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [htr j]; ring
  rw [hre]; congr 1; exact Finset.sum_congr rfl fun w _ ↦ by
    linear_combination (2 * (Real.pi : ℂ) * (realEmb w b.1 : ℂ) * (y w : ℂ)) * Complex.I_mul_I

theorem norm_eF_realLinCombAt (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) (b : F) :
    ‖eF b (realLinCombAt I y hy t)‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b * y w) := by
  simp only [eF, realLinCombAt_coe, Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.add_im, Finset.mul_sum]

theorem norm_fourierCoeff_le_exp {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    {C : ℝ} (hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y hy t)‖ ≤ C) (b : F) :
    ‖fourierCoeff I φ b‖ ≤ C * Real.exp (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b * y w) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  by_cases hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  · rw [fourierCoeff_eq_integral_shift hhol hper hb y hy]
    have hbd : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y hy t) * (eF b (realLinCombAt I y hy t))⁻¹‖ ≤
        C * Real.exp (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b * y w) := fun t ht ↦ by
      rw [norm_mul, norm_inv, norm_eF_realLinCombAt, ← Real.exp_neg,
        show -(-2 * Real.pi * ∑ w, realEmb w b * y w) = 2 * Real.pi * ∑ w, realEmb w b * y w by ring]
      exact mul_le_mul_of_nonneg_right (hC t ht) (Real.exp_nonneg _)
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top) hbd
    rwa [Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle
  · rw [fourierCoeff_eq_zero_of_not_mem_dual hhol hper hb, norm_zero]; exact mul_nonneg hC0 (Real.exp_nonneg _)

omit [IsTotallyReal F] in
theorem exists_atImInfty_bound {φ : HilbertHalfSpace F → ℂ} (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧ ∀ z : HilbertHalfSpace F, (∀ w, M ≤ (z w).im) → ‖φ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hbdd.bound; rw [Filter.Eventually, atImInfty, Filter.mem_comap] at hC
  obtain ⟨S, hS, hSC⟩ := hC; obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
  choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
  let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty m)
  refine ⟨max C 0, M, le_max_right _ _, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  exact (by simpa using hSC (hTS fun w _ ↦ hm w _
    (((Finset.le_sup' m (Finset.mem_univ w)).trans (le_max_right _ _)).trans (hz w))) : ‖φ z‖ ≤ C).trans
    (le_max_left _ _)

/-! ### Koecher's principle, Fourier expansion, and vanishing at `∞` -/

/-- Koecher's principle: Fourier coefficients of a bounded, unit-invariant, `I`-periodic
holomorphic function are supported on `{0} ∪ {b ≫ 0}`. -/
theorem fourierCoeff_support_totallyPositive {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z)
    {b : F} (hb : fourierCoeff I φ b ≠ 0) :
    b = 0 ∨ NumberField.IsTotallyPositive b := by
  classical
  let _ := hunit; by_contra! h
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
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z)
    {y₀ : InfinitePlace F → ℝ} (hy₀ : ∀ w, 0 < y₀ w) {C K δ : ℝ} (hC0 : 0 ≤ C) (hK : 0 < K) (hδ : 0 < δ)
    (hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y₀ hy₀ t)‖ ≤ C)
    (hKb : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}, (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) → ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w, realEmb w b.1)
    {z : HilbertHalfSpace F} (hz : ∀ w, y₀ w + δ ≤ (z w).im) (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤ C * Real.exp (-(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
  by_cases h0 : fourierCoeff I φ b.1 = 0
  · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hC0 (Real.exp_pos _).le
  have hbpos := fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0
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

theorem hasSum_fourier {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z)
    (z : HilbertHalfSpace F) :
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
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ norm_fourierCoeff_mul_eF_le hhol hper hbdd hunit hy' (norm_nonneg _) hK hδ (fun _ ht ↦ ht₁ ht) hKb (fun w ↦ by linarith [Finset.inf'_le y' (Finset.mem_univ w), show y' w + y' w = (z w).im from add_halves _]) b)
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

theorem tendsto_atImInfty_iff_fourierCoeff_zero {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z) :
    Tendsto φ atImInfty (𝓝 0) ↔ fourierCoeff I φ 0 = 0 := by classical
  constructor
  · intro ht; refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨S, hS, hSε⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp ht ε hε); obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS; choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
    let y : InfinitePlace F → ℝ := fun _ ↦ max 1 (Finset.univ.sup' Finset.univ_nonempty m); have hy : ∀ w, 0 < y w := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [fourierCoeff_eq_integral_shift hhol hper (Submodule.zero_mem _) y hy]; simp_rw [show ∀ t, eF (0 : F) (realLinCombAt I y hy t) = 1 from fun t ↦ by simp [eF], inv_one, mul_one]
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      fun t _ ↦ (by simpa using hSε (hTS fun w _ ↦ hm w _ (by simp only [realLinCombAt_im, y]; exact (Finset.le_sup' m (Finset.mem_univ w)).trans (le_max_right _ _))) : ‖φ (realLinCombAt I y hy t)‖ < ε).le
    rw [Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle; linarith
  · intro h0; obtain ⟨C, M, hC0, hMpos, hCM⟩ := exists_atImInfty_bound hbdd; obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le I
    let c : ℝ := 2 * Real.pi * M / K; have hc : 0 < c := by positivity
    let S₀ : ℝ := C * ∑' n : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ, Real.exp (-c * ∑ j, |(n j : ℝ)|)
    have htend : Tendsto (fun Y : ℝ ↦ Real.exp (-(2 * Real.pi / K) * (Y - 2 * M)) * S₀) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp <| Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) (tendsto_id.atTop_add tendsto_const_nhds)).mul_const S₀
    rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hε); let Y : ℝ := max (2 * M) Y₀
    rw [Filter.Eventually, atImInfty, Filter.mem_comap]; refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici Y, Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop Y, fun z hz ↦ ?_⟩
    have hsum := hasSum_fourier hhol hper hbdd hunit z
    have hbd (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
        ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤ Real.exp (-(2 * Real.pi / K) * (Y - 2 * M)) * (C * Real.exp (-c * ∑ j, |(dualEquiv I b j : ℝ)|)) := by
      by_cases hb0 : b.1 = 0
      · simp only [hb0, h0, zero_mul, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 (Real.exp_pos _).le)
      have hz0 : dualEquiv I ⟨0, Submodule.zero_mem _⟩ = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by simp [dualEquiv_apply]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun heq ↦ hb0 (congrArg Subtype.val ((dualEquiv I).injective (heq.trans hz0.symm))))
      have h1j : (1 : ℝ) ≤ ∑ j, |(dualEquiv I b j : ℝ)| := (by exact_mod_cast Int.one_le_abs hj₀ : (1 : ℝ) ≤ |(dualEquiv I b j₀ : ℝ)|).trans (Finset.single_le_sum (f := fun j ↦ |(dualEquiv I b j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
      have h1 := norm_fourierCoeff_mul_eF_le hhol hper hbdd hunit (fun _ ↦ hMpos) hC0 hK (by linarith [le_max_left (2 * M) Y₀] : 0 < Y - M) (fun t _ ↦ hCM _ fun w ↦ by simp [realLinCombAt_im]) hKb (z := z) (fun w ↦ by have hzw : Y ≤ (z w).im := hz w (Set.mem_univ w); linarith) b
      refine h1.trans ?_; rw [mul_left_comm, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
      have hY2M : 0 ≤ Y - 2 * M := sub_nonneg.mpr (le_max_left _ _)
      have hdec : (2 * Real.pi / K) * (Y - 2 * M) ≤ (2 * Real.pi * (Y - 2 * M) / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by have := mul_le_mul_of_nonneg_left h1j (by positivity : 0 ≤ 2 * Real.pi * (Y - 2 * M) / K); linarith [show (2 * Real.pi * (Y - 2 * M) / K) * 1 = (2 * Real.pi / K) * (Y - 2 * M) by ring]
      linarith [show -(2 * Real.pi * (Y - M) / K * ∑ j, |(dualEquiv I b j : ℝ)|) = -(2 * Real.pi * (Y - 2 * M) / K * ∑ j, |(dualEquiv I b j : ℝ)|) + -(c * ∑ j, |(dualEquiv I b j : ℝ)|) by simp only [c]; ring]
    have hsum_bd : HasSum (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦ Real.exp (-(2 * Real.pi / K) * (Y - 2 * M)) * (C * Real.exp (-c * ∑ j, |(dualEquiv I b j : ℝ)|))) (Real.exp (-(2 * Real.pi / K) * (Y - 2 * M)) * S₀) := by
      have ht := (dualEquiv I).tsum_eq (fun n ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|)); dsimp only [S₀]; rw [← ht]; exact (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi hc)).hasSum.mul_left C).mul_left _
    exact lt_of_le_of_lt (by simpa [dist_zero_right] using hsum.norm_le_of_bounded hsum_bd hbd) (hY₀ Y (le_max_right _ _))

theorem eq_zero_of_fourierCoeff_eq_zero {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z)
    (hzero : ∀ b, b = 0 ∨ NumberField.IsTotallyPositive b → fourierCoeff I φ b = 0) :
    φ = 0 := by
  ext z; have h := hasSum_fourier hhol hper hbdd hunit z
  have hall : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      fourierCoeff I φ b.1 * eF b.1 z = 0 := fun b ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp [h0]
    · exact absurd (hzero b.1 (fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0)) h0
  simpa [hall] using h.tsum_eq.symm

end Lib.HilbertModularForms
