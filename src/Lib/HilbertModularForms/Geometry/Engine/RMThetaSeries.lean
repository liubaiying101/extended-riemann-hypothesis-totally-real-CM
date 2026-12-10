module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaIndex
import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.Tactic.TypeStar

/-!
# Explicit Holomorphic RM Theta Series and Appell–Humbert Transformation Law

Defines the classical RM theta series `rmClassicalTheta`, the Gaussian normalization factor
`rmGaussFactor`, and the canonical Appell–Humbert theta coordinates `rmThetaCoord P e n τ a z`,
proving absolute summability, period shifts, the exact Appell–Humbert transformation law, and
diagonal `RMDualIndex1` eigen-shifts under `RealComplexForm.thetaShift`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Individual summand `exp(π i ∑_w n e_w ((x_w + a_w)² τ_w + 2 (x_w + a_w) z_w))` of the
classical RM theta series. -/
def rmThetaTerm (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (a : F)
    (z : RMComplexSpace F) (x : 𝓞 F) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((x : F) + a) : ℂ) ^ 2 * (τ w : ℂ) +
        2 * (realEmb w ((x : F) + a) : ℂ) * z w))

/-- Classical RM theta series `∑_{x ∈ 𝓞_F} rmThetaTerm e n τ a z x`. -/
def rmClassicalTheta (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (a : F)
    (z : RMComplexSpace F) : ℂ :=
  ∑' x : 𝓞 F, rmThetaTerm e n τ a z x

/-- Gaussian factor `exp(∑_w (π n e_w / (2 Im τ_w)) z_w²)` converting the classical theta
automorphy factor into `rmAutomorphyForm e n τ` and `rmMultiplier e n τ`. -/
def rmGaussFactor (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (z : RMComplexSpace F) : ℂ :=
  Complex.exp (∑ w : InfinitePlace F,
    ((Real.pi * (n : ℝ) * realEmb w e / (2 * (τ w).im) : ℝ) : ℂ) * (z w) ^ 2)

/-- Canonical Appell–Humbert theta coordinate `θ_a(z)` attached to `a : RMThetaIndex P e n`. -/
def rmThetaCoord (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n) (z : RMComplexSpace F) : ℂ :=
  rmGaussFactor e n τ z * rmClassicalTheta e n τ (rmThetaLift P e n a) z

private theorem summable_exp_neg_mul_sq_pi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ι → ℤ ↦ Real.exp (-c * ∑ i, (m i : ℝ) ^ 2)) := by
  classical
  let f : ℤ → ℝ := fun k ↦ Real.exp (-c * (k : ℝ) ^ 2)
  have hf1 : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hfabs : Summable (fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|)) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hf1.congr fun k ↦ by simp [← Real.exp_natCast_mul, mul_comm],
       hf1.congr fun k ↦ by simp [← Real.exp_natCast_mul, mul_comm]⟩
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left
      (by rcases eq_or_ne k 0 with rfl | hk
          · simp
          · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
            nlinarith [sq_abs (k : ℝ)]) (neg_nonpos.mpr hc.le)) hfabs
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' k, f k) ^ Fintype.card ι)
    (fun m ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun i ↦ u.image (· i)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hm ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ k ↦ f k), Finset.prod_const,
      Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

omit [NumberField.IsTotallyReal F] in
private theorem mul_mem_of_mem_inv_spanSingleton_mul {c y : F} (hc : c ≠ 0)
    {M : FractionalIdeal (𝓞 F)⁰ F}
    (hy : y ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ c)⁻¹ * M) : c * y ∈ M := by
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

omit [NumberField.IsTotallyReal F] in
private theorem trace_mul_dual_one_mem_int {u v : F}
    (hu : u ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ m : ℤ, (Algebra.trace ℚ F (u * v) : ℂ) = m := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
    (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp hu v hv
  exact ⟨m, by rw [Algebra.traceForm_apply] at hm; exact_mod_cast hm.symm⟩

private theorem trace_n_e_mul_eq_sum (n : ℕ) (e u v : F) :
    ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w u : ℂ) * (realEmb w v : ℂ) =
      (Algebra.trace ℚ F (((n : F) * e) * u * v) : ℂ) := by
  rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]

theorem summable_rmThetaTerm {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : F) (z : RMComplexSpace F) :
    Summable (rmThetaTerm e n τ a z) := by
  classical
  let I₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1
  let ι := Module.Free.ChooseBasisIndex ℤ (I₁ : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F I₁; let E := basisEmbRealEquiv I₁
  let Einv : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) :=
    ⟨E.symm.toLinearMap, E.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let M : ℝ := ‖Einv‖ + 1; have hM : 0 < M := by positivity
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun w : InfinitePlace F ↦ Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦
    div_pos (mul_pos (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))) (τ w).im_pos) (by norm_num)
  let c : ℝ := δ / ((Fintype.card ι + 1 : ℝ) * M ^ 2); have hc : 0 < c := by positivity
  let K₀ : ℝ := ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
    ((τ w).im / 2 * (realEmb w a) ^ 2 + 2 * (z w).im ^ 2 / (τ w).im)
  have hx_span (x : 𝓞 F) : ∃ f : ι →₀ ℤ, f.sum (fun i r ↦ r • b i) = (x : F) :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp
      ((mem_span_basisOfFractionalIdeal (K := F) (I := I₁)).mpr
        ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩))
  let coord : 𝓞 F → (ι → ℤ) := fun x i ↦ Classical.choose (hx_span x) i
  have hcoord_sum (x : 𝓞 F) : ∑ i, coord x i • b i = (x : F) := by
    simpa [Finsupp.sum_fintype, coord] using Classical.choose_spec (hx_span x)
  have hdom : Summable (fun x : 𝓞 F ↦ Real.exp K₀ * Real.exp (-c * ∑ i, (coord x i : ℝ) ^ 2)) :=
    ((summable_exp_neg_mul_sq_pi hc).comp_injective fun (x y : 𝓞 F) hxy ↦
      Subtype.ext (show (x : F) = (y : F) by rw [← hcoord_sum x, ← hcoord_sum y, hxy])).mul_left _
  refine Summable.of_norm_bounded hdom fun x ↦ ?_
  have hnorm : ‖rmThetaTerm e n τ a z x‖ = Real.exp (-∑ w : InfinitePlace F,
      Real.pi * (n : ℝ) * realEmb w e * ((realEmb w (x : F) + realEmb w a) ^ 2 * (τ w).im +
        2 * (realEmb w (x : F) + realEmb w a) * (z w).im)) := by
    rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.im_sum, mul_neg, Finset.mul_sum]
    refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_))
    simp [sq, map_add, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]; ring
  have hsq_w (w : InfinitePlace F) :
      Real.pi * (n : ℝ) * realEmb w e * ((τ w).im / 4 * (realEmb w (x : F)) ^ 2 -
        ((τ w).im / 2 * (realEmb w a) ^ 2 + 2 * (z w).im ^ 2 / (τ w).im)) ≤
      Real.pi * (n : ℝ) * realEmb w e * ((realEmb w (x : F) + realEmb w a) ^ 2 * (τ w).im +
        2 * (realEmb w (x : F) + realEmb w a) * (z w).im) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le)
    have ht : 0 < (τ w).im := (τ w).im_pos
    have hdiff : (realEmb w (x : F) + realEmb w a) ^ 2 * (τ w).im +
        2 * (realEmb w (x : F) + realEmb w a) * (z w).im -
        ((τ w).im / 4 * (realEmb w (x : F)) ^ 2 -
          ((τ w).im / 2 * (realEmb w a) ^ 2 + 2 * (z w).im ^ 2 / (τ w).im)) =
        (τ w).im / 4 * (realEmb w (x : F) + 2 * realEmb w a) ^ 2 +
        (τ w).im / 2 * (realEmb w (x : F) + realEmb w a + 2 * (z w).im / (τ w).im) ^ 2 := by
      field_simp [ht.ne']; ring
    linarith [mul_nonneg (div_nonneg ht.le (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg (realEmb w (x : F) + 2 * realEmb w a)),
      mul_nonneg (div_nonneg ht.le (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg (realEmb w (x : F) + realEmb w a + 2 * (z w).im / (τ w).im))]
  let v : ι → ℝ := fun i ↦ (coord x i : ℝ)
  have hEv (w : InfinitePlace F) : E v w = realEmb w (x : F) := by
    conv_rhs => rw [← hcoord_sum x]
    rw [map_sum]; simp [E, basisEmbRealEquiv_apply, v, b]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hnorm_v : ‖v‖ ≤ M * ‖E v‖ := by
    have h1 : ‖v‖ = ‖Einv (E v)‖ := congrArg norm (E.symm_apply_apply v).symm
    nlinarith [Einv.le_opNorm (E v), norm_nonneg (E v), norm_nonneg Einv]
  have hnorm_Ev_sq : ‖E v‖ ^ 2 ≤ ∑ w : InfinitePlace F, (realEmb w (x : F)) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro w; rw [Real.norm_eq_abs, hEv w, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun u ↦ (realEmb u (x : F)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w))
  have hsum_v : ∑ i, (v i) ^ 2 ≤ (Fintype.card ι + 1 : ℝ) * M ^ 2 *
      ∑ w : InfinitePlace F, (realEmb w (x : F)) ^ 2 :=
    calc ∑ i, (v i) ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg (v i)) (norm_le_pi_norm v i) 2
      _ ≤ (Fintype.card ι + 1 : ℝ) * ‖v‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (Fintype.card ι + 1 : ℝ) * (M * ‖E v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2) (by positivity)
      _ ≤ (Fintype.card ι + 1 : ℝ) * M ^ 2 * ∑ w : InfinitePlace F, (realEmb w (x : F)) ^ 2 := by
          rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnorm_Ev_sq (by positivity)
  have hc_le : c * ∑ i, (coord x i : ℝ) ^ 2 ≤ δ * ∑ w : InfinitePlace F, (realEmb w (x : F)) ^ 2 := by
    rw [show c * ∑ i, (coord x i : ℝ) ^ 2 = δ * ((∑ i, (v i) ^ 2) / ((Fintype.card ι + 1 : ℝ) * M ^ 2)) by
      simp only [c, v]; ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (hsum_v.trans_eq (mul_comm _ _))) hδ.le
  have hδ_le : δ * ∑ w : InfinitePlace F, (realEmb w (x : F)) ^ 2 ≤
      ∑ w : InfinitePlace F, (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4) *
        (realEmb w (x : F)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ w)) (sq_nonneg _)
  have hle_sum : c * ∑ i, (coord x i : ℝ) ^ 2 - K₀ ≤
      ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
        ((realEmb w (x : F) + realEmb w a) ^ 2 * (τ w).im +
          2 * (realEmb w (x : F) + realEmb w a) * (z w).im) := by
    have h1 : (∑ w : InfinitePlace F, (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4) *
          (realEmb w (x : F)) ^ 2) - K₀ =
        ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
          ((τ w).im / 4 * (realEmb w (x : F)) ^ 2 -
            ((τ w).im / 2 * (realEmb w a) ^ 2 + 2 * (z w).im ^ 2 / (τ w).im)) := by
      simp only [K₀, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by ring
    exact (sub_le_sub_right (hc_le.trans hδ_le) K₀).trans (h1 ▸ Finset.sum_le_sum fun w _ ↦ hsq_w w)
  rw [hnorm, ← Real.exp_add, neg_mul]; exact Real.exp_le_exp.mpr (by linarith)

theorem rmClassicalTheta_add_int (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (a : F)
    (x₀ : 𝓞 F) (z : RMComplexSpace F) :
    rmClassicalTheta e n τ (a + (x₀ : F)) z = rmClassicalTheta e n τ a z := by
  have hterm (x : 𝓞 F) :
      rmThetaTerm e n τ (a + (x₀ : F)) z x = rmThetaTerm e n τ a z (x + x₀) := by
    simp only [rmThetaTerm]
    congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_add, Complex.ofReal_add]; ring
  simp only [rmClassicalTheta, hterm]
  exact (Equiv.addRight x₀).tsum_eq (rmThetaTerm e n τ a z)

theorem rmClassicalTheta_shift_period (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_mem : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (he_pos : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (τ : HilbertHalfSpace F) {a : F} (ha : a ∈ rmDualIdeal0 P e n)
    {x : Fin 2 → F} (hx : x ∈ polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F))
    (z : RMComplexSpace F) :
    rmClassicalTheta e n τ a (z + rmPeriodMap τ x) =
      Complex.exp (-Real.pi * Complex.I *
        ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w (x 0) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w (x 0) : ℂ) * z w)) *
        rmClassicalTheta e n τ a z := by
  have hx' := mem_polarizationLattice.mp hx
  obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx'.1
  have hne : (n : F) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) (ne_zero_of_isTotallyPositive he_pos)
  have haP : ((n : F) * e) * a ∈ (P : FractionalIdeal (𝓞 F)⁰ F) :=
    mul_mem_of_mem_inv_spanSingleton_mul hne ha
  have hterm (k : 𝓞 F) :
      rmThetaTerm e n τ a (z + rmPeriodMap τ x) k =
        Complex.exp (-Real.pi * Complex.I *
          ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w (x 0) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w (x 0) : ℂ) * z w)) *
          rmThetaTerm e n τ a z (k + x₀) := by
    have hkP : ((n : F) * e) * ((k : F) + a) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_add]; refine Submodule.add_mem _ ?_ haP
      simpa [Algebra.smul_def, mul_assoc, mul_comm (k : F)] using
        Submodule.smul_mem ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
          ((n : 𝓞 F) * k) he_mem
    have hdual : (((n : F) * e) * ((k : F) + a)) * x 1 ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmul := FractionalIdeal.mul_mem_mul hkP hx'.2
      rwa [← mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul] at hmul
    obtain ⟨m, hm⟩ := trace_mul_dual_one_mem_int hdual
      ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩)
    have hm' : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        (realEmb w ((k : F) + a) : ℂ) * (realEmb w (x 1) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [trace_n_e_mul_eq_sum, ← mul_one ((((n : F) * e) * ((k : F) + a)) * x 1), hm, mul_comm]
    have hexp :
        Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((k : F) + a) : ℂ) ^ 2 * (τ w : ℂ) +
            2 * (realEmb w ((k : F) + a) : ℂ) * (z + rmPeriodMap τ x) w) =
        (-Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w (x 0) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w (x 0) : ℂ) * z w) +
          Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w (((k + x₀ : 𝓞 F) : F) + a) : ℂ) ^ 2 * (τ w : ℂ) +
              2 * (realEmb w (((k + x₀ : 𝓞 F) : F) + a) : ℂ) * z w)) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hm']
      simp only [Pi.add_apply, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, ← hx₀,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Complex.ofReal_add]; ring
    rw [rmThetaTerm, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_add]; rfl
  have hsum : Summable (fun k : 𝓞 F ↦ rmThetaTerm e n τ a z (k + x₀)) :=
    (summable_rmThetaTerm he_pos hn τ a z).comp_injective (Equiv.addRight x₀).injective
  simp only [rmClassicalTheta, hterm]
  rw [hsum.tsum_mul_left]
  exact congrArg (_ * ·) ((Equiv.addRight x₀).tsum_eq (rmThetaTerm e n τ a z))

theorem rmGaussFactor_add (e : F) (n : ℕ) (τ : HilbertHalfSpace F)
    (z l : RMComplexSpace F) :
    rmGaussFactor e n τ (z + l) =
      Complex.exp (∑ w : InfinitePlace F,
        ((Real.pi * (n : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          (l w * z w + (l w) ^ 2 / 2)) *
        rmGaussFactor e n τ z := by
  simp only [rmGaussFactor, ← Complex.exp_add, ← Finset.sum_add_distrib, Pi.add_apply]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_; push_cast; ring

theorem rmThetaCoord_quasiperiodic (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_mem : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (he_pos : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n)
    {l : RMComplexSpace F} (hl : l ∈ rmLattice P τ) (z : RMComplexSpace F) :
    rmThetaCoord P e n τ a (z + l) =
      rmMultiplier e n τ l *
        Complex.exp (rmAutomorphyForm e n τ l z + rmAutomorphyForm e n τ l l / 2) *
        rmThetaCoord P e n τ a z := by
  rcases hl with ⟨x, hx, rfl⟩
  rw [rmThetaCoord, rmGaussFactor_add,
    rmClassicalTheta_shift_period P he_mem he_pos hn τ (rmThetaLift_mem P e n a) hx z,
    mul_mul_mul_comm, ← rmThetaCoord]
  congr 1
  simp only [rmMultiplier, rmAutomorphyForm_apply, ← Complex.exp_add,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have him : (τ w).im ≠ 0 := (τ w).im_pos.ne'
  rw [(rmCoord_rmPeriodMap τ x w).1, (rmCoord_rmPeriodMap τ x w).2]
  have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
    rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
  have hl_eq : rmPeriodMap τ x w =
      (realEmb w (x 0) : ℂ) * ((τ w).re + Complex.I * (τ w).im) + (realEmb w (x 1) : ℂ) := by
    simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, htau]
  have hconj : starRingEnd ℂ (rmPeriodMap τ x w) =
      (realEmb w (x 0) : ℂ) * ((τ w).re - Complex.I * (τ w).im) + (realEmb w (x 1) : ℂ) := by
    rw [hl_eq]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj, hl_eq, htau]; push_cast; field_simp [him]; ring

theorem rmThetaCoord_zero_eq_classical (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n) :
    rmThetaCoord P e n τ a 0 = rmClassicalTheta e n τ (rmThetaLift P e n a) 0 := by
  simp [rmThetaCoord, rmGaussFactor]

theorem rmThetaCoord_thetaShift_dual1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_pos : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n)
    {b : F} (hb : b ∈ rmDualIdeal1 e n) :
    (rmAutomorphyForm e n τ).thetaShift (rmPeriodMap τ ![0, b]) (rmThetaCoord P e n τ a) =
      rmWeilPair e n (rmThetaLift P e n a) b • rmThetaCoord P e n τ a := by
  ext z
  let s : RMComplexSpace F := rmPeriodMap τ ![0, b]
  have hs_real (w : InfinitePlace F) : s w = (realEmb w b : ℂ) := by simp [s, rmPeriodMap]
  have hne : (n : F) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) (ne_zero_of_isTotallyPositive he_pos)
  have hb_dual : ((n : F) * e) * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    mul_mem_of_mem_inv_spanSingleton_mul hne hb
  have hgauss :
      Complex.exp (-(rmAutomorphyForm e n τ s z + rmAutomorphyForm e n τ s s / 2)) *
          rmGaussFactor e n τ (z + s) = rmGaussFactor e n τ z := by
    rw [rmGaussFactor_add, ← mul_assoc, ← Complex.exp_add]
    have hzero : -(rmAutomorphyForm e n τ s z + rmAutomorphyForm e n τ s s / 2) +
        ∑ w : InfinitePlace F, ((Real.pi * (n : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          (s w * z w + s w ^ 2 / 2) = 0 := by
      simp only [rmAutomorphyForm_apply, hs_real, Complex.conj_ofReal, Finset.sum_div,
        ← Finset.sum_add_distrib, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hzero, Complex.exp_zero, one_mul]
  have hterm (x : 𝓞 F) :
      rmThetaTerm e n τ (rmThetaLift P e n a) (z + s) x =
        rmWeilPair e n (rmThetaLift P e n a) b * rmThetaTerm e n τ (rmThetaLift P e n a) z x := by
    obtain ⟨m, hm⟩ := trace_mul_dual_one_mem_int hb_dual
      ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩)
    have hm' : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        (realEmb w (x : F) : ℂ) * (realEmb w b : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [trace_n_e_mul_eq_sum, show ((n : F) * e) * (x : F) * b = ((n : F) * e) * b * (x : F) by ring,
        hm, mul_comm]
    have htr_a : (Algebra.trace ℚ F (e * rmThetaLift P e n a * b) : ℂ) =
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w (rmThetaLift P e n a) : ℂ) *
          (realEmb w b : ℂ) := by
      simpa using (trace_n_e_mul_eq_sum 1 e (rmThetaLift P e n a) b).symm
    have hexp : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((x : F) + rmThetaLift P e n a) : ℂ) ^ 2 * (τ w : ℂ) +
            2 * (realEmb w ((x : F) + rmThetaLift P e n a) : ℂ) * (z + s) w) =
        (2 * Real.pi * Complex.I * (n : ℂ) * (Algebra.trace ℚ F (e * rmThetaLift P e n a * b) : ℂ) +
          Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((x : F) + rmThetaLift P e n a) : ℂ) ^ 2 * (τ w : ℂ) +
              2 * (realEmb w ((x : F) + rmThetaLift P e n a) : ℂ) * z w)) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hm', htr_a]; simp only [Pi.add_apply, hs_real, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_add, Complex.ofReal_add]; push_cast; ring
    rw [rmThetaTerm, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_add]; rfl
  simp only [New.thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul]
  change Complex.exp (-(rmAutomorphyForm e n τ s z + rmAutomorphyForm e n τ s s / 2)) *
      (rmGaussFactor e n τ (z + s) * rmClassicalTheta e n τ (rmThetaLift P e n a) (z + s)) =
      rmWeilPair e n (rmThetaLift P e n a) b *
        (rmGaussFactor e n τ z * rmClassicalTheta e n τ (rmThetaLift P e n a) z)
  rw [← mul_assoc, hgauss, rmClassicalTheta]
  simp_rw [hterm, (summable_rmThetaTerm he_pos hn τ (rmThetaLift P e n a) z).tsum_mul_left]
  change rmGaussFactor e n τ z * (rmWeilPair e n (rmThetaLift P e n a) b *
      rmClassicalTheta e n τ (rmThetaLift P e n a) z) = _; ring

end Lib.HilbertModularForms.Geometry.Engine
