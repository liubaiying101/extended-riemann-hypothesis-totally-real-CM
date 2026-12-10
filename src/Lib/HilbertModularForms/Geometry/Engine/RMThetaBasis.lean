module

public import Lib.HilbertModularForms.Geometry.Compactification.ThetaQSeries
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaSeries
public import Lib.HilbertModularForms.Geometry.RMModuli.IntegralRiemannRelations
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.Shimura.ComplexTheta.DimensionFormula
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Canonical RM Theta Basis, `IntThetaSystem`, and Match with `ThetaSetup.thetaNullComplex`

Proves that `rmThetaCoord P e n τ` is holomorphic, lies in `rmThetaSpace P e n τ`, is nowhere
identically zero, is `ℂ`-linearly independent (via distinct `RMDualIndex1` characters), spans
`rmThetaSpace P e n τ` (yielding an `IntThetaSystem`), and matches `ThetaSetup.thetaNullComplex`
at `z = 0`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Compactification New
open scoped Real nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private noncomputable def intCoordFn :
    {m : 𝓞 F → (Module.Free.ChooseBasisIndex ℤ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) → ℤ) //
      Function.Injective m ∧ ∀ x : 𝓞 F, (x : F) = ∑ j, (m x j : ℤ) • basisOfFractionalIdeal F (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) j} := by
  classical
  have hc (x : 𝓞 F) : ∃ m : Module.Free.ChooseBasisIndex ℤ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) → ℤ,
      (x : F) = ∑ j, (m j : ℤ) • basisOfFractionalIdeal F (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) j := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := F) (I := (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))).mpr ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩))
    exact ⟨c, by simpa [Finsupp.sum_fintype] using hc.symm⟩
  exact ⟨fun x ↦ Classical.choose (hc x), ⟨fun x y h ↦ Subtype.ext (show (x : F) = (y : F) by dsimp only at h; rw [Classical.choose_spec (hc x), Classical.choose_spec (hc y), h]), fun x ↦ Classical.choose_spec (hc x)⟩⟩

private lemma summable_exp_neg_abs_pi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ι → ℤ ↦ Real.exp (-c * ∑ j, |(m j : ℝ)|)) := by
  classical
  let f : ℤ → ℝ := fun k ↦ Real.exp (-c * |(k : ℝ)|)
  have hfn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) := summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm], hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' k, f k) ^ Fintype.card ι) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ k ↦ f k), Finset.prod_const, Finset.card_univ])).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

private lemma summable_exp_neg_sq_add (a : F) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun x : 𝓞 F ↦ Real.exp (-δ * ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2)) := by
  classical
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1; let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let eL : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) := (basisEmbRealEquiv I).symm.toContinuousLinearMap
  let C : ℝ := ‖eL‖ + 1; let d : ℝ := (Fintype.card ι : ℝ) + 1; let c' : ℝ := (2 * d * C ^ 2)⁻¹
  have hC : 0 < C := by positivity
  have hd : 0 < d := by positivity
  have hc' : 0 < c' := by positivity
  obtain ⟨m, hm_inj, hm⟩ := intCoordFn (F := F); let va : InfinitePlace F → ℝ := fun w ↦ realEmb w a
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun x ↦ ?_)
    (((summable_exp_neg_abs_pi (ι := ι) (mul_pos hδ hc')).comp_injective hm_inj).mul_left (Real.exp (δ * ‖va‖ ^ 2)))
  let vx : InfinitePlace F → ℝ := fun w ↦ realEmb w (x : F); let tx : ι → ℝ := fun j ↦ (m x j : ℝ)
  have hvx_eq : basisEmbRealEquiv I tx = vx := by
    ext w; rw [basisEmbRealEquiv_apply]; conv_rhs => dsimp [vx]; rw [hm x]
    simp only [tx, map_sum, zsmul_eq_mul, map_mul, map_intCast]; rfl
  have htx_le : ‖tx‖ ≤ C * ‖vx‖ := by rw [show tx = eL vx by simp [eL, ← hvx_eq]]; exact (eL.le_opNorm vx).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hsum_abs : ∑ j, |(m x j : ℝ)| ≤ d * C ^ 2 * ‖vx‖ ^ 2 := by
    have hterm (j : ι) : |(m x j : ℝ)| ≤ ‖tx‖ ^ 2 := by
      have h1 : |(m x j : ℝ)| ≤ ‖tx‖ := by simpa [tx] using norm_le_pi_norm tx j
      rcases eq_or_ne (m x j) 0 with h0 | h0
      · simp [h0]
      · have hle1 : (1 : ℝ) ≤ |(m x j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        nlinarith [abs_nonneg (m x j : ℝ)]
    have hsum1 : ∑ j, |(m x j : ℝ)| ≤ (Fintype.card ι : ℝ) * ‖tx‖ ^ 2 := (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsq1 : ‖tx‖ ^ 2 ≤ (C * ‖vx‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg tx]) htx_le
    nlinarith [sq_nonneg ‖tx‖]
  have hsum_sq : ‖vx + va‖ ^ 2 ≤ ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2 := by
    have hnorm : ‖vx + va‖ ≤ Real.sqrt (∑ w' : InfinitePlace F, realEmb w' ((x : F) + a) ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun w ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, show (vx + va) w = realEmb w ((x : F) + a) by simp [vx, va, map_add]]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun w' _ ↦ sq_nonneg (realEmb w' ((x : F) + a))) (Finset.mem_univ w))
    exact (sq_le_sq' (by linarith [norm_nonneg (vx + va)]) hnorm).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have htri : ‖vx‖ ^ 2 ≤ 2 * ‖vx + va‖ ^ 2 + 2 * ‖va‖ ^ 2 := by
    have := by simpa using norm_sub_le (vx + va) va
    nlinarith [sq_nonneg (‖vx + va‖ - ‖va‖), norm_nonneg vx, norm_nonneg (vx + va), norm_nonneg va]
  have hlow : c' * ∑ j, |(m x j : ℝ)| - ‖va‖ ^ 2 ≤ ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2 := by
    have h1 : c' * ∑ j, |(m x j : ℝ)| ≤ (1 / 2 : ℝ) * ‖vx‖ ^ 2 := (mul_le_mul_of_nonneg_left hsum_abs hc'.le).trans_eq (by dsimp [c']; field_simp [hd.ne', hC.ne'])
    linarith
  dsimp only [Function.comp_def]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith [hδ]

private lemma rmThetaTerm_norm_bound {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : F) (R : ℝ) :
    ∃ K > 0, ∃ δ > 0, ∀ z : RMComplexSpace F, ‖z‖ ≤ R → ∀ x : 𝓞 F,
      ‖rmThetaTerm e n τ a z x‖ ≤ K * Real.exp (-δ * ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2) := by
  let c : InfinitePlace F → ℝ := fun w ↦ Real.pi * (n : ℝ) * realEmb w e
  have hc (w) : 0 < c w := mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ c w * ((τ w).im / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ mul_pos (hc w) (half_pos (τ w).im_pos)
  refine ⟨Real.exp (∑ w : InfinitePlace F, c w * (2 * R ^ 2 / (τ w).im)), Real.exp_pos _, δ, hδ, fun z hz x ↦ ?_⟩
  rw [rmThetaTerm, Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hre : (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w ((x : F) + a) : ℂ) * z w)).re =
      ∑ w : InfinitePlace F, -(c w * (realEmb w ((x : F) + a) ^ 2 * (τ w).im + 2 * realEmb w ((x : F) + a) * (z w).im)) := by
    rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [c, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, zero_mul, sub_zero, mul_zero, zero_add, ← Complex.ofReal_pow]; ring
  rw [hre, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun w _ ↦ ?_
  have hzw : |(z w).im| ≤ R := (Complex.abs_im_le_norm (z w)).trans ((norm_le_pi_norm z w).trans hz)
  have hcomp : (τ w).im / 2 * realEmb w ((x : F) + a) ^ 2 - 2 * R ^ 2 / (τ w).im ≤ realEmb w ((x : F) + a) ^ 2 * (τ w).im + 2 * realEmb w ((x : F) + a) * (z w).im := by
    have him : 0 < (τ w).im := (τ w).im_pos
    have hsq : 0 ≤ (τ w).im / 2 * (|realEmb w ((x : F) + a)| - 2 * R / (τ w).im) ^ 2 := mul_nonneg (half_pos him).le (sq_nonneg _)
    have habs : -(|realEmb w ((x : F) + a)| * R) ≤ realEmb w ((x : F) + a) * (z w).im := (abs_le.mp ((abs_mul (realEmb w ((x : F) + a)) (z w).im).symm ▸ mul_le_mul_of_nonneg_left hzw (abs_nonneg _))).1
    have hid : (τ w).im / 2 * (|realEmb w ((x : F) + a)| - 2 * R / (τ w).im) ^ 2 = (τ w).im / 2 * realEmb w ((x : F) + a) ^ 2 - 2 * R * |realEmb w ((x : F) + a)| + 2 * R ^ 2 / (τ w).im := by rw [sub_sq, sq_abs]; field_simp [him.ne']
    linarith
  have hδw : δ ≤ c w * ((τ w).im / 2) := Finset.inf'_le (fun w ↦ c w * ((τ w).im / 2)) (Finset.mem_univ w)
  nlinarith [hc w, sq_nonneg (realEmb w ((x : F) + a))]

open MeasureTheory in
theorem rmClassicalTheta_differentiable {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : F) :
    Differentiable ℂ (rmClassicalTheta e n τ a) := by
  classical
  let : MeasurableSpace (𝓞 F) := ⊤; let : MeasurableSingletonClass (𝓞 F) := ⟨fun _ ↦ trivial⟩
  have : Countable (𝓞 F) := (intCoordFn (F := F)).2.1.countable
  intro z₀; obtain ⟨K, hK, δ, hδ, hterm_bd⟩ := rmThetaTerm_norm_bound he hn τ a (‖z₀‖ + 1)
  let L : 𝓞 F → (RMComplexSpace F →L[ℂ] ℂ) := fun x ↦ ∑ w : InfinitePlace F,
    (Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w ((x : F) + a) : ℂ))) • (ContinuousLinearMap.proj (R := ℂ) w : RMComplexSpace F →L[ℂ] ℂ)
  let termDF : RMComplexSpace F → 𝓞 F → (RMComplexSpace F →L[ℂ] ℂ) := fun z x ↦ rmThetaTerm e n τ a z x • L x
  have hterm_deriv (x : 𝓞 F) (z : RMComplexSpace F) : HasFDerivAt (fun w ↦ rmThetaTerm e n τ a w x) (termDF z x) z := by
    let C₀ : ℂ := Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * (τ w : ℂ))
    have hexp_eq : (fun w ↦ rmThetaTerm e n τ a w x) = fun w ↦ Complex.exp (C₀ + L x w) := by
      ext w; simp only [rmThetaTerm, C₀, L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp_eq]; dsimp only [termDF]; rw [congrFun hexp_eq z]; exact ((L x).hasFDerivAt.const_add C₀).cexp
  let c : InfinitePlace F → ℝ := fun w ↦ Real.pi * (n : ℝ) * realEmb w e
  let Mc : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w ↦ 2 * c w
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hMc : 0 ≤ Mc := (Finset.le_sup' (fun w ↦ 2 * c w) (Finset.mem_univ w₀)).trans'
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) (NumberField.isTotallyPositive_iff.mp he w₀ (IsTotallyReal.isReal w₀)).le))
  let d : ℝ := (Fintype.card (InfinitePlace F) : ℝ)
  let u : 𝓞 F → ℝ := fun x ↦ K * Mc * (d + 2 / δ) * Real.exp (-(δ / 2) * ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2)
  have hu : Summable u := (summable_exp_neg_sq_add a (half_pos hδ)).mul_left _
  have hu_nn (x : 𝓞 F) : 0 ≤ u x := mul_nonneg (mul_nonneg (mul_nonneg hK.le hMc) (add_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_two hδ.le))) (Real.exp_pos _).le
  have hzR_of {z : RMComplexSpace F} (hz : z ∈ Metric.ball z₀ 1) : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    linarith [norm_add_le (z - z₀) z₀, show ‖(z - z₀) + z₀‖ = ‖z‖ by ring_nf]
  have hDF_le (x : 𝓞 F) (z : RMComplexSpace F) (hz : z ∈ Metric.ball z₀ 1) : ‖termDF z x‖ ≤ u x := by
    have hLx : ‖L x‖ ≤ Mc * (d + ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2) := by
      have hterm_w (w : InfinitePlace F) : ‖(Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w ((x : F) + a) : ℂ))) • (ContinuousLinearMap.proj (R := ℂ) w : RMComplexSpace F →L[ℂ] ℂ)‖ ≤ 2 * c w * |realEmb w ((x : F) + a)| := by
        rw [norm_smul]
        have hproj : ‖(ContinuousLinearMap.proj (R := ℂ) w : RMComplexSpace F →L[ℂ] ℂ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v w
        have hc2 : 0 ≤ 2 * c w := mul_nonneg zero_le_two (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le)
        rw [show ‖Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w ((x : F) + a) : ℂ))‖ = 2 * c w * |realEmb w ((x : F) + a)| by
          rw [show Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w ((x : F) + a) : ℂ)) = ((2 * c w * realEmb w ((x : F) + a) : ℝ) : ℂ) * Complex.I by simp [c]; ring,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc2]]
        exact mul_le_of_le_one_right (mul_nonneg hc2 (abs_nonneg _)) hproj
      calc ‖L x‖ ≤ ∑ w : InfinitePlace F, ‖(Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w ((x : F) + a) : ℂ))) • (ContinuousLinearMap.proj (R := ℂ) w : RMComplexSpace F →L[ℂ] ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ w : InfinitePlace F, 2 * c w * |realEmb w ((x : F) + a)| := Finset.sum_le_sum fun w _ ↦ hterm_w w
        _ ≤ ∑ w : InfinitePlace F, Mc * (1 + realEmb w ((x : F) + a) ^ 2) := Finset.sum_le_sum fun w _ ↦
            mul_le_mul (Finset.le_sup' (fun w ↦ 2 * c w) (Finset.mem_univ w)) (by nlinarith [sq_nonneg (|realEmb w ((x : F) + a)| - 1), sq_abs (realEmb w ((x : F) + a))]) (abs_nonneg _) hMc
        _ = Mc * (d + ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    let S : ℝ := ∑ w : InfinitePlace F, realEmb w ((x : F) + a) ^ 2; have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpoly : (d + S) * Real.exp (-δ * S) ≤ (d + 2 / δ) * Real.exp (-(δ / 2) * S) := by
      have h2 : S ≤ (2 / δ) * Real.exp (δ / 2 * S) := (show S = (2 / δ) * (δ / 2 * S) by field_simp [hδ.ne']).trans_le (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ / 2 * S)]) (by positivity))
      have hS_le : d + S ≤ (d + 2 / δ) * Real.exp (δ / 2 * S) := by linarith [le_mul_of_one_le_right (Nat.cast_nonneg (Fintype.card (InfinitePlace F))) (Real.one_le_exp (by positivity : 0 ≤ δ / 2 * S))]
      exact (mul_le_mul_of_nonneg_right hS_le (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have h1 := mul_le_mul (hterm_bd z (hzR_of hz) x) hLx (norm_nonneg _) (by positivity)
    have h2 : (K * Real.exp (-δ * S)) * (Mc * (d + S)) ≤ u x := by simpa [u, S, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hpoly (mul_nonneg hK.le hMc)
    exact (norm_smul _ _).le.trans (h1.trans h2)
  have hint_z {z : RMComplexSpace F} (hz : z ∈ Metric.ball z₀ 1) : Integrable (rmThetaTerm e n τ a z) Measure.count :=
    integrable_count_iff.mpr (Summable.of_norm_bounded ((summable_exp_neg_sq_add a hδ).mul_left K) fun x ↦ hterm_bd z (hzR_of hz) x).norm
  have h_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z x ↦ rmThetaTerm e n τ a z x) (F' := termDF) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun z hz ↦ (hint_z hz).aestronglyMeasurable) (hint_z (Metric.mem_ball_self zero_lt_one))
    (integrable_count_iff.mpr (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ hDF_le x z₀ (Metric.mem_ball_self zero_lt_one))).aestronglyMeasurable
    (ae_of_all _ hDF_le) (integrable_count_iff.mpr (hu.congr fun x ↦ by simp [Real.norm_of_nonneg (hu_nn x)])) (ae_of_all _ fun x z _ ↦ hterm_deriv x z)
  have heq : (fun z ↦ ∫ x, rmThetaTerm e n τ a z x ∂Measure.count) =ᶠ[𝓝 z₀] rmClassicalTheta e n τ a :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun z hz ↦ by dsimp only; rw [integral_countable (hint_z hz)]; simp [measureReal_def, rmClassicalTheta]
  exact (h_deriv.congr_of_eventuallyEq heq.symm).differentiableAt

theorem rmThetaCoord_differentiable (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n) :
    Differentiable ℂ (rmThetaCoord P e n τ a) :=
  Differentiable.mul (by unfold rmGaussFactor; fun_prop) (rmClassicalTheta_differentiable he hn τ _)

theorem rmThetaCoord_mem_rmThetaSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_mem : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (he_pos : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n) :
    rmThetaCoord P e n τ a ∈ rmThetaSpace P e n τ :=
  ⟨rmThetaCoord_differentiable P he_pos hn τ a, fun _ hl z ↦ rmThetaCoord_quasiperiodic P he_mem he_pos hn τ a hl z⟩

open MeasureTheory in
private lemma integral_prod_fourier {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
    simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (m : ℕ) (g : Fin m → ℤ),
      ∫ x : Fin m → UnitAddCircle, (∏ i, fourier (g i) (x i)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
        ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun m g ↦ by
    induction m with
    | zero => simp [Fin.prod_univ_zero]
    | succ m ih =>
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ), integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (ν := Measure.pi fun _ : Fin m ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) : (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) = ∏ i, fourier (k (e i)) (x i) :=
    (Fintype.prod_equiv e (fun i ↦ fourier (k (e i)) (x i)) (fun j ↦ fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

open MeasureTheory in
theorem rmThetaCoord_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_pos : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : RMThetaIndex P e n) :
    rmThetaCoord P e n τ a ≠ 0 := by
  classical
  have : Countable (𝓞 F) := (intCoordFn (F := F)).2.1.countable
  intro hzero; let a₀ : F := rmThetaLift P e n a
  have hcl (z : RMComplexSpace F) : rmClassicalTheta e n τ a₀ z = 0 :=
    (mul_eq_zero.mp (congrFun hzero z : rmGaussFactor e n τ z * rmClassicalTheta e n τ a₀ z = 0)).resolve_left (Complex.exp_ne_zero _)
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he_pos; have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hne))
  let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let b (x : 𝓞 F) : {y : F // y ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨(n : F) * e * (x : F), (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mpr fun y hy ↦ by
      have hy' : y ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e)⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [mul_one, ← FractionalIdeal.spanSingleton_inv]; exact hy
      obtain ⟨z, hz, hyz⟩ := FractionalIdeal.mem_singleton_mul.mp hy'; obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hz
      have hmul : (n : F) * e * (x : F) * y = ((x * c : 𝓞 F) : F) := by rw [hyz, ← hc]; push_cast; field_simp [hne, he0, Nat.cast_ne_zero.mpr hn]
      exact ⟨Algebra.trace ℤ (𝓞 F) (x * c), by rw [Algebra.traceForm_apply, hmul]; exact Algebra.coe_trace_int (x * c)⟩⟩
  have hb_inj : Function.Injective (fun x : 𝓞 F ↦ dualEquiv I (b x)) := fun x y hxy ↦ Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val ((dualEquiv I).injective hxy)))
  let zt : (ι → ℝ) → RMComplexSpace F := fun t w ↦ ((∑ j, t j * realEmb w (basisOfFractionalIdeal F I j) : ℝ) : ℂ)
  let phase : (ι → ℝ) → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a₀ : ℂ) * zt t w)
  let f : 𝓞 F → (ι → ℝ) → ℂ := fun x t ↦ rmThetaTerm e n τ a₀ 0 x * ∏ j, fourier (dualEquiv I (b x) j) (t j : UnitAddCircle)
  have hf_eq (x : 𝓞 F) (t : ι → ℝ) : rmThetaTerm e n τ a₀ (zt t) x * phase t = f x t := by
    have htr (j) : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) = (dualEquiv I (b x) j : ℂ) := by
      rw [← show ∑ w : InfinitePlace F, (realEmb w ((b x).1 * basisOfFractionalIdeal F I j) : ℂ) = (dualEquiv I (b x) j : ℂ) from by rw [← trace_eq_sum_realEmb, ← dualEquiv_apply I (b x) j, Rat.cast_intCast]]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [b, map_mul, mul_assoc]
    have hprod : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * zt t w) = ∏ j, fourier (dualEquiv I (b x) j) (t j : UnitAddCircle) := by
      simp_rw [fun (m : ℤ) (r : ℝ) ↦ show fourier m (r : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * m * r) by rw [fourier_coe_apply, Complex.ofReal_one, div_one], ← Complex.exp_sum]; congr 1
      simp_rw [show ∀ w, zt t w = ∑ j, (t j : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) from fun w ↦ by simp [zt, Complex.ofReal_sum, Complex.ofReal_mul], Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (∑ w : InfinitePlace F, 2 * Real.pi * Complex.I * (((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * ((t j : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ)))) =
        2 * Real.pi * Complex.I * (t j : ℂ) * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring, htr j]; ring
    have hc1 : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w a₀ : ℂ) * zt t w) +
        (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a₀ : ℂ) * zt t w) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun w _ ↦ by ring
    have hc2 : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (2 * (realEmb w (x : F) : ℂ) * zt t w) -
        2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * zt t w = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun w _ ↦ by ring
    simp only [f, ← hprod, rmThetaTerm, phase, ← Complex.exp_add]; congr 1
    simp only [Pi.zero_apply, mul_zero, add_zero, map_add, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]; linear_combination hc1 + hc2
  have hsum_0 : Summable (fun x : 𝓞 F ↦ ‖rmThetaTerm e n τ a₀ 0 x‖) := by
    obtain ⟨K, _, δ, hδ, hbd⟩ := rmThetaTerm_norm_bound he_pos hn τ a₀ 0
    exact (summable_exp_neg_sq_add a₀ hδ).mul_left K |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ hbd 0 (by simp) x
  have hint (x : 𝓞 F) : Integrable (f x) (volume.restrict (unitCube I)) := (by dsimp [f]; fun_prop : Continuous (f x)).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hnorm_sum : Summable fun x : 𝓞 F ↦ ∫ t in unitCube I, ‖f x t‖ := by
    have hnorm (x : 𝓞 F) (t : ι → ℝ) : ‖f x t‖ = ‖rmThetaTerm e n τ a₀ 0 x‖ := by
      have hfn (m : ℤ) (r : ℝ) : ‖(fourier m (r : UnitAddCircle) : ℂ)‖ = 1 := by
        rw [fourier_coe_apply, Complex.ofReal_one, div_one, show 2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) = ((2 * Real.pi * (m : ℝ) * r : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [f, norm_mul, norm_prod, hfn, Finset.prod_const_one, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one, one_mul]; exact hsum_0
  have hsum_t (t : ι → ℝ) : ∑' x : 𝓞 F, f x t = 0 := by
    have hterm_sum : Summable (rmThetaTerm e n τ a₀ (zt t)) := Summable.of_norm <| hsum_0.congr fun x ↦ by simp [rmThetaTerm, Complex.norm_exp, zt, Complex.add_im, Complex.mul_im]
    calc ∑' x : 𝓞 F, f x t = ∑' x : 𝓞 F, rmThetaTerm e n τ a₀ (zt t) x * phase t := tsum_congr fun x ↦ (hf_eq x t).symm
      _ = rmClassicalTheta e n τ a₀ (zt t) * phase t := hterm_sum.tsum_mul_right _
      _ = 0 := by rw [hcl (zt t), zero_mul]
  have hint0 : (∫ t in unitCube I, ∑' x : 𝓞 F, f x t) = 0 := by simp [hsum_t]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum] at hint0
  have h0 : dualEquiv I (b 0) = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) (by rw [dualEquiv_apply I (b 0) j]; simp [b])
  have hterm_int (x : 𝓞 F) : (∫ t in unitCube I, f x t) = if x = 0 then rmThetaTerm e n τ a₀ 0 0 else 0 := by
    simp only [f, integral_const_mul]; rw [unitCube, integral_piIcc_eq_torus (g := fun y ↦ ∏ j, fourier (dualEquiv I (b x) j) (y j)) (by fun_prop), integral_prod_fourier]
    have hiff : dualEquiv I (b x) = 0 ↔ x = 0 := ⟨fun h ↦ hb_inj (h.trans h0.symm), fun h ↦ by subst h; exact h0⟩
    simp only [hiff]; split_ifs with h <;> simp [h]
  rw [tsum_congr hterm_int, tsum_eq_single (0 : 𝓞 F) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hint0
  simp only [↓reduceIte] at hint0; exact Complex.exp_ne_zero _ hint0

theorem rmThetaCoord_linearIndependent (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he_mem : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (he_pos : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    LinearIndependent ℂ (rmThetaCoord P e n τ) := by
  classical
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he_pos; have _ := he_mem; rw [linearIndependent_iff']
  suffices h : ∀ (N : ℕ) (s : Finset (RMThetaIndex P e n)), s.card ≤ N → ∀ g : RMThetaIndex P e n → ℂ, (∑ a ∈ s, g a • rmThetaCoord P e n τ a) = 0 → ∀ a ∈ s, g a = 0 from fun s g hg a ha ↦ h s.card s le_rfl g hg a ha
  intro N; induction N with
  | zero => intro s hs _ _ a ha; have : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs); subst this; exact (Finset.notMem_empty a ha).elim
  | succ N ih =>
    intro s hs g hg a ha; by_cases hcard : s.card ≤ 1
    · have hs_eq : s = {a} := Finset.card_le_one.mp hcard |> fun h ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx ↦ h x hx a ha⟩
      subst hs_eq; rw [Finset.sum_singleton] at hg; exact (smul_eq_zero.mp hg).resolve_right (rmThetaCoord_ne_zero P he_pos hn τ a)
    · obtain ⟨a₁, ha₁, ha₁_ne⟩ := Finset.exists_mem_ne (lt_of_not_ge hcard) a
      have hsub_not : rmThetaLift P e n a₁ - rmThetaLift P e n a ∉ rmLatIdeal0 (F := F) := fun hmem ↦ ha₁_ne <|
        (Quotient.out_eq' a₁).symm.trans (((Submodule.Quotient.eq _).mpr hmem : (Submodule.Quotient.mk ⟨rmThetaLift P e n a₁, rmThetaLift_mem P e n a₁⟩ : RMThetaIndex P e n) = Submodule.Quotient.mk ⟨rmThetaLift P e n a, rmThetaLift_mem P e n a⟩).trans (Quotient.out_eq' a))
      have hnot_all : ¬ ∀ b ∈ rmDualIdeal1 e n, rmWeilPair e n (rmThetaLift P e n a₁ - rmThetaLift P e n a) b = 1 :=
        (rmWeilPair_eq_one_forall_iff P he0 hn ((rmDualIdeal0 P e n).sub_mem (rmThetaLift_mem P e n a₁) (rmThetaLift_mem P e n a))).not.mpr hsub_not
      push Not at hnot_all; obtain ⟨b, hb, hwb⟩ := hnot_all
      have hlam_ne : rmWeilPair e n (rmThetaLift P e n a₁) b ≠ rmWeilPair e n (rmThetaLift P e n a) b := fun heq ↦ hwb <| by
        simp only [rmWeilPair] at heq ⊢; rw [show e * (rmThetaLift P e n a₁ - rmThetaLift P e n a) * b = e * rmThetaLift P e n a₁ * b - e * rmThetaLift P e n a * b by ring, map_sub, Rat.cast_sub, mul_sub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      have hT : ∑ x ∈ s, (g x * rmWeilPair e n (rmThetaLift P e n x) b) • rmThetaCoord P e n τ x = 0 := by
        have h0 := congrArg ((rmAutomorphyForm e n τ).thetaShift (rmPeriodMap τ ![0, b])) hg; rw [map_zero, map_sum] at h0
        exact (Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, rmThetaCoord_thetaShift_dual1 P he_pos hn τ x hb, smul_smul]).symm.trans h0
      have hL : ∑ x ∈ s, (g x * rmWeilPair e n (rmThetaLift P e n a) b) • rmThetaCoord P e n τ x = 0 := by
        have h0 := congrArg (rmWeilPair e n (rmThetaLift P e n a) b • ·) hg; rw [smul_zero, Finset.smul_sum] at h0
        exact (Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, mul_comm (rmWeilPair _ _ _ _)]).symm.trans h0
      let g' : RMThetaIndex P e n → ℂ := fun x ↦ g x * (rmWeilPair e n (rmThetaLift P e n x) b - rmWeilPair e n (rmThetaLift P e n a) b)
      have hdiff_sum : ∑ x ∈ s.erase a, g' x • rmThetaCoord P e n τ x = 0 := by
        have hsum_s : ∑ x ∈ s, g' x • rmThetaCoord P e n τ x = 0 := by
          have h1 := congrArg₂ (· - ·) hT hL; rw [sub_zero, ← Finset.sum_sub_distrib] at h1
          exact (Finset.sum_congr rfl fun x _ ↦ by simp only [g', mul_sub, sub_smul]).symm.trans h1
        rw [← Finset.add_sum_erase s _ ha] at hsum_s; simpa [g'] using hsum_s
      have hga₁ : g a₁ = 0 := (mul_eq_zero.mp (ih (s.erase a) (by have := Finset.card_erase_lt_of_mem ha; omega) g' hdiff_sum a₁ (Finset.mem_erase.mpr ⟨ha₁_ne, ha₁⟩))).resolve_right (sub_ne_zero.mpr hlam_ne)
      have hsum_ea₁ : ∑ x ∈ s.erase a₁, g x • rmThetaCoord P e n τ x = 0 := by rwa [← Finset.add_sum_erase s (fun x ↦ g x • rmThetaCoord P e n τ x) ha₁, hga₁, zero_smul, zero_add] at hg
      exact ih (s.erase a₁) (by have := Finset.card_erase_lt_of_mem ha₁; omega) g hsum_ea₁ a (Finset.mem_erase.mpr ⟨ha₁_ne.symm, ha⟩)

theorem rmThetaCoord_span_eq_top (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    Submodule.span ℂ (Set.range fun a : RMThetaIndex P e n ↦
      (⟨rmThetaCoord P e n τ a, rmThetaCoord_mem_rmThetaSpace P he.1 he.2.1 hn τ a⟩ : rmThetaSpace P e n τ)) = ⊤ := by
  have := rmLattice_discrete P τ; have := rmLattice_isZLattice P τ
  have hAH := rmIsAppellHumbert P he.1 n τ; have := rmAutomorphyForm_isPosRiemann he.2.1 hn τ
  have : Module.Finite ℂ (rmThetaSpace P e n τ) := hAH.finite_thetaSpace
  have : Finite (RMThetaIndex P e n) := finite_rmThetaIndex P he hn
  let : Fintype (RMThetaIndex P e n) := Fintype.ofFinite (RMThetaIndex P e n)
  have hli : LinearIndependent ℂ (fun a : RMThetaIndex P e n ↦ (⟨rmThetaCoord P e n τ a, rmThetaCoord_mem_rmThetaSpace P he.1 he.2.1 hn τ a⟩ : rmThetaSpace P e n τ)) :=
    LinearIndependent.of_comp (rmThetaSpace P e n τ).subtype (rmThetaCoord_linearIndependent P he.1 he.2.1 hn τ)
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, card_rmThetaIndex P he hn, rmThetaSpace_finrank P he hn τ]

/-- Canonical spanning `IntThetaSystem` for `(rmLattice P τ, rmAutomorphyForm e n τ, rmMultiplier)`
indexed by the finite group `RMThetaIndex P e n`. -/
def rmThetaIntSystem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    haveI : Finite (RMThetaIndex P e n) := finite_rmThetaIndex P he hn
    haveI : Fintype (RMThetaIndex P e n) := Fintype.ofFinite (RMThetaIndex P e n)
    IntThetaSystem (L := rmLattice P τ) (rmAutomorphyForm e n τ) (rmMultiplier e n τ) (RMThetaIndex P e n) :=
  letI : Finite (RMThetaIndex P e n) := finite_rmThetaIndex P he hn
  letI : Fintype (RMThetaIndex P e n) := Fintype.ofFinite (RMThetaIndex P e n)
  { coord := rmThetaCoord P e n τ, mem_thetaSpace := rmThetaCoord_mem_rmThetaSpace P he.1 he.2.1 hn τ, span_eq_top := rmThetaCoord_span_eq_top P he hn τ }

theorem rmClassicalTheta_zero_eq_thetaNullComplex (S : ThetaSetup F)
    (h𝔟 : S.𝔟 = 1) (u : ThetaChar S) (hb : u.b = 0) (τ : HilbertHalfSpace F) :
    rmClassicalTheta S.e S.r τ u.a 0 = S.thetaNullComplex u τ := by
  let eqv : 𝓞 F ≃ (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) := Equiv.ofBijective
    (fun x ↦ ⟨(x : F), by rw [h𝔟]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩⟩)
    ⟨fun x y h ↦ Subtype.ext (congrArg (fun z : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) ↦ z.1) h),
      fun ⟨y, hy⟩ ↦ by rw [h𝔟] at hy; obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy; exact ⟨x, Subtype.ext hx⟩⟩
  rw [rmClassicalTheta, ThetaSetup.thetaNullComplex]; refine Eq.trans ?_ (eqv.tsum_eq _); refine tsum_congr fun x ↦ ?_
  have hph : S.phaseInt u (eqv x) = 0 := Int.cast_injective (α := ℚ) <| by have hs := Classical.choose_spec (u.hb (eqv x)); simpa [ThetaSetup.phaseInt, hb] using hs.symm
  rw [hph, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
  simp only [rmThetaTerm, eF, ThetaSetup.quadExp, show (eqv x : F) = (x : F) from rfl]; congr 1
  simp only [Pi.zero_apply, mul_zero, add_zero, map_mul, map_div₀, map_natCast, map_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [show (realEmb w (2 : F) : ℂ) = 2 by simp only [map_ofNat, Complex.ofReal_ofNat]]; ring

end Lib.HilbertModularForms.Geometry.Engine
