module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaSeries
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.Speed

/-!
# Analytic Boundary Limits of RM Theta-Nulls at `i∞`

Defines the theta-null functions `rmThetaNull P e n a : HilbertHalfSpace F → ℂ` and establishes
their holomorphy on `ℍ^F`, exact `atImInfty` limits (`→ 1` at `a = 0`, `→ 0` at `a ≠ 0`),
boundedness `=O[atImInfty] 1`, and eventual nonvanishing of the principal theta-null `a = 0`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Classical theta-null function `τ ↦ rmClassicalTheta e n τ a 0` on `ℍ^F`. -/
def rmClassicalThetaNull (e : F) (n : ℕ) (a : F) (τ : HilbertHalfSpace F) : ℂ :=
  rmClassicalTheta e n τ a 0

/-- Canonical RM theta-null coordinate `τ ↦ rmThetaCoord P e n τ a 0` on `ℍ^F`. -/
def rmThetaNull (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (a : RMThetaIndex P e n) (τ : HilbertHalfSpace F) : ℂ :=
  rmThetaCoord P e n τ a 0

private def rmThetaNullLin (e : F) (n : ℕ) (a : F) (x : 𝓞 F) :
    (InfinitePlace F → ℂ) →L[ℂ] ℂ where
  toFun v := Real.pi * Complex.I *
    ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * v w)
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  cont := by fun_prop

private def rmThetaNullTerm (e : F) (n : ℕ) (a : F) (x : 𝓞 F) (z : InfinitePlace F → ℂ) : ℂ :=
  Complex.exp (rmThetaNullLin e n a x z)

private def rmThetaQuad (e : F) (a : F) (x : 𝓞 F) : ℝ :=
  ∑ w : InfinitePlace F, realEmb w e * (realEmb w ((x : F) + a)) ^ 2

private lemma rmThetaQuad_nonneg {e : F} (he : NumberField.IsTotallyPositive e) (a : F) (x : 𝓞 F) :
    0 ≤ rmThetaQuad e a x :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le (sq_nonneg _)

private lemma norm_rmThetaNullTerm (e : F) (n : ℕ) (a : F) (x : 𝓞 F) (z : InfinitePlace F → ℂ) :
    ‖rmThetaNullTerm e n a x z‖ = Real.exp (-Real.pi * (n : ℝ) *
      ∑ w : InfinitePlace F, realEmb w e * (realEmb w ((x : F) + a)) ^ 2 * (z w).im) := by
  rw [rmThetaNullTerm, Complex.norm_exp]; congr 1
  simp only [rmThetaNullLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ← Complex.reCLM_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hr : Real.pi * Complex.I * (((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * z w)) =
      (((Real.pi * (n : ℝ) * realEmb w e * (realEmb w ((x : F) + a)) ^ 2 : ℝ) : ℂ) * Complex.I) * z w := by
    push_cast; ring
  simp only [Complex.reCLM_apply, hr, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma rmThetaNullTerm_eq (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (a : F) (x : 𝓞 F) :
    rmThetaTerm e n τ a 0 x = rmThetaNullTerm e n a x (fun w ↦ (τ w : ℂ)) := by
  simp [rmThetaTerm, rmThetaNullTerm, rmThetaNullLin]

private lemma norm_rmThetaNullTerm_le {e : F} (he : NumberField.IsTotallyPositive e)
    (n : ℕ) (a : F) (x : 𝓞 F) {z : InfinitePlace F → ℂ} {m : ℝ} (hm : ∀ w, m ≤ (z w).im) :
    ‖rmThetaNullTerm e n a x z‖ ≤ Real.exp (-(Real.pi * (n : ℝ) * m) * rmThetaQuad e a x) := by
  rw [norm_rmThetaNullTerm]; refine Real.exp_le_exp.mpr ?_
  have hsum : m * rmThetaQuad e a x ≤
      ∑ w : InfinitePlace F, realEmb w e * (realEmb w ((x : F) + a)) ^ 2 * (z w).im := by
    rw [rmThetaQuad, Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (hm w)
      (mul_nonneg (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le (sq_nonneg _))
  have hpn : 0 ≤ Real.pi * (n : ℝ) := by positivity
  nlinarith

private lemma opNorm_rmThetaNullLin_le {e : F} (he : NumberField.IsTotallyPositive e)
    (n : ℕ) (a : F) (x : 𝓞 F) :
    ‖rmThetaNullLin e n a x‖ ≤ Real.pi * (n : ℝ) * rmThetaQuad e a x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [rmThetaQuad_nonneg he a x]) fun v ↦ ?_
  have hterm (w : InfinitePlace F) :
      ‖((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * v w)‖ ≤
        ((n : ℝ) * realEmb w e * (realEmb w ((x : F) + a)) ^ 2) * ‖v‖ := by
    have hnn : 0 ≤ (n : ℝ) * realEmb w e * (realEmb w ((x : F) + a)) ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le) (sq_nonneg _)
    rw [show ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * v w) =
        (((n : ℝ) * realEmb w e * (realEmb w ((x : F) + a)) ^ 2 : ℝ) : ℂ) * v w by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v w) hnn
  calc ‖rmThetaNullLin e n a x v‖
      = Real.pi * ‖∑ w, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + a) : ℂ) ^ 2 * v w)‖ := by
        simp [rmThetaNullLin, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ Real.pi * ∑ w, ((n : ℝ) * realEmb w e * (realEmb w ((x : F) + a)) ^ 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ hterm w)) Real.pi_pos.le
    _ = Real.pi * (n : ℝ) * rmThetaQuad e a x * ‖v‖ := by
        simp only [rmThetaQuad, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ ↦ by ring

private lemma summable_exp_neg_abs_pi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ι → ℤ ↦ Real.exp (-c * ∑ j, |(k j : ℝ)|)) := by
  classical
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * |(m : ℝ)|)
  have hfn := summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm],
     hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' m, f m) ^ Fintype.card ι)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ f m), Finset.prod_const, Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

private lemma summable_exp_neg_rmThetaQuad {e : F} (he : NumberField.IsTotallyPositive e)
    {c : ℝ} (hc : 0 < c) (a : F) : Summable (fun x : 𝓞 F ↦ Real.exp (-c * rmThetaQuad e a x)) := by
  classical
  let I₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1; let ι := Free.ChooseBasisIndex ℤ (I₁ : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F I₁
  choose coord hcoord using fun x : 𝓞 F ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((mem_span_basisOfFractionalIdeal (K := F) (I := I₁)).mpr ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩))
  have hinj : Function.Injective (fun x : 𝓞 F ↦ (coord x : ι → ℤ)) := fun x y hxy ↦ Subtype.ext <| by
    change algebraMap (𝓞 F) F x = algebraMap (𝓞 F) F y; rw [← hcoord x, ← hcoord y, DFunLike.coe_injective hxy]
  let E := basisEmbRealEquiv I₁
  let T : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) := ⟨E.symm.toLinearMap, E.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let C : ℝ := max 1 ‖T‖; have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let α : ι → ℝ := E.symm (fun w ↦ realEmb w a)
  let emin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ realEmb w e
  have hemin : 0 < emin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦
    NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)
  have hcard : 0 < (Fintype.card ι : ℝ) := by rw [Nat.cast_pos, card_chooseBasis_eq_card_infinitePlace I₁]; exact Fintype.card_pos
  let K : ℝ := (Fintype.card ι : ℝ) * C; have hKpos : 0 < K := mul_pos hcard hC
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun x ↦ ?_)
    (((summable_exp_neg_abs_pi (ι := ι) (by positivity : 0 < c * emin / K)).comp_injective hinj).mul_left
      (Real.exp (c * emin * (1 + (∑ j, |α j|) / K))))
  let u : ι → ℝ := fun j ↦ (coord x j : ℝ) + α j
  have hEu (w : InfinitePlace F) : E u w = realEmb w ((x : F) + a) := by
    have hx_w : (x : F) = ∑ j, (coord x j : ℤ) • b j := by
      change algebraMap (𝓞 F) F x = _; rw [← hcoord x, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hrx : realEmb w (x : F) = ∑ j, (coord x j : ℝ) * realEmb w (b j) := by
      rw [hx_w, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [zsmul_eq_mul]
    have ha_w := congr_fun (E.apply_symm_apply fun v ↦ realEmb v a) w
    simp only [E, basisEmbRealEquiv_apply, u, add_mul, Finset.sum_add_distrib] at ha_w ⊢
    rw [← hrx, ha_w, map_add]
  have hEu_norm : ‖E u‖ ^ 2 ≤ ∑ w : InfinitePlace F, (E u w) ^ 2 := by
    have hle : ‖E u‖ ≤ Real.sqrt (∑ v : InfinitePlace F, (E u v) ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun w ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt
          (Finset.single_le_sum (f := fun v ↦ (E u v) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcoord_sum : ∑ j, |(coord x j : ℝ)| ≤ K * (∑ w, (E u w) ^ 2 + 1) + ∑ j, |α j| := by
    have h1 (j) : |(coord x j : ℝ)| ≤ ‖u‖ + |α j| :=
      (congrArg abs (show (coord x j : ℝ) = u j - α j by simp [u])).trans_le
        ((abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j) le_rfl))
    have h2 : ‖u‖ ≤ C * ‖E u‖ := by
      have hTu := T.le_opNorm (E u); change ‖E.symm (E u)‖ ≤ _ at hTu; rw [E.symm_apply_apply u] at hTu
      exact hTu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have h3 : ‖E u‖ ≤ ∑ w, (E u w) ^ 2 + 1 := by linarith [hEu_norm, show ‖E u‖ ≤ ‖E u‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖E u‖ - 1)]]
    calc ∑ j, |(coord x j : ℝ)| ≤ ∑ j, (‖u‖ + |α j|) := Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (Fintype.card ι : ℝ) * ‖u‖ + ∑ j, |α j| := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (∑ w, (E u w) ^ 2 + 1) + ∑ j, |α j| := by
          rw [show K = (Fintype.card ι : ℝ) * C from rfl, mul_assoc]; gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 hC.le)
  have hquad_ge : emin * ∑ w, (E u w) ^ 2 ≤ rmThetaQuad e a x := by
    rw [rmThetaQuad, Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ hEu w ▸
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ w)) (sq_nonneg _)
  have hdiv : (∑ j, |(coord x j : ℝ)|) / K ≤ ∑ w, (E u w) ^ 2 + 1 + (∑ j, |α j|) / K := by
    rw [div_le_iff₀ hKpos]; linarith [show (∑ w, (E u w) ^ 2 + 1 + (∑ j, |α j|) / K) * K =
      K * (∑ w, (E u w) ^ 2 + 1) + ∑ j, |α j| by field_simp [hKpos.ne']]
  have hcemin : 0 ≤ c * emin := by positivity
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_add _ _)
  calc -c * rmThetaQuad e a x ≤ -c * (emin * ∑ w, (E u w) ^ 2) := by nlinarith [hquad_ge, hc]
    _ = c * emin * (-∑ w, (E u w) ^ 2) := by ring
    _ ≤ c * emin * (1 + (∑ j, |α j|) / K - (∑ j, |(coord x j : ℝ)|) / K) := by gcongr; linarith
    _ = c * emin * (1 + (∑ j, |α j|) / K) + -(c * emin / K) * ∑ j, |(coord x j : ℝ)| := by ring

theorem isHolomorphic_rmClassicalThetaNull {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (a : F) : IsHolomorphic (rmClassicalThetaNull e n a) := by
  classical
  let g : (InfinitePlace F → ℂ) → ℂ := fun z ↦ ∑' x : 𝓞 F, rmThetaNullTerm e n a x z
  have hcongr : Set.EqOn (fun z : InfinitePlace F → ℂ ↦
      rmClassicalThetaNull e n a fun w ↦ UpperHalfPlane.ofComplex (z w)) g (halfSpaceSet F) := fun z hz ↦ by
    simp only [rmClassicalThetaNull, rmClassicalTheta, g]
    exact tsum_congr fun x ↦ (rmThetaNullTerm_eq e n _ a x).trans <| congrArg _ <| funext fun w ↦ by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
  refine DifferentiableOn.congr (fun z₀ hz₀ ↦ ?_) hcongr
  let m : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im) / 2
  have hm_pos : 0 < m := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hz₀ w)
  have hball_im : ∀ z ∈ Metric.ball z₀ m, ∀ w : InfinitePlace F, m ≤ (z w).im := fun z hz w ↦ by
    have h2m : 2 * m ≤ (z₀ w).im := by have := Finset.inf'_le (fun v : InfinitePlace F ↦ (z₀ v).im) (Finset.mem_univ w); dsimp [m]; linarith
    have hdiff : |(z w - z₀ w).im| < m :=
      (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm (z - z₀) w).trans_lt (mem_ball_iff_norm.mp hz))
    linarith [(abs_lt.mp hdiff).1, show (z w - z₀ w).im = (z w).im - (z₀ w).im from Complex.sub_im _ _]
  let δ : ℝ := Real.pi * (n : ℝ) * m; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hδ : 0 < δ := by positivity
  let u : 𝓞 F → ℝ := fun x ↦ (2 / m) * Real.exp (-(δ / 2) * rmThetaQuad e a x)
  have hu := (summable_exp_neg_rmThetaQuad he (half_pos hδ) a).mul_left (2 / m)
  have hu₀ := summable_exp_neg_rmThetaQuad he hδ a
  have hterm_bd : ∀ x, ∀ z ∈ Metric.ball z₀ m, ‖rmThetaNullTerm e n a x z • rmThetaNullLin e n a x‖ ≤ u x := fun x z hz ↦ by
    rw [norm_smul]; have hq := rmThetaQuad_nonneg he a x
    have hexp : (δ / 2) * rmThetaQuad e a x ≤ Real.exp ((δ / 2) * rmThetaQuad e a x) := by linarith [Real.add_one_le_exp ((δ / 2) * rmThetaQuad e a x)]
    have hmul : (δ / 2) * rmThetaQuad e a x * Real.exp (-δ * rmThetaQuad e a x) ≤ Real.exp (-(δ / 2) * rmThetaQuad e a x) :=
      (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
    have hle : Real.pi * (n : ℝ) * rmThetaQuad e a x * Real.exp (-δ * rmThetaQuad e a x) ≤ u x :=
      le_of_mul_le_mul_left (by calc (m / 2) * _ = (δ / 2) * rmThetaQuad e a x * Real.exp (-δ * rmThetaQuad e a x) := by dsimp [δ]; ring
        _ ≤ Real.exp (-(δ / 2) * rmThetaQuad e a x) := hmul
        _ = (m / 2) * u x := by simp only [u]; field_simp [hm_pos.ne']) (half_pos hm_pos)
    exact (mul_le_mul (norm_rmThetaNullTerm_le he n a x (hball_im z hz)) (opNorm_rmThetaNullLin_le he n a x)
      (norm_nonneg _) (Real.exp_pos _).le).trans (by rw [mul_comm]; exact hle)
  let g'z₀ : (InfinitePlace F → ℂ) →L[ℂ] ℂ := ∑' x : 𝓞 F, rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x
  have hg'sum : Summable fun x : 𝓞 F ↦ rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x :=
    Summable.of_norm_bounded hu fun x ↦ hterm_bd x z₀ (Metric.mem_ball_self hm_pos)
  let φ (x : 𝓞 F) (z : InfinitePlace F → ℂ) : ℂ := rmThetaNullTerm e n a x z - rmThetaNullTerm e n a x z₀ -
    ((rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) z - (rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) z₀)
  have hφ_eq (x : 𝓞 F) (z : InfinitePlace F → ℂ) : φ x z = rmThetaNullTerm e n a x z -
      rmThetaNullTerm e n a x z₀ - (rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) (z - z₀) := by simp [φ, map_sub]
  have hφ_bd : ∀ x, ∀ z ∈ Metric.ball z₀ m, ‖φ x z‖ ≤ (2 * u x) * ‖z - z₀‖ := fun x z hz ↦ by
    have hfd : ∀ ζ ∈ Metric.ball z₀ m, HasFDerivWithinAt (φ x) (rmThetaNullTerm e n a x ζ • rmThetaNullLin e n a x -
        rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) (Metric.ball z₀ m) ζ := fun ζ _ ↦
      (((Complex.hasDerivAt_exp (rmThetaNullLin e n a x ζ)).comp_hasFDerivAt ζ (rmThetaNullLin e n a x).hasFDerivAt).sub_const _ |>.sub
        ((rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x).hasFDerivAt.sub_const _)).hasFDerivWithinAt
    have hnbd : ∀ ζ ∈ Metric.ball z₀ m, ‖rmThetaNullTerm e n a x ζ • rmThetaNullLin e n a x -
        rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x‖ ≤ 2 * u x := fun ζ hζ ↦
      (norm_sub_le _ _).trans (by linarith [hterm_bd x ζ hζ, hterm_bd x z₀ (Metric.mem_ball_self hm_pos)])
    simpa [φ] using (convex_ball z₀ m).norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hnbd (Metric.mem_ball_self hm_pos) hz
  have hdiff : HasFDerivAt g g'z₀ z₀ := by
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun x ↦ 2 * u x))).2 (ε / 2) (half_pos hε))
    have hfin : HasFDerivAt (fun z ↦ ∑ x ∈ T, rmThetaNullTerm e n a x z)
        (∑ x ∈ T, rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) z₀ := HasFDerivAt.fun_sum fun x _ ↦
      (Complex.hasDerivAt_exp (rmThetaNullLin e n a x z₀)).comp_hasFDerivAt z₀ (rmThetaNullLin e n a x).hasFDerivAt
    have hfin_ev : ∀ᶠ z in 𝓝 z₀, ‖z - z₀‖⁻¹ * ‖∑ x ∈ T, φ x z‖ < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp (hasFDerivAt_iff_tendsto.mp hfin)) (ε / 2) (half_pos hε)] with z hz
      simpa [hφ_eq, Finset.sum_sub_distrib, sum_apply, dist_zero_right] using hz
    filter_upwards [Metric.ball_mem_nhds z₀ hm_pos, hfin_ev] with z hz hzf
    have hs1 := Summable.of_norm_bounded hu₀ fun x ↦ norm_rmThetaNullTerm_le he n a x (hball_im z hz)
    have hs0 := Summable.of_norm_bounded hu₀ fun x ↦ norm_rmThetaNullTerm_le he n a x (hball_im z₀ (Metric.mem_ball_self hm_pos))
    have hg'app := hg'sum.hasSum.map (ContinuousLinearMap.apply ℂ ℂ (z - z₀)) (ContinuousLinearMap.continuous _)
    have hsL : Summable fun x ↦ (rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) (z - z₀) := hg'app.summable
    have hsum_φ : Summable fun x ↦ φ x z := by simpa only [← hφ_eq] using (hs1.sub hs0).sub hsL
    have heq_φ : g z - g z₀ - g'z₀ (z - z₀) = ∑' x, φ x z := by
      have hg'eq : g'z₀ (z - z₀) = ∑' x, (rmThetaNullTerm e n a x z₀ • rmThetaNullLin e n a x) (z - z₀) := hg'app.tsum_eq.symm
      simp only [g, hg'eq]; simp_rw [hφ_eq]; rw [← hs1.tsum_sub hs0, ← (hs1.sub hs0).tsum_sub hsL]
    have htail_div : ‖z - z₀‖⁻¹ * ‖∑' x : (Tᶜ : Set (𝓞 F)), φ x.1 z‖ < ε / 2 := by
      by_cases hzz : z = z₀
      · simp [hzz, half_pos hε]
      · have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
        have htail : ‖∑' x : (Tᶜ : Set (𝓞 F)), φ x.1 z‖ ≤ (∑' x : (Tᶜ : Set (𝓞 F)), 2 * u x.1) * ‖z - z₀‖ :=
          (tsum_of_norm_bounded (((hu.mul_left 2).subtype (· ∈ (Tᶜ : Set (𝓞 F)))).mul_right ‖z - z₀‖).hasSum
            fun x ↦ hφ_bd x.1 z hz).trans_eq tsum_mul_right
        calc ‖z - z₀‖⁻¹ * ‖∑' x : (Tᶜ : Set (𝓞 F)), φ x.1 z‖
            ≤ ‖z - z₀‖⁻¹ * ((∑' x : (Tᶜ : Set (𝓞 F)), 2 * u x.1) * ‖z - z₀‖) := mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hpos.le)
          _ = ∑' x : (Tᶜ : Set (𝓞 F)), 2 * u x.1 := by field_simp [hpos.ne']
          _ < ε / 2 := hT T le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
      heq_φ, ← hsum_φ.sum_add_tsum_compl (s := T)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (norm_nonneg _))).trans_lt <|
      (by rw [mul_add]; exact add_lt_add hzf htail_div : _ < ε / 2 + ε / 2).trans_eq (add_halves ε)
  exact hdiff.differentiableAt.differentiableWithinAt

theorem isHolomorphic_rmThetaNull (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (a : RMThetaIndex P e n) :
    IsHolomorphic (rmThetaNull P e n a) := by
  have heq : rmThetaNull P e n a = rmClassicalThetaNull e n (rmThetaLift P e n a) :=
    funext fun τ ↦ rmThetaCoord_zero_eq_classical P e n τ a
  exact heq ▸ isHolomorphic_rmClassicalThetaNull he hn _

open Classical in
private lemma tendsto_rmClassicalThetaNull_eq_tsum {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (a : F) :
    Tendsto (rmClassicalThetaNull e n a) atImInfty (𝓝 (∑' x : 𝓞 F, if (x : F) + a = 0 then (1 : ℂ) else 0)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let bound : 𝓞 F → ℝ := fun x ↦ Real.exp (-(Real.pi * (n : ℝ)) * rmThetaQuad e a x)
  have hsum_bd : Summable bound := summable_exp_neg_rmThetaQuad he (mul_pos Real.pi_pos hn_pos) a
  let lim : 𝓞 F → ℂ := fun x ↦ if (x : F) + a = 0 then 1 else 0
  have hlim_bd : ∀ x, ‖lim x‖ ≤ bound x := fun x ↦ by
    dsimp [lim, bound]; split_ifs with hx <;> simp [rmThetaQuad, hx, (Real.exp_pos _).le]
  have him_tend (w : InfinitePlace F) : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap :
      Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) w
  have hbound : ∀ᶠ τ in atImInfty, ∀ x : 𝓞 F, ‖rmThetaTerm e n τ a 0 x‖ ≤ bound x := by
    filter_upwards [Filter.eventually_all.mpr fun w ↦ (him_tend w).eventually_ge_atTop 1] with τ hτ x
    rw [rmThetaNullTerm_eq]; simpa [bound, mul_one] using norm_rmThetaNullTerm_le he n a x hτ
  have hterm (x : 𝓞 F) : Tendsto (fun τ : HilbertHalfSpace F ↦ rmThetaTerm e n τ a 0 x) atImInfty (𝓝 (lim x)) := by
    dsimp [lim]; split_ifs with hx
    · rw [show (fun τ : HilbertHalfSpace F ↦ rmThetaTerm e n τ a 0 x) = fun _ ↦ 1 from
        funext fun τ ↦ by simp [rmThetaTerm, hx]]; exact tendsto_const_nhds
    · let w₀ : InfinitePlace F := Classical.arbitrary _
      have hw₀_pos : 0 < realEmb w₀ e * (realEmb w₀ ((x : F) + a)) ^ 2 :=
        mul_pos (NumberField.isTotallyPositive_iff.mp he w₀ (IsTotallyReal.isReal w₀))
          (sq_pos_iff.mpr fun h0 ↦ hx ((injective_iff_map_eq_zero (realEmb w₀)).mp (RingHom.injective _) _ h0))
      let c : ℝ := Real.pi * (n : ℝ) * (realEmb w₀ e * (realEmb w₀ ((x : F) + a)) ^ 2)
      refine squeeze_zero_norm (fun τ ↦ ?_)
        (Real.tendsto_exp_atBot.comp ((him_tend w₀).const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity : 0 < c))))
      rw [rmThetaNullTerm_eq, norm_rmThetaNullTerm]; refine Real.exp_le_exp.mpr ?_
      have hsingle := Finset.single_le_sum (f := fun w : InfinitePlace F ↦
          realEmb w e * (realEmb w ((x : F) + a)) ^ 2 * (τ w).im)
        (fun w _ ↦ mul_nonneg (mul_nonneg
          (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le (sq_nonneg _)) (τ w).im_pos.le)
        (Finset.mem_univ w₀)
      have hpn : 0 ≤ Real.pi * (n : ℝ) := by positivity
      dsimp [c]; nlinarith
  have hlim_sum : Summable lim := Summable.of_norm_bounded hsum_bd hlim_bd
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun x ↦ 2 * bound x))).2 (ε / 2) (half_pos hε))
  have hfin := tendsto_finsetSum T fun x _ ↦ hterm x
  filter_upwards [(Metric.tendsto_nhds.mp hfin) (ε / 2) (half_pos hε), hbound] with τ hτf hτb
  have hτ_sum := Summable.of_norm_bounded hsum_bd hτb
  have hdiff : rmClassicalThetaNull e n a τ - ∑' x, lim x =
      ∑ x ∈ T, (rmThetaTerm e n τ a 0 x - lim x) + ∑' x : (Tᶜ : Set (𝓞 F)), (rmThetaTerm e n τ a 0 x.1 - lim x.1) := by
    rw [rmClassicalThetaNull, rmClassicalTheta, ← hτ_sum.tsum_sub hlim_sum, ← (hτ_sum.sub hlim_sum).sum_add_tsum_compl (s := T)]
  have htail : ‖∑' x : (Tᶜ : Set (𝓞 F)), (rmThetaTerm e n τ a 0 x.1 - lim x.1)‖ < ε / 2 :=
    (tsum_of_norm_bounded ((hsum_bd.mul_left 2).subtype _).hasSum fun x ↦ by
      simpa only [Function.comp_apply] using (norm_sub_le _ _).trans (by linarith [hτb x.1, hlim_bd x.1])).trans_lt (hT T le_rfl)
  rw [dist_eq_norm, hdiff]
  refine (norm_add_le _ _).trans_lt ((add_lt_add ?_ htail).trans_eq (add_halves ε))
  rw [Finset.sum_sub_distrib, ← dist_eq_norm]; exact hτf

theorem tendsto_rmClassicalThetaNull_of_mem_int {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) {a : F} (ha : a ∈ rmLatIdeal0 (F := F)) :
    Tendsto (rmClassicalThetaNull e n a) atImInfty (𝓝 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha
  have htsum : (∑' x : 𝓞 F, if (x : F) + a = 0 then (1 : ℂ) else 0) = 1 := by
    rw [tsum_eq_single (-x₀)]
    · simp [show -((algebraMap (𝓞 F) F) x₀) + a = 0 by rw [hx₀, neg_add_cancel]]
    · intro x hx
      simp [show (x : F) + a ≠ 0 from fun h0 ↦ hx <| Subtype.ext <| by
        change (x : F) = algebraMap (𝓞 F) F (-x₀); rw [map_neg, hx₀]; exact eq_neg_of_add_eq_zero_left h0]
  exact htsum ▸ tendsto_rmClassicalThetaNull_eq_tsum he hn a

theorem tendsto_rmClassicalThetaNull_of_notMem_int {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) {a : F} (ha : a ∉ rmLatIdeal0 (F := F)) :
    Tendsto (rmClassicalThetaNull e n a) atImInfty (𝓝 0) := by
  classical
  have htsum : (∑' x : 𝓞 F, if (x : F) + a = 0 then (1 : ℂ) else 0) = 0 := by
    simp [show ∀ x : 𝓞 F, (x : F) + a ≠ 0 from fun x h0 ↦ ha <| (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨-x, by change (algebraMap (𝓞 F) F) (-x) = a; rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h0).symm⟩]
  exact htsum ▸ tendsto_rmClassicalThetaNull_eq_tsum he hn a

theorem tendsto_rmThetaNull_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (rmThetaNull P e n 0) atImInfty (𝓝 1) :=
  (funext fun τ ↦ rmThetaCoord_zero_eq_classical P e n τ 0 :
    rmThetaNull P e n 0 = rmClassicalThetaNull e n (rmThetaLift P e n 0)) ▸
    tendsto_rmClassicalThetaNull_of_mem_int he hn (rmThetaLift_zero_mem_lat P e n)

theorem tendsto_rmThetaNull_of_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    {a : RMThetaIndex P e n} (ha : a ≠ 0) :
    Tendsto (rmThetaNull P e n a) atImInfty (𝓝 0) :=
  (funext fun τ ↦ rmThetaCoord_zero_eq_classical P e n τ a :
    rmThetaNull P e n a = rmClassicalThetaNull e n (rmThetaLift P e n a)) ▸
    tendsto_rmClassicalThetaNull_of_notMem_int he hn (rmThetaLift_notMem_lat_of_ne_zero P e n ha)

theorem rmThetaNull_isBigO_atImInfty (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (a : RMThetaIndex P e n) :
    rmThetaNull P e n a =O[atImInfty] (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℂ, Tendsto (rmThetaNull P e n a) atImInfty (𝓝 c) := by
    by_cases ha : a = 0
    · subst ha; exact ⟨1, tendsto_rmThetaNull_zero P he hn⟩
    · exact ⟨0, tendsto_rmThetaNull_of_ne_zero P he hn ha⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖ + 1, ?_⟩
  filter_upwards [(tendsto_norm.comp hc).eventually_lt_const (lt_add_one ‖c‖)] with τ hτ; simpa using hτ.le

theorem eventually_rmThetaNull_zero_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ τ in atImInfty, rmThetaNull P e n 0 τ ≠ 0 :=
  (tendsto_rmThetaNull_zero P he hn).eventually_ne one_ne_zero

end Lib.HilbertModularForms.Geometry.Engine
