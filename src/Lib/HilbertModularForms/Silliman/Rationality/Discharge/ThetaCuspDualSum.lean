module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Model
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Finset.Functor
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cusp `c = 0` Vanishing and Dual Gaussian Tail at Level `N₂` (`ThetaCuspDualSum`)

Proves:
1. `rmLevelIndex_fst_nontrivial`: `∃ s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫), s.1 ≠ 0`.
2. `tendsto_slash_rmThetaAb4_ev_cZero_zero`: for `δ 1 0 = 0` and `s.1 ≠ 0`,
   `slash 2 δ (fun τ ↦ rmThetaAb ep.e 4 (u0 s) (u1 s) τ ^ 4) → 0` along `atImInfty`.
3. `tendsto_dual_gaussian_sum_ev`: dominated convergence on dual lattice for `c ≠ 0` Poisson step.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspDualSum

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- There exists `s : RMLevelIndex (P.t cl) ep.e N₂` with `s.1 ≠ 0`. -/
lemma rmLevelIndex_fst_nontrivial (ep : ExtParams P 𝔫 cl) :
    ∃ s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫), s.1 ≠ 0 := by
  let N₂ := extEvenLevel F 𝔫
  have hN₂_ne : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hx_mem : (N₂ : F)⁻¹ ∈ rmDualIdeal0 (P.t cl) ep.e N₂ := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨ep.e, ep.he.1, ?_⟩; field_simp [hN₂_ne, he0]
  have hx_not : (N₂ : F)⁻¹ ∉ rmLatIdeal0 (F := F) := fun hmem ↦ by
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hmem
    have haN : a * (N₂ : 𝓞 F) = 1 := IsFractionRing.injective (𝓞 F) F <| by
      rw [map_mul, map_natCast, map_one]
      change (a : F) * (N₂ : F) = 1
      change (a : F) = (N₂ : F)⁻¹ at ha
      rw [ha, inv_mul_cancel₀ hN₂_ne]
    have hnorm := congrArg (Algebra.norm ℤ) haN
    rw [map_mul, map_one, show (N₂ : 𝓞 F) = algebraMap ℤ (𝓞 F) (N₂ : ℤ) from
      (map_natCast (algebraMap ℤ (𝓞 F)) N₂).symm,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank] at hnorm
    have hdvd : ((N₂ : ℤ) ^ Module.finrank ℚ F) ∣ 1 := ⟨Algebra.norm ℤ a, by linarith⟩
    have hle : ((N₂ : ℤ) ^ Module.finrank ℚ F).natAbs ≤ 1 :=
      Int.natAbs_le_of_dvd_ne_zero hdvd one_ne_zero
    have hg : 1 ≤ Module.finrank ℚ F := Module.finrank_pos.nat_succ_le
    have hpos : 0 < 2 ^ Module.finrank ℚ F * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1) :=
      Nat.pos_of_ne_zero fun h0 ↦ extEvenLevel_ne_zero F 𝔫 (by
        dsimp [extEvenLevel]; rw [mul_assoc, mul_assoc, h0, mul_zero])
    have hN2_ge : 64 ≤ N₂ := by
      dsimp [N₂, extEvenLevel]; rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right 64 hpos
    have hpow : 64 ≤ N₂ ^ Module.finrank ℚ F :=
      le_trans hN2_ge (Nat.le_self_pow (by omega : Module.finrank ℚ F ≠ 0) N₂)
    have hnat : ((N₂ : ℤ) ^ Module.finrank ℚ F).natAbs = N₂ ^ Module.finrank ℚ F := by
      simp [Int.natAbs_pow]
    omega
  refine ⟨(Submodule.Quotient.mk ⟨_, hx_mem⟩, 0), fun h0 ↦ hx_not ?_⟩
  exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf
    (rmDualIdeal0 (P.t cl) ep.e N₂))).mp h0

/-- For `δ 1 0 = 0` and `s.1 ≠ 0`, `slash 2 δ (rmThetaAb ep.e 4 (u0 s) (u1 s) · ^ 4) → 0`. -/
theorem tendsto_slash_rmThetaAb4_ev_cZero_zero (ep : ExtParams P 𝔫 cl)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 = 0)
    {s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)} (hs : s.1 ≠ 0) :
    Tendsto (slash 2 δ (fun τ ↦ rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
      (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ ^ 4)) (atImInfty (F := F)) (𝓝 0) := by
  let N₂ := extEvenLevel F 𝔫
  let α := rmLevelU0 (P.t cl) ep.e N₂ s
  let β := rmLevelU1 (P.t cl) ep.e N₂ s
  have hdet_eq : δ 0 0 * δ 1 1 = (δ.det : F) := by
    have h := Matrix.det_fin_two (δ : Matrix (Fin 2) (Fin 2) F)
    rw [hc, mul_zero, sub_zero] at h; exact h.symm
  have hd_ne : δ 1 1 ≠ 0 := fun h0 ↦ δ.det.ne_zero (by rw [← hdet_eq, h0, mul_zero])
  have haf_const (τ : HilbertHalfSpace F) :
      automorphyFactor 2 δ τ = detNormFactor 2 δ *
        ∏ w : InfinitePlace F, (realEmb w (δ 1 1) : ℂ) ^ (-(2 : ℤ)) := by
    simp [automorphyFactor, toGLReal, UpperHalfPlane.denom, hc]
  have him (w : InfinitePlace F) : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap :
      Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
  have had_pos (w : InfinitePlace F) : 0 < realEmb w (δ 0 0 / δ 1 1) := by
    have hdet : 0 < realEmb w (δ.det : F) := realEmb_det_pos_of_mem_GL2Plus hδ w
    have hdw : realEmb w (δ 1 1) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
    have hm : realEmb w (δ 0 0) * realEmb w (δ 1 1) = realEmb w (δ.det : F) := by
      rw [← map_mul, hdet_eq]
    rw [map_div₀, show realEmb w (δ 0 0) / realEmb w (δ 1 1) =
        realEmb w (δ.det : F) / realEmb w (δ 1 1) ^ 2 by field_simp [hdw]; linarith]
    positivity
  have him_smul (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
      ((δ • τ) w).im = realEmb w (δ 0 0 / δ 1 1) * (τ w).im := by
    have hdw : (realEmb w (δ 1 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd_ne)
    rw [show ((δ • τ) w).im = (((δ • τ) w : ℂ)).im from rfl, smul_apply,
      UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hδ w)]
    have hsp : UpperHalfPlane.num (toGLReal w δ) (τ w) / UpperHalfPlane.denom (toGLReal w δ) (τ w) =
        ((realEmb w (δ 0 0) / realEmb w (δ 1 1) : ℝ) : ℂ) * (τ w : ℂ) +
          ((realEmb w (δ 0 1) / realEmb w (δ 1 1) : ℝ) : ℂ) := by
      simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
        Matrix.GeneralLinearGroup.map_apply, hc, map_zero, Complex.ofReal_zero, zero_mul, zero_add]
      push_cast; field_simp [hdw]
    rw [hsp, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im, map_div₀]
  let η : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let term (τ : HilbertHalfSpace F) (m : 𝓞 F) : ℂ :=
    rmThetaTerm ep.e 4 (δ • τ) α (fun w ↦ (realEmb w β : ℂ)) m
  let bound (m : 𝓞 F) : ℝ := ‖rmThetaTerm ep.e 4 η α (fun w ↦ (realEmb w β : ℂ)) m‖
  have hsum_bd : Summable bound := (summable_rmThetaTerm ep.he.2.1 (by norm_num) η α _).norm
  have hnorm_eq (τ₀ : HilbertHalfSpace F) (m : 𝓞 F) :
      ‖rmThetaTerm ep.e 4 τ₀ α (fun w ↦ (realEmb w β : ℂ)) m‖ =
        Real.exp (-∑ w : InfinitePlace F, Real.pi * ((4 : ℝ) * realEmb w ep.e) *
          (realEmb w ((m : F) + α)) ^ 2 * (τ₀ w).im) := by
    rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.im_sum, mul_neg, Finset.mul_sum]
    refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_))
    simp only [Nat.cast_ofNat]
    have hz_eq : ((4 : ℝ) : ℂ) * (realEmb w ep.e : ℂ) *
        ((realEmb w ((m : F) + α) : ℂ) ^ 2 * (τ₀ w : ℂ) +
          2 * (realEmb w ((m : F) + α) : ℂ) * (realEmb w β : ℂ)) =
        ((4 * realEmb w ep.e * realEmb w ((m : F) + α) ^ 2 : ℝ) : ℂ) * (τ₀ w : ℂ) +
          ((4 * realEmb w ep.e * (2 * realEmb w ((m : F) + α) * realEmb w β) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hz_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, add_zero, add_zero]; ring
  have hbound : ∀ᶠ τ in atImInfty, ∀ m : 𝓞 F, ‖term τ m‖ ≤ bound m := by
    have hev : ∀ w : InfinitePlace F, ∀ᶠ τ in atImInfty, 1 ≤ ((δ • τ) w).im := fun w ↦ by
      simpa only [him_smul] using ((him w).const_mul_atTop (had_pos w)).eventually_ge_atTop 1
    filter_upwards [Filter.eventually_all.mpr hev] with τ hτ m
    dsimp only [term, bound]; rw [hnorm_eq, hnorm_eq]; refine Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun w _ ↦ ?_))
    have hew : 0 < realEmb w ep.e := NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)
    have hη1 : (η w).im = 1 := Complex.I_im
    exact mul_le_mul_of_nonneg_left (hη1 ▸ hτ w) (by positivity)
  have hα_not : α ∉ rmLatIdeal0 (F := F) := by
    simp only [α, rmLevelU0, hs, ↓reduceIte]; exact rmThetaLift_notMem_lat_of_ne_zero (P.t cl) ep.e N₂ hs
  have hterm_tend (m : 𝓞 F) : Tendsto (fun τ ↦ term τ m) atImInfty (𝓝 0) := by
    let w₀ : InfinitePlace F := Classical.arbitrary _
    have hma_ne : (m : F) + α ≠ 0 := fun h0 ↦ hα_not <| by
      have hm : -(m : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨-m, by simp⟩
      exact show α ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) by convert hm using 1; linear_combination h0
    have hw₀ : 0 < Real.pi * ((4 : ℝ) * realEmb w₀ ep.e) * (realEmb w₀ ((m : F) + α)) ^ 2 := by
      have hew : 0 < realEmb w₀ ep.e := NumberField.isTotallyPositive_iff.mp ep.he.2.1 w₀ (IsTotallyReal.isReal w₀)
      have hmw : realEmb w₀ ((m : F) + α) ≠ 0 := mt (map_eq_zero (realEmb w₀)).mp hma_ne
      positivity
    refine squeeze_zero_norm (fun τ ↦ ?_)
      (Real.tendsto_exp_atBot.comp (((him w₀).const_mul_atTop (had_pos w₀)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hw₀)))
    dsimp only [term]; rw [hnorm_eq]; refine Real.exp_le_exp.mpr <| by
      have hle := Finset.single_le_sum (f := fun w : InfinitePlace F ↦
          Real.pi * ((4 : ℝ) * realEmb w ep.e) * (realEmb w ((m : F) + α)) ^ 2 * ((δ • τ) w).im)
        (fun w _ ↦ by
          have hew : 0 < realEmb w ep.e := NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)
          exact mul_nonneg (by positivity) ((δ • τ) w).im_pos.le) (Finset.mem_univ w₀)
      rw [him_smul τ w₀] at hle; linarith
  have hsum_tend : Tendsto (fun τ ↦ rmThetaAb ep.e 4 α β (δ • τ)) atImInfty (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun m ↦ 2 * bound m))).2 (ε / 2) (half_pos hε))
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_finsetSum T fun m _ ↦ hterm_tend m)) (ε / 2) (half_pos hε),
      hbound] with τ hτf hτb
    have hZ_sum := Summable.of_norm_bounded hsum_bd hτb
    have htail : ‖∑' m : (Tᶜ : Set (𝓞 F)), term τ m.1‖ < ε / 2 :=
      (tsum_of_norm_bounded ((hsum_bd.mul_left 2).subtype _).hasSum fun m ↦ by
        simpa only [Function.comp_apply] using (hτb m.1).trans (by linarith [norm_nonneg (term τ m.1), hτb m.1])).trans_lt
        (hT T le_rfl)
    rw [dist_zero_right]; change ‖∑' m : 𝓞 F, term τ m‖ < ε
    rw [← hZ_sum.sum_add_tsum_compl (s := T)]
    refine (norm_add_le _ _).trans_lt (add_lt_add ?_ htail |>.trans_eq (add_halves ε))
    simpa [dist_zero_right] using hτf
  let c : ℂ := detNormFactor 2 δ * ∏ w : InfinitePlace F, (realEmb w (δ 1 1) : ℂ) ^ (-(2 : ℤ))
  have hfun : slash 2 δ (fun τ ↦ rmThetaAb ep.e 4 α β τ ^ 4) = fun τ ↦ c * rmThetaAb ep.e 4 α β (δ • τ) ^ 4 :=
    funext fun τ ↦ by rw [slash, haf_const]
  rw [hfun]; simpa using ((hsum_tend.pow 4).const_mul c)

/-- Dominated convergence on dual lattice for `c ≠ 0` Poisson step. -/
lemma tendsto_dual_gaussian_sum_ev (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (a : F) :
    Tendsto (fun Z : HilbertHalfSpace F ↦
      ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (Z w : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))))
      (atImInfty (F := F)) (𝓝 1) := by
  let Jdual := FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F)
  let Jsub : Submodule (𝓞 F) F := Jdual
  obtain ⟨d, hd_mem, hd_int⟩ := Jdual.isFractional
  have hd_ne : (d : F) ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := F)).not.mpr (nonZeroDivisors.ne_zero hd_mem)
  have hmul_int (ξ : Jsub) : ∃ x' : 𝓞 F, algebraMap (𝓞 F) F x' = (d : F) * (ξ : F) := by
    have h := hd_int (ξ : F) ξ.2; rwa [Algebra.smul_def] at h
  let emb (ξ : Jsub) : 𝓞 F := Classical.choose (hmul_int ξ)
  have hemb (ξ : Jsub) : (emb ξ : F) = (d : F) * (ξ : F) := Classical.choose_spec (hmul_int ξ)
  have hemb_inj : Function.Injective emb := fun ξ₁ ξ₂ h ↦ Subtype.ext <|
    mul_left_cancel₀ hd_ne <| by rw [← hemb ξ₁, ← hemb ξ₂, h]
  let η : HilbertHalfSpace F := fun w ↦
    ⟨Complex.I * (((((n : ℝ) * realEmb w e) ^ 2 * (realEmb w (d : F)) ^ 2)⁻¹ : ℝ) : ℂ), by
      have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      have hdw : realEmb w (d : F) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]; positivity⟩
  let term (Z : HilbertHalfSpace F) (ξ : Jsub) : ℂ :=
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (Z w : ℂ) +
        2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ)))
  have hnorm (Z : HilbertHalfSpace F) (ξ : Jsub) :
      ‖term Z ξ‖ = Real.exp (-∑ w : InfinitePlace F,
        Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e)) * (Z w).im) := by
    dsimp only [term]; rw [Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.im_sum, mul_neg, Finset.mul_sum]
    refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_))
    have hre1 : ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ)) =
        (((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e) : ℝ) : ℂ) := by push_cast; rfl
    have hre2 : (2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ)) =
        ((2 * realEmb w (ξ : F) * realEmb w a : ℝ) : ℂ) := by push_cast; rfl
    rw [hre1, hre2, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]; ring
  let bound : Jsub → ℝ := fun ξ ↦ ‖rmThetaTerm e n η 0 0 (emb ξ)‖
  have hsum_bd : Summable bound := (summable_rmThetaTerm he hn η 0 0).norm.comp_injective hemb_inj
  have hbd_eq (ξ : Jsub) :
      bound ξ = Real.exp (-∑ w : InfinitePlace F,
        Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e))) := by
    dsimp only [bound]; rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul,
      Complex.I_mul_re, Complex.im_sum, mul_neg, Finset.mul_sum]
    refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_))
    have hew : (n : ℝ) * realEmb w e ≠ 0 := (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))).ne'
    have hdw : realEmb w (d : F) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
    have hηim : (η w).im = (((n : ℝ) * realEmb w e) ^ 2 * (realEmb w (d : F)) ^ 2)⁻¹ := by
      change (Complex.I * (((((n : ℝ) * realEmb w e) ^ 2 * (realEmb w (d : F)) ^ 2)⁻¹ : ℝ) : ℂ)).im = _
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
    have hterm_im :
        (((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((emb ξ : F) + 0) : ℂ) ^ 2 * (η w : ℂ) +
          2 * (realEmb w ((emb ξ : F) + 0) : ℂ) * (0 : ℂ))).im =
        (n : ℝ) * realEmb w e * (realEmb w (emb ξ : F)) ^ 2 * (η w).im := by
      rw [show ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((emb ξ : F) + 0) : ℂ) ^ 2 * (η w : ℂ) +
            2 * (realEmb w ((emb ξ : F) + 0) : ℂ) * (0 : ℂ)) =
          (((n : ℝ) * realEmb w e * (realEmb w (emb ξ : F)) ^ 2 : ℝ) : ℂ) * (η w : ℂ) by simp; ring]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, add_zero]
    rw [show (0 : RMComplexSpace F) w = 0 from rfl, hterm_im, hηim, hemb, map_mul]; field_simp [hew, hdw]
  have him (w : InfinitePlace F) : Tendsto (fun Z : HilbertHalfSpace F ↦ (Z w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap :
      Tendsto (fun Z : HilbertHalfSpace F ↦ fun v ↦ (Z v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
  have hbound : ∀ᶠ Z in atImInfty, ∀ ξ : Jsub, ‖term Z ξ‖ ≤ bound ξ := by
    filter_upwards [Filter.eventually_all.mpr fun w ↦ (him w).eventually_ge_atTop 1] with Z hZ ξ
    rw [hnorm, hbd_eq]; refine Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun w _ ↦ ?_))
    have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hZ w) (by positivity)
  let lim : Jsub → ℂ := fun ξ ↦ if ξ = 0 then 1 else 0
  have hlim_bd (ξ : Jsub) : ‖lim ξ‖ ≤ bound ξ := by
    dsimp only [lim]; rw [hbd_eq]; split_ifs with hξ <;> simp [(Real.exp_pos _).le, *]
  have hterm (ξ : Jsub) : Tendsto (fun Z ↦ term Z ξ) atImInfty (𝓝 (lim ξ)) := by
    dsimp only [lim]; split_ifs with hξ
    · subst hξ; exact (funext fun Z ↦ by simp [term] : (fun Z ↦ term Z 0) = fun _ ↦ 1) ▸ tendsto_const_nhds
    · let w₀ : InfinitePlace F := Classical.arbitrary _
      have hξ0 : (ξ : F) ≠ 0 := fun h0 ↦ hξ (Subtype.ext h0)
      have hw₀ : 0 < Real.pi * ((realEmb w₀ (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w₀ e)) := by
        have hew : 0 < (n : ℝ) * realEmb w₀ e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          (NumberField.isTotallyPositive_iff.mp he w₀ (IsTotallyReal.isReal w₀))
        have hξw : realEmb w₀ (ξ : F) ≠ 0 := mt (map_eq_zero (realEmb w₀)).mp hξ0
        positivity
      refine squeeze_zero_norm (fun Z ↦ ?_)
        (Real.tendsto_exp_atBot.comp ((him w₀).const_mul_atTop_of_neg (neg_lt_zero.mpr hw₀)))
      rw [hnorm]; refine Real.exp_le_exp.mpr <| by
        have hle := Finset.single_le_sum (f := fun w : InfinitePlace F ↦
            Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e)) * (Z w).im)
          (fun w _ ↦ by
            have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
              (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
            exact mul_nonneg (by positivity) (Z w).im_pos.le) (Finset.mem_univ w₀)
        linarith
  have htsum : Tendsto (fun Z ↦ ∑' ξ : Jsub, term Z ξ) atImInfty (𝓝 (∑' ξ : Jsub, lim ξ)) := by
    have hlim_sum : Summable lim := Summable.of_norm_bounded hsum_bd hlim_bd
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun ξ ↦ 2 * bound ξ))).2 (ε / 2) (half_pos hε))
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_finsetSum T fun ξ _ ↦ hterm ξ)) (ε / 2) (half_pos hε),
      hbound] with Z hZf hZb
    have hZ_sum := Summable.of_norm_bounded hsum_bd hZb
    have htail : ‖∑' ξ : (Tᶜ : Set Jsub), (term Z ξ.1 - lim ξ.1)‖ < ε / 2 :=
      (tsum_of_norm_bounded ((hsum_bd.mul_left 2).subtype _).hasSum fun ξ ↦ by
        simpa only [Function.comp_apply] using (norm_sub_le _ _).trans (by linarith [hZb ξ.1, hlim_bd ξ.1])).trans_lt
        (hT T le_rfl)
    rw [dist_eq_norm, ← hZ_sum.tsum_sub hlim_sum, ← (hZ_sum.sub hlim_sum).sum_add_tsum_compl (s := T)]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (by rwa [Finset.sum_sub_distrib, ← dist_eq_norm]) htail).trans_eq
      (add_halves ε))
  have hlim_sum : ∑' ξ : Jsub, lim ξ = 1 := by
    rw [tsum_eq_single (0 : Jsub) (fun ξ hξ ↦ by simp [lim, hξ])]; simp [lim]
  rwa [hlim_sum] at htsum

end CuspDualSum
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
