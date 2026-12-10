module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoissonBase
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# First Poisson Step for `E₂₁(c)` (`ThetaPoissonOne`)

Proves `rmThetaAb_e21_poisson1`, reducing `rmThetaAb e n a b (E₂₁(c) • τ)` to a dual-lattice sum
over `dualOneZ F`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section FirstPoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- First Poisson step for `rmThetaAb e n a b (E₂₁(c) • τ)` over `dualOneZ F`. -/
theorem rmThetaAb_e21_poisson1 {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₀ : ℕ} (hn : n ≠ 0) (hM0 : 0 < M₀) (a b c : F)
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})] :
    rmThetaAb e n a b (E21 c • τ) =
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        (∏ w : InfinitePlace F,
          (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ∑' η : dualOneZ F,
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
              2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ))) := by
  let 𝔐₀ : Ideal (𝓞 F) := Ideal.span {(M₀ : 𝓞 F)}
  let J₀ := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hM0.ne'))
  let J₀d := Units.mk0 (FractionalIdeal.dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ J₀.ne_zero)
  let eqv_p := idealCosetEquiv (F := F) hM0
  let eqv_J : 𝓞 F ≃ (J₀ : Submodule (𝓞 F) F) := Equiv.ofBijective
    (fun y ↦ ⟨(M₀ : F) * (y : F), by
      change (M₀ : F) * (y : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F)
      rw [FractionalIdeal.mem_spanSingleton]
      exact ⟨y, by rw [Algebra.smul_def, mul_comm]⟩⟩)
    ⟨fun _ _ h ↦ IsFractionRing.injective (𝓞 F) F <|
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM0.ne') (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ by
       have hv' : v ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F) := hv
       rw [FractionalIdeal.mem_spanSingleton] at hv'
       obtain ⟨y, hy⟩ := hv'
       exact ⟨y, Subtype.ext (by simp [← hy, Algebra.smul_def, mul_comm])⟩⟩
  have hsum_full : Summable (fun p : (𝓞 F ⧸ 𝔐₀) × 𝓞 F ↦
      rmThetaTerm e n (E21 c • τ) a (fun w ↦ (realEmb w b : ℂ)) (eqv_p p)) :=
    (summable_rmThetaTerm he hn (E21 c • τ) a _).comp_injective eqv_p.injective
  have hper_q (q : 𝓞 F ⧸ 𝔐₀) :
      (∑' y : 𝓞 F, rmThetaTerm e n (E21 c • τ) a (fun w ↦ (realEmb w b : ℂ)) (eqv_p (q, y))) =
        ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) *
            Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
          (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ))) *
          ∑' ξ : (J₀d : Submodule (𝓞 F) F),
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (2 * (realEmb w (ξ : F) : ℂ) + 2 * ((n : ℝ) * realEmb w e * realEmb w b : ℂ)) *
                (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ)) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ)) := by
    let q₀ : F := (Quotient.out q : 𝓞 F)
    let P_q : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      2 * ((n : ℝ) * realEmb w e * realEmb w b : ℂ) * (realEmb w (q₀ + a) : ℂ))
    have hterm (y : 𝓞 F) :
        rmThetaTerm e n (E21 c • τ) a (fun w ↦ (realEmb w b : ℂ)) (eqv_p (q, y)) =
          P_q * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((eqv_J y : F) + (q₀ + a)) : ℂ) ^ 2 *
              ((E21 c • τ) w : ℂ)) := by
      have hy_dual : ((M₀ : F) * ((n : F) * e * b)) * (y : F) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_comm, ← Algebra.smul_def]
        exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem y hb_M0
      rw [rmThetaTerm]; conv_rhs => rw [← mul_one (_ * _), ← exp_pi_I_two_trace_one hy_dual, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hcoe_p : ((eqv_p (q, y) : 𝓞 F) : F) = q₀ + (M₀ : F) * (y : F) := by
        change ((Quotient.out q + (M₀ : 𝓞 F) * y : 𝓞 F) : F) = _; simp [q₀]
      have hcoe_J : (eqv_J y : F) = (M₀ : F) * (y : F) := rfl
      rw [hcoe_p, hcoe_J]; change _ = _; rw [← mul_add, ← mul_add]; congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    have hpois := fractionalIdeal_gaussian_poisson J₀ he hn (E21 c • τ) (q₀ + a)
    have hsum_y : (∑' y : 𝓞 F, rmThetaTerm e n (E21 c • τ) a (fun w ↦ (realEmb w b : ℂ)) (eqv_p (q, y))) =
        P_q * ∑' z : (J₀ : Submodule (𝓞 F) F), Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((z : F) + (q₀ + a)) : ℂ) ^ 2 * ((E21 c • τ) w : ℂ)) := by
      rw [← eqv_J.tsum_eq, ← tsum_mul_left]; exact tsum_congr fun y ↦ hterm y
    rw [hsum_y, hpois, show ∀ x y : ℂ, P_q * (x * y) = x * (P_q * y) from fun _ _ ↦ by ring,
      ← tsum_mul_left]
    congr 1; refine tsum_congr fun ξ ↦ ?_
    have hze (w : InfinitePlace F) : -1 / ((E21 c • τ) w : ℂ) = (zetaE21 c τ w : ℂ) := by
      rw [← neg_inv_zetaE21_eq_smul]; field_simp [UpperHalfPlane.ne_zero (zetaE21 c τ w)]
    dsimp only [P_q]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [← mul_add, ← mul_add]; congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hze w]; dsimp [q₀]; ring
  have hsumm_q (q : 𝓞 F ⧸ 𝔐₀) : Summable (fun ξ : (J₀d : Submodule (𝓞 F) F) ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (2 * (realEmb w (ξ : F) : ℂ) + 2 * ((n : ℝ) * realEmb w e * realEmb w b : ℂ)) *
          (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ)) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ))) := by
    let P₀ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      2 * ((n : ℝ) * realEmb w e * realEmb w b : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ))
    have hA (w : InfinitePlace F) : 0 < (-Complex.I * ((zetaE21 c τ w : ℂ) / ((n : ℝ) * realEmb w e : ℂ))).re := by
      have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      have hc : ((n : ℝ) * realEmb w e : ℂ) = (((n : ℝ) * realEmb w e : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, hc,
        Complex.div_ofReal_im]
      simpa [UpperHalfPlane.coe_im] using div_pos (zetaE21 c τ w).im_pos hew
    refine ((summable_dual_gaussian J₀d hA (fun w ↦ 2 * (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ))).mul_left P₀).congr fun ξ ↦ ?_
    dsimp only [P₀]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [← mul_add, ← mul_add]; congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [rmThetaAb, rmClassicalTheta, ← eqv_p.tsum_eq,
    Summable.tsum_prod' hsum_full (fun q ↦ hsum_full.comp_injective (fun _ _ h ↦ by simpa using h)),
    tsum_fintype]
  simp_rw [hper_q]; rw [← Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (fun q _ ↦ hsumm_q q),
    tsum_congr fun ξ ↦ (Finset.sum_mul Finset.univ _ _).symm]
  let neb : F := (n : F) * e * b
  have hneb_J0d : neb ∈ (J₀d : Submodule (𝓞 F) F) := by
    change neb ∈ FractionalIdeal.dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) J₀.ne_zero]
    intro v hv
    have hv' : v ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F) := hv
    rw [FractionalIdeal.mem_spanSingleton] at hv'
    obtain ⟨y, hy⟩ := hv'
    rw [← hy, Algebra.smul_def, Algebra.traceForm_apply]
    have ht := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp
      (Submodule.smul_mem _ y hb_M0) 1 (FractionalIdeal.one_mem_one _)
    rw [Algebra.traceForm_apply, mul_one, Algebra.smul_def] at ht
    rwa [show neb * ((y : F) * (M₀ : F)) = (y : F) * ((M₀ : F) * neb) by ring]
  let eqv_eta : (J₀d : Submodule (𝓞 F) F) ≃ (J₀d : Submodule (𝓞 F) F) := Equiv.addRight ⟨neb, hneb_J0d⟩
  rw [← eqv_eta.symm.tsum_eq]
  have hsum_term (η : (J₀d : Submodule (𝓞 F) F)) :
      (∑ q : 𝓞 F ⧸ 𝔐₀, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (2 * (realEmb w ((eqv_eta.symm η : F)) : ℂ) + 2 * ((n : ℝ) * realEmb w e * realEmb w b : ℂ)) *
            (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ))) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w ((eqv_eta.symm η : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ)) =
      if (η : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) then
        (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ) * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
            2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ)))
      else 0 := by
    have hη_eq : ((eqv_eta.symm η : F)) = (η : F) - neb := by
      simp [eqv_eta, sub_eq_add_neg]
    have h_M0η : (M₀ : F) * (η : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mpr fun r hr ↦ ?_
      obtain ⟨r₀, hr₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hr
      have hmem := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) J₀.ne_zero).mp η.2
        ((M₀ : F) * (r₀ : F)) (by
          change (M₀ : F) * (r₀ : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F)
          rw [FractionalIdeal.mem_spanSingleton]; exact ⟨r₀, by rw [Algebra.smul_def, mul_comm]⟩)
      rw [Algebra.traceForm_apply] at hmem ⊢
      rwa [← hr₀, show (M₀ : F) * (η : F) * (r₀ : F) = (η : F) * ((M₀ : F) * (r₀ : F)) by ring]
    let χ_raw : 𝓞 F → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F ((η : F) * (y : F)) : ℂ))
    have hχ_add (y₁ y₂ : 𝓞 F) : χ_raw (y₁ + y₂) = χ_raw y₁ * χ_raw y₂ := by
      simp only [χ_raw, map_add, mul_add, Rat.cast_add, Complex.exp_add]
    have hχ_ker {y : 𝓞 F} (hy : y ∈ 𝔐₀) : χ_raw y = 1 := by
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
      have hmem : (η : F) * (y : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (η : F) * (y : F) = z • ((M₀ : F) * (η : F)) by rw [Algebra.smul_def, hz]; push_cast; ring]
        exact Submodule.smul_mem _ z h_M0η
      obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hmem 1 (FractionalIdeal.one_mem_one _)
      have htr : (Algebra.trace ℚ F ((η : F) * (y : F)) : ℂ) = (k : ℂ) := by
        exact_mod_cast (by simpa [Algebra.traceForm_apply] using hk.symm : Algebra.trace ℚ F ((η : F) * (y : F)) = (k : ℚ))
      dsimp only [χ_raw]
      rw [htr, show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    let χ : (𝓞 F ⧸ 𝔐₀) → ℂ := Quotient.lift χ_raw fun y₁ y₂ h ↦ by
      have hd : y₁ - y₂ ∈ 𝔐₀ := Ideal.Quotient.eq.mp (Quotient.sound h)
      have h2 := hχ_add (y₁ - y₂) y₂; rw [sub_add_cancel, hχ_ker hd, one_mul] at h2; exact h2
    have hχ_out (q : 𝓞 F ⧸ 𝔐₀) : χ q = χ_raw (Quotient.out q) := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    have hq_exp (q : 𝓞 F ⧸ 𝔐₀) :
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (2 * (realEmb w ((eqv_eta.symm η : F)) : ℂ) + 2 * ((n : ℝ) * realEmb w e * realEmb w b : ℂ)) *
            (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ)) * χ q := by
      have hχq : χ q = Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (η : F) : ℂ) * (realEmb w ((Quotient.out q : 𝓞 F) : F) : ℂ)) := by
        rw [hχ_out q]; dsimp only [χ_raw]
        congr 2; rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_mul]
      rw [hχq, ← Complex.exp_add]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hη_eq]; simp only [neb, map_sub, map_add, map_mul, map_natCast,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    simp_rw [hq_exp, ← Finset.mul_sum]
    have hsum_char : ∑ q : 𝓞 F ⧸ 𝔐₀, χ q =
        if (η : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) then
          (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ) else 0 := by
      split_ifs with hmem
      · have hq1 (q : 𝓞 F ⧸ 𝔐₀) : χ q = 1 := by
          rw [hχ_out q]; dsimp only [χ_raw]
          have hmy : (η : F) * ((Quotient.out q : 𝓞 F) : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [mul_comm, ← Algebra.smul_def]; exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hmem
          obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hmy 1 (FractionalIdeal.one_mem_one _)
          have htr : (Algebra.trace ℚ F ((η : F) * ((Quotient.out q : 𝓞 F) : F)) : ℂ) = (k : ℂ) := by
            exact_mod_cast (by simpa [Algebra.traceForm_apply] using hk.symm : Algebra.trace ℚ F ((η : F) * ((Quotient.out q : 𝓞 F) : F)) = (k : ℚ))
          rw [htr, show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
            Complex.exp_int_mul_two_pi_mul_I]
        exact (Finset.sum_congr rfl fun q _ ↦ hq1 q).trans (by simp)
      · have hex_ne : ∃ q₀ : 𝓞 F ⧸ 𝔐₀, χ q₀ ≠ 1 := by
          by_contra hall; push Not at hall; apply hmem
          rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]; intro r hr
          obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hr
          obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hall (Quotient.mk _ y) : χ_raw y = 1)
          have htr : (Algebra.trace ℚ F ((η : F) * (y : F)) : ℂ) = (k : ℂ) := mul_right_cancel₀
            (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
            (by linear_combination hk : (Algebra.trace ℚ F ((η : F) * (y : F)) : ℂ) * (2 * Real.pi * Complex.I) =
              (k : ℂ) * (2 * Real.pi * Complex.I))
          exact ⟨k, by simpa [Algebra.traceForm_apply] using (by rw [← hy]; exact_mod_cast htr : Algebra.trace ℚ F ((η : F) * r) = (k : ℚ)).symm⟩
        obtain ⟨q₀, hq₀⟩ := hex_ne
        have hshift : χ q₀ * ∑ q : 𝓞 F ⧸ 𝔐₀, χ q = ∑ q : 𝓞 F ⧸ 𝔐₀, χ q := by
          rw [Finset.mul_sum]; simp_rw [show ∀ q : 𝓞 F ⧸ 𝔐₀, χ q₀ * χ q = χ (q₀ + q) by
            intro q; induction q₀ using Quotient.inductionOn with | _ x₀ =>
            induction q using Quotient.inductionOn with | _ x => exact (hχ_add x₀ x).symm]
          exact Fintype.sum_equiv (Equiv.addLeft q₀) _ _ fun _ ↦ rfl
        exact mul_left_cancel₀ (sub_ne_zero.mpr hq₀)
          (by linear_combination hshift : (χ q₀ - 1) * ∑ q, χ q = (χ q₀ - 1) * 0)
    rw [hsum_char]; split_ifs with hmem
    · rw [mul_comm _ (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ), mul_assoc]; congr 1
      rw [← Complex.exp_add]; congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hη_eq]; simp only [neb, map_sub, map_mul, map_natCast,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    · simp
  rw [tsum_congr hsum_term]
  let incl : dualOneZ F → (J₀d : Submodule (𝓞 F) F) := fun η ↦ ⟨η.1, by
    change (η : F) ∈ FractionalIdeal.dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) J₀.ne_zero]
    intro v hv
    have hv' : v ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F) := hv
    rw [FractionalIdeal.mem_spanSingleton] at hv'
    obtain ⟨y, hy⟩ := hv'
    exact (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp η.2 v <| by
      rw [← hy, Algebra.smul_def]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨y * M₀, by push_cast; ring⟩⟩
  have hincl_inj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have htsum_sub :
      (∑' η : (J₀d : Submodule (𝓞 F) F),
        if (η : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) then
          (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ) * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
              2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ)))
        else 0) =
      (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ) * ∑' η : dualOneZ F,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
            2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ))) := by
    have hzero : Function.support (fun y : (J₀d : Submodule (𝓞 F) F) ↦
        if (y : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) then
          (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ) * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (y : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
              2 * (realEmb w (y : F) : ℂ) * (realEmb w a : ℂ)))
        else 0) ⊆ Set.range incl := fun y hy ↦ by
      by_cases hmem : (y : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
      · exact ⟨⟨y.1, hmem⟩, Subtype.ext rfl⟩
      · exact False.elim (hy (ite_eq_right_iff.mpr fun h ↦ absurd h hmem))
    rw [← hincl_inj.tsum_eq hzero, ← tsum_mul_left]
    exact tsum_congr fun η ↦ ite_eq_left_iff.mpr fun h ↦ absurd η.2 h
  rw [htsum_sub]
  have hcard_eq : (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℂ) =
      ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) : ℂ) := by
    have hq : (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) = (Fintype.card (𝓞 F ⧸ 𝔐₀) : ℚ) := by
      change (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M₀ : F)) : ℚ) = _
      rw [show (M₀ : F) = algebraMap (𝓞 F) F (M₀ : 𝓞 F) by simp,
        ← FractionalIdeal.coeIdeal_span_singleton (M₀ : 𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact_mod_cast hq.symm
  have hnorm_nz : ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) : ℂ) ≠ 0 := by
    rw [← hcard_eq]; exact Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  rw [Complex.ofReal_mul, mul_inv, hcard_eq,
    show ∀ x y z w : ℂ, (x⁻¹ * y * z) * (x * w) = (x⁻¹ * x) * (y * z * w) from fun _ _ _ _ ↦ by ring,
    inv_mul_cancel₀ hnorm_nz, one_mul]

end FirstPoisson

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
