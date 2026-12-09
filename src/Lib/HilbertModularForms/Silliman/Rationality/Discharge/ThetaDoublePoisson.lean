module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoissonBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaPoissonOne
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata

/-!
# Double-Poisson `E₂₁(c)` Transformation (`ThetaDoublePoisson`)

Proves `rmThetaAb_e21_doublePoisson`: second Poisson step yielding `C_e21` times
`rmThetaAb e n (x₀ / M_W) (-b) τ`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DoublePoissonFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Double-Poisson transformation of `rmThetaAb e n a b (E₂₁(c) • τ)` for any modulus `M_W`
clearing all cross terms. -/
theorem rmThetaAb_e21_doublePoisson {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₀ M_W : ℕ} (hn : n ≠ 0) (hM0 : 0 < M₀) (hMW : 0 < M_W) (a b c : F)
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * c * ((2 * (n : F) * e)⁻¹) * (1 : F) ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_b : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F)
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})]
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    rmThetaAb e n a b (E21 c • τ) =
      (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) *
        ∑ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)},
          C_e21 e n M_W a b c x₀ *
            rmThetaAb e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) τ := by
  have h1 := rmThetaAb_e21_poisson1 he hn hM0 a b c hb_M0 τ
  let 𝔐_W : Ideal (𝓞 F) := Ideal.span {(M_W : 𝓞 F)}
  let J_dual := dualOneUnit F
  let Q_r := dualOneZ F ⧸ dualOneMulSubmod F M_W
  let eqv_r : Q_r × dualOneZ F ≃ dualOneZ F := Equiv.ofBijective
    (fun p ↦ Quotient.out p.1 + (M_W : ℤ) • p.2)
    ⟨fun ⟨r₁, ξ₁⟩ ⟨r₂, ξ₂⟩ h ↦ by
      have hr : r₁ = r₂ := by
        have hm := congrArg (Submodule.Quotient.mk (p := dualOneMulSubmod F M_W)) h
        have h1m : (M_W : ℤ) • ξ₁ ∈ dualOneMulSubmod F M_W := ⟨ξ₁, rfl⟩
        have h2m : (M_W : ℤ) • ξ₂ ∈ dualOneMulSubmod F M_W := ⟨ξ₂, rfl⟩
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr h1m, add_zero,
          Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr h2m, add_zero] at hm
        exact (Quotient.out_eq r₁).symm.trans (hm.trans (Quotient.out_eq r₂))
      subst hr
      exact Prod.ext rfl (Subtype.ext <| mul_left_cancel₀ (Nat.cast_ne_zero.mpr hMW.ne')
        (by simpa [zsmul_eq_mul] using congrArg Subtype.val (add_left_cancel h))),
     fun η ↦ by
       let r := Submodule.Quotient.mk (p := dualOneMulSubmod F M_W) η
       obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.eq (dualOneMulSubmod F M_W)).mp (Quotient.out_eq r).symm
       exact ⟨(r, ξ), by
         have hξ' : (M_W : ℤ) • ξ = η - Quotient.out r := hξ
         dsimp only; rw [hξ']; abel⟩⟩
  have hA_η (w : InfinitePlace F) :
      0 < (-Complex.I * ((zetaE21 c τ w : ℂ) / ((n : ℝ) * realEmb w e : ℂ))).re := by
    have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
    have hc : ((n : ℝ) * realEmb w e : ℂ) = (((n : ℝ) * realEmb w e : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, hc,
      Complex.div_ofReal_im]; simpa [UpperHalfPlane.coe_im] using div_pos (zetaE21 c τ w).im_pos hew
  have hsum_full_η : Summable (fun p : Q_r × dualOneZ F ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (eqv_r p : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
            ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
          2 * (realEmb w (eqv_r p : F) : ℂ) * (realEmb w a : ℂ)))) := by
    let P_b : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e * (realEmb w b) ^ 2 : ℂ) * (zetaE21 c τ w : ℂ))
    change Summable ((fun η : dualOneZ F ↦ Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
          ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
        2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ)))) ∘ eqv_r)
    refine ((summable_dual_gaussian J_dual hA_η
      (fun w ↦ 2 * (realEmb w a : ℂ) - 2 * (realEmb w b : ℂ) * (zetaE21 c τ w : ℂ))).mul_left P_b
      |>.congr fun η ↦ ?_).comp_injective eqv_r.injective
    dsimp only [P_b]; rw [← Complex.exp_add]; congr 1; rw [← mul_add]; congr 1
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hnC : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have heC (w : InfinitePlace F) : (realEmb w e : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).ne'
    field_simp [hnC, heC w]; ring
  let ζ_inv : HilbertHalfSpace F := fun w ↦ ⟨-1 / (τ w : ℂ), by
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (τ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (τ w)))⟩
  have he₂ : NumberField.IsTotallyPositive (((n : F) * e)⁻¹) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    simp only [map_inv₀, map_mul, map_natCast, inv_pos]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (NumberField.isTotallyPositive_iff.mp he w hw)
  have hMW2 : M_W ^ 2 ≠ 0 := pow_ne_zero 2 hMW.ne'
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he
  have hMWF : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
  have hper_r (r₀ : Q_r) :
      (∑' ξ : dualOneZ F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (eqv_r (r₀, ξ) : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
            ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
          2 * (realEmb w (eqv_r (r₀, ξ) : F) : ℂ) * (realEmb w a : ℂ)))) =
      ((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
          Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) *
          realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ∑' m : 𝓞 F,
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ))) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((m : F) / (M_W : F)) : ℂ) ^ 2 * (τ w : ℂ) +
              2 * (realEmb w ((m : F) / (M_W : F)) : ℂ) * (-(realEmb w b : ℂ)) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
                (realEmb w ((m : F) / (M_W : F)) : ℂ) / ((n : ℝ) * realEmb w e : ℂ))) := by
    let rF : F := ((Quotient.out r₀ : dualOneZ F) : F)
    let C₀ : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (-(realEmb w (rF - (n : F) * e * b) : ℂ) ^ 2 /
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
        2 * (realEmb w rF : ℂ) * (realEmb w a : ℂ)))
    let a₂ : F := (rF - (n : F) * e * b) / (M_W : F)
    have hterm_ξ (ξ : dualOneZ F) :
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (eqv_r (r₀, ξ) : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
            2 * (realEmb w (eqv_r (r₀, ξ) : F) : ℂ) * (realEmb w a : ℂ))) =
        C₀ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) : ℂ) *
            (realEmb w ((ξ : F) + a₂) : ℂ) ^ 2 * (ζ_inv w : ℂ)) := by
      have hcross : (-(M_W : F) ^ 2 * c * ((2 * (n : F) * e)⁻¹) * ((ξ : F) ^ 2) -
          (rF - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F) +
          (M_W : F) * a * (ξ : F)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1m : -(M_W : F) ^ 2 * c * ((2 * (n : F) * e)⁻¹) * ((ξ : F) ^ 2) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hc1' : -(M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ ∈
              (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
            rw [show -(M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ =
                (-1 : 𝓞 F) • ((M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * (1 : F)) by
              rw [Algebra.smul_def]; push_cast; ring]
            exact Submodule.smul_mem _ _ hc1
          have hξd : (ξ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := ξ.2
          have hm := FractionalIdeal.mul_mem_mul hc1' (FractionalIdeal.mul_mem_mul hξd hξd)
          rw [← mul_assoc, inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), one_mul] at hm
          simpa [sq] using hm
        have h2m : (rF - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hξd : (ξ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := ξ.2
          have hm := FractionalIdeal.mul_mem_mul (hc_cross_b (Quotient.out r₀)) hξd
          rwa [mul_assoc, inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one] at hm
        have h3m : (M_W : F) * a * (ξ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hm := FractionalIdeal.mul_mem_mul ha_MW ξ.2; rwa [one_mul] at hm
        exact Submodule.add_mem _ (Submodule.sub_mem _ h1m h2m) h3m
      conv_rhs => rw [← mul_one (C₀ * _), ← exp_pi_I_two_trace_one hcross, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have heqr : (eqv_r (r₀, ξ) : F) = rF + (M_W : F) * (ξ : F) := by
        dsimp only [eqv_r]; simp [rF]
      rw [← mul_add, ← mul_add]; congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hew : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
      have hn0' : ((n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hMWC : (M_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
      have hτw : (τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (τ w)
      rw [heqr, show (ζ_inv w : ℂ) = -1 / (τ w : ℂ) from rfl,
        show (zetaE21 c τ w : ℂ) = -1 / (τ w : ℂ) - (realEmb w c : ℂ) from rfl]
      simp only [a₂, map_div₀, map_sub, map_add, map_mul, map_inv₀, map_pow, map_natCast, map_neg,
        map_ofNat, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      push_cast; field_simp [hew, hn0', hMWC, hτw]; ring
    have hpois := fractionalIdeal_gaussian_poisson J_dual he₂ hMW2 ζ_inv a₂
    have hsum_ξ : (∑' ξ : dualOneZ F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (eqv_r (r₀, ξ) : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
            2 * (realEmb w (eqv_r (r₀, ξ) : F) : ℂ) * (realEmb w a : ℂ)))) =
        C₀ * ∑' ξ : (J_dual : Submodule (𝓞 F) F), Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) : ℂ) *
            (realEmb w ((ξ : F) + a₂) : ℂ) ^ 2 * (ζ_inv w : ℂ)) := by
      rw [← tsum_mul_left]; exact tsum_congr fun ξ ↦ hterm_ξ ξ
    have hdual_eq : (FractionalIdeal.dual ℤ ℚ (J_dual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) =
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
      rw [show (J_dual : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 from rfl,
        FractionalIdeal.dual_dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)]
    let eqv_m : 𝓞 F ≃ (FractionalIdeal.dual ℤ ℚ (J_dual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
      Equiv.ofBijective (fun m ↦ ⟨(m : F), hdual_eq.symm ▸ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨m, rfl⟩⟩)
        ⟨fun _ _ h ↦ IsFractionRing.injective (𝓞 F) F (by simpa using congrArg Subtype.val h),
         fun ⟨_, hv⟩ ↦ by obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hdual_eq ▸ hv)
                          exact ⟨m, Subtype.ext (by simpa using hm)⟩⟩
    rw [hsum_ξ, hpois, ← eqv_m.tsum_eq, show ∀ x y z : ℂ, x * (y * z) = y * (x * z) from fun _ _ _ ↦ by ring,
      ← tsum_mul_left]
    congr 2
    · refine Finset.prod_congr rfl fun _ _ ↦ ?_; congr 1; ring
    · ext m; dsimp only [C₀]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [← mul_add, ← mul_add]; congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hew : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
      have hn0' : ((n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hMWC : (M_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
      have hinvζ : -1 / (ζ_inv w : ℂ) = (τ w : ℂ) := by
        change -1 / (-1 / (τ w : ℂ)) = (τ w : ℂ); field_simp [UpperHalfPlane.ne_zero (τ w)]
      rw [hinvζ, show (eqv_m m : F) = (m : F) from rfl]
      simp only [a₂, map_div₀, map_sub, map_mul, map_inv₀, map_natCast, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      push_cast; field_simp [hew, hn0', hMWC]; ring
  have hpref :
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        (((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
            Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
          (∏ w : InfinitePlace F, (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) *
            realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ)))) =
      (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) := by
    have hsqrt_cancel : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        ((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
            Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ = 1 := by
      have habs : (FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) : ℝ) = |(NumberField.discr F : ℝ)|⁻¹ := by
        have hq := absNorm_dual_one F
        change (FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) = _ at hq
        rw [show (FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
            ((FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) from rfl,
          hq]; push_cast; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hd_pos : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
      have hs_nz : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd_pos).ne'
      have hs2 : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ^ 2 = |(NumberField.discr F : ℝ)| := by
        exact_mod_cast Real.sq_sqrt hd_pos.le
      rw [habs, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv, ← hs2]
      field_simp [hs_nz]
    have hprod_w (w : InfinitePlace F) :
        (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)) *
          (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (M_W : ℂ)⁻¹ * ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ) := by
      have hne_pos : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      have h1w := neg_I_mul_pos_mul_neg_inv_cpow_neg_half hne_pos (zetaE21 c τ w)
      have h2w := neg_I_mul_pos_mul_neg_inv_cpow_neg_half (by positivity : 0 < ((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) (τ w)
      rw [neg_inv_zetaE21_eq_smul] at h1w
      have h1w' : (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)) =
          (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ * (-Complex.I * (zetaE21 c τ w : ℂ)) ^ (1 / 2 : ℂ) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using h1w
      have h2w' : (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ)) =
          (Real.sqrt (((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) : ℂ)⁻¹ * (-Complex.I * (τ w : ℂ)) ^ (1 / 2 : ℂ) := by
        simpa [map_inv₀, map_mul, map_natCast, mul_assoc, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast] using h2w
      rw [h1w', h2w']
      have hsq : Real.sqrt ((n : ℝ) * realEmb w e) *
          Real.sqrt (((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) = (M_W : ℝ) := by
        rw [← Real.sqrt_mul hne_pos.le, mul_comm ((M_W ^ 2 : ℕ) : ℝ) _, ← mul_assoc,
          mul_inv_cancel₀ hne_pos.ne', one_mul, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M_W)]
      have hsqC : (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
          (Real.sqrt (((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) : ℂ)⁻¹ = (M_W : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, hsq, Complex.ofReal_natCast]
      calc _ = ((Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
              (Real.sqrt (((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) : ℂ)⁻¹) *
              ((-Complex.I * (zetaE21 c τ w : ℂ)) ^ (1 / 2 : ℂ) * (-Complex.I * (τ w : ℂ)) ^ (1 / 2 : ℂ)) := by ring
        _ = (M_W : ℂ)⁻¹ * ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ) := by
            rw [hsqC, cpow_half_neg_I_mul_zetaE21_tau]
    calc (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
          (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ))) *
          (((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
              Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
            (∏ w : InfinitePlace F, (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) *
              realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ))))
        = ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
            ((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
                Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹) *
            ∏ w : InfinitePlace F, ((-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)) *
              (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ))) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = ∏ w : InfinitePlace F, ((M_W : ℂ)⁻¹ * ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) := by
            rw [hsqrt_cancel, one_mul]; exact Finset.prod_congr rfl fun w _ ↦ hprod_w w
      _ = (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) *
            ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
  rw [h1, ← eqv_r.tsum_eq, Summable.tsum_prod' hsum_full_η
    (fun r₀ ↦ hsum_full_η.comp_injective (fun _ _ h ↦ by simpa using h)), tsum_fintype]
  simp_rw [hper_r, ← Finset.mul_sum, ← mul_assoc _ (_ * ∏ w, _) _, hpref]
  congr 1
  let eqv_m := idealCosetEquiv (F := F) hMW
  have hper_r₀ (r₀ : Q_r) :
      (∑' m : 𝓞 F,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
            2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ))) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((m : F) / (M_W : F)) : ℂ) ^ 2 * (τ w : ℂ) +
            2 * (realEmb w ((m : F) / (M_W : F)) : ℂ) * (-(realEmb w b : ℂ)) +
            2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
              (realEmb w ((m : F) / (M_W : F)) : ℂ) / ((n : ℝ) * realEmb w e : ℂ)))) =
      ∑ x₀ : 𝓞 F ⧸ 𝔐_W,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
            2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
            2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
              (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) *
          rmThetaAb e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) τ := by
    let term_m (m : 𝓞 F) : ℂ :=
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ))) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((m : F) / (M_W : F)) : ℂ) ^ 2 * (τ w : ℂ) +
          2 * (realEmb w ((m : F) / (M_W : F)) : ℂ) * (-(realEmb w b : ℂ)) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
            (realEmb w ((m : F) / (M_W : F)) : ℂ) / ((n : ℝ) * realEmb w e : ℂ)))
    have hterm_split (x₀ : 𝓞 F ⧸ 𝔐_W) (y : 𝓞 F) :
        term_m (eqv_m (x₀, y)) =
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
                (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) *
          rmThetaTerm e n τ (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (fun w ↦ (realEmb w (-b) : ℂ)) y := by
      have hry_dual : ((Quotient.out r₀ : dualOneZ F) : F) * (y : F) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_comm, ← Algebra.smul_def]
        exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem y
          (Quotient.out r₀ : dualOneZ F).2
      dsimp only [term_m]; rw [rmThetaTerm]
      conv_rhs => rw [← mul_one (_ * _), ← exp_pi_I_two_trace_one hry_dual, mul_assoc, ← Complex.exp_add]
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [← mul_add, ← mul_add, ← mul_add]; congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hew : realEmb w e ≠ 0 := mt (map_eq_zero (realEmb w)).mp he0
      have hn0' : ((n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [show (eqv_m (x₀, y) : F) / (M_W : F) = (y : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F) by
        change (((Quotient.out x₀ + (M_W : 𝓞 F) * y : 𝓞 F) : F)) / (M_W : F) = _
        push_cast; field_simp [hMWF]; ring]
      simp only [map_add, map_neg, map_div₀, map_mul, map_natCast, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp [hew, hn0']; ring
    let g : (𝓞 F ⧸ 𝔐_W) → 𝓞 F → ℂ := fun x₀ m ↦ if (eqv_m.symm m).1 = x₀ then term_m m else 0
    have hg_summ (x₀ : 𝓞 F ⧸ 𝔐_W) : Summable (g x₀) ∧ (∑' m : 𝓞 F, g x₀ m) =
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
            2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
            2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
              (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) *
          rmThetaAb e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) τ := by
      let incl_x : 𝓞 F → 𝓞 F := fun y ↦ eqv_m (x₀, y)
      have hinj : Function.Injective incl_x := fun _ _ h ↦ congrArg Prod.snd (eqv_m.injective h)
      have hzero : ∀ m ∉ Set.range incl_x, g x₀ m = 0 := fun m hm ↦ by
        dsimp only [g]; exact ite_eq_right_iff.mpr fun hx ↦ absurd ⟨(eqv_m.symm m).2, by simp [incl_x, ← hx]⟩ hm
      have hcomp (y : 𝓞 F) : g x₀ (incl_x y) =
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
                (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) *
            rmThetaTerm e n τ (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))
              (fun w ↦ (realEmb w (-b) : ℂ)) y := by
        simp only [g, incl_x, eqv_m.symm_apply_apply, ↓reduceIte]; exact hterm_split x₀ y
      have hsupp : Function.support (g x₀) ⊆ Set.range incl_x :=
        fun m hm ↦ by_contra fun hn ↦ hm (hzero m hn)
      refine ⟨(hinj.summable_iff hzero).mp (((summable_rmThetaTerm he hn τ _ _).mul_left _).congr
        fun y ↦ (hcomp y).symm), ?_⟩
      rw [← hinj.tsum_eq hsupp, tsum_congr hcomp, tsum_mul_left]; rfl
    rw [tsum_congr fun m ↦ show term_m m = ∑ x₀, g x₀ m by
          dsimp [g]; rw [Finset.sum_ite_eq Finset.univ (eqv_m.symm m).1 fun _ ↦ term_m m]; simp,
      Summable.tsum_finsetSum (fun x₀ _ ↦ (hg_summ x₀).1)]
    exact Finset.sum_congr rfl fun x₀ _ ↦ (hg_summ x₀).2
  simp_rw [hper_r₀]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_; dsimp only [C_e21]; rw [Finset.sum_mul]

end DoublePoissonFormula

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
