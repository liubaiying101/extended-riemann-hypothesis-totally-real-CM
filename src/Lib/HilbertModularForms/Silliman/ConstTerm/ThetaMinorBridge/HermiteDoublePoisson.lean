module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonOne
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoissonBase
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoisson
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Double-Poisson `E₂₁(c)` Transformation for `rmThetaAbDeriv`

Proves `rmThetaAbDeriv_e21_doublePoisson`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section HermiteDoublePoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Double-Poisson `E₂₁(c)` transformation for `rmThetaAbDeriv` (same `C_e21` coefficients as
`rmThetaAb_e21_doublePoisson`, with extra Jacobian factor `-(c_{w₀} τ_{w₀} + 1)`). -/
theorem rmThetaAbDeriv_e21_doublePoisson {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₀ M_W : ℕ} (hn : n ≠ 0) (hM0 : 0 < M₀) (hMW : 0 < M_W) (a b c : F)
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * c * ((2 * (n : F) * e)⁻¹) * (1 : F) ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_b : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F)
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})]
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    rmThetaAbDeriv e n a b w₀ (E21 c • τ) =
      -((realEmb w₀ c : ℂ) * (τ w₀ : ℂ) + 1) *
        (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) *
        ∑ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)},
          C_e21 e n M_W a b c x₀ *
            rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) w₀ τ := by
  classical
  have h1 := rmThetaAbDeriv_e21_poisson1 he hn hM0 a b c hb_M0 w₀ τ
  let 𝔐_W : Ideal (𝓞 F) := Ideal.span {(M_W : 𝓞 F)}
  let J_dual := dualOneUnit F
  let Q_r := dualOneZ F ⧸ dualOneMulSubmod F M_W
  let eqv_r : Q_r × dualOneZ F ≃ dualOneZ F := Equiv.ofBijective
    (fun p ↦ Quotient.out p.1 + (M_W : ℤ) • p.2)
    ⟨fun ⟨r₁, ξ₁⟩ ⟨r₂, ξ₂⟩ h ↦ by
      have hr : r₁ = r₂ := by
        have hmk0 (ξ : dualOneZ F) :
            Submodule.Quotient.mk (p := dualOneMulSubmod F M_W) ((M_W : ℤ) • ξ) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨ξ, rfl⟩
        have hm := congrArg (Submodule.Quotient.mk (p := dualOneMulSubmod F M_W)) h
        dsimp only at hm
        rw [Submodule.Quotient.mk_add, hmk0, add_zero,
          Submodule.Quotient.mk_add, hmk0, add_zero] at hm
        exact (Quotient.out_eq r₁).symm.trans (hm.trans (Quotient.out_eq r₂))
      subst hr
      exact Prod.ext rfl (Subtype.ext <| mul_left_cancel₀ (Nat.cast_ne_zero.mpr hMW.ne')
        (by simpa [zsmul_eq_mul] using congrArg Subtype.val (add_left_cancel h))),
     fun η ↦ by
       let r := Submodule.Quotient.mk (p := dualOneMulSubmod F M_W) η
       obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.eq (dualOneMulSubmod F M_W)).mp (Quotient.out_eq r).symm
       exact ⟨(r, ξ), by have hξ' : (M_W : ℤ) • ξ = η - Quotient.out r := hξ; dsimp only; rw [hξ']; abel⟩⟩
  let neb : F := (n : F) * e * b
  obtain ⟨_, hbd_summ, hnorm_η⟩ := summable_dualOne_deriv he hn a b c τ
  let term_η (η : dualOneZ F) : ℂ :=
    (realEmb w₀ ((η : F) - neb) : ℂ) *
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
          ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
        2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ)))
  have hsum_η : Summable (term_η ∘ eqv_r) := by
    refine (Summable.of_norm_bounded (hbd_summ (|realEmb w₀ neb| + 1) (by positivity)) fun η ↦ ?_).comp_injective
      eqv_r.injective
    dsimp only [term_η]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn1 := hnorm_η η 0 0; simp only [zero_mul, add_zero] at hn1
    refine mul_le_mul ?_ hn1 (norm_nonneg _) (by positivity)
    rw [map_sub]
    calc |realEmb w₀ (η : F) - realEmb w₀ neb| ≤ |realEmb w₀ (η : F)| + |realEmb w₀ neb| := abs_sub _ _
      _ ≤ (|realEmb w₀ neb| + 1) + ∑ u, |realEmb u (η : F)| := by
          linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (η : F))) (Finset.mem_univ w₀)]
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
  have hMWC : (M_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hew (w) : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
  let pref₂ : ℂ :=
    ((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
        Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
      (∏ w : InfinitePlace F, (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) *
        realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ)))
  let jac₂ : ℂ := (M_W : ℂ) * ((((M_W ^ 2 : ℕ) : ℝ) * realEmb w₀ (((n : F) * e)⁻¹) : ℂ) * (ζ_inv w₀ : ℂ))⁻¹ * (M_W : ℂ)
  have hper_r (r₀ : Q_r) :
      (∑' ξ : dualOneZ F, term_η (eqv_r (r₀, ξ))) =
        pref₂ * jac₂ * ∑ x₀ : 𝓞 F ⧸ 𝔐_W,
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - neb) : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
              2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
                (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) *
          rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) w₀ τ := by
    let rF : F := ((Quotient.out r₀ : dualOneZ F) : F)
    let C₀ : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (-(realEmb w (rF - neb) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
        2 * (realEmb w rF : ℂ) * (realEmb w a : ℂ)))
    let a₂ : F := (rF - neb) / (M_W : F)
    have hterm_ξ (ξ : dualOneZ F) : term_η (eqv_r (r₀, ξ)) =
        ((M_W : ℂ) * C₀) * ((realEmb w₀ ((ξ : F) + a₂) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) : ℂ) *
              (realEmb w ((ξ : F) + a₂) : ℂ) ^ 2 * (ζ_inv w : ℂ))) := by
      have heqr : (eqv_r (r₀, ξ) : F) = rF + (M_W : F) * (ξ : F) := by dsimp only [eqv_r]; simp [rF]
      have hlin_f : (realEmb w₀ ((eqv_r (r₀, ξ) : F) - neb) : ℂ) =
          (M_W : ℂ) * (realEmb w₀ ((ξ : F) + a₂) : ℂ) := by
        rw [show (eqv_r (r₀, ξ) : F) - neb = (M_W : F) * ((ξ : F) + a₂) by
          rw [heqr]; dsimp only [a₂]; field_simp [hMWF]; ring]
        simp [map_mul, map_natCast]
      have hcross : (-(M_W : F) ^ 2 * c * ((2 * (n : F) * e)⁻¹) * ((ξ : F) ^ 2) -
          (rF - neb) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F) +
          (M_W : F) * a * (ξ : F)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1m : -(M_W : F) ^ 2 * c * ((2 * (n : F) * e)⁻¹) * ((ξ : F) ^ 2) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hc1' : -(M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ ∈
              (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
            rw [show -(M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ =
                (-1 : 𝓞 F) • ((M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * 1) by rw [Algebra.smul_def]; push_cast; ring]
            exact Submodule.smul_mem _ _ hc1
          have hm := FractionalIdeal.mul_mem_mul hc1' (FractionalIdeal.mul_mem_mul ξ.2 ξ.2)
          rw [show (dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) from rfl,
            ← mul_assoc, inv_mul_cancel₀ (show FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 from (dualOneUnit F).ne_zero), one_mul] at hm
          simpa [sq] using hm
        have h2m : (rF - neb) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hm := FractionalIdeal.mul_mem_mul (hc_cross_b (Quotient.out r₀)) ξ.2
          rwa [show (dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) from rfl,
            mul_assoc, inv_mul_cancel₀ (show FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 from (dualOneUnit F).ne_zero), mul_one] at hm
        have h3m : (M_W : F) * a * (ξ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          simpa only [one_mul, show (dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F) =
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) from rfl] using
            FractionalIdeal.mul_mem_mul ha_MW ξ.2
        exact Submodule.add_mem _ (Submodule.sub_mem _ h1m h2m) h3m
      dsimp only [term_η]
      rw [hlin_f, mul_assoc (M_W : ℂ) C₀, mul_left_comm C₀, ← mul_assoc (M_W : ℂ) (realEmb w₀ _ : ℂ)]; congr 1
      dsimp only [C₀]
      conv_rhs => rw [← mul_one (_ * _), ← exp_pi_I_two_trace_one hcross, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [← mul_add, ← mul_add]; congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [heqr, show (ζ_inv w : ℂ) = -1 / (τ w : ℂ) from rfl,
        show (zetaE21 c τ w : ℂ) = -1 / (τ w : ℂ) - (realEmb w c : ℂ) from rfl]
      simp only [a₂, neb, map_div₀, map_sub, map_add, map_mul, map_inv₀, map_pow, map_natCast, map_neg,
        map_ofNat, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_ofNat]
      push_cast; field_simp [hew w, hnC, hMWC, UpperHalfPlane.ne_zero (τ w)]; ring
    have hpois := fractionalIdeal_hermite1_poisson J_dual he₂ hMW2 ζ_inv a₂ w₀
    have hdual_eq : (FractionalIdeal.dual ℤ ℚ (J_dual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) =
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
      congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (I : Submodule (𝓞 F) F))
        (FractionalIdeal.dual_dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    let eqv_O : 𝓞 F ≃ (FractionalIdeal.dual ℤ ℚ (J_dual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
      Equiv.ofBijective (fun m ↦ ⟨(m : F), hdual_eq.symm ▸ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨m, rfl⟩⟩)
        ⟨fun _ _ h ↦ IsFractionRing.injective (𝓞 F) F (Subtype.mk.inj h),
         fun ⟨_, hv⟩ ↦ by obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hdual_eq ▸ hv); exact ⟨m, Subtype.ext hm⟩⟩
    let eqv_m := idealCosetEquiv (F := F) hMW
    let term_m (m : 𝓞 F) : ℂ :=
      (realEmb w₀ ((m : F) / (M_W : F)) : ℂ) * C₀ *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (m : F) : ℂ) ^ 2 / (((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) : ℂ) * (-1 / (ζ_inv w : ℂ)) +
          2 * (realEmb w (m : F) : ℂ) * (realEmb w a₂ : ℂ)))
    have hstep1 : (∑' ξ : dualOneZ F, term_η (eqv_r (r₀, ξ))) = pref₂ * jac₂ * ∑' m : 𝓞 F, term_m m := by
      rw [tsum_congr hterm_ξ, tsum_mul_left]
      have hpois' : (∑' x : dualOneZ F, (realEmb w₀ ((x : F) + a₂) : ℂ) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) : ℂ) *
                (realEmb w ((x : F) + a₂) : ℂ) ^ 2 * (ζ_inv w : ℂ))) = _ := hpois
      rw [hpois', ← eqv_O.tsum_eq]
      have hprod_eq : (∏ w : InfinitePlace F, (-Complex.I * (((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) : ℂ) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ))) =
          (∏ w : InfinitePlace F, (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ))) :=
        Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring
      rw [hprod_eq]
      change ((M_W : ℂ) * C₀) * (pref₂ * _ * ∑' m : 𝓞 F, _) = _
      rw [show ∀ p q s : ℂ, ((M_W : ℂ) * C₀) * (p * q * s) = p * ((M_W : ℂ) * q * (M_W : ℂ)) * (((M_W : ℂ)⁻¹ * C₀) * s) by
          intro p q s; field_simp [hMWC], ← tsum_mul_left]
      dsimp only [jac₂]; congr 1; refine tsum_congr fun m ↦ ?_
      dsimp only [term_m]; rw [show (eqv_O m : F) = (m : F) from rfl, map_div₀, map_natCast, Complex.ofReal_div]
      push_cast; field_simp [hMWC]
    rw [hstep1]; congr 1
    let P_x (x₀ : 𝓞 F ⧸ 𝔐_W) : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (-(realEmb w (rF - neb) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
        2 * (realEmb w rF : ℂ) * (realEmb w a : ℂ) +
        2 * (realEmb w rF : ℂ) * (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ)))
    have hsplit (x₀ : 𝓞 F ⧸ 𝔐_W) (y : 𝓞 F) : term_m (eqv_m (x₀, y)) =
        P_x x₀ * ((realEmb w₀ ((y : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ) *
          rmThetaTerm e n τ (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (fun w ↦ (realEmb w (-b) : ℂ)) y) := by
      have hm_div : (eqv_m (x₀, y) : F) / (M_W : F) = (y : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F) := by
        change (((Quotient.out x₀ + (M_W : 𝓞 F) * y : 𝓞 F) : F)) / (M_W : F) = _
        push_cast; field_simp [hMWF]; ring
      have hry_dual : rF * (y : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ y (Quotient.out r₀ : dualOneZ F).2
      dsimp only [term_m, P_x, C₀]; rw [hm_div, rmThetaTerm, mul_left_comm (Complex.exp _), mul_assoc]; congr 1
      conv_rhs => rw [← mul_one (_ * _), ← exp_pi_I_two_trace_one hry_dual, mul_assoc, ← Complex.exp_add]
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [← mul_add, ← mul_add, ← mul_add]; congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hinvζ : -1 / (ζ_inv w : ℂ) = (τ w : ℂ) := by
        change -1 / (-1 / (τ w : ℂ)) = (τ w : ℂ); field_simp [UpperHalfPlane.ne_zero (τ w)]
      have hm_eq : (eqv_m (x₀, y) : F) = (M_W : F) * ((y : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) := by
        rw [← hm_div, mul_div_cancel₀ _ hMWF]
      rw [hinvζ, hm_eq]
      simp only [a₂, neb, map_div₀, map_sub, map_add, map_mul, map_inv₀, map_neg, map_natCast,
        Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_natCast]
      push_cast; field_simp [hew w, hnC, hMWC]; ring
    let g_fn (x₀ : 𝓞 F ⧸ 𝔐_W) (m : 𝓞 F) : ℂ := if (eqv_m.symm m).1 = x₀ then term_m m else 0
    have hg_summ (x₀ : 𝓞 F ⧸ 𝔐_W) : Summable (g_fn x₀) ∧ (∑' m, g_fn x₀ m) =
        P_x x₀ * rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) w₀ τ := by
      let incl : 𝓞 F → 𝓞 F := fun y ↦ eqv_m (x₀, y)
      have hinj : Function.Injective incl := fun _ _ h ↦ congrArg Prod.snd (eqv_m.injective h)
      have hzero : ∀ m ∉ Set.range incl, g_fn x₀ m = 0 := fun m hm ↦
        ite_eq_right_iff.mpr fun hx ↦ absurd ⟨(eqv_m.symm m).2, by simp [incl, ← hx]⟩ hm
      have hcomp (y : 𝓞 F) : g_fn x₀ (incl y) =
          P_x x₀ * ((realEmb w₀ ((y : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ) *
            rmThetaTerm e n τ (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (fun w ↦ (realEmb w (-b) : ℂ)) y) := by
        simp only [g_fn, incl, eqv_m.symm_apply_apply, ↓reduceIte]; exact hsplit x₀ y
      refine ⟨(hinj.summable_iff hzero).mp (((summable_rmThetaAbDeriv_term he hn _ _ w₀ τ).mul_left (P_x x₀)).congr
        fun y ↦ (hcomp y).symm), ?_⟩
      rw [← hinj.tsum_eq (fun m hm ↦ by_contra fun hn' ↦ hm (hzero m hn')), tsum_congr hcomp, tsum_mul_left]; rfl
    rw [tsum_congr fun m ↦ show term_m m = ∑ x₀, g_fn x₀ m by
          dsimp [g_fn]; rw [Finset.sum_ite_eq Finset.univ (eqv_m.symm m).1 fun _ ↦ term_m m]; simp,
      Summable.tsum_finsetSum fun x₀ _ ↦ (hg_summ x₀).1]
    exact Finset.sum_congr rfl fun x₀ _ ↦ (hg_summ x₀).2
  have hjac : (((n : ℝ) * realEmb w₀ e : ℂ) * ((E21 c • τ) w₀ : ℂ))⁻¹ * jac₂ =
      -((realEmb w₀ c : ℂ) * (τ w₀ : ℂ) + 1) := by
    rw [← neg_inv_zetaE21_eq_smul c τ w₀]
    dsimp only [jac₂]
    rw [show (ζ_inv w₀ : ℂ) = -1 / (τ w₀ : ℂ) from rfl, ← zetaE21_mul_tau c τ w₀]
    simp only [map_inv₀, map_mul, map_natCast, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
    push_cast; field_simp [hew w₀, hnC, hMWC, UpperHalfPlane.ne_zero (τ w₀), UpperHalfPlane.ne_zero (zetaE21 c τ w₀)]
  have hpref :
      ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)))) *
        pref₂ =
      (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) := by
    have hsqrt_cancel : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        ((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
            Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ = 1 := by
      have habs : (FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) : ℝ) = |(NumberField.discr F : ℝ)|⁻¹ := by
        have hq := absNorm_dual_one F
        change ((FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) = _
        rw [hq]; push_cast; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hd_pos : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
      have hs_nz : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd_pos).ne'
      have hs2 : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ^ 2 = |(NumberField.discr F : ℝ)| := by exact_mod_cast Real.sq_sqrt hd_pos.le
      rw [habs, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv, ← hs2]; field_simp [hs_nz]
    have hprod_w (w : InfinitePlace F) :
        (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)) *
          (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (M_W : ℂ)⁻¹ * ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ) := by
      have hne_pos : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      have h1w := neg_I_mul_pos_mul_neg_inv_cpow_neg_half hne_pos (zetaE21 c τ w)
      rw [neg_inv_zetaE21_eq_smul] at h1w
      have h2w := neg_I_mul_pos_mul_neg_inv_cpow_neg_half
        (by positivity : 0 < ((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) (τ w)
      have h1w' : (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)) =
          (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ * (-Complex.I * (zetaE21 c τ w : ℂ)) ^ (1 / 2 : ℂ) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using h1w
      have h2w' : (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ)) =
          (Real.sqrt (((M_W ^ 2 : ℕ) : ℝ) * ((n : ℝ) * realEmb w e)⁻¹) : ℂ)⁻¹ * (-Complex.I * (τ w : ℂ)) ^ (1 / 2 : ℂ) := by
        simpa [map_inv₀, map_mul, map_natCast, mul_assoc, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using h2w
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
        _ = _ := by rw [hsqC, cpow_half_neg_I_mul_zetaE21_tau]
    dsimp only [pref₂]
    calc _ = ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
            ((FractionalIdeal.absNorm (J_dual : FractionalIdeal (𝓞 F)⁰ F) *
                Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹) *
            ∏ w, ((-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ)) *
              (-Complex.I * ((M_W ^ 2 : ℕ) : ℝ) * realEmb w (((n : F) * e)⁻¹) * (ζ_inv w : ℂ)) ^ (-(1 / 2 : ℂ))) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = ∏ w, ((M_W : ℂ)⁻¹ * ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) := by
            rw [hsqrt_cancel, one_mul]; exact Finset.prod_congr rfl fun w _ ↦ hprod_w w
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
  rw [h1]
  change _ * (∑' η : dualOneZ F, term_η η) = _
  rw [← eqv_r.tsum_eq,
    show (∑' x : Q_r × dualOneZ F, term_η (eqv_r x)) = ∑' x, (term_η ∘ eqv_r) x from rfl,
    Summable.tsum_prod' hsum_η (fun r₀ ↦ hsum_η.comp_injective fun _ _ h ↦ by simpa using h),
    tsum_fintype]
  change _ * ∑ r₀ : Q_r, ∑' ξ : dualOneZ F, term_η (eqv_r (r₀, ξ)) = _
  simp_rw [hper_r, ← Finset.mul_sum]
  rw [show ∀ p₁ j₁ s : ℂ, (p₁ * j₁) * ((pref₂ * jac₂) * s) = (j₁ * jac₂) * (p₁ * pref₂) * s by intros; ring,
    hjac, hpref, ← mul_assoc]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_; dsimp only [C_e21]; rw [Finset.sum_mul]

end HermiteDoublePoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
