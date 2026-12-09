module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonDerivAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonGauss
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonOne
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Unified Single-Poisson `θ₀` and `∂_z(θ_s/θ₀)` Identities

Unified exact Fourier expansion of `θ₀(γ • τ, 0)` and `rmThetaAbDeriv` for any even cusp `γ`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SinglePoissonFormulas

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unified single-Poisson theorem for `θ₀(γ • τ, 0)` and `rmThetaAbDeriv(γ • τ)` at any even cusp `γ`. -/
theorem exists_evenCusp_pref_and_poisson (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    ∃ (L₂ : ℂ) (P_fn : HilbertHalfSpace F → ℂ),
      L₂ ≠ 0 ∧
      (∀ τ, P_fn τ ≠ 0) ∧
      (∀ τ, automorphyFactor 1 γ τ * (P_fn τ) ^ 2 = L₂) ∧
      (∀ τ, rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) 0 0 =
        P_fn τ * evenCuspTheta0Fn M cl hγ τ) ∧
      (∀ (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
        (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F),
        rmShiftPhase (P.t cl) (M.e cl) 1 (M.r cl) 0 s *
          ((M.r cl : ℂ) * (realEmb w₀ (M.e cl) : ℂ)) *
          rmThetaAbDeriv (M.e cl) 1
            ((M.r cl : F) * rmLevelU0 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) s)
            ((M.r cl : F) * rmLevelU1 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) s) w₀ (γ • τ) =
        P_fn τ * (-UpperHalfPlane.denom (toGLReal w₀ γ) (τ w₀) *
          evenCuspDerivFn M cl hγ s w₀ τ)) := by
  classical
  by_cases hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · exact exists_evenCusp_pref_and_poisson_c0 M cl hγ hc
  let e := M.e cl; let he := M.he cl; let r := M.r cl; let hr := M.hr cl; let N := r * r * 1
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let Δ : F := (γ.det : F)
  have hΔ0 : Δ ≠ 0 := γ.det.ne_zero
  have hdetN_ne : detNormFactor 1 γ ≠ 0 := by
    rw [detNormFactor, Complex.ofReal_ne_zero]
    have hn : (Algebra.norm ℚ Δ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hΔ0
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hn) _).ne'
  have hinv_ζ := evenCusp_inv_zeta hγ.1 hc
  let ac := a / c; let Hu := cuspBaseUnit he0 (n := 1) one_ne_zero ac
  let H := evenCuspBaseIdeal he0 ac
  let _ : Finite (𝓞 F ⧸ H) := finite_idealQuot (evenCuspBaseIdeal_ne_bot he0 ac)
  let _ : Fintype (𝓞 F ⧸ H) := Fintype.ofFinite _
  let G₀ : ℂ := ∑ t : 𝓞 F ⧸ H,
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (e * ac * (t.out : F) ^ 2) : ℂ))
  have hG₀_ne : G₀ ≠ 0 := evenCusp_gaussSum_ne_zero he hγ hc
  let c₀ : ℂ := ((FractionalIdeal.absNorm (Hu : FractionalIdeal (𝓞 F)⁰ F) *
    Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  have hc₀_ne : c₀ ≠ 0 := by
    refine inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ ?_))
    · exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr Hu.ne_zero
    · exact (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  let ζ (τ : HilbertHalfSpace F) : HilbertHalfSpace F := cuspInvZeta hγ.1 hc τ
  let P_fn (τ : HilbertHalfSpace F) : ℂ :=
    c₀ * (∏ w : InfinitePlace F, (-Complex.I * (realEmb w e : ℂ) * (ζ τ w : ℂ)) ^ (-(1 / 2 : ℂ))) * G₀
  have hP_ne (τ : HilbertHalfSpace F) : P_fn τ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc₀_ne (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)) hG₀_ne
    have hA : -Complex.I * (realEmb w e : ℂ) * (ζ τ w : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)))
        (UpperHalfPlane.ne_zero _)
    exact fun h0 ↦ hA ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  let L₂ : ℂ := detNormFactor 1 γ * c₀ ^ 2 * G₀ ^ 2 *
    ∏ w : InfinitePlace F, (-Complex.I * (realEmb w c : ℂ) / ((realEmb w e : ℂ) * (realEmb w Δ : ℂ)))
  have hL₂_ne : L₂ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hdetN_ne (pow_ne_zero 2 hc₀_ne))
      (pow_ne_zero 2 hG₀_ne)) (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
    exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0))
        (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hΔ0)))
  have hP_sq (τ : HilbertHalfSpace F) : automorphyFactor 1 γ τ * (P_fn τ) ^ 2 = L₂ := by
    dsimp only [P_fn, L₂, automorphyFactor]
    rw [mul_pow, mul_pow, ← Finset.prod_pow]
    have hprod : (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ^ (-(1 : ℤ))) *
        (∏ w : InfinitePlace F, ((-Complex.I * (realEmb w e : ℂ) * (ζ τ w : ℂ)) ^ (-(1 / 2 : ℂ))) ^ 2) =
        ∏ w : InfinitePlace F, (-Complex.I * (realEmb w c : ℂ) / ((realEmb w e : ℂ) * (realEmb w Δ : ℂ))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      let A := -Complex.I * (realEmb w e : ℂ) * (ζ τ w : ℂ)
      have hew : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
      have hζw : (ζ τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
      have hΔw : (realEmb w Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hΔ0)
      have hden := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
      have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hew) hζw
      have hsq : (A ^ (-(1 / 2 : ℂ))) ^ 2 = A⁻¹ := by
        rw [sq, ← Complex.cpow_add _ _ hA, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring,
          Complex.cpow_neg_one]
      rw [zpow_neg_one, hsq]
      have hi : (ζ τ w : ℂ)⁻¹ =
          -(realEmb w c : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) / (realEmb w Δ : ℂ) := by
        have := hinv_ζ τ w; rw [neg_div, one_div] at this; linear_combination -this
      dsimp only [A]
      rw [mul_inv, mul_inv, hi, show (-Complex.I)⁻¹ = Complex.I by
        apply inv_eq_of_mul_eq_one_right; simp [Complex.I_mul_I]]
      field_simp [hden, hew, hΔw]
    linear_combination detNormFactor 1 γ * c₀ ^ 2 * G₀ ^ 2 * hprod
  let eqvH : H ≃ (Hu : Submodule (𝓞 F) F) :=
    Equiv.ofBijective (fun h : H ↦ (⟨(h.1 : F), h.2⟩ : (Hu : Submodule (𝓞 F) F)))
      ⟨fun h₁ h₂ heq ↦ Subtype.ext (IsFractionRing.injective (𝓞 F) F
          (show (h₁.1 : F) = (h₂.1 : F) from congrArg (fun z : (Hu : Submodule (𝓞 F) F) ↦ z.1) heq)),
       fun ⟨x, hx⟩ ↦ by
        obtain ⟨h, rfl⟩ := (mem_one_iff (𝓞 F)⁰).mp (cuspBaseUnit_le_one he0 one_ne_zero ac hx)
        exact ⟨⟨h, hx⟩, rfl⟩⟩
  let eqvC : ((𝓞 F ⧸ H) × H) ≃ 𝓞 F :=
    Equiv.ofBijective (fun q ↦ q.1.out + q.2.1)
      ⟨fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq ↦ by
        have ht : t₁ = t₂ := by
          rw [← Quotient.out_eq t₁, ← Quotient.out_eq t₂]
          change Submodule.Quotient.mk t₁.out = Submodule.Quotient.mk t₂.out
          rw [Submodule.Quotient.eq, show t₁.out - t₂.out = h₂.1 - h₁.1 by linear_combination heq]
          exact H.sub_mem h₂.2 h₁.2
        subst ht; exact Prod.ext rfl (Subtype.ext (add_left_cancel heq)),
       fun x ↦ ⟨⟨Submodule.Quotient.mk x, ⟨x - (Submodule.Quotient.mk x : 𝓞 F ⧸ H).out,
         (Submodule.Quotient.eq H).mp (Quotient.out_eq (Submodule.Quotient.mk x : 𝓞 F ⧸ H)).symm⟩⟩,
        add_sub_cancel _ _⟩⟩
  let eqvD : (cuspDualU1 he0 γ : Submodule (𝓞 F) F) ≃ (dual ℤ ℚ (Hu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    Equiv.ofBijective (fun y ↦ ⟨(e / c) * (y : F), by
      show (e / c) * (y : F) ∈ dual ℤ ℚ (Hu : FractionalIdeal (𝓞 F)⁰ F)
      rw [dual_cuspBaseUnit_eq_mul_cuspDualU1 he0 hc]
      exact mem_singleton_mul.mpr ⟨(y : F), y.2, rfl⟩⟩)
      ⟨fun _ _ heq ↦ Subtype.ext (mul_left_cancel₀ (div_ne_zero he0 hc) (congrArg Subtype.val heq)),
       fun ⟨η, hη⟩ ↦ by
        have hη' : η ∈ spanSingleton (𝓞 F)⁰ (e / c) * (cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F) :=
          (dual_cuspBaseUnit_eq_mul_cuspDualU1 he0 hc) ▸ hη
        obtain ⟨y, hy, rfl⟩ := mem_singleton_mul.mp hη'
        exact ⟨⟨y, hy⟩, rfl⟩⟩
  have hgauss_shift (u₀ : 𝓞 F) :
      ∑ t : 𝓞 F ⧸ H, Complex.exp (Real.pi * Complex.I *
        ∑ w, (realEmb w (e * ac * ((t.out + u₀ : 𝓞 F) : F) ^ 2) : ℂ)) = G₀ := by
    dsimp only [G₀]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Submodule.Quotient.mk u₀ : 𝓞 F ⧸ H))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hdiff : (t + Submodule.Quotient.mk u₀ : 𝓞 F ⧸ H).out - (t.out + u₀) ∈ H :=
      (Submodule.Quotient.eq H).mp (by
        rw [Submodule.Quotient.mk_add]
        exact (Quotient.out_eq (t + Submodule.Quotient.mk u₀)).trans
          (congrArg (· + Submodule.Quotient.mk u₀) (Quotient.out_eq t).symm))
    have := evenCusp_quad_phase_periodic he hγ hc (t.out + u₀) _ hdiff
    simpa only [Equiv.coe_addRight, add_sub_cancel] using this.symm
  have hθ₀_summ (τ : HilbertHalfSpace F) (t : 𝓞 F ⧸ H) :
      Summable (fun y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F) ↦
        Complex.exp (Real.pi * Complex.I * ∑ w,
          (realEmb w (e * ac * ((t.out + (cuspDualU1Rep he0 γ y).1 : 𝓞 F) : F) ^ 2) : ℂ)) *
        (M.ιO (evenCuspPhaseUnit M cl hγ 0 y : M.OGlob) * eF (evenCuspQuad e γ (y : F)) τ)) := by
    refine Summable.of_norm ?_
    have hδ (w : InfinitePlace F) : 0 < Real.pi * (realEmb w (e / Δ) * (τ w).im) :=
      mul_pos Real.pi_pos (mul_pos (by
        rw [map_div₀]
        exact div_pos (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w))
          (realEmb_det_pos_of_mem_GL2Plus hγ.1 w)) (τ w).im_pos)
    refine (summable_real_gaussian_lattice (cuspDualU1 he0 γ) hδ).congr fun y ↦ ?_
    symm; rw [norm_mul, norm_mul, norm_evenCuspPhaseUnit_eval, one_mul]
    have h1 (z : F) : ‖Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w z : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, ← Complex.ofReal_sum,
        show (Real.pi : ℂ) * Complex.I * ((∑ w, realEmb w z : ℝ) : ℂ) =
          ((Real.pi * ∑ w, realEmb w z : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
    rw [h1, one_mul, ← exp_pi_I_quad_eq_eF, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul,
      Complex.I_mul_re, Complex.im_sum, mul_neg, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.im_ofReal_mul, map_mul, map_pow, UpperHalfPlane.coe_im]; ring
  refine ⟨L₂, P_fn, hL₂_ne, hP_ne, hP_sq, ?_, ?_⟩
  · intro τ
    let pref := c₀ * (∏ w : InfinitePlace F, (-Complex.I * (realEmb w e : ℂ) * (ζ τ w : ℂ)) ^ (-(1 / 2 : ℂ)))
    have hsum_θ := summable_rmThetaTerm he.2.1 one_ne_zero (γ • τ) 0 (fun w ↦ (realEmb w (0 : F) : ℂ))
    have hcomp_θ : Summable (fun q : (𝓞 F ⧸ H) × H ↦
        rmThetaTerm (M.e cl) 1 (γ • τ) 0 (fun w ↦ (realEmb w (0 : F) : ℂ)) (eqvC q)) :=
      hsum_θ.comp_injective eqvC.injective
    rw [rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P.t cl) he odd_one hr 0 (γ • τ),
      rmShiftPhase_zero_zero, one_mul, rmThetaAb, rmClassicalTheta,
      show (M.r cl : F) * rmLevelU0 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) 0 = 0 by simp [rmLevelU0],
      show (M.r cl : F) * rmLevelU1 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) 0 = 0 by simp [rmLevelU1],
      ← eqvC.tsum_eq,
      hcomp_θ.tsum_prod' fun t ↦ hcomp_θ.comp_injective (Prod.mk_right_injective t),
      tsum_fintype]
    have hcos (t : 𝓞 F ⧸ H) :
        (∑' h : H, rmThetaTerm e 1 (γ • τ) 0 (fun w ↦ (realEmb w (0 : F) : ℂ)) (eqvC (t, h))) =
        pref * ∑' y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w,
            (realEmb w (e * ac * ((t.out + (cuspDualU1Rep he0 γ y).1 : 𝓞 F) : F) ^ 2) : ℂ)) *
          (M.ιO (evenCuspPhaseUnit M cl hγ 0 y : M.OGlob) * eF (evenCuspQuad e γ (y : F)) τ) := by
      have ht_eq (h : H) : rmThetaTerm e 1 (γ • τ) 0 (fun w ↦ (realEmb w (0 : F) : ℂ)) (eqvC (t, h)) =
          Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (t.out : F) ^ 2) : ℂ)) *
          Complex.exp (Real.pi * Complex.I * ∑ w,
            ((1 : ℝ) * realEmb w e : ℂ) * (realEmb w ((eqvH h : F) + (t.out : F)) : ℂ) ^ 2 * (ζ τ w : ℂ)) := by
        have hs := evenCusp_split_term M cl hγ hc 0 t.out h τ
        have hu0 : rmLevelU0 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) 0 = 0 := by simp [rmLevelU0]
        have hu1 : rmLevelU1 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) 0 = 0 := by simp [rmLevelU1]
        dsimp only at hs
        rw [show eqvC (t, h) = t.out + h.1 from rfl, show (eqvH h : F) = (h.1 : F) from rfl]
        simp only [evenCuspShiftY_zero, hu0, hu1, mul_zero, map_zero, Complex.ofReal_zero, add_zero,
          Complex.ofReal_one, one_mul] at hs ⊢
        exact hs
      rw [tsum_congr ht_eq, tsum_mul_left]
      have hp := fractionalIdeal_gaussian_poisson Hu he.2.1 (n := 1) one_ne_zero (ζ τ) (t.out : F)
      rw [← eqvH.tsum_eq] at hp
      simp only [Nat.cast_one, one_mul, Complex.ofReal_one] at hp ⊢
      rw [hp, mul_left_comm, ← tsum_mul_left, ← eqvD.tsum_eq]
      congr 1; refine tsum_congr fun y ↦ ?_
      have hd := evenCusp_dual_exp M cl hγ hc 0 y t.out τ
      rw [evenCuspPhaseUnit_eval, rmShiftPhase_zero_zero, one_mul,
        show (eqvD y : F) = (e / c) * (y : F) from rfl]
      dsimp only at hd
      have hu0 : rmLevelU0 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) 0 = 0 := by simp [rmLevelU0]
      have hu1 : rmLevelU1 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) 0 = 0 := by simp [rmLevelU1]
      simp only [evenCuspShiftY_zero, hu0, hu1, mul_zero, add_zero, sub_zero] at hd ⊢
      exact hd
    rw [Finset.sum_congr rfl fun t _ ↦ hcos t, ← Finset.mul_sum,
      ← Summable.tsum_finsetSum fun t _ ↦ hθ₀_summ τ t]
    dsimp only [P_fn, evenCuspTheta0Fn]
    rw [mul_assoc pref G₀]; congr 1; rw [← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    rw [← Finset.sum_mul, hgauss_shift]
  · intro s w₀ τ
    let a_s := (r : F) * rmLevelU0 (P.t cl) e N s
    let b_s := (r : F) * rmLevelU1 (P.t cl) e N s
    let y_s := evenCuspShiftY M cl γ s
    let pref := c₀ * (∏ w : InfinitePlace F, (-Complex.I * (realEmb w e : ℂ) * (ζ τ w : ℂ)) ^ (-(1 / 2 : ℂ)))
    have hd_summ (t : 𝓞 F ⧸ H) :
        Summable (fun y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F) ↦
          Complex.exp (Real.pi * Complex.I * ∑ w,
            (realEmb w (e * ac * ((t.out + (cuspDualU1Rep he0 γ y).1 : 𝓞 F) : F) ^ 2) : ℂ)) *
          (M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob) *
            (realEmb w₀ (((r : F) * e / Δ) * ((y : F) - y_s)) : ℂ) *
            eF (evenCuspQuad e γ ((y : F) - y_s)) τ)) := by
      refine Summable.of_norm ?_
      have hα_im (w : InfinitePlace F) : 0 < ((realEmb w (e / Δ) : ℂ) * (τ w : ℂ)).im := by
        rw [Complex.im_ofReal_mul, map_div₀]
        exact mul_pos (div_pos (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w))
          (realEmb_det_pos_of_mem_GL2Plus hγ.1 w)) (τ w).im_pos
      have hbase := (summable_hermite1_shift_norm (cuspDualU1 he0 γ) hα_im
        (fun w ↦ -realEmb w y_s) (fun _ ↦ 0) w₀).mul_left ‖(realEmb w₀ ((r : F) * e / Δ) : ℂ)‖
      refine hbase.congr fun y ↦ ?_
      have h1 (z : F) : ‖Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w z : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, ← Complex.ofReal_sum,
          show (Real.pi : ℂ) * Complex.I * ((∑ w, realEmb w z : ℝ) : ℂ) =
            ((Real.pi * ∑ w, realEmb w z : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
      symm; rw [norm_mul, h1, one_mul, norm_mul, norm_mul, norm_evenCuspPhaseUnit_eval, one_mul,
        ← exp_pi_I_quad_eq_eF, map_mul, Complex.ofReal_mul, norm_mul, mul_assoc]
      congr 1; rw [norm_mul]; congr 1
      · rw [map_sub, sub_eq_add_neg]
      · refine congrArg (fun x ↦ ‖Complex.exp (Real.pi * Complex.I * x)‖)
          (Finset.sum_congr rfl fun w _ ↦ ?_)
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, map_mul, map_pow,
          sub_eq_add_neg, map_add, map_neg, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_add, Complex.ofReal_neg]; ring
    have hsum_L := summable_rmThetaAbDeriv_term he.2.1 one_ne_zero a_s b_s w₀ (γ • τ)
    have hcomp_L : Summable (fun q : (𝓞 F ⧸ H) × H ↦
        (realEmb w₀ ((eqvC q : F) + a_s) : ℂ) *
          rmThetaTerm (M.e cl) 1 (γ • τ) a_s (fun w ↦ (realEmb w b_s : ℂ)) (eqvC q)) :=
      hsum_L.comp_injective eqvC.injective
    dsimp only [rmThetaAbDeriv]
    rw [← eqvC.tsum_eq]
    change rmShiftPhase (P.t cl) e 1 r 0 s * ((r : ℂ) * (realEmb w₀ e : ℂ)) *
        (∑' q : (𝓞 F ⧸ H) × H, (realEmb w₀ ((eqvC q : F) + a_s) : ℂ) *
          rmThetaTerm (M.e cl) 1 (γ • τ) a_s (fun w ↦ (realEmb w b_s : ℂ)) (eqvC q)) = _
    rw [hcomp_L.tsum_prod' fun t ↦ hcomp_L.comp_injective (Prod.mk_right_injective t),
      tsum_fintype, Finset.mul_sum]
    have hcos (t : 𝓞 F ⧸ H) :
        rmShiftPhase (P.t cl) e 1 r 0 s * ((r : ℂ) * (realEmb w₀ e : ℂ)) *
          (∑' h : H, (realEmb w₀ ((eqvC (t, h) : F) + a_s) : ℂ) *
            rmThetaTerm e 1 (γ • τ) a_s (fun w ↦ (realEmb w b_s : ℂ)) (eqvC (t, h))) =
        pref * (-UpperHalfPlane.denom (toGLReal w₀ γ) (τ w₀)) *
          ∑' y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F),
            Complex.exp (Real.pi * Complex.I * ∑ w,
              (realEmb w (e * ac * ((t.out + (cuspDualU1Rep he0 γ y).1 : 𝓞 F) : F) ^ 2) : ℂ)) *
            (M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob) *
              (realEmb w₀ (((r : F) * e / Δ) * ((y : F) - y_s)) : ℂ) *
              eF (evenCuspQuad e γ ((y : F) - y_s)) τ) := by
      let ph_t := Complex.exp (Real.pi * Complex.I * ∑ w,
        (realEmb w (e * ac * ((t.out : F) + a_s) ^ 2 + 2 * e * ((t.out : F) + a_s) * b_s) : ℂ))
      have ht_eq (h : H) : (realEmb w₀ ((eqvC (t, h) : F) + a_s) : ℂ) *
          rmThetaTerm e 1 (γ • τ) a_s (fun w ↦ (realEmb w b_s : ℂ)) (eqvC (t, h)) =
          ph_t * ((realEmb w₀ ((eqvH h : F) + ((t.out : F) + a_s)) : ℂ) *
            Complex.exp (Real.pi * Complex.I * ∑ w,
              ((realEmb w e : ℂ) * (realEmb w ((eqvH h : F) + ((t.out : F) + a_s)) : ℂ) ^ 2 * (ζ τ w : ℂ) +
                2 * (realEmb w (eqvH h : F) : ℂ) * (realEmb w ((e / c) * y_s) : ℂ)))) := by
        have hs := evenCusp_split_term M cl hγ hc s t.out h τ
        have hx : (eqvC (t, h) : F) + a_s = (eqvH h : F) + ((t.out : F) + a_s) := by
          change ((t.out + h.1 : 𝓞 F) : F) + a_s = (h.1 : F) + ((t.out : F) + a_s); push_cast; ring
        rw [hx, show eqvC (t, h) = t.out + h.1 from rfl, hs, show (eqvH h : F) = (h.1 : F) from rfl]
        exact mul_left_comm _ _ _
      rw [tsum_congr ht_eq, tsum_mul_left]
      have hp := fractionalIdeal_hermite1_poisson_shift Hu he.2.1 (ζ τ) ((t.out : F) + a_s) ((e / c) * y_s) w₀
      rw [← eqvH.tsum_eq] at hp
      rw [hp, ← eqvD.tsum_eq]
      let c_L := rmShiftPhase (P.t cl) e 1 r 0 s * ph_t *
        ((r : ℂ) * (realEmb w₀ e : ℂ) * ((realEmb w₀ e : ℂ) * (ζ τ w₀ : ℂ))⁻¹)
      let S_R : ℂ := ∑' y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F),
        (realEmb w₀ ((eqvD y : F) - (e / c) * y_s) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w ((eqvD y : F) - (e / c) * y_s) : ℂ) ^ 2 / (realEmb w e : ℂ) * (-1 / (ζ τ w : ℂ)) +
              2 * (realEmb w ((eqvD y : F) - (e / c) * y_s) : ℂ) * (realEmb w ((t.out : F) + a_s) : ℂ)))
      change rmShiftPhase (P.t cl) e 1 r 0 s * ((r : ℂ) * (realEmb w₀ e : ℂ)) *
          (ph_t * (pref * ((realEmb w₀ e : ℂ) * (ζ τ w₀ : ℂ))⁻¹ * S_R)) = _
      rw [show rmShiftPhase (P.t cl) e 1 r 0 s * ((r : ℂ) * (realEmb w₀ e : ℂ)) *
            (ph_t * (pref * ((realEmb w₀ e : ℂ) * (ζ τ w₀ : ℂ))⁻¹ * S_R)) = pref * (c_L * S_R) by
          dsimp only [c_L]; ring,
        mul_assoc pref]
      congr 1; dsimp only [S_R, c_L]; rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      have hd := evenCusp_dual_exp M cl hγ hc s y t.out τ
      have hlin : (r : ℂ) * (realEmb w₀ e : ℂ) * ((realEmb w₀ e : ℂ) * (ζ τ w₀ : ℂ))⁻¹ *
          (realEmb w₀ ((eqvD y : F) - (e / c) * y_s) : ℂ) =
          -UpperHalfPlane.denom (toGLReal w₀ γ) (τ w₀) *
            (realEmb w₀ (((r : F) * e / Δ) * ((y : F) - y_s)) : ℂ) := by
        have hew : (realEmb w₀ e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w₀)).mp he0)
        have hcw : (realEmb w₀ c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w₀)).mp hc)
        have hΔw : (realEmb w₀ Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w₀)).mp hΔ0)
        have hi : (ζ τ w₀ : ℂ)⁻¹ =
            -(realEmb w₀ c : ℂ) * UpperHalfPlane.denom (toGLReal w₀ γ) (τ w₀) / (realEmb w₀ Δ : ℂ) := by
          have := hinv_ζ τ w₀; rw [neg_div, one_div] at this; linear_combination -this
        have heqvD : (eqvD y : F) - (e / c) * y_s = (e / c) * ((y : F) - y_s) := by
          change (e / c) * (y : F) - (e / c) * y_s = _; ring
        rw [mul_inv, hi, heqvD]
        simp only [map_mul, map_div₀, map_natCast, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_natCast]
        field_simp [hew, hcw, hΔw]
      rw [evenCuspPhaseUnit_eval]
      have hd' : ph_t * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w ((eqvD y : F) - (e / c) * y_s) : ℂ) ^ 2 / (realEmb w e : ℂ) * (-1 / (ζ τ w : ℂ)) +
            2 * (realEmb w ((eqvD y : F) - (e / c) * y_s) : ℂ) * (realEmb w ((t.out : F) + a_s) : ℂ))) =
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (e * ac * ((t.out + (cuspDualU1Rep he0 γ y).1 : 𝓞 F) : F) ^ 2) : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (evenCuspPhaseArg e γ a_s b_s
              ((cuspDualU1Rep he0 γ y).1 : F) (cuspDualU1Rep he0 γ y).2) : ℂ)) *
            eF (evenCuspQuad e γ ((y : F) - y_s)) τ) := hd
      linear_combination
        rmShiftPhase (P.t cl) e 1 r 0 s *
          ((r : ℂ) * (realEmb w₀ e : ℂ) * ((realEmb w₀ e : ℂ) * (ζ τ w₀ : ℂ))⁻¹ *
            (realEmb w₀ ((eqvD y : F) - (e / c) * y_s) : ℂ)) * hd' +
        rmShiftPhase (P.t cl) e 1 r 0 s *
          (Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * ((t.out + (cuspDualU1Rep he0 γ y).1 : 𝓞 F) : F) ^ 2) : ℂ)) *
            (Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (evenCuspPhaseArg e γ a_s b_s
              ((cuspDualU1Rep he0 γ y).1 : F) (cuspDualU1Rep he0 γ y).2) : ℂ)) *
              eF (evenCuspQuad e γ ((y : F) - y_s)) τ)) * hlin
    rw [Finset.sum_congr rfl fun t _ ↦ hcos t, ← Finset.mul_sum,
      ← Summable.tsum_finsetSum fun t _ ↦ hd_summ t]
    dsimp only [P_fn, evenCuspDerivFn]
    rw [mul_assoc pref G₀, mul_left_comm G₀, ← mul_assoc pref]; congr 1; rw [← tsum_mul_left]; refine tsum_congr fun y ↦ ?_
    rw [← Finset.sum_mul, hgauss_shift]

end SinglePoissonFormulas

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
