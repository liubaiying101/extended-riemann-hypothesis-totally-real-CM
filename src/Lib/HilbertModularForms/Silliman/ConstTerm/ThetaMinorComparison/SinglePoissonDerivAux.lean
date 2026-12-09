module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonGauss
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspParity
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Single-Poisson Helpers and `c = 0` Case

Provides the `γ 1 0 = 0` case and the algebraic `γ 1 0 ≠ 0` exponent-splitting lemmas for
`exists_evenCusp_pref_and_poisson`.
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

section SinglePoissonDerivAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `c = 0` case of the unified single-Poisson identity. -/
theorem exists_evenCusp_pref_and_poisson_c0 (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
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
  let e := M.e cl; let he := M.he cl; let r := M.r cl; let hr := M.hr cl; let N := r * r * 1
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ : F := (γ.det : F)
  have hΔ0 : Δ ≠ 0 := γ.det.ne_zero
  have hΔ_eq : a * d - b * c = Δ := by
    dsimp only [a, b, c, d, Δ]; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hdetN_ne : detNormFactor 1 γ ≠ 0 := by
    rw [detNormFactor, Complex.ofReal_ne_zero]
    have hn : (Algebra.norm ℚ Δ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hΔ0
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hn) _).ne'
  have hc' : c = 0 := hc
  have had : a * d = Δ := by rw [← hΔ_eq, hc', mul_zero, sub_zero]
  have ha0 : a ≠ 0 := fun h ↦ hΔ0 (by rw [← had, h, zero_mul])
  have hd0 : d ≠ 0 := fun h ↦ hΔ0 (by rw [← had, h, mul_zero])
  have hU1' : (cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F) = spanSingleton (𝓞 F)⁰ a := by
    change spanSingleton (𝓞 F)⁰ a ⊔ spanSingleton (𝓞 F)⁰ c * _ = spanSingleton (𝓞 F)⁰ a
    rw [hc', map_zero, zero_mul, sup_eq_left.mpr (FractionalIdeal.zero_le _)]
  let eqv : 𝓞 F ≃ (cuspDualU1 he0 γ : Submodule (𝓞 F) F) :=
    Equiv.ofBijective (fun x ↦ ⟨-(x : F) * a, by
      show -(x : F) * a ∈ (cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F)
      rw [hU1', mem_spanSingleton]; exact ⟨-x, by simp [Algebra.smul_def]⟩⟩)
      ⟨fun x₁ x₂ h ↦ by
        have hv : -(x₁ : F) * a = -(x₂ : F) * a := congrArg Subtype.val h
        exact IsFractionRing.injective (𝓞 F) F (neg_inj.mp (mul_right_cancel₀ ha0 hv)),
       fun ⟨y, hy⟩ ↦ by
        have hy' : y ∈ spanSingleton (𝓞 F)⁰ a := hU1' ▸ hy
        rw [mem_spanSingleton] at hy'; obtain ⟨u, rfl⟩ := hy'
        exact ⟨-u, Subtype.ext (by simp [Algebra.smul_def])⟩⟩
  have hsm (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
      ((γ • τ) w : ℂ) = (realEmb w (a / d) : ℂ) * (τ w : ℂ) + (realEmb w (b / d) : ℂ) := by
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ.1 w)]
    have hdw : (realEmb w d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd0)
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
      show (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from hc, map_zero, Complex.ofReal_zero,
      zero_mul, zero_add, map_div₀, Complex.ofReal_div]
    change ((realEmb w a : ℂ) * (τ w : ℂ) + (realEmb w b : ℂ)) / (realEmb w d : ℂ) = _
    field_simp [hdw]
  have hterm_c0 (s : RMLevelIndex (P.t cl) e N) (x : 𝓞 F) (τ : HilbertHalfSpace F) :
      rmShiftPhase (P.t cl) e 1 r 0 s *
        rmThetaTerm e 1 (γ • τ) ((r : F) * rmLevelU0 (P.t cl) e N s)
          (fun w ↦ (realEmb w ((r : F) * rmLevelU1 (P.t cl) e N s) : ℂ)) x =
      M.ιO (evenCuspPhaseUnit M cl hγ s (eqv x) : M.OGlob) *
        eF (evenCuspQuad e γ ((eqv x : F) - evenCuspShiftY M cl γ s)) τ := by
    let a_s := (r : F) * rmLevelU0 (P.t cl) e N s
    let b_s := (r : F) * rmLevelU1 (P.t cl) e N s
    let rep := cuspDualU1Rep he0 γ (eqv x)
    obtain ⟨hu₁, hrep_eq⟩ := cuspDualU1Rep_spec he0 γ (eqv x)
    have hu₀ : (rep.1 : F) = -(x : F) := by
      apply mul_right_cancel₀ ha0
      have : -(x : F) * a = (rep.1 : F) * a + rep.2 * c := hrep_eq
      rw [hc', mul_zero, add_zero] at this; exact this.symm
    have hy_diff : (eqv x : F) - evenCuspShiftY M cl γ s = -((x : F) + a_s) * a := by
      change -(x : F) * a - (a_s * a + b_s * c) = _; rw [hc']; ring
    have hphase_eq :
        Complex.exp (Real.pi * Complex.I * ∑ w,
          (realEmb w (e * (b / d) * ((x : F) + a_s) ^ 2 + 2 * e * ((x : F) + a_s) * b_s) : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ∑ w,
          (realEmb w (evenCuspPhaseArg e γ a_s b_s (rep.1 : F) rep.2) : ℂ)) := by
      have hdu : e * (rep.1 : F) * rep.2 ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        obtain ⟨d₁, hd₁, h1⟩ := mem_singleton_mul.mp hu₁
        rw [h1, show e * (rep.1 : F) * (e⁻¹ * d₁) = (rep.1 : F) * d₁ by field_simp [he0],
          ← Algebra.smul_def]
        exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem rep.1 hd₁
      have hF : evenCuspPhaseArg e γ a_s b_s (rep.1 : F) rep.2 =
          2 * (e * (rep.1 : F) * rep.2) +
            (e * (b / d) * ((x : F) + a_s) ^ 2 + 2 * e * ((x : F) + a_s) * b_s) := by
        dsimp only [evenCuspPhaseArg]
        change (e / Δ) * (((rep.1 : F) * a + rep.2 * c) - (a_s * a + b_s * c)) *
            (((rep.1 : F) * b + rep.2 * d) - (a_s * b + b_s * d)) +
          e * (rep.1 : F) * rep.2 + e * a_s * rep.2 - e * (rep.1 : F) * b_s + e * a_s * b_s = _
        rw [hc', hu₀, ← had]; field_simp [ha0, hd0]; ring
      rw [← one_mul (Complex.exp (Real.pi * Complex.I * ∑ w,
          (realEmb w (e * (b / d) * ((x : F) + a_s) ^ 2 + 2 * e * ((x : F) + a_s) * b_s) : ℂ))),
        ← exp_two_pi_I_trace_eq_one_of_mem_dual hdu, ← Complex.exp_add]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hF]; simp only [map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [evenCuspPhaseUnit_eval, mul_assoc, ← hphase_eq, ← exp_pi_I_quad_eq_eF, hy_diff]
    congr 1; rw [rmThetaTerm, ← Complex.exp_add]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hsm τ w]
    have hq : (e / Δ) * (-((x : F) + a_s) * a) ^ 2 = e * ((x : F) + a_s) ^ 2 * (a / d) := by
      rw [← had]; field_simp [ha0, hd0]
    rw [hq]
    simp only [a_s, b_s, Nat.cast_one, Complex.ofReal_one, one_mul, map_add, map_mul, map_pow,
      map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  let L₂ : ℂ := detNormFactor 1 γ * ∏ w : InfinitePlace F, (realEmb w d : ℂ)⁻¹
  have hL₂ : L₂ ≠ 0 := mul_ne_zero hdetN_ne (Finset.prod_ne_zero_iff.mpr fun w _ ↦
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd0)))
  refine ⟨L₂, fun _ ↦ 1, hL₂, fun _ ↦ one_ne_zero, ?_, ?_, ?_⟩
  · intro τ; simp [L₂, automorphyFactor, toGLReal, UpperHalfPlane.denom,
      show (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from hc, d]
  · intro τ
    rw [one_mul, rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P.t cl) he odd_one hr 0 (γ • τ),
      rmThetaAb, rmClassicalTheta, ← tsum_mul_left, evenCuspTheta0Fn, ← eqv.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    simpa [evenCuspShiftY_zero] using hterm_c0 0 x τ
  · intro s w₀ τ
    rw [one_mul, evenCuspDerivFn, ← eqv.tsum_eq, ← tsum_mul_left, rmThetaAbDeriv, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    have hden : UpperHalfPlane.denom (toGLReal w₀ γ) (τ w₀) = (realEmb w₀ d : ℂ) := by
      simp [toGLReal, UpperHalfPlane.denom, show (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from hc, d]
    have hlin : (r : ℂ) * (realEmb w₀ e : ℂ) *
        (realEmb w₀ ((x : F) + (r : F) * rmLevelU0 (P.t cl) e N s) : ℂ) =
        -(realEmb w₀ d : ℂ) *
          (realEmb w₀ (((r : F) * e / Δ) * ((eqv x : F) - evenCuspShiftY M cl γ s)) : ℂ) := by
      have hF : (r : F) * e * ((x : F) + (r : F) * rmLevelU0 (P.t cl) e N s) =
          -(d * (((r : F) * e / Δ) * ((eqv x : F) - evenCuspShiftY M cl γ s))) := by
        change _ = -(d * (((r : F) * e / Δ) * (-(x : F) * a - (_ * a + _ * c))))
        rw [hc', ← had]; field_simp [ha0, hd0]; ring
      have := congrArg (fun z : F ↦ (realEmb w₀ z : ℂ)) hF
      simpa only [map_mul, map_neg, map_natCast, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_natCast, neg_mul] using this
    rw [hden]; have ht := hterm_c0 s x τ
    linear_combination
      (realEmb w₀ ((x : F) + (r : F) * rmLevelU0 (P.t cl) e N s) : ℂ) *
        ((r : ℂ) * (realEmb w₀ e : ℂ)) * ht +
      M.ιO (evenCuspPhaseUnit M cl hγ s (eqv x) : M.OGlob) *
        eF (evenCuspQuad e γ ((eqv x : F) - evenCuspShiftY M cl γ s)) τ * hlin

/-- Reciprocal identity `-1 / ζ(τ)_w = c_w * denom(γ, τ_w) / Δ_w` for `c ≠ 0`. -/
lemma evenCusp_inv_zeta {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    -1 / (cuspInvZeta hγ hc τ w : ℂ) =
      (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) / (realEmb w (γ.det : F) : ℂ) := by
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let ac := a / c; let Δ : F := (γ.det : F)
  have hΔ0 : Δ ≠ 0 := γ.det.ne_zero
  have hΔ_eq : a * d - b * c = Δ := by
    dsimp only [a, b, c, d, Δ]; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  let ζ (τ : HilbertHalfSpace F) : HilbertHalfSpace F := cuspInvZeta hγ hc τ
  have h1 := (smul_eq_div_add_cuspInvZeta hγ hc τ w).1
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ w)] at h1
  have hden := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
  have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)
  have hΔw : (realEmb w Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hΔ0)
  have hΔc : (realEmb w a : ℂ) * (realEmb w d : ℂ) - (realEmb w b : ℂ) * (realEmb w c : ℂ) =
      (realEmb w Δ : ℂ) := by exact_mod_cast (by simpa [map_sub, map_mul] using congrArg (realEmb w) hΔ_eq)
  have hζ_val : (ζ τ w : ℂ) =
      -(realEmb w Δ : ℂ) / ((realEmb w c : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
    have hsub : (ζ τ w : ℂ) = UpperHalfPlane.num (toGLReal w γ) (τ w) /
        UpperHalfPlane.denom (toGLReal w γ) (τ w) - (realEmb w ac : ℂ) := by
      dsimp only [ζ, ac, a, c]; linear_combination -h1
    rw [hsub]; simp only [ac, map_div₀, Complex.ofReal_div]
    field_simp [hden, hcw]
    have hnum_e : UpperHalfPlane.num (toGLReal w γ) (τ w) =
        (realEmb w a : ℂ) * (τ w : ℂ) + (realEmb w b : ℂ) := rfl
    have hden_e : UpperHalfPlane.denom (toGLReal w γ) (τ w) =
        (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) := rfl
    rw [hnum_e, hden_e]; linear_combination -hΔc
  dsimp only [ζ, c, Δ] at hζ_val hcw hΔw ⊢
  rw [hζ_val]; field_simp [hden, hcw, hΔw]

/-- Dual-side exponential identity after Poisson summation for `c ≠ 0`. -/
lemma evenCusp_dual_exp (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (y : (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F))
    (t₀ : 𝓞 F) (τ : HilbertHalfSpace F) :
    let e := M.e cl; let r := M.r cl; let N := r * r * 1
    let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let a_s := (r : F) * rmLevelU0 (P.t cl) e N s
    let b_s := (r : F) * rmLevelU1 (P.t cl) e N s
    let y_s := evenCuspShiftY M cl γ s
    let rep := cuspDualU1Rep (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ y
    Complex.exp (Real.pi * Complex.I * ∑ w,
        (realEmb w (e * (a / c) * ((t₀ : F) + a_s) ^ 2 + 2 * e * ((t₀ : F) + a_s) * b_s) : ℂ)) *
      Complex.exp (Real.pi * Complex.I * ∑ w,
        ((realEmb w ((e / c) * (y : F) - (e / c) * y_s) : ℂ) ^ 2 / (realEmb w e : ℂ) *
            (-1 / (cuspInvZeta hγ.1 hc τ w : ℂ)) +
          2 * (realEmb w ((e / c) * (y : F) - (e / c) * y_s) : ℂ) * (realEmb w ((t₀ : F) + a_s) : ℂ))) =
    Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (e * (a / c) * ((t₀ + rep.1 : 𝓞 F) : F) ^ 2) : ℂ)) *
      (Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (evenCuspPhaseArg e γ a_s b_s (rep.1 : F) rep.2) : ℂ)) *
        eF (evenCuspQuad e γ ((y : F) - y_s)) τ) := by
  intro e r N a c a_s b_s y_s rep
  let he0 : e ≠ 0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1; let ac := a / c; let Δ : F := (γ.det : F)
  have hΔ0 : Δ ≠ 0 := γ.det.ne_zero
  have hinv_ζ := evenCusp_inv_zeta hγ.1 hc
  obtain ⟨hu₁, hy_eq⟩ := cuspDualU1Rep_spec he0 γ y
  have hdu : e * rep.2 * (t₀ : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨d₁, hd₁, h1⟩ := mem_singleton_mul.mp hu₁
    rw [h1, mul_inv_cancel_left₀ he0, mul_comm, ← Algebra.smul_def]
    exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem t₀ hd₁
  rw [← exp_pi_I_quad_eq_eF, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  conv_rhs => rw [← one_mul (Complex.exp _), ← exp_two_pi_I_trace_eq_one_of_mem_dual hdu]
  rw [← Complex.exp_add]; congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hinv_ζ τ w]
  have hew : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
  have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)
  have hΔw : (realEmb w Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hΔ0)
  have hph := evenCuspPhaseArg_eq_poisson e γ hc a_s b_s (rep.1 : F) rep.2 (t₀ : F)
  have hden_eq : UpperHalfPlane.denom (toGLReal w γ) (τ w) =
      (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) := rfl
  have heqvD : (e / c) * (y : F) - (e / c) * y_s = (e / c) * ((y : F) - y_s) := by ring
  rw [hden_eq, heqvD]
  have halg : (realEmb w ((e / c) * ((y : F) - y_s)) : ℂ) ^ 2 / (realEmb w e : ℂ) *
      ((realEmb w c : ℂ) * ((realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ)) / (realEmb w Δ : ℂ)) =
      (realEmb w ((e / Δ) * ((y : F) - y_s) ^ 2) : ℂ) * (τ w : ℂ) +
        (realEmb w ((e * d / (c * Δ)) * ((y : F) - y_s) ^ 2) : ℂ) := by
    simp only [map_mul, map_div₀, map_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [hew, hcw, hΔw]
  rw [halg]
  have hys : y_s = a_s * a + b_s * c := rfl
  have hph' : (realEmb w (e * ac * ((t₀ : F) + a_s) ^ 2 + 2 * e * ((t₀ : F) + a_s) * b_s) : ℂ) +
      ((realEmb w ((e * d / (c * Δ)) * ((y : F) - y_s) ^ 2) : ℂ) +
        2 * (realEmb w ((e / c) * ((y : F) - y_s)) : ℂ) * (realEmb w ((t₀ : F) + a_s) : ℂ)) =
      2 * (realEmb w (e * rep.2 * (t₀ : F)) : ℂ) +
        (realEmb w (e * ac * ((t₀ + rep.1 : 𝓞 F) : F) ^ 2) : ℂ) +
        (realEmb w (evenCuspPhaseArg e γ a_s b_s (rep.1 : F) rep.2) : ℂ) := by
    have hF : (e * ac * ((t₀ : F) + a_s) ^ 2 + 2 * e * ((t₀ : F) + a_s) * b_s) +
        ((e * d / (c * Δ)) * ((y : F) - y_s) ^ 2 +
          2 * ((e / c) * ((y : F) - y_s)) * ((t₀ : F) + a_s)) =
        2 * (e * rep.2 * (t₀ : F)) +
          e * ac * ((t₀ + rep.1 : 𝓞 F) : F) ^ 2 +
          evenCuspPhaseArg e γ a_s b_s (rep.1 : F) rep.2 := by
      rw [show ((t₀ + rep.1 : 𝓞 F) : F) = (t₀ : F) + (rep.1 : F) by push_cast; rfl, hy_eq, hys]
      dsimp only [ac] at hph ⊢; linear_combination hph
    simpa only [map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using congrArg (fun z : F ↦ (realEmb w z : ℂ)) hF
  dsimp only [ac, Δ] at hph' ⊢
  linear_combination Real.pi * Complex.I * hph'

/-- Primal-side theta-term splitting along a coset `t₀ + h` for `c ≠ 0`. -/
lemma evenCusp_split_term (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (t₀ : 𝓞 F)
    (h : evenCuspBaseIdeal (ne_zero_of_isTotallyPositive (M.he cl).2.1)
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0))
    (τ : HilbertHalfSpace F) :
    let e := M.e cl; let r := M.r cl; let N := r * r * 1
    let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let a_s := (r : F) * rmLevelU0 (P.t cl) e N s
    let b_s := (r : F) * rmLevelU1 (P.t cl) e N s
    let y_s := evenCuspShiftY M cl γ s
    rmThetaTerm e 1 (γ • τ) a_s (fun w ↦ (realEmb w b_s : ℂ)) (t₀ + h.1) =
    Complex.exp (Real.pi * Complex.I * ∑ w,
        (realEmb w (e * (a / c) * ((t₀ : F) + a_s) ^ 2 + 2 * e * ((t₀ : F) + a_s) * b_s) : ℂ)) *
      Complex.exp (Real.pi * Complex.I * ∑ w,
        ((realEmb w e : ℂ) * (realEmb w ((h.1 : F) + ((t₀ : F) + a_s)) : ℂ) ^ 2 *
            (cuspInvZeta hγ.1 hc τ w : ℂ) +
          2 * (realEmb w (h.1 : F) : ℂ) * (realEmb w ((e / c) * y_s) : ℂ))) := by
  intro e r N a c a_s b_s y_s
  let he := M.he cl; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1; let ac := a / c
  have hh_dual : e * ac * (h.1 : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have := cuspBaseUnit_mul_ac_le_dual he0 (n := 1) one_ne_zero ac
      (mem_singleton_mul.mpr ⟨(h.1 : F), h.2, rfl⟩)
    rwa [Nat.cast_one, one_mul] at this
  have hhalf := evenCusp_quad_mem_two_dual he hγ hc h.1 hh_dual
  have hth : e * ac * (t₀ : F) * (h.1 : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show e * ac * (t₀ : F) * (h.1 : F) = (t₀ : F) * (e * ac * (h.1 : F)) by ring, ← Algebra.smul_def]
    exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem t₀ hh_dual
  have h1 := exp_two_pi_I_trace_eq_one_of_mem_dual
    ((dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hhalf hth)
  rw [rmThetaTerm, ← Complex.exp_add]
  conv_rhs => rw [← one_mul (Complex.exp _), ← h1]
  rw [← Complex.exp_add]; congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [(smul_eq_div_add_cuspInvZeta hγ.1 hc τ w).1]
  have hF : e * (((t₀ + h.1 : 𝓞 F) : F) + a_s) ^ 2 * ac +
      2 * e * (((t₀ + h.1 : 𝓞 F) : F) + a_s) * b_s =
      2 * ((2 : F)⁻¹ * (e * ac * (h.1 : F) ^ 2) + e * ac * (t₀ : F) * (h.1 : F)) +
        (e * ac * ((t₀ : F) + a_s) ^ 2 + 2 * e * ((t₀ : F) + a_s) * b_s) +
        2 * (h.1 : F) * ((e / c) * y_s) := by
    rw [show ((t₀ + h.1 : 𝓞 F) : F) = (t₀ : F) + (h.1 : F) by push_cast; rfl,
      show y_s = a_s * a + b_s * c from rfl]
    dsimp only [ac, c]; field_simp [hc]; ring
  have hFC := congrArg (fun z : F ↦ (realEmb w z : ℂ)) hF
  have hadd_x : ((t₀ + h.1 : 𝓞 F) : F) = (t₀ : F) + (h.1 : F) := by push_cast; rfl
  simp only [Nat.cast_one, Complex.ofReal_one, one_mul, hadd_x, map_add, map_mul, map_pow,
    map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at hFC ⊢
  dsimp only [e, a, c, ac] at hFC ⊢
  linear_combination Real.pi * Complex.I * hFC

end SinglePoissonDerivAux

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
