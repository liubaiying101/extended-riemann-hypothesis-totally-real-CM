module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepB
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Step C Poisson Identity Along Vertical Rays (`ThetaWitnessEq`)

Exports:
1. `hN_gap_extEvenLevel`: `(card (InfinitePlace F) : ℝ) / N₂^2 < 1/2 * (1 - 1/N₂)^2`.
2. `step_c_poisson_identity`: constructs `M_c > 0`, `c_γ ≠ 0`, `K_pre ≠ 0`, and the dual coset sum
   `C_ξ` independent of `t`, proving the exact vertical-ray Poisson identity for any weights
   `t : InfinitePlace F → ℝ` with `∀ w, 1/2 < t w ∧ t w < 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section WitnessEq

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma card_infinitePlace_eq_finrank_w :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hc0 : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
  have hr : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.nrRealPlaces]
    exact Fintype.card_of_subtype _ fun w ↦ by simp [IsTotallyReal.isReal w]
  omega

/-- The gap condition `(g : ℝ) / N₂^2 < 1/2 * (1 - 1/N₂)^2` holds unconditionally for `N₂ = extEvenLevel F 𝔫`. -/
theorem hN_gap_extEvenLevel (_ : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) :
    let N₂ : ℕ := extEvenLevel F 𝔫
    (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 < 1 / 2 * (1 - 1 / (N₂ : ℝ)) ^ 2 := by
  intro N₂
  have hd1 : 1 ≤ (NumberField.discr F).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hn1 : 1 ≤ Ideal.absNorm 𝔫.1 :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
  have h2g : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_two_pow
  have hlt : Module.finrank ℚ F < 2 ^ Module.finrank ℚ F := Nat.lt_two_pow_self
  have hdn1 : 1 ≤ (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1 := Nat.mul_pos hd1 hn1
  have hN2_ge : 64 ≤ N₂ := by
    have h64 : 64 ≤ 64 * (2 ^ Module.finrank ℚ F * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1)) :=
      Nat.le_mul_of_pos_right 64 (Nat.mul_pos h2g hdn1)
    simpa only [N₂, extEvenLevel, mul_assoc] using h64
  have hN2_g : 64 * Module.finrank ℚ F ≤ N₂ := by
    have h1 : 64 * Module.finrank ℚ F ≤ 64 * 2 ^ Module.finrank ℚ F :=
      Nat.mul_le_mul_left 64 hlt.le
    have h2 : 64 * 2 ^ Module.finrank ℚ F ≤
        (64 * 2 ^ Module.finrank ℚ F) * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1) :=
      Nat.le_mul_of_pos_right _ hdn1
    exact h1.trans (h2.trans_eq (by dsimp only [N₂, extEvenLevel]; ring))
  rw [card_infinitePlace_eq_finrank_w]
  have hg1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hN64 : (64 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN2_ge
  have hNg : (64 : ℝ) * (Module.finrank ℚ F : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN2_g
  have h1 : (Module.finrank ℚ F : ℝ) / (N₂ : ℝ) ^ 2 ≤ 1 / 4096 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (4096 : ℝ) * (Module.finrank ℚ F : ℝ) ^ 2 ≤ (N₂ : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h2 : (1 : ℝ) - 1 / (N₂ : ℝ) ≥ 63 / 64 := by
    have : 1 / (N₂ : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hN64
    linarith
  have h3 : (63 / 64 : ℝ) ^ 2 ≤ (1 - 1 / (N₂ : ℝ)) ^ 2 := by nlinarith
  linarith

/-- Step C Poisson identity along arbitrary positive vertical rays `τ_{t, y}`. -/
theorem step_c_poisson_identity (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    let ep := ep_fn P 𝔫 cl
    let N₂ : ℕ := extEvenLevel F 𝔫
    let a : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
    let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
    let u : F := (γ.det : F)
    let A₁ : InfinitePlace F → ℝ := fun w ↦ (realEmb w c / (4 * realEmb w ep.e)) ^ 2 / realEmb w u
    let φ₁ : InfinitePlace F → ℝ := fun w ↦
      (realEmb w c * realEmb w d) / (4 * realEmb w ep.e * realEmb w u)
    ∃ (M_c : ℕ) (_ : 0 < M_c) (_ : Fintype (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}))
      (K_pre c_γ : ℂ)
      (C_ξ : ((FractionalIdeal.dual ℤ ℚ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F)) :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) → ℂ),
      K_pre ≠ 0 ∧ c_γ ≠ 0 ∧ (∃ B : ℝ, ∀ ξ, ‖C_ξ ξ‖ ≤ B) ∧
      (4 * ep.e * (M_c : F) * (a / c) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (4 * ep.e * (M_c : F) * (N₂ : F)⁻¹ * (a / c) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (2 * ep.e * (M_c : F) ^ 2 * (a / c) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ ξ, C_ξ ξ = ∑ q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)},
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((4 : ℝ) * realEmb w ep.e : ℂ) *
              (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) ^ 2 * (realEmb w (a / c) : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) *
              (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ)))) ∧
      ∀ (t : InfinitePlace F → ℝ) (ht : ∀ w, 1 / 2 < t w ∧ t w < 1) (y : ℝ) (hy : 0 < y),
        K_pre * (∑' ξ, C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ)))) ^
            (4 * 2 ^ Module.finrank ℚ F) =
          c_γ * (rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 (fun w ↦ ⟨(y * t w / (4 * realEmb w ep.e)) * Complex.I, by
            simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
            have hew : 0 < realEmb w ep.e :=
              NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)
            have htw : 0 < t w := by linarith [(ht w).1]
            have hpos : (0 : ℝ) < 4 * realEmb w ep.e := by positivity
            rw [show ((y : ℂ) * (t w : ℂ) / (4 * (realEmb w ep.e : ℂ))).re =
              y * t w / (4 * realEmb w ep.e) from by norm_cast]
            exact div_pos (mul_pos hy htw) hpos⟩)) ^ (4 * 2 ^ Module.finrank ℚ F) := by
  intro ep N₂ a c d u A₁ φ₁
  let pkg := pkg_fn hF P 𝔫 cl
  have hN2_pos : 0 < N₂ := Nat.pos_of_ne_zero (extEvenLevel_ne_zero F 𝔫)
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hN2F : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr hN2_pos.ne'
  have hx_N : (N₂ : F)⁻¹ ∈ rmDualIdeal0 (P.t cl) ep.e N₂ := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨ep.e, ep.he.1, by field_simp [hN2F, he0]⟩
  let q_N : RMThetaIndex (P.t cl) ep.e N₂ := Submodule.Quotient.mk ⟨(N₂ : F)⁻¹, hx_N⟩
  let s₀ : RMLevelIndex (P.t cl) ep.e N₂ := (q_N, 0)
  have hu1 : rmLevelU1 (P.t cl) ep.e N₂ s₀ = 0 := by simp [rmLevelU1, s₀]
  let u₀ : F := rmLevelU0 (P.t cl) ep.e N₂ s₀
  have hu0_diff : u₀ - (N₂ : F)⁻¹ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    change u₀ - (N₂ : F)⁻¹ ∈ rmLatIdeal0 (F := F)
    by_cases hq : q_N = 0
    · simp only [u₀, rmLevelU0, s₀, hq, ↓reduceIte, zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf
        (rmDualIdeal0 (P.t cl) ep.e N₂))).mp hq
    · let out_q : rmDualIdeal0 (P.t cl) ep.e N₂ := Quotient.out q_N
      have hout : Submodule.Quotient.mk out_q = q_N := Quotient.out_eq q_N
      have hq0 : Submodule.Quotient.mk (out_q - ⟨(N₂ : F)⁻¹, hx_N⟩) =
          (0 : RMThetaIndex (P.t cl) ep.e N₂) := by
        rw [Submodule.Quotient.mk_sub, hout, sub_self]
      have hq' : (out_q - ⟨(N₂ : F)⁻¹, hx_N⟩ : rmDualIdeal0 (P.t cl) ep.e N₂) ∈
          (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 (P.t cl) ep.e N₂) :=
        (Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf
          (rmDualIdeal0 (P.t cl) ep.e N₂))).mp hq0
      change (out_q : F) - (N₂ : F)⁻¹ ∈ rmLatIdeal0 (F := F) at hq'
      dsimp only [u₀, rmLevelU0, s₀, rmThetaLift]
      rw [show (if q_N = 0 then (0 : F) else (out_q : F)) = (out_q : F) from
        ite_eq_right_iff.mpr fun h ↦ absurd h hq]
      exact hq'
  obtain ⟨k₀, hk₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu0_diff
  have hθ_shift (τ : HilbertHalfSpace F) :
      rmThetaAb ep.e 4 u₀ 0 τ = rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 τ := by
    have hu0_eq : u₀ = (N₂ : F)⁻¹ + (k₀ : F) := by linear_combination hk₀.symm
    rw [hu0_eq]; exact rmClassicalTheta_add_int ep.e 4 τ (N₂ : F)⁻¹ k₀ _
  obtain ⟨c_γ, hc_pow, -, -, hsl_all⟩ := exists_slash_const_of_mem_Γ₀ hF ep pkg hγ
  have hc_ne : c_γ ≠ 0 := fun h0 ↦ by
    have hp := hc_pow; rw [h0, zero_pow (extIndexInOne_pos ep).ne'] at hp; exact zero_ne_one hp
  let b : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  have hdet_eq : a * d - b * c = u := by
    have hd : (γ : Matrix (Fin 2) (Fin 2) F).det = u := rfl
    rw [Matrix.det_fin_two] at hd; exact hd
  have hγ_pos : γ ∈ GL2Plus F := (pkg.hΓ₀G hγ).1
  have hu_pos : NumberField.IsTotallyPositive u := mem_GL2Plus_iff.mp hγ_pos
  have hc_w (w : InfinitePlace F) : realEmb w c ≠ 0 := mt (map_eq_zero (realEmb w)).mp hc
  have hu_w (w : InfinitePlace F) : 0 < realEmb w u :=
    NumberField.isTotallyPositive_iff.mp hu_pos w (IsTotallyReal.isReal w)
  have he_w (w : InfinitePlace F) : 0 < realEmb w ep.e :=
    NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)
  let α : F := a / c
  obtain ⟨M_c, hM_c, -, hM1, hM2, hM3, hM4⟩ := exists_coset_modulus_theta ep.e α (N₂ : F)⁻¹ 0
  let _ : Finite (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) := finite_idealQuot (by simp [hM_c.ne'])
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) := Fintype.ofFinite _
  have hJ_ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hM_c.ne')
  let J := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F)) hJ_ne
  let C_ξ : ((FractionalIdeal.dual ℤ ℚ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F)) :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) → ℂ := fun ξ ↦
    ∑ q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)},
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((4 : ℝ) * realEmb w ep.e : ℂ) *
            (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) ^ 2 * (realEmb w α : ℂ) +
          2 * (realEmb w (ξ : F) : ℂ) *
            (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ)))
  have hCξ_bdd : ∃ B : ℝ, ∀ ξ, ‖C_ξ ξ‖ ≤ B := by
    refine ⟨Fintype.card (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}), fun ξ ↦ (norm_sum_le _ _).trans_eq ?_⟩
    have hnorm1 (q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) :
        ‖Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((4 : ℝ) * realEmb w ep.e : ℂ) *
              (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) ^ 2 * (realEmb w α : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) *
              (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp, Real.exp_eq_one_iff]
      simp [Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im, sq]
    exact (Finset.sum_congr rfl fun q _ ↦ hnorm1 q).trans (by simp)
  let N_pow : ℕ := 4 * 2 ^ Module.finrank ℚ F
  let W₀ : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  let C_norm : ℂ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
    Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  let K_pre : ℂ := detNormFactor W₀ γ * C_norm ^ N_pow *
    ∏ w : InfinitePlace F, ((-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀) *
      (-(realEmb w u : ℂ) / (realEmb w c : ℂ)) ^ (-W₀))
  have hKpre_ne : K_pre ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ ?_)) (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
    · rw [detNormFactor]; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
        (abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr
          (fun h0 ↦ (hu_w (Classical.arbitrary _)).ne' (by rw [show u = 0 from h0, map_zero]))))) _).ne'
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (by
        exact_mod_cast (by
          change 0 < (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F)) : ℚ)
          rw [FractionalIdeal.absNorm_span_singleton]
          exact abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hM_c.ne')) :
          (0 : ℚ) < _))
        (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))))).ne')
    · exact mul_ne_zero
        (zpow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (he_w w).ne'))))
        (zpow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hu_w w).ne'))
          (Complex.ofReal_ne_zero.mpr (hc_w w))))
  refine ⟨M_c, hM_c, inferInstance, K_pre, c_γ, C_ξ, hKpre_ne, hc_ne, hCξ_bdd,
    hM1, hM2, hM4, fun _ ↦ rfl, fun t ht y hy ↦ ?_⟩
  let τ_ty : HilbertHalfSpace F := fun w ↦
    ⟨(y * t w / (4 * realEmb w ep.e)) * Complex.I, by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      have htw : 0 < t w := by linarith [(ht w).1]
      have hpos : (0 : ℝ) < 4 * realEmb w ep.e := by linarith [he_w w]
      rw [show ((y : ℂ) * (t w : ℂ) / (4 * (realEmb w ep.e : ℂ))).re = y * t w / (4 * realEmb w ep.e) from by
        norm_cast]
      exact div_pos (mul_pos hy htw) hpos⟩
  let ζ : HilbertHalfSpace F := fun w ↦ ⟨((γ • τ_ty) w : ℂ) - (realEmb w α : ℂ), by
    simpa [Complex.sub_im] using ((γ • τ_ty) w).im_pos⟩
  have hpois := rmThetaAb_coset_poisson ep.he.2.1 hM_c (N₂ : F)⁻¹ 0 α hM1 hM2 hM3 hM4
    ζ (γ • τ_ty) (fun w ↦ by change ((γ • τ_ty) w : ℂ) = _ + (_ - _); ring) J rfl
  have hsl := hsl_all (Sum.inr (Sum.inl s₀)) τ_ty
  change automorphyFactor W₀ γ τ_ty * (rmExtNullForm ep (Sum.inr (Sum.inl s₀))).1 (γ • τ_ty) =
    c_γ * (rmExtNullForm ep (Sum.inr (Sum.inl s₀))).1 τ_ty at hsl
  have hrhs_s : (rmExtNullForm ep (Sum.inr (Sum.inl s₀))).1 τ_ty =
      rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 τ_ty ^ N_pow := by
    simp only [rmExtNullForm, rmExtNullCoords, N_pow]; rw [hu1, hθ_shift]
  have hlhs_s : (rmExtNullForm ep (Sum.inr (Sum.inl s₀))).1 (γ • τ_ty) =
      rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 (γ • τ_ty) ^ N_pow := by
    simp only [rmExtNullForm, rmExtNullCoords, N_pow]; rw [hu1, hθ_shift]
  rw [hlhs_s, hrhs_s, hpois, mul_pow, mul_pow, ← Finset.prod_pow, automorphyFactor] at hsl
  have hden_zeta (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ) (τ_ty w) * (ζ w : ℂ) =
        -(realEmb w u : ℂ) / (realEmb w c : ℂ) := by
    change ((realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ)) *
        (((γ • τ_ty) w : ℂ) - (realEmb w (a / c) : ℂ)) = _
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ_pos w)]
    have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_w w)
    have hdw : (realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ) ≠ 0 := by
      simpa [toGLReal, UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ_ty w)
    have hdetC : (realEmb w a : ℂ) * (realEmb w d : ℂ) - (realEmb w b : ℂ) * (realEmb w c : ℂ) =
        (realEmb w u : ℂ) := by
      simpa only [map_sub, map_mul, Complex.ofReal_sub, Complex.ofReal_mul] using
        congrArg (fun z : F ↦ (realEmb w z : ℂ)) hdet_eq
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
      map_div₀, Complex.ofReal_div]
    change ((realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ)) *
        ((((realEmb w a : ℂ) * (τ_ty w : ℂ) + (realEmb w b : ℂ)) /
          ((realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ))) -
          (realEmb w a : ℂ) / (realEmb w c : ℂ)) = _
    field_simp [hcw, hdw]; linear_combination -hdetC
  have hcpow_w (w : InfinitePlace F) :
      ((-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) ^ N_pow =
        (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀) * (ζ w : ℂ) ^ (-W₀) := by
    have hexp : (N_pow : ℂ) * -(1 / 2 : ℂ) = ((-W₀ : ℤ) : ℂ) := by
      dsimp only [N_pow, W₀]; push_cast; ring
    rw [← Complex.cpow_nat_mul, hexp, Complex.cpow_intCast, mul_zpow]
  have hinv_ζ (w : InfinitePlace F) :
      (-1 / (ζ w : ℂ)) / ((4 : ℝ) * realEmb w ep.e : ℂ) =
        (A₁ w : ℂ) * t w * Complex.I * (y : ℂ) + (φ₁ w : ℂ) := by
    have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_w w)
    have huw : (realEmb w u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu_w w).ne'
    have hew : (realEmb w ep.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he_w w).ne'
    have hζw0 : (ζ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (ζ w)
    have hzw_eq : -1 / (ζ w : ℂ) = (realEmb w c : ℂ) *
        ((realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ)) / (realEmb w u : ℂ) := by
      have hdz : ((realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ)) * (ζ w : ℂ) =
          -(realEmb w u : ℂ) / (realEmb w c : ℂ) := hden_zeta w
      have hcz : (realEmb w c : ℂ) *
          (((realEmb w c : ℂ) * (τ_ty w : ℂ) + (realEmb w d : ℂ)) * (ζ w : ℂ)) =
          -(realEmb w u : ℂ) := by
        rw [hdz]; field_simp [hcw]
      field_simp [hcw, huw, hζw0]; linear_combination -hcz
    rw [hzw_eq]
    change ((realEmb w c : ℂ) * ((realEmb w c : ℂ) *
          (((y : ℂ) * (t w : ℂ) / (4 * (realEmb w ep.e : ℂ))) * Complex.I) +
          (realEmb w d : ℂ)) / (realEmb w u : ℂ)) /
        ((4 : ℝ) * realEmb w ep.e : ℂ) = _
    dsimp only [A₁, φ₁]; push_cast; field_simp [hcw, huw, hew, (by norm_num : (4 : ℂ) ≠ 0)]
  have hsum_eq :
      (∑' ξ : ((FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
        (∑ q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)},
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (((4 : ℝ) * realEmb w ep.e : ℂ) *
                (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) ^ 2 * (realEmb w α : ℂ) +
              ((8 : ℝ) * realEmb w ep.e : ℂ) *
                (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) * (realEmb w (0 : F) : ℂ) +
              2 * (realEmb w (ξ : F) : ℂ) *
                (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ)))) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w ep.e : ℂ) * (-1 / (ζ w : ℂ)))) =
      ∑' ξ, C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ))) :=
    tsum_congr fun ξ ↦ congrArg₂ (· * Complex.exp ·)
      (Finset.sum_congr rfl fun q _ ↦ congrArg Complex.exp <| congrArg _ <|
        Finset.sum_congr rfl fun w _ ↦ by simp)
      (congrArg (Real.pi * Complex.I * ·) <| Finset.sum_congr rfl fun w _ ↦ by
        rw [div_mul_eq_mul_div, mul_div_assoc, hinv_ζ w])
  simp_rw [hcpow_w, Finset.prod_mul_distrib] at hsl
  rw [hsum_eq] at hsl
  have hprod_id :
      detNormFactor W₀ γ * (∏ w : InfinitePlace F,
          (UpperHalfPlane.denom (toGLReal w γ) (τ_ty w)) ^ (-W₀)) *
        (C_norm ^ N_pow * ((∏ w : InfinitePlace F,
            (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
          ∏ w : InfinitePlace F, (ζ w : ℂ) ^ (-W₀))) = K_pre := by
    have hp : (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (τ_ty w)) ^ (-W₀)) *
        ((∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
          ∏ w : InfinitePlace F, (ζ w : ℂ) ^ (-W₀)) =
        ∏ w : InfinitePlace F, ((-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀) *
          (-(realEmb w u : ℂ) / (realEmb w c : ℂ)) ^ (-W₀)) := by
      rw [mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_; rw [← mul_zpow, hden_zeta w, mul_comm]
    dsimp only [K_pre]
    calc _ = detNormFactor W₀ γ * C_norm ^ N_pow * ((∏ w, (UpperHalfPlane.denom (toGLReal w γ) (τ_ty w)) ^ (-W₀)) *
            ((∏ w, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) * ∏ w, (ζ w : ℂ) ^ (-W₀))) := by ring
      _ = _ := by rw [hp]
  calc K_pre * _ ^ N_pow
      = detNormFactor W₀ γ * (∏ w, (UpperHalfPlane.denom (toGLReal w γ) (τ_ty w)) ^ (-W₀)) *
          (C_norm ^ N_pow * ((∏ w, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
            ∏ w, (ζ w : ℂ) ^ (-W₀)) * _ ^ N_pow) := by rw [← hprod_id]; ring
    _ = _ := hsl

end WitnessEq

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
