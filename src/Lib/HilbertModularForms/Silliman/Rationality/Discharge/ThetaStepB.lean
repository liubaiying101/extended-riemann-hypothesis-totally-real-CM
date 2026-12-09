module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepA
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Step B of `Γ₀ ≤ Scalar((𝓞 F)ˣ) · Gamma P 𝔫 cl` (`ThetaStepB`)

`step_ab_ideal_factor`: for `γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀` with `c = γ 1 0 ≠ 0`, shifting
`q ↦ q + 2 m` in the nonvanishing coset sum `C₀(0, u₁)` from `ThetaStepA` forces
`c ∈ (periodIdeal P cl)⁻¹ * 𝔫.1` and gives the coprime Dedekind ideal factorization
`4 * e / c = 𝔫₂ * 𝔡₂⁻¹ * dual 1` with `𝔫₂ ⊔ 𝔡₂ = ⊤`, `𝔫₂ ⊔ 𝔫.1 = ⊤`, `𝔡₂ ≤ span {2}`, `𝔡₂ ≤ 𝔫.1`.
-/

@[expose] public section

noncomputable section

open Complex Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section StepB

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Step B: `c ∈ (periodIdeal P cl)⁻¹ * 𝔫.1` and Dedekind coprime factorization of `4 * e / c`. -/
theorem step_ab_ideal_factor (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    let ep := ep_fn P 𝔫 cl
    let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    c ∈ ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      ∃ (𝔫₂ 𝔡₂ : Ideal (𝓞 F)), 𝔫₂ ≠ ⊥ ∧ 𝔡₂ ≠ ⊥ ∧
        𝔫₂ ⊔ 𝔡₂ = ⊤ ∧ 𝔫₂ ⊔ 𝔫.1 = ⊤ ∧
        𝔡₂ ≤ Ideal.span {(2 : 𝓞 F)} ∧ 𝔡₂ ≤ 𝔫.1 ∧
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ =
          (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  intro ep c
  have hγ_GP : γ ∈ GammaPrincipal P 1 cl := (pkg_fn hF P 𝔫 cl).hΓ₀G hγ
  obtain ⟨-, -, -, -, hc_mem, hd_mem, -, -⟩ := (mem_GammaPrincipal_iff P 1 cl).mp hγ_GP
  let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let α : F := -(d / c)
  let N₂ : ℕ := extEvenLevel F 𝔫
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hc_le1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
      (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    have hc' : c ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by simpa [c] using hc_mem
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ c * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)
        ≤ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) :=
          mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr hc') le_rfl
      _ = 1 := inv_mul_cancel₀ (periodIdeal P cl).ne_zero
  have hb_le1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e *
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 := by
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹
        ≤ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
          mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr ep.he.1) le_rfl
      _ = 1 := mul_inv_cancel₀ (P.t cl).ne_zero
  let 𝔞₀ : Ideal (𝓞 F) := comapIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
    (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))
  let 𝔟_e : Ideal (𝓞 F) := comapIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e *
    (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
  have h𝔞₀_coe : (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
      (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := coeIdeal_comapIdeal hc_le1
  have h𝔟_coe : (𝔟_e : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e *
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := coeIdeal_comapIdeal hb_le1
  have h𝔞₀_ne : 𝔞₀ ≠ ⊥ := comapIdeal_ne_bot hc_le1
    (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc) (periodIdeal P cl).ne_zero)
  have h𝔟_ne : 𝔟_e ≠ ⊥ := comapIdeal_ne_bot hb_le1
    (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr he0) (inv_ne_zero (P.t cl).ne_zero))
  have hper_eq : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := congrArg (·⁻¹) (periodIdeal_mul_inv P cl)
    simpa [mul_inv, mul_comm] using h1
  have h𝔞_frac : (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) * (𝔟_e : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (c / ep.e) *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [h𝔞₀_coe, h𝔟_coe, mul_inv, inv_inv, hper_eq, FractionalIdeal.spanSingleton_inv]
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ c * FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e⁻¹ =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (c / ep.e) := by
      rw [div_eq_mul_inv, map_mul]
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
          ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
        = (FractionalIdeal.spanSingleton (𝓞 F)⁰ c * FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e⁻¹) *
            (((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by ring
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (c / ep.e) *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [hsp, inv_mul_cancel₀ (P.t cl).ne_zero, one_mul]
  let N8 : ℕ := 8 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1
  have hN2_eq : N₂ = 8 * N8 := by dsimp only [N₂, N8, extEvenLevel]; ring
  have h8n : 8 * Ideal.absNorm 𝔫.1 ∣ N8 :=
    ⟨2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs, by dsimp only [N8]; ring⟩
  have hN8_pos : 0 < N8 := by
    have hN20 : N₂ ≠ 0 := extEvenLevel_ne_zero F 𝔫; rw [hN2_eq] at hN20; omega
  have hN2_pos : 0 < N₂ := by rw [hN2_eq]; positivity
  have hle_N8 : (1 : FractionalIdeal (𝓞 F)⁰ F) ⊓
      ((𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) * (𝔟_e : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤
      ((Ideal.span {(N8 : 𝓞 F)} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := fun m hm ↦ by
    obtain ⟨m₀, hm₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hm.1
    have hm_dual : ep.e * m / c ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm' : m ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (c / ep.e) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := h𝔞_frac ▸ hm.2
      rw [FractionalIdeal.mem_singleton_mul] at hm'
      obtain ⟨z, hz, hzm⟩ := hm'
      have heq : ep.e * m / c = z := by
        have hc' : c ≠ 0 := hc
        rw [hzm]
        calc ep.e * (c / ep.e * z) / c = (ep.e * (c / ep.e) * z) / c := by ring
          _ = (c * z) / c := by rw [mul_div_cancel₀ _ he0]
          _ = z := mul_div_cancel_left₀ z hc'
      exact heq ▸ hz
    have htr_m : ∀ u' ∈ rmDualIdeal1 ep.e N₂,
        ∃ k : ℤ, Algebra.trace ℚ F (8 * ep.e * m * u') = (k : ℚ) := fun u' hu' ↦ by
      let s₂ : RMDualIndex1 (P.t cl) ep.e N₂ := Submodule.Quotient.mk ⟨u', hu'⟩
      let u₁ := rmLevelU1 (P.t cl) ep.e N₂ (0, s₂)
      have hu'_diff : u' - u₁ ∈ rmLatIdeal1 (P.t cl) := by
        by_cases hs : s₂ = 0
        · simp only [u₁, rmLevelU1, hs, ↓reduceIte, sub_zero]
          exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t cl)).submoduleOf
            (rmDualIdeal1 ep.e N₂))).mp hs
        · let out_s₂ : rmDualIdeal1 ep.e N₂ := Quotient.out s₂
          have hout : Submodule.Quotient.mk out_s₂ = s₂ := Quotient.out_eq s₂
          have hq : Submodule.Quotient.mk (⟨u', hu'⟩ - out_s₂) =
              (0 : RMDualIndex1 (P.t cl) ep.e N₂) := by
            rw [Submodule.Quotient.mk_sub, hout, sub_self]
          have hq' : (⟨u', hu'⟩ - out_s₂ : rmDualIdeal1 ep.e N₂) ∈
              (rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N₂) :=
            (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t cl)).submoduleOf
              (rmDualIdeal1 ep.e N₂))).mp hq
          change u' - (out_s₂ : F) ∈ rmLatIdeal1 (P.t cl) at hq'
          dsimp only [u₁, rmLevelU1, rmDualLift1]
          rw [show (if s₂ = 0 then (0 : F) else (out_s₂ : F)) = (out_s₂ : F) from
            ite_eq_right_iff.mpr fun h ↦ absurd h hs]
          exact hq'
      have hu'_mem : u' - u₁ ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hp : u' - u₁ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := hu'_diff
        rwa [hper_eq] at hp
      have hdiff_dual : ep.e * m * (u' - u₁) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 : ep.e * (u' - u₁) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e *
            ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :=
          FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ep.e) hu'_mem
        have h2 : ep.e * (u' - u₁) ∈ 1 * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [← mul_assoc] at h1; exact (mul_le_mul' hb_le1 le_rfl) h1
        rw [one_mul] at h2
        rw [show ep.e * m * (u' - u₁) = m₀ • (ep.e * (u' - u₁)) by
          rw [Algebra.smul_def, hm₀]; ring]
        exact Submodule.smul_mem _ m₀ h2
      obtain ⟨M, hM, -, hM1, -, hM3, hM4⟩ := exists_coset_modulus_theta ep.e α 0 u₁
      let _ : Finite (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :=
        finite_idealQuot (by simp [hM.ne'])
      let _ : Fintype (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) := Fintype.ofFinite _
      have hC0_ne := theta_coset_sum_c0_ne_zero hF P 𝔫 cl hγ hc s₂ hM hM1 hM3 hM4
      let f_sh : (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) ≃ (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :=
        Equiv.addRight (Ideal.Quotient.mk (Ideal.span {(M : 𝓞 F)}) (2 * m₀))
      let term : (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) → ℂ := fun q ↦
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((4 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) ^ 2 *
              (realEmb w α : ℂ) +
            ((8 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) *
              (realEmb w u₁ : ℂ)))
      have hterm_sh (q : 𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :
          term (f_sh q) = Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (8 * ep.e * m * u₁) : ℂ)) * term q := by
        have hq_sub : Quotient.out (f_sh q) - (Quotient.out q + 2 * m₀) ∈ Ideal.span {(M : 𝓞 F)} :=
          Ideal.Quotient.eq.mp <| by
            rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out]; rfl
        obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hq_sub
        let q₀ : F := (Quotient.out q : 𝓞 F)
        let q' : F := (Quotient.out (f_sh q) : 𝓞 F)
        have hq' : q' = q₀ + 2 * m + (M : F) * (k : F) := by
          have hk' := congrArg (algebraMap (𝓞 F) F) hk
          simp only [map_sub, map_add, map_mul, map_ofNat, map_natCast] at hk'
          dsimp only [q', q₀]; linear_combination hk' + hm₀ * 2
        let δ_q : F := 8 * m * q₀ * (ep.e * α) + 8 * m ^ 2 * (ep.e * α) +
            (4 * ep.e * (M : F) * α) * (q₀ * (k : F)) +
            (4 * ep.e * (M : F) * α) * (2 * m * (k : F)) +
            (2 * ep.e * (M : F) ^ 2 * α) * ((k : F) ^ 2) +
            (4 * ep.e * (M : F) * u₁) * (k : F)
        have hδ_dual : δ_q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hmul1 {x : F} (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
              (a₀ : 𝓞 F) : x * (a₀ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ a₀ hx
          have hm1 : ep.e * m * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            obtain ⟨d₀, hd₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hd_mem
            rw [show ep.e * m * α = (-d₀) • (ep.e * m / c) by
              rw [Algebra.smul_def, map_neg, hd₀]; dsimp only [α]; ring]
            exact Submodule.smul_mem _ (-d₀) hm_dual
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
          · rw [show 8 * m * q₀ * (ep.e * α) = (ep.e * m * α) * ((8 * Quotient.out q : 𝓞 F) : F) by
              simp only [map_mul, map_ofNat]; dsimp only [q₀]; ring]; exact hmul1 hm1 _
          · rw [show 8 * m ^ 2 * (ep.e * α) = (ep.e * m * α) * ((8 * m₀ : 𝓞 F) : F) by
              simp only [map_mul, map_ofNat, hm₀]; ring]; exact hmul1 hm1 _
          · exact hmul1 hM1 (Quotient.out q * k)
          · rw [show (4 * ep.e * (M : F) * α) * (2 * m * (k : F)) =
                (4 * ep.e * (M : F) * α) * ((2 * m₀ * k : 𝓞 F) : F) by
              simp only [map_mul, map_ofNat, hm₀]]
            exact hmul1 hM1 _
          · rw [show (k : F) ^ 2 = ((k ^ 2 : 𝓞 F) : F) by push_cast; ring]; exact hmul1 hM4 _
          · exact hmul1 hM3 k
        have hexp_δ := exp_two_pi_I_trace_eq_one hδ_dual
        have hrhs1 : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (8 * ep.e * m * u₁) : ℂ)) * term q =
            Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (8 * ep.e * m * u₁) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w δ_q : ℂ)) * term q) := by
          rw [hexp_δ, one_mul]
        rw [hrhs1]; dsimp only [term]; rw [← Complex.exp_add, ← Complex.exp_add]
        refine congrArg Complex.exp ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hq'w : (realEmb w (Quotient.out (f_sh q) : 𝓞 F) : ℂ) =
            (realEmb w q₀ : ℂ) + 2 * (realEmb w m : ℂ) + (M : ℂ) * (realEmb w (k : F) : ℂ) := by
          have h := congrArg (fun x : F ↦ (realEmb w x : ℂ)) hq'
          simpa only [map_add, map_mul, map_ofNat, map_natCast, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] using h
        rw [hq'w]; dsimp only [δ_q, q₀]
        simp only [map_add, map_mul, map_pow, map_ofNat, map_natCast,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_ofNat, Complex.ofReal_natCast]
        ring
      have hsum_sh : ∑ q : 𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}, term q =
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (8 * ep.e * m * u₁) : ℂ)) *
            ∑ q : 𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}, term q := by
        calc ∑ q, term q = ∑ q, term (f_sh q) := (f_sh.sum_comp term).symm
          _ = ∑ q, Complex.exp _ * term q := Finset.sum_congr rfl fun q _ ↦ hterm_sh q
          _ = _ := (Finset.mul_sum _ _ _).symm
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (8 * ep.e * m * u₁) : ℂ)) = 1 :=
        mul_right_cancel₀ hC0_ne (hsum_sh.symm.trans (one_mul _).symm)
      obtain ⟨k₁, hk₁⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hk₁' : (Algebra.trace ℚ F (8 * ep.e * m * u₁) : ℂ) = (k₁ : ℂ) := by
        have hpi : 2 * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have htr : (Algebra.trace ℚ F (8 * ep.e * m * u₁) : ℂ) =
            ∑ w : InfinitePlace F, (realEmb w (8 * ep.e * m * u₁) : ℂ) := by
          rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
        rw [htr]; apply mul_left_cancel₀ hpi; rw [hk₁]; ring
      have htr_u1 : Algebra.trace ℚ F (8 * ep.e * m * u₁) = (k₁ : ℚ) := by exact_mod_cast hk₁'
      obtain ⟨k₂, hk₂⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hdiff_dual
        1 (FractionalIdeal.one_mem_one _)
      have htr_diff : Algebra.trace ℚ F (8 * ep.e * m * (u' - u₁)) = (8 * k₂ : ℤ) := by
        rw [show 8 * ep.e * m * (u' - u₁) = (8 : ℚ) • (ep.e * m * (u' - u₁)) by
          rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul,
          show Algebra.trace ℚ F (ep.e * m * (u' - u₁)) = (k₂ : ℚ) by
            simpa [Algebra.traceForm_apply] using hk₂.symm]
        push_cast; ring
      refine ⟨k₁ + 8 * k₂, ?_⟩
      rw [show 8 * ep.e * m * u' = 8 * ep.e * m * u₁ + 8 * ep.e * m * (u' - u₁) by ring,
        map_add, htr_u1, htr_diff, Int.cast_add]
    have htr_dual : ∀ v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        ∃ k : ℤ, Algebra.trace ℚ F ((8 * m / (N₂ : F)) * v) = (k : ℚ) := fun v hv ↦ by
      have hv_mem : ((N₂ : F) * ep.e)⁻¹ * v ∈ rmDualIdeal1 ep.e N₂ := by
        rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
          FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
        exact ⟨v, hv, rfl⟩
      obtain ⟨k, hk⟩ := htr_m _ hv_mem
      refine ⟨k, ?_⟩
      rwa [show 8 * ep.e * m * (((N₂ : F) * ep.e)⁻¹ * v) = (8 * m / (N₂ : F)) * v by
        have hN2F : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr hN2_pos.ne'; field_simp [hN2F, he0]] at hk
    obtain ⟨q, hq⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (mem_one_of_trace_dual_one_int htr_dual)
    have hmq : m₀ = (N8 : 𝓞 F) * q := FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
      have hN2_8 : (N₂ : F) = 8 * (N8 : F) := by exact_mod_cast hN2_eq
      rw [map_mul, map_natCast, hq, ← hm₀, hN2_8]
      have h8 : (8 : F) ≠ 0 := by norm_num
      have hN8F : (N8 : F) ≠ 0 := Nat.cast_ne_zero.mpr hN8_pos.ne'
      field_simp [h8, hN8F]
    rw [← hm₀, hmq]
    exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr
      ⟨(N8 : 𝓞 F) * q, Ideal.mul_mem_right q _ (Ideal.subset_span rfl), rfl⟩
  obtain ⟨h𝔞_𝔫, 𝔫₂, 𝔡₂, h𝔫₂_ne, h𝔡₂_ne, hcop2, hcopn, h𝔡₂_2, h𝔡₂_𝔫, hfac_eq⟩ :=
    ideal_factor_coprime h𝔞₀_ne h𝔟_ne (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
      hN8_pos h8n hle_N8
  refine ⟨?_, 𝔫₂, 𝔡₂, h𝔫₂_ne, h𝔡₂_ne, hcop2, hcopn, h𝔡₂_2, h𝔡₂_𝔫, ?_⟩
  · have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
        (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← h𝔞₀_coe]; exact fun _ hx ↦ by
        obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
        exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, h𝔞_𝔫 hy, rfl⟩
    have hmul := mul_le_mul' (le_rfl : ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : _) ≤ _) hle
    rw [mul_comm (FractionalIdeal.spanSingleton (𝓞 F)⁰ c), ← mul_assoc,
      inv_mul_cancel₀ (periodIdeal P cl).ne_zero, one_mul] at hmul
    exact hmul (FractionalIdeal.mem_spanSingleton_self _ c)
  · have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) *
          (𝔟_e : FractionalIdeal (𝓞 F)⁰ F) * (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      rw [h𝔟_coe, h𝔞₀_coe, mul_inv (FractionalIdeal.spanSingleton (𝓞 F)⁰ c),
        hper_eq, mul_inv (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹, inv_inv,
        FractionalIdeal.spanSingleton_inv]
      have hsp4 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ c⁻¹ =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) := by
        rw [div_eq_mul_inv, map_mul, map_mul]
      calc FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
          = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ ep.e *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ c⁻¹) *
              (((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
                  (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) *
                (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) := by
              rw [hsp4, inv_mul_cancel₀ (P.t cl).ne_zero, one_mul]
        _ = _ := by ring
    exact hsp.trans hfac_eq

end StepB

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
