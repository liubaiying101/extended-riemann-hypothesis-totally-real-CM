module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaIdealFactor
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWitness
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepA
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepB
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Step C Completion: `pkg.Γ₀ ≤ Scalar((𝓞 F)ˣ) · Gamma P 𝔫 cl` (`ThetaFactoring`)

1. `gamma0_le_units_mul_gamma`: combines `ThetaStepA.gamma_mem_of_c_zero`, `ThetaStepB`, and
   `ThetaWitness` via `q ↦ q + k` (`k ∈ 𝔡₂`) coset invariance and `v = N₂ * (c / (4 e)) * ξ₀`.
2. `slash_even_of_mem_gamma0`: for any even weight `W`, `Gamma P 𝔫 cl`-invariance implies
   `(pkg_fn hF P 𝔫 cl).Γ₀`-invariance.
-/

@[expose] public section

noncomputable section

open Complex Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Real

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section Factoring

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma unit_of_sq_eq_unit {v : F} {u₀ : (𝓞 F)ˣ} (hsq : v ^ 2 = ((u₀ : 𝓞 F) : F)) :
    ∃ v₁ : (𝓞 F)ˣ, ((v₁ : 𝓞 F) : F) = v := by
  have hint : IsIntegral (𝓞 F) v := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (u₀ : 𝓞 F), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      hsq, sub_self]
  obtain ⟨v₀, hv₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hv2 : v₀ ^ 2 = u₀ := FaithfulSMul.algebraMap_injective (𝓞 F) F (by
    rw [map_pow, hv₀, hsq])
  have hv2' : v₀ * (v₀ * u₀⁻¹.1) = 1 := calc
    v₀ * (v₀ * u₀⁻¹.1) = v₀ ^ 2 * u₀⁻¹.1 := by ring
    _ = (u₀ : 𝓞 F) * (u₀⁻¹ : (𝓞 F)ˣ) := by rw [hv2]
    _ = 1 := u₀.mul_inv
  refine ⟨⟨v₀, v₀ * u₀⁻¹.1, hv2', by calc
    v₀ * u₀⁻¹.1 * v₀ = v₀ * (v₀ * u₀⁻¹.1) := by ring
    _ = 1 := hv2'⟩, hv₀⟩

private lemma step_c_c_ne_zero (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    ∃ v : (𝓞 F)ˣ, scUnit v * γ ∈ Gamma P 𝔫 cl := by
  let ep := ep_fn P 𝔫 cl
  let N₂ : ℕ := extEvenLevel F 𝔫
  have hN2_pos : 0 < N₂ := Nat.pos_of_ne_zero (extEvenLevel_ne_zero F 𝔫)
  have hN2F : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr hN2_pos.ne'
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hγ_GP : γ ∈ GammaPrincipal P 1 cl := (pkg_fn hF P 𝔫 cl).hΓ₀G hγ
  obtain ⟨hpos, ha1, -, hb1, -, hd1, -, ⟨u₀, hdet_u⟩⟩ := (mem_GammaPrincipal_iff P 1 cl).mp hγ_GP
  let a : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let u : F := (γ.det : F)
  have hdet_eq : a * d - b * c = u := by
    have hd : (γ : Matrix (Fin 2) (Fin 2) F).det = u := rfl
    rw [Matrix.det_fin_two] at hd; exact hd
  have hu_eq : u = ((u₀ : 𝓞 F) : F) := (congrArg (fun x : Fˣ ↦ (x : F)) hdet_u).symm
  obtain ⟨hc_mem, 𝔫₂, 𝔡₂, h𝔫₂_ne, h𝔡₂_ne, -, hcopn, h𝔡₂_2, -, hfac_eq⟩ :=
    step_ab_ideal_factor hF P 𝔫 cl hγ hc
  obtain ⟨M_c, hM_c, hFin, ξ₀, hM1, hM2, hM4, hCξ₀_ne, hξ₀_eq⟩ :=
    step_c_exists_dual_witness hF P 𝔫 cl hγ hc
  let _ := hFin
  let x_ξ : F := (c / (4 * ep.e)) * (ξ₀ : F)
  let v : F := (N₂ : F) * x_ξ
  have hv_sq : v ^ 2 = u := by
    have hemb : ∀ w : InfinitePlace F, realEmb w (v ^ 2) = realEmb w u := fun w ↦ by
      have hw := hξ₀_eq w
      have huw : realEmb w u ≠ 0 :=
        (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hpos) w (IsTotallyReal.isReal w)).ne'
      have hew : realEmb w ep.e ≠ 0 :=
        (NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)).ne'
      have hN2R : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN2_pos.ne'
      have hw' : (realEmb w c) ^ 2 * (realEmb w (ξ₀ : F)) ^ 2 * (N₂ : ℝ) ^ 2 =
          16 * (realEmb w ep.e) ^ 2 * realEmb w u := by
        calc (realEmb w c) ^ 2 * (realEmb w (ξ₀ : F)) ^ 2 * (N₂ : ℝ) ^ 2
            = (16 * (realEmb w ep.e) ^ 2 * realEmb w u * (N₂ : ℝ) ^ 2) *
                (((realEmb w c / (4 * realEmb w ep.e)) ^ 2 / realEmb w u) *
                  (realEmb w (ξ₀ : F)) ^ 2) := by field_simp [huw, hew]; ring
          _ = (16 * (realEmb w ep.e) ^ 2 * realEmb w u * (N₂ : ℝ) ^ 2) * (1 / (N₂ : ℝ) ^ 2) := by
              rw [hw]
          _ = 16 * (realEmb w ep.e) ^ 2 * realEmb w u := by field_simp [hN2R]
      rw [map_pow]; dsimp only [v, x_ξ]
      simp only [map_mul, map_div₀, map_ofNat, map_natCast]
      field_simp [hew]; linear_combination hw'
    let w₀ : InfinitePlace F := Classical.arbitrary _
    exact (realEmb w₀).injective (hemb w₀)
  obtain ⟨v₁, hv₁⟩ := unit_of_sq_eq_unit (hv_sq.trans hu_eq)
  have h4ec_mem (k : 𝓞 F) (hk : k ∈ 𝔡₂) :
      (4 * ep.e / c) * (k : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (4 * ep.e / c) * (k : F) ∈
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
        (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      have hk' : (k : F) ∈ (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_coeIdeal _).mpr ⟨k, hk, rfl⟩
      have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (4 * ep.e / c)) hk'
      have heq_s : FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) * (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) =
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
          (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_assoc (FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c)),
          inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one]
      exact heq_s ▸ hm
    have heq_id : ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
        (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hfac_eq, mul_assoc (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) _ (FractionalIdeal.dual ℤ ℚ 1),
        mul_comm ((𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) (FractionalIdeal.dual ℤ ℚ 1),
        mul_assoc (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F), mul_assoc (FractionalIdeal.dual ℤ ℚ 1),
        inv_mul_cancel₀ (by simpa using h𝔡₂_ne), mul_one]
    rw [heq_id] at h1
    exact by simpa [one_mul] using (mul_le_mul' FractionalIdeal.coeIdeal_le_one le_rfl h1)
  have hξ_dual : ∀ k : 𝓞 F, k ∈ 𝔡₂ →
      (4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k : F) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := fun k hk ↦ by
    obtain ⟨k', hk'⟩ := Ideal.mem_span_singleton.mp (h𝔡₂_2 hk)
    let f_sh : (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) ≃ (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) :=
      Equiv.addRight (Ideal.Quotient.mk (Ideal.span {(M_c : 𝓞 F)}) k)
    let term : (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) → ℂ := fun q ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((4 : ℝ) * realEmb w ep.e : ℂ) *
            (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) ^ 2 * (realEmb w (a / c) : ℂ) +
          2 * (realEmb w (ξ₀ : F) : ℂ) *
            (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ)))
    have hmul1 {x : F} (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
        (r : 𝓞 F) : x * (r : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ r hx
    have hξM : (M_c : F) * (ξ₀ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mpr fun y hy ↦ ?_
      obtain ⟨y₀, hy₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy
      have hmy : (M_c : F) * y ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F) := by
        rw [FractionalIdeal.mem_spanSingleton]
        exact ⟨y₀, by rw [Algebra.smul_def, hy₀]; ring⟩
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hM_c.ne'))).mp
        ξ₀.2 _ hmy
      exact ⟨z, by simpa [Algebra.traceForm_apply, mul_assoc, mul_left_comm] using hz⟩
    have hexp_k (k₂ : 𝓞 F) (hk₂ : k₂ ∈ 𝔡₂) :
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k₂ : F)) : ℂ)) = 1 := by
      obtain ⟨k₂', hk₂'⟩ := Ideal.mem_span_singleton.mp (h𝔡₂_2 hk₂)
      let f_sh₂ : (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) ≃ (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) :=
        Equiv.addRight (Ideal.Quotient.mk (Ideal.span {(M_c : 𝓞 F)}) k₂)
      have hterm_sh (q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}) :
          term (f_sh₂ q) = Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k₂ : F)) : ℂ)) * term q := by
        have hq_sub : Quotient.out (f_sh₂ q) - (Quotient.out q + k₂) ∈ Ideal.span {(M_c : 𝓞 F)} :=
          Ideal.Quotient.eq.mp <| by rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out]; rfl
        obtain ⟨m_q, hm_q⟩ := Ideal.mem_span_singleton.mp hq_sub
        let q₀ : F := (Quotient.out q : 𝓞 F)
        let q' : F := (Quotient.out (f_sh₂ q) : 𝓞 F)
        have hq' : q' = q₀ + (k₂ : F) + (M_c : F) * (m_q : F) := by
          have hm' := congrArg (algebraMap (𝓞 F) F) hm_q
          simp only [map_sub, map_add, map_mul, map_natCast] at hm'
          dsimp only [q', q₀]; linear_combination hm'
        have hk₂_F : (k₂ : F) = 2 * (k₂' : F) := by
          have h := congrArg (algebraMap (𝓞 F) F) hk₂'
          simpa [map_mul, map_ofNat] using h
        obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha1
        let δ_q : F := ((4 * ep.e / c) * (k₂ : F)) * (a₀ * Quotient.out q + a₀ * k₂' : 𝓞 F) +
          (4 * ep.e * (M_c : F) * (a / c)) * ((Quotient.out q + k₂ : 𝓞 F) : F) * (m_q : F) +
          (4 * ep.e * (M_c : F) * (N₂ : F)⁻¹ * (a / c)) * (m_q : F) +
          (2 * ep.e * (M_c : F) ^ 2 * (a / c)) * ((m_q : F) ^ 2) +
          ((M_c : F) * (ξ₀ : F)) * (m_q : F)
        have hδ_dual : δ_q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
          · exact hmul1 (h4ec_mem k₂ hk₂) _
          · rw [show (4 * ep.e * (M_c : F) * (a / c)) * ((Quotient.out q + k₂ : 𝓞 F) : F) * (m_q : F) =
              (4 * ep.e * (M_c : F) * (a / c)) * (((Quotient.out q + k₂) * m_q : 𝓞 F) : F) by push_cast; ring]
            exact hmul1 hM1 _
          · exact hmul1 hM2 _
          · rw [show (m_q : F) ^ 2 = ((m_q ^ 2 : 𝓞 F) : F) by push_cast; ring]; exact hmul1 hM4 _
          · exact hmul1 hξM _
        have hexp_δ := exp_two_pi_I_trace_eq_one hδ_dual
        dsimp only [term]
        have hrhs1 : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k₂ : F)) : ℂ)) * term q =
            Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k₂ : F)) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w δ_q : ℂ)) * term q) := by
          rw [hexp_δ, one_mul]
        rw [hrhs1]; dsimp only [term]; rw [← Complex.exp_add, ← Complex.exp_add]
        refine congrArg Complex.exp ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hq'w : (realEmb w (Quotient.out (f_sh₂ q) : 𝓞 F) : ℂ) =
            (realEmb w q₀ : ℂ) + (realEmb w (k₂ : F) : ℂ) + (M_c : ℂ) * (realEmb w (m_q : F) : ℂ) := by
          have h := congrArg (fun z : F ↦ (realEmb w z : ℂ)) hq'
          simpa only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_natCast] using h
        have ha0w : (realEmb w (a₀ : F) : ℂ) = (realEmb w a : ℂ) :=
          congrArg (fun z : F ↦ (realEmb w z : ℂ)) ha₀
        have hk2w : (realEmb w (k₂ : F) : ℂ) = 2 * (realEmb w (k₂' : F) : ℂ) := by
          have h := congrArg (fun z : F ↦ (realEmb w z : ℂ)) hk₂_F
          simpa only [map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
        have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)
        have hew : (realEmb w ep.e : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)).ne'
        have hN2w : (N₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN2_pos.ne'
        rw [map_add (realEmb w), map_add (realEmb w), Complex.ofReal_add, Complex.ofReal_add, hq'w]
        dsimp only [δ_q, q₀, x_ξ]
        simp only [map_add, map_mul, map_div₀, map_inv₀, map_pow, map_ofNat, map_natCast,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
          Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        rw [ha0w]; field_simp [hcw, hew, hN2w]
        rw [hk2w]; ring
      have hsum_sh : ∑ q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}, term q =
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k₂ : F)) : ℂ)) *
          ∑ q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}, term q := by
        calc ∑ q, term q = ∑ q, term (f_sh₂ q) := (f_sh₂.sum_comp term).symm
          _ = ∑ q, Complex.exp _ * term q := Finset.sum_congr rfl fun q _ ↦ hterm_sh q
          _ = _ := (Finset.mul_sum _ _ _).symm
      exact mul_right_cancel₀ hCξ₀_ne (hsum_sh.symm.trans (one_mul _).symm)
    refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mpr fun y hy ↦ ?_
    obtain ⟨y₀, hy₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy
    have hexp1 := hexp_k (y₀ * k) (Ideal.mul_mem_left 𝔡₂ y₀ hk)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hpi : 2 * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (Algebra.trace ℚ F ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k : F) * y) : ℂ) = (m : ℂ) := by
      have htr : (Algebra.trace ℚ F ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * (k : F) * y) : ℂ) =
          ∑ w : InfinitePlace F, (realEmb w ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ) * ((y₀ * k : 𝓞 F) : F)) : ℂ) := by
        rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun w _ ↦ congrArg (fun z : F ↦ (realEmb w z : ℂ)) ?_
        have hy_eq : ((y₀ * k : 𝓞 F) : F) = (k : F) * y := by
          calc ((y₀ * k : 𝓞 F) : F) = (algebraMap (𝓞 F) F y₀) * (algebraMap (𝓞 F) F k) :=
              map_mul (algebraMap (𝓞 F) F) y₀ k
            _ = y * (k : F) := by rw [hy₀]
            _ = (k : F) * y := mul_comm _ _
        rw [hy_eq, ← mul_assoc]
      rw [htr]; apply mul_left_cancel₀ hpi; rw [hm]; ring
    exact ⟨m, by simpa [Algebra.traceForm_apply] using (by exact_mod_cast hm' : Algebra.trace ℚ F _ = (m : ℚ)).symm⟩
  have hax_mem : a / (N₂ : F) + x_ξ ∈ (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have hz_dual : (4 * ep.e / c) * (a / (N₂ : F) + x_ξ) ∈
        FractionalIdeal.dual ℤ ℚ (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (by simpa using h𝔡₂_ne)).mpr fun y hy ↦ ?_
      obtain ⟨k, hk, hyk⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      rw [← hyk]
      simpa [Algebra.traceForm_apply, mul_assoc] using
        (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp (hξ_dual k hk)
          1 (FractionalIdeal.one_mem_one _)
    rw [FractionalIdeal.dual_eq_mul_inv, mul_comm] at hz_dual
    have hmul : (FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 * ep.e / c) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (a / (N₂ : F) + x_ξ) ≤
        (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 * ep.e / c) * (a / (N₂ : F) + x_ξ)) ≤
          (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        FractionalIdeal.spanSingleton_le_iff_mem.mpr hz_dual
      have h2 := mul_le_mul' h1 (le_rfl : (FractionalIdeal.dual ℤ ℚ 1)⁻¹ ≤ _)
      rw [mul_assoc, mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one] at h2
      simpa [map_mul, mul_assoc, mul_comm, mul_left_comm] using h2
    rw [hfac_eq] at hmul
    have hmul2 := mul_le_mul' (le_rfl : (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ _) hmul
    have hL : (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          ((𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (a / (N₂ : F) + x_ξ)) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (a / (N₂ : F) + x_ξ) := by
      have hd_nz : (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using h𝔡₂_ne
      have hn_nz : (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using h𝔫₂_ne
      calc _ = ((𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            ((𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (a / (N₂ : F) + x_ξ) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hd_nz, inv_mul_cancel₀ hn_nz, one_mul, one_mul]
    have hR : (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ = (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have hd_nz : (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using h𝔡₂_ne
      calc _ = ((𝔡₂ : FractionalIdeal (𝓞 F)⁰ F) * (𝔡₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hd_nz, one_mul]
    rw [hL, hR] at hmul2
    exact hmul2 (FractionalIdeal.mem_spanSingleton_self _ _)
  have hv_add_a_mem : v + a ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha1
    have hva_int : v + a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      dsimp only [a]; rw [← hv₁, ← ha₀]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨v₁ + a₀, by simp⟩
    have hdvd : Ideal.absNorm 𝔫.1 ∣ N₂ := by
      dsimp only [N₂, extEvenLevel]; exact ⟨8 * (8 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs), by ring⟩
    have hN2_𝔫 : (N₂ : F) ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨q_n, hq_n⟩ := hdvd
      have h1 : ((Ideal.absNorm 𝔫.1 : 𝓞 F) : F) ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (FractionalIdeal.mem_coeIdeal _).mpr ⟨Ideal.absNorm 𝔫.1, Ideal.absNorm_mem 𝔫.1, rfl⟩
      have hmulN : (N₂ : F) = ((q_n : 𝓞 F) : F) * ((Ideal.absNorm 𝔫.1 : 𝓞 F) : F) := by
        push_cast [hq_n]; ring
      rw [hmulN, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ h1
    have hva_frac : v + a ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      rw [show v + a = (N₂ : F) * (a / (N₂ : F) + x_ξ) by dsimp only [v]; field_simp [hN2F]; ring]
      exact FractionalIdeal.mul_mem_mul hN2_𝔫 hax_mem
    have hmul_𝔫₂ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (v + a) * (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) ≤
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr hva_frac)
        (le_rfl : (𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ _)
      rw [mul_assoc, inv_mul_cancel₀ (by simpa using h𝔫₂_ne), mul_one] at h1; exact h1
    have hmul_𝔫 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (v + a) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr hva_int)
        (le_rfl : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ _)
      rwa [one_mul] at h1
    have h1 : (1 : 𝓞 F) ∈ 𝔫₂ ⊔ 𝔫.1 := by rw [hcopn]; exact Submodule.mem_top
    obtain ⟨x₂, hx₂, x₁, hx₁, hx_eq⟩ := Submodule.mem_sup.mp h1
    have hva_mul : v + a = (v + a) * (x₂ : F) + (v + a) * (x₁ : F) := by
      have hx_F : (x₂ : F) + (x₁ : F) = 1 := by exact_mod_cast hx_eq
      calc v + a = (v + a) * 1 := (mul_one _).symm
        _ = (v + a) * ((x₂ : F) + (x₁ : F)) := by rw [hx_F]
        _ = _ := mul_add _ _ _
    rw [hva_mul]
    exact Submodule.add_mem _ (hmul_𝔫₂ (FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self _ _) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x₂, hx₂, rfl⟩)))
      (hmul_𝔫 (FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self _ _) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x₁, hx₁, rfl⟩)))
  have hv₁' : ((v₁ : 𝓞 F) : F) = v := hv₁
  let w₁ : (𝓞 F)ˣ := -v₁⁻¹
  have hw1_F : ((w₁ : 𝓞 F) : F) = -v⁻¹ := by
    simp only [w₁, Units.val_neg, map_neg]; rw [map_units_inv, show (algebraMap (𝓞 F) F) ↑v₁ = v from hv₁]
  have hsc_mul (i j : Fin 2) :
      ((scUnit w₁ * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
        ((w₁ : 𝓞 F) : F) * (γ : Matrix (Fin 2) (Fin 2) F) i j := by
    change ((scUnit w₁ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) i j = _
    rw [scUnit_coe]; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨w₁, (mem_Gamma_iff P 𝔫 cl).mpr ⟨(GL2Plus F).mul_mem (scUnit_mem_GL2Plus w₁) hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsc_mul, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ ha1
  · rw [hsc_mul, ← Algebra.smul_def]
    have hb' : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * 1 :=
      (mul_le_mul' le_rfl (FractionalIdeal.coeIdeal_le_one (I := (1 : (Ideal (𝓞 F))⁰).1))) hb1
    rw [mul_one] at hb'; exact Submodule.smul_mem _ _ hb'
  · rw [hsc_mul, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hc_mem
  · rw [hsc_mul, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hd1
  · rw [hsc_mul, hw1_F]
    have hv0 : v ≠ 0 := by rw [← hv₁]; exact (map_ne_zero_iff (algebraMap (𝓞 F) F)
      (FaithfulSMul.algebraMap_injective _ _)).mpr v₁.ne_zero
    have hid : (-v⁻¹) * d - 1 = (-(v⁻¹) ^ 2) * (d * (v + a) - b * c) := by
      have hv2 : a * d - b * c = v ^ 2 := hdet_eq.trans hv_sq.symm
      calc (-v⁻¹) * d - 1 = (-(v⁻¹) ^ 2) * (v ^ 2 + d * v) := by field_simp [hv0]; ring
        _ = (-(v⁻¹) ^ 2) * (d * (v + a) - b * c) := by rw [← hv2]; ring
    rw [hid]
    have hbc_mem : b * c ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hb' : b ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
        have h := (mul_le_mul' le_rfl (FractionalIdeal.coeIdeal_le_one (I := (1 : (Ideal (𝓞 F))⁰).1))) hb1
        rwa [mul_one] at h
      have h1 := FractionalIdeal.mul_mem_mul hb' hc_mem
      rwa [← mul_assoc, mul_inv_cancel₀ (periodIdeal P cl).ne_zero, one_mul] at h1
    have h1 : -(v⁻¹) ^ 2 = ((-v₁⁻¹ ^ 2 : (𝓞 F)) : F) := by
      simp only [map_neg, map_pow]; rw [map_units_inv, show (algebraMap (𝓞 F) F) ↑v₁ = v from hv₁]
    have hdv : d * (v + a) ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨d₀, hd₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hd1
      dsimp only [d]; rw [← hd₀, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hv_add_a_mem
    have hsub := Submodule.sub_mem _ hdv hbc_mem
    rw [h1, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hsub
  · refine ⟨w₁ ^ 2 * u₀, Units.ext ?_⟩
    simp only [Units.coe_map, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      scUnit_det, ← hdet_u]; rfl

/-- Full containment `(pkg_fn hF P 𝔫 cl).Γ₀ ≤ Scalar((𝓞 F)ˣ) · Gamma P 𝔫 cl`. -/
theorem gamma0_le_units_mul_gamma (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀) :
    ∃ v : (𝓞 F)ˣ, scUnit v * γ ∈ Gamma P 𝔫 cl := by
  by_cases hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · exact gamma_mem_of_c_zero P 𝔫 cl ((pkg_fn hF P 𝔫 cl).hΓ₀G hγ) hc
  · exact step_c_c_ne_zero hF P 𝔫 cl hγ hc

/-- For any even weight `W`, `Gamma P 𝔫 cl`-invariance implies `(pkg_fn hF P 𝔫 cl).Γ₀`-invariance. -/
theorem slash_even_of_mem_gamma0 (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {W : ℤ} (hW : Even W) {φ : HilbertHalfSpace F → ℂ}
    (hφ : ∀ γ' ∈ Gamma P 𝔫 cl, slash W γ' φ = φ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀) :
    slash W γ φ = φ := by
  obtain ⟨v, hv⟩ := gamma0_le_units_mul_gamma hF P 𝔫 cl hγ
  have h1 := hφ (scUnit v * γ) hv
  have hγ_pos : γ ∈ GL2Plus F := ((pkg_fn hF P 𝔫 cl).hΓ₀G hγ).1
  rw [slash_mul W (scUnit_mem_GL2Plus v) hγ_pos, slash_even_scUnit hW v] at h1
  exact h1

end Factoring

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
