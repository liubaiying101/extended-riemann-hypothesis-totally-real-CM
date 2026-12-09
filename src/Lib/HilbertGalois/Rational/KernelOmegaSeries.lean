module

public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelOmegaMAutomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Convergence, exponential `τ`-decay, and `z`-automorphy of `Ω(z; τ)` and `Ω^c(z; τ)`

* `summable_and_exp_bound_kernelOmegaOnC`: uniform absolute convergence and exponential decay
  `‖Ω(z; τ)‖ ≤ C * exp(-2π Im τ)` for `z ∈ kernelBox d R δ` and `ε ≤ Im τ`.
* `summable_norm_kernelOmega_and_conj`: pointwise absolute summability of `kernelOmega` and
  `kernelOmegaConj` on `ℍ² × ℍ`.
* `norm_kernelOmegaConj_exp_bound`: exponential decay `‖Ω^c(z; τ)‖ ≤ C * exp(-2π Im τ)` for fixed
  `z ∈ ℍ²` and `ε ≤ Im τ`.
* `kernelOmega_slash_gamma0`: `slash k γ (fun z ↦ kernelOmega d k 𝔫 ψ z τ) z = χ_ψ(N δ) · Ω(z; τ)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private theorem norm_exp_two_pi_I_mul_re {m : ℕ} (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖ =
      Real.exp (-2 * Real.pi * τ.im) * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ).re =
      -2 * Real.pi * τ.im + -2 * Real.pi * (m : ℝ) * τ.im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat]
    push_cast
    ring
  rw [hre, Real.exp_add]

private theorem exists_exp_majorant_bound {k : ℕ} (hk3 : 3 ≤ k) {C₀ ε : ℝ}
    (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ → ℂ),
      (∀ m : ℕ, ‖c m‖ ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) →
      ∀ τ : ℂ, ε ≤ τ.im →
        Summable (fun m : ℕ ↦
          ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * c m *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖) ∧
        (∑' m : ℕ,
          ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * c m *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖) ≤
          C * Real.exp (-2 * Real.pi * τ.im) := by
  let r : ℝ := Real.exp (-2 * Real.pi * ε)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_geom : Summable (fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg hr_pos.le] using hr_lt)
  have hsum_shift : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1)) :=
    (summable_nat_add_iff 1).2 hsum_geom
  have hsum_maj : Summable (fun m : ℕ ↦ C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m)) := by
    have h := hsum_shift.mul_left (C₀ * r⁻¹)
    refine h.congr fun m ↦ ?_
    rw [pow_succ']
    field_simp [hr_pos.ne']
  refine ⟨∑' m : ℕ, C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m), ?_, fun c hc τ hτ ↦ ?_⟩
  · have h0 : C₀ * (((0 + 1 : ℕ) : ℝ) ^ k * r ^ 0) ≤
        ∑' m : ℕ, C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m) :=
      hsum_maj.le_tsum 0 fun m _ ↦ by positivity
    have h0pos : 0 < C₀ * (((0 + 1 : ℕ) : ℝ) ^ k * r ^ 0) := by simp [hC₀]
    linarith
  · have hterm : ∀ m : ℕ,
        ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * c m *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖ ≤
          Real.exp (-2 * Real.pi * τ.im) * (C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m)) := by
      intro m
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_exp_two_pi_I_mul_re]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hrpow : ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      rw [Real.rpow_one] at hrpow
      have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖c m‖ ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ k := by
        calc ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖c m‖
            ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hc m) (by positivity)
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (C₀ * ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hC₀.le) (by positivity)
          _ = C₀ * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ)) := by ring
          _ = C₀ * ((m + 1 : ℕ) : ℝ) ^ k := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hexp_le : Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) ≤ r ^ m := by
        rw [show r ^ m = Real.exp ((m : ℝ) * (-2 * Real.pi * ε)) from
          (Real.exp_natCast_mul m (-2 * Real.pi * ε)).symm]
        apply Real.exp_le_exp.mpr
        have hle : (2 * Real.pi * (m : ℝ)) * ε ≤ (2 * Real.pi * (m : ℝ)) * τ.im :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
        linarith
      calc ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖c m‖ *
            (Real.exp (-2 * Real.pi * τ.im) * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im))
          ≤ (C₀ * ((m + 1 : ℕ) : ℝ) ^ k) * (Real.exp (-2 * Real.pi * τ.im) * r ^ m) :=
            mul_le_mul hpow_le
              (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = Real.exp (-2 * Real.pi * τ.im) * (C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m)) := by ring
    have hs_norm : Summable (fun m : ℕ ↦
        ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * c m *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖) :=
      (hsum_maj.mul_left (Real.exp (-2 * Real.pi * τ.im))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hterm
    refine ⟨hs_norm, ?_⟩
    calc (∑' m : ℕ,
          ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * c m *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖)
        ≤ ∑' m : ℕ, Real.exp (-2 * Real.pi * τ.im) * (C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m)) :=
          hs_norm.tsum_le_tsum hterm (hsum_maj.mul_left _)
      _ = (∑' m : ℕ, C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ m)) * Real.exp (-2 * Real.pi * τ.im) := by
          rw [tsum_mul_left, mul_comm]

private lemma mem_kernelBox_of_halfSpace {d : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)]
    (z : HilbertHalfSpace (realQuadField d)) :
    ∃ R δ : ℝ, 0 < δ ∧ (fun w ↦ (z w : ℂ)) ∈ kernelBox d R δ := by
  let w₁ := realQuadPosPlace d
  let w₂ := realQuadNegPlace d
  let δ := min (z w₁).im (z w₂).im
  let R := max (max |(z w₁ : ℂ).re| (z w₁).im) (max |(z w₂ : ℂ).re| (z w₂).im)
  refine ⟨R, δ, lt_min (z w₁).im_pos (z w₂).im_pos, fun w ↦ ?_⟩
  have hw : w ∈ ({w₁, w₂} : Finset (InfinitePlace (realQuadField d))) := by
    rw [← (realQuad_places_univ hd).2]
    exact Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), min_le_left _ _,
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  · exact ⟨le_trans (le_max_left _ _) (le_max_right _ _), min_le_right _ _,
      le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- Uniform convergence and exponential `τ`-decay of `kernelOmegaOnC` on `kernelBox d R δ × {Im τ ≥ ε}`. -/
theorem summable_and_exp_bound_kernelOmegaOnC {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {R δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ kernelBox d R δ, ∀ τ : ℂ, ε ≤ τ.im →
        Summable (fun m : ℕ ↦
          ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaMOnC d k 𝔫 ψ (m + 1) z *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖) ∧
        ‖kernelOmegaOnC d k 𝔫 ψ z τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  obtain ⟨C₀, hC₀, hbox⟩ := (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).2 hδ
  obtain ⟨C, hC, hmaj⟩ := exists_exp_majorant_bound hk3 hC₀ hε
  refine ⟨C, hC, fun z hz τ hτ ↦ ?_⟩
  obtain ⟨hs, hle⟩ := hmaj (fun m ↦ kernelOmegaMOnC d k 𝔫 ψ (m + 1) z)
    (fun m ↦ hbox (Nat.succ_pos m) z hz) τ hτ
  refine ⟨hs, ?_⟩
  exact (norm_tsum_le_tsum_norm hs).trans hle

/-- Pointwise absolute summability of `kernelOmega` and `kernelOmegaConj` on `ℍ² × ℍ`. -/
theorem summable_norm_kernelOmega_and_conj {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) :
    Summable (fun m : ℕ ↦
      ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) z *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖) ∧
    Summable (fun m : ℕ ↦
      ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * starRingEnd ℂ (kernelOmegaM d k 𝔫 ψ (m + 1) z) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖) := by
  obtain ⟨R, δ, hδ, hz⟩ := mem_kernelBox_of_halfSpace (Fact.out : d.Prime) z
  obtain ⟨_, _, hbound⟩ := summable_and_exp_bound_kernelOmegaOnC (R := R) hd8 hk3 𝔫 ψ hδ τ.im_pos
  have hs : Summable (fun m : ℕ ↦
      ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) z *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖) :=
    (hbound _ hz (τ : ℂ) le_rfl).1
  refine ⟨hs, hs.congr fun m ↦ ?_⟩
  simp only [norm_mul, Complex.norm_conj]

/-- Exponential decay of `Ω^c(z; τ)` as `Im τ → ∞` (for fixed `z ∈ ℍ²` and `ε ≤ Im τ`). -/
theorem norm_kernelOmegaConj_exp_bound {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℂ, ε ≤ τ.im →
      ‖kernelOmegaConjOnC d k 𝔫 ψ z τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  obtain ⟨R, δ, hδ, hz⟩ := mem_kernelBox_of_halfSpace (Fact.out : d.Prime) z
  obtain ⟨C₀, hC₀, hbox⟩ := (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).2 (R := R) hδ
  obtain ⟨C, hC, hmaj⟩ := exists_exp_majorant_bound hk3 hC₀ hε
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have hcoeff : ∀ m : ℕ, ‖starRingEnd ℂ (kernelOmegaM d k 𝔫 ψ (m + 1) z)‖ ≤
      C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    intro m
    rw [Complex.norm_conj]
    exact hbox (Nat.succ_pos m) _ hz
  obtain ⟨hs, hle⟩ := hmaj (fun m ↦ starRingEnd ℂ (kernelOmegaM d k 𝔫 ψ (m + 1) z)) hcoeff τ hτ
  exact (norm_tsum_le_tsum_norm hs).trans hle

/-- Weight-`k` automorphy of `z ↦ Ω(z; τ)` under `γ ∈ Γ₀(N d 𝓞_K)_1` with lower-right entry
`δ ∈ 𝓞 K_d` (`P'.t 1 = 1`). -/
theorem kernelOmega_slash_gamma0 {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1)
    (δ : 𝓞 (realQuadField d))
    (h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d))
    (τ : UpperHalfPlane) (z : HilbertHalfSpace (realQuadField d)) :
    slash (k : ℤ) γ (fun w ↦ kernelOmega d k 𝔫 ψ w τ) z =
      ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelOmega d k 𝔫 ψ z τ := by
  have hs_gz : Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) (γ • z) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) :=
    (summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ (γ • z) τ).1.of_norm
  have hs_z : Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) z *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) :=
    (summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ z τ).1.of_norm
  rw [slash, kernelOmega, kernelOmega, ← hs_gz.tsum_mul_left, ← hs_z.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hslash := kernelOmegaM_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hγ δ h11 (Nat.succ_pos m) z
  rw [slash] at hslash
  calc automorphyFactor (k : ℤ) γ z *
        (((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) (γ • z) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)))
      = ((m + 1 : ℕ) : ℂ) ^ (k - 1) *
          (automorphyFactor (k : ℤ) γ z * kernelOmegaM d k 𝔫 ψ (m + 1) (γ • z)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)) := by ring
    _ = ((m + 1 : ℕ) : ℂ) ^ (k - 1) *
          (ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
            kernelOmegaM d k 𝔫 ψ (m + 1) z) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)) := by rw [hslash]
    _ = ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          (((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) z *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) := by ring

end Lib.HilbertGalois.Rational
