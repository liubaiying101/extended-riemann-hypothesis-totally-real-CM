module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertGalois.Rational.KernelLiftSeries
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelZeroFourier
import Lib.HilbertGalois.Rational.QuadGaussSumSign
import Lib.HilbertGalois.Rational.TsumHolomorphic
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Holomorphy, `Γ₀`-automorphy, cuspidality, and `bcCoeff` Fourier coefficients of `I(g)`

* `kernelLiftConst_ne_zero`: `C₁ ≠ 0` for `d` prime, `d % 8 = 1`, `d ∤ N`, `3 ≤ k`.
* `isHolomorphic_kernelLiftFun`: holomorphy of `kernelLiftFun d k 𝔫 ψ g` on `ℍ²`.
* `kernelLiftFun_slash_gamma0`: weight-`k` `Γ₀(N d 𝓞_K)_1`-automorphy with character `χ_ψ ∘ N`.
* `tendsto_kernelLiftFun_atImInfty`: cuspidal decay `kernelLiftFun d k 𝔫 ψ g z → 0` at `∞`.
* `fourierCoeff_kernelLiftFun`: exact `ν`-th Fourier coefficient for every `ν ∈ 𝓞 K_d` (`0` at `ν = 0`).
* `fourierCoeff_kernelLiftFun_eq_bcCoeff`: exact match `C₁ · bcCoeff d k ε (ratCoeff P k g) 𝔪`
  for every principal ideal `𝔪 = (ν)` with `ν ≫ 0` (`C₂ = 0`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois.Rational

private lemma norm_eF_eq {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (b : realQuadField d) (z : HilbertHalfSpace (realQuadField d)) :
    ‖eF b z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b * (z w).im) := by
  simp only [eF, Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im, Finset.mul_sum]

/-- Unconditional nonvanishing of the global lift constant `C₁ = kernelLiftConst d k 𝔫 ψ`. -/
theorem kernelLiftConst_ne_zero {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    kernelLiftConst d k 𝔫 ψ ≠ 0 := by
  have _ := hk3
  unfold kernelLiftConst
  exact mul_ne_zero (kernelFourierConst_ne_zero hd8 𝔫 hdN ψ)
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))))

/-- Holomorphy of the Saito–Shintani theta-kernel lift `I(g)` on `ℍ²`. -/
theorem isHolomorphic_kernelLiftFun {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    IsHolomorphic (kernelLiftFun d k 𝔫 ψ g) := by
  let PosNu := { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) }
  let a : PosNu → ℂ := fun ν ↦
    kernelLiftConst d k 𝔫 ψ *
      ∑ r ∈ kernelDivisors d ν.1,
        kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          ratCoeff ratPolarization (k : ℤ) g ((realQuadNorm d ν.1).natAbs / r ^ 2)
  let f : PosNu → (InfinitePlace (realQuadField d) → ℂ) → ℂ := fun ν z ↦
    a ν * Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace (realQuadField d), (realEmb w (ν.1 : realQuadField d) : ℂ) * z w)
  let L : PosNu → (InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ := fun ν ↦
    (2 * Real.pi * Complex.I) • ∑ w : InfinitePlace (realQuadField d),
      (realEmb w (ν.1 : realQuadField d) : ℂ) • ContinuousLinearMap.proj (R := ℂ) w
  let f' : PosNu → (InfinitePlace (realQuadField d) → ℂ) →
      (InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ := fun ν z ↦ f ν z • L ν
  have hcongr : Set.EqOn
      (fun z : InfinitePlace (realQuadField d) → ℂ ↦
        kernelLiftFun d k 𝔫 ψ g fun w ↦ UpperHalfPlane.ofComplex (z w))
      (fun z ↦ ∑' ν : PosNu, f ν z) (halfSpaceSet (realQuadField d)) := by
    intro z hz
    let zH : HilbertHalfSpace (realQuadField d) := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hofC : ∀ w, (zH w : ℂ) = z w := fun w ↦ by
      change (UpperHalfPlane.ofComplex (z w) : ℂ) = z w
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
    have hsum := hasSum_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd ratPolarization P' ht1 hg zH
    change kernelLiftFun d k 𝔫 ψ g zH = _
    rw [← hsum.tsum_eq]
    exact tsum_congr fun ν ↦ by simp only [f, a, eF, hofC]
  refine DifferentiableOn.congr
    (differentiableOn_tsum_of_local_ball_bound (f := f) (f' := f') ?_) hcongr
  intro z₀ hz₀
  obtain ⟨w_min, -, hw_min⟩ := Finset.exists_min_image Finset.univ
    (fun w : InfinitePlace (realQuadField d) ↦ (z₀ w).im) ⟨realQuadPosPlace d, Finset.mem_univ _⟩
  have hpos : 0 < (z₀ w_min).im := hz₀ w_min
  let r : ℝ := (z₀ w_min).im / 2
  let δ : ℝ := r / 2
  have hr : 0 < r := half_pos hpos
  have hδ : 0 < δ := half_pos hr
  have hδ_eq : δ = r / 2 := rfl
  obtain ⟨M, hM_sum, hM_bd⟩ := summable_norm_kernelLift_qseries hd8 hk3 𝔫 ψ ratPolarization hg hδ
  have him_ball : ∀ z ∈ Metric.ball z₀ r, ∀ w, r ≤ (z w).im := fun z hz w ↦ by
    have hnorm : ‖z w - z₀ w‖ < r :=
      (norm_le_pi_norm (z - z₀) w).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have him : |(z w - z₀ w).im| < r := (Complex.abs_im_le_norm _).trans_lt hnorm
    have hmin : (z₀ w_min).im ≤ (z₀ w).im := hw_min w (Finset.mem_univ w)
    have hsub : (z w).im - (z₀ w).im = (z w - z₀ w).im := (Complex.sub_im _ _).symm
    have hr_eq : r = (z₀ w_min).im / 2 := rfl
    linarith [(abs_lt.mp him).1, hsub]
  refine ⟨r, hr, M, fun ν ↦ (2 / r) * M ν, hM_sum, hM_sum.mul_left (2 / r), ?_, ?_, ?_⟩
  · intro ν z _
    have hL : HasFDerivAt (fun z' : InfinitePlace (realQuadField d) → ℂ ↦
        2 * Real.pi * Complex.I * ∑ w, (realEmb w (ν.1 : realQuadField d) : ℂ) * z' w) (L ν) z :=
      (L ν).hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' ↦ by
        simp [L, Finset.mul_sum])
    exact ((hL.cexp).const_mul (a ν)).congr_fderiv (by ext v; simp [f', f, L]; ring)
  · intro ν z hz
    let zH : HilbertHalfSpace (realQuadField d) := fun w ↦ ⟨z w, lt_of_lt_of_le hr (him_ball z hz w)⟩
    have hzH : ∀ w, δ ≤ (zH w).im := fun w ↦ by
      change δ ≤ (z w).im; linarith [him_ball z hz w, hδ_eq]
    simpa [f, a, eF, zH] using hM_bd zH hzH ν
  · intro ν z hz
    let z_half : HilbertHalfSpace (realQuadField d) :=
      fun w ↦ ⟨(((z w).im / 2 : ℝ) : ℂ) * Complex.I, by
        have him_w : r ≤ (z w).im := him_ball z hz w
        simp [Complex.mul_im]; linarith⟩
    have hzim (w) : (z_half w).im = (z w).im / 2 := by dsimp [z_half]; simp [Complex.mul_im]
    have hz_half : ∀ w, δ ≤ (z_half w).im := fun w ↦ by
      rw [hzim]; linarith [him_ball z hz w, hδ_eq]
    have hM_half : ‖a ν‖ * ‖eF (ν.1 : realQuadField d) z_half‖ ≤ M ν := by
      simpa [a, norm_mul] using hM_bd z_half hz_half ν
    have hM_nn : 0 ≤ M ν := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hM_half
    let S : ℝ := ∑ w : InfinitePlace (realQuadField d), realEmb w (ν.1 : realQuadField d)
    have hnorm_f : ‖f ν z‖ ≤ M ν * Real.exp (-Real.pi * r * S) := by
      have heF_half : ‖eF (ν.1 : realQuadField d) z_half‖ =
          Real.exp (-Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) := by
        rw [norm_eF_eq]; congr 1
        simp_rw [hzim, show ∀ w, realEmb w (ν.1 : realQuadField d) * ((z w).im / 2) =
          realEmb w (ν.1 : realQuadField d) * (z w).im / 2 from fun _ ↦ by ring, ← Finset.sum_div]
        ring
      have heF_z : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ w, (realEmb w (ν.1 : realQuadField d) : ℂ) * z w)‖ =
          Real.exp (-2 * Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) := by
        simpa [eF] using norm_eF_eq (ν.1 : realQuadField d)
          (fun w ↦ ⟨z w, lt_of_lt_of_le hr (him_ball z hz w)⟩)
      have hexp_eq : Real.exp (-2 * Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) =
          Real.exp (-Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) *
            Real.exp (-Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_le : Real.exp (-Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) ≤
          Real.exp (-Real.pi * r * S) := by
        apply Real.exp_le_exp.mpr
        have hle : r * S ≤ ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun w _ ↦ by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (him_ball z hz w)
              (NumberField.isTotallyPositive_iff.mp ν.2 w (NumberField.IsTotallyReal.isReal w)).le
        nlinarith [Real.pi_pos]
      calc ‖f ν z‖ = (‖a ν‖ * ‖eF (ν.1 : realQuadField d) z_half‖) *
              Real.exp (-Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * (z w).im) := by
            dsimp [f]; rw [norm_mul, heF_z, hexp_eq, heF_half]; ring
        _ ≤ M ν * Real.exp (-Real.pi * r * S) :=
            mul_le_mul hM_half hexp_le (Real.exp_pos _).le hM_nn
    have hnorm_L : ‖L ν‖ ≤ 2 * Real.pi * S := by
      dsimp [L]
      rw [norm_smul, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)) (by positivity)
      have hw_nn : 0 ≤ realEmb w (ν.1 : realQuadField d) :=
        (NumberField.isTotallyPositive_iff.mp ν.2 w (NumberField.IsTotallyReal.isReal w)).le
      have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) w‖ ≤ (1 : ℝ) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) w).opNorm_le_bound zero_le_one fun v ↦ by
          simpa using norm_le_pi_norm v w
      rw [norm_smul, Real.norm_of_nonneg hw_nn]
      exact mul_le_of_le_one_right hw_nn hproj
    have hte : (Real.pi * r * S) * Real.exp (-(Real.pi * r * S)) ≤ 1 := by
      have h1 : Real.pi * r * S ≤ Real.exp (Real.pi * r * S) := by linarith [Real.add_one_le_exp (Real.pi * r * S)]
      calc (Real.pi * r * S) * Real.exp (-(Real.pi * r * S))
          ≤ Real.exp (Real.pi * r * S) * Real.exp (-(Real.pi * r * S)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖f' ν z‖ = ‖f ν z‖ * ‖L ν‖ := by dsimp [f']; exact norm_smul _ _
      _ ≤ (M ν * Real.exp (-Real.pi * r * S)) * (2 * Real.pi * S) :=
          mul_le_mul hnorm_f hnorm_L (norm_nonneg _) (mul_nonneg hM_nn (Real.exp_pos _).le)
      _ = (2 / r * M ν) * ((Real.pi * r * S) * Real.exp (-(Real.pi * r * S))) := by field_simp [hr.ne']
      _ ≤ 2 / r * M ν := mul_le_of_le_one_right (mul_nonneg (by positivity) hM_nn) hte

/-- Weight-`k` automorphy of `I(g)` under `Γ₀(N d 𝓞_K)_1` with character `χ_ψ(N δ)`. -/
theorem kernelLiftFun_slash_gamma0 {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1)
    (δ : 𝓞 (realQuadField d))
    (h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d))
    (g : AdelicFn ℚ) (z : HilbertHalfSpace (realQuadField d)) :
    slash (k : ℤ) γ (kernelLiftFun d k 𝔫 ψ g) z =
      ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelLiftFun d k 𝔫 ψ g z := by
  unfold slash kernelLiftFun peterssonGamma0
  rw [UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def]
  unfold UpperHalfPlane.petersson
  rw [← integral_const_mul, ← integral_const_mul]
  refine congrArg (fun φ : UpperHalfPlane → ℂ ↦ ∫ τ in gamma0FundDom (Ideal.absNorm 𝔫.1), φ τ) (funext fun τ ↦ ?_)
  let τ' : UpperHalfPlane := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩
  have h1 := conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ (γ • z) τ
  have h2 := conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ z τ
  have hs := kernelOmega_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hγ δ h11 τ' z
  rw [slash] at hs
  calc automorphyFactor (k : ℤ) γ z *
        (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ • z) τ) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ))
      = (automorphyFactor (k : ℤ) γ z * kernelOmega d k 𝔫 ψ (γ • z) τ') *
          ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ) := by rw [h1]; ring
    _ = (ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          kernelOmega d k 𝔫 ψ z τ') * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ) := by rw [hs]
    _ = ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)) := by
        rw [h2]; ring

/-- Cuspidal decay `I(g)(z) → 0` as `Im z_w → ∞` at both real places of `K_d`. -/
theorem tendsto_kernelLiftFun_atImInfty {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    Tendsto (kernelLiftFun d k 𝔫 ψ g) Lib.HilbertModularForms.atImInfty (𝓝 0) := by
  have hd : d.Prime := Fact.out
  obtain ⟨M, hM_sum, hM_bd⟩ := summable_norm_kernelLift_qseries hd8 hk3 𝔫 ψ ratPolarization hg zero_lt_one
  have htend : Tendsto (fun Y : ℝ ↦ (∑' ν, M ν) * Real.exp (-4 * Real.pi * (Y - 1))) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp <| Filter.Tendsto.const_mul_atTop_of_neg
      (show -4 * Real.pi < 0 by linarith [Real.pi_pos]) (tendsto_id.atTop_add tendsto_const_nhds)).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hε)
  let Y : ℝ := max 1 Y₀
  rw [Filter.Eventually, Lib.HilbertModularForms.atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici Y,
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop Y, fun z hz ↦ ?_⟩
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hzY : ∀ w, Y ≤ (z w).im := fun w ↦ hz w (Set.mem_univ w)
  have hsum := hasSum_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd ratPolarization P' ht1 hg z
  have hbd : ∀ ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) },
      ‖(kernelLiftConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν.1,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              ratCoeff ratPolarization (k : ℤ) g ((realQuadNorm d ν.1).natAbs / r ^ 2)) *
        eF (ν.1 : realQuadField d) z‖ ≤ M ν * Real.exp (-4 * Real.pi * (Y - 1)) := fun ν ↦ by
    have h1 := hM_bd (fun _ ↦ UpperHalfPlane.I) (fun _ ↦ by simp) ν
    have htr : 2 ≤ ∑ w : InfinitePlace (realQuadField d), realEmb w (ν.1 : realQuadField d) := by
      obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
      rw [show (∑ w, realEmb w (ν.1 : realQuadField d)) = ∑ w ∈ Finset.univ, _ from rfl,
        huniv, Finset.sum_pair hne]
      have hp1 : 0 < realEmb (realQuadPosPlace d) (ν.1 : realQuadField d) :=
        NumberField.isTotallyPositive_iff.mp ν.2 _ (NumberField.IsTotallyReal.isReal _)
      have hp2 : 0 < realEmb (realQuadNegPlace d) (ν.1 : realQuadField d) :=
        NumberField.isTotallyPositive_iff.mp ν.2 _ (NumberField.IsTotallyReal.isReal _)
      have hq : (0 : ℚ) < Algebra.norm ℚ (ν.1 : realQuadField d) := by
        rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, realQuad_norm_eq_mul_embs hd]; exact mul_pos hp1 hp2
      have hpos_int : 0 < Algebra.norm ℤ ν.1 := by
        exact_mod_cast (by rwa [← Algebra.coe_norm_int] at hq : ((0 : ℤ) : ℚ) < ((Algebra.norm ℤ ν.1 : ℤ) : ℚ))
      have hmul : (1 : ℝ) ≤ realEmb (realQuadPosPlace d) (ν.1 : realQuadField d) *
          realEmb (realQuadNegPlace d) (ν.1 : realQuadField d) := by
        rw [← realQuad_norm_eq_mul_embs hd, ← Algebra.coe_norm_int]; exact_mod_cast hpos_int
      nlinarith [sq_nonneg (realEmb (realQuadPosPlace d) (ν.1 : realQuadField d) -
        realEmb (realQuadNegPlace d) (ν.1 : realQuadField d))]
    have heF_z : ‖eF (ν.1 : realQuadField d) z‖ =
        ‖eF (ν.1 : realQuadField d) (fun _ ↦ UpperHalfPlane.I)‖ *
          Real.exp (-2 * Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * ((z w).im - 1)) := by
      rw [norm_eF_eq, norm_eF_eq, ← Real.exp_add]; congr 1
      simp only [UpperHalfPlane.I_im, mul_one, mul_sub, Finset.sum_sub_distrib]; ring
    have hexp_le : Real.exp (-2 * Real.pi * ∑ w, realEmb w (ν.1 : realQuadField d) * ((z w).im - 1)) ≤
        Real.exp (-4 * Real.pi * (Y - 1)) := by
      apply Real.exp_le_exp.mpr
      have hsum_ge : 2 * (Y - 1) ≤ ∑ w, realEmb w (ν.1 : realQuadField d) * ((z w).im - 1) := by
        calc 2 * (Y - 1) ≤ (∑ w, realEmb w (ν.1 : realQuadField d)) * (Y - 1) :=
              mul_le_mul_of_nonneg_right htr (sub_nonneg.mpr hY1)
          _ = ∑ w, realEmb w (ν.1 : realQuadField d) * (Y - 1) := Finset.sum_mul ..
          _ ≤ ∑ w, realEmb w (ν.1 : realQuadField d) * ((z w).im - 1) :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (by linarith [hzY w])
                (NumberField.isTotallyPositive_iff.mp ν.2 w (NumberField.IsTotallyReal.isReal w)).le
      nlinarith [Real.pi_pos]
    rw [norm_mul, heF_z, ← mul_assoc, ← norm_mul]
    exact mul_le_mul h1 hexp_le (Real.exp_pos _).le ((norm_nonneg _).trans h1)
  have hle_tot : ‖kernelLiftFun d k 𝔫 ψ g z‖ ≤ (∑' ν, M ν) * Real.exp (-4 * Real.pi * (Y - 1)) := by
    have hsum_b := (hM_sum.mul_right (Real.exp (-4 * Real.pi * (Y - 1)))).hasSum
    simpa [tsum_mul_right] using hsum.norm_le_of_bounded hsum_b hbd
  simpa [dist_zero_right] using lt_of_le_of_lt hle_tot (hY₀ Y (le_max_right _ _))

/-- Exact Fourier coefficients of `I(g)` at every `ν ∈ 𝓞 K_d` (`0` unless `ν ≫ 0`). -/
theorem fourierCoeff_kernelLiftFun {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P : PolarizationData ℚ) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (ν : 𝓞 (realQuadField d)) :
    fourierCoeff (periodIdeal P' 1) (kernelLiftFun d k 𝔫 ψ g) (ν : realQuadField d) =
      if NumberField.IsTotallyPositive (ν : realQuadField d) then
        kernelLiftConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              ratCoeff P (k : ℤ) g ((realQuadNorm d ν).natAbs / r ^ 2)
      else 0 := by
  let I := periodIdeal P' 1
  let PosNu := { μ : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (μ : realQuadField d) }
  have : Countable PosNu := Function.Injective.countable
    (f := fun μ : PosNu ↦ dualEquiv I ⟨(μ.1 : realQuadField d), mem_dual_periodIdeal_one hd8 P' ht1 μ.1⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.coe_injective (congrArg
      (fun x : {x : realQuadField d // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦ x.1)
      ((dualEquiv I).injective h)))
  let a : PosNu → ℂ := fun μ ↦
    kernelLiftConst d k 𝔫 ψ *
      ∑ r ∈ kernelDivisors d μ.1,
        kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          ratCoeff P (k : ℤ) g ((realQuadNorm d μ.1).natAbs / r ^ 2)
  let term : PosNu → (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) → ℂ :=
    fun μ t ↦ a μ * (eF (μ.1 : realQuadField d) (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹)
  obtain ⟨M, hM_sum, hM_bd⟩ := summable_norm_kernelLift_qseries hd8 hk3 𝔫 ψ P hg zero_lt_one
  let C_ν : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d))
  have hbound : ∀ μ t, ‖term μ t‖ ≤ M μ * C_ν := fun μ t ↦ by
    have h1 : ‖a μ‖ * ‖eF (μ.1 : realQuadField d) (realLinComb I t)‖ ≤ M μ := by
      simpa [a, norm_mul] using hM_bd (realLinComb I t) (fun w ↦ by rw [← realLinCombAt_one, realLinCombAt_im]) μ
    have heF2 : ‖(eF (ν : realQuadField d) (realLinComb I t))⁻¹‖ = C_ν := by
      rw [norm_inv, ← realLinCombAt_one, norm_eF_realLinCombAt, ← Real.exp_neg]
      congr 1; simp [Finset.mul_sum]
    have heF12 : ‖eF (μ.1 : realQuadField d) (realLinComb I t) *
        (eF (ν : realQuadField d) (realLinComb I t))⁻¹‖ =
        ‖eF (μ.1 : realQuadField d) (realLinComb I t)‖ * C_ν := by rw [norm_mul, heF2]
    dsimp only [term]
    rw [norm_mul, heF12, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hint_p (μ : PosNu) : Integrable (term μ) (volume.restrict (unitCube I)) :=
    (integrableOn_fourierIntegrand I (isHolomorphic_eF _) _).const_mul _
  have hnorm_sum : Summable (fun μ : PosNu ↦ ∫ t in unitCube I, ‖term μ t‖) :=
    (hM_sum.mul_right C_ν).of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ norm_nonneg _)
      fun μ ↦ by
        have : IsFiniteMeasure (volume.restrict (unitCube I)) :=
          ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
        have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const (M μ * C_ν) : Integrable _ (volume.restrict (unitCube I)))
          (ae_of_all _ fun t ↦ hbound μ t)
        simpa only [integral_const, measureReal_def, Measure.restrict_apply_univ,
          volume_unitCube, ENNReal.toReal_one, smul_eq_mul, one_mul] using h1
  have hint_eq (t) : kernelLiftFun d k 𝔫 ψ g (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ =
      ∑' μ : PosNu, term μ t := by
    have hs := hasSum_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd P P' ht1 hg (realLinComb I t)
    rw [← hs.tsum_eq, ← hs.summable.tsum_mul_right]
    exact tsum_congr fun μ ↦ by simp only [term, a]; ring
  have hterm_int (μ : PosNu) : (∫ t in unitCube I, term μ t) =
      a μ * (if μ.1 = ν then 1 else 0) := by
    dsimp only [term]
    rw [integral_const_mul, ← fourierCoeff_of_mem_dual _ (mem_dual_periodIdeal_one hd8 P' ht1 ν),
      fourierCoeff_eF_periodIdeal_one hd8 P' ht1]
  rw [fourierCoeff_of_mem_dual _ (mem_dual_periodIdeal_one hd8 P' ht1 ν),
    setIntegral_congr_fun (show MeasurableSet (unitCube I) from MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun t _ ↦ hint_eq t,
    ← integral_tsum_of_summable_integral_norm hint_p hnorm_sum, tsum_congr hterm_int]
  split_ifs with hν_pos
  · exact (tsum_eq_single ⟨ν, hν_pos⟩ fun μ hμ ↦ by
      simp [show μ.1 ≠ ν from fun h ↦ hμ (Subtype.ext h)]).trans (by simp [a])
  · exact (tsum_congr fun μ ↦ by
      simp [show μ.1 ≠ ν from fun h ↦ hν_pos (h ▸ μ.2)]).trans tsum_zero

/-- Exact match with `C₁ · bcCoeff d k (kernelBCChar d 𝔫 ψ) (ratCoeff P k g) 𝔪` (`C₂ = 0`)
for every principal ideal `𝔪 = (ν)` with `ν ≫ 0`. -/
theorem fourierCoeff_kernelLiftFun_eq_bcCoeff {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P : PolarizationData ℚ) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ)
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) (ν : 𝓞 (realQuadField d))
    (hν_pos : NumberField.IsTotallyPositive (ν : realQuadField d))
    (h𝔪 : 𝔪.1 = Ideal.span {ν}) :
    fourierCoeff (periodIdeal P' 1) (kernelLiftFun d k 𝔫 ψ g) (ν : realQuadField d) =
      kernelLiftConst d k 𝔫 ψ *
        bcCoeff d k (kernelBCChar d 𝔫 ψ) (ratCoeff P (k : ℤ) g) 𝔪 := by
  rw [fourierCoeff_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd P P' ht1 hg ν]; simp only [hν_pos, ↓reduceIte]
  have hnorm : Ideal.absNorm 𝔪.1 = (realQuadNorm d ν).natAbs := by
    rw [h𝔪, Ideal.absNorm_span_singleton]; rfl
  have hdiv : kernelDivisors d ν = (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
      (fun r : ℕ ↦ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1) := by
    rw [hnorm]; ext r
    simp only [kernelDivisors, Finset.mem_filter, h𝔪, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_span_singleton]
  simp only [bcCoeff, hdiv, hnorm]

end Lib.HilbertGalois.Rational
