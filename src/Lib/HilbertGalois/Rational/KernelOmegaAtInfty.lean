module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelGammaCoords
import Lib.HilbertGalois.Rational.KernelMajorant
import Lib.HilbertGalois.Rational.KernelOmegaFourier
import Lib.HilbertGalois.Rational.KernelOmegaHolomorphic
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.KernelZeroFourier
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

/-!
# `atImInfty` boundedness and full Poincaré `z`-expansion of `conj(Ω^c(z; τ))`

* `conj_kernelOmegaConj_eq_kernelOmega`: `conj(Ω^c(z; τ)) = Ω(z; -conj(τ))`.
* `kernelOmega_isBigO_atImInfty`: `z ↦ Ω(z; τ)` is bounded as `Im z_w → ∞` (by monotonicity of
  `kernelPolyOnC_normSq_eq` in `y₁, y₂ ≥ 1` and horizontal `periodIdeal P' 1`-periodicity).
* `hasSum_conj_kernelOmegaConj_poincare`: convergent `z`-Fourier expansion of `conj(Ω^c(z; τ))`
  in terms of `conj(P_{N(ν)/r², N, χ_ψ}(τ))` on all of `ℍ² × ℍ` (via `hasSum_fourier` and
  `fourierCoeff_kernelOmegaConj_conj`).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- `conj(Ω^c(z; τ))` equals `Ω(z; -conj(τ))`, inheriting holomorphy and `Γ₀`-automorphy in `z`. -/
theorem conj_kernelOmegaConj_eq_kernelOmega {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) :
    starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ) =
      kernelOmega d k 𝔫 ψ z ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩ := by
  let _ := hd8; let _ := hk3
  unfold kernelOmegaConj kernelOmegaConjOnC kernelOmega
  rw [Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [map_mul, map_pow, map_natCast, map_ofNat, RingHomCompTriple.comp_apply,
    RingHom.id_apply, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  ring

private lemma isPeriodic_kernelOmega {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (τ : UpperHalfPlane) :
    IsPeriodic (periodIdeal P' 1) (fun z ↦ kernelOmega d k 𝔫 ψ z τ) := by
  intro β hβ z
  have hγ : Matrix.GeneralLinearGroup.upperRightHom β ∈
      Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1 := by
    rw [mem_Gamma0_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mem_GL2Plus_iff]
    · simp [Matrix.GeneralLinearGroup.upperRightHom]
    · simpa [Matrix.GeneralLinearGroup.upperRightHom] using hβ
    · simp [Matrix.GeneralLinearGroup.upperRightHom, FractionalIdeal.zero_mem]
    · simp [Matrix.GeneralLinearGroup.upperRightHom]
    · exact ⟨1, Units.ext (by simp)⟩
  have h11 : ((Matrix.GeneralLinearGroup.upperRightHom β : GL (Fin 2) (realQuadField d)) :
      Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = ((1 : 𝓞 (realQuadField d)) : realQuadField d) := by
    simp [Matrix.GeneralLinearGroup.upperRightHom]
  have hslash := kernelOmega_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hγ 1 h11 τ z
  have hnorm1 : realQuadNorm d 1 = 1 := by simp [realQuadNorm]
  rw [slash_upperRightHom, hnorm1, Int.cast_one, map_one, one_mul] at hslash
  exact hslash

private lemma unit_invariance_kernelOmega {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (τ : UpperHalfPlane) :
    ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := realQuadField d),
      ∀ z, kernelOmega d k 𝔫 ψ
          (diagGLF (Units.map (algebraMap (𝓞 (realQuadField d)) (realQuadField d)).toMonoidHom ε) 1 • z) τ =
        kernelOmega d k 𝔫 ψ z τ := by
  intro ε hε z
  let γ := diagGLF (Units.map (algebraMap (𝓞 (realQuadField d)) (realQuadField d)).toMonoidHom ε) 1
  have hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1 :=
    Gamma_le_Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1
      (diag_unit_mem_Gamma P' (liftLevel d (dLevel d 𝔫)) 1 hε)
  have h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 =
      ((1 : 𝓞 (realQuadField d)) : realQuadField d) := by
    simp [γ, diagGLF]
  have hslash := kernelOmega_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hγ 1 h11 τ z
  have hdet_abs : |Algebra.norm ℚ (γ.det : realQuadField d)| = 1 := by
    have hdet_eq : (γ.det : realQuadField d) =
        algebraMap (𝓞 (realQuadField d)) (realQuadField d) (ε : 𝓞 (realQuadField d)) := by
      simp [γ, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two]
    have hunit : IsUnit (Algebra.norm ℤ (ε : 𝓞 (realQuadField d))) :=
      ε.isUnit.map (Algebra.norm ℤ)
    rw [hdet_eq, ← Algebra.coe_norm_int]
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  have haut : automorphyFactor (k : ℤ) γ z = 1 := by
    rw [automorphyFactor]
    have hdetN : detNormFactor (k : ℤ) γ = 1 := by
      rw [detNormFactor]
      have h' : |(Algebra.norm ℚ (γ.det : realQuadField d) : ℝ)| = 1 := by
        exact_mod_cast hdet_abs
      rw [h', Real.one_rpow, Complex.ofReal_one]
    have hprod : ∏ w : InfinitePlace (realQuadField d),
        (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) = 1 := by
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hden : UpperHalfPlane.denom (toGLReal w γ) (z w) = 1 := by
        have hdiag : toGLReal w γ =
            TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom
              (Units.map (algebraMap (𝓞 (realQuadField d)) (realQuadField d)).toMonoidHom ε), 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, γ, diagGLF]
        rw [hdiag]; simp [UpperHalfPlane.denom]
      rw [hden, one_zpow]
    rw [hdetN, hprod, mul_one]
  have hnorm1 : realQuadNorm d 1 = 1 := by simp [realQuadNorm]
  rw [slash, haut, one_mul, hnorm1, Int.cast_one, map_one, one_mul] at hslash
  exact hslash

private lemma realLinComb_mem_kernelBox {d : ℕ} [Fact d.Prime]
    [NumberField.IsTotallyReal (realQuadField d)]
    (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) :
    ∃ R : ℝ, ∀ t ∈ unitCube I, (fun w ↦ (realLinComb I t w : ℂ)) ∈ kernelBox d R 1 := by
  let e := basisOfFractionalIdeal (realQuadField d) I
  let R : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨R, fun t ht w ↦ ⟨?_, by simp [realLinComb, UpperHalfPlane.coe_vadd],
    by simp [realLinComb, UpperHalfPlane.coe_vadd]; exact le_max_left _ _⟩⟩
  simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, add_zero]
  calc |∑ j, t j * realEmb w (e j)| ≤ ∑ j, |t j * realEmb w (e j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |t j| * |realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, 1 * |realEmb w (e j)| := by
        gcongr with j _
        rw [abs_of_nonneg (ht j (Set.mem_univ j)).1]
        exact (ht j (Set.mem_univ j)).2
    _ = ∑ j, |realEmb w (e j)| := by simp
    _ ≤ R := (Finset.le_sup' (fun w ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans
        (le_max_right _ _)

private lemma norm_kernelTerm_mono_im {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {m : ℕ} (hm : 1 ≤ m) (X : kernelFiber d 𝔫 ψ m)
    {z₀ z₁ : HilbertHalfSpace (realQuadField d)}
    (hre : ∀ w, (z₀ w).re = (z₁ w).re) (him : ∀ w, (z₀ w).im ≤ (z₁ w).im) :
    ‖kernelTerm d k 𝔫 ψ X.1 z₁‖ ≤ ‖kernelTerm d k 𝔫 ψ X.1 z₀‖ := by
  have hd : d.Prime := Fact.out
  obtain ⟨hN, hf', _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hq : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 := by
    rw [X.2]
    exact mul_pos (Int.natCast_pos.mpr hd.pos) (Int.natCast_pos.mpr hm)
  set w₁ := realQuadPosPlace d
  set w₂ := realQuadNegPlace d
  have hy₁₀ : 0 ≤ (z₀ w₁).im := (z₀ w₁).im_pos.le
  have hy₂₀ : 0 ≤ (z₀ w₂).im := (z₀ w₂).im_pos.le
  have hy₁₁ : 0 ≤ (z₁ w₁).im := (z₁ w₁).im_pos.le
  have hy₂₁ : 0 ≤ (z₁ w₂).im := (z₁ w₂).im_pos.le
  have hsq : ‖kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z₀‖ ^ 2 ≤
      ‖kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z₁‖ ^ 2 := by
    let M := kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1
    let A : ℝ := realEmb w₁ (M 0 0)
    let B₁ : ℝ := realEmb w₁ (M 0 1)
    let B₂ : ℝ := realEmb w₁ (M 1 0)
    let C : ℝ := realEmb w₁ (M 1 1)
    let x₁ : ℝ := (z₀ w₁).re
    let x₂ : ℝ := (z₀ w₂).re
    have h0 := kernelPolyOnC_normSq_eq hd hd8 hN X.1 (fun w ↦ (z₀ w : ℂ))
    have h1 := kernelPolyOnC_normSq_eq hd hd8 hN X.1 (fun w ↦ (z₁ w : ℂ))
    change ‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 (fun w ↦ (z₀ w : ℂ))‖ ^ 2 ≤
      ‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 (fun w ↦ (z₁ w : ℂ))‖ ^ 2
    rw [h0, h1]
    change ((z₀ w₁).im * (z₀ w₂).im * A) ^ 2 + (z₀ w₁).im ^ 2 * (A * x₂ + B₁) ^ 2 +
        (z₀ w₂).im ^ 2 * (A * x₁ + B₂) ^ 2 + (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 +
        2 * (z₀ w₁).im * (z₀ w₂).im *
          ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) * (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : ℝ)) ≤
      ((z₁ w₁).im * (z₁ w₂).im * A) ^ 2 + (z₁ w₁).im ^ 2 * (A * (z₁ w₂).re + B₁) ^ 2 +
        (z₁ w₂).im ^ 2 * (A * (z₁ w₁).re + B₂) ^ 2 +
        (A * (z₁ w₁).re * (z₁ w₂).re + B₁ * (z₁ w₁).re + B₂ * (z₁ w₂).re + C) ^ 2 +
        2 * (z₁ w₁).im * (z₁ w₂).im *
          ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) * (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : ℝ))
    rw [← hre w₁, ← hre w₂]
    have h12 : (z₀ w₁).im * (z₀ w₂).im ≤ (z₁ w₁).im * (z₁ w₂).im :=
      mul_le_mul (him w₁) (him w₂) hy₂₀ hy₁₁
    have hA : ((z₀ w₁).im * (z₀ w₂).im * A) ^ 2 ≤ ((z₁ w₁).im * (z₁ w₂).im * A) ^ 2 := by
      have h12sq : ((z₀ w₁).im * (z₀ w₂).im) ^ 2 ≤ ((z₁ w₁).im * (z₁ w₂).im) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hy₁₀ hy₂₀) h12 2
      calc ((z₀ w₁).im * (z₀ w₂).im * A) ^ 2
          = ((z₀ w₁).im * (z₀ w₂).im) ^ 2 * A ^ 2 := mul_pow _ _ _
        _ ≤ ((z₁ w₁).im * (z₁ w₂).im) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right h12sq (sq_nonneg _)
        _ = ((z₁ w₁).im * (z₁ w₂).im * A) ^ 2 := (mul_pow _ _ _).symm
    have hB₁ : (z₀ w₁).im ^ 2 * (A * x₂ + B₁) ^ 2 ≤ (z₁ w₁).im ^ 2 * (A * x₂ + B₁) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy₁₀ (him w₁) 2) (sq_nonneg _)
    have hB₂ : (z₀ w₂).im ^ 2 * (A * x₁ + B₂) ^ 2 ≤ (z₁ w₂).im ^ 2 * (A * x₁ + B₂) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy₂₀ (him w₂) 2) (sq_nonneg _)
    have hQ : 2 * (z₀ w₁).im * (z₀ w₂).im * ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) *
        (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : ℝ)) ≤
        2 * (z₁ w₁).im * (z₁ w₂).im * ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) *
        (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : ℝ)) := by
      have hqnn : 0 ≤ (kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) *
          (kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right h12 hqnn]
    linarith
  have hQ₀_pos : 0 < ‖kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z₀‖ :=
    norm_pos_iff.mpr (kernelPoly_ne_zero hd hd8 hN hf' hq z₀)
  have hnorm_le : ‖kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z₀‖ ≤
      ‖kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z₁‖ := by
    simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq
  simp only [kernelTerm, norm_mul, norm_zpow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.rpow_intCast _ (-(k : ℤ)), ← Real.rpow_intCast _ (-(k : ℤ))]
  exact Real.rpow_le_rpow_of_nonpos hQ₀_pos hnorm_le (by simp)

/-- Boundedness of `z ↦ Ω(z; τ)` along `atImInfty` (`Im z_w → ∞` at both real places). -/
theorem kernelOmega_isBigO_atImInfty {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (τ : UpperHalfPlane) :
    (fun z ↦ kernelOmega d k 𝔫 ψ z τ) =O[Lib.HilbertModularForms.atImInfty] (fun _ ↦ (1 : ℂ)) := by
  set I := periodIdeal P' 1
  obtain ⟨R, hR⟩ := realLinComb_mem_kernelBox I
  obtain ⟨C₀, hC₀, hmaj⟩ := exists_box_majorant_kernelTermOnC (d := d) (k := k) hd8 hk3 𝔫 ψ
    (R := R) zero_lt_one
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  let r : ℝ := Real.exp (-2 * Real.pi * (τ : ℂ).im)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])
  have hsum_geom : Summable (fun m : ℕ ↦ C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1))) :=
    ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one k
      (by simpa [Real.norm_of_nonneg hr_pos.le] using hr_lt))).mul_left C₀
  let C : ℝ := ∑' m : ℕ, C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Filter.Eventually, Lib.HilbertModularForms.atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici 1,
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop 1, fun z hz ↦ ?_⟩
  have hz1 : ∀ w, 1 ≤ (z w).im := fun w ↦ hz w (Set.mem_univ w)
  let s := (basisEmbRealEquiv I).symm fun w ↦ (z w).re
  let n : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ :=
    fun j ↦ ⌊s j⌋
  let t : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ :=
    fun j ↦ s j - (n j : ℝ)
  have ht_mem : t ∈ unitCube I := fun j _ ↦ ⟨sub_nonneg.mpr (Int.floor_le (s j)),
    by linarith [Int.lt_floor_add_one (s j)]⟩
  let β : realQuadField d := ∑ j, (-n j) • basisOfFractionalIdeal (realQuadField d) I j
  have hβ_mem : β ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) :=
    (mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mp
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (-n j) (Submodule.subset_span ⟨j, rfl⟩))
  let z' := addReal β z
  have hz'_re : ∀ w, (realLinComb I t w).re = (z' w).re := fun w ↦ by
    have hs_eq : ∑ j, s j * realEmb w (basisOfFractionalIdeal (realQuadField d) I j) = (z w).re := by
      simpa [basisEmbRealEquiv_apply] using
        congr_fun ((basisEmbRealEquiv I).apply_symm_apply fun w ↦ (z w).re) w
    have hβ_re : realEmb w β =
        -∑ j, (n j : ℝ) * realEmb w (basisOfFractionalIdeal (realQuadField d) I j) := by
      simp [β]
    change ((realLinComb I t w : UpperHalfPlane) : ℂ).re = ((z' w : UpperHalfPlane) : ℂ).re
    simp only [realLinComb, z', addReal, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I,
      Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, hβ_re, t, sub_mul,
      Finset.sum_sub_distrib, hs_eq]
    exact sub_eq_neg_add ((z w : UpperHalfPlane) : ℂ).re _
  have hz'_im : ∀ w, (realLinComb I t w).im ≤ (z' w).im := fun w ↦ by
    change ((realLinComb I t w : UpperHalfPlane) : ℂ).im ≤ ((z' w : UpperHalfPlane) : ℂ).im
    simpa [realLinComb, z', addReal, UpperHalfPlane.coe_vadd] using hz1 w
  have hper_eq : kernelOmega d k 𝔫 ψ z τ = kernelOmega d k 𝔫 ψ z' τ :=
    (isPeriodic_kernelOmega hd8 hk3 𝔫 ψ P' ht1 τ β hβ_mem z).symm
  have homegaM_bd : ∀ m : ℕ, 1 ≤ m →
      ‖kernelOmegaM d k 𝔫 ψ m z'‖ ≤ C₀ * (m : ℝ) ^ (1 / 4 : ℝ) := fun m hm ↦ by
    obtain ⟨u, hu_sum, _, hu_tsum, hu_bd⟩ := hmaj hm
    have hsum_z' : Summable (fun X : kernelFiber d 𝔫 ψ m ↦ ‖kernelTerm d k 𝔫 ψ X.1 z'‖) :=
      (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm z'
    have hterm_le : ∀ X : kernelFiber d 𝔫 ψ m, ‖kernelTerm d k 𝔫 ψ X.1 z'‖ ≤ u X := fun X ↦
      (norm_kernelTerm_mono_im hd8 𝔫 ψ hm X hz'_re hz'_im).trans
        (hu_bd X _ (hR t ht_mem))
    exact (norm_tsum_le_tsum_norm hsum_z').trans
      ((hsum_z'.tsum_le_tsum hterm_le hu_sum).trans hu_tsum)
  have hterm_bd : ∀ m : ℕ,
      ‖((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) z' *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖ ≤
        C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1)) := fun m ↦ by
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) ^ k := by
      have hq : ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
      exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq
        (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)])
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖ =
        r ^ (m + 1) := by
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)).re =
          ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * (τ : ℂ).im) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
          Complex.re_ofNat, Complex.im_ofNat]
        push_cast; ring
      rw [hre, Real.exp_natCast_mul]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, hexp]
    calc ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖kernelOmegaM d k 𝔫 ψ (m + 1) z'‖ * r ^ (m + 1)
        ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * r ^ (m + 1) := by
          gcongr; exact homegaM_bd (m + 1) (Nat.succ_pos m)
      _ = C₀ * ((((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * r ^ (m + 1)) := by
          ring
      _ ≤ C₀ * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1)) := by gcongr
  have hsum_norm := (summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ z' τ).1
  change ‖kernelOmega d k 𝔫 ψ z τ‖ ≤ C * ‖(1 : ℂ)‖
  rw [hper_eq, kernelOmega, norm_one, mul_one]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_bd hsum_geom)

/-- Full convergent `z`-Fourier expansion of `conj(Ω^c(z; τ))` in terms of `conj(P_{N(ν)/r², N, χ_ψ}(τ))`. -/
theorem hasSum_conj_kernelOmegaConj_poincare {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) :
    HasSum
      (fun ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } ↦
        (kernelFourierConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν.1,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
              starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
                ((realQuadNorm d ν.1).natAbs / r ^ 2) τ)) *
          eF (ν.1 : realQuadField d) z)
      (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ)) := by
  let τ' : UpperHalfPlane := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩
  have hconj_fun : ∀ w : HilbertHalfSpace (realQuadField d),
      starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ w τ) = kernelOmega d k 𝔫 ψ w τ' :=
    fun w ↦ conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ w τ
  have hfourier_omega := hasSum_fourier
    (isHolomorphic_kernelOmega_z hd8 hk3 𝔫 ψ τ')
    (isPeriodic_kernelOmega hd8 hk3 𝔫 ψ P' ht1 τ')
    (kernelOmega_isBigO_atImInfty hd8 hk3 𝔫 ψ P' ht1 τ')
    (unit_invariance_kernelOmega hd8 hk3 𝔫 ψ P' ht1 τ') z
  have hfourier : HasSum
      (fun b : { x : realQuadField d //
          x ∈ FractionalIdeal.dual ℤ ℚ
            (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) } ↦
        fourierCoeff (periodIdeal P' 1)
          (fun w ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ w τ)) b.1 * eF b.1 z)
      (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ)) := by
    simpa only [funext hconj_fun, hconj_fun z] using hfourier_omega
  let eDual : 𝓞 (realQuadField d) ≃
      { x : realQuadField d //
        x ∈ FractionalIdeal.dual ℤ ℚ
          (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) } :=
    Equiv.ofBijective
      (fun ν ↦ ⟨(ν : realQuadField d), mem_dual_periodIdeal_one hd8 P' ht1 ν⟩)
      ⟨fun _ _ h ↦ IsFractionRing.injective (𝓞 (realQuadField d)) (realQuadField d) (Subtype.mk.inj h),
       fun b ↦ by
         have hb1 : b.1 ∈ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
           simpa [dual_periodIdeal, ht1] using b.2
         obtain ⟨ν, hν⟩ := (FractionalIdeal.mem_one_iff (𝓞 (realQuadField d))⁰).mp hb1
         exact ⟨ν, Subtype.ext hν⟩⟩
  have hsum_int : HasSum
      (fun ν : 𝓞 (realQuadField d) ↦
        fourierCoeff (periodIdeal P' 1)
          (fun w ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ w τ)) (ν : realQuadField d) *
          eF (ν : realQuadField d) z)
      (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ)) :=
    (eDual.hasSum_iff).mpr hfourier
  let g : 𝓞 (realQuadField d) → ℂ := fun ν ↦
    if NumberField.IsTotallyPositive (ν : realQuadField d) then
      (kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ kernelDivisors d ν,
          kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
            (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
            starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
              ((realQuadNorm d ν).natAbs / r ^ 2) τ)) *
        eF (ν : realQuadField d) z
    else 0
  have hsum_g : HasSum g (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ)) := by
    refine hsum_int.congr_fun fun ν ↦ ?_
    rw [fourierCoeff_kernelOmegaConj_conj hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 τ ν]
    dsimp only [g]
    split_ifs <;> simp
  have hsub := (hasSum_subtype_iff_of_support_subset (f := g)
    (s := { ν : 𝓞 (realQuadField d) | NumberField.IsTotallyPositive (ν : realQuadField d) })
    fun ν hν ↦ by
      by_contra hn
      exact hν (by dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn)).mpr hsum_g
  exact hsub.congr_fun fun ν ↦ by
    dsimp only [g, Function.comp_def]
    symm
    exact ite_eq_left_iff.mpr fun h ↦ absurd ν.2 h

end Lib.HilbertGalois.Rational
