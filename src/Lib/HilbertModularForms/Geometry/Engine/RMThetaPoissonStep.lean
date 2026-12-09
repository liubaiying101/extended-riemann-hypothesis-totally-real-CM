module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetOrthog
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCuspBoundsBase

/-!
# Poisson Summation and Character Orthogonality on Level Cosets (`c ≠ 0`)

Performs the `S`-matrix (`cNeZeroZetaInv`) splitting, fractional-ideal Poisson summation on
`cosetJ`, interchange of the finite `I₀ / I` sum with the `𝓞_F`-series, and character orthogonality
collapse onto `u₀ / N = -(x + a)` (`x ∈ 𝓞_F`).
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section PoissonStep

/-- Exact `S`-matrix decomposition of `γ' • τ` and `-1 / cNeZeroZetaInv` when `det γ' = 1`
and `γ' 1 0 ≠ 0`. -/
theorem smul_eq_div_add_neg_inv_cNeZeroZetaInv {γ' : GL (Fin 2) F} (hGL : γ' ∈ GL2Plus F)
    (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1) (τ : HilbertHalfSpace F)
    (w : InfinitePlace F) :
    let ζ := cNeZeroZetaInv γ' hGL hc' τ
    ((γ' • τ) w : ℂ) = (realEmb w (γ' 0 0 / γ' 1 0) : ℂ) + (ζ w : ℂ) ∧
      (-1 / (ζ w : ℂ)) = (realEmb w (γ' 1 0) : ℂ) *
        ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 1 1) : ℂ)) := by
  intro ζ
  have hcw : (realEmb w (γ' 1 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
  have hden : UpperHalfPlane.denom (toGLReal w γ') (τ w) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (toGLReal w γ') (τ w)
  have hden' : (realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 1 1) : ℂ) ≠ 0 := by
    simpa [toGLReal, UpperHalfPlane.denom] using hden
  have hdetw : (realEmb w (γ' 0 0) : ℂ) * (realEmb w (γ' 1 1) : ℂ) -
      (realEmb w (γ' 0 1) : ℂ) * (realEmb w (γ' 1 0) : ℂ) = 1 := by
    have h := congrArg (fun z : F ↦ (realEmb w z : ℂ))
      (show γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 by
        rw [← Matrix.det_fin_two (γ' : Matrix (Fin 2) (Fin 2) F)]; exact hdet')
    simpa only [map_sub, map_mul, map_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one] using h
  have hzeta : (cNeZeroZeta γ' hGL hc' τ w : ℂ) =
      (realEmb w (γ' 1 0) : ℂ) * ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) +
        (realEmb w (γ' 1 1) : ℂ)) := by
    have hdetw1 : (realEmb w (γ'.det : F) : ℂ) = 1 := by
      have : (γ'.det : F) = 1 := hdet'; simp [this]
    simp only [cNeZeroZeta, UpperHalfPlane.coe_mk, hdetw1, div_one]
  refine ⟨?_, ?_⟩
  · rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hGL w)]
    change (UpperHalfPlane.num (toGLReal w γ') (τ w) /
        UpperHalfPlane.denom (toGLReal w γ') (τ w)) =
      (realEmb w (γ' 0 0 / γ' 1 0) : ℂ) + (-1 / (cNeZeroZeta γ' hGL hc' τ w : ℂ))
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.map_apply, map_div₀, Complex.ofReal_div]
    rw [hzeta]
    have hden₂ : (τ w : ℂ) * (realEmb w (γ' 1 0) : ℂ) + (realEmb w (γ' 1 1) : ℂ) ≠ 0 := by
      rw [mul_comm]; exact hden'
    have hden₃ : (realEmb w (γ' 1 0) : ℂ) * ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) +
        (realEmb w (γ' 1 1) : ℂ)) ≠ 0 := mul_ne_zero hcw hden'
    field_simp [hcw, hden', hden₂, hden₃]; linear_combination -hdetw
  · change -1 / (-1 / (cNeZeroZeta γ' hGL hc' τ w : ℂ)) = _
    have hcnz : (cNeZeroZeta γ' hGL hc' τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
    field_simp [hcnz]; exact hzeta

theorem exp_pi_I_two_trace_eq_one' {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht 1
    (FractionalIdeal.one_mem_one _)
  have htr : ∑ w : InfinitePlace F, (realEmb w t : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, show t = t * 1 from (mul_one t).symm,
      ← Algebra.traceForm_apply, ← hm]; simp
  rw [show Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ) =
      m * (2 * Real.pi * Complex.I) by rw [← Finset.mul_sum, htr]; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- On the coset `(r₁, y)` (`r₁ ∈ 𝓞_F`, `y ∈ cosetJ0`), every `z ∈ cosetJ` drops out of the
`(A / C)` and `b` phase, and the quadratic/linear `y`-terms reduce modulo `2 𝔡⁻¹` to
`2 ((n e / C) y) (A a)`. -/
theorem poisson_coset_term_split {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ' : GL (Fin 2) F} (hGL : γ' ∈ GL2Plus F) (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1)
    {a₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹))
    {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      FractionalIdeal.dual ℤ ℚ 1)
    (τ : HilbertHalfSpace F) (r₁ y z : 𝓞 F)
    (hy : (y : F) ∈ (cosetJ0 e (γ' 1 0) n (ne_zero_of_isTotallyPositive he.2.1) hn hc' :
      FractionalIdeal (𝓞 F)⁰ F))
    (hz : (z : F) ∈ (cosetJ P e (γ' 1 0) n r (ne_zero_of_isTotallyPositive he.2.1) hn hr
      (odd_polDegree_of_isOddPolChoice he).pos.ne' hc' : FractionalIdeal (𝓞 F)⁰ F)) :
    let A := γ' 0 0
    let C := γ' 1 0
    let ζ := cNeZeroZetaInv γ' hGL hc' τ
    rmThetaTerm e n (γ' • τ) a (fun w ↦ (realEmb w b : ℂ)) (r₁ + y + z) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        2 * (realEmb w (((n : F) * e / C) * (y : F) * (A * a)) : ℂ))) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          (realEmb w ((z : F) + ((r₁ : F) + (y : F) + a)) : ℂ) ^ 2 * (ζ w : ℂ)) := by
  intro A C ζ
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  let N : ℕ := 2 * r * n * polDegree P e
  have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd0)
  have hmem_one (x : 𝓞 F) : (x : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩
  have hA1 : A ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show A = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀ from hA]
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨1 + ((8 * (r * r * n) * polDegree P e : ℕ) : 𝓞 F) * a₀, by push_cast; rfl⟩
  have hNa : (N : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ha
    obtain ⟨p, hp, hpa⟩ := ha
    have : (N : F) * a = ((polDegree P e : F) * e⁻¹) * p := by
      rw [hpa]; simp only [N]; push_cast; field_simp [he0, hn0, hr0]
    rw [this]
    exact polDegree_mul_inv_e_P_le P he (FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self _ _) hp)
  have hCb : C * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_singleton_mul] at hC
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := hC
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hb
    obtain ⟨d₁, hd₁, hd₁_eq⟩ := hb
    have hc₁d₁ : c₁ * d₁ ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := FractionalIdeal.mul_mem_mul hc₁ hd₁
      rwa [mul_assoc, inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero),
        mul_one] at hm
    have hcb_eq : C * b = ((4 * r : ℕ) : F) * (((polDegree P e : F) * e⁻¹) * (c₁ * d₁)) := by
      dsimp only [C]; rw [hc₁_eq, hd₁_eq]; push_cast; field_simp [he0, hn0, hr0]; ring
    rw [hcb_eq]
    simpa [mul_one] using FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((4 * r : ℕ) : 𝓞 F), by norm_cast⟩)
      (polDegree_mul_inv_e_P_le P he (FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self _ _) hc₁d₁))
  have hy_half : (y : F) / 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hy8 := cosetJ0_le_eight_r_sq he hn hc' hC hy
    rw [FractionalIdeal.mem_spanSingleton] at hy8
    obtain ⟨q, hq⟩ := hy8
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((4 * (r * r) : ℕ) : 𝓞 F) * q, ?_⟩
    rw [← hq, Algebra.smul_def]; simp only [map_mul, map_natCast]; push_cast; ring
  have hz_half : (z : F) / 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hzJ0 := cosetJ_le_cosetJ0 P he0 hn hr hd0 hc' hz
    have hz8 := cosetJ0_le_eight_r_sq he hn hc' hC hzJ0
    rw [FractionalIdeal.mem_spanSingleton] at hz8
    obtain ⟨q, hq⟩ := hz8
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((4 * (r * r) : ℕ) : 𝓞 F) * q, ?_⟩
    rw [← hq, Algebra.smul_def]; simp only [map_mul, map_natCast]; push_cast; ring
  have hy_dual : ((n : F) * e / C) * (y : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [cosetJ0, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hy
    obtain ⟨δ, hδ, hδ_eq⟩ := hy
    rwa [show ((n : F) * e / C) * (y : F) = δ by
      dsimp only [C]; rw [hδ_eq]; field_simp [he0, hn0, hc']]
  have hz_dual : ((n : F) * e / ((N : F) * C)) * (z : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [cosetJ, cosetJ0, Units.val_mk0, ← mul_assoc, ← map_mul,
      FractionalIdeal.mem_singleton_mul] at hz
    obtain ⟨δ, hδ, hδ_eq⟩ := hz
    rwa [show ((n : F) * e / ((N : F) * C)) * (z : F) = δ by
      dsimp only [C, N] at *; rw [hδ_eq]; field_simp [he0, hn0, hc', hN0]]
  let t : F := -(
    (((n : F) * e / ((N : F) * C)) * (z : F)) *
      (((N : F) * (z : F) / 2 + (N : F) * ((r₁ : F) + (y : F)) + (N : F) * a) * A + (N : F) * C * b) +
    (((n : F) * e / C) * (y : F)) * (((y : F) / 2 + (r₁ : F)) * A + C * b))
  have ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul_one_dual {d u : F}
        (hd : d ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
        (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
        d * u ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [mul_one] using FractionalIdeal.mul_mem_mul hd hu
    have hmul_one {u v : F} (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
        (hv : v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) : u * v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [mul_one] using FractionalIdeal.mul_mem_mul hu hv
    have hNmem : (N : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨(N : 𝓞 F), by norm_cast⟩
    have h1 : (((N : F) * ((z : F) / 2) + (N : F) * ((r₁ : F) + (y : F)) + (N : F) * a) * A +
        (N : F) * C * b) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      refine Submodule.add_mem _ (hmul_one (Submodule.add_mem _ (Submodule.add_mem _
        (hmul_one hNmem hz_half) (hmul_one hNmem (Submodule.add_mem _ (hmem_one r₁)
          (hmem_one y)))) hNa) hA1) ?_
      simpa [mul_assoc] using hmul_one hNmem hCb
    have h1' : ((N : F) * (z : F) / 2 + (N : F) * ((r₁ : F) + (y : F)) + (N : F) * a) * A +
        (N : F) * C * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa only [mul_div_assoc] using h1
    have h2 : ((y : F) / 2 + (r₁ : F)) * A + C * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      Submodule.add_mem _ (hmul_one (Submodule.add_mem _ hy_half (hmem_one r₁)) hA1)
        hCb
    exact Submodule.neg_mem _ (Submodule.add_mem _ (hmul_one_dual hz_dual h1')
      (hmul_one_dual hy_dual h2))
  rw [rmThetaTerm, ← Complex.exp_add]
  conv_lhs => rw [← one_mul (Complex.exp _), ← exp_pi_I_two_trace_eq_one' ht, ← Complex.exp_add]
  congr 1; rw [← mul_add, ← mul_add]
  refine congrArg (Real.pi * Complex.I * ·) ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsmul_w := (smul_eq_div_add_neg_inv_cNeZeroZetaInv hGL hc' hdet' τ w).1
  simp only [A, C, ζ] at hsmul_w ⊢
  rw [hsmul_w]
  have hid : ((γ' 1 0) : F) ≠ 0 := hc'
  have h1 : (realEmb w ((r₁ + y + z : 𝓞 F) + a) : ℂ) =
      (realEmb w (z : F) : ℂ) + (realEmb w ((r₁ : F) + (y : F) + a) : ℂ) := by
    simp only [map_add, Complex.ofReal_add]; ring
  have h2 : (realEmb w t : ℂ) = -(
      (realEmb w (((n : F) * e / γ' 1 0) * (z : F)) : ℂ) *
        ((realEmb w (z : F) : ℂ) / 2 + (realEmb w (r₁ : F) : ℂ) + (realEmb w (y : F) : ℂ) +
          (realEmb w a : ℂ)) * (realEmb w (γ' 0 0) : ℂ) +
        (realEmb w ((n : F) * e * (z : F) * b) : ℂ) +
        (realEmb w (((n : F) * e / γ' 1 0) * (y : F)) : ℂ) *
          ((realEmb w (y : F) : ℂ) / 2 + (realEmb w (r₁ : F) : ℂ)) * (realEmb w (γ' 0 0) : ℂ) +
        (realEmb w ((n : F) * e * (y : F) * b) : ℂ)) := by
    have hwN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp hN0)
    have hwc : (realEmb w (γ' 1 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hid)
    dsimp only [t, A, C]; simp only [map_neg, map_add, map_mul, map_div₀, map_natCast, map_ofNat,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    field_simp [hwN, hwc]; ring
  rw [h1, h2]
  have hwc : (realEmb w (γ' 1 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hid)
  simp only [map_add, map_mul, map_div₀, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp [hwc]; ring

end PoissonStep

end Lib.HilbertModularForms.Geometry.Engine