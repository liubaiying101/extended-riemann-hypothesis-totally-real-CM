module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Mathlib.Tactic.TypeStar

/-!
# Invariant weighted norm, Siegel-domain bounds, and Cauchy Fourier estimates

This file defines the `GL₂⁺(F) × K`-invariant weighted norm

```text
weightedNorm k f z g := (∏_w Im z_w)^{k/2} · ‖f(z, g)‖
```

and proves the analytic bounds driving the Sturm-type vanishing theorem:
* `weightedNorm_smul_eq`: invariance of `weightedNorm` under `GL₂⁺(F)` on the left and `K` on the
  right for `f ∈ ModularForms k K`.
* `exists_norm_dual_pos_lower_bound`: uniform positive lower bound on `N(b)` for totally positive
  `b ∈ I^∨`.
* `exists_rpow_mul_exp_bound`, `exists_rpow_mul_exp_bound_Ici`: uniform bounds for
  `t^p · exp(-c t^a)`.
* `exists_weightedNorm_bound_on_siegel`: boundedness of `(∏_w Im z_w)^{k/2} · ‖φ(z)‖` on a Siegel
  region `{z | ∀ w, y₀ ≤ Im z_w}` whenever `k ≤ 0` or the constant term `a(0)` vanishes.
* `norm_fourierCoeff_le_of_weightedNorm_le`, `norm_fourierCoeff_zero_le_of_weightedNorm_le`:
  Cauchy bounds on Fourier coefficients deduced from a global bound `weightedNorm ≤ M`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The invariant weighted norm `(∏_w Im z_w)^{k/2} · ‖f(z, g)‖` of a weight-`k` adelic function
on `ℍ^F × GL₂(𝔸ᶠ)`. -/
def weightedNorm (k : ℤ) (f : AdelicFn F) (z : HilbertHalfSpace F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℝ :=
  (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖f z g‖

theorem prod_im_pos (z : HilbertHalfSpace F) :
    0 < ∏ w : InfinitePlace F, (z w).im :=
  Finset.prod_pos fun w _ ↦ (z w).im_pos

theorem weightedNorm_nonneg (k : ℤ) (f : AdelicFn F) (z : HilbertHalfSpace F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    0 ≤ weightedNorm k f z g :=
  mul_nonneg (Real.rpow_pos_of_pos (prod_im_pos z) _).le (norm_nonneg _)

theorem weightedNorm_eq_zero_iff (k : ℤ) (f : AdelicFn F) (z : HilbertHalfSpace F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    weightedNorm k f z g = 0 ↔ f z g = 0 := by
  simp [weightedNorm, (Real.rpow_pos_of_pos (prod_im_pos z) _).ne']

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Product of all real embeddings of `x ∈ F` equals the field norm `N_{F/ℚ}(x)`. -/
theorem prod_realEmb_eq_norm (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F,
      fun φ ↦ ⟨InfinitePlace.mk φ,
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

/-- Invariance of `weightedNorm` under `GL₂⁺(F)` on the left and `K` on the right for
`f ∈ ModularForms k K`. -/
theorem weightedNorm_smul_eq {k : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {f : AdelicFn F} (hf : f ∈ ModularForms k K)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K)
    (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    weightedNorm k f (γ • z) (diagEmb γ * g * u) = weightedNorm k f z g := by
  have hinv := mem_invariantSubmodule_iff.mp hf.1.1.2 u hu (γ • z) (diagEmb γ * g)
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ g) z
  have hdet_pos := toGLReal_det_pos hγ
  have hdet_eq (w : InfinitePlace F) : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
    simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun w _ ↦ hdet_eq w ▸ hdet_pos w
  have him : ∏ w : InfinitePlace F, ((γ • z) w).im = |(Algebra.norm ℚ (γ.det : F) : ℝ)| *
      (∏ w : InfinitePlace F, (z w).im) /
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ 2 := by
    have hterm (w : InfinitePlace F) : ((γ • z) w).im = realEmb w (γ.det : F) * (z w).im /
        ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ ^ 2 := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos (hdet_pos w), hdet_eq w,
        Complex.normSq_eq_norm_sq]
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_realEmb_eq_norm,
      Finset.prod_pow, abs_of_pos hnorm_pos]
  have hden_pos : 0 < ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ :=
    Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hpow : (∏ w : InfinitePlace F, ((γ • z) w).im) ^ ((k : ℝ) / 2) =
      (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖automorphyFactor k γ z‖ := by
    rw [him, Real.div_rpow (mul_nonneg (abs_nonneg _) (prod_im_pos z).le) (sq_nonneg _),
      Real.mul_rpow (abs_nonneg _) (prod_im_pos z).le,
      ← Real.rpow_natCast (∏ w, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) 2,
      ← Real.rpow_mul hden_pos.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      div_eq_mul_inv, ← Real.rpow_neg hden_pos.le, ← Int.cast_neg, Real.rpow_intCast]
    simp only [automorphyFactor, detNormFactor, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), norm_prod, norm_zpow,
      Finset.prod_zpow]
    ring
  rw [weightedNorm, hinv, hpow, mul_assoc, ← norm_mul]
  exact congrArg (fun x ↦ (∏ w, (z w).im) ^ ((k : ℝ) / 2) * ‖x‖) haut

/-- Uniform positive lower bound on `∏_w τ_w(b) = N_{F/ℚ}(b)` for totally positive `b ∈ I^∨`. -/
theorem exists_norm_dual_pos_lower_bound (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : F, b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) →
        NumberField.IsTotallyPositive b →
        c ≤ ∏ w : InfinitePlace F, realEmb w b := by
  let J := FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  have hd0 : ((J.den : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero J.den.2
  have hNd_pos : 0 < |(Algebra.norm ℚ ((J.den : 𝓞 F) : F) : ℝ)| := abs_pos.mpr <| by
    rw [Rat.cast_ne_zero]; exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr hd0
  refine ⟨|(Algebra.norm ℚ ((J.den : 𝓞 F) : F) : ℝ)|⁻¹, inv_pos.mpr hNd_pos, fun b hb hbp ↦ ?_⟩
  have hmul : J.den • b ∈ Submodule.map (Algebra.linearMap (𝓞 F) F) J.num := by
    rw [← FractionalIdeal.den_mul_self_eq_num J]; exact ⟨b, hb, rfl⟩
  obtain ⟨r, -, hr⟩ := hmul
  have hr_eq : (r : F) = ((J.den : 𝓞 F) : F) * b := hr
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ r.2)
  have hb0 : b ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hbp (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this
  have hr0 : (r : F) ≠ 0 := by rw [hr_eq]; exact mul_ne_zero hd0 hb0
  have hn0 : n ≠ 0 := fun h ↦ (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr
    hr0 (hn.symm.trans (by simp [h]))
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have hprod_pos : 0 < ∏ w : InfinitePlace F, realEmb w b :=
    Finset.prod_pos fun w _ ↦ NumberField.isTotallyPositive_iff.mp hbp w (IsTotallyReal.isReal w)
  have hnorm_eq : |(n : ℝ)| = |(Algebra.norm ℚ ((J.den : 𝓞 F) : F) : ℝ)| *
      ∏ w : InfinitePlace F, realEmb w b := by
    rw [show (n : ℝ) = (Algebra.norm ℚ (r : F) : ℝ) by exact_mod_cast hn, hr_eq, map_mul,
      Rat.cast_mul, abs_mul, ← prod_realEmb_eq_norm b, abs_of_pos hprod_pos]
  rw [← mul_one (|(Algebra.norm ℚ ((J.den : 𝓞 F) : F) : ℝ)|⁻¹), inv_mul_le_iff₀ hNd_pos, ← hnorm_eq]
  exact hn1

/-- Elementary polynomial-vs-exponential bound on `(0, ∞)` for nonneg exponent `p ≥ 0`. -/
theorem exists_rpow_mul_exp_bound {p : ℝ} (hp : 0 ≤ p) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 < t → t ^ p * Real.exp (-c * t) ≤ D := by
  let n : ℕ := ⌈p⌉₊
  refine ⟨max 1 ((n.factorial : ℝ) / c ^ n), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · exact (mul_le_mul (Real.rpow_le_one ht.le ht1 hp) (Real.exp_le_one_iff.mpr (by nlinarith))
      (Real.exp_pos _).le zero_le_one).trans (by simp)
  · have h1t : 1 ≤ t := (not_le.mp ht1).le
    have hpn : t ^ p ≤ t ^ n := by
      rw [← Real.rpow_natCast t n]; exact Real.rpow_le_rpow_of_exponent_le h1t (Nat.le_ceil p)
    have he2 : Real.exp (-c * t) ≤ (n.factorial : ℝ) / (c * t) ^ n := by
      rw [neg_mul, Real.exp_neg, ← inv_div]
      exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (c * t) (by positivity) n)
    calc t ^ p * Real.exp (-c * t)
        ≤ t ^ n * ((n.factorial : ℝ) / (c * t) ^ n) :=
          mul_le_mul hpn he2 (Real.exp_pos _).le (pow_nonneg ht.le _)
      _ = (n.factorial : ℝ) / c ^ n := by rw [mul_pow]; field_simp [ht.ne', hc.ne']
      _ ≤ max 1 ((n.factorial : ℝ) / c ^ n) := le_max_right _ _

/-- Elementary power-vs-stretched-exponential bound on `[t₀, ∞)` for arbitrary real exponent `p`. -/
theorem exists_rpow_mul_exp_bound_Ici (p : ℝ) {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 < a)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, t₀ ≤ t → t ^ p * Real.exp (-c * t ^ a) ≤ D := by
  by_cases hp : p ≤ 0
  · refine ⟨t₀ ^ p, Real.rpow_pos_of_pos ht₀ _, fun t ht ↦ ?_⟩
    simpa using mul_le_mul (Real.rpow_le_rpow_of_nonpos ht₀ ht hp) (Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg (ht₀.trans_le ht).le _))
      (Real.exp_pos _).le (Real.rpow_pos_of_pos ht₀ _).le
  · obtain ⟨D, hD, hbd⟩ := exists_rpow_mul_exp_bound (div_nonneg (not_le.mp hp).le ha.le) hc
    refine ⟨D, hD, fun t ht ↦ ?_⟩
    rw [show t ^ p = (t ^ a) ^ (p / a) by
      rw [← Real.rpow_mul (ht₀.trans_le ht).le, mul_div_cancel₀ _ ha.ne']]
    exact hbd (t ^ a) (Real.rpow_pos_of_pos (ht₀.trans_le ht) _)

/-- Boundedness of the weighted norm on a Siegel region `{z | ∀ w, y₀ ≤ Im z_w}` for any
holomorphic, `I`-periodic, `atImInfty`-bounded function whenever `k ≤ 0` or `a(0) = 0`. -/
theorem exists_weightedNorm_bound_on_siegel {k : ℤ} {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (h0 : k ≤ 0 ∨ fourierCoeff I φ 0 = 0) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : HilbertHalfSpace F, (∀ w, y₀ ≤ (z w).im) →
      (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖φ z‖ ≤ M := by
  classical
  let y : InfinitePlace F → ℝ := fun _ ↦ y₀ / 4
  have hy : ∀ w, 0 < y w := fun _ ↦ by positivity
  obtain ⟨t₁, -, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y hy).norm.continuousOn
  let C₀ : ℝ := ‖φ (realLinCombAt I y hy t₁)‖
  have hC₀ : 0 ≤ C₀ := norm_nonneg _
  have hcoeff_bd (b : F) : ‖fourierCoeff I φ b‖ ≤
      C₀ * Real.exp ((Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b) := by
    have hle := norm_fourierCoeff_le_exp hhol hper y hy (C := C₀) (fun _ ht ↦ ht₁ ht) b
    rwa [show 2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b * y w =
        (Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b by
      simp only [y, ← Finset.sum_mul]; ring] at hle
  have hsum_exp := summable_exp_neg_trace_dual I (c := Real.pi * y₀ / 2) (by positivity)
  let S_exp : ℝ := ∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
    if NumberField.IsTotallyPositive b.1 then
      Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) else 0
  have hS_exp_nn : 0 ≤ S_exp := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let n : ℕ := Fintype.card (InfinitePlace F)
  have heF_norm (b : F) (z : HilbertHalfSpace F) :
      ‖eF b z‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b * (z w).im) := by
    simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Finset.mul_sum]
  have hSy_bd {b : F} (hbp : NumberField.IsTotallyPositive b) {z : HilbertHalfSpace F}
      (hz : ∀ w, y₀ ≤ (z w).im) :
      Real.pi * y₀ * ∑ w : InfinitePlace F, realEmb w b ≤
        Real.pi * ∑ w : InfinitePlace F, realEmb w b * (z w).im := by
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) Real.pi_pos.le
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hz w)
      (NumberField.isTotallyPositive_iff.mp hbp w (IsTotallyReal.isReal w)).le
  by_cases hk : k ≤ 0
  · refine ⟨(y₀ ^ n) ^ ((k : ℝ) / 2) * (‖fourierCoeff I φ 0‖ + C₀ * S_exp), by positivity, fun z hz ↦ ?_⟩
    have hP_ge : y₀ ^ n ≤ ∏ w : InfinitePlace F, (z w).im :=
      (show y₀ ^ n = ∏ _ : InfinitePlace F, y₀ by simp [n]).symm ▸
        Finset.prod_le_prod₀ (fun _ _ ↦ hy₀.le) fun w _ ↦ hz w
    have hP_pow : (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) ≤ (y₀ ^ n) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos hy₀ n) hP_ge
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk) zero_le_two)
    have h0_sum : HasSum (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        if b.1 = 0 then ‖fourierCoeff I φ 0‖ else 0) ‖fourierCoeff I φ 0‖ := by
      convert hasSum_single (⟨0, Submodule.zero_mem _⟩ :
        {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)})
        (fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hb); simp
    have hφ_le : ‖φ z‖ ≤ ‖fourierCoeff I φ 0‖ + C₀ * S_exp := by
      refine (hasSum_fourier_of_isBigO hhol hper hbdd z).norm_le_of_bounded
        (h0_sum.add (hsum_exp.hasSum.mul_left C₀)) fun b ↦ ?_
      by_cases hfc : fourierCoeff I φ b.1 = 0
      · simp only [hfc, zero_mul, norm_zero]; positivity
      rcases fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd hfc with hb0 | hbp
      · simp only [hb0, ite_true, eF, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
          mul_zero, Complex.exp_zero, mul_one]; exact le_add_of_nonneg_right (by positivity)
      · have hS := hSy_bd hbp hz
        have hnn : 0 ≤ Real.pi * ∑ w, realEmb w b.1 * (z w).im := mul_nonneg Real.pi_pos.le
          (Finset.sum_nonneg fun w _ ↦ mul_nonneg (NumberField.isTotallyPositive_iff.mp hbp w
            (IsTotallyReal.isReal w)).le (z w).im_pos.le)
        have hbd : ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤
            C₀ * Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) := by
          rw [norm_mul, heF_norm]
          refine (mul_le_mul_of_nonneg_right (hcoeff_bd b.1) (Real.exp_pos _).le).trans ?_
          rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀
          linarith [show Real.pi * y₀ / 2 * ∑ w, realEmb w b.1 + -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im =
            (Real.pi * y₀ * ∑ w, realEmb w b.1 - 2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im) -
            Real.pi * y₀ / 2 * ∑ w, realEmb w b.1 by ring]
        exact hbd.trans (le_add_of_nonneg_of_le (by split_ifs <;> positivity)
          (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hbp h]))
    exact mul_le_mul hP_pow hφ_le (norm_nonneg _) (by positivity)
  · have hfc0 : fourierCoeff I φ 0 = 0 := h0.resolve_left hk
    have hk_pos : 0 < (k : ℝ) / 2 := by have : 0 < k := not_le.mp hk; positivity
    obtain ⟨c, hc_pos, hc_bd⟩ := exists_norm_dual_pos_lower_bound I
    obtain ⟨D, hD_pos, hD_bd⟩ := exists_rpow_mul_exp_bound
      (mul_nonneg (Nat.cast_nonneg n) hk_pos.le) Real.pi_pos
    refine ⟨C₀ * (c⁻¹) ^ ((k : ℝ) / 2) * D * S_exp, by positivity, fun z hz ↦ ?_⟩
    let P : ℝ := ∏ w : InfinitePlace F, (z w).im
    have hP_pos : 0 < P := prod_im_pos z
    rw [← show ‖((P ^ ((k : ℝ) / 2) : ℝ) : ℂ) * φ z‖ = P ^ ((k : ℝ) / 2) * ‖φ z‖ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)]]
    refine ((hasSum_fourier_of_isBigO hhol hper hbdd z).mul_left ((P ^ ((k : ℝ) / 2) : ℝ) : ℂ)).norm_le_of_bounded
      (hsum_exp.hasSum.mul_left (C₀ * (c⁻¹) ^ ((k : ℝ) / 2) * D)) fun b ↦ ?_
    by_cases hfc : fourierCoeff I φ b.1 = 0
    · simp only [hfc, zero_mul, mul_zero, norm_zero]; split_ifs <;> positivity
    have hbp : NumberField.IsTotallyPositive b.1 :=
      (fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd hfc).resolve_left fun hb0 ↦ hfc (hb0 ▸ hfc0)
    let Sz : ℝ := ∑ w : InfinitePlace F, realEmb w b.1 * (z w).im
    have hSz_pos : 0 < Sz := Finset.sum_pos (fun w _ ↦ mul_pos
      (NumberField.isTotallyPositive_iff.mp hbp w (IsTotallyReal.isReal w)) (z w).im_pos) Finset.univ_nonempty
    have hnn : ∀ w ∈ (Finset.univ : Finset (InfinitePlace F)), 0 ≤ realEmb w b.1 * (z w).im := fun w _ ↦
      mul_nonneg (NumberField.isTotallyPositive_iff.mp hbp w (IsTotallyReal.isReal w)).le (z w).im_pos.le
    have hprod_le : (∏ w : InfinitePlace F, realEmb w b.1) * P ≤ Sz ^ n := by
      rw [← Finset.prod_mul_distrib]
      exact (Finset.prod_le_prod₀ hnn fun w hw ↦ Finset.single_le_sum (fun v hv ↦ hnn v hv) hw).trans
        (by simp [Sz, n])
    have hP_pow : P ^ ((k : ℝ) / 2) ≤ (c⁻¹) ^ ((k : ℝ) / 2) * Sz ^ ((n : ℝ) * ((k : ℝ) / 2)) := by
      have h1 := Real.rpow_le_rpow hP_pos.le ((le_inv_mul_iff₀ hc_pos).mpr
        ((mul_le_mul_of_nonneg_right (hc_bd b.1 b.2 hbp) hP_pos.le).trans hprod_le)) hk_pos.le
      rwa [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (pow_nonneg hSz_pos.le _),
        ← Real.rpow_natCast Sz n, ← Real.rpow_mul hSz_pos.le] at h1
    have hSy := hSy_bd hbp hz
    rw [show ‖((P ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (fourierCoeff I φ b.1 * eF b.1 z)‖ =
      P ^ ((k : ℝ) / 2) * (‖fourierCoeff I φ b.1‖ * ‖eF b.1 z‖) by rw [norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)], heF_norm]
    have hexp_split : Real.exp ((Real.pi * y₀ / 2) * ∑ w, realEmb w b.1) * Real.exp (-2 * Real.pi * Sz) ≤
        Real.exp (-Real.pi * Sz) * Real.exp (-(Real.pi * y₀ / 2) * ∑ w, realEmb w b.1) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc P ^ ((k : ℝ) / 2) * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * Sz))
        ≤ P ^ ((k : ℝ) / 2) * (C₀ * Real.exp ((Real.pi * y₀ / 2) * ∑ w, realEmb w b.1) *
            Real.exp (-2 * Real.pi * Sz)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hcoeff_bd b.1) (Real.exp_pos _).le) (Real.rpow_nonneg hP_pos.le _)
      _ ≤ ((c⁻¹) ^ ((k : ℝ) / 2) * Sz ^ ((n : ℝ) * ((k : ℝ) / 2))) * (C₀ * (Real.exp (-Real.pi * Sz) *
            Real.exp (-(Real.pi * y₀ / 2) * ∑ w, realEmb w b.1))) := mul_le_mul hP_pow
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_split hC₀) (by positivity) (by positivity)
      _ = (C₀ * (c⁻¹) ^ ((k : ℝ) / 2) * (Sz ^ ((n : ℝ) * ((k : ℝ) / 2)) * Real.exp (-Real.pi * Sz))) *
            Real.exp (-(Real.pi * y₀ / 2) * ∑ w, realEmb w b.1) := by ring
      _ ≤ (C₀ * (c⁻¹) ^ ((k : ℝ) / 2) * D) * if NumberField.IsTotallyPositive b.1 then
            Real.exp (-(Real.pi * y₀ / 2) * ∑ w, realEmb w b.1) else 0 := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hbp h]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD_bd Sz hSz_pos)
            (mul_nonneg hC₀ (Real.rpow_nonneg (inv_nonneg.mpr hc_pos.le) _))) (Real.exp_pos _).le

private theorem norm_fourierCoeff_le_exp_of_weightedNorm_le {k : ℤ}
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hper : IsPeriodic I φ) {M : ℝ}
    (hφ : ∀ z : HilbertHalfSpace F,
      (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖φ z‖ ≤ M)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) (b : F) :
    ‖fourierCoeff I φ b‖ ≤
      M * (∏ w : InfinitePlace F, y w) ^ (-(k : ℝ) / 2) *
        Real.exp (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b * y w) := by
  have hy_pos : 0 < ∏ w : InfinitePlace F, y w := Finset.prod_pos fun w _ ↦ hy w
  have hC : ∀ t ∈ unitCube I,
      ‖φ (realLinCombAt I y hy t)‖ ≤ M * (∏ w : InfinitePlace F, y w) ^ (-(k : ℝ) / 2) := fun t _ ↦ by
    let z := realLinCombAt I y hy t
    have him : ∏ w : InfinitePlace F, (z w).im = ∏ w, y w := by simp [z, realLinCombAt_im]
    have hle : ‖φ z‖ ≤ M * ((∏ w : InfinitePlace F, y w) ^ ((k : ℝ) / 2))⁻¹ :=
      (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy_pos ((k : ℝ) / 2))).mpr
        (by have hz := hφ z; rwa [him, mul_comm] at hz)
    rwa [← Real.rpow_neg hy_pos.le, ← neg_div] at hle
  exact norm_fourierCoeff_le_exp hhol hper y hy hC b

/-- Cauchy estimate for totally positive Fourier coefficients from a global weighted-norm bound
`(∏_w Im z_w)^{k/2} · ‖φ(z)‖ ≤ M`, evaluated along the horizontal slice `y_w = s / τ_w(b)`. -/
theorem norm_fourierCoeff_le_of_weightedNorm_le {k : ℤ} {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ z : HilbertHalfSpace F,
      (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖φ z‖ ≤ M)
    {b : F} (hb : NumberField.IsTotallyPositive b) {s : ℝ} (hs : 0 < s) :
    ‖fourierCoeff I φ b‖ ≤
      M * (∏ w : InfinitePlace F, realEmb w b) ^ ((k : ℝ) / 2) *
        s ^ (-(Fintype.card (InfinitePlace F) : ℝ) * (k : ℝ) / 2) *
        Real.exp (2 * Real.pi * (Fintype.card (InfinitePlace F) : ℝ) * s) := by
  let _ := hM
  have hb_pos : ∀ w, 0 < realEmb w b := fun w ↦
    NumberField.isTotallyPositive_iff.mp hb w (IsTotallyReal.isReal w)
  have hB_pos : 0 < ∏ w : InfinitePlace F, realEmb w b := Finset.prod_pos fun w _ ↦ hb_pos w
  let y : InfinitePlace F → ℝ := fun w ↦ s / realEmb w b
  let n : ℕ := Fintype.card (InfinitePlace F)
  have hmain := norm_fourierCoeff_le_exp_of_weightedNorm_le hhol hper hφ y
    (fun w ↦ div_pos hs (hb_pos w)) b
  have hprod : (∏ w : InfinitePlace F, y w) ^ (-(k : ℝ) / 2) =
      (∏ w : InfinitePlace F, realEmb w b) ^ ((k : ℝ) / 2) * s ^ (-(n : ℝ) * (k : ℝ) / 2) := by
    rw [show ∏ w : InfinitePlace F, y w = s ^ n / ∏ w : InfinitePlace F, realEmb w b by simp [y, n],
      Real.div_rpow (pow_nonneg hs.le _) hB_pos.le, div_eq_mul_inv, ← Real.rpow_neg hB_pos.le,
      neg_div, neg_neg, ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le]; ring_nf
  have hsum : ∑ w : InfinitePlace F, realEmb w b * y w = (n : ℝ) * s := by
    have ht (w : InfinitePlace F) : realEmb w b * y w = s := mul_div_cancel₀ s (hb_pos w).ne'
    simp [ht, n]
  rw [hprod, hsum] at hmain; simpa [n, mul_assoc] using hmain

/-- Cauchy estimate for the constant Fourier coefficient `b = 0` from a global weighted-norm bound,
evaluated along `y_w = s`. -/
theorem norm_fourierCoeff_zero_le_of_weightedNorm_le {k : ℤ} {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ z : HilbertHalfSpace F,
      (∏ w : InfinitePlace F, (z w).im) ^ ((k : ℝ) / 2) * ‖φ z‖ ≤ M)
    {s : ℝ} (hs : 0 < s) :
    ‖fourierCoeff I φ 0‖ ≤
      M * s ^ (-(Fintype.card (InfinitePlace F) : ℝ) * (k : ℝ) / 2) := by
  let _ := hM
  have hmain := norm_fourierCoeff_le_exp_of_weightedNorm_le hhol hper hφ (fun _ ↦ s) (fun _ ↦ hs) 0
  have hpow : (∏ _ : InfinitePlace F, s) ^ (-(k : ℝ) / 2) =
      s ^ (-(Fintype.card (InfinitePlace F) : ℝ) * (k : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast s, ← Real.rpow_mul hs.le,
      show (Fintype.card (InfinitePlace F) : ℝ) * (-(k : ℝ) / 2) =
        -(Fintype.card (InfinitePlace F) : ℝ) * (k : ℝ) / 2 by ring]
  rw [hpow] at hmain; simpa using hmain

end TotallyReal

end Lib.HilbertModularForms
