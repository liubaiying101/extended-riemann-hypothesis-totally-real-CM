module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.Speed

/-!
# Auxiliary Lemmas for 1D Orbital Integrals on Division Quaternion Algebras

Provides self-contained algebraic and 1D calculus building blocks for `CarayolOrbital1D`:
* **No non-central parabolics in indefinite division algebras**: for `[F : ℚ] ≥ 2` and
  `D.IsIndefiniteCurveQuat τ₀`, any `γ ∈ D.Carrierˣ` with `D.trd γ ^ 2 = 4 * D.nrd γ`
  lies in `Fˣ` (and hence `D.toGL2Real τ₀ hsplit γ` is scalar).
* **Hyperbolic polar-angle vanishing** (`k ≥ 3`, `λ > 1`):
  `∫ θ in 0..π, (λ e^{iθ} - e^{-iθ})^{-k} sin^{k-2}(θ) dθ = 0`.
* **Elliptic radial integral** (`k ≥ 3`, `‖a‖ = 1`, `a ≠ 1`):
  `∫ r in 0..1, r * (1 - r^2)^{k-2} / (1 - a r^2)^k dr = 1 / (2 (k - 1) (1 - a))`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms MeasureTheory
open scoped Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

section NoParabolic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- In a division quaternion algebra (`[F : ℚ] ≥ 2`, `D.IsIndefiniteCurveQuat τ₀`),
any element `γ : D.Carrier` satisfying `D.trd γ ^ 2 = 4 * D.nrd γ` is central (`γ ∈ F`). -/
theorem eq_algebraMap_of_trd_sq_eq_four_mul_nrd {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {γ : D.Carrier} (hpar : D.trd γ ^ 2 = 4 * D.nrd γ) :
    γ = algebraMap F D.Carrier (D.trd γ / 2) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let c : F := D.trd γ / 2
  let y : D.Carrier := γ - algebraMap F D.Carrier c
  have hy_re : y.re = 0 := by
    have htrd : D.trd γ = 2 * γ.re := rfl
    simp [y, c, htrd]
  have hnrd_eq : D.nrd γ = c ^ 2 + D.nrd y := by
    have hc : c = γ.re := by change 2 * γ.re / 2 = γ.re; field_simp
    simp only [y, hc, QuatAlg.nrd, quatNrd]
    simp; ring
  have hy_nrd : D.nrd y = 0 := by
    have h4 : (4 : F) * D.nrd γ = 4 * c ^ 2 := by
      rw [← hpar]; simp [c]; ring
    have hn : D.nrd γ = c ^ 2 := mul_left_cancel₀ (by norm_num : (4 : F) ≠ 0) h4
    exact add_left_cancel (a := c ^ 2) (by rw [← hnrd_eq, hn, add_zero])
  have hy0 : y = 0 := by
    by_contra hne
    exact nrd_ne_zero_of_indefinite hF hindef hne hy_nrd
  exact sub_eq_zero.mp hy0

/-- Consequently, `D.toGL2Real τ₀ hsplit γ` is scalar whenever `D.trd γ ^ 2 = 4 * D.nrd γ`,
so `D.Carrierˣ` contains no non-central parabolics. -/
theorem toGL2Real_scalar_of_trd_sq_eq_four_mul_nrd {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {γ : D.Carrierˣ}
    (hpar : D.trd γ.1 ^ 2 = 4 * D.nrd γ.1) :
    (D.toGL2Real τ₀ hsplit γ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.scalar (Fin 2) (realEmb τ₀ (D.trd γ.1 / 2)) := by
  have hγ := eq_algebraMap_of_trd_sq_eq_four_mul_nrd hF hindef hpar
  let φ := Classical.choice hsplit
  change φ (quatMap (realEmb τ₀) γ.1) = _
  conv_lhs => rw [hγ]
  have hmap : quatMap (realEmb τ₀) (algebraMap F D.Carrier (D.trd γ.1 / 2)) =
      algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ (D.trd γ.1 / 2)) := by
    ext <;> simp [quatMap]
  rw [hmap, φ.commutes]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]

end NoParabolic

section HyperbolicAndElliptic1DIntegrals

private lemma exp_sub_inv_ne_zero_of_one_lt {lam : ℝ} (hlam : 1 < lam) (θ : ℝ) :
    (lam : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ) ≠ 0 := by
  intro h
  have heq : (lam : ℂ) * Complex.exp (Complex.I * θ) = Complex.exp (-Complex.I * θ) :=
    sub_eq_zero.mp h
  have hnorm := congrArg (‖·‖) heq
  rw [norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp_I_mul_ofReal,
    show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
  linarith

/-- Polar-angle vanishing for hyperbolic orbital integrals (`k ≥ 3`, `λ > 1`):
`∫ θ in 0..π, (λ e^{iθ} - e^{-iθ})^{-k} sin^{k-2}(θ) dθ = 0`. -/
theorem integral_hyperbolic_polar_angle_eq_zero {k : ℕ} (hk : 3 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) :
    ∫ θ in (0 : ℝ)..Real.pi,
      ((lam : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^ (-(k : ℤ)) *
        (Real.sin θ : ℂ) ^ (k - 2) = 0 := by
  let num : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)
  let den : ℝ → ℂ := fun θ ↦ (lam : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)
  let F : ℝ → ℂ := fun θ ↦ (num θ / den θ) ^ (k - 1)
  have hnum_deriv (θ : ℝ) : HasDerivAt num
      (Complex.I * (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ))) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * t))
        (Complex.exp (Complex.I * θ) * Complex.I) θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * t))
        (Complex.exp (-Complex.I * θ) * (-Complex.I)) θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul (-Complex.I)).cexp
    convert h1.fun_sub h2 using 1; ring
  have hden_deriv (θ : ℝ) : HasDerivAt den
      (Complex.I * ((lam : ℂ) * Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ))) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (lam : ℂ) * Complex.exp (Complex.I * t))
        ((lam : ℂ) * (Complex.exp (Complex.I * θ) * Complex.I)) θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp).const_mul (lam : ℂ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * t))
        (Complex.exp (-Complex.I * θ) * (-Complex.I)) θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul (-Complex.I)).cexp
    convert h1.fun_sub h2 using 1; ring
  have hq_deriv (θ : ℝ) : HasDerivAt (fun t ↦ num t / den t)
      ((2 * Complex.I * ((lam : ℂ) - 1)) / den θ ^ 2) θ := by
    have hdiv := (hnum_deriv θ).fun_div (hden_deriv θ) (exp_sub_inv_ne_zero_of_one_lt hlam θ)
    convert hdiv using 1
    congr 1
    simp only [num, den, neg_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]; ring
  have hF_deriv (θ : ℝ) : HasDerivAt F
      (((k - 1 : ℂ) * (2 * Complex.I * ((lam : ℂ) - 1)) * (2 * Complex.I) ^ (k - 2)) *
        (den θ ^ (-(k : ℤ)) * (Real.sin θ : ℂ) ^ (k - 2))) θ := by
    have hp := (hq_deriv θ).fun_pow (k - 1)
    convert hp using 1
    have hsin : num θ = (2 * Complex.I) * (Real.sin θ : ℂ) := by
      simp only [num]
      rw [Complex.ofReal_sin, Complex.sin]
      have hne : (2 : ℂ) ≠ 0 := two_ne_zero
      field_simp [hne]; rw [Complex.I_sq]; ring
    have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2 : k - 1 - 1 = k - 2 := by omega
    have hden0 : den θ ≠ 0 := exp_sub_inv_ne_zero_of_one_lt hlam θ
    have hpow_den : den θ ^ k = den θ ^ (k - 2) * den θ ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    rw [hk1, hk2, div_pow, hsin, mul_pow]
    simp only [zpow_neg, zpow_natCast]
    rw [hpow_den]
    field_simp [hden0]; ring
  have hcont : ContinuousOn (fun θ : ℝ ↦ den θ ^ (-(k : ℤ)) * (Real.sin θ : ℂ) ^ (k - 2))
      (Set.uIcc 0 Real.pi) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ContinuousOn.zpow₀ (by fun_prop) (-(k : ℤ)) fun θ _ ↦
      Or.inl (exp_sub_inv_ne_zero_of_one_lt hlam θ)
  let c : ℂ := (k - 1 : ℂ) * (2 * Complex.I * ((lam : ℂ) - 1)) * (2 * Complex.I) ^ (k - 2)
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero (by simp) ?_)) (pow_ne_zero _ (by simp))
    · have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hF_deriv θ) (ContinuousOn.intervalIntegrable (hcont.const_smul c))
  have hF0 : F 0 = 0 := by simp [F, num, zero_pow (by omega : k - 1 ≠ 0)]
  have hFpi : F Real.pi = 0 := by
    have hnum_pi : num Real.pi = 0 := by
      simp only [num]
      rw [show -Complex.I * (Real.pi : ℂ) = ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    simp [F, hnum_pi, zero_pow (by omega : k - 1 ≠ 0)]
  rw [hF0, hFpi, sub_zero, intervalIntegral.integral_const_mul] at hint
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero hc0 hint

/-- Elliptic radial integral (`k ≥ 3`, `‖a‖ = 1`, `a ≠ 1`):
`∫ r in 0..1, r * (1 - r^2)^{k-2} / (1 - a r^2)^k = 1 / (2 (k - 1) (1 - a))`. -/
theorem integral_elliptic_radial {k : ℕ} (hk : 3 ≤ k) {a : ℂ} (ha1 : ‖a‖ = 1) (ha : a ≠ 1) :
    ∫ r in (0 : ℝ)..1,
      (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (k - 2) / (1 - a * ((r ^ 2 : ℝ) : ℂ)) ^ k =
        1 / (2 * ((k : ℂ) - 1) * (1 - a)) := by
  let den : ℝ → ℂ := fun r ↦ 1 - a * ((r ^ 2 : ℝ) : ℂ)
  have hden_ne : ∀ r ∈ Set.Icc (0 : ℝ) 1, den r ≠ 0 := by
    intro r hr h0
    have heq : a * ((r ^ 2 : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg (‖·‖) heq
    rw [norm_mul, ha1, one_mul, Complex.norm_of_nonneg (sq_nonneg r), norm_one] at hnorm
    have hr1 : r = 1 := by nlinarith [hr.1, hr.2]
    rw [hr1, one_pow, Complex.ofReal_one, mul_one] at heq
    exact ha heq
  let F : ℝ → ℂ := fun r ↦ (((1 - r ^ 2 : ℝ) : ℂ) / den r) ^ (k - 1)
  have hF_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      ((2 * ((k : ℂ) - 1) * (a - 1)) *
        ((r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (k - 2) / den r ^ k)) r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hnum : HasDerivAt (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ)) (-2 * (r : ℂ)) r := by
      have h : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id r).fun_pow 2)
      simpa [Complex.ofReal_neg, Complex.ofReal_mul] using h.ofReal_comp
    have hden' : HasDerivAt den (-2 * a * (r : ℂ)) r := by
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_id r).fun_pow 2
      have h2 := h.ofReal_comp.const_mul a
      convert (hasDerivAt_const r (1 : ℂ)).fun_sub h2 using 1
      push_cast; ring
    have hd := hden_ne r hr
    have hq := hnum.fun_div hden' hd
    have hp := hq.fun_pow (k - 1)
    convert hp using 1
    have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2 : k - 1 - 1 = k - 2 := by omega
    have hpow_den : den r ^ k = den r ^ (k - 2) * den r ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    rw [hk1, hk2, div_pow, hpow_den]
    field_simp [hd]; dsimp [den]; push_cast; ring
  have hcont_f : ContinuousOn (fun r : ℝ ↦
      (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (k - 2) / den r ^ k) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div ?_ (ContinuousOn.pow ?_ _) fun r hr ↦ pow_ne_zero _ (hden_ne r hr)
    · fun_prop
    · fun_prop
  let c : ℂ := 2 * ((k : ℂ) - 1) * (a - 1)
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (sub_ne_zero.mpr ha)
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (ContinuousOn.intervalIntegrable (hcont_f.const_smul c))
  have hF0 : F 0 = 1 := by simp [F, den]
  have hF1 : F 1 = 0 := by simp [F, zero_pow (by omega : k - 1 ≠ 0)]
  rw [hF1, hF0, zero_sub, intervalIntegral.integral_const_mul] at hint
  have heq : ∫ r in (0 : ℝ)..1,
      (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (k - 2) / den r ^ k = -1 / c :=
    eq_div_of_mul_eq hc0 (by rw [mul_comm]; exact hint)
  rw [heq]
  simp only [c]
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hk1 : (k : ℂ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    intro h; have := congrArg Complex.re h; simp at this; linarith
  field_simp [h1a, hk1]
  ring

end HyperbolicAndElliptic1DIntegrals

end Lib.HilbertGalois.Carayol
