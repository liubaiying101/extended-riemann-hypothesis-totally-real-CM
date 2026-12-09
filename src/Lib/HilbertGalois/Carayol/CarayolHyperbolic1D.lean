module

public import Lib.HilbertGalois.Carayol.CarayolBergman1D
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux
import Lib.Speed

/-!
# 1D Hyperbolic Orbital Vanishing and Absence of Non-Central Parabolics

Provides the first two local trace-formula ingredients for `CarayolOrbital1D`:
1. **No non-central parabolics in indefinite division algebras**: for `[F : ℚ] ≥ 2` and
   `D.IsIndefiniteCurveQuat τ₀`, any `γ ∈ D.Carrierˣ` with `D.trd γ ^ 2 = 4 * D.nrd γ`
   lies in `Fˣ` and `D.toGL2Real τ₀ hsplit γ` is scalar (hence not parabolic).
2. **Pointwise conjugation invariance** of `orbitalIntegrand k γ z` under `GL₂⁺(ℝ)`.
3. **Hyperbolic conjugation & orbital integral vanishing** (`k ≥ 3`): any hyperbolic
   `γ ∈ GL₂⁺(ℝ)` conjugates (up to `±γ`) to `diagGL a d` (`0 < d < a`), and its orbital
   integral over `(fun w : ℍ ↦ g • w) '' {w : ℍ | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < a / d}` vanishes.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane Lib.HilbertModularForms
open scoped ComplexConjugate MatrixGroups UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section NoParabolic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- An indefinite division quaternion algebra over `[F : ℚ] ≥ 2` contains no non-central
parabolic elements: `D.trd γ.1 ^ 2 = 4 * D.nrd γ.1` implies `γ` is central and
`D.toGL2Real τ₀ hsplit γ` is scalar (hence not parabolic). -/
theorem no_noncentral_parabolic_of_indefinite {D : QuatAlg F}
    {τ₀ : NumberField.InfinitePlace F} (hF : 2 ≤ Module.finrank ℚ F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀) {γ : D.Carrierˣ}
    (hpar : D.trd γ.1 ^ 2 = 4 * D.nrd γ.1) :
    γ.1 = algebraMap F D.Carrier (D.trd γ.1 / 2) ∧
      ¬ (D.toGL2Real τ₀ hsplit γ).IsParabolic := by
  refine ⟨eq_algebraMap_of_trd_sq_eq_four_mul_nrd hF hindef hpar, fun hP ↦ hP.1 ?_⟩
  exact ⟨realEmb τ₀ (D.trd γ.1 / 2),
    (toGL2Real_scalar_of_trd_sq_eq_four_mul_nrd hF hindef hsplit hpar).symm⟩

end NoParabolic

section OrbitalIntegrand

/-- Weight-`k` diagonal slash-Bergman orbital integrand wrt invariant `volume` (`y⁻² dx dy`) on `ℍ`. -/
def orbitalIntegrand (k : ℕ) (γ : GL (Fin 2) ℝ) (z : UpperHalfPlane) : ℂ :=
  carayolBergman1D k (γ • z) z * ((Real.sqrt γ.det.val : ℂ) ^ k) *
    (UpperHalfPlane.denom γ z) ^ (-(k : ℤ)) * (z.im : ℂ) ^ k

lemma denom_mul_of_det_pos {g h : GL (Fin 2) ℝ} (hh : 0 < h.det.val) (z : UpperHalfPlane) :
    UpperHalfPlane.denom (g * h) z =
      UpperHalfPlane.denom g ↑(h • z) * UpperHalfPlane.denom h z := by
  rw [UpperHalfPlane.denom_cocycle_σ, UpperHalfPlane.σ, ite_eq_left hh,
    ContinuousAlgEquiv.refl_apply]

lemma denom_inv_smul_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : UpperHalfPlane) :
    UpperHalfPlane.denom g⁻¹ ↑(g • z) = (UpperHalfPlane.denom g z)⁻¹ := by
  have h1 := denom_mul_of_det_pos (g := g⁻¹) (h := g) hg z
  rw [inv_mul_cancel, UpperHalfPlane.denom_one] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- Pointwise conjugation invariance of `orbitalIntegrand` under `GL₂⁺(ℝ)`. -/
theorem orbitalIntegrand_conj {g γ : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (hγ : 0 < γ.det.val)
    (k : ℕ) (z : UpperHalfPlane) :
    orbitalIntegrand k (g * γ * g⁻¹) (g • z) = orbitalIntegrand k γ z := by
  have hdet : (g * γ * g⁻¹).det.val = γ.det.val := by
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [hg.ne']
  have hact : (g * γ * g⁻¹) • (g • z) = g • (γ • z) := by simp [mul_smul, inv_smul_smul]
  have hg_inv : 0 < g⁻¹.det.val := by simp only [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.mpr hg
  have hγg_inv : 0 < (γ * g⁻¹).det.val := by simp only [map_mul, Units.val_mul]; exact mul_pos hγ hg_inv
  have hden : UpperHalfPlane.denom (g * γ * g⁻¹) ↑(g • z) =
      UpperHalfPlane.denom g ↑(γ • z) * UpperHalfPlane.denom γ ↑z * (UpperHalfPlane.denom g ↑z)⁻¹ := by
    rw [mul_assoc, denom_mul_of_det_pos hγg_inv (g • z), denom_mul_of_det_pos hg_inv (g • z),
      show (γ * g⁻¹) • (g • z) = γ • z by simp [mul_smul], inv_smul_smul,
      denom_inv_smul_of_det_pos hg z, mul_assoc]
  simp only [orbitalIntegrand, hdet, hact]; rw [hden]
  have hmul_c : carayolBergman1D k (g • (γ • z)) (g • z) * ((Real.sqrt γ.det.val : ℂ) ^ k) *
      (UpperHalfPlane.denom g ↑(γ • z) * UpperHalfPlane.denom γ ↑z *
        (UpperHalfPlane.denom g ↑z)⁻¹) ^ (-(k : ℤ)) * ((g • z).im : ℂ) ^ k =
      ((Real.sqrt γ.det.val : ℂ) ^ k) *
        (carayolBergman1D k (g • (γ • z)) (g • z) * ((g • z).im : ℂ) ^ k) *
        (UpperHalfPlane.denom g ↑(γ • z) * UpperHalfPlane.denom γ ↑z *
          (UpperHalfPlane.denom g ↑z)⁻¹) ^ (-(k : ℤ)) := by ring
  rw [hmul_c, carayolBergman1D_smul_im_pow hg k (γ • z) z]
  simp only [zpow_neg, zpow_natCast, mul_pow, inv_pow]
  field_simp [UpperHalfPlane.denom_ne_zero g (γ • z), UpperHalfPlane.denom_ne_zero γ z,
    UpperHalfPlane.denom_ne_zero g z]

theorem orbitalIntegrand_neg (k : ℕ) (γ : GL (Fin 2) ℝ) (z : UpperHalfPlane) :
    orbitalIntegrand k (-γ) z = (-1 : ℂ) ^ k * orbitalIntegrand k γ z := by
  have hdet : (-γ).det.val = γ.det.val := by simp [Matrix.det_neg]
  have hden : UpperHalfPlane.denom (-γ) z = -UpperHalfPlane.denom γ z := by
    simp [UpperHalfPlane.denom]; ring
  have hneg : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    rw [inv_eq_one_div, div_eq_iff (pow_ne_zero k (by norm_num)), ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
  simp only [orbitalIntegrand, hdet, UpperHalfPlane.neg_smul, hden, zpow_neg, zpow_natCast]
  rw [show (-UpperHalfPlane.denom γ ↑z) ^ k = (-1 : ℂ) ^ k * (UpperHalfPlane.denom γ ↑z) ^ k by
    rw [← mul_pow]; congr 1; ring, mul_inv, hneg]; ring

theorem conj_orbitalIntegrand (k : ℕ) (γ : GL (Fin 2) ℝ) (z : UpperHalfPlane) :
    starRingEnd ℂ (orbitalIntegrand k γ z) =
      carayolBergman1D k z (γ • z) * ((Real.sqrt γ.det.val : ℂ) ^ k) *
        (starRingEnd ℂ (UpperHalfPlane.denom γ z)) ^ (-(k : ℤ)) * (z.im : ℂ) ^ k := by
  simp only [orbitalIntegrand, map_mul, map_pow, map_zpow₀, Complex.conj_ofReal,
    carayolBergman1D_conj]

end OrbitalIntegrand

section HyperbolicOrbital

def mkGL2 (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) : GL (Fin 2) ℝ where
  val := M
  inv := (M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  val_inv := by
    have hdet := inv_mul_cancel₀ hM
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [← hdet, Matrix.det_fin_two]; ring
    · ring
    · ring
    · rw [← hdet, Matrix.det_fin_two]; ring
  inv_val := by
    have hdet := inv_mul_cancel₀ hM
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [← hdet, Matrix.det_fin_two]; ring
    · ring
    · ring
    · rw [← hdet, Matrix.det_fin_two]; ring
def diagGL (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) : GL (Fin 2) ℝ :=
  mkGL2 !![a, 0; 0, d] (by simp [Matrix.det_fin_two, ha, hd])
lemma diagGL_det (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) : (diagGL a d ha hd).det.val = a * d := by
  simp [diagGL, mkGL2, Matrix.det_fin_two]

lemma diagGL_smul (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (z : UpperHalfPlane) :
    ((diagGL a d ha.ne' hd.ne' • z : UpperHalfPlane) : ℂ) = ((a / d : ℝ) : ℂ) * (z : ℂ) := by
  have hdet : 0 < (diagGL a d ha.ne' hd.ne').det.val := by rw [diagGL_det]; exact mul_pos ha hd
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet z]
  simp [diagGL, mkGL2, UpperHalfPlane.num, UpperHalfPlane.denom]; ring

/-- Every orientation-preserving hyperbolic matrix `γ : GL (Fin 2) ℝ` with `0 < γ.val.trace`
conjugates in `GL₂⁺(ℝ)` to `diagGL a d` with `0 < d < a`. -/
theorem exists_conj_diag_of_isHyperbolic {γ : GL (Fin 2) ℝ} (hγ : 0 < γ.det.val)
    (hhyp : γ.IsHyperbolic) (htr : 0 < γ.val.trace) :
    ∃ (g : GL (Fin 2) ℝ) (a d : ℝ) (ha : 0 < a) (hd : 0 < d),
      0 < g.det.val ∧ d < a ∧ g⁻¹ * γ * g = diagGL a d ha.ne' hd.ne' := by
  let t := γ.val.trace
  let Δ := Real.sqrt γ.val.discr
  have hΔ : 0 < Δ := Real.sqrt_pos.mpr hhyp
  have hΔsq : Δ ^ 2 = t ^ 2 - 4 * γ.det.val := by
    rw [Real.sq_sqrt hhyp.le, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [t, Matrix.trace_fin_two, Matrix.det_fin_two]
  let a := (t + Δ) / 2
  let d := (t - Δ) / 2
  have had_sum : a + d = γ 0 0 + γ 1 1 := by simp [a, d, t, Matrix.trace_fin_two]; ring
  have had_prod : a * d = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by
    have h1 : a * d = (t ^ 2 - Δ ^ 2) / 4 := by simp [a, d]; ring
    rw [h1, hΔsq, ← Matrix.det_fin_two, ← γ.val_det_apply]; ring
  have ha : 0 < a := by positivity
  have hd : 0 < d := by
    have hprod_pos : 0 < a * d := by rw [had_prod, ← Matrix.det_fin_two, ← γ.val_det_apply]; exact hγ
    exact pos_of_mul_pos_right hprod_pos ha.le
  have hda : d < a := by simp only [a, d]; linarith
  by_cases hc : γ 1 0 = 0
  · have hdisc : γ.val.discr = (γ 0 0 - γ 1 1) ^ 2 := by
      simp [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hc]; ring
    by_cases h01 : γ 1 1 ≤ γ 0 0
    · have hlt : γ 1 1 < γ 0 0 := lt_of_le_of_ne h01 fun heq ↦ by
        have hd0 : 0 < γ.val.discr := hhyp
        rw [hdisc, heq, sub_self, zero_pow two_ne_zero] at hd0; exact lt_irrefl 0 hd0
      have hΔv : Δ = γ 0 0 - γ 1 1 := by simp [Δ, hdisc, Real.sqrt_sq (sub_nonneg.mpr h01)]
      have ha_eq : a = γ 0 0 := by simp [a, t, Matrix.trace_fin_two, hΔv]
      have hd_eq : d = γ 1 1 := by simp [d, t, Matrix.trace_fin_two, hΔv]
      let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -γ 0 1 / (γ 0 0 - γ 1 1); 0, 1]
      have hM : 0 < M.det := by simp [M, Matrix.det_fin_two]
      refine ⟨mkGL2 M hM.ne', a, d, ha, hd, hM, hda, ?_⟩
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; simp only [Units.val_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mkGL2, diagGL, M, Matrix.mul_apply, hc, ha_eq, hd_eq];
        field_simp [(sub_pos.mpr hlt).ne']; ring
    · have hlt : γ 0 0 < γ 1 1 := lt_of_not_ge h01
      have hΔv : Δ = γ 1 1 - γ 0 0 := by
        simp [Δ, show γ.val.discr = (γ 1 1 - γ 0 0) ^ 2 by rw [hdisc]; ring,
          Real.sqrt_sq (sub_nonneg.mpr hlt.le)]
      have ha_eq : a = γ 1 1 := by simp [a, t, Matrix.trace_fin_two, hΔv]; ring
      have hd_eq : d = γ 0 0 := by simp [d, t, Matrix.trace_fin_two, hΔv]; ring
      let M : Matrix (Fin 2) (Fin 2) ℝ := !![-γ 0 1 / (γ 1 1 - γ 0 0), 1; -1, 0]
      have hM : 0 < M.det := by simp [M, Matrix.det_fin_two]
      refine ⟨mkGL2 M hM.ne', a, d, ha, hd, hM, hda, ?_⟩
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; simp only [Units.val_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mkGL2, diagGL, M, Matrix.mul_apply, hc, ha_eq, hd_eq];
        field_simp [(sub_pos.mpr hlt).ne']; ring
  · let s : ℝ := if 0 < γ 1 0 then 1 else -1
    have hs_pos : 0 < s * γ 1 0 := by rcases lt_or_gt_of_ne hc with h | h <;> simp [s, h.not_gt, h]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![s * (a - γ 1 1), d - γ 1 1; s * γ 1 0, γ 1 0]
    have hM_det : M.det = Δ * (s * γ 1 0) := by
      rw [← show a - d = Δ by simp [a, d]; ring]; simp [M, Matrix.det_fin_two]; ring
    have hM : 0 < M.det := hM_det ▸ mul_pos hΔ hs_pos
    have hpoly : ∀ x : ℝ, x ^ 2 - (γ 0 0 + γ 1 1) * x + (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) = 0 →
        γ 0 0 * (x - γ 1 1) + γ 0 1 * γ 1 0 = (x - γ 1 1) * x := fun x hx ↦ by linarith
    refine ⟨mkGL2 M hM.ne', a, d, ha, hd, hM, hda, ?_⟩
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; simp only [Units.val_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkGL2, diagGL, M, Matrix.mul_apply]
    · linear_combination s * hpoly a (by rw [← had_sum, ← had_prod]; ring)
    · exact hpoly d (by rw [← had_sum, ← had_prod]; ring)
    · ring
    · ring

private lemma polarCoord_symm_im (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
  rw [Complex.polarCoord_symm_apply]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im, Complex.I_re]; ring

private lemma polar_im_pos_iff {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < (Complex.polarCoord.symm (r, θ)).im ↔ θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
  rw [polarCoord_symm_im, mul_pos_iff_of_pos_left hr]
  refine ⟨fun hsin ↦ ⟨?_, hθ.2⟩, fun h ↦ Real.sin_pos_of_pos_of_lt_pi h.1 h.2⟩
  by_contra hle; push Not at hle
  have hneg : Real.sin θ ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [hθ.1])
    rwa [Real.sin_neg, neg_nonneg] at this
  linarith

private lemma div_exp_sub_inv_ne_zero {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hda : d < a) (θ : ℝ) :
    ((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ) ≠ 0 := by
  intro h; have heq := congrArg (‖·‖) (sub_eq_zero.mp h)
  rw [norm_mul, Complex.norm_of_nonneg (div_pos ha hd).le, Complex.norm_exp_I_mul_ofReal,
    show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one] at heq
  have := (one_lt_div hd).mpr hda; linarith

private lemma hyperbolic_diag_integrand_polar {k : ℕ} (hk : 3 ≤ k) {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hda : d < a) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    r • (((Complex.polarCoord.symm (r, θ)).im⁻¹ ^ 2 : ℝ) •
        orbitalIntegrand k (diagGL a d ha.ne' hd.ne')
          (UpperHalfPlane.ofComplex (Complex.polarCoord.symm (r, θ)))) =
      (((k : ℂ) - 1) / (4 * (Real.pi : ℂ)) * (2 * Complex.I * Real.sqrt (a / d)) ^ k) *
        ((r : ℂ)⁻¹ *
          (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^
            (-(k : ℤ)) * (Real.sin θ : ℂ) ^ (k - 2)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have him_polar : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := polarCoord_symm_im r θ
  have hz_im : 0 < (Complex.polarCoord.symm (r, θ)).im := him_polar ▸ mul_pos hr hsin_pos
  set z : UpperHalfPlane := ⟨Complex.polarCoord.symm (r, θ), hz_im⟩
  have hz_exp : (z : ℂ) = (r : ℂ) * Complex.exp (Complex.I * θ) := by
    change (Complex.polarCoord.symm (r, θ) : ℂ) = _
    rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hconj_val : starRingEnd ℂ (z : ℂ) = (r : ℂ) * Complex.exp (-Complex.I * θ) := by
    rw [hz_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
  have hlam : ((diagGL a d ha.ne' hd.ne' • z : UpperHalfPlane) : ℂ) - starRingEnd ℂ (z : ℂ) =
      (r : ℂ) * (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) := by
    rw [diagGL_smul a d ha hd z, hconj_val, hz_exp]; ring
  have hsqrt : (Real.sqrt (diagGL a d ha.ne' hd.ne').det.val : ℂ) =
      (Real.sqrt (a / d) : ℂ) * (d : ℂ) := by
    rw [diagGL_det, Real.sqrt_mul ha.le, Real.sqrt_div ha.le, ← Complex.ofReal_mul]
    congr 1; field_simp [Real.sqrt_ne_zero'.mpr hd]; rw [Real.sq_sqrt hd.le]
  have hne_neg : ((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ)) ≠ 0 := by
    simpa [neg_mul] using div_exp_sub_inv_ne_zero ha hd hda θ
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz_im, him_polar, Complex.real_smul,
    Complex.real_smul, orbitalIntegrand, carayolBergman1D, hlam,
    show UpperHalfPlane.denom (diagGL a d ha.ne' hd.ne') z = (d : ℂ) by
      simp [diagGL, mkGL2, UpperHalfPlane.denom],
    show (z.im : ℂ) = (r : ℂ) * (Real.sin θ : ℂ) by
      change ((Complex.polarCoord.symm (r, θ)).im : ℂ) = _; rw [him_polar]; push_cast; rfl,
    hsqrt]
  simp only [div_pow, mul_pow, inv_eq_one_div, zpow_neg, zpow_natCast, neg_mul]
  rw [show (r : ℂ) ^ k = (r : ℂ) ^ (k - 2) * (r : ℂ) ^ 2 by rw [← pow_add, show k - 2 + 2 = k by omega],
    show (Real.sin θ : ℂ) ^ k = (Real.sin θ : ℂ) ^ (k - 2) * (Real.sin θ : ℂ) ^ 2 by
      rw [← pow_add, show k - 2 + 2 = k by omega],
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_one]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr hsin_pos.ne',
    Complex.ofReal_ne_zero.mpr hd.ne', div_exp_sub_inv_ne_zero ha hd hda θ, hne_neg]
  have hsin1 : (Real.sin θ : ℂ) * (Real.sin θ : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  linear_combination ((Real.sin θ : ℂ) ^ (k - 2) * ((k : ℂ) - 1) * (Real.sqrt (a / d) : ℂ) ^ k) * hsin1
/-- **1D Hyperbolic Orbital Integral Vanishing** (`k ≥ 3`): for `δ = diag(a, d)` (`0 < d < a`),
the orbital integral over `{z : ℍ | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < a / d}` vanishes. -/
theorem hyperbolic_diag_orbital_integral_eq_zero {k : ℕ} (hk : 3 ≤ k) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hda : d < a) :
    ∫ z in {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < a / d},
      orbitalIntegrand k (diagGL a d ha.ne' hd.ne') z = 0 := by
  let S : Set UpperHalfPlane := {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < a / d}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const (UpperHalfPlane.continuous_coe.norm.measurable)).inter
      (measurableSet_lt (UpperHalfPlane.continuous_coe.norm.measurable) measurable_const)
  rw [← integral_indicator hSm, integral_uhp_eq_setIntegral,
    show ∫ z in {z : ℂ | 0 < z.im},
        (z.im⁻¹ ^ 2 : ℝ) • S.indicator (orbitalIntegrand k (diagGL a d ha.ne' hd.ne'))
          (UpperHalfPlane.ofComplex z) =
      ∫ z : ℂ, Set.indicator ({z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < a / d})
        (fun z ↦ (z.im⁻¹ ^ 2 : ℝ) •
          orbitalIntegrand k (diagGL a d ha.ne' hd.ne') (UpperHalfPlane.ofComplex z)) z from by
      rw [← integral_indicator (measurableSet_lt measurable_const Complex.continuous_im.measurable)]
      congr 1; ext z; by_cases hz : 0 < z.im <;>
        simp [Set.indicator, hz, S, UpperHalfPlane.ofComplex_apply_of_im_pos],
    ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in Complex.polarCoord.target, _ = 0
  rw [Complex.polarCoord_target]
  let c : ℂ := ((k : ℂ) - 1) / (4 * (Real.pi : ℂ)) * (2 * Complex.I * Real.sqrt (a / d)) ^ k
  have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • Set.indicator ({z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < a / d})
          (fun z ↦ (z.im⁻¹ ^ 2 : ℝ) •
            orbitalIntegrand k (diagGL a d ha.ne' hd.ne') (UpperHalfPlane.ofComplex z))
          (Complex.polarCoord.symm p) =
      ∫ p in Set.Ico (1 : ℝ) (a / d) ×ˢ Set.Ioo (0 : ℝ) Real.pi,
        c * ((p.1 : ℂ)⁻¹ *
          (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * p.2) - Complex.exp (-Complex.I * p.2)) ^
            (-(k : ℤ)) * (Real.sin p.2 : ℂ) ^ (k - 2)) := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, θ⟩
    by_cases hp : r ∈ Set.Ioi (0 : ℝ) ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
    · have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by simp [abs_of_pos hp.1]
      have him_iff := polar_im_pos_iff hp.1 hp.2
      by_cases hmem : r ∈ Set.Ico (1 : ℝ) (a / d) ∧ θ ∈ Set.Ioo (0 : ℝ) Real.pi
      · have hz_mem : Complex.polarCoord.symm (r, θ) ∈
            {z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < a / d} :=
          ⟨him_iff.mpr hmem.2, by rw [hnorm]; exact hmem.1.1, by rw [hnorm]; exact hmem.1.2⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hz_mem, Set.indicator_of_mem hmem]
        exact hyperbolic_diag_integrand_polar hk ha hd hda hp.1 hmem.2
      · have hz_not : Complex.polarCoord.symm (r, θ) ∉
            {z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < a / d} := fun ⟨h1, h2, h3⟩ ↦
          hmem ⟨⟨hnorm ▸ h2, hnorm ▸ h3⟩, him_iff.mp h1⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hz_not, smul_zero,
          Set.indicator_of_notMem hmem]
    · have hp_not : ¬ (r ∈ Set.Ico (1 : ℝ) (a / d) ∧ θ ∈ Set.Ioo (0 : ℝ) Real.pi) :=
        fun ⟨hr1, hθ1⟩ ↦ hp ⟨lt_of_lt_of_le zero_lt_one hr1.1, ⟨by linarith [Real.pi_pos, hθ1.1], hθ1.2⟩⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp_not]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)⁻¹ *
        (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * p.2) - Complex.exp (-Complex.I * p.2)) ^
          (-(k : ℤ)) * (Real.sin p.2 : ℂ) ^ (k - 2))
      (Set.Ico (1 : ℝ) (a / d) ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
    ((((ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ Complex.ofReal_ne_zero.mpr (by linarith [hp.1.1])).mul
      (ContinuousOn.zpow₀ (by fun_prop) (-(k : ℤ)) fun p _ ↦
        Or.inl (div_exp_sub_inv_ne_zero ha hd hda p.2))).mul (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [hprod, integral_const_mul, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  dsimp only
  have hinner : ∀ r ∈ Set.Ico (1 : ℝ) (a / d),
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, (r : ℂ)⁻¹ *
        (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^
          (-(k : ℤ)) * (Real.sin θ : ℂ) ^ (k - 2) = 0 := fun r _ ↦ by
    simp_rw [mul_assoc, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_hyperbolic_polar_angle_eq_zero hk ((one_lt_div hd).mpr hda), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ico hinner, integral_zero, mul_zero]

/-- General hyperbolic orbital integral vanishing. -/
theorem hyperbolic_orbital_integral_eq_zero {k : ℕ} (hk : 3 ≤ k) {γ : GL (Fin 2) ℝ}
    (hγ : 0 < γ.det.val) (hhyp : γ.IsHyperbolic) :
    ∃ (g : GL (Fin 2) ℝ) (a d : ℝ), 0 < g.det.val ∧ 0 < d ∧ d < a ∧
      ∫ z in (fun w : UpperHalfPlane ↦ g • w) ''
          {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < a / d},
        orbitalIntegrand k γ z = 0 := by
  wlog htr : 0 < γ.val.trace generalizing γ
  · have htr_ne : γ.val.trace ≠ 0 := by
      intro h0; have hd0 : 0 < γ.val.discr := hhyp
      have hdiscr : γ.val.discr = -4 * γ.det.val := by
        rw [Matrix.discr_fin_two, h0, zero_pow two_ne_zero, zero_sub, γ.val_det_apply]; ring
      linarith
    obtain ⟨g, a, d, hg, hd, hda, hint⟩ := @this (-γ) (by simpa [Matrix.det_neg] using hγ)
      hhyp.neg (by simpa [Matrix.trace_neg] using lt_of_le_of_ne (not_lt.mp htr) htr_ne)
    refine ⟨g, a, d, hg, hd, hda, ?_⟩
    simp_rw [show ∀ z, orbitalIntegrand k γ z = (-1 : ℂ) ^ k * orbitalIntegrand k (-γ) z from
      fun z ↦ by rw [orbitalIntegrand_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_mul]]
    rw [integral_const_mul, hint, mul_zero]
  obtain ⟨g, a, d, ha, hd, hg, hda, hconj⟩ := exists_conj_diag_of_isHyperbolic hγ hhyp htr
  refine ⟨g, a, d, hg, hd, hda, ?_⟩
  let e : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
    ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩,
      (continuous_const_smul g).measurable, (continuous_const_smul g⁻¹).measurable⟩
  let S : Set UpperHalfPlane := {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < a / d}
  change ∫ z in e '' S, orbitalIntegrand k γ z = 0
  rw [← (MeasureTheory.measurePreserving_smul g (volume : Measure UpperHalfPlane)).setIntegral_preimage_emb
      e.measurableEmbedding (orbitalIntegrand k γ) (e '' S),
    show (fun w : UpperHalfPlane ↦ g • w) ⁻¹' (e '' S) = S from e.preimage_image S]
  have hγ_eq : γ = g * diagGL a d ha.ne' hd.ne' * g⁻¹ := by rw [← hconj]; group
  simp_rw [show ∀ w : UpperHalfPlane,
      orbitalIntegrand k γ (g • w) = orbitalIntegrand k (diagGL a d ha.ne' hd.ne') w from fun w ↦
    hγ_eq ▸ orbitalIntegrand_conj hg (by rw [diagGL_det]; exact mul_pos ha hd) k w]
  exact hyperbolic_diag_orbital_integral_eq_zero hk ha hd hda

end HyperbolicOrbital

end Lib.HilbertGalois.Carayol
