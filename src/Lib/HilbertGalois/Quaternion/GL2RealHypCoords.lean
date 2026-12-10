module

public import Lib.HilbertGalois.Quaternion.GL2TruncCover
public import Lib.HilbertGalois.Quaternion.HyperbolicVanishing
public import Lib.HilbertGalois.Quaternion.UhpUTCoords
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Real hyperbolic diagonalization, 1D Bergman factorization, and stabilizer action in `(u, t)` coords

Round-7 shared helper ticket (used by both `GL2HyperbolicOrbit` and `GL2MixedOrbit`):
* `bergmanDiag1D`: single-place diagonal Bergman factor on `ℍ`.
* `exists_gl2Pos_conj_diag`: diagonalization of a real hyperbolic `M ∈ GL₂⁺(ℝ)` by `h ∈ GL₂⁺(ℝ)`.
* `bergmanDiag_eq_prod_1D`: product factorization of `bergmanDiag` over `InfinitePlace F`.
* `bergmanDiag1D_conj_smul`: `GL₂⁺(ℝ)`-conjugation invariance of `bergmanDiag1D`.
* `bergmanDiag1D_diag_eq_hypKernel1D`: reduction of diagonal `bergmanDiag1D` in `uhpUTEquiv` coords
  to `hypKernel1D`.
* `stab_diag_at_place`: stabilizer elements act as pure `t`-translations in diagonalized `(u, t)`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Single-place diagonal Bergman integrand `K_k^{1D}(w, g • w) * conj(j_k(g, w)) * Im(w)^k`. -/
def bergmanDiag1D (k : ℕ) (g : GL (Fin 2) ℝ) (w : UpperHalfPlane) : ℂ :=
  bergmanFactor1D k w (g • w) *
    conj ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g w) ^ (-(k : ℤ))) *
    ((w.im : ℝ) ^ k : ℂ)

private lemma exists_gl2Pos_conj_diag_aux {M : GL (Fin 2) ℝ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab_pos : 0 < a * b) (hab_ne : a ≠ b) (P : Matrix (Fin 2) (Fin 2) ℝ) (hP_det : 0 < P.det)
    (hMP : (M : Matrix (Fin 2) (Fin 2) ℝ) * P =
      P * (TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ (h : GL (Fin 2) ℝ) (a' b' : ℝ) (ha' : a' ≠ 0) (hb' : b' ≠ 0),
      0 < (h.det : ℝ) ∧ 0 < a' * b' ∧ a' ≠ b' ∧
        h * M * h⁻¹ = TauCeti.diagGL ![Units.mk0 a' ha', Units.mk0 b' hb'] := by
  let P_gl : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP_det.ne'
  refine ⟨P_gl⁻¹, a, b, ha, hb, ?_, hab_pos, hab_ne, ?_⟩
  · simpa [P_gl, Matrix.GeneralLinearGroup.val_det_apply] using inv_pos.mpr hP_det
  · rw [inv_inv, mul_assoc P_gl⁻¹ M P_gl, inv_mul_eq_iff_eq_mul]
    refine Units.ext ?_
    simpa [P_gl] using hMP

/-- Any real hyperbolic matrix `M ∈ GL₂⁺(ℝ)` is conjugate via `h ∈ GL₂⁺(ℝ)` to a diagonal matrix
with distinct nonzero entries `a ≠ b` of the same sign (`a * b > 0`). -/
theorem exists_gl2Pos_conj_diag {M : GL (Fin 2) ℝ} (hM_det : 0 < (M.det : ℝ))
    (hM_hyp : 4 * (M.det : ℝ) < (Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2) :
    ∃ (h : GL (Fin 2) ℝ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0),
      0 < (h.det : ℝ) ∧ 0 < a * b ∧ a ≠ b ∧
        h * M * h⁻¹ = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := M
  let m00 := A 0 0; let m01 := A 0 1; let m10 := A 1 0; let m11 := A 1 1
  have hdet_eq : m00 * m11 - m01 * m10 = (M.det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have htrace_eq : Matrix.trace A = m00 + m11 := Matrix.trace_fin_two A
  rw [htrace_eq] at hM_hyp
  by_cases hm01 : m01 = 0
  · have hdet_simp : m00 * m11 = (M.det : ℝ) := by rw [← hdet_eq, hm01]; ring
    have hab_pos : 0 < m00 * m11 := hdet_simp.symm ▸ hM_det
    have ha0 : m00 ≠ 0 := left_ne_zero_of_mul hab_pos.ne'
    have hb0 : m11 ≠ 0 := right_ne_zero_of_mul hab_pos.ne'
    have hab_ne : m00 ≠ m11 := fun h ↦ by
      have hsq : (m00 + m11) ^ 2 = 4 * (m00 * m11) := by rw [h]; ring
      linarith
    let s : ℝ := if 0 < m00 - m11 then 1 else -1
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![m00 - m11, 0; m10, s]
    have hP_det : 0 < P.det := by
      rw [Matrix.det_fin_two_of]
      dsimp only [s]
      split_ifs with h
      · linarith
      · have hneg : m00 - m11 < 0 := lt_of_le_of_ne (not_lt.mp h) (sub_ne_zero.mpr hab_ne)
        linarith
    refine exists_gl2Pos_conj_diag_aux ha0 hb0 hab_pos hab_ne P hP_det ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, m00, m01, m10, m11, hm01, TauCeti.diagGL_coe, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  · let t := m00 + m11
    let D := (M.det : ℝ)
    have hΔ : 0 < t ^ 2 - 4 * D := sub_pos.mpr hM_hyp
    let δ := Real.sqrt (t ^ 2 - 4 * D)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hΔ
    have hδ_sq : δ ^ 2 = t ^ 2 - 4 * D := Real.sq_sqrt hΔ.le
    let a := (t + δ) / 2
    let b := (t - δ) / 2
    have hab_pos : 0 < a * b := by
      have h1 : a * b = D := by dsimp [a, b]; linear_combination -hδ_sq / 4
      linarith
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab_pos.ne'
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab_pos.ne'
    have hab_ne : a ≠ b := by
      have h1 : a - b = δ := by dsimp [a, b]; ring
      linarith
    let s : ℝ := if 0 < -m01 then 1 else -1
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![s * m01, m01; s * (a - m00), b - m00]
    have hP_det : 0 < P.det := by
      have h1 : P.det = (s * (-m01)) * δ := by
        rw [Matrix.det_fin_two_of]
        dsimp [a, b]
        ring
      rw [h1]
      refine mul_pos ?_ hδ_pos
      dsimp only [s]
      split_ifs with h
      · simpa using h
      · have hneg : -m01 < 0 := lt_of_le_of_ne (not_lt.mp h) (neg_ne_zero.mpr hm01)
        nlinarith
    have ha_eq : a ^ 2 - t * a + D = 0 := by dsimp [a]; linear_combination hδ_sq / 4
    have hb_eq : b ^ 2 - t * b + D = 0 := by dsimp [b]; linear_combination hδ_sq / 4
    refine exists_gl2Pos_conj_diag_aux ha0 hb0 hab_pos hab_ne P hP_det ?_
    ext i j
    fin_cases i <;> fin_cases j
    · simp [P, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
      change m00 * (s * m01) + m01 * (s * (a - m00)) = s * m01 * a; ring
    · simp [P, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
      change m00 * m01 + m01 * (b - m00) = m01 * b; ring
    · simp [P, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
      change m10 * (s * m01) + m11 * (s * (a - m00)) = s * (a - m00) * a
      linear_combination -s * (hdet_eq + ha_eq)
    · simp [P, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
      change m10 * m01 + m11 * (b - m00) = (b - m00) * b
      linear_combination -(hdet_eq + hb_eq)

/-- Product factorization of `bergmanDiag P k φ c γ z` across `InfinitePlace F`. -/
theorem bergmanDiag_eq_prod_1D (P : PolarizationData F) (k : ℕ)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (z : HilbertHalfSpace F) :
    bergmanDiag P k φ c γ z =
      φ ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c) *
        ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)) *
        ∏ τ : InfinitePlace F, bergmanDiag1D k (toGLReal τ γ) (z τ) := by
  have hdet_pos : ∀ τ, 0 < ((toGLReal τ γ).det : ℝ) := toGLReal_det_pos hγ
  have hdet_eq : ∀ τ, ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : F) := fun τ ↦ by
    simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_eq τ ▸ hdet_pos τ
  have hrpow : (∏ τ : InfinitePlace F, ((toGLReal τ γ).det : ℝ)) ^ ((k : ℝ) / 2) =
      ∏ τ : InfinitePlace F, ((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) :=
    prod_rpow_eq _ _ (fun τ _ ↦ (hdet_pos τ).le) _
  have hdet_prod : detNormFactor (k : ℤ) γ =
      ∏ τ : InfinitePlace F, ((((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [detNormFactor, Int.cast_natCast, abs_of_pos hnorm_pos, ← prod_realEmb_eq_norm]
    simp_rw [← hdet_eq]; rw [hrpow, Complex.ofReal_prod]
  have him_prod : ((prodIm z) ^ k : ℂ) = ∏ τ : InfinitePlace F, (((z τ).im : ℝ) ^ k : ℂ) := by
    rw [prodIm, Finset.prod_pow, Complex.ofReal_prod]
  simp only [bergmanDiag, bergmanDiagArch, bergmanKernel, automorphyFactor, hdet_prod,
    him_prod, map_mul, map_prod, HilbertModularForms.smul_apply, bergmanDiag1D]
  simp_rw [Finset.prod_mul_distrib]
  ring

private def denom1D (k : ℕ) (g : GL (Fin 2) ℝ) (z : UpperHalfPlane) : ℂ :=
  (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g z) ^ (-(k : ℤ))

private lemma denom1D_one (k : ℕ) (z : UpperHalfPlane) : denom1D k 1 z = 1 := by
  simp [denom1D]

private lemma denom1D_mul (k : ℕ) {g₁ g₂ : GL (Fin 2) ℝ} (hg₁ : 0 < (g₁.det : ℝ))
    (hg₂ : 0 < (g₂.det : ℝ)) (z : UpperHalfPlane) :
    denom1D k (g₁ * g₂) z = denom1D k g₁ (g₂ • z) * denom1D k g₂ z := by
  have hσ : UpperHalfPlane.σ g₂ = .refl ℝ ℂ := by rw [UpperHalfPlane.σ, ite_eq_left hg₂]
  have hdet : ((g₁ * g₂).det : ℝ) = (g₁.det : ℝ) * (g₂.det : ℝ) := by simp
  simp only [denom1D, hdet, Real.mul_rpow hg₁.le hg₂.le, Complex.ofReal_mul,
    UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply, mul_zpow]
  ring

private lemma im_pow_smul (k : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ))
    (z : UpperHalfPlane) :
    (((g • z).im : ℝ) ^ k : ℂ) = denom1D k g z * conj (denom1D k g z) * ((z.im : ℝ) ^ k : ℂ) := by
  have him : (g • z).im = (g.det : ℝ) * z.im / Complex.normSq (UpperHalfPlane.denom g z) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
  have hden_ne : (Complex.normSq (UpperHalfPlane.denom g z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g z)).ne'
  have hdet_pow : (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      conj (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (g.det : ℂ) ^ k := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hg, add_halves,
      Real.rpow_natCast, Complex.ofReal_pow]
  have hnsq_pow : (UpperHalfPlane.denom g z) ^ (-(k : ℤ)) *
      conj ((UpperHalfPlane.denom g z) ^ (-(k : ℤ))) =
      ((Complex.normSq (UpperHalfPlane.denom g z) : ℂ) ^ k)⁻¹ := by
    rw [map_zpow₀, ← mul_zpow, Complex.mul_conj, zpow_neg, zpow_natCast]
  rw [him]
  push_cast
  rw [div_pow, mul_pow, denom1D, show ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        (UpperHalfPlane.denom g z) ^ (-(k : ℤ))) *
      conj ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        (UpperHalfPlane.denom g z) ^ (-(k : ℤ))) =
      ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        conj (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) *
      ((UpperHalfPlane.denom g z) ^ (-(k : ℤ)) *
        conj ((UpperHalfPlane.denom g z) ^ (-(k : ℤ)))) by rw [map_mul]; ring,
    hdet_pow, hnsq_pow]
  field_simp [hden_ne]

/-- Conjugation invariance of `bergmanDiag1D` under `h ∈ GL₂⁺(ℝ)`. -/
theorem bergmanDiag1D_conj_smul (k : ℕ) {g h d : GL (Fin 2) ℝ}
    (hg : 0 < (g.det : ℝ)) (hh : 0 < (h.det : ℝ)) (hconj : h * g * h⁻¹ = d)
    (w : UpperHalfPlane) :
    bergmanDiag1D k g (h⁻¹ • w) = bergmanDiag1D k d w := by
  let z : UpperHalfPlane := h⁻¹ • w
  have hh_inv : 0 < (h⁻¹.det : ℝ) := by simpa using inv_pos.mpr hh
  have hhg : 0 < ((h * g).det : ℝ) := by simpa using mul_pos hh hg
  have hw_eq : h • z = w := smul_inv_smul h w
  have hd_smul : d • w = h • (g • z) := by
    rw [← hconj, ← hw_eq, ← mul_smul, show h * g * h⁻¹ * h = h * g by group, mul_smul]
  have hinv_cancel : denom1D k h⁻¹ (h • z) * denom1D k h z = 1 := by
    rw [← denom1D_mul k hh_inv hh z, inv_mul_cancel, denom1D_one]
  have hconj_inv : conj (denom1D k h⁻¹ (h • z)) * conj (denom1D k h z) = 1 := by
    rw [← map_mul, hinv_cancel, map_one]
  change bergmanFactor1D k z (g • z) * conj (denom1D k g z) * ((z.im : ℝ) ^ k : ℂ) =
    bergmanFactor1D k w (d • w) * conj (denom1D k d w) * ((w.im : ℝ) ^ k : ℂ)
  rw [hd_smul, ← hw_eq, ← hconj, denom1D_mul k hhg hh_inv (h • z), inv_smul_smul,
    denom1D_mul k hh hg z, map_mul, map_mul, im_pow_smul k hh z]
  symm
  calc bergmanFactor1D k (h • z) (h • (g • z)) *
          (conj (denom1D k h (g • z)) * conj (denom1D k g z) * conj (denom1D k h⁻¹ (h • z))) *
          (denom1D k h z * conj (denom1D k h z) * ((z.im : ℝ) ^ k : ℂ))
      = (bergmanFactor1D k (h • z) (h • (g • z)) * denom1D k h z * conj (denom1D k h (g • z))) *
          (conj (denom1D k h⁻¹ (h • z)) * conj (denom1D k h z)) *
          conj (denom1D k g z) * ((z.im : ℝ) ^ k : ℂ) := by ring
    _ = bergmanFactor1D k z (g • z) * conj (denom1D k g z) * ((z.im : ℝ) ^ k : ℂ) := by
        have hbf : bergmanFactor1D k (h • z) (h • (g • z)) * denom1D k h z * conj (denom1D k h (g • z)) =
            bergmanFactor1D k z (g • z) := bergmanFactor1D_smul k hh z (g • z)
        rw [hbf, hconj_inv]; ring

/-- Diagonal evaluation of `bergmanDiag1D` in `uhpUTEquiv (u, t)` coordinates is `t`-independent
and proportional to `hypKernel1D k (a / b) u`. -/
theorem bergmanDiag1D_diag_eq_hypKernel1D {k : ℕ} {a b : ℝ} (hab : 0 < a * b) (u t : ℝ) :
    bergmanDiag1D k (TauCeti.diagGL ![Units.mk0 a (by intro h; simp [h] at hab),
        Units.mk0 b (by intro h; simp [h] at hab)]) (uhpUTEquiv (u, t)) =
      (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k) *
        (((a / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * hypKernel1D k (a / b) u := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hab
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hab
  let g : GL (Fin 2) ℝ := TauCeti.diagGL ![Units.mk0 a ha0, Units.mk0 b hb0]
  have hdet : (g.det : ℝ) = a * b := by simp [g, TauCeti.det_diagGL, Fin.prod_univ_two]
  have hden : UpperHalfPlane.denom g (uhpUTEquiv (u, t)) = (b : ℂ) := by
    simp [g, UpperHalfPlane.denom]
  have hu : (uhpUTEquiv (u, t)).re / (uhpUTEquiv (u, t)).im = u := by
    change (u * Real.exp t) / Real.exp t = u
    exact mul_div_cancel_right₀ u (Real.exp_pos t).ne'
  rw [bergmanDiag1D, hdet, hden]
  simpa [hu] using bergmanFactor1D_diag_eq hab (uhpUTEquiv (u, t))

/-- Any stabilizer element `s ∈ stabilizer (projGamma P 𝔫 c) y` becomes diagonal after conjugating
at a real hyperbolic place `τ₀`, and hence fixes `u` while translating `t` in `uhpUTEquiv` coords. -/
theorem stab_diag_at_place (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {y : GL2PlusQuot 𝔫} (τ₀ : InfinitePlace F)
    {h : GL (Fin 2) ℝ} {a b : ℝ} {ha : a ≠ 0} {hb : b ≠ 0}
    (hab_pos : 0 < a * b) (hab_ne : a ≠ b)
    (hconj : h * toGLReal τ₀ y.out.1 * h⁻¹ = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb])
    (s : MulAction.stabilizer (projGamma P 𝔫 c) y) :
    let d := h * toGLReal τ₀ s.1.out.1 * h⁻¹
    0 < (d.det : ℝ) ∧ d.1 0 1 = 0 ∧ d.1 1 0 = 0 ∧
      ∀ u t : ℝ, uhpUTEquiv.symm (h • (toGLReal τ₀ s.1.out.1 • (h⁻¹ • uhpUTEquiv (u, t)))) =
        (u, Real.log (d.1 0 0 / d.1 1 1) + t) := by
  intro d
  have hs_pos : s.1.out.1 ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c).mp s.1.out.2).1
  have hd_pos : 0 < (d.det : ℝ) := by
    have h1 : (d.det : ℝ) = ((toGLReal τ₀ s.1.out.1).det : ℝ) := by
      have hh_ne : (h.det : ℝ) ≠ 0 := Units.ne_zero h.det
      have hdet_mul : (d.det : ℝ) = (h.det : ℝ) * ((toGLReal τ₀ s.1.out.1).det : ℝ) * (h.det : ℝ)⁻¹ := by
        simp [d]
      rw [hdet_mul, mul_assoc, mul_comm ((toGLReal τ₀ s.1.out.1).det : ℝ) _, ← mul_assoc,
        mul_inv_cancel₀ hh_ne, one_mul]
    rw [h1]
    exact toGLReal_det_pos hs_pos τ₀
  have hs_eq : (QuotientGroup.mk s.1.out : projGamma P 𝔫 c) • (QuotientGroup.mk y.out : GL2PlusQuot 𝔫) =
      QuotientGroup.mk y.out := by
    simpa only [QuotientGroup.out_eq'] using MulAction.mem_stabilizer_iff.mp s.2
  have hmem : y.out⁻¹ * ⟨s.1.out.1 * y.out.1 * s.1.out.1⁻¹, by
      rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
      exact mem_GL2Plus_iff.mp y.out.2⟩ ∈ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F) :=
    QuotientGroup.eq.mp hs_eq.symm
  obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp hmem
  have hα_eq : s.1.out.1 * y.out.1 * s.1.out.1⁻¹ =
      y.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have h1 : y.out.1⁻¹ * (s.1.out.1 * y.out.1 * s.1.out.1⁻¹) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    rw [← h1, mul_inv_cancel_left]
  let D : GL (Fin 2) ℝ := TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb]
  let r : ℝ := realEmb τ₀ (α : F)
  let r_u : ℝˣ := Units.mk0 r ((map_ne_zero (realEmb τ₀)).mpr α.ne_zero)
  have hconj_real : d * D * d⁻¹ = D * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by
    have hmap := congrArg (fun g ↦ h * toGLReal τ₀ g * h⁻¹) hα_eq
    have hsc : toGLReal τ₀ (Matrix.GeneralLinearGroup.scalar (Fin 2) α) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [toGLReal, r, r_u, Matrix.GeneralLinearGroup.coe_scalar]
    have hcomm : h * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u * h⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by
      have hc : h * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u =
          Matrix.GeneralLinearGroup.scalar (Fin 2) r_u * h := by
        apply Units.ext; ext i j
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      rw [hc, mul_inv_cancel_right]
    calc d * D * d⁻¹ = h * toGLReal τ₀ (s.1.out.1 * y.out.1 * s.1.out.1⁻¹) * h⁻¹ := by
          simp only [d, D, ← hconj, map_mul, map_inv]; group
      _ = h * toGLReal τ₀ (y.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * h⁻¹ := by rw [hmap]
      _ = (h * toGLReal τ₀ y.out.1 * h⁻¹) *
            (h * toGLReal τ₀ (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * h⁻¹) := by
          simp only [map_mul]; group
      _ = D * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by rw [hconj, hsc, hcomm]
  have hr_eq : r = 1 := by
    have htr := congrArg (fun g : GL (Fin 2) ℝ ↦ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)) hconj_real
    have htrL : Matrix.trace ((d * D * d⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = a + b := by
      change Matrix.trace ((d : Matrix (Fin 2) (Fin 2) ℝ) * (D : Matrix (Fin 2) (Fin 2) ℝ) *
        (d⁻¹ : GL (Fin 2) ℝ).1) = a + b
      rw [Matrix.trace_mul_cycle, show (d⁻¹ : GL (Fin 2) ℝ).1 * d.1 = 1 from by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one],
        Matrix.one_mul, Matrix.trace_fin_two]
      simp [D]
    have htrR : Matrix.trace ((D * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = r * (a + b) := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two]
      simp only [D, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
        one_ne_zero, Units.val_mk0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.scalar_apply, r_u]
      ring
    rw [htrL, htrR] at htr
    have hab_sum_ne : a + b ≠ 0 := fun h0 ↦ by
      have hb_neg : b = -a := by linarith
      rw [hb_neg] at hab_pos; nlinarith [sq_nonneg a]
    exact mul_left_cancel₀ hab_sum_ne (by linarith)
  have hcomm : d.1 * D.1 = D.1 * d.1 := by
    have h1 : d * D * d⁻¹ = D := by
      rw [hconj_real, show Matrix.GeneralLinearGroup.scalar (Fin 2) r_u = 1 from by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [r_u, hr_eq], mul_one]
    exact congrArg Units.val (mul_inv_eq_iff_eq_mul.mp h1)
  have hd01 : d.1 0 1 = 0 := by
    have h01 := congrFun (congrFun hcomm 0) 1
    simp only [D, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      Units.val_mk0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add] at h01
    exact (mul_eq_zero.mp (by linarith : (a - b) * d.1 0 1 = 0)).resolve_left (sub_ne_zero.mpr hab_ne)
  have hd10 : d.1 1 0 = 0 := by
    have h10 := congrFun (congrFun hcomm 1) 0
    simp only [D, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true,
      one_ne_zero, Units.val_mk0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add] at h10
    exact (mul_eq_zero.mp (by linarith : (a - b) * d.1 1 0 = 0)).resolve_left (sub_ne_zero.mpr hab_ne)
  refine ⟨hd_pos, hd01, hd10, fun u t ↦ ?_⟩
  have hdet_prod : d.1 0 0 * d.1 1 1 = (d.det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hd01, hd10]; ring
  have hd00_ne : d.1 0 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hdet_prod; linarith
  have hd11_ne : d.1 1 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdet_prod; linarith
  have hratio_pos : 0 < d.1 0 0 / d.1 1 1 := by
    rw [div_eq_mul_inv, show d.1 0 0 * (d.1 1 1)⁻¹ = (d.1 0 0 * d.1 1 1) * ((d.1 1 1) ^ 2)⁻¹ by
      field_simp [hd11_ne], hdet_prod]
    exact mul_pos hd_pos (inv_pos.mpr (sq_pos_of_ne_zero hd11_ne))
  have hsmul_eq : h • (toGLReal τ₀ s.1.out.1 • (h⁻¹ • uhpUTEquiv (u, t))) = d • uhpUTEquiv (u, t) := by
    rw [← mul_smul, ← mul_smul]
  have hcoe : ((d • uhpUTEquiv (u, t) : UpperHalfPlane) : ℂ) =
      ((d.1 0 0 / d.1 1 1 : ℝ) : ℂ) * ((uhpUTEquiv (u, t) : UpperHalfPlane) : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hd_pos]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hd01, hd10, Complex.ofReal_zero,
      zero_mul, add_zero, zero_add]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd11_ne]
  have hre : (d • uhpUTEquiv (u, t)).re = (d.1 0 0 / d.1 1 1) * (u * Real.exp t) := by
    simpa [uhpUTEquiv] using congrArg Complex.re hcoe
  have him : (d • uhpUTEquiv (u, t)).im = (d.1 0 0 / d.1 1 1) * Real.exp t := by
    simpa [uhpUTEquiv] using congrArg Complex.im hcoe
  rw [hsmul_eq]; ext
  · change (d • uhpUTEquiv (u, t)).re / (d • uhpUTEquiv (u, t)).im = u
    rw [hre, him]; field_simp [hd00_ne, hratio_pos.ne', (Real.exp_pos t).ne']
  · change Real.log (d • uhpUTEquiv (u, t)).im = Real.log (d.1 0 0 / d.1 1 1) + t
    rw [him, Real.log_mul hratio_pos.ne' (Real.exp_pos t).ne', Real.log_exp]

end Lib.HilbertGalois
