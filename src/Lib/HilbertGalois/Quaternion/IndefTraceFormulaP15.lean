module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP14
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP11
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP12
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma real_elliptic_conj_one_zero_sign {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    (htr : (Matrix.trace M.val) ^ 2 < 4 * (M.det : ℝ)) (h : GL (Fin 2) ℝ) :
    0 < (h.det : ℝ) * M.1 1 0 * (h * M * h⁻¹).1 1 0 := by
  have hc_ne : M.1 1 0 ≠ 0 := real_elliptic_one_zero_ne_zero hM htr
  let adj : Matrix (Fin 2) (Fin 2) ℝ := !![h.1 1 1, -h.1 0 1; -h.1 1 0, h.1 0 0]
  have hadj_mul : h.1 * adj = (h.det : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two] <;> ring
  have hadj_eq : (h.det : ℝ) • h⁻¹.1 = adj := by
    have h1 := congrArg (h⁻¹.1 * ·) hadj_mul
    rw [← Matrix.mul_assoc, show h⁻¹.1 * h.1 = 1 from h.inv_val, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h1
    exact h1.symm
  have hprod : 4 * ((h.det : ℝ) * M.1 1 0 * (h * M * h⁻¹).1 1 0) =
      (2 * M.1 1 0 * h.1 1 1 + (M.1 0 0 - M.1 1 1) * h.1 1 0) ^ 2 +
        (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) * (h.1 1 0) ^ 2 := by
    have hentry : (h.det : ℝ) * (h * M * h⁻¹).1 1 0 = ((h.1 * M.1) * adj) 1 0 := by
      rw [← hadj_eq, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; rfl
    rw [show 4 * ((h.det : ℝ) * M.1 1 0 * (h * M * h⁻¹).1 1 0) =
        4 * M.1 1 0 * ((h.det : ℝ) * (h * M * h⁻¹).1 1 0) by ring, hentry]
    simp only [adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  have hpos : 0 < (2 * M.1 1 0 * h.1 1 1 + (M.1 0 0 - M.1 1 1) * h.1 1 0) ^ 2 +
      (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) * (h.1 1 0) ^ 2 := by
    have h1 : 0 ≤ (2 * M.1 1 0 * h.1 1 1 + (M.1 0 0 - M.1 1 1) * h.1 1 0) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) * (h.1 1 0) ^ 2 :=
      mul_nonneg (by linarith only [htr]) (sq_nonneg _)
    by_cases hr : h.1 1 0 = 0
    · have hdet_h : h.1 0 0 * h.1 1 1 ≠ 0 := by
        have h0 : (h.det : ℝ) ≠ 0 := h.det.ne_zero
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hr, mul_zero, sub_zero] at h0
        exact h0
      have ht_ne : h.1 1 1 ≠ 0 := (mul_ne_zero_iff.mp hdet_h).2
      have hsq_pos : 0 < (2 * M.1 1 0 * h.1 1 1 + (M.1 0 0 - M.1 1 1) * h.1 1 0) ^ 2 := by
        rw [hr, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc_ne) ht_ne)
      linarith only [hsq_pos, h2]
    · have h2_pos : 0 < (4 * (M.det : ℝ) - (Matrix.trace M.val) ^ 2) * (h.1 1 0) ^ 2 :=
        mul_pos (by linarith only [htr]) (sq_pos_of_ne_zero hr)
      linarith only [h1, h2_pos]
  linarith only [hprod, hpos]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma ellOrbital1D_pi_sub {k : ℕ} (hk : 3 ≤ k) {θ s : ℝ}
    (hsin : Real.sin θ ≠ 0) (hs : s = 1 ∨ s = -1) :
    ellOrbital1D k ((-s) * (Real.pi - θ)) = (-1 : ℂ) ^ k * ellOrbital1D k (s * θ) := by
  have hsin1 : Real.sin (s * θ) ≠ 0 := by
    rcases hs with rfl | rfl <;> simpa [Real.sin_neg] using hsin
  have hsin2 : Real.sin ((-s) * (Real.pi - θ)) ≠ 0 := by
    rcases hs with rfl | rfl <;> simpa [Real.sin_neg, Real.sin_pi_sub] using hsin
  rw [ellOrbital1D_eq hk hsin2, ellOrbital1D_eq hk hsin1]
  have hpi_neg : Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (Real.pi : ℂ)) = -1 := by
    rcases hs with rfl | rfl
    · rw [show Complex.I * (((-1 : ℝ) : ℂ)) * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    · rw [show Complex.I * (((-(-1 : ℝ) : ℝ) : ℂ)) * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  have hpi_pos : Complex.exp (-Complex.I * ((-s : ℝ) : ℂ) * (Real.pi : ℂ)) = -1 := by
    rcases hs with rfl | rfl
    · rw [show -Complex.I * (((-1 : ℝ) : ℂ)) * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    · rw [show -Complex.I * (((-(-1 : ℝ) : ℝ) : ℂ)) * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hE1 : Complex.exp (Complex.I * (((-s * (Real.pi - θ) : ℝ) : ℂ))) =
      -Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) := by
    rw [show Complex.I * (((-s * (Real.pi - θ) : ℝ) : ℂ)) =
        (Complex.I * ((-s : ℝ) : ℂ) * (Real.pi : ℂ)) + (Complex.I * ((s * θ : ℝ) : ℂ)) by
      push_cast; ring, Complex.exp_add, hpi_neg]; ring
  have hE2 : Complex.exp (-Complex.I * (((-s * (Real.pi - θ) : ℝ) : ℂ))) =
      -Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) := by
    rw [show -Complex.I * (((-s * (Real.pi - θ) : ℝ) : ℂ)) =
        (-Complex.I * ((-s : ℝ) : ℂ) * (Real.pi : ℂ)) + (-Complex.I * ((s * θ : ℝ) : ℂ)) by
      push_cast; ring, Complex.exp_add, hpi_pos]; ring
  have hnum : Complex.exp (Complex.I * ((k : ℂ) - 1) * (((-s * (Real.pi - θ) : ℝ) : ℂ))) =
      (-1 : ℂ) ^ (k - 1) * Complex.exp (Complex.I * ((k : ℂ) - 1) * ((s * θ : ℝ) : ℂ)) := by
    have hk_nat : (k : ℂ) - 1 = ((k - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_nat, show Complex.I * (((k - 1 : ℕ) : ℂ)) * (((-s * (Real.pi - θ) : ℝ) : ℂ)) =
        (((k - 1 : ℕ) : ℂ) * (Complex.I * ((-s : ℝ) : ℂ) * (Real.pi : ℂ))) +
        (Complex.I * (((k - 1 : ℕ) : ℂ)) * ((s * θ : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_natCast_mul, hpi_neg]
  rw [hnum, hE1, hE2]
  have hk_pow : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_add]; ring_nf
  rw [hk_pow, show -Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) -
        -Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) =
      -(Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ))) by ring, div_neg]
  ring

def indefEllFactor (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (γ : D.Carrierˣ) : ℂ :=
  LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) *
    (((realEmb τ₀ (D.nrd γ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
    ellOrbital1D (w.k τ₀) ((if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) *
      indefEllAngle D τ₀ γ)

def indefEllFactorSigned (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (γ : D.Carrierˣ) (ε : ℤˣ) : ℂ :=
  LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) *
    (((realEmb τ₀ (D.nrd γ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
    ellOrbital1D (w.k τ₀) (((ε : ℤ) : ℝ) *
      (if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) *
      indefEllAngle D τ₀ γ)

lemma indefEllFactor_eq_signed_one (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (γ : D.Carrierˣ) :
    indefEllFactor D τ₀ hsplit w γ = indefEllFactorSigned D τ₀ hsplit w γ 1 := by
  simp [indefEllFactor, indefEllFactorSigned]

lemma indefEllFactor_conj (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F)
    {γ : D.Carrierˣ} (hγ : IsIndefElliptic D τ₀ γ) (g : D.Carrierˣ) :
    indefEllFactor D τ₀ hsplit w (g * γ * g⁻¹) =
      indefEllFactorSigned D τ₀ hsplit w γ (detSignD D τ₀ g) := by
  have htr_rep : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w (g * γ * g⁻¹)) =
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) := by
    simp only [map_mul]
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hnrd : D.nrd (g * γ * g⁻¹).val = D.nrd γ.val := nrd_conj_eq D g γ
  have hang : indefEllAngle D τ₀ (g * γ * g⁻¹) = indefEllAngle D τ₀ γ := by
    simp only [indefEllAngle, trd_conj_eq, nrd_conj_eq]
  have hM_det : 0 < ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
    rw [toGL2Real_det_eq]
    have h1 : (realEmb τ₀ (D.trd γ.val)) ^ 2 < 4 * realEmb τ₀ (D.nrd γ.val) := hγ
    linarith [sq_nonneg (realEmb τ₀ (D.trd γ.val))]
  have hM_tr : (Matrix.trace (D.toGL2Real τ₀ hsplit γ).val) ^ 2 < 4 * ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
    rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact hγ
  have hprod := real_elliptic_conj_one_zero_sign hM_det hM_tr (D.toGL2Real τ₀ hsplit g)
  rw [← map_inv, ← map_mul, ← map_mul, toGL2Real_det_eq] at hprod
  have hsign : (if 0 < (D.toGL2Real τ₀ hsplit (g * γ * g⁻¹)).1 1 0 then (1 : ℝ) else -1) =
      ((detSignD D τ₀ g : ℤ) : ℝ) * (if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then 1 else -1) := by
    have h1 : 0 < realEmb τ₀ (D.nrd g.val) * (D.toGL2Real τ₀ hsplit γ).1 1 0 *
        (D.toGL2Real τ₀ hsplit (g * γ * g⁻¹)).1 1 0 := hprod
    change _ = (((if 0 < realEmb τ₀ (D.nrd g.val) then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) * _
    by_cases hg_pos : 0 < realEmb τ₀ (D.nrd g.val) <;>
      by_cases hM_pos : 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0
    · have hp : 0 < (D.toGL2Real τ₀ hsplit (g * γ * g⁻¹)).1 1 0 := by
        nlinarith [mul_pos hg_pos hM_pos]
      simp only [hg_pos, hM_pos, hp, ↓reduceIte]; norm_num
    · have hM_ne := real_elliptic_one_zero_ne_zero hM_det hM_tr
      have hM_neg := lt_of_le_of_ne (not_lt.mp hM_pos) hM_ne
      have hn : ¬ 0 < (D.toGL2Real τ₀ hsplit (g * γ * g⁻¹)).1 1 0 := by
        nlinarith [mul_neg_of_pos_of_neg hg_pos hM_neg]
      simp only [hg_pos, hM_pos, hn, ↓reduceIte]; norm_num
    · have hg_ne : realEmb τ₀ (D.nrd g.val) ≠ 0 := (map_ne_zero (realEmb τ₀)).mpr (unit_nrd_ne_zero D g)
      have hg_neg := lt_of_le_of_ne (not_lt.mp hg_pos) hg_ne
      have hn : ¬ 0 < (D.toGL2Real τ₀ hsplit (g * γ * g⁻¹)).1 1 0 := by
        nlinarith [mul_neg_of_neg_of_pos hg_neg hM_pos]
      simp only [hg_pos, hM_pos, hn, ↓reduceIte]; norm_num
    · have hg_ne : realEmb τ₀ (D.nrd g.val) ≠ 0 := (map_ne_zero (realEmb τ₀)).mpr (unit_nrd_ne_zero D g)
      have hM_ne := real_elliptic_one_zero_ne_zero hM_det hM_tr
      have hg_neg := lt_of_le_of_ne (not_lt.mp hg_pos) hg_ne
      have hM_neg := lt_of_le_of_ne (not_lt.mp hM_pos) hM_ne
      have hp : 0 < (D.toGL2Real τ₀ hsplit (g * γ * g⁻¹)).1 1 0 := by
        nlinarith [mul_pos_of_neg_of_neg hg_neg hM_neg]
      simp only [hg_pos, hM_pos, hp, ↓reduceIte]; norm_num
  simp only [indefEllFactor, indefEllFactorSigned, htr_rep, hnrd, hang, hsign]

lemma indefEllFactor_mul_center (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (hw₀ : 3 ≤ w.k τ₀)
    (K : Subgroup D.QuatAdelic) (hZ : IndefCentralCompat D τ₀ w K)
    {γ z : D.Carrierˣ} (hγ : IsIndefElliptic D τ₀ γ) (hz : z ∈ D.centerUnitsIn K) :
    indefEllFactor D τ₀ hsplit w (γ * z) = indefEllFactor D τ₀ hsplit w γ := by
  obtain ⟨a, ha⟩ := hz.1
  have hzK : D.centerUnitsHom a ∈ D.centerUnitsIn K := ha ▸ hz
  rw [← ha]
  set x : ℝ := realEmb τ₀ (a : F)
  have hx_ne : x ≠ 0 := (map_ne_zero (realEmb τ₀)).mpr a.ne_zero
  have hx_C_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
  have htr_z : realEmb τ₀ (D.trd (γ * D.centerUnitsHom a).val) = x * realEmb τ₀ (D.trd γ.val) := by
    change realEmb τ₀ (D.trd (γ.val * algebraMap F D.Carrier a.val)) = _
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; simp [QuatAlg.trd, quatTrd, x]
  have hnrd_z : realEmb τ₀ (D.nrd (γ * D.centerUnitsHom a).val) = x ^ 2 * realEmb τ₀ (D.nrd γ.val) := by
    change realEmb τ₀ (D.nrd (γ.val * algebraMap F D.Carrier a.val)) = _
    rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by
      simp [QuatAlg.nrd, quatNrd, sq], map_mul, map_pow, mul_comm]
  have hγ_pos : 0 < realEmb τ₀ (D.nrd γ.val) := by
    have h1 : (realEmb τ₀ (D.trd γ.val)) ^ 2 < 4 * realEmb τ₀ (D.nrd γ.val) := hγ
    linarith [sq_nonneg (realEmb τ₀ (D.trd γ.val))]
  have hrep_eq : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w (γ * D.centerUnitsHom a)) =
      ((x : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ))) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) := by
    have hmul : D.indefWeightRep τ₀ w (γ * D.centerUnitsHom a) =
        ((x : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ))) • D.indefWeightRep τ₀ w γ := by
      rw [map_mul, ← hZ a hzK]
      change D.indefWeightRep τ₀ w γ ∘ₗ _ = _
      rw [LinearMap.comp_smul, LinearMap.comp_id]
    rw [hmul, map_smul, smul_eq_mul]
  have hrpow_eq :
      (((realEmb τ₀ (D.nrd (γ * D.centerUnitsHom a).val) : ℝ) ^
          (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) =
      (((|x| : ℝ) : ℂ) ^ ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀)) *
        (((realEmb τ₀ (D.nrd γ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) := by
    rw [hnrd_z, Real.mul_rpow (sq_nonneg x) hγ_pos.le, Complex.ofReal_mul]
    congr 1
    rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x),
      show (2 : ℕ) * (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) =
        (((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀ : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, Complex.ofReal_zpow]
  have hgl_eq : (D.toGL2Real τ₀ hsplit (γ * D.centerUnitsHom a)).1 1 0 =
      x * (D.toGL2Real τ₀ hsplit γ).1 1 0 := by
    rw [map_mul, toGL2Real_centerUnits']
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, x]; ring
  have hM_det : 0 < ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
    rw [toGL2Real_det_eq]; exact hγ_pos
  have hM_tr : (Matrix.trace (D.toGL2Real τ₀ hsplit γ).val) ^ 2 < 4 * ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
    rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact hγ
  have hc_ne : (D.toGL2Real τ₀ hsplit γ).1 1 0 ≠ 0 := real_elliptic_one_zero_ne_zero hM_det hM_tr
  have hsin : Real.sin (indefEllAngle D τ₀ γ) ≠ 0 := by
    have hsq : (realEmb τ₀ (D.trd γ.val) / (2 * Real.sqrt (realEmb τ₀ (D.nrd γ.val)))) ^ 2 < 1 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hγ_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num,
        div_lt_one (by positivity)]
      exact hγ
    rw [indefEllAngle, Real.sin_arccos]
    exact (Real.sqrt_pos.mpr (by linarith only [hsq])).ne'
  by_cases hx_pos : 0 < x
  · have h_abs : |x| = x := abs_of_pos hx_pos
    have hang : indefEllAngle D τ₀ (γ * D.centerUnitsHom a) = indefEllAngle D τ₀ γ := by
      simp only [indefEllAngle, htr_z, hnrd_z, Real.sqrt_mul (sq_nonneg x),
        Real.sqrt_sq hx_pos.le]
      congr 1; field_simp [hx_pos.ne']
    have hs_eq : (if 0 < (D.toGL2Real τ₀ hsplit (γ * D.centerUnitsHom a)).1 1 0 then (1 : ℝ) else -1) =
        (if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then 1 else -1) := by
      rw [hgl_eq]
      by_cases hMp : 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0
      · simp [hMp, mul_pos hx_pos hMp]
      · have hnp : ¬ 0 < x * (D.toGL2Real τ₀ hsplit γ).1 1 0 :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx_pos.le (not_lt.mp hMp))
        simp [hMp, hnp]
    have hcancel : (x : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) *
        (((|x| : ℝ) : ℂ) ^ ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀)) = 1 := by
      rw [h_abs, ← zpow_add₀ hx_C_ne,
        show ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) + ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀) = 0 by ring,
        zpow_zero]
    simp only [indefEllFactor, hrep_eq, hrpow_eq, hang, hs_eq]
    linear_combination hcancel *
      (LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) *
        (((realEmb τ₀ (D.nrd γ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
        ellOrbital1D (w.k τ₀) ((if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) *
          indefEllAngle D τ₀ γ))
  · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx_ne
    have h_abs : |x| = -x := abs_of_neg hx_neg
    have hang : indefEllAngle D τ₀ (γ * D.centerUnitsHom a) = Real.pi - indefEllAngle D τ₀ γ := by
      simp only [indefEllAngle, htr_z, hnrd_z, Real.sqrt_mul (sq_nonneg x),
        Real.sqrt_sq_eq_abs, h_abs]
      rw [show x * realEmb τ₀ (D.trd γ.val) / (2 * (-x * Real.sqrt (realEmb τ₀ (D.nrd γ.val)))) =
          -(realEmb τ₀ (D.trd γ.val) / (2 * Real.sqrt (realEmb τ₀ (D.nrd γ.val)))) by
        field_simp [hx_neg.ne'], Real.arccos_neg]
    have hs_eq : (if 0 < (D.toGL2Real τ₀ hsplit (γ * D.centerUnitsHom a)).1 1 0 then (1 : ℝ) else -1) =
        -(if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) := by
      rw [hgl_eq]
      by_cases hMp : 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0
      · simp [hMp, (mul_neg_of_neg_of_pos hx_neg hMp).not_gt]
      · have hMn := lt_of_le_of_ne (not_lt.mp hMp) hc_ne
        simp [hMp, mul_pos_of_neg_of_neg hx_neg hMn]
    have hs_or : (if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) = 1 ∨
        (if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) = -1 := by
      split_ifs <;> simp
    have hell := ellOrbital1D_pi_sub hw₀ hsin hs_or
    have hcancel : (x : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) *
        (((|x| : ℝ) : ℂ) ^ ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀)) = (-1 : ℂ) ^ (w.k τ₀) := by
      have hm_x_ne : ((-x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_pos.mpr hx_neg).ne'
      rw [h_abs, show (x : ℂ) = (-1 : ℂ) * ((-x : ℝ) : ℂ) by push_cast; ring, mul_zpow, mul_assoc,
        ← zpow_add₀ hm_x_ne,
        show ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) + ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀) = 0 by ring,
        zpow_zero, mul_one,
        show ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) = 2 * (1 - w.detPow τ₀) + (-(w.k τ₀ : ℤ)) by ring,
        zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul,
        zpow_neg, zpow_natCast, show ((-1 : ℂ) ^ (w.k τ₀))⁻¹ = (-1 : ℂ) ^ (w.k τ₀) by
          rcases Nat.even_or_odd (w.k τ₀) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, ← two_mul, pow_mul]; norm_num
          · rw [hm, pow_add, pow_mul]; norm_num]
    have h1_sq : (-1 : ℂ) ^ (w.k τ₀) * (-1 : ℂ) ^ (w.k τ₀) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    let T : ℂ := LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) *
      (((realEmb τ₀ (D.nrd γ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
      ellOrbital1D (w.k τ₀) ((if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) *
        indefEllAngle D τ₀ γ)
    simp only [indefEllFactor, hrep_eq, hrpow_eq, hang, hs_eq, hell]
    calc ((x : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ)) *
          ((((|x| : ℝ) : ℂ) ^ ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀)) *
            (((realEmb τ₀ (D.nrd γ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ (w.k τ₀) *
            ellOrbital1D (w.k τ₀)
              ((if 0 < (D.toGL2Real τ₀ hsplit γ).1 1 0 then (1 : ℝ) else -1) * indefEllAngle D τ₀ γ))
        = (((x : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) *
            (((|x| : ℝ) : ℂ) ^ ((w.k τ₀ : ℤ) - 2 + 2 * w.detPow τ₀))) * (-1 : ℂ) ^ (w.k τ₀)) * T := by
          dsimp [T]; ring
      _ = (1 : ℂ) * T := by rw [hcancel, h1_sq]
      _ = T := one_mul T

end Lib.HilbertGalois.ITF
