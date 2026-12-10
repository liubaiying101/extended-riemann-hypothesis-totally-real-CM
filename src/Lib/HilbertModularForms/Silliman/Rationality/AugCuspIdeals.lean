module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionAnalytic
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Lib.Speed

/-!
# General-`δ` Cusp Ideals, Half-Space Inversion, and Coset Phases

For any `δ ∈ GL2Plus F` with `δ 1 0 ≠ 0`, defines:
- `cuspDualUnit he hn ac`: `M = (n e)⁻¹ 𝔡⁻¹ ⊔ ac · 𝓞_F` (uniform across `a = 0` and `a ≠ 0`),
- `cuspBaseUnit he hn ac`: `J_K = (n e · M)⁻¹ 𝔡⁻¹ ≤ 1`,
- `cuspPeriodUnit he hn ac`: `I = 2 · J_K ≤ 1`,
- `cuspZ`, `cuspInvZeta`, and `smul_eq_div_add_cuspInvZeta`,
- `cuspCosetPhase`, `cuspCosetPhase_add_period`, and `cuspGaussSum`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section CuspIdeals

/-- Nonzero fractional ideal `M = (n e)⁻¹ 𝔡⁻¹ ⊔ ac · 𝓞_F` (uniform across `ac = 0` and `ac ≠ 0`). -/
def cuspDualUnit {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  let base : FractionalIdeal (𝓞 F)⁰ F :=
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  have hbase_ne : base ≠ 0 :=
    mul_ne_zero (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  Units.mk0 (base ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ ac) fun h0 ↦ hbase_ne <|
    le_antisymm (le_sup_left.trans h0.le) (FractionalIdeal.zero_le _)

/-- Base fractional ideal `J_K = (n e · M)⁻¹ 𝔡⁻¹ ≤ 1`. -/
def cuspBaseUnit {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  let uNE : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he))
  let uD : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  (uNE * cuspDualUnit he hn ac)⁻¹ * uD

/-- Period fractional ideal `I = 2 · J_K ≤ 1`. -/
def cuspPeriodUnit {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero) * cuspBaseUnit he hn ac

omit [NumberField.IsTotallyReal F] in
lemma cuspBaseUnit_val {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
        (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  simp [cuspBaseUnit]

omit [NumberField.IsTotallyReal F] in
lemma cuspBaseUnit_le_one {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
  have hneI : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)
  have hle : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
        (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := by
    calc FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
        = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
            ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hneI, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left le_sup_left (FractionalIdeal.zero_le _)
  have hM := mul_le_mul_of_nonneg_left hle (FractionalIdeal.zero_le
    ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
      (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹))
  rw [inv_mul_cancel₀ (mul_ne_zero hneI (cuspDualUnit he hn ac).ne_zero)] at hM
  rwa [cuspBaseUnit_val]

omit [NumberField.IsTotallyReal F] in
lemma cuspPeriodUnit_le_one {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
  calc (cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)
      = FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) *
          (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := rfl
    _ ≤ 1 * 1 := mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr
        ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2, map_ofNat _ 2⟩))
        (cuspBaseUnit_le_one he hn ac)
    _ = 1 := one_mul 1

omit [NumberField.IsTotallyReal F] in
lemma cuspBaseUnit_mul_ac_le_dual {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e * ac) *
        (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hneI : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e * ac) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
        (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left le_sup_right (FractionalIdeal.zero_le _)
  rw [cuspBaseUnit_val]
  calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e * ac) *
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
            (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      ≤ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
          (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)) *
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
            (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :=
        mul_le_mul_of_nonneg_right hle (FractionalIdeal.zero_le _)
    _ = FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hneI (cuspDualUnit he hn ac).ne_zero), one_mul]

omit [NumberField.IsTotallyReal F] in
lemma cuspBaseUnit_dual_eq {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
        (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := by
  have hneI : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)
  have hD : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  rw [cuspBaseUnit_val, mul_inv, mul_inv, inv_inv]
  calc (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
            (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
      = ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e)) *
          (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) *
          ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by ring
    _ = (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [inv_mul_cancel₀ hneI, inv_mul_cancel₀ hD, one_mul, mul_one]

/-- Integral ideal `I = (2 · J_K) ∩ 𝓞_F` inside `𝓞_F`. -/
def cuspPeriodIntIdeal {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) : Ideal (𝓞 F) :=
  ((cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap
    (Algebra.linearMap (𝓞 F) F)

omit [NumberField.IsTotallyReal F] in
lemma cuspPeriodIntIdeal_ne_bot {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    cuspPeriodIntIdeal he hn ac ≠ ⊥ := fun h0 ↦ (cuspPeriodUnit he hn ac).ne_zero <| by
  rw [← coeIdeal_comap_eq_of_le_one (cuspPeriodUnit_le_one he hn ac)]
  change (cuspPeriodIntIdeal he hn ac : FractionalIdeal (𝓞 F)⁰ F) = 0
  rw [h0]; simp

/-- Integral ideal `J_K ∩ 𝓞_F` inside `𝓞_F`. -/
def cuspBaseIntIdeal {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) : Ideal (𝓞 F) :=
  ((cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap
    (Algebra.linearMap (𝓞 F) F)

omit [NumberField.IsTotallyReal F] in
lemma cuspBaseIntIdeal_ne_bot {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    cuspBaseIntIdeal he hn ac ≠ ⊥ := fun h0 ↦ (cuspBaseUnit he hn ac).ne_zero <| by
  rw [← coeIdeal_comap_eq_of_le_one (cuspBaseUnit_le_one he hn ac)]
  change (cuspBaseIntIdeal he hn ac : FractionalIdeal (𝓞 F)⁰ F) = 0
  rw [h0]; simp

end CuspIdeals

section HalfSpaceAndPhase

lemma realEmb_det_pos_of_mem_GL2Plus {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F)
    (w : InfinitePlace F) : 0 < realEmb w (δ.det : F) := by
  have h := toGLReal_det_pos hδ w
  simpa [toGLReal, Matrix.det_fin_two, map_sub, map_mul] using h

/-- Rescaled upper-half-space point `Z_w = c_w (c_w τ_w + d_w) / Δ_w` (`Im Z_w = c_w² Im τ_w / Δ_w`). -/
def cuspZ {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 ≠ 0) (τ : HilbertHalfSpace F) :
    HilbertHalfSpace F :=
  fun w ↦ ⟨(realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) /
      (realEmb w (δ.det : F) : ℂ), by
    have hdet : 0 < realEmb w (δ.det : F) := realEmb_det_pos_of_mem_GL2Plus hδ w
    have hcw : realEmb w (δ 1 0) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hc
    have hcoeff : 0 < (realEmb w (δ 1 0)) ^ 2 / realEmb w (δ.det : F) := by positivity
    have hsplit : (realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) /
        (realEmb w (δ.det : F) : ℂ) =
      (((realEmb w (δ 1 0)) ^ 2 / realEmb w (δ.det : F) : ℝ) : ℂ) * (τ w : ℂ) +
      (((realEmb w (δ 1 0) * realEmb w (δ 1 1) / realEmb w (δ.det : F) : ℝ) : ℂ)) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdet.ne']
    rw [hsplit, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos hcoeff (τ w).im_pos⟩

/-- Inverted half-space point `ζ_w = -1 / Z_w`, so `(δ • τ)_w = (a/c)_w + ζ_w`. -/
def cuspInvZeta {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 ≠ 0) (τ : HilbertHalfSpace F) :
    HilbertHalfSpace F :=
  fun w ↦ ⟨-1 / (cuspZ hδ hc τ w : ℂ), by
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (cuspZ hδ hc τ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero _))⟩

lemma smul_eq_div_add_cuspInvZeta {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 ≠ 0)
    (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    ((δ • τ) w : ℂ) = (realEmb w (δ 0 0 / δ 1 0) : ℂ) + (cuspInvZeta hδ hc τ w : ℂ) ∧
      -1 / (cuspInvZeta hδ hc τ w : ℂ) = (cuspZ hδ hc τ w : ℂ) := by
  have hdet : 0 < realEmb w (δ.det : F) := realEmb_det_pos_of_mem_GL2Plus hδ w
  have hcw : (realEmb w (δ 1 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)
  have hden : (realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ) ≠ 0 := by
    simpa [toGLReal, UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (toGLReal w δ) (τ w)
  have hdetw : (realEmb w (δ 0 0) : ℂ) * (realEmb w (δ 1 1) : ℂ) -
      (realEmb w (δ 0 1) : ℂ) * (realEmb w (δ 1 0) : ℂ) = (realEmb w (δ.det : F) : ℂ) := by
    have h := congrArg (fun x : F ↦ (realEmb w x : ℂ)) (Matrix.det_fin_two (δ : Matrix (Fin 2) (Fin 2) F))
    simpa [map_sub, map_mul] using h.symm
  refine ⟨?_, ?_⟩
  · rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hδ w)]
    have hζ : (cuspInvZeta hδ hc τ w : ℂ) =
        -(realEmb w (δ.det : F) : ℂ) /
          ((realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ))) := by
      change -1 / ((realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) /
          (realEmb w (δ.det : F) : ℂ)) = _
      have hZne : (realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w (δ 1 1) : ℂ)) ≠ 0 := mul_ne_zero hcw hden
      field_simp [hZne, Complex.ofReal_ne_zero.mpr hdet.ne']
    rw [hζ]
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.map_apply, map_div₀, Complex.ofReal_div]
    have hden2 : (τ w : ℂ) * (realEmb w (δ 1 0) : ℂ) + (realEmb w (δ 1 1) : ℂ) ≠ 0 := by
      rwa [mul_comm]
    field_simp [hcw, hden, hden2]; linear_combination -hdetw
  · change -1 / (-1 / (cuspZ hδ hc τ w : ℂ)) = _
    have hnz : (cuspZ hδ hc τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
    field_simp [hnz]

lemma tendsto_cuspZ_atImInfty {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 ≠ 0) :
    Tendsto (cuspZ hδ hc) (atImInfty (F := F)) (atImInfty (F := F)) := by
  rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
  intro w
  have him : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap :
      Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
  have hdet : 0 < realEmb w (δ.det : F) := realEmb_det_pos_of_mem_GL2Plus hδ w
  have hcw : realEmb w (δ 1 0) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hc
  have hpos : 0 < (realEmb w (δ 1 0)) ^ 2 / realEmb w (δ.det : F) := by positivity
  have heq : (fun τ : HilbertHalfSpace F ↦ (cuspZ hδ hc τ w).im) =
      fun τ ↦ ((realEmb w (δ 1 0)) ^ 2 / realEmb w (δ.det : F)) * (τ w).im := by
    ext τ
    change ((realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) /
      (realEmb w (δ.det : F) : ℂ)).im = _
    have hsplit : (realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) /
        (realEmb w (δ.det : F) : ℂ) =
      (((realEmb w (δ 1 0)) ^ 2 / realEmb w (δ.det : F) : ℝ) : ℂ) * (τ w : ℂ) +
      (((realEmb w (δ 1 0) * realEmb w (δ 1 1) / realEmb w (δ.det : F) : ℝ) : ℂ)) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdet.ne']
    rw [hsplit, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
  exact heq ▸ him.const_mul_atTop hpos

/-- Additive/quadratic phase at cusp `a / c` for characteristic `(α, β)`. -/
def cuspCosetPhase (e : F) (n : ℕ) (ac α β : F) (m : 𝓞 F) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
    ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((m : F) + α) : ℂ) ^ 2 * (realEmb w ac : ℂ) +
        2 * (realEmb w ((m : F) + α) : ℂ) * (realEmb w β : ℂ)))

lemma cuspCosetPhase_add_period {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F)
    (δ₂ : RMTwoTorsionIndex P) (m : 𝓞 F) {z : 𝓞 F}
    (hz : z ∈ cuspPeriodIntIdeal (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac) :
    cuspCosetPhase e n ac ((r : F) * rmTwoTorsionLift0 P δ₂) ((r : F) * rmTwoTorsionLift1 P δ₂) (m + z) =
      cuspCosetPhase e n ac ((r : F) * rmTwoTorsionLift0 P δ₂) ((r : F) * rmTwoTorsionLift1 P δ₂) m := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hz' : (z : F) ∈ (cuspPeriodUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) := hz
  rw [cuspPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hz'
  obtain ⟨y, hy, hy_eq⟩ := hz'
  have hy1 : y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := cuspBaseUnit_le_one he0 hn.pos.ne' ac hy
  have hyac : (n : F) * e * ac * y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    cuspBaseUnit_mul_ac_le_dual he0 hn.pos.ne' ac
      (FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, rfl⟩)
  have h2α : (2 : F) * ((r : F) * rmTwoTorsionLift0 P δ₂) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hα : rmTwoTorsionLift0 P δ₂ ∈ rmHalfIdeal0 F := by
      dsimp only [rmTwoTorsionLift0]; split_ifs
      · exact zero_mem _
      · exact (Quotient.out δ₂.1 : rmHalfIdeal0 F).2
    rw [rmHalfIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hα
    obtain ⟨u, hu, hu_eq⟩ := hα
    have hru : (r : 𝓞 F) • u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hu
    convert hru using 1
    rw [hu_eq, Algebra.smul_def, map_natCast]; field_simp
  have h2βe : e * ((2 : F) * ((r : F) * rmTwoTorsionLift1 P δ₂)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hβ : rmTwoTorsionLift1 P δ₂ ∈ rmHalfIdeal1 P := by
      dsimp only [rmTwoTorsionLift1]; split_ifs
      · exact zero_mem _
      · exact (Quotient.out δ₂.2 : rmHalfIdeal1 P).2
    rw [rmHalfIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hβ
    obtain ⟨v, hv, hv_eq⟩ := hβ
    rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
      inv_one, mul_one] at hv
    have hve : e * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := FractionalIdeal.mul_mem_mul he.1 hv
      rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
    have hrve : (r : 𝓞 F) • (e * v) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hve
    convert hrve using 1
    rw [hv_eq, Algebra.smul_def, map_natCast]; field_simp
  let t : F := ((2 : F) * y + (2 : F) * (m : F) + (2 : F) * ((r : F) * rmTwoTorsionLift0 P δ₂)) *
      ((n : F) * e * ac * y) +
    ((n : F) * y) * (e * ((2 : F) * ((r : F) * rmTwoTorsionLift1 P δ₂)))
  have ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h2y : (2 : F) * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hs := ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (2 : 𝓞 F) hy1
      simpa [Algebra.smul_def, map_ofNat] using FractionalIdeal.mem_coeToSubmodule.mp hs
    have h2m : (2 : F) * (m : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2 * m, by simp [map_mul, map_ofNat]⟩
    have h1_mem : (2 : F) * y + (2 : F) * (m : F) + (2 : F) * ((r : F) * rmTwoTorsionLift0 P δ₂) ∈
        (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      FractionalIdeal.mem_coeToSubmodule.mp <|
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
          (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
            (FractionalIdeal.mem_coeToSubmodule.mpr h2y)
            (FractionalIdeal.mem_coeToSubmodule.mpr h2m))
          (FractionalIdeal.mem_coeToSubmodule.mpr h2α)
    have h2_mem : (n : F) * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hs := ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (n : 𝓞 F) hy1
      simpa [Algebra.smul_def, map_natCast] using FractionalIdeal.mem_coeToSubmodule.mp hs
    exact FractionalIdeal.mem_coeToSubmodule.mp <|
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
        (FractionalIdeal.mem_coeToSubmodule.mpr (by simpa [one_mul] using FractionalIdeal.mul_mem_mul h1_mem hyac))
        (FractionalIdeal.mem_coeToSubmodule.mpr (by simpa [one_mul] using FractionalIdeal.mul_mem_mul h2_mem h2βe))
  have h1 := exp_pi_I_two_trace_eq_one' ht
  unfold cuspCosetPhase
  symm
  rw [← mul_one (Complex.exp _), ← h1, ← Complex.exp_add]
  congr 1; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hzw : (realEmb w (z : F) : ℂ) = 2 * (realEmb w y : ℂ) := by
    rw [hy_eq, map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [t, map_add, map_mul, map_ofNat, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, hzw]
  ring

/-- Finite coset Gauss sum `G(δ₂)` at cusp `a / c`. -/
def cuspGaussSum (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (n r : ℕ) (hn : Odd n) (ac : F) (δ₂ : RMTwoTorsionIndex P) : ℂ :=
  let I := cuspPeriodIntIdeal (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac
  let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspPeriodIntIdeal_ne_bot _ _ _)
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  ∑ u : 𝓞 F ⧸ I,
    cuspCosetPhase e n ac ((r : F) * rmTwoTorsionLift0 P δ₂) ((r : F) * rmTwoTorsionLift1 P δ₂) u.out

end HalfSpaceAndPhase

end Lib.HilbertModularForms.Silliman.Rationality
