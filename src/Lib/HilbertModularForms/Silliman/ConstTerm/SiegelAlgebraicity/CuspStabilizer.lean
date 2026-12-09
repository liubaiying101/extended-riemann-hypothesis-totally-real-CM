module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Exact Cusp Stabilizer, Classical Modular Forms, and Eisenstein Majorant (`CuspStabilizer`)

1. `ClassicalModularForm` & `ClassicalModularFormSpace`: classical weight-`k` modular forms for
   `Γ ≤ GL₂⁺(F)`.
2. `ExactCuspStabilizer`: congruence subgroup `Γ ≤ GL₂⁺(F)` with exact cusp stabilizer `(L, U)` at
   `∞` (`Γ_∞ = N ⋊ U`), denominator ideal `I_row`, and contained principal congruence level `M_cong`.
3. `rightCosetSetoid`, `cuspStab`, `cuspStabUnip`.
4. `denom_compare_le`, `denom_ge_of_im_ge`, `shimizu_lower_bound`, and
   `summable_denom_inv_pow_four`: elementary Möbius denominator comparison + `k = 4` Eisenstein
   majorant on right cosets `Γ_∞ \ Γ`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section CuspStabilizer

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Classical weight-`k` Hilbert modular form for a subgroup `Γ ≤ GL (Fin 2) F`. -/
def ClassicalModularForm (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ)
    (φ : HilbertHalfSpace F → ℂ) : Prop :=
  IsHolomorphic φ ∧
    (∀ γ ∈ Γ, slash k γ φ = φ) ∧
    (∀ γ₀ ∈ GL2Plus F, slash k γ₀ φ =O[atImInfty] fun _ ↦ (1 : ℂ))

/-- Classical weight-`k` Hilbert modular forms as a `ℂ`-subspace of `HilbertHalfSpace F → ℂ`. -/
def ClassicalModularFormSpace (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ) :
    Submodule ℂ (HilbertHalfSpace F → ℂ) where
  carrier := { φ | ClassicalModularForm Γ k φ }
  zero_mem' := ⟨isHolomorphic_zero, fun γ _ ↦ by ext z; simp [slash],
    fun γ₀ _ ↦ by
      have h0 : slash k γ₀ (0 : HilbertHalfSpace F → ℂ) = 0 := by ext z; simp [slash]
      rw [h0]; exact Asymptotics.isBigO_zero _ _⟩
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1, fun γ hγ ↦ by
      ext z; change automorphyFactor k γ z * (φ (γ • z) + ψ (γ • z)) = φ z + ψ z
      rw [mul_add, show automorphyFactor k γ z * φ (γ • z) = φ z from congrFun (hφ.2.1 γ hγ) z,
        show automorphyFactor k γ z * ψ (γ • z) = ψ z from congrFun (hψ.2.1 γ hγ) z],
    fun γ₀ hγ₀ ↦ by
      have hadd : slash k γ₀ (φ + ψ) = slash k γ₀ φ + slash k γ₀ ψ := by
        ext z; simp [slash, mul_add]
      rw [hadd]; exact (hφ.2.2 γ₀ hγ₀).add (hψ.2.2 γ₀ hγ₀)⟩
  smul_mem' c {φ} hφ := ⟨hφ.1.smul c, fun γ hγ ↦ by
      ext z; change automorphyFactor k γ z * (c * φ (γ • z)) = c * φ z
      rw [mul_left_comm, show automorphyFactor k γ z * φ (γ • z) = φ z from congrFun (hφ.2.1 γ hγ) z],
    fun γ₀ hγ₀ ↦ by
      have hsm : slash k γ₀ (c • φ) = c • slash k γ₀ φ := by
        ext z; simp [slash, mul_left_comm]
      rw [hsm]; exact (hφ.2.2 γ₀ hγ₀).const_smul_left c⟩

/-- Arithmetic congruence subgroup `Γ ≤ GL₂⁺(F)` with exact cusp stabilizer `(L, U)` at `∞`. -/
structure ExactCuspStabilizer (Γ : Subgroup (GL (Fin 2) F))
    (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L) where
  hΓ_pos : Γ ≤ GL2Plus F
  hdet_norm : ∀ γ ∈ Γ, |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1
  I_row : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hrow_mem : ∀ γ ∈ Γ, ∀ i j : Fin 2,
    (γ : Matrix (Fin 2) (Fin 2) F) i j ∈ (I_row : FractionalIdeal (𝓞 F)⁰ F)
  M_cong : (Ideal (𝓞 F))⁰
  hcong_le : ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
    diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ Γ
  hMhi_dual_trans : ∀ b ∈ FractionalIdeal.dual ℤ ℚ (M_hi : FractionalIdeal (𝓞 F)⁰ F),
    Matrix.GeneralLinearGroup.upperRightHom b ∈ Γ
  hΓ₀_trans : ∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
    (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
    ∀ ν ∈ L, ∃ m : ℤ, Algebra.trace ℚ F
      (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1)) = m
  hΓ₀_exact : ∀ ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F),
    (∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
      ∃ m : ℤ, Algebra.trace ℚ F
        (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1)) = m) →
    ν ∈ L
  hΓ_inf_unit_mem : ∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
    ∃ u ∈ U, (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = ((u : 𝓞 F) : F)
  hΓ_inf_unit_lift : ∀ u ∈ U, ∃ d : Fˣ,
    Matrix.GeneralLinearGroup.scalar (Fin 2) d *
      diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 ∈ Γ

/-- Right-coset setoid `H \ G` defined by `a * b⁻¹ ∈ H`. -/
def rightCosetSetoid {G : Type*} [Group G] (H : Subgroup G) : Setoid G where
  r a b := a * b⁻¹ ∈ H
  iseqv :=
    { refl := fun a ↦ by simp
      symm := fun {a b} h ↦ by simpa using H.inv_mem h
      trans := fun {a b c} h1 h2 ↦ by
        have := H.mul_mem h1 h2
        simpa [mul_assoc] using this }

/-- Upper-triangular stabilizer `Γ_∞ = { γ ∈ Γ | γ 1 0 = 0 }` as a subgroup of `Γ`. -/
def cuspStab (Γ : Subgroup (GL (Fin 2) F)) : Subgroup Γ where
  carrier := { γ : Γ | (γ.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 at ha
    change (b.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 at hb
    show ((a * b).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb,
      mul_zero, zero_mul, add_zero]
  inv_mem' {a} ha := by
    change (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 at ha
    show ((a⁻¹).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Subgroup.coe_inv]
    have hmul : ((a.1⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (a.1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h10 := congrFun (congrFun hmul 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, ha, mul_zero, add_zero] at h10
    have ha00 : (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h0 ↦ by
      have hdet : (a.1.det : F) = 0 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, ha]; ring
      exact a.1.det.ne_zero hdet
    exact (mul_eq_zero.mp h10).resolve_right ha00

/-- Scalar-times-unipotent stabilizer `Γ_∞^0 = { γ ∈ Γ | γ 1 0 = 0 ∧ γ 0 0 = γ 1 1 }`. -/
def cuspStabUnip (Γ : Subgroup (GL (Fin 2) F)) : Subgroup Γ where
  carrier := { γ : Γ | (γ.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (γ.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ.1 : Matrix (Fin 2) (Fin 2) F) 1 1 }
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    change (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (a.1 : Matrix (Fin 2) (Fin 2) F) 1 1 at ha
    change (b.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (b.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (b.1 : Matrix (Fin 2) (Fin 2) F) 1 1 at hb
    refine ⟨(cuspStab Γ).mul_mem ha.1 hb.1, ?_⟩
    show ((a * b).1 : Matrix (Fin 2) (Fin 2) F) 0 0 = ((a * b).1 : Matrix (Fin 2) (Fin 2) F) 1 1
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1,
      ha.2, hb.2, mul_zero, zero_mul, add_zero, zero_add]
  inv_mem' {a} ha := by
    change (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (a.1 : Matrix (Fin 2) (Fin 2) F) 1 1 at ha
    have h10 : ((a⁻¹).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := (cuspStab Γ).inv_mem ha.1
    refine ⟨h10, ?_⟩
    show ((a⁻¹).1 : Matrix (Fin 2) (Fin 2) F) 0 0 = ((a⁻¹).1 : Matrix (Fin 2) (Fin 2) F) 1 1
    rw [Subgroup.coe_inv] at h10 ⊢
    have hmul : ((a.1⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (a.1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h00 := congrFun (congrFun hmul 0) 0
    have h11 := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, ha.1, h10,
      mul_zero, add_zero, zero_mul, zero_add] at h00 h11
    have ha11 : (a.1 : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := fun h0 ↦ by
      have hdet : (a.1.det : F) = 0 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, ha.1]; ring
      exact a.1.det.ne_zero hdet
    rw [ha.2] at h00
    exact mul_right_cancel₀ ha11 (h00.trans h11.symm)

/-- Elementary Möbius denominator comparison: `‖c z₀ + d‖ ≤ (1 + ‖z - z₀‖ / Im z) * ‖c z + d‖`. -/
lemma denom_compare_le (c d : ℝ) (z z₀ : UpperHalfPlane) :
    ‖(c : ℂ) * (z₀ : ℂ) + d‖ ≤ (1 + ‖(z : ℂ) - (z₀ : ℂ)‖ / z.im) * ‖(c : ℂ) * (z : ℂ) + d‖ := by
  have hsplit : (c : ℂ) * (z₀ : ℂ) + d =
      ((c : ℂ) * (z : ℂ) + d) - (c : ℂ) * ((z : ℂ) - (z₀ : ℂ)) := by ring
  have hc_le : |c| ≤ ‖(c : ℂ) * (z : ℂ) + d‖ / z.im := by
    rw [le_div_iff₀ z.im_pos, ← abs_of_pos z.im_pos, ← abs_mul]
    have him : ((c : ℂ) * (z : ℂ) + d).im = c * z.im := by simp
    rw [← him]; exact Complex.abs_im_le_norm _
  calc ‖(c : ℂ) * (z₀ : ℂ) + d‖
      ≤ ‖(c : ℂ) * (z : ℂ) + d‖ + ‖(c : ℂ) * ((z : ℂ) - (z₀ : ℂ))‖ := by
        rw [hsplit]; exact norm_sub_le _ _
    _ = ‖(c : ℂ) * (z : ℂ) + d‖ + |c| * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(c : ℂ) * (z : ℂ) + d‖ + (‖(c : ℂ) * (z : ℂ) + d‖ / z.im) * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
        gcongr
    _ = (1 + ‖(z : ℂ) - (z₀ : ℂ)‖ / z.im) * ‖(c : ℂ) * (z : ℂ) + d‖ := by ring

/-- Monotonicity of `‖c (x + i y) + d‖` in `y ≥ 0`. -/
lemma denom_ge_of_im_ge (c d x y₁ y₂ : ℝ) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    ‖(c : ℂ) * ((x : ℂ) + (y₁ : ℂ) * Complex.I) + d‖ ≤
      ‖(c : ℂ) * ((x : ℂ) + (y₂ : ℂ) * Complex.I) + d‖ := by
  have hsq : Complex.normSq ((c : ℂ) * ((x : ℂ) + (y₁ : ℂ) * Complex.I) + d) ≤
      Complex.normSq ((c : ℂ) * ((x : ℂ) + (y₂ : ℂ) * Complex.I) + d) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add]
    have h1 : (c * y₁) ^ 2 ≤ (c * y₂) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hy) (sq_nonneg c)
    nlinarith
  rw [Complex.norm_def, Complex.norm_def]
  exact Real.sqrt_le_sqrt hsq

omit [NumberField.IsTotallyReal F] in
/-- Shimizu-type norm lower bound for nonzero entries in a fractional ideal `I`. -/
lemma shimizu_lower_bound {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {c : F}
    (hc : c ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hc0 : c ≠ 0) :
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
      |(Algebra.norm ℚ c : ℝ)| := by
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
      ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hc) bot_le).trans_eq
      (by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I)])
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hJ0 : J ≠ ⊥ := fun hb ↦
    (mul_eq_zero.mp (by rw [← hJ, hb, FractionalIdeal.coeIdeal_bot])).elim
      (fun h ↦ hc0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)) (Units.ne_zero I⁻¹)
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (↑J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ0))
  rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton] at h1
  have hIpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hprod : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I),
      FractionalIdeal.absNorm_one]
  exact_mod_cast (by
    have hm := mul_le_mul_of_nonneg_left h1 hIpos.le
    rwa [mul_one, mul_left_comm, hprod, mul_one] at hm)

/-- `k = 4` Eisenstein majorant on right cosets `Γ_∞ \ Γ` via `summable_partialEis`. -/
theorem summable_denom_inv_pow_four {Γ : Subgroup (GL (Fin 2) F)}
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (τ : HilbertHalfSpace F) :
    Summable fun q : Quotient (rightCosetSetoid (cuspStab Γ)) ↦
      (∏ w : InfinitePlace F,
        ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q).1) (τ w)‖) ^ (-4 : ℤ) := by
  classical
  let U_M := eisUnits E.M_cong 4
  have hUM_fi : U_M.FiniteIndex := eisUnits_finiteIndex E.M_cong 4
  let _ : MulAction U_M (F × F) := diagUnitAction U_M
  have hsum_eis := summable_partialEis hUM_fi (fun _ hu ↦ hu.2) E.I_row E.I_row 0 0 τ
    (k := 4) (s := 0) (by norm_num)
  let emb : Quotient (rightCosetSetoid (cuspStab Γ)) →
      Quotient (MulAction.orbitRel U_M (F × F)) :=
    fun q ↦ ⟦(((Quotient.out q).1 : Matrix (Fin 2) (Fin 2) F) 1 0,
      ((Quotient.out q).1 : Matrix (Fin 2) (Fin 2) F) 1 1)⟧
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ by
    obtain ⟨ε, hε⟩ := Quotient.exact h
    let γ₁ := (Quotient.out q₁).1; let γ₂ := (Quotient.out q₂).1
    have hc : ((ε.1 : 𝓞 F) : F) * (γ₂ : Matrix (Fin 2) (Fin 2) F) 1 0 =
        (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0 := congrArg Prod.fst hε
    have hd : ((ε.1 : 𝓞 F) : F) * (γ₂ : Matrix (Fin 2) (Fin 2) F) 1 1 =
        (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 1 := congrArg Prod.snd hε
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    refine Quotient.sound ?_
    show ((Quotient.out q₁ * (Quotient.out q₂)⁻¹).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    let M₁ : Matrix (Fin 2) (Fin 2) F := γ₁.1
    let M₂ : Matrix (Fin 2) (Fin 2) F := γ₂.1
    have hinv : ((γ₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        (γ₂.det : F)⁻¹ • !![M₂ 1 1, -M₂ 0 1; -M₂ 1 0, M₂ 0 0] := by
      have h1 : M₂⁻¹ = ((γ₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
        rw [Matrix.GeneralLinearGroup.coe_inv]
      rw [← h1, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
        Matrix.GeneralLinearGroup.val_det_apply]
    change (M₁ * ((γ₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 0 = 0
    rw [hinv, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, M₁, M₂,
      ← hc, ← hd]
    ring
  refine Summable.of_nonneg_of_le
    (fun _ ↦ zpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)
    (fun q ↦ ?_) (hsum_eis.comp_injective hemb_inj)
  dsimp only [Function.comp_def]
  let γ := (Quotient.out q).1
  let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq (emb q))
  have hε1 : (Quotient.out (emb q)).1 = ((ε.1 : 𝓞 F) : F) * c := (congrArg Prod.fst hε).symm
  have hε2 : (Quotient.out (emb q)).2 = ((ε.1 : 𝓞 F) : F) * d := (congrArg Prod.snd hε).symm
  have hin : inCosetPair E.I_row E.I_row 0 0 (Quotient.out (emb q)) := by
    refine ⟨?_, ?_⟩
    · rw [sub_zero, hε1]; simpa [Algebra.smul_def] using
        ((E.I_row : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε.1 : 𝓞 F)
          (E.hrow_mem γ (Quotient.out q).2 1 0)
    · rw [sub_zero, hε2]; simpa [Algebra.smul_def] using
        ((E.I_row : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε.1 : 𝓞 F)
          (E.hrow_mem γ (Quotient.out q).2 1 1)
  rw [ite_eq_left hin]
  have heis_eq : eisTerm 4 0 (Quotient.out (emb q)).1 (Quotient.out (emb q)).2 τ =
      eisTerm 4 0 c d τ := by
    rw [hε1, hε2, eisTerm_unit_smul ε.2.2]
  rw [heis_eq]
  have hcd_ne : ¬ (c = 0 ∧ d = 0) := fun ⟨hc0, hd0⟩ ↦ γ.det.ne_zero <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [c, d, hc0, hd0]
  unfold eisTerm; rw [ite_eq_right hcd_ne, norm_prod, ← Finset.prod_zpow]
  refine le_of_eq (Finset.prod_congr rfl fun w _ ↦ ?_)
  have hden : UpperHalfPlane.denom (toGLReal w γ) (τ w) =
      (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) := by
    simp [UpperHalfPlane.denom, toGLReal, c, d]
  rw [hden]; dsimp only
  rw [neg_zero, Complex.cpow_zero, mul_one, norm_zpow]

/-- Shimizu product lower bound: for `γ ∈ Γ` with `c = γ 1 0 ≠ 0`,
`δ_I * ∏_w Im τ_w ≤ ∏_w ‖denom (toGLReal w γ) (τ w)‖`. -/
lemma denom_prod_ge_of_c_ne_zero {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F}
    (hc_mem : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (hc0 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) (τ : HilbertHalfSpace F) :
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        (∏ w : InfinitePlace F, (τ w).im) ≤
      ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (τ w)‖ := by
  let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  have hnorm_prod : |(Algebra.norm ℚ c : ℝ)| = ∏ w : InfinitePlace F, |realEmb w c| := by
    rw [← prod_realEmb_eq_norm c, Finset.abs_prod]
  have hshim := shimizu_lower_bound hc_mem hc0
  rw [hnorm_prod] at hshim
  calc ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
          (∏ w : InfinitePlace F, (τ w).im)
      ≤ (∏ w : InfinitePlace F, |realEmb w c|) * (∏ w : InfinitePlace F, (τ w).im) :=
        mul_le_mul_of_nonneg_right hshim (Finset.prod_pos fun w _ ↦ (τ w).im_pos).le
    _ = ∏ w : InfinitePlace F, (|realEmb w c| * (τ w).im) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (τ w)‖ := by
        gcongr with w
        have him : (UpperHalfPlane.denom (toGLReal w γ) (τ w)).im = realEmb w c * (τ w).im := by
          simp [UpperHalfPlane.denom, toGLReal, c]
        rw [← abs_of_pos (τ w).im_pos, ← abs_mul, ← him]
        exact Complex.abs_im_le_norm _

end CuspStabilizer

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
