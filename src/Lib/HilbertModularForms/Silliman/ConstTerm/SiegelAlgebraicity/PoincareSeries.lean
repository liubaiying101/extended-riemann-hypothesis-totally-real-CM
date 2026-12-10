module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Henselian.Basic

/-!
# Hilbert Poincaré Series: Definition and Coset Decomposition (`PoincareSeries`)

For an arithmetic congruence subgroup `Γ ≤ GL₂⁺(F)` with `E : ExactCuspStabilizer Γ L M_hi hL U hU hUL`,
even weight `k`, and `ν ∈ L`:
1. `poincareTermQuot`: coset-invariant summand on `cuspStabUnip Γ \ Γ`.
2. `cosetFiberEquiv`: bijection `U × (cuspStab Γ \ Γ) ≃ (cuspStabUnip Γ \ Γ)` with `fiberRep ⟦1⟧ = 1`.
3. `poincareFiber`, `poincareSeries`, `poincareRem`: fiberwise sum, total series, and `c ≠ 0` tail.
4. `poincareFiber_one`: the `c = 0` fiber equals `∑' u : U, eF (u * ν) z`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareSeries

variable {F : Type} [Field F]

/-- Upper-triangular `2 × 2` invertible matrix has upper-triangular inverse with inverted diagonal. -/
lemma upperTri_inv_entries {A : GL (Fin 2) F}
    (h10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧
    ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧
    (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  have h00 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h0 ↦ A.det.ne_zero <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, h10]; ring
  have h11 : (A : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := fun h0 ↦ A.det.ne_zero <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, h10]; ring
  have hid : ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h10_eq := congrFun (congrFun hid 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero, Matrix.one_apply_ne
    (by decide : (1 : Fin 2) ≠ 0)] at h10_eq
  have hinv10 : ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
    (mul_eq_zero.mp h10_eq).resolve_right h00
  have h00_eq := congrFun (congrFun hid 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero, Matrix.one_apply_eq] at h00_eq
  have h11_eq := congrFun (congrFun hid 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hinv10, zero_mul, zero_add,
    Matrix.one_apply_eq] at h11_eq
  exact ⟨hinv10, h00_eq, h11_eq, h00, h11⟩

lemma upperTri_mul_inv_diag_eq_iff {A B : GL (Fin 2) F}
    (hA10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hB10 : (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ((B * A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
      ((B * A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 ↔
      (B : Matrix (Fin 2) (Fin 2) F) 0 0 / (B : Matrix (Fin 2) (Fin 2) F) 1 1 =
      (A : Matrix (Fin 2) (Fin 2) F) 0 0 / (A : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  obtain ⟨hAi10, hAi00, hAi11, hA00, hA11⟩ := upperTri_inv_entries hA10
  obtain ⟨_, _, _, _, hB11⟩ := upperTri_inv_entries hB10
  have hmul00 : ((B * A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (B : Matrix (Fin 2) (Fin 2) F) 0 0 * ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hAi10, mul_zero, add_zero]
  have hmul11 : ((B * A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 =
      (B : Matrix (Fin 2) (Fin 2) F) 1 1 * ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB10, zero_mul, zero_add]
  have h00_inv : ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
      ((A : Matrix (Fin 2) (Fin 2) F) 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left hAi00
  have h11_inv : ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 =
      ((A : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left hAi11
  rw [hmul00, hmul11, h00_inv, h11_inv, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff hA00 hA11, div_eq_div_iff hB11 hA11]
  constructor <;> intro h <;> linear_combination h

/-- Chosen coset representative for `cuspStab Γ \ Γ`, pinned to `1` at the trivial coset `⟦1⟧`. -/
def fiberRep {Γ : Subgroup (GL (Fin 2) F)}
    (q : Quotient (rightCosetSetoid (cuspStab Γ))) : Γ :=
  if q = ⟦1⟧ then 1 else Quotient.out q

lemma fiberRep_mk {Γ : Subgroup (GL (Fin 2) F)}
    (q : Quotient (rightCosetSetoid (cuspStab Γ))) :
    (⟦fiberRep q⟧ : Quotient (rightCosetSetoid (cuspStab Γ))) = q := by
  dsimp only [fiberRep]; split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq q

lemma fiberRep_one {Γ : Subgroup (GL (Fin 2) F)} :
    fiberRep (⟦1⟧ : Quotient (rightCosetSetoid (cuspStab Γ))) = 1 := ite_eq_left rfl

lemma fiberRep_10_ne_zero {Γ : Subgroup (GL (Fin 2) F)}
    {q : Quotient (rightCosetSetoid (cuspStab Γ))} (hq : q ≠ ⟦1⟧) :
    ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := by
  intro h0
  apply hq
  rw [← fiberRep_mk q]
  refine Quotient.sound ?_
  change (((fiberRep q * 1⁻¹).1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  simpa using h0

section NumberFieldSeries

variable [NumberField F] [NumberField.IsTotallyReal F]

/-- For even `k` and upper-triangular `γ` with `γ 0 0 = γ 1 1`, `automorphyFactor k γ z = 1`. -/
lemma automorphyFactor_eq_one_of_diag_eq {k : ℤ} (hk : Even k) {γ : GL (Fin 2) F}
    (h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (h0011 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1)
    (z : HilbertHalfSpace F) : automorphyFactor k γ z = 1 := by
  let a : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  have ha0 : a ≠ 0 := fun h0 ↦ γ.det.ne_zero <| by
    dsimp only [a] at h0
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0011, h0, h10]; ring
  have hdet : (γ.det : F) = a * a := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0011, h10]; ring
  have hNa0 : (Algebra.norm ℚ a : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr ha0)
  obtain ⟨m, rfl⟩ := hk
  have hdetF : detNormFactor (m + m) γ = (((|(Algebra.norm ℚ a : ℝ)| : ℝ) : ℂ) ^ (m + m)) := by
    unfold detNormFactor
    rw [hdet, map_mul, Rat.cast_mul, abs_mul, ← sq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (abs_nonneg _), show (2 : ℕ) * (((m + m : ℤ) : ℝ) / 2) = ((m + m : ℤ) : ℝ) by
        push_cast; ring, Real.rpow_intCast, Complex.ofReal_zpow]
  have hdenF : ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(m + m)) =
      (((|(Algebra.norm ℚ a : ℝ)| : ℝ) : ℂ) ^ (-(m + m))) := by
    have hprod : ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (z w) =
        ((Algebra.norm ℚ a : ℝ) : ℂ) := by
      rw [← prod_realEmb_eq_norm a, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun w _ ↦ by simp [UpperHalfPlane.denom, toGLReal, h10, a]
    rw [Finset.prod_zpow, hprod, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow]
    congr 1
    rw [zpow_neg, zpow_neg, ← two_mul, zpow_mul, zpow_mul,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, sq_abs]
  unfold automorphyFactor
  rw [hdetF, hdenF, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hNa0)),
    add_neg_cancel, zpow_zero]

section WithStabilizer

variable {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Invariance of `eF ν` under `cuspStabUnip Γ` for even `k` and `ν ∈ L`. -/
lemma slash_eF_eq_of_cuspStabUnip (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {ν : F} (hνL : ν ∈ L) {γ : Γ} (hγ : γ ∈ cuspStabUnip Γ) :
    slash k γ.1 (eF ν) = eF ν := by
  ext z
  unfold slash
  rw [automorphyFactor_eq_one_of_diag_eq hk hγ.1 hγ.2 z, one_mul]
  let a : F := (γ.1 : Matrix (Fin 2) (Fin 2) F) 1 1
  let b : F := (γ.1 : Matrix (Fin 2) (Fin 2) F) 0 1
  have ha0 : a ≠ 0 := fun h0 ↦ γ.1.det.ne_zero <| by
    dsimp only [a] at h0
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hγ.2, h0, hγ.1]; ring
  have hact : γ.1 • z = addReal (b / a) z := by
    ext w
    have hσ : UpperHalfPlane.σ (toGLReal w γ.1) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos (E.hΓ_pos γ.2) w)]
    change ((toGLReal w γ.1 • z w : UpperHalfPlane) : ℂ) = (realEmb w (b / a) : ℂ) + (z w : ℂ)
    rw [UpperHalfPlane.coe_smul, hσ, ContinuousAlgEquiv.refl_apply]
    have haw : (realEmb w a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr ha0)
    have hnum : UpperHalfPlane.num (toGLReal w γ.1) (z w) =
        (realEmb w a : ℂ) * (z w : ℂ) + (realEmb w b : ℂ) := by
      simp [UpperHalfPlane.num, toGLReal, hγ.2, a, b]
    have hden : UpperHalfPlane.denom (toGLReal w γ.1) (z w) = (realEmb w a : ℂ) := by
      simp [UpperHalfPlane.denom, toGLReal, hγ.1, a]
    rw [hnum, hden, map_div₀, Complex.ofReal_div]
    field_simp [haw]; ring
  rw [hact]
  obtain ⟨m, hm⟩ := E.hΓ₀_trans γ.1 γ.2 hγ.1 hγ.2 ν hνL
  have htr : ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (realEmb w (b / a) : ℂ) = (m : ℂ) := by
    simp_rw [← Complex.ofReal_mul, ← map_mul (realEmb _)]
    rw [← trace_eq_sum_realEmb, hm, Rat.cast_intCast]
  unfold eF addReal
  have hsum_add : (∑ w : InfinitePlace F,
        (realEmb w ν : ℂ) * ((realEmb w (b / a) +ᵥ z w : UpperHalfPlane) : ℂ)) =
      (m : ℂ) + ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (z w : ℂ) := by
    simp_rw [UpperHalfPlane.coe_vadd, mul_add, Finset.sum_add_distrib, htr]
  rw [hsum_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, one_mul]

/-- Coset-invariant Poincaré term on `cuspStabUnip Γ \ Γ`. -/
def poincareTermQuot (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (k : ℤ) (hk : Even k) (ν : F) (hνL : ν ∈ L) :
    Quotient (rightCosetSetoid (cuspStabUnip Γ)) → HilbertHalfSpace F → ℂ :=
  Quotient.lift (fun γ : Γ ↦ slash k γ.1 (eF ν)) fun γ₁ γ₂ hrel ↦ by
    have h1 : γ₁ = (γ₁ * γ₂⁻¹) * γ₂ := by group
    have heq : γ₁.1 = (γ₁ * γ₂⁻¹).1 * γ₂.1 := congrArg Subtype.val h1
    rw [heq, slash_mul k (E.hΓ_pos (γ₁ * γ₂⁻¹).2) (E.hΓ_pos γ₂.2),
      slash_eF_eq_of_cuspStabUnip E hk hνL hrel]

/-- Chosen lift of `u ∈ U` to `Γ` of the form `scalar(d_u) * diag(u, 1)`. -/
def unitLift (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (u : U) : Γ :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (Classical.choose (E.hΓ_inf_unit_lift u.1 u.2)) *
      diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1) 1,
    Classical.choose_spec (E.hΓ_inf_unit_lift u.1 u.2)⟩

omit [NumberField.IsTotallyReal F] in
lemma unitLift_10 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (u : U) :
    ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  simp [unitLift, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
lemma unitLift_ratio (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) (u : U) :
    ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 0 0 /
        ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 1 =
      ((u.1 : 𝓞 F) : F) := by
  let d := Classical.choose (E.hΓ_inf_unit_lift u.1 u.2)
  have h00 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (d : F) * ((u.1 : 𝓞 F) : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 1 = (d : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h11, mul_div_cancel_left₀ _ d.ne_zero]

lemma slash_unitLift_eF (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) (ν : F) (u : U) :
    slash k (unitLift E u).1 (eF ν) = eF (((u.1 : 𝓞 F) : F) * ν) := by
  ext z
  let d := Classical.choose (E.hΓ_inf_unit_lift u.1 u.2)
  have hu_pos : NumberField.IsTotallyPositive ((u.1 : 𝓞 F) : F) :=
    NumberField.mem_totallyPositiveIntegerUnits.mp (hU u.2)
  have hu_norm : Algebra.norm ℚ ((u.1 : 𝓞 F) : F) = 1 := by
    have h1 : |Algebra.norm ℚ ((u.1 : 𝓞 F) : F)| = 1 := by
      have h3 : IsUnit (Algebra.norm ℤ (u.1 : 𝓞 F)) :=
        isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
      have h4 : Algebra.norm ℚ ((u.1 : 𝓞 F) : F) = (Algebra.norm ℤ (u.1 : 𝓞 F) : ℚ) :=
        Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (u.1 : 𝓞 F)
      rw [h4]; rcases Int.isUnit_iff.mp h3 with h | h <;> simp [h]
    have hu_ne : ((u.1 : 𝓞 F) : F) ≠ 0 := fun h ↦
      Units.ne_zero u.1 (FaithfulSMul.algebraMap_injective (𝓞 F) F (h.trans (map_zero _).symm))
    exact (abs_of_pos (norm_pos_of_isTotallyPositive hu_ne hu_pos)).symm.trans h1
  have hdet : ((unitLift E u).1.det : F) = (d : F) * (d : F) * ((u.1 : 𝓞 F) : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar,
      Matrix.GeneralLinearGroup.val_det_apply]; ring
  obtain ⟨m, rfl⟩ := hk
  have hNd0 : (Algebra.norm ℚ (d : F) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr d.ne_zero)
  have h00 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (d : F) * ((u.1 : 𝓞 F) : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    simp [unitLift, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := unitLift_10 E u
  have h11 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 1 = (d : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have haut : automorphyFactor (m + m) (unitLift E u).1 z = 1 := by
    unfold automorphyFactor detNormFactor
    have h1 : (((|(Algebra.norm ℚ ((unitLift E u).1.det : F) : ℝ)| ^ (((m + m : ℤ) : ℝ) / 2)) : ℝ) : ℂ) =
        (((|(Algebra.norm ℚ (d : F) : ℝ)| : ℝ) : ℂ) ^ (m + m)) := by
      rw [hdet, map_mul, map_mul, hu_norm, mul_one, Rat.cast_mul, abs_mul, ← sq,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _),
        show (2 : ℕ) * (((m + m : ℤ) : ℝ) / 2) = ((m + m : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast, Complex.ofReal_zpow]
    have h2 : ∏ w : InfinitePlace F,
        (UpperHalfPlane.denom (toGLReal w (unitLift E u).1) (z w)) ^ (-(m + m)) =
        (((|(Algebra.norm ℚ (d : F) : ℝ)| : ℝ) : ℂ) ^ (-(m + m))) := by
      have hp : ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w (unitLift E u).1) (z w) =
          ((Algebra.norm ℚ (d : F) : ℝ) : ℂ) := by
        rw [← prod_realEmb_eq_norm (d : F), Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        simp [UpperHalfPlane.denom, toGLReal, h10, h11]
      rw [Finset.prod_zpow, hp, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow]
      congr 1
      rw [zpow_neg, zpow_neg, ← two_mul, zpow_mul, zpow_mul,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, sq_abs]
    rw [h1, h2, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hNd0)),
      add_neg_cancel, zpow_zero]
  unfold slash; rw [haut, one_mul]
  unfold eF; congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hσ : UpperHalfPlane.σ (toGLReal w (unitLift E u).1) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos (E.hΓ_pos (unitLift E u).2) w)]
  have hdw : (realEmb w (d : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr d.ne_zero)
  have hsmul : (((unitLift E u).1 • z) w : ℂ) = (realEmb w ((u.1 : 𝓞 F) : F) : ℂ) * (z w : ℂ) := by
    change ((toGLReal w (unitLift E u).1 • z w : UpperHalfPlane) : ℂ) = _
    rw [UpperHalfPlane.coe_smul, hσ, ContinuousAlgEquiv.refl_apply]
    have hnum : UpperHalfPlane.num (toGLReal w (unitLift E u).1) (z w) =
        (realEmb w (d : F) : ℂ) * (realEmb w ((u.1 : 𝓞 F) : F) : ℂ) * (z w : ℂ) := by
      simp [UpperHalfPlane.num, toGLReal, h00, h01, map_mul]
    have hden : UpperHalfPlane.denom (toGLReal w (unitLift E u).1) (z w) = (realEmb w (d : F) : ℂ) := by
      simp [UpperHalfPlane.denom, toGLReal, h10, h11]
    rw [hnum, hden]; field_simp [hdw]
  rw [hsmul, map_mul, Complex.ofReal_mul]; ring

/-- Exact fiber bijection `U × (cuspStab Γ \ Γ) ≃ (cuspStabUnip Γ \ Γ)`. -/
def cosetFiberEquiv (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) :
    U × Quotient (rightCosetSetoid (cuspStab Γ)) ≃
      Quotient (rightCosetSetoid (cuspStabUnip Γ)) := by
  refine Equiv.ofBijective (fun p ↦ ⟦unitLift E p.1 * fiberRep p.2⟧) ⟨?_, ?_⟩
  · rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ h
    have hrel : (unitLift E u₁ * fiberRep q₁) * (unitLift E u₂ * fiberRep q₂)⁻¹ ∈ cuspStabUnip Γ :=
      Quotient.exact h
    have hq : q₁ = q₂ := by
      rw [← fiberRep_mk q₁, ← fiberRep_mk q₂]
      refine Quotient.sound ?_
      have h1 : (unitLift E u₁)⁻¹ * ((unitLift E u₁ * fiberRep q₁) *
          (unitLift E u₂ * fiberRep q₂)⁻¹) * unitLift E u₂ ∈ cuspStab Γ :=
        (cuspStab Γ).mul_mem ((cuspStab Γ).mul_mem
          ((cuspStab Γ).inv_mem (unitLift_10 E u₁)) hrel.1) (unitLift_10 E u₂)
      show fiberRep q₁ * (fiberRep q₂)⁻¹ ∈ cuspStab Γ
      simpa [mul_assoc] using h1
    subst hq
    have hu_mem : unitLift E u₁ * (unitLift E u₂)⁻¹ ∈ cuspStabUnip Γ := by
      simpa [mul_assoc] using hrel
    have hrat_eq : ((unitLift E u₁).1 : Matrix (Fin 2) (Fin 2) F) 0 0 /
        ((unitLift E u₁).1 : Matrix (Fin 2) (Fin 2) F) 1 1 =
        ((unitLift E u₂).1 : Matrix (Fin 2) (Fin 2) F) 0 0 /
        ((unitLift E u₂).1 : Matrix (Fin 2) (Fin 2) F) 1 1 :=
      (upperTri_mul_inv_diag_eq_iff (unitLift_10 E u₂) (unitLift_10 E u₁)).mp hu_mem.2
    rw [unitLift_ratio E u₁, unitLift_ratio E u₂] at hrat_eq
    exact Prod.ext (Subtype.ext (Units.ext (FaithfulSMul.algebraMap_injective (𝓞 F) F hrat_eq))) rfl
  · intro x
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep x
    let q : Quotient (rightCosetSetoid (cuspStab Γ)) := ⟦γ⟧
    have hstab : γ * (fiberRep q)⁻¹ ∈ cuspStab Γ := Quotient.exact (fiberRep_mk q).symm
    obtain ⟨u, huU, hurat⟩ := E.hΓ_inf_unit_mem _ (γ * (fiberRep q)⁻¹).2 hstab
    refine ⟨(⟨u, huU⟩, q), Quotient.sound ?_⟩
    change unitLift E ⟨u, huU⟩ * fiberRep q * γ⁻¹ ∈ cuspStabUnip Γ
    have heq : unitLift E ⟨u, huU⟩ * fiberRep q * γ⁻¹ =
        unitLift E ⟨u, huU⟩ * (γ * (fiberRep q)⁻¹)⁻¹ := by group
    rw [heq]
    set g := γ * (fiberRep q)⁻¹
    refine ⟨(cuspStab Γ).mul_mem (unitLift_10 E ⟨u, huU⟩) ((cuspStab Γ).inv_mem hstab), ?_⟩
    exact (upperTri_mul_inv_diag_eq_iff hstab (unitLift_10 E ⟨u, huU⟩)).mpr
      ((unitLift_ratio E ⟨u, huU⟩).trans hurat.symm)

lemma poincareTermQuot_cosetFiberEquiv (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {ν : F} (hνL : ν ∈ L)
    (u : U) (q : Quotient (rightCosetSetoid (cuspStab Γ))) (z : HilbertHalfSpace F) :
    poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) z =
      automorphyFactor k (fiberRep q).1 z *
        eF (((u.1 : 𝓞 F) : F) * ν) ((fiberRep q).1 • z) := by
  change slash k ((unitLift E u * fiberRep q).1) (eF ν) z = _
  rw [Subgroup.coe_mul, slash_mul k (E.hΓ_pos (unitLift E u).2) (E.hΓ_pos (fiberRep q).2),
    slash_unitLift_eF E hk ν u]
  rfl

/-- Fiber sum over `U` at a right coset `q ∈ cuspStab Γ \ Γ`. -/
def poincareFiber (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (k : ℤ) (hk : Even k) (ν : F) (hνL : ν ∈ L)
    (q : Quotient (rightCosetSetoid (cuspStab Γ))) (z : HilbertHalfSpace F) : ℂ :=
  ∑' u : U, poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) z

/-- The weight-`k` Hilbert Poincaré series `P_{k, ν}(z)`. -/
def poincareSeries (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (k : ℤ) (hk : Even k) (ν : F) (hνL : ν ∈ L) (z : HilbertHalfSpace F) : ℂ :=
  ∑' q : Quotient (rightCosetSetoid (cuspStab Γ)), poincareFiber E k hk ν hνL q z

/-- The `c ≠ 0` remainder of `poincareSeries` (all cosets `q ≠ ⟦1⟧`). -/
def poincareRem (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (k : ℤ) (hk : Even k) (ν : F) (hνL : ν ∈ L) (z : HilbertHalfSpace F) : ℂ :=
  ∑' q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧},
    poincareFiber E k hk ν hνL q.1 z

lemma poincareFiber_one (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {ν : F} (hνL : ν ∈ L) (z : HilbertHalfSpace F) :
    poincareFiber E k hk ν hνL ⟦1⟧ z = ∑' u : U, eF (((u.1 : 𝓞 F) : F) * ν) z := by
  unfold poincareFiber
  refine tsum_congr fun u ↦ ?_
  rw [poincareTermQuot_cosetFiberEquiv, fiberRep_one]
  simp [automorphyFactor, detNormFactor]

end WithStabilizer

end NumberFieldSeries

end PoincareSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
