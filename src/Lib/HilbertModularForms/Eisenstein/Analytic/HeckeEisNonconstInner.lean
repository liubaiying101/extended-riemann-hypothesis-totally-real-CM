module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisNonconstGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitBalance
import Lib.HilbertModularForms.Eisenstein.Analytic.XiHolomorphy
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Per-class inner evaluation and summability for `heckeEisRawSNonconst` at `s = 0`

Defines `heckeEisNonconstInnerTerm` and proves `archFourierCont_zero_eval`, `signedChar_arch_cancel`,
`summable_heckeEisNonconst_inner_rhs`, and `heckeEisNonconst_inner_c_eval`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Single `(u mod U, t)` summand for the `c`-class contribution to `heckeEisRawSNonconst` at `s = 0`. -/
def heckeEisNonconstInnerTerm (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (c : ClassGroup (𝓞 F)) (z : HilbertHalfSpace F)
    (p : {q : @Quotient F (@MulAction.orbitRel (eisUnits (𝔫₁ * 𝔫₂) k) F _ (diagUnitActionF _)) //
        Quotient.out q ≠ 0 ∧ Quotient.out q ∈ (wideClassRep c : FractionalIdeal (𝓞 F)⁰ F)} ×
      {t : F // t ≠ 0 ∧
        t ∈ ((P.t cl * (wideClassRep c)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)}) :
    ℂ :=
  open Classical in
  if NumberField.IsTotallyPositive (Quotient.out p.1.1 * p.2.1) then
    let 𝔞 := toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out p.1.1) p.1.2.1) * (wideClassRep c)⁻¹
    let 𝔟 := toPrincipalIdeal (𝓞 F) F (Units.mk0 p.2.1 p.2.2.1) * (P.t cl * (wideClassRep c)⁻¹)⁻¹
    charOnFracIdeal χ₁ 𝔞 * charOnFracIdeal χ₂ 𝔟 *
      (((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1).toNat *
      eF (Quotient.out p.1.1 * p.2.1) z
  else 0

/-- Evaluation of `archFourierCont k 0 u t z` in terms of `eF (u * t) z` for nonzero `u, t`. -/
theorem archFourierCont_zero_eval {k : ℤ} (hk : 1 ≤ k) {u t : F} (hu : u ≠ 0) (ht : t ≠ 0)
    (z : HilbertHalfSpace F) :
    archFourierCont k 0 u t z =
      open Classical in
      if NumberField.IsTotallyPositive (u * t) then
        ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) ^
            Fintype.card (InfinitePlace F) *
          (∏ w : InfinitePlace F, if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k) *
          ((|(Algebra.norm ℚ t : ℝ)| : ℝ) : ℂ) ^ (k - 1).toNat * eF (u * t) z
      else 0 := by
  classical
  by_cases hpos : NumberField.IsTotallyPositive (u * t)
  · rw [ite_eq_left hpos]
    have hk1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hxi : ∀ w : InfinitePlace F, xiContinued k 0 (realEmb w u * (z w).im) (realEmb w t) =
        ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) *
          (if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k) * ((|realEmb w t| : ℝ) : ℂ) ^ (k - 1).toNat *
          Complex.exp (-2 * (Real.pi : ℂ) * ((realEmb w (u * t) * (z w).im : ℝ) : ℂ)) := fun w ↦ by
      have hut_w := NumberField.isTotallyPositive_iff.mp hpos w (NumberField.IsTotallyReal.isReal w)
      have hy_ne : realEmb w u * (z w).im ≠ 0 := mul_ne_zero ((map_ne_zero (realEmb w)).mpr hu) (z w).im_pos.ne'
      have hyt : 0 < (realEmb w u * (z w).im) * realEmb w t := by rw [mul_right_comm, ← map_mul]; exact mul_pos hut_w (z w).im_pos
      rw [xiContinued_at_zero_pos hk hy_ne hyt, show |realEmb w u * (z w).im * realEmb w t| = realEmb w (u * t) * (z w).im by
        rw [abs_of_pos hyt, mul_right_comm, map_mul]]
      simp only [mul_pos_iff_of_pos_right (z w).im_pos, ← zpow_natCast _ (k - 1).toNat, hk1]; ring
    have hnorm_t : (∏ w : InfinitePlace F, ((|realEmb w t| : ℝ) : ℂ) ^ (k - 1).toNat) =
        ((|(Algebra.norm ℚ t : ℝ)| : ℝ) : ℂ) ^ (k - 1).toNat := by rw [Finset.prod_pow, ← Complex.ofReal_prod, prod_abs_realEmb]
    simp only [archFourierCont, hxi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hnorm_t, ← Complex.exp_sum]
    rw [mul_assoc, ← Complex.exp_add, show ∑ w : InfinitePlace F, -2 * (Real.pi : ℂ) * ((realEmb w (u * t) * (z w).im : ℝ) : ℂ) =
      (-2 * (Real.pi : ℂ)) * ∑ w : InfinitePlace F, ((realEmb w (u * t) * (z w).im : ℝ) : ℂ) from (Finset.mul_sum _ _ _).symm]
    congr 1; unfold eF; congr 1; simp only [Complex.ofReal_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hz : (z w : ℂ) = ((z w).re : ℂ) + ((z w).im : ℂ) * Complex.I := by rw [← Complex.re_add_im (z w : ℂ)]; rfl
    rw [hz]; linear_combination -2 * (Real.pi : ℂ) * (realEmb w (u * t) : ℂ) * ((z w).im : ℂ) * Complex.I_sq
  · rw [ite_eq_right hpos]
    obtain ⟨w₀, _, hw₀⟩ := (NumberField.not_isTotallyPositive_iff_exists_lt_zero (mul_ne_zero hu ht)).mp hpos
    have hyt : (realEmb w₀ u * (z w₀).im) * realEmb w₀ t < 0 := by rw [mul_right_comm, ← map_mul]; exact mul_neg_of_neg_of_pos hw₀ (z w₀).im_pos
    simp only [archFourierCont]
    rw [Finset.prod_eq_zero (Finset.mem_univ w₀) (xiContinued_at_zero_neg hk (mul_ne_zero ((map_ne_zero _).mpr hu) (z w₀).im_pos.ne') hyt), zero_mul]

/-- Archimedean sign cancellation for `u * t ≫ 0` under `HasCompatibleSign k χ₁ χ₂`. -/
theorem signedChar_arch_cancel {k : ℤ} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign k χ₁ χ₂) (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {u t : F} (hu : u ≠ 0) (ht : t ≠ 0) (hpos : NumberField.IsTotallyPositive (u * t)) :
    evalSignedChar χ₁ u I⁻¹ * evalSignedChar χ₂ t J⁻¹ *
        (∏ w : InfinitePlace F, if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k) =
      charOnFracIdeal χ₁ (toPrincipalIdeal (𝓞 F) F (Units.mk0 u hu) * I⁻¹) *
        charOnFracIdeal χ₂ (toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht) * J⁻¹) := by
  classical
  simp only [evalSignedChar, hu, ht, ↓reduceDIte]
  let e : InfinitePlace F ≃ {w : InfinitePlace F // w.IsReal} :=
    ⟨fun w ↦ ⟨w, NumberField.IsTotallyReal.isReal w⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.prod_equiv e (fun w ↦ if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k)
    (fun w ↦ if 0 < realEmb w.1 u then (1 : ℂ) else (-1 : ℂ) ^ k) fun _ ↦ rfl]
  have hsgn_prod : (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 u then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₁ w).val) *
      (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 t then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₂ w).val) *
      (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 u then (1 : ℂ) else (-1 : ℂ) ^ k) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hut : 0 < realEmb w.1 u * realEmb w.1 t := by rw [← map_mul]; exact NumberField.isTotallyPositive_iff.mp hpos w.1 w.2
    rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w.1)).mpr hu) with hu_lt | hu_gt
    · have ht_lt : realEmb w.1 t < 0 := by nlinarith
      simp only [hu_lt.not_gt, ht_lt.not_gt, ↓reduceIte]
      have hpow : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k : ZMod 2).val := by
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [ZMod.intCast_eq_zero_iff_even.mpr ⟨m, rfl⟩, ZMod.val_zero, pow_zero, show m + m = 2 * m by ring, zpow_mul]; norm_num
        · rw [ZMod.intCast_eq_one_iff_odd.mpr ⟨m, rfl⟩, ZMod.val_one, pow_one, zpow_add₀ (by norm_num), zpow_mul]; norm_num
      rw [hpow, ← hsgn w]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (charSign χ₁ w) with h1 | h1 <;>
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (charSign χ₂ w) with h2 | h2 <;>
        · simp only [h1, h2, add_zero, zero_add, show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one]; norm_num
    · simp [hu_gt, show 0 < realEmb w.1 t by nlinarith]
  rw [show ∀ a b c d e : ℂ, (a * b) * (c * d) * e = (a * c * e) * (b * d) from fun _ _ _ _ _ ↦ by ring, hsgn_prod, one_mul]

omit [NumberField.IsTotallyReal F] in
private lemma norm_charOnFracIdeal_le_one {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ‖charOnFracIdeal χ I‖ ≤ 1 := by
  classical
  simp only [charOnFracIdeal]; split_ifs with h
  · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (rayClassMk (narrowRayModulus 𝔫) ⟨I, h⟩))
    have hc : ‖(χ (rayClassMk (narrowRayModulus 𝔫) ⟨I, h⟩) : ℂ)‖ ^ n = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hpow, map_one, Units.val_one, norm_one]
    exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one (by rw [one_pow, hc])
  · norm_num

omit [NumberField.IsTotallyReal F] in
private lemma mem_dual_J2_of_mem (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔫₁ : (Ideal (𝓞 F))⁰) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {t : F}
    (ht : t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    t ∈ FractionalIdeal.dual ℤ ℚ
      ((periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, Units.val_mul, FractionalIdeal.dual_eq_mul_inv, mul_inv, mul_inv,
    ← mul_assoc, ← mul_assoc, ← FractionalIdeal.dual_eq_mul_inv, dual_periodIdeal]
  have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
    have hle := mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫₁.1))
      (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
    have hne : (𝔫₁.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫₁.2)
    rwa [FractionalIdeal.coe_mk0, inv_mul_cancel₀ hne, mul_one] at hle
  have h2 := mul_le_mul_of_nonneg_left h1 (FractionalIdeal.zero_le ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
  rw [mul_one] at h2; have h2' := h2 ht; rwa [Units.val_mul, Units.val_inv_eq_inv_val, mul_right_comm] at h2'

omit [NumberField.IsTotallyReal F] in
private lemma absNorm_t_eq (P : PolarizationData F) (cl : NarrowClassGroup F) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {t : F} (ht : t ≠ 0) :
    |(Algebra.norm ℚ t : ℝ)| = ((FractionalIdeal.absNorm ((toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht) * (P.t cl * 𝔯⁻¹)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
      ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)⁻¹ := by
  have hpos : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) ≠ 0 :=
    fun I ↦ FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)
  have hq : |Algebra.norm ℚ t| = (FractionalIdeal.absNorm ((toPrincipalIdeal (𝓞 F) F (Units.mk0 t ht) * (P.t cl * 𝔯⁻¹)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) *
      (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) * (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ)⁻¹ := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, Units.val_mul, map_mul,
      Units.val_inv_eq_inv_val, map_inv₀, mul_inv, inv_inv, coe_toPrincipalIdeal, Units.val_mk0, absNorm_spanSingleton_eq]; field_simp [hpos (P.t cl), hpos 𝔯]
  simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_abs, Rat.cast_intCast] using congrArg ((↑) : ℚ → ℝ) hq

private lemma inner_c_scalar_cancel (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) (𝔯 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {t : F} (ht_eq : |(Algebra.norm ℚ t : ℝ)| = ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
      ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)⁻¹) :
    let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯; let g := Module.finrank ℚ F
    ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) * (idealCovolume J₂ : ℂ)⁻¹ *
        ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) ^ Fintype.card (InfinitePlace F) *
        ((|(Algebra.norm ℚ t : ℝ)| : ℝ) : ℂ) ^ (k - 1).toNat * ((Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ)) =
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ))) /
        ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) * (Complex.Gamma (k : ℂ)) ^ g)) *
      (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ) * (((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1).toNat := by
  intro J₂ g
  have hg_card : Fintype.card (InfinitePlace F) = g := by
    dsimp only [g]; rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hpt_ne : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hr_ne : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hn1_ne : (Ideal.absNorm 𝔫₁.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₁.2)
  have hk1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hcov : (idealCovolume J₂ : ℂ)⁻¹ = (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) *
      (Ideal.absNorm 𝔫₁.1 : ℂ)⁻¹ * (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ * (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ := by
    have hnorm_J2 : (FractionalIdeal.absNorm (J₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) = (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
        (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ)⁻¹ * (Ideal.absNorm 𝔫₁.1 : ℚ) * (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F)) := by
      dsimp only [J₂]; rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, map_mul, map_mul, absNorm_periodIdeal, FractionalIdeal.coeIdeal_absNorm]
    simp only [idealCovolume, hnorm_J2, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv, inv_inv]
  have hntC : ((|(Algebra.norm ℚ t : ℝ)| : ℝ) : ℂ) ^ (k - 1).toNat = (((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1).toNat *
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1) * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹) ^ (k - 1)) := by
    have h := congrArg ((↑) : ℝ → ℂ) ht_eq; simp only [Complex.ofReal_mul, Complex.ofReal_inv] at h; rw [h, mul_pow, mul_pow]; simp_rw [← zpow_natCast _ (k - 1).toNat, hk1]; ring
  have hr_pow : ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ *
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹) ^ (k - 1)) = 1 := by
    rw [Complex.cpow_intCast, inv_zpow, ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hr_ne, ← zpow_add₀ hr_ne, show k + (-1 + -(k - 1)) = 0 by ring, zpow_zero]
  have hpt_pow : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) * (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1) =
      (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ) := by
    rw [Complex.cpow_intCast, ← zpow_one_add₀ hpt_ne, show (1 : ℤ) + (k - 1) = k by ring]
  have harch_pow : ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) ^ Fintype.card (InfinitePlace F) =
      (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) / (Complex.Gamma (k : ℂ)) ^ g := by rw [hg_card, div_pow, ← zpow_natCast _ g, ← zpow_mul]
  rw [hcov, hntC, harch_pow]
  calc _ = ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ))) *
        ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ * ((Complex.Gamma (k : ℂ)) ^ g)⁻¹) * ((Ideal.absNorm 𝔫₁.1 : ℂ)⁻¹ * (Ideal.absNorm 𝔫₁.1 : ℂ)) *
        ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) * (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1)) *
        (((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ *
          ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹) ^ (k - 1))) * (((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1).toNat := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [inv_mul_cancel₀ hn1_ne, hpt_pow, hr_pow, mul_one, mul_one, div_eq_mul_inv, mul_inv]

/-- Absolute summability of `heckeEisNonconstInnerTerm` for each class `c`. -/
theorem summable_heckeEisNonconst_inner_rhs (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F)
    (c : ClassGroup (𝓞 F)) (z : HilbertHalfSpace F) :
    Summable (heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z) := by
  let _ : MulAction (eisUnits (𝔫₁ * 𝔫₂) k) F := diagUnitActionF (eisUnits (𝔫₁ * 𝔫₂) k); classical
  let U := eisUnits (𝔫₁ * 𝔫₂) k; let 𝔯 := wideClassRep c; let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  obtain ⟨M, hM, hM_bd⟩ := exists_summable_bound_archFourierCont hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k)
    (fun _ hε ↦ hε.2) (L₁ := 𝔯) (L₂ := J₂) (u₀ := 0) (fun _ _ ↦ by simpa using FractionalIdeal.zero_mem _) z (σ₀ := -(1 / 4 : ℝ)) (R := 0) (by norm_num)
  have hGam : Complex.Gamma (k : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  let C_arch : ℝ := ‖((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) ^ Fintype.card (InfinitePlace F)‖
  have hC_arch : 0 < C_arch := norm_pos_iff.mpr (pow_ne_zero _ (div_ne_zero (zpow_ne_zero _ (by simp [Real.pi_ne_zero])) hGam))
  let N_fac : ℝ := ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)⁻¹
  have hN_fac : 0 < N_fac := mul_pos
    (Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))))))
    (inv_pos.mpr (Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero 𝔯))))))
  let C' : ℝ := C_arch⁻¹ * (N_fac⁻¹) ^ (k - 1).toNat
  let emb : {q : Quotient (MulAction.orbitRel U F) // Quotient.out q ≠ 0 ∧ Quotient.out q ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F)} ×
      {t : F // t ≠ 0 ∧ t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)} →
      Quotient (MulAction.orbitRel U F) × {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (J₂ : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun p ↦ (p.1.1, ⟨p.2.1, mem_dual_J2_of_mem P cl 𝔫₁ 𝔯 p.2.2.2⟩)
  have hemb : Function.Injective emb := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by cases h; rfl
  refine ((hM.norm.comp_injective hemb).mul_left C').of_norm_bounded fun p ↦ ?_
  have hM_le := hM_bd 0 p.1.1 (emb p).2 (by norm_num) (by norm_num) ⟨p.1.2.1, by simpa using p.1.2.2⟩ p.2.2.1
  dsimp only [heckeEisNonconstInnerTerm]; split_ifs with hpos
  · set 𝔞 := toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out p.1.1) p.1.2.1) * 𝔯⁻¹
    set 𝔟 := toPrincipalIdeal (𝓞 F) F (Units.mk0 p.2.1 p.2.2.1) * (P.t cl * 𝔯⁻¹)⁻¹
    have harch := archFourierCont_zero_eval hk p.1.2.1 p.2.2.1 z; rw [ite_eq_left hpos] at harch
    have hsgn_norm : ‖∏ w : InfinitePlace F, if 0 < realEmb w (Quotient.out p.1.1) then (1 : ℂ) else (-1 : ℂ) ^ k‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun w _ ↦ by split_ifs <;> simp
    have hnorm_arch : ‖archFourierCont k 0 (Quotient.out p.1.1) p.2.1 z‖ =
        C_arch * |(Algebra.norm ℚ p.2.1 : ℝ)| ^ (k - 1).toNat * ‖eF (Quotient.out p.1.1 * p.2.1) z‖ := by
      rw [harch, norm_mul, norm_mul, norm_mul, hsgn_norm, mul_one,
        show ‖((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) ^ Fintype.card (InfinitePlace F)‖ = C_arch from rfl,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    have hnb_nn : (0 : ℝ) ≤ ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k - 1).toNat :=
      pow_nonneg (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)) _
    have hnorm_b : ‖(((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1).toNat‖ =
        ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k - 1).toNat := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))]
    have hnt : |(Algebra.norm ℚ p.2.1 : ℝ)| ^ (k - 1).toNat = ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k - 1).toNat * N_fac ^ (k - 1).toNat := by
      rw [absNorm_t_eq P cl 𝔯 p.2.2.1, mul_pow, mul_pow, mul_assoc, ← mul_pow]
    calc ‖charOnFracIdeal χ₁ 𝔞 * charOnFracIdeal χ₂ 𝔟 * (((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k - 1).toNat * eF (Quotient.out p.1.1 * p.2.1) z‖
        = ‖charOnFracIdeal χ₁ 𝔞‖ * ‖charOnFracIdeal χ₂ 𝔟‖ * ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k - 1).toNat * ‖eF (Quotient.out p.1.1 * p.2.1) z‖ := by simp only [norm_mul, hnorm_b]
      _ ≤ 1 * 1 * ((FractionalIdeal.absNorm (𝔟 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k - 1).toNat * ‖eF (Quotient.out p.1.1 * p.2.1) z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (norm_charOnFracIdeal_le_one χ₁ 𝔞) (norm_charOnFracIdeal_le_one χ₂ 𝔟) (norm_nonneg _) zero_le_one) hnb_nn) (norm_nonneg _)
      _ = C' * ‖archFourierCont k 0 (Quotient.out p.1.1) p.2.1 z‖ := by rw [hnorm_arch, hnt]; dsimp only [C']; rw [inv_pow]; field_simp [hC_arch.ne', hN_fac.ne']
      _ ≤ C' * ‖M (emb p)‖ := mul_le_mul_of_nonneg_left (hM_le.trans (le_abs_self _)) (by positivity)
  · rw [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)

/-- Per-class `(q₁, q₂)` inner evaluation for `heckeEisRawSNonconst` at `s = 0`. -/
theorem heckeEisNonconst_inner_c_eval (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F)
    (c : ClassGroup (𝓞 F)) (z : HilbertHalfSpace F) :
    let U := eisUnits (𝔫₁ * 𝔫₂) k
    let 𝔯 := wideClassRep c
    let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
    let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
    let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
    rayCharGaussSum χ₂ *
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) *
      (∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂,
        evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
            (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
          partialEisNonconstCont k U J₁ J₂ (fracQuotRep q₁) (fracQuotRep q₂) z 0) =
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
          (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (Module.finrank ℚ F : ℤ))) /
        ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) *
          (Complex.Gamma (k : ℂ)) ^ Module.finrank ℚ F)) *
      (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ) *
      ∑' p, heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z p := by
  let _ : MulAction (eisUnits (𝔫₁ * 𝔫₂) k) F := diagUnitActionF (eisUnits (𝔫₁ * 𝔫₂) k); classical
  intro U 𝔯 J₁ I₂ J₂
  have hJ1_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [J₁]; rw [Units.val_mul, FractionalIdeal.coe_mk0]; simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := (𝔫₁ * 𝔫₂).1)) (FractionalIdeal.zero_le _)
  have hJ1_le1 : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 * FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [J₁]; rw [Units.val_mul]; refine mul_le_mul_of_nonneg_left (fun _ hx ↦ ?_) (FractionalIdeal.zero_le _)
    rw [FractionalIdeal.coe_mk0] at hx ⊢; obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
    exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, Ideal.le_of_dvd (dvd_mul_right 𝔫₁.1 𝔫₂.1) hr, rfl⟩
  have hJ2_le : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hJ2_eq : J₂ = I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) := by
      dsimp only [I₂, J₂]; rw [map_mul]
      calc periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
          = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by rw [inv_mul_cancel, mul_one]
        _ = _ := by ac_rfl
    rw [hJ2_eq, Units.val_mul, FractionalIdeal.coe_mk0]; simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := (𝔫₂ * 𝔫₁).1)) (FractionalIdeal.zero_le _)
  have : Finite (fracQuot 𝔯 J₁) := finite_fracQuot hJ1_le; have : Finite (fracQuot I₂ J₂) := finite_fracQuot hJ2_le
  let : Fintype (fracQuot 𝔯 J₁) := Fintype.ofFinite _; let : Fintype (fracQuot I₂ J₂) := Fintype.ofFinite _
  let Q := Quotient (MulAction.orbitRel U F); let D₂ := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (J₂ : FractionalIdeal (𝓞 F)⁰ F)}
  obtain ⟨M, hM, hM_bd⟩ := exists_summable_bound_archFourierCont hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k)
    (fun _ hε ↦ hε.2) (L₁ := 𝔯) (L₂ := J₂) (u₀ := 0) (fun _ _ ↦ by simpa using FractionalIdeal.zero_mem _) z (σ₀ := -(1 / 4 : ℝ)) (R := 0) (by norm_num)
  let C_pre (q₁ : fracQuot 𝔯 J₁) (q₂ : fracQuot I₂ J₂) : ℂ := rayCharGaussSum χ₂ * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) *
    evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) * (idealCovolume J₂ : ℂ)⁻¹
  let term (q₁ : fracQuot 𝔯 J₁) (q₂ : fracQuot I₂ J₂) (p : Q × D₂) : ℂ :=
    if Quotient.out p.1 ≠ 0 ∧ Quotient.out p.1 - fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2.1 ≠ 0 then
      C_pre q₁ q₂ * (archFourierCont k 0 (Quotient.out p.1) p.2.1 z * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (p.2.1 * fracQuotRep q₂) : ℚ) : ℂ)))
    else 0
  have hterm_sum : ∀ q₁ q₂, Summable (term q₁ q₂) := fun q₁ q₂ ↦ by
    refine (hM.norm.mul_left ‖C_pre q₁ q₂‖).of_norm_bounded fun ⟨q, t⟩ ↦ ?_
    dsimp only [term]; split_ifs with hqt
    · have hu_mem : Quotient.out q ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := by simpa [fracQuotRep] using (𝔯 : Submodule (𝓞 F) F).add_mem (hJ1_le hqt.2.1) (Quotient.out q₁).2
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * fracQuotRep q₂) : ℚ) : ℂ))‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * fracQuotRep q₂) : ℚ) : ℂ) = (((2 * Real.pi * (Algebra.trace ℚ F (t.1 * fracQuotRep q₂) : ℚ) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul (C_pre q₁ q₂), norm_mul (archFourierCont _ _ _ _ _), hexp1, mul_one]
      exact mul_le_mul_of_nonneg_left ((hM_bd 0 q t (by norm_num) (by norm_num) ⟨hqt.1, by simpa using hu_mem⟩ hqt.2.2).trans (le_abs_self _)) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let C_rhs : ℂ := (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (Module.finrank ℚ F : ℤ))) /
    ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) * (Complex.Gamma (k : ℂ)) ^ Module.finrank ℚ F)) * (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)
  have hlhs : rayCharGaussSum χ₂ * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) *
      (∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂, evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) * partialEisNonconstCont k U J₁ J₂ (fracQuotRep q₁) (fracQuotRep q₂) z 0) =
      ∑' p : Q × D₂, ∑ q₁ : fracQuot 𝔯 J₁, ∑ q₂ : fracQuot I₂ J₂, term q₁ q₂ p := by
    simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    have hterm_eq : ∀ q₁ q₂, rayCharGaussSum χ₂ * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) *
        (evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
          partialEisNonconstCont k U J₁ J₂ (fracQuotRep q₁) (fracQuotRep q₂) z 0) = ∑' p : Q × D₂, term q₁ q₂ p := fun q₁ q₂ ↦ by
      rw [(hterm_sum q₁ q₂).tsum_prod]; dsimp only [partialEisNonconstCont]
      rw [show rayCharGaussSum χ₂ * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) *
          (evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
            ((idealCovolume J₂ : ℂ)⁻¹ * ∑' q : Q, if Quotient.out q ≠ 0 ∧ Quotient.out q - fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) then
              ∑' t : D₂, if t.1 = 0 then 0 else archFourierCont k 0 (Quotient.out q) t.1 z * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * fracQuotRep q₂) : ℚ) : ℂ)) else 0)) =
          C_pre q₁ q₂ * ∑' q : Q, if Quotient.out q ≠ 0 ∧ Quotient.out q - fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) then
            ∑' t : D₂, if t.1 = 0 then 0 else archFourierCont k 0 (Quotient.out q) t.1 z * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * fracQuotRep q₂) : ℚ) : ℂ)) else 0 from by dsimp only [C_pre]; ring,
        ← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_; dsimp only [term]
      by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F)
      · rw [ite_eq_left hq, ← tsum_mul_left]; refine tsum_congr fun t ↦ ?_; by_cases ht : t.1 = 0 <;> simp [hq.1, hq.2, ht]
      · rw [ite_eq_right hq, mul_zero, tsum_congr fun _ ↦ ite_eq_right fun h ↦ hq ⟨h.1, h.2.1⟩, tsum_zero]
    simp_rw [hterm_eq, fun q₁ ↦ (Summable.tsum_finsetSum (s := Finset.univ) fun q₂ _ ↦ hterm_sum q₁ q₂).symm]
    exact (Summable.tsum_finsetSum (s := Finset.univ) fun q₁ _ ↦ summable_sum (s := Finset.univ) fun q₂ _ ↦ hterm_sum q₁ q₂).symm
  have hinner_p : ∀ p : Q × D₂, (∑ q₁ : fracQuot 𝔯 J₁, ∑ q₂ : fracQuot I₂ J₂, term q₁ q₂ p) =
      if h : Quotient.out p.1 ≠ 0 ∧ Quotient.out p.1 ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2.1 ≠ 0 ∧ p.2.1 ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then
        C_rhs * heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z ⟨⟨p.1, h.1, h.2.1⟩, ⟨p.2.1, h.2.2.1, h.2.2.2⟩⟩ else 0 := fun ⟨q, t⟩ ↦ by
    set u := Quotient.out q
    by_cases hqt : u ≠ 0 ∧ u ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) ∧ t.1 ≠ 0
    · obtain ⟨hu, hu_mem, ht0⟩ := hqt; let q₁₀ : fracQuot 𝔯 J₁ := Submodule.Quotient.mk ⟨u, hu_mem⟩
      have hq₁₀_mem : u - fracQuotRep q₁₀ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := by
        have hsub : (Submodule.Quotient.mk (Quotient.out q₁₀) : fracQuot 𝔯 J₁) = q₁₀ := Quotient.out_eq q₁₀
        rw [Submodule.Quotient.eq] at hsub; simpa [fracQuotRep] using Submodule.neg_mem _ hsub
      have huniq : ∀ q₁ : fracQuot 𝔯 J₁, (u ≠ 0 ∧ u - fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ t.1 ≠ 0) ↔ q₁ = q₁₀ :=
        fun q₁ ↦ ⟨fun h ↦ by
          have hsub : fracQuotRep q₁ - u ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := by simpa using Submodule.neg_mem _ h.2.1
          rw [← Quotient.out_eq q₁, show (⟦Quotient.out q₁⟧ : fracQuot 𝔯 J₁) = Submodule.Quotient.mk (Quotient.out q₁) from rfl, Submodule.Quotient.eq]; exact hsub,
        fun h ↦ h ▸ ⟨hu, hq₁₀_mem, ht0⟩⟩
      have hsum1 : (∑ q₁ : fracQuot 𝔯 J₁, ∑ q₂ : fracQuot I₂ J₂, term q₁ q₂ (q, t)) = ∑ q₂ : fracQuot I₂ J₂, term q₁₀ q₂ (q, t) :=
        Finset.sum_eq_single q₁₀ (fun q₁ _ hne ↦ Finset.sum_eq_zero fun q₂ _ ↦ by dsimp only [term]; rw [ite_eq_right (by rw [huniq q₁]; exact hne)]) (fun h ↦ absurd (Finset.mem_univ q₁₀) h)
      have hchar1 : evalSignedChar χ₁ (fracQuotRep q₁₀) 𝔯⁻¹ = evalSignedChar χ₁ u 𝔯⁻¹ := by
        rw [show u = fracQuotRep q₁₀ + (u - fracQuotRep q₁₀) by ring]; exact (evalSignedChar_add_mem χ₁ (Quotient.out q₁₀).2 (hJ1_le1 hq₁₀_mem)).symm
      have hsum2 : (∑ q₂ : fracQuot I₂ J₂, term q₁₀ q₂ (q, t)) = ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) *
          (idealCovolume J₂ : ℂ)⁻¹ * evalSignedChar χ₁ u 𝔯⁻¹ * archFourierCont k 0 u t.1 z * (rayCharGaussSum χ₂ * ∑ᶠ q₂ : fracQuot I₂ J₂,
            evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * fracQuotRep q₂) : ℚ) : ℂ))) := by
        rw [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_; dsimp only [term, C_pre]; rw [ite_eq_left ⟨hu, hq₁₀_mem, ht0⟩, hchar1]; ring
      rw [hsum1, hsum2, heckeEisNonconst_q2_gauss_eval P χ₂ hprim cl 𝔯 ht0 t.2]
      by_cases ht_mem : t.1 ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
      · rw [ite_eq_left ht_mem, dite_eq_left ⟨hu, hu_mem, ht0, ht_mem⟩]; dsimp only [heckeEisNonconstInnerTerm]; rw [archFourierCont_zero_eval hk hu ht0 z]
        by_cases hpos : NumberField.IsTotallyPositive (u * t.1)
        · rw [ite_eq_left hpos, ite_eq_left hpos]; set 𝔟 := toPrincipalIdeal (𝓞 F) F (Units.mk0 t.1 ht0) * (P.t cl * 𝔯⁻¹)⁻¹
          have hsgn_eq := signedChar_arch_cancel χ₁ χ₂ hsgn 𝔯 (P.t cl * 𝔯⁻¹) hu ht0 hpos
          have hsc := inner_c_scalar_cancel P hk 𝔫₁ 𝔫₂ cl 𝔯 𝔟 (absNorm_t_eq P cl 𝔯 ht0)
          calc _ = (evalSignedChar χ₁ u 𝔯⁻¹ * evalSignedChar χ₂ t.1 (P.t cl * 𝔯⁻¹)⁻¹ * (∏ w : InfinitePlace F, if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k)) *
                (((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) * (idealCovolume J₂ : ℂ)⁻¹ *
                  ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ)) ^ Fintype.card (InfinitePlace F) *
                  ((|(Algebra.norm ℚ t.1 : ℝ)| : ℝ) : ℂ) ^ (k - 1).toNat * ((Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ))) * eF (u * t.1) z := by ring
            _ = _ := by rw [hsgn_eq, hsc]; ring
        · rw [ite_eq_right hpos, ite_eq_right hpos]; simp
      · rw [ite_eq_right ht_mem, dite_eq_right (fun h ↦ ht_mem h.2.2.2)]; simp
    · rw [dite_eq_right (fun h ↦ hqt ⟨h.1, h.2.1, h.2.2.1⟩)]
      refine Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_; dsimp only [term]; rw [ite_eq_right]; intro ⟨hu, hmem, ht0⟩
      exact hqt ⟨hu, by simpa [fracQuotRep] using (𝔯 : Submodule (𝓞 F) F).add_mem (hJ1_le hmem) (Quotient.out q₁).2, ht0⟩
  let emb : {q : Q // Quotient.out q ≠ 0 ∧ Quotient.out q ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F)} × {t : F // t ≠ 0 ∧ t ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)} → Q × D₂ :=
    fun p ↦ (p.1.1, ⟨p.2.1, mem_dual_J2_of_mem P cl 𝔫₁ 𝔯 p.2.2.2⟩)
  have hemb : Function.Injective emb := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by cases h; rfl
  let f_sub : Q × D₂ → ℂ := fun p ↦ if h : Quotient.out p.1 ≠ 0 ∧ Quotient.out p.1 ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2.1 ≠ 0 ∧ p.2.1 ∈ ((P.t cl * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then
    C_rhs * heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z ⟨⟨p.1, h.1, h.2.1⟩, ⟨p.2.1, h.2.2.1, h.2.2.2⟩⟩ else 0
  have hsupp : Function.support f_sub ⊆ Set.range emb := fun p hp ↦ by
    by_contra hnot; exact hp (by dsimp only [f_sub]; rw [dite_eq_right]; intro ⟨h1, h2, h3, h4⟩; exact hnot ⟨⟨⟨p.1, h1, h2⟩, ⟨p.2.1, h3, h4⟩⟩, Prod.ext rfl rfl⟩)
  rw [hlhs, tsum_congr hinner_p]; change (∑' p : Q × D₂, f_sub p) = _; rw [← hemb.tsum_eq hsupp]
  have hval : ∀ p, f_sub (emb p) = C_rhs * heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z p := fun p ↦ by dsimp only [f_sub, emb]; rw [dite_eq_left ⟨p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2⟩]
  simp_rw [hval, tsum_mul_left]; rfl

end Lib.HilbertModularForms