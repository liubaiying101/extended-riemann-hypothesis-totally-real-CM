module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullPowExpand
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullShiftBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MinNormThetaPower
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Shifted Theta-Null Support and Power-Tuple Norm Gap (`M2b`)
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section PowerGap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rpow_inv_pow_self' {x : ℝ} (hx : 0 ≤ x) {g : ℕ} (hg : g ≠ 0) :
    (x ^ (1 / (g : ℝ))) ^ g = x := by
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hgR, Real.rpow_one]

/-- Classification of support and unit leading coefficients of a single shifted theta-null. -/
theorem rmLevelThetaNullQSeries_shiftLevelIndex_support
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big C_odd M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big)
    (hM₁_odd : Odd M₁) (hM₁_ge : 3 ≤ M₁) (hCM : C_odd ∣ M₁)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : congUnitSubgroup (F := F) C_odd)
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    let M_aug := rmAugQLattice P he hn hr_big
    let μ₀_val : F := ((n : F) / 2) * e * (shiftElem M₁ a) ^ 2
    ∃ (μ₀ : PosSupport M_aug), μ₀.1 = μ₀_val ∧ μ₀ ≠ PosSupport.zero M_aug ∧
      let θ := rmThetaQLatticeToAug P he hn hr_big R
        (rmLevelThetaNullQSeries P he hn hr_big (shiftLevelIndex P he hn hr_big a ha hdiv w.1) ζ)
      (∀ u ∈ shiftUnitStab C_odd M₁ a,
        θ.coeff (PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀) = 1) ∧
      (∀ ν : PosSupport M_aug, θ.coeff ν ≠ 0 →
        (∃ u ∈ shiftUnitStab C_odd M₁ a,
          PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀ = ν) ∨
        4 * posNormReal μ₀ ≤ posNormReal ν) := by
  obtain ⟨acof, hacof⟩ := exists_cofactor_norm a
  obtain ⟨hs_tot, hshift, huniq⟩ := minNorm_shift_quadExp M₁ hM₁_odd hM₁_ge a acof ha hacof
  let s_a : F := shiftElem M₁ a
  have hN0 : r_big * r_big * n ≠ 0 := mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') hn.pos.ne'
  have hμ₀_mem_th : ((n : F) / 2) * e * s_a ^ 2 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hne := shiftLevelIndex_fst_ne_zero P he hn hr_big hM₁_ge a ha hdiv 1
    let s1 := shiftLevelIndex P he hn hr_big a ha hdiv 1
    let x_raw : rmDualIdeal0 P e (r_big * r_big * n) :=
      ⟨((1 : (𝓞 F)ˣ) : F) * shiftElem M₁ a / (r_big : F),
        shiftElem_mul_unit_div_mem_dualIdeal0 P he hn hr_big a ha hdiv 1⟩
    have hsub : rmLevelU0 P e (r_big * r_big * n) s1 -
        ((1 : (𝓞 F)ˣ) : F) * shiftElem M₁ a / (r_big : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [rmLevelU0, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      let x_out : rmDualIdeal0 P e (r_big * r_big * n) := Quotient.out s1.1
      have hq : Submodule.Quotient.mk (p := (rmLatIdeal0 (F := F)).submoduleOf
          (rmDualIdeal0 P e (r_big * r_big * n))) (x_out - x_raw) = 0 := by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact Quotient.out_eq s1.1
      exact (Submodule.Quotient.mk_eq_zero
        ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r_big * r_big * n)))).mp hq
    obtain ⟨d₀, hd₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hsub
    have hmem := (rmLevelQuadExp_mem_posSupport P he hn hr_big s1 (-(r_big : 𝓞 F) * d₀)).1
    have hr_ne : (r_big : F) ≠ 0 := Nat.cast_ne_zero.mpr hr_big.pos.ne'
    have hu : (r_big : F) * rmLevelU0 P e (r_big * r_big * n) s1 = s_a + (r_big : F) * (d₀ : F) := by
      have hdF : (d₀ : F) = rmLevelU0 P e (r_big * r_big * n) s1 - s_a / (r_big : F) := by
        simpa [s_a] using hd₀
      field_simp [hr_ne] at hdF ⊢; linear_combination -hdF
    convert hmem using 1
    dsimp only [rmLevelQuadExp]; rw [hu]; simp only [map_mul, map_neg, map_natCast]; ring
  have hμ₀_tot : NumberField.IsTotallyPositive (((n : F) / 2) * e * s_a ^ 2) := by
    have hn2 : NumberField.IsTotallyPositive ((n : F) / 2) := by
      rw [show (n : F) / 2 = (((n : ℚ) / 2 : ℚ) : F) by push_cast; rfl]
      exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr hn.pos))
    exact (hn2.mul he.2.1).mul (by rw [sq]; exact hs_tot.mul hs_tot)
  let μ₀ : PosSupport (rmAugQLattice P he hn hr_big) :=
    ⟨((n : F) / 2) * e * s_a ^ 2, rmThetaQLattice_le_rmAugQLattice P he hn hr_big hμ₀_mem_th,
      Or.inr hμ₀_tot⟩
  have hμ₀_ne : μ₀ ≠ PosSupport.zero _ := fun h0 ↦
    ne_zero_of_isTotallyPositive hμ₀_tot (congrArg Subtype.val h0)
  refine ⟨μ₀, rfl, hμ₀_ne, ?_, ?_⟩
  · intro u hu
    let ν := PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀
    have hν_mem : ν.1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) :=
      Submodule.smul_mem (rmThetaQLattice P he.2.1 hN0 : Submodule (𝓞 F) F)
        (((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) hμ₀_mem_th
    dsimp only [rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    rw [dite_eq_left hν_mem,
      rmLevelThetaNullQSeries_shiftLevelIndex_coeff P he hn hr_big hM₁_ge a ha hdiv w.1 ζ]
    obtain ⟨z₀, hz₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu
    let x₀ : 𝓞 F := (w.1 : 𝓞 F) * z₀
    have hx₀_eq : ((x₀ : 𝓞 F) : F) + ((w.1 : 𝓞 F) : F) * s_a =
        (((u.1 * w.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * s_a := by
      have hzF : algebraMap (𝓞 F) F z₀ = (((u.1 : 𝓞 F) : F) - 1) * s_a := hz₀
      change algebraMap (𝓞 F) F ((w.1 : 𝓞 F) * z₀) + ((w.1 : 𝓞 F) : F) * s_a =
        algebraMap (𝓞 F) F ((u.1 : 𝓞 F) * (w.1 : 𝓞 F)) * s_a
      rw [map_mul, map_mul, hzF]; ring
    have hcard : (finite_shiftQuadExp_fiber he.2.1 hn.pos.ne' (M₁ := M₁) a w.1 ν.1).toFinset = {x₀} := by
      ext x; rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
      change ((n : F) / 2) * e * ((x : F) + ((w.1 : 𝓞 F) : F) * s_a) ^ 2 =
        ((((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * (((n : F) / 2) * e * s_a ^ 2) ↔ x = x₀
      have hc : ((n : F) / 2) * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') two_ne_zero)
        (ne_zero_of_isTotallyPositive he.2.1)
      have hmul_rhs : ((((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * (((n : F) / 2) * e * s_a ^ 2) =
          ((n : F) / 2) * e * (((x₀ : 𝓞 F) : F) + ((w.1 : 𝓞 F) : F) * s_a) ^ 2 := by
        rw [hx₀_eq]; push_cast; ring
      rw [hmul_rhs, mul_right_inj' hc]
      constructor
      · intro hsq
        have hwinv : ((w.1⁻¹ : (𝓞 F)ˣ) : F) * ((w.1 : 𝓞 F) : F) = 1 := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        have hscale (t : 𝓞 F) : ((((w.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * t : 𝓞 F) : F) + s_a =
            ((w.1⁻¹ : (𝓞 F)ˣ) : F) * ((t : F) + ((w.1 : 𝓞 F) : F) * s_a) := by
          push_cast; rw [mul_add, ← mul_assoc, hwinv, one_mul]
        have hsq' : (((((w.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * x : 𝓞 F) : F) + s_a) ^ 2 =
            (((((w.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * x₀ : 𝓞 F) : F) + s_a) ^ 2 := by
          rw [hscale x, hscale x₀, mul_pow, mul_pow, hsq]
        have heq := huniq _ _ hsq'
        simpa [← mul_assoc, ← Units.val_mul] using congrArg ((w.1 : 𝓞 F) * ·) heq
      · rintro rfl; rfl
    rw [hcard, Finset.card_singleton, Nat.cast_one]
  · intro ν hνc
    dsimp only [rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk] at hνc
    by_cases hmem : ν.1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmem,
        rmLevelThetaNullQSeries_shiftLevelIndex_coeff P he hn hr_big hM₁_ge a ha hdiv w.1 ζ] at hνc
      have hne_emp : (finite_shiftQuadExp_fiber he.2.1 hn.pos.ne' (M₁ := M₁) a w.1 ν.1).toFinset.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero] at hνc; exact hνc rfl
      obtain ⟨x, hx⟩ := hne_emp; rw [Set.Finite.mem_toFinset] at hx
      let x' : 𝓞 F := ((w.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * x
      have hwinv : ((w.1⁻¹ : (𝓞 F)ˣ) : F) * ((w.1 : 𝓞 F) : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hx_scale : (x : F) + ((w.1 : 𝓞 F) : F) * s_a = ((w.1 : 𝓞 F) : F) * ((x' : F) + s_a) := by
        dsimp only [x']; push_cast; linear_combination -(x : F) * hwinv
      have hν_eq : ν.1 = (((w.1 ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * (((n : F) / 2) * e * ((x' : F) + s_a) ^ 2) := by
        have hx' : ((n : F) / 2) * e * ((x : F) + ((w.1 : 𝓞 F) : F) * s_a) ^ 2 = ν.1 := hx
        rw [← hx', hx_scale]; push_cast; ring
      obtain ⟨_, hxs_eq, _, _, hnorm_nonunit⟩ := hshift x'
      let y : 𝓞 F := 1 + (M₁ : 𝓞 F) * acof * x'
      by_cases hyu : IsUnit y
      · left; obtain ⟨uy, huy⟩ := hyu
        have huy_cong : uy ∈ congUnitSubgroup (F := F) C_odd := by
          obtain ⟨q, hq⟩ := hCM
          refine Ideal.mem_span_singleton.mpr ⟨(q : 𝓞 F) * acof * x', ?_⟩
          rw [huy]; dsimp only [y]; rw [hq]; push_cast; ring
        have huy_stab : (⟨uy, huy_cong⟩ : congUnitSubgroup (F := F) C_odd) ∈ shiftUnitStab C_odd M₁ a := by
          refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x', ?_⟩
          have h1 : ((((uy : 𝓞 F) : F) - 1)) * s_a = (x' : F) := by
            have hyF : ((uy : 𝓞 F) : F) - 1 = (M₁ : F) * (acof : F) * (x' : F) := by
              have := congrArg (algebraMap (𝓞 F) F) (show (uy : 𝓞 F) - 1 = (M₁ : 𝓞 F) * acof * x' by
                rw [huy]; dsimp only [y]; ring)
              simpa [map_sub, map_one, map_mul, map_natCast] using this
            have hacofF : (a : F) * (acof : F) = (Algebra.norm ℤ a : F) := by
              simpa [map_mul] using congrArg (algebraMap (𝓞 F) F) hacof
            have hM₁_ne : (M₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hNa_ne : (Algebra.norm ℤ a : F) ≠ 0 := by
              have hprod : (Algebra.norm ℤ a : ℝ) = ∏ v : InfinitePlace F, realEmb v (a : F) := by
                rw [prod_realEmb_eq_norm_real (a : F), ← Algebra.coe_norm_int a]; simp
              have hgt : (0 : ℝ) < (Algebra.norm ℤ a : ℝ) :=
                hprod ▸ Finset.prod_pos fun v _ ↦ NumberField.isTotallyPositive_iff.mp ha v
                  (IsTotallyReal.isReal v)
              exact_mod_cast hgt.ne'
            rw [hyF]; dsimp only [s_a, shiftElem]
            calc (M₁ : F) * (acof : F) * (x' : F) * ((a : F) / ((M₁ : F) * (Algebra.norm ℤ a : F)))
                = (x' : F) * ((M₁ : F) * ((a : F) * (acof : F))) / ((M₁ : F) * (Algebra.norm ℤ a : F)) := by ring
              _ = (x' : F) := by rw [hacofF, mul_div_cancel_right₀ _ (mul_ne_zero hM₁_ne hNa_ne)]
          exact h1.symm
        refine ⟨⟨uy, huy_cong⟩, huy_stab, Subtype.ext ?_⟩
        change ((((uy * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * μ₀.1 = ν.1
        have hxs' : (x' : F) + s_a = s_a * (y : F) := hxs_eq
        have huyF : (y : F) = ((uy : 𝓞 F) : F) := by exact_mod_cast huy.symm
        rw [hν_eq, hxs', huyF]; dsimp only [μ₀]; push_cast; ring
      · right; have h4 : 4 * ∏ v : InfinitePlace F, realEmb v (s_a ^ 2) ≤
            ∏ v : InfinitePlace F, realEmb v (((x' : F) + s_a) ^ 2) := hnorm_nonunit hyu
        have hw_prod : ∏ v : InfinitePlace F, realEmb v (((w.1 ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 :=
          prod_realEmb_totPosUnit_eq_one (sq_unit_totPos w.1)
        have hne_pos : 0 ≤ ∏ v : InfinitePlace F, realEmb v (((n : F) / 2) * e) :=
          Finset.prod_nonneg fun v _ ↦ by
            have : NumberField.IsTotallyPositive (((n : F) / 2) * e) := by
              have hn2 : NumberField.IsTotallyPositive ((n : F) / 2) := by
                rw [show (n : F) / 2 = (((n : ℚ) / 2 : ℚ) : F) by push_cast; rfl]
                exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr hn.pos))
              exact hn2.mul he.2.1
            exact (NumberField.isTotallyPositive_iff.mp this v (IsTotallyReal.isReal v)).le
        have hν_norm : posNormReal ν =
            (∏ v : InfinitePlace F, realEmb v (((n : F) / 2) * e)) *
            (∏ v : InfinitePlace F, realEmb v (((x' : F) + s_a) ^ 2)) := by
          rw [posNormReal, hν_eq]; simp_rw [map_mul, Finset.prod_mul_distrib, hw_prod, one_mul]
        have hμ₀_norm : posNormReal μ₀ =
            (∏ v : InfinitePlace F, realEmb v (((n : F) / 2) * e)) *
            (∏ v : InfinitePlace F, realEmb v (s_a ^ 2)) := by
          rw [posNormReal]; change ∏ v, realEmb v (((n : F) / 2) * e * s_a ^ 2) = _
          simp_rw [map_mul, Finset.prod_mul_distrib]
        rw [hν_norm, hμ₀_norm]; nlinarith
    · rw [dite_eq_right hmem] at hνc; exact absurd rfl hνc

/-- Classifies any `(4·2^g)`-tuple of nonzero terms of `θ_{w · s_a}`: either all entries coincide
at a single `shiftUnitStab`-orbit point, or the sum has norm `≥ thetaPowerGap c_U * N(μ_a)`. -/
theorem theta_pow_tuple_class
    {M_aug : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {C_odd M₁ : ℕ} (hC_odd : Odd C_odd) (hC3 : 3 ≤ C_odd) (a : 𝓞 F)
    (w : congUnitSubgroup (F := F) C_odd)
    {c_U : ℝ}
    (hcU : ∀ v ∈ sqCongUnitSubgroup (F := F) C_odd, v ≠ 1 →
      (Fintype.card (InfinitePlace F) : ℝ) + c_U ≤
        ∑ v' : InfinitePlace F, realEmb v' ((v : 𝓞 F) : F))
    (hcU_pos : 0 < c_U)
    {μ₀ μ_a : PosSupport M_aug} (hμ₀_ne : μ₀ ≠ PosSupport.zero M_aug)
    (hμ_a_eq : μ_a.1 = ((4 * 2 ^ Module.finrank ℚ F : ℕ) : F) * μ₀.1)
    {R : Type*} [CommRing R] {θ : FormalQSeries F M_aug R}
    (hθ_supp : ∀ ν : PosSupport M_aug, θ.coeff ν ≠ 0 →
      (∃ u ∈ shiftUnitStab C_odd M₁ a,
        PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀ = ν) ∨
      4 * posNormReal μ₀ ≤ posNormReal ν)
    (ν : PosSupport M_aug) (t : Fin (4 * 2 ^ Module.finrank ℚ F) → PosSupport M_aug)
    (hsum : ∑ k : Fin (4 * 2 ^ Module.finrank ℚ F), (t k).1 = ν.1)
    (ht_nz : ∀ k, θ.coeff (t k) ≠ 0) :
    (∃ u ∈ shiftUnitStab C_odd M₁ a,
      (∀ k, t k = PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀) ∧
      PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a = ν) ∨
    thetaPowerGap (F := F) c_U * posNormReal μ_a ≤ posNormReal ν := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos_nat : 0 < g := by dsimp [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos_nat
  let D_pow : ℕ := 4 * 2 ^ Module.finrank ℚ F
  have hD_pos_nat : 0 < D_pow := by positivity
  have hD_ge2 : 2 ≤ D_pow := by
    have : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_two_pow; dsimp [D_pow]; omega
  have hμ₀_tot : NumberField.IsTotallyPositive μ₀.1 :=
    (μ₀.2.2).resolve_left fun h0 ↦ hμ₀_ne (Subtype.ext h0)
  have hμ₀_pos : 0 < posNormReal μ₀ := posNormReal_pos hμ₀_ne
  have hμ_a_norm : posNormReal μ_a = (D_pow : ℝ) ^ g * posNormReal μ₀ := by
    rw [posNormReal, posNormReal, hμ_a_eq]
    simp_rw [map_mul, map_natCast, Finset.prod_mul_distrib, Finset.prod_const]; rfl
  have hμ_a_pos : 0 < posNormReal μ_a := by rw [hμ_a_norm]; positivity
  have ht_ne0 (k : Fin D_pow) : t k ≠ PosSupport.zero M_aug := by
    intro h0
    rcases hθ_supp (t k) (ht_nz k) with ⟨u, _, hu⟩ | h4
    · have hval := congrArg Subtype.val hu; rw [h0] at hval
      exact ne_zero_of_isTotallyPositive ((NumberField.mem_totallyPositiveIntegerUnits.mp
        (sq_unit_totPos (u.1 * w.1))).mul hμ₀_tot) hval
    · rw [h0, posNormReal_zero] at h4; linarith
  have ht_ge (k : Fin D_pow) : posNormReal μ₀ ≤ posNormReal (t k) := by
    rcases hθ_supp (t k) (ht_nz k) with ⟨_, _, hu⟩ | h4
    · rw [← hu, posNormReal_smulUnit]
    · linarith
  have hmink : ∑ k : Fin D_pow, (posNormReal (t k)) ^ (1 / (g : ℝ)) ≤
      (posNormReal ν) ^ (1 / (g : ℝ)) := by
    have hm := minkowski_prod_sum_ge (F := F) Finset.univ Finset.univ_nonempty
      (fun k v ↦ realEmb v (t k).1) (fun k _ v ↦ realEmb_pos_of_posSupport_ne_zero (ht_ne0 k) v)
    have hν_emb : (∏ v : InfinitePlace F, ∑ k ∈ (Finset.univ : Finset (Fin D_pow)), realEmb v (t k).1) =
        posNormReal ν := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← map_sum, hsum]
    rw [hν_emb] at hm
    exact hm
  by_cases hbig : ∃ k₀ : Fin D_pow, 4 * posNormReal μ₀ ≤ posNormReal (t k₀)
  · right; obtain ⟨k₀, hk₀⟩ := hbig
    have hrhs_ge : (1 + ((4 : ℝ) ^ (1 / (g : ℝ)) - 1) / (D_pow : ℝ)) *
        ((D_pow : ℝ) * (posNormReal μ₀) ^ (1 / (g : ℝ))) ≤ (posNormReal ν) ^ (1 / (g : ℝ)) := by
      have h1 : (4 : ℝ) ^ (1 / (g : ℝ)) * (posNormReal μ₀) ^ (1 / (g : ℝ)) ≤ (posNormReal (t k₀)) ^ (1 / (g : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) hμ₀_pos.le]; exact Real.rpow_le_rpow (by positivity) hk₀ (by positivity)
      have h2 : ∑ k ∈ Finset.univ.erase k₀, (posNormReal μ₀) ^ (1 / (g : ℝ)) ≤ ∑ k ∈ Finset.univ.erase k₀, (posNormReal (t k)) ^ (1 / (g : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow hμ₀_pos.le (ht_ge k) (by positivity)
      have hcard : ((Finset.univ.erase k₀).card : ℝ) = (D_pow : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.cast_sub hD_pos_nat
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at h2
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin D_pow ↦ (posNormReal (t k)) ^ (1 / (g : ℝ))) (Finset.mem_univ k₀)
      have hD_ne : (D_pow : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos_nat.ne'
      have halg : (1 + ((4 : ℝ) ^ (1 / (g : ℝ)) - 1) / (D_pow : ℝ)) * ((D_pow : ℝ) * (posNormReal μ₀) ^ (1 / (g : ℝ))) =
          (4 : ℝ) ^ (1 / (g : ℝ)) * (posNormReal μ₀) ^ (1 / (g : ℝ)) + ((D_pow : ℝ) - 1) * (posNormReal μ₀) ^ (1 / (g : ℝ)) := by
        field_simp [hD_ne]; ring
      linarith
    have h41 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / (g : ℝ)) := (Real.one_lt_rpow (by norm_num) (by positivity)).le
    have hpow := pow_le_pow_left₀ (by positivity) hrhs_ge g
    rw [mul_pow, mul_pow, rpow_inv_pow_self' hμ₀_pos.le hg_pos_nat.ne',
      rpow_inv_pow_self' (posNormReal_nonneg ν) hg_pos_nat.ne', ← hμ_a_norm] at hpow
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hμ_a_pos.le).trans hpow
  · push Not at hbig
    have hall_u (k : Fin D_pow) : ∃ u ∈ shiftUnitStab C_odd M₁ a,
        PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀ = t k :=
      (hθ_supp (t k) (ht_nz k)).resolve_right fun h4 ↦ not_lt.mpr h4 (hbig k)
    let uOf (k : Fin D_pow) : congUnitSubgroup (F := F) C_odd := (hall_u k).choose
    have huOf_stab (k : Fin D_pow) : uOf k ∈ shiftUnitStab C_odd M₁ a := (hall_u k).choose_spec.1
    have huOf_eq (k : Fin D_pow) :
        PosSupport.smulUnit (((uOf k).1 * w.1) ^ 2) (sq_unit_totPos ((uOf k).1 * w.1)) μ₀ = t k :=
      (hall_u k).choose_spec.2
    by_cases hdiff : ∃ k₁ k₂ : Fin D_pow, uOf k₁ ≠ uOf k₂
    · right; obtain ⟨k₁, k₂, hne_u⟩ := hdiff
      have hne_k : k₁ ≠ k₂ := fun h ↦ hne_u (congrArg uOf h)
      let u_rel : congUnitSubgroup (F := F) C_odd := (uOf k₁)⁻¹ * uOf k₂
      have hu_rel_ne1 : u_rel.1 ≠ 1 := fun h1 ↦ hne_u (Subtype.ext (by
        simpa [u_rel, ← mul_assoc] using (congrArg ((uOf k₁).1 * ·) h1).symm))
      have hu_sq_ne1 : u_rel.1 ^ 2 ≠ 1 := fun h1 ↦ hu_rel_ne1
        (congUnitSubgroup_sq_inj hC_odd hC3 u_rel.2 (one_mem _) (by simpa using h1))
      have hprod_ge := prod_one_add_unit_ge (sqCongUnitSubgroup (F := F) C_odd)
        (sqCongUnitSubgroup_le_totPos C_odd) hcU ⟨u_rel.1, u_rel.2, rfl⟩ hu_sq_ne1
      let b : Fin D_pow → InfinitePlace F → ℝ := fun k v ↦
        if k = k₁ then realEmb v (t k₁).1 + realEmb v (t k₂).1 else realEmb v (t k).1
      have hk1_mem : k₁ ∈ Finset.univ.erase k₂ := Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ _⟩
      have hm2 := minkowski_prod_sum_ge (F := F) (Finset.univ.erase k₂) ⟨k₁, hk1_mem⟩ b
        (fun k _ v ↦ by
          dsimp only [b]; split_ifs
          · exact add_pos (realEmb_pos_of_posSupport_ne_zero (ht_ne0 k₁) v)
              (realEmb_pos_of_posSupport_ne_zero (ht_ne0 k₂) v)
          · exact realEmb_pos_of_posSupport_ne_zero (ht_ne0 k) v)
      have hb_sum (v : InfinitePlace F) : ∑ k ∈ Finset.univ.erase k₂, b k v = realEmb v ν.1 := by
        rw [← Finset.add_sum_erase _ _ hk1_mem]
        have hrest : ∑ k ∈ (Finset.univ.erase k₂).erase k₁, b k v = ∑ k ∈ (Finset.univ.erase k₂).erase k₁, realEmb v (t k).1 :=
          Finset.sum_congr rfl fun k hk ↦ by dsimp only [b]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)
        rw [hrest]; dsimp only [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hfull := Finset.add_sum_erase Finset.univ (fun k ↦ realEmb v (t k).1) (Finset.mem_univ k₂)
        have hfull2 := Finset.add_sum_erase (Finset.univ.erase k₂) (fun k ↦ realEmb v (t k).1) hk1_mem
        have hsum_v : ∑ k : Fin D_pow, realEmb v (t k).1 = realEmb v ν.1 := by rw [← map_sum, hsum]
        linarith
      simp_rw [hb_sum] at hm2
      have hpair_prod : ∏ v : InfinitePlace F, b k₁ v =
          posNormReal μ₀ * ∏ v : InfinitePlace F, (1 + realEmb v ((u_rel.1 ^ 2 : (𝓞 F)ˣ) : F)) := by
        have hu_eq (v : InfinitePlace F) : b k₁ v =
            realEmb v (t k₁).1 * (1 + realEmb v ((u_rel.1 ^ 2 : (𝓞 F)ˣ) : F)) := by
          dsimp only [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← huOf_eq k₁, ← huOf_eq k₂]
          have hrel : (uOf k₂).1 * w.1 = u_rel.1 * ((uOf k₁).1 * w.1) := by
            dsimp [u_rel]; rw [mul_comm (uOf k₁).1⁻¹ (uOf k₂).1, mul_assoc, inv_mul_cancel_left]
          change realEmb v ((((((uOf k₁).1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * μ₀.1) +
              realEmb v ((((((uOf k₂).1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * μ₀.1) =
            realEmb v ((((((uOf k₁).1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * μ₀.1) *
              (1 + realEmb v ((u_rel.1 ^ 2 : (𝓞 F)ˣ) : F))
          rw [hrel]; push_cast
          simp only [map_mul, map_pow]; ring
        simp_rw [hu_eq, Finset.prod_mul_distrib]; congr 1
        change ∏ v : InfinitePlace F, realEmb v (t k₁).1 = posNormReal μ₀
        rw [← posNormReal, ← huOf_eq k₁, posNormReal_smulUnit]
      have hpair_rpow : 2 * (1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) * (posNormReal μ₀) ^ (1 / (g : ℝ)) ≤
          (∏ v : InfinitePlace F, b k₁ v) ^ (1 / (g : ℝ)) := by
        have hle : (2 : ℝ) ^ g * Real.sqrt (1 + c_U / 2) * posNormReal μ₀ ≤ ∏ v : InfinitePlace F, b k₁ v := by
          rw [hpair_prod, mul_comm (posNormReal μ₀)]; exact mul_le_mul_of_nonneg_right hprod_ge hμ₀_pos.le
        have hrp := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / g)
        rw [Real.mul_rpow (by positivity) hμ₀_pos.le, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
          ← Real.rpow_natCast (2 : ℝ) g, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hg_pos.ne',
          Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
          show (1 / 2 : ℝ) * (1 / (g : ℝ)) = 1 / (2 * (g : ℝ)) by ring] at hrp
        exact hrp
      rw [← Finset.add_sum_erase _ _ hk1_mem] at hm2
      have hrest_eq : ∑ k ∈ (Finset.univ.erase k₂).erase k₁, (∏ v : InfinitePlace F, b k v) ^ (1 / (g : ℝ)) =
          ((D_pow : ℝ) - 2) * (posNormReal μ₀) ^ (1 / (g : ℝ)) := by
        have hterm (k : Fin D_pow) (hk : k ∈ (Finset.univ.erase k₂).erase k₁) :
            (∏ v : InfinitePlace F, b k v) ^ (1 / (g : ℝ)) = (posNormReal μ₀) ^ (1 / (g : ℝ)) := by
          have hbk : ∏ v : InfinitePlace F, b k v = posNormReal (t k) := Finset.prod_congr rfl fun v _ ↦ by
            dsimp only [b]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)
          rw [hbk, ← huOf_eq k, posNormReal_smulUnit]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hk1_mem,
          Finset.card_erase_of_mem (Finset.mem_univ k₂), Finset.card_univ, Fintype.card_fin]
        congr 1; exact_mod_cast (show ((D_pow - 1 - 1 : ℕ) : ℝ) = (D_pow : ℝ) - 2 by
          rw [show D_pow - 1 - 1 = D_pow - 2 by omega, Nat.cast_sub hD_ge2]; norm_num)
      rw [hrest_eq] at hm2
      have hD_ne : (D_pow : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos_nat.ne'
      have halg : (1 + 2 * ((1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) - 1) / (D_pow : ℝ)) *
          ((D_pow : ℝ) * (posNormReal μ₀) ^ (1 / (g : ℝ))) =
          2 * (1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) * (posNormReal μ₀) ^ (1 / (g : ℝ)) +
          ((D_pow : ℝ) - 2) * (posNormReal μ₀) ^ (1 / (g : ℝ)) := by field_simp [hD_ne]; ring
      have hc1 : (1 : ℝ) ≤ (1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) :=
        (Real.one_lt_rpow (by linarith) (by positivity)).le
      have hm2' : (∏ w, b k₁ w) ^ (1 / (g : ℝ)) + ((D_pow : ℝ) - 2) * (posNormReal μ₀) ^ (1 / (g : ℝ)) ≤
          (posNormReal ν) ^ (1 / (g : ℝ)) := hm2
      have hstep : (1 + 2 * ((1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) - 1) / (D_pow : ℝ)) *
          ((D_pow : ℝ) * (posNormReal μ₀) ^ (1 / (g : ℝ))) ≤ (posNormReal ν) ^ (1 / (g : ℝ)) := by
        linarith
      have hpow := pow_le_pow_left₀ (by positivity) hstep g
      rw [mul_pow, mul_pow, rpow_inv_pow_self' hμ₀_pos.le hg_pos_nat.ne',
        rpow_inv_pow_self' (posNormReal_nonneg ν) hg_pos_nat.ne', ← hμ_a_norm] at hpow
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hμ_a_pos.le).trans hpow
    · push Not at hdiff; left
      let k0 : Fin D_pow := ⟨0, hD_pos_nat⟩
      refine ⟨uOf k0, huOf_stab k0, fun k ↦ by rw [← huOf_eq k, ← hdiff k0 k], Subtype.ext ?_⟩
      rw [← hsum]
      have hterm (k : Fin D_pow) : (t k).1 = ((((uOf k0).1 * w.1) ^ 2 : (𝓞 F)ˣ) : F) * μ₀.1 := by
        rw [← huOf_eq k, ← hdiff k0 k]; rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change ((((uOf k0).1 * w.1) ^ 2 : (𝓞 F)ˣ) : F) * μ_a.1 = _
      rw [hμ_a_eq]; ring

end PowerGap

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
