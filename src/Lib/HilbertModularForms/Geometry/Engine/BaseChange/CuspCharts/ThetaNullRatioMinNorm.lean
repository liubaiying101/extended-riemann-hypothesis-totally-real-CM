module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullPowExpand
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullShiftBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullPowerGap
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Minimum-Norm Exponent & Cross-Term Gap for `rmAugNullRatioQSeries` (`M2b`)

Proves `rmAugNullRatioQSeries_shiftLevelIndex_minNorm`: for odd `C_odd ≥ 3`, odd `M₁` with
`C_odd ∣ M₁` and `4 * 2^g ≤ M₁`, totally positive `a : 𝓞 F` with `M₁ * N(a) ∣ r_big`, and
`w ∈ congUnitSubgroup C_odd`:
- `f_w := rmAugNullRatioQSeries P he hn hr_big (Sum.inl (shiftLevelIndex ... w.1)) ζ`
  has exact coefficient `1` on every element of the `shiftUnitStab`-orbit of `w² · μ_a`,
- every other nonzero term of `f_w` has norm `≥ thetaPowerGap c_U * posNormReal μ_a`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section RatioMinNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Main shifted theta-null ratio minimum-norm & gap theorem (`M2b`):** -/
theorem rmAugNullRatioQSeries_shiftLevelIndex_minNorm
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big C_odd M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big)
    (hC_odd : Odd C_odd) (hC3 : 3 ≤ C_odd) (hM₁_odd : Odd M₁) (hCM : C_odd ∣ M₁)
    (hM₁_big : 4 * 2 ^ Module.finrank ℚ F ≤ M₁)
    {c_U : ℝ} (hcU_pos : 0 < c_U)
    (hcU : ∀ v ∈ sqCongUnitSubgroup (F := F) C_odd, v ≠ 1 →
      (Fintype.card (InfinitePlace F) : ℝ) + c_U ≤
        ∑ w : InfinitePlace F, realEmb w ((v : 𝓞 F) : F))
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : congUnitSubgroup (F := F) C_odd)
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    let M_aug := rmAugQLattice P he hn hr_big
    let D_pow : ℕ := 4 * 2 ^ Module.finrank ℚ F
    let μ_a_val : F := (D_pow : F) * (((n : F) / 2) * e * (shiftElem M₁ a) ^ 2)
    ∃ (μ_a : PosSupport M_aug), μ_a.1 = μ_a_val ∧ μ_a ≠ PosSupport.zero M_aug ∧
      let f_w := rmAugNullRatioQSeries P he hn hr_big
        (Sum.inl (shiftLevelIndex P he hn hr_big a ha hdiv w.1)) ζ
      (∀ u ∈ shiftUnitStab C_odd M₁ a,
        f_w.coeff (PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a) = 1) ∧
      (∀ ν : PosSupport M_aug, f_w.coeff ν ≠ 0 →
        (∃ u ∈ shiftUnitStab C_odd M₁ a,
          PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a = ν) ∨
        thetaPowerGap (F := F) c_U * posNormReal μ_a ≤ posNormReal ν) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos_nat : 0 < g := by dsimp [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
  let D_pow : ℕ := 4 * 2 ^ Module.finrank ℚ F
  have hD_pos_nat : 0 < D_pow := by positivity
  have hM₁_ge : 3 ≤ M₁ := by
    have : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_two_pow; omega
  let M_aug := rmAugQLattice P he hn hr_big
  obtain ⟨μ₀, hμ₀_val, hμ₀_ne, hθ_one, hθ_supp⟩ :=
    rmLevelThetaNullQSeries_shiftLevelIndex_support P he hn hr_big hM₁_odd hM₁_ge hCM a ha hdiv w ζ
  let θ := rmThetaQLatticeToAug P he hn hr_big R
    (rmLevelThetaNullQSeries P he hn hr_big (shiftLevelIndex P he hn hr_big a ha hdiv w.1) ζ)
  have hμ₀_tot : NumberField.IsTotallyPositive μ₀.1 :=
    (μ₀.2.2).resolve_left fun h0 ↦ hμ₀_ne (Subtype.ext h0)
  have hμ_a_mem : (D_pow : F) * μ₀.1 ∈ (M_aug : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Algebra.smul_def] using Submodule.smul_mem (M_aug : Submodule (𝓞 F) F) (D_pow : 𝓞 F) μ₀.2.1
  have hμ_a_tot : NumberField.IsTotallyPositive ((D_pow : F) * μ₀.1) := by
    have hD_tot : NumberField.IsTotallyPositive (D_pow : F) := by
      rw [show (D_pow : F) = ((D_pow : ℚ) : F) by simp]
      exact NumberField.isTotallyPositive_ratCast (Nat.cast_pos.mpr hD_pos_nat)
    exact hD_tot.mul hμ₀_tot
  let μ_a : PosSupport M_aug := ⟨(D_pow : F) * μ₀.1, hμ_a_mem, Or.inr hμ_a_tot⟩
  have hμ_a_ne : μ_a ≠ PosSupport.zero M_aug := fun h0 ↦
    ne_zero_of_isTotallyPositive hμ_a_tot (congrArg Subtype.val h0)
  have hμ_a_norm : posNormReal μ_a = (D_pow : ℝ) ^ g * posNormReal μ₀ := by
    rw [posNormReal, posNormReal]
    change ∏ v : InfinitePlace F, realEmb v ((D_pow : F) * μ₀.1) = _
    simp_rw [map_mul, map_natCast, Finset.prod_mul_distrib, Finset.prod_const]; rfl
  have hμ_a_pos : 0 < posNormReal μ_a := posNormReal_pos hμ_a_ne
  have hgap_gt1 : 1 < thetaPowerGap (F := F) c_U := one_lt_thetaPowerGap hcU_pos
  -- Step 1: `P_w := θ ^ D_pow` leading coeff = 1 and support gap
  let P_w := rmAugNullNumQSeries P he hn hr_big
    (Sum.inl (shiftLevelIndex P he hn hr_big a ha hdiv w.1)) ζ
  have hP_one (u : congUnitSubgroup (F := F) C_odd) (hu : u ∈ shiftUnitStab C_odd M₁ a) :
      P_w.coeff (PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a) = 1 := by
    let ν := PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a
    obtain ⟨S, hS_mem, hS_eq⟩ := coeff_pow_eq_sum θ D_pow ν
    change (θ ^ D_pow).coeff ν = 1
    rw [hS_eq]
    let t₀ : Fin D_pow → PosSupport M_aug :=
      fun _ ↦ PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ₀
    have ht₀_mem : t₀ ∈ S := (hS_mem t₀).mpr (by
      simp only [t₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (D_pow : F) * (((((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * μ₀.1) =
        (((((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : 𝓞 F) : F) * ((D_pow : F) * μ₀.1))
      ring)
    rw [Finset.sum_eq_single t₀]
    · exact Finset.prod_eq_one fun _ _ ↦ hθ_one u hu
    · intro t ht hne; by_contra hprod_nz
      have ht_nz (k : Fin D_pow) : θ.coeff (t k) ≠ 0 := fun h0 ↦
        hprod_nz (Finset.prod_eq_zero (Finset.mem_univ k) h0)
      rcases theta_pow_tuple_class (μ_a := μ_a) hC_odd hC3 a w hcU hcU_pos hμ₀_ne rfl hθ_supp ν t
          ((hS_mem t).mp ht) ht_nz with ⟨u', _, ht_eq, hν_eq⟩ | hgap
      · apply hne; ext k
        have hval := congrArg Subtype.val hν_eq
        change ((((u'.1 * w.1) ^ 2 : (𝓞 F)ˣ) : F) * ((D_pow : F) * μ₀.1)) =
          ((((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : F) * ((D_pow : F) * μ₀.1)) at hval
        have hu_eq : ((((u'.1 * w.1) ^ 2 : (𝓞 F)ˣ) : F)) = ((((u.1 * w.1) ^ 2 : (𝓞 F)ˣ) : F)) :=
          mul_right_cancel₀ (ne_zero_of_isTotallyPositive hμ_a_tot) hval
        rw [ht_eq k]; change ((((u'.1 * w.1) ^ 2 : (𝓞 F)ˣ) : F) * μ₀.1) = _; rw [hu_eq]; rfl
      · rw [show posNormReal ν = posNormReal μ_a from posNormReal_smulUnit _ _] at hgap; nlinarith
    · intro hnot; exact absurd ht₀_mem hnot
  have hP_supp (ν : PosSupport M_aug) (hνc : P_w.coeff ν ≠ 0) :
      (∃ u ∈ shiftUnitStab C_odd M₁ a,
        PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a = ν) ∨
      thetaPowerGap (F := F) c_U * posNormReal μ_a ≤ posNormReal ν := by
    obtain ⟨S, hS_mem, hS_eq⟩ := coeff_pow_eq_sum θ D_pow ν
    change (θ ^ D_pow).coeff ν ≠ 0 at hνc
    rw [hS_eq] at hνc
    obtain ⟨t, ht, hprod_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hνc
    have ht_nz (k : Fin D_pow) : θ.coeff (t k) ≠ 0 := fun h0 ↦
      hprod_nz (Finset.prod_eq_zero (Finset.mem_univ k) h0)
    rcases theta_pow_tuple_class (μ_a := μ_a) hC_odd hC3 a w hcU hcU_pos hμ₀_ne rfl hθ_supp ν t
        ((hS_mem t).mp ht) ht_nz with ⟨u, hu, _, hν_eq⟩ | hgap
    · exact Or.inl ⟨u, hu, hν_eq⟩
    · exact Or.inr hgap
  -- Step 2: Multiply by `Dinv = (rmAugNullDenomQSeries)⁻¹`
  let Dinv : FormalQSeries F M_aug R := ↑((isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).unit⁻¹)
  have hDinv_zero : Dinv.coeff (PosSupport.zero M_aug) = 1 := by
    have hD0 : (rmAugNullDenomQSeries P he hn hr_big ζ).coeff (PosSupport.zero M_aug) = 1 := by
      have h1 : FormalQSeries.constCoeffHom (rmThetaQLatticeToAug P he hn hr_big R
          (rmLevelThetaNullQSeries P he hn hr_big 0 ζ) ^ (4 * 2 ^ Module.finrank ℚ F)) = 1 := by
        rw [map_pow]
        change ((rmThetaQLatticeToAug P he hn hr_big R
          (rmLevelThetaNullQSeries P he hn hr_big 0 ζ)).coeff (PosSupport.zero _)) ^ _ = 1
        rw [rmThetaQLatticeToAug_constCoeff, rmLevelThetaNullQSeries_constCoeff_zero, one_pow]
      exact h1
    have h1 := congrArg (FormalQSeries.constCoeffHom (F := F) (M := M_aug) (R := R))
      (isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).mul_val_inv
    rw [map_mul, map_one] at h1
    change (rmAugNullDenomQSeries P he hn hr_big ζ).coeff (PosSupport.zero M_aug) *
      Dinv.coeff (PosSupport.zero M_aug) = 1 at h1
    rwa [hD0, one_mul] at h1
  let c₀ : ℝ := ((n : ℝ) / 2) ^ g * (∏ v : InfinitePlace F, realEmb v e)
  have hμ_a_le_c₀ : 4 * posNormReal μ_a ≤ c₀ := by
    have hNa_pos : (1 : ℝ) ≤ (Algebra.norm ℤ a : ℝ) := by
      have hprod : (Algebra.norm ℤ a : ℝ) = ∏ v : InfinitePlace F, realEmb v (a : F) := by
        rw [prod_realEmb_eq_norm_real (a : F), ← Algebra.coe_norm_int a]; simp
      have hgt : (0 : ℝ) < (Algebra.norm ℤ a : ℝ) :=
        hprod ▸ Finset.prod_pos fun v _ ↦ NumberField.isTotallyPositive_iff.mp ha v
          (IsTotallyReal.isReal v)
      have hz : 0 < Algebra.norm ℤ a := by exact_mod_cast hgt
      exact_mod_cast (show (1 : ℤ) ≤ Algebra.norm ℤ a by omega)
    have hs_prod : ∏ v : InfinitePlace F, realEmb v (shiftElem M₁ a ^ 2) =
        ((Algebra.norm ℤ a : ℝ) ^ 2) / ((M₁ : ℝ) ^ (2 * g) * (Algebra.norm ℤ a : ℝ) ^ (2 * g)) := by
      simp_rw [shiftElem, div_pow, mul_pow, map_div₀, map_mul, map_pow, map_natCast, map_intCast,
        Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const]
      have hpa : ∏ v : InfinitePlace F, realEmb v (a : F) = (Algebra.norm ℤ a : ℝ) := by
        rw [prod_realEmb_eq_norm_real (a : F), ← Algebra.coe_norm_int a]; simp
      rw [hpa]; simp only [Finset.card_univ, ← pow_mul, mul_comm 2 g]; rfl
    have hμ_a_eq : posNormReal μ_a = c₀ * ((D_pow : ℝ) / (M₁ : ℝ) ^ 2) ^ g *
        ((Algebra.norm ℤ a : ℝ) ^ 2 / (Algebra.norm ℤ a : ℝ) ^ (2 * g)) := by
      rw [hμ_a_norm, posNormReal, hμ₀_val]
      simp_rw [map_mul, map_div₀, map_natCast, map_ofNat, Finset.prod_mul_distrib,
        Finset.prod_div_distrib, Finset.prod_const, hs_prod]
      have hcard : Finset.univ.card = g := rfl
      rw [hcard, div_pow, ← pow_mul, mul_comm 2 g]; dsimp only [c₀]; rw [div_pow]; ring
    have hNa_rat : (Algebra.norm ℤ a : ℝ) ^ 2 / (Algebra.norm ℤ a : ℝ) ^ (2 * g) ≤ 1 :=
      (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hNa_pos (by omega))
    have hDM : (D_pow : ℝ) / (M₁ : ℝ) ^ 2 ≤ 1 / 4 := by
      have hM1R : (D_pow : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_big
      have hD4 : (4 : ℝ) ≤ (D_pow : ℝ) := by
        have : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_two_pow
        exact_mod_cast (show 4 ≤ D_pow by dsimp [D_pow]; omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hDMg : ((D_pow : ℝ) / (M₁ : ℝ) ^ 2) ^ g ≤ 1 / 4 := by
      refine (pow_le_pow_left₀ (by positivity) hDM g).trans ?_
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hg_pos_nat.ne')
    have hc₀_nn : 0 ≤ c₀ := mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ ↦
      (NumberField.isTotallyPositive_iff.mp he.2.1 v (IsTotallyReal.isReal v)).le)
    rw [hμ_a_eq]
    have hstep1 : c₀ * ((D_pow : ℝ) / (M₁ : ℝ) ^ 2) ^ g *
        ((Algebra.norm ℤ a : ℝ) ^ 2 / (Algebra.norm ℤ a : ℝ) ^ (2 * g)) ≤
        c₀ * ((D_pow : ℝ) / (M₁ : ℝ) ^ 2) ^ g := by
      nlinarith [mul_nonneg hc₀_nn (pow_nonneg (by positivity : (0 : ℝ) ≤ (D_pow : ℝ) / (M₁ : ℝ) ^ 2) g)]
    nlinarith
  have hP_ge (μ : PosSupport M_aug) (hμc : P_w.coeff μ ≠ 0) : posNormReal μ_a ≤ posNormReal μ := by
    rcases hP_supp μ hμc with ⟨_, _, rfl⟩ | hgap
    · rw [posNormReal_smulUnit]
    · nlinarith
  refine ⟨μ_a, by rw [show μ_a.1 = (D_pow : F) * μ₀.1 from rfl, hμ₀_val], hμ_a_ne, ?_, ?_⟩
  · intro u hu
    let ν := PosSupport.smulUnit ((u.1 * w.1) ^ 2) (sq_unit_totPos (u.1 * w.1)) μ_a
    change ∑ p ∈ posPairs M_aug ν, P_w.coeff p.1 * Dinv.coeff p.2 = 1
    rw [Finset.sum_eq_single (ν, PosSupport.zero M_aug)]
    · rw [hP_one u hu, hDinv_zero, mul_one]
    · intro p hp hne; by_contra hnz
      have hp2_ne : p.2 ≠ PosSupport.zero M_aug := fun h2 ↦ hne (Prod.ext (Subtype.ext (by
        have hadd := FormalQSeries.mem_posPairs.mp hp
        rw [h2] at hadd; simpa [PosSupport.zero] using hadd)) h2)
      have hc1 := hP_ge p.1 (left_ne_zero_of_mul hnz)
      have hc2 := rmAugNullDenomQSeries_inv_support P he hn hr_big ζ p.2 hp2_ne (right_ne_zero_of_mul hnz)
      have hadd := posNormReal_add_ge p.1 p.2
      rw [show PosSupport.add p.1 p.2 = ν from Subtype.ext (FormalQSeries.mem_posPairs.mp hp),
        show posNormReal ν = posNormReal μ_a from posNormReal_smulUnit _ _] at hadd
      linarith
    · intro hnot; exact absurd (FormalQSeries.mem_posPairs.mpr (add_zero ν.1)) hnot
  · intro ν hνc
    change ∑ p ∈ posPairs M_aug ν, P_w.coeff p.1 * Dinv.coeff p.2 ≠ 0 at hνc
    obtain ⟨p, hp, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hνc
    by_cases hp2 : p.2 = PosSupport.zero M_aug
    · have hp1_eq : p.1 = ν := Subtype.ext (by
        have hadd := FormalQSeries.mem_posPairs.mp hp; rw [hp2] at hadd; simpa [PosSupport.zero] using hadd)
      rw [← hp1_eq]; exact hP_supp p.1 (left_ne_zero_of_mul hnz)
    · right
      have hc1 := hP_ge p.1 (left_ne_zero_of_mul hnz)
      have hc2 := rmAugNullDenomQSeries_inv_support P he hn hr_big ζ p.2 hp2 (right_ne_zero_of_mul hnz)
      have hadd := posNormReal_add_ge p.1 p.2
      rw [show PosSupport.add p.1 p.2 = ν from Subtype.ext (FormalQSeries.mem_posPairs.mp hp)] at hadd
      have hgap4 := thetaPowerGap_le_four (F := F) c_U
      nlinarith

end RatioMinNorm

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
