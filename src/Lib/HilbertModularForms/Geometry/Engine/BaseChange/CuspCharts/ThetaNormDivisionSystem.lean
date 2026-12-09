module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaHigherLevelParams
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullShiftBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullRatioMinNorm
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullUnitAction
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.TypeStar

/-!
# Higher-Level Theta-Null `NormDivisionSystem` (`M2b`)

Given `par : ThetaHigherLevelParams P he hn hr hr3 i p` and any `CommRing R` with `ζ_big : Rˣ`:
1. `thetaHigherLevelSum par R ζ_big j`: finite orbit sum
   `y_j := ∑_{q : V_0' / V_{a_j}} rmAugNullRatioQSeries (Sum.inl (shiftLevelIndex q.out)) ζ_big`
   lying in `FormalRingQ0Lat par.L_big par.M_hi_big _ (sqCongUnitSubgroup par.C_odd) _ _ R`.
2. `thetaNormDivisionSystem par R ζ_big`: proves `{y_j}` is a `NormDivisionSystem` (uniformly at
   EVERY prime `p`, including `p = 2` and `p ∣ d_F`).
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section HigherLevelNormDiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical `Fintype` instance on the finite coset space `congUnitSubgroup C_odd ⧸ shiftUnitStab`. -/
@[instance_reducible] def shiftQuotFintype
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]
    (par : ThetaHigherLevelParams P he hn hr hr3 i p) (j : Fin par.K) :
    Fintype (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
  have hNa0 : Algebra.norm ℤ (par.a j) ≠ 0 := by
    intro h0; have h1 := par.ha_cop j
    rw [h0, Int.natAbs_zero, Nat.coprime_zero_left] at h1
    have hp2 := (Fact.out : p.Prime).two_le; have hM1 := par.hM₁_odd.pos; nlinarith
  let _ : (shiftUnitStab (F := F) par.C_odd par.M₁ (par.a j)).FiniteIndex :=
    shiftUnitStab_finiteIndex par.hM₁_odd.pos.ne' (par.a j) hNa0
  let _ : Finite (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
    Subgroup.finite_quotient_of_finiteIndex
  Fintype.ofFinite _

theorem coeff_finset_sum_qseries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (g : ι → FormalQSeries F M R) (x : PosSupport M) :
    (∑ k ∈ s, g k).coeff x = ∑ k ∈ s, (g k).coeff x := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Orbit-sum element `y_j` in `FormalRingQ0Lat par.L_big par.M_hi_big _ (sqCongUnitSubgroup par.C_odd) _ _ R`. -/
def thetaHigherLevelSum
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]
    (par : ThetaHigherLevelParams P he hn hr hr3 i p)
    (R : Type*) [CommRing R] (ζ_big : Rˣ) (j : Fin par.K) :
    FormalRingQ0Lat par.L_big par.M_hi_big le_rfl (sqCongUnitSubgroup (F := F) par.C_odd)
      (sqCongUnitSubgroup_le_totPos par.C_odd) par.stab_L_big R :=
  let _ : Fintype (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
    shiftQuotFintype par j
  let hM₁_ge : 3 ≤ par.M₁ := by
    have : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_two_pow; have := par.hM₁_big; omega
  let hle : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big :=
    le_sup_left
  let raw : FormalQSeries F (rmAugQLattice P he hn par.hr_big_odd) R :=
    ∑ q : congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j),
      rmAugNullRatioQSeries P he hn par.hr_big_odd
        (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd (par.a j) (par.ha_tot j)
          (par.hdiv j) (Quotient.out q).1)) ζ_big
  ⟨⟨formalQSeriesOfLe hle R raw, fun ⟨u, hu⟩ ↦ by
    obtain ⟨v, hv_raw, rfl⟩ := hu
    have hv : v ∈ congUnitSubgroup par.C_odd := hv_raw
    have hraw_inv : FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v) raw = raw := by
      dsimp only [raw]; rw [map_sum]
      refine Finset.sum_bij (fun q _ ↦ QuotientGroup.mk (⟨v, hv⟩ : congUnitSubgroup par.C_odd) * q)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun q _ ↦ ⟨(QuotientGroup.mk (⟨v, hv⟩ : congUnitSubgroup par.C_odd))⁻¹ * q,
          Finset.mem_univ _, mul_inv_cancel_left _ _⟩) fun q _ ↦ ?_
      rw [smulUnit_sq_rmAugNullRatioQSeries_shiftLevelIndex P he hn par.hr_big_odd hM₁_ge
        (par.a j) (par.ha_tot j) (par.hdiv j) ζ_big v (Quotient.out q).1]
      let q' := QuotientGroup.mk (⟨v, hv⟩ : congUnitSubgroup par.C_odd) * q
      have hrel : (Quotient.out q')⁻¹ * (⟨v, hv⟩ * Quotient.out q) ∈
          shiftUnitStab (F := F) par.C_odd par.M₁ (par.a j) :=
        QuotientGroup.eq.mp (by
          rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq'])
      have hmul : v * (Quotient.out q).1 =
          (Quotient.out q').1 * ((Quotient.out q')⁻¹ * (⟨v, hv⟩ * Quotient.out q)).1 := by
        have h1 : (⟨v, hv⟩ : congUnitSubgroup par.C_odd) * Quotient.out q =
            Quotient.out q' * ((Quotient.out q')⁻¹ * (⟨v, hv⟩ * Quotient.out q)) := by group
        exact congrArg Subtype.val h1
      rw [hmul]
      exact rmAugNullRatioQSeries_shiftLevelIndex_of_stab P he hn par.hr_big_odd hM₁_ge
        (par.a j) (par.ha_tot j) (par.hdiv j) ζ_big (Quotient.out q').1 hrel
    have hsmul_le : FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v) (formalQSeriesOfLe hle R raw) =
        formalQSeriesOfLe hle R (FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v) raw) := by
      ext ν
      dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have hiff : (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν).1 ∈
          (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ↔
          ν.1 ∈ (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) := by
        constructor
        · intro h
          have h' := Submodule.smul_mem (rmAugQLattice P he hn par.hr_big_odd : Submodule (𝓞 F) F)
            ((v ^ 2 : (𝓞 F)ˣ) : 𝓞 F) h
          change ((v ^ 2 : (𝓞 F)ˣ) : F) * ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) * ν.1) ∈ _ at h'
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, map_one, one_mul] at h'; exact h'
        · intro h
          exact Submodule.smul_mem (rmAugQLattice P he hn par.hr_big_odd : Submodule (𝓞 F) F)
            (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) h
      change (if h : (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν).1 ∈
          (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) then
          raw.coeff _ else 0) = if h : _ then raw.coeff _ else 0
      by_cases hν : ν.1 ∈ (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F)
      · rw [dite_eq_left (hiff.mpr hν), dite_eq_left hν]; rfl
      · rw [dite_eq_right (fun h ↦ hν (hiff.mp h)), dite_eq_right hν]
    exact hsmul_le.trans (congrArg (formalQSeriesOfLe hle R) hraw_inv)⟩,
    fun ν hν ↦ absurd ν.2.1 hν⟩

/-- **Higher-Level Theta-Null `NormDivisionSystem` (`M2b`):** -/
def thetaNormDivisionSystem
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]
    (par : ThetaHigherLevelParams P he hn hr hr3 i p)
    (R : Type*) [CommRing R] (ζ_big : Rˣ) :
    NormDivisionSystem par.L_big par.M_hi_big le_rfl (sqCongUnitSubgroup (F := F) par.C_odd)
      (sqCongUnitSubgroup_le_totPos par.C_odd) par.stab_L_big R par.K := by
  let hle : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big :=
    le_sup_left
  have hmin (j : Fin par.K) :=
    rmAugNullRatioQSeries_shiftLevelIndex_minNorm P he hn par.hr_big_odd par.hC_odd par.hC3
      par.hM₁_odd par.hCM par.hM₁_big par.hcU_pos par.hcU (par.a j) (par.ha_tot j) (par.hdiv j)
      (1 : congUnitSubgroup par.C_odd) ζ_big
  let μ_aug (j : Fin par.K) : PosSupport (rmAugQLattice P he hn par.hr_big_odd) := (hmin j).choose
  let μ (j : Fin par.K) : PosSupport par.M_hi_big :=
    ⟨(μ_aug j).1, hle (μ_aug j).2.1, (μ_aug j).2.2⟩
  have hμ_val (j : Fin par.K) : (μ j).1 = ((4 * 2 ^ Module.finrank ℚ F : ℕ) : F) *
      (((n : F) / 2) * e * (shiftElem par.M₁ (par.a j)) ^ 2) := (hmin j).choose_spec.1
  have hμ_ne (j : Fin par.K) : μ j ≠ PosSupport.zero par.M_hi_big := fun h0 ↦
    (hmin j).choose_spec.2.1 (Subtype.ext (show (μ_aug j).1 = 0 from congrArg Subtype.val h0))
  refine
    { y := thetaHigherLevelSum par R ζ_big
      μ := μ
      r_gap := thetaPowerGap (F := F) par.c_U
      hr_gap := one_lt_thetaPowerGap par.hcU_pos
      hμ_ne := hμ_ne
      hμ_L := fun j ↦ (μ j).2.1
      hy_unit := fun j ↦ ?_
      hy_support := fun j ν hνc ↦ ?_
      ε := par.ε
      t₀ := par.t₀
      hε_pos := par.hε_pos
      hε_lt := par.hε_lt
      ht₀_pos := par.ht₀_pos
      ht₀_half := par.ht₀_half
      hdom := fun j ν hν ↦ par.hdom par.M_hi_big (μ j) (hμ_ne j) ν hν
      hcover := fun ν hν ↦ ?_ }
  · have hcoeff1 : (thetaHigherLevelSum par R ζ_big j).1.1.coeff (μ j) = 1 := by
      let _ : Fintype (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
        shiftQuotFintype par j
      dsimp only [thetaHigherLevelSum, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      rw [dite_eq_left (μ_aug j).2.1]
      have hsub_eq : (⟨(μ j).1, (μ_aug j).2.1, (μ j).2.2⟩ :
          PosSupport (rmAugQLattice P he hn par.hr_big_odd)) = μ_aug j := Subtype.ext rfl
      rw [hsub_eq, coeff_finset_sum_qseries]
      let q₁ : congUnitSubgroup par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j) := 1
      rw [Finset.sum_eq_single q₁]
      · have h1_stab : Quotient.out q₁ ∈ shiftUnitStab par.C_odd par.M₁ (par.a j) :=
          (QuotientGroup.eq_one_iff _).mp (Quotient.out_eq q₁)
        have hm := rmAugNullRatioQSeries_shiftLevelIndex_minNorm P he hn par.hr_big_odd par.hC_odd
          par.hC3 par.hM₁_odd par.hCM par.hM₁_big par.hcU_pos par.hcU (par.a j) (par.ha_tot j)
          (par.hdiv j) (Quotient.out q₁) ζ_big
        have hμ_eq : hm.choose = μ_aug j := Subtype.ext (hm.choose_spec.1.trans (hmin j).choose_spec.1.symm)
        have h1 := hm.choose_spec.2.2.1 (Quotient.out q₁)⁻¹ (inv_mem h1_stab)
        rw [hμ_eq] at h1
        simpa [PosSupport.smulUnit, mul_inv_cancel, inv_mul_cancel] using h1
      · intro q _ hq1; by_contra hnz
        have hm := rmAugNullRatioQSeries_shiftLevelIndex_minNorm P he hn par.hr_big_odd par.hC_odd
          par.hC3 par.hM₁_odd par.hCM par.hM₁_big par.hcU_pos par.hcU (par.a j) (par.ha_tot j)
          (par.hdiv j) (Quotient.out q) ζ_big
        have hμ_eq : hm.choose = μ_aug j := Subtype.ext (hm.choose_spec.1.trans (hmin j).choose_spec.1.symm)
        rcases hm.choose_spec.2.2.2 (μ_aug j) hnz with ⟨u, hu, hu_eq⟩ | hgap
        · rw [hμ_eq] at hu_eq
          have hsq1 : (u.1 * (Quotient.out q).1) ^ 2 = 1 :=
            (smulUnit_eq_self_iff_eq_one _ (hmin j).choose_spec.2.1).mp hu_eq
          have heq1 : u.1 * (Quotient.out q).1 = 1 :=
            congUnitSubgroup_sq_inj par.hC_odd par.hC3 (mul_mem u.2 (Quotient.out q).2) (one_mem _)
              (by simpa using hsq1)
          have hq_mem : Quotient.out q ∈ shiftUnitStab par.C_odd par.M₁ (par.a j) := by
            have : Quotient.out q = u⁻¹ := Subtype.ext (eq_inv_of_mul_eq_one_right heq1)
            rw [this]; exact inv_mem hu
          exact hq1 ((Quotient.out_eq q).symm.trans ((QuotientGroup.eq_one_iff _).mpr hq_mem))
        · rw [hμ_eq] at hgap
          have hpos := posNormReal_pos (hmin j).choose_spec.2.1
          have hgt1 := one_lt_thetaPowerGap (F := F) par.hcU_pos
          nlinarith
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hcoeff1]; exact isUnit_one
  · dsimp only [thetaHigherLevelSum, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk] at hνc
    by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmem] at hνc
      let _ : Fintype (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
        shiftQuotFintype par j
      let ν_aug : PosSupport (rmAugQLattice P he hn par.hr_big_odd) := ⟨ν.1, hmem, ν.2.2⟩
      change (∑ q : congUnitSubgroup par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j),
        rmAugNullRatioQSeries P he hn par.hr_big_odd
          (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd (par.a j) (par.ha_tot j)
            (par.hdiv j) (Quotient.out q).1)) ζ_big).coeff ν_aug ≠ 0 at hνc
      rw [coeff_finset_sum_qseries] at hνc
      obtain ⟨q, -, hq_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hνc
      have hm := rmAugNullRatioQSeries_shiftLevelIndex_minNorm P he hn par.hr_big_odd par.hC_odd
        par.hC3 par.hM₁_odd par.hCM par.hM₁_big par.hcU_pos par.hcU (par.a j) (par.ha_tot j)
        (par.hdiv j) (Quotient.out q) ζ_big
      have hμ_eq : hm.choose = μ_aug j := Subtype.ext (hm.choose_spec.1.trans (hmin j).choose_spec.1.symm)
      rcases hm.choose_spec.2.2.2 ν_aug hq_nz with ⟨u, -, hu_eq⟩ | hgap
      · left; rw [hμ_eq] at hu_eq
        refine ⟨⟨(u.1 * (Quotient.out q).1) ^ 2, ⟨u.1 * (Quotient.out q).1,
          mul_mem u.2 (Quotient.out q).2, rfl⟩⟩,
          Subtype.ext (show (((u.1 * (Quotient.out q).1) ^ 2 : (𝓞 F)ˣ) : F) * (μ j).1 = ν.1 from
            congrArg Subtype.val hu_eq)⟩
      · right; rw [hμ_eq] at hgap; exact hgap
    · rw [dite_eq_right hmem] at hνc; exact absurd rfl hνc
  · have hν_tot : NumberField.IsTotallyPositive ν.1 :=
      (ν.2.2).resolve_left fun h0 ↦ hν (Subtype.ext h0)
    obtain ⟨j, u, hray⟩ := par.ha_cov ν.1 hν_tot
    refine ⟨j, u, ?_⟩
    have hNa_pos : 0 < Algebra.norm ℤ (par.a j) := by
      have hprod : (Algebra.norm ℤ (par.a j) : ℝ) = ∏ v : InfinitePlace F, realEmb v (par.a j : F) := by
        rw [prod_realEmb_eq_norm_real (par.a j : F), ← Algebra.coe_norm_int (par.a j)]; simp
      have hgt : (0 : ℝ) < (Algebra.norm ℤ (par.a j) : ℝ) :=
        hprod ▸ Finset.prod_pos fun v _ ↦ NumberField.isTotallyPositive_iff.mp (par.ha_tot j) v
          (IsTotallyReal.isReal v)
      exact_mod_cast hgt
    let c : ℚ := ((4 * 2 ^ Module.finrank ℚ F : ℕ) : ℚ) * ((n : ℚ) / 2) /
      (((par.M₁ : ℚ) * (Algebra.norm ℤ (par.a j) : ℚ)) ^ 2)
    have hc_pos : 0 < c := by
      have hM₁q : (0 : ℚ) < (par.M₁ : ℚ) := Nat.cast_pos.mpr par.hM₁_odd.pos
      have hNaq : (0 : ℚ) < (Algebra.norm ℤ (par.a j) : ℚ) := Int.cast_pos.mpr hNa_pos
      have hnq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn.pos
      dsimp only [c]; positivity
    have hμ_scale : (μ j).1 = (c : F) * (e * ((par.a j : 𝓞 F) : F) ^ 2) := by
      rw [hμ_val j]; dsimp only [c, shiftElem]; push_cast; ring
    have hea_tot : NumberField.IsTotallyPositive (e * ((par.a j : 𝓞 F) : F) ^ 2) :=
      he.2.1.mul (by rw [sq]; exact (par.ha_tot j).mul (par.ha_tot j))
    have huν_tot : NumberField.IsTotallyPositive ((((u.1 : 𝓞 F) : F)) * ν.1) :=
      (NumberField.mem_totallyPositiveIntegerUnits.mp (sqCongUnitSubgroup_le_totPos par.C_odd u.2)).mul hν_tot
    have hray' := rayApprox_pos_rat_mul hc_pos hray hea_tot huν_tot
    simpa only [← hμ_scale, RayApprox, posNormReal, PosSupport.smulUnit] using hray'

end HigherLevelNormDiv

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
