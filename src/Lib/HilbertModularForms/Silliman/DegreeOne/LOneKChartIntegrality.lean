module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKModularBridge
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKDVRValuation
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKInfPolyDescent
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Infinity-Chart Membership and Cusp Invertibility for Base Forms (`g = 1`)

Proves:
1. `mfPow12DivE4_mem_infinityChart`: integral `Γ₁(N)`-forms divided by `E₄^{3w}` lie in `infinityChart`.
2. `cuspEvalHom_mfPow12DivE4_isUnit`: if `(qExpansion 1 (F ∣[w] A)).coeff 0` is a rational integer
   not divisible by `p`, then `cuspEvalHom` sends `F^{12} / E₄^{3w}` to a unit of `B.RLoc`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup IsLocalRing Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ChartIntegralityInf

theorem mfPow12DivE4_mem_infinityChart {p : ℕ} [Fact p.Prime] {N m L : ℕ}
    [NeZero N] [NeZero m] [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)
    (hmN : m ∣ N) (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL)
    [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    {w : ℕ} (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf_int : f ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) :
    ∃ x₀ : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN),
      x₀.1 = mfPow12DivE4 hmN w f hf_q := by
  have hE4_eq : mfPow12DivE4 hmN w f hf_q =
      mfPow12DivDelta hmN w f hf_q * (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w) := by
    rw [mfPow12DivE4, div_eq_mul_inv, ← inv_pow]; rfl
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hmul_act (g : SL(2, ZMod N)) :
      unop (modularFunctionActionZMod N g) (mfPow12DivE4 hmN w f hf_q).1.1 =
        unop (modularFunctionActionZMod N g) (mfPow12DivDelta hmN w f hf_q).1.1 *
          unop (modularFunctionActionZMod N g)
            ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1) := by
    rw [hE4_eq]
    exact map_mul (unop (modularFunctionActionZMod N g))
      (mfPow12DivDelta hmN w f hf_q).1.1
      ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1)
  refine mem_infinityChart_of_qExpansion_mem_rN B hmN hmL C halg (mfPow12DivE4 hmN w f hf_q)
    (fun τ hτ ↦ ?_) ?_ (fun g k hk ↦ ?_) (fun g k ↦ ?_)
  · rw [hE4_eq]
    have h1 : ((mfPow12DivDelta hmN w f hf_q).1.1 : MeromorphicFunction _)
        (ofQuotient (Quotient.mk _ τ)) =
        (((f τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (-(w : ℤ))) : ℂ) : OnePoint ℂ) := by
      rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast]; rfl
    have hj : ((jUnit hmN : LOneK N m hmN).1.1 : MeromorphicFunction _)
        (ofQuotient (Quotient.mk _ τ)) = ((ModularForm.j τ : ℂ) : OnePoint ℂ) := by
      have hjc : (jUnit hmN : LOneK N m hmN).1.1 =
          Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
            ModularGroup.jMeromorphicFunction :=
        coe_modularFunctionFieldMapOfLevelOne_apply _
      rw [hjc]
      simp
    have hjinv : ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1 : MeromorphicFunction _)
        (ofQuotient (Quotient.mk _ τ)) = (((ModularForm.j τ)⁻¹ ^ w : ℂ) : OnePoint ℂ) := by
      have h_inv1 : (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 : MeromorphicFunction _) =
          ((jUnit hmN : LOneK N m hmN).1.1 : MeromorphicFunction _)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        have h1' : ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 * (jUnit hmN : LOneK N m hmN) = 1 :=
          Units.inv_mul (jUnit hmN)
        exact congrArg (fun x : LOneK N m hmN ↦ (x.1.1 : MeromorphicFunction _)) h1'
      change (((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 : MeromorphicFunction _) ^ w))
        (ofQuotient (Quotient.mk _ τ)) = _
      rw [h_inv1, MeromorphicFunction.pow_apply_of_eq_coe
        (MeromorphicFunction.inv_apply_of_eq_coe hj hτ) w]
    change (((mfPow12DivDelta hmN w f hf_q).1.1 : MeromorphicFunction _) *
        ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1 : MeromorphicFunction _))
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞
    rw [MeromorphicFunction.mul_apply_of_eq_coe h1 hjinv]; simp
  · rw [hE4_eq]
    refine Subfield.mul_mem _ (mfPow12DivDelta_mem_coeffSubfield hmN w f hf_q) ?_
    rw [mem_coeffSubfield]; intro k
    have hid := laurentQExpansion_action_jInvPow hmN w 1
    have h1_act : unop (modularFunctionActionZMod N (1 : SL(2, ZMod N)))
        ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1) =
        ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1) := by
      rw [map_one, unop_one]; rfl
    rw [h1_act] at hid
    change (laurentQExpansion (cuspDatumInftyGamma N)
        ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1)).coeff k ∈ _
    rw [hid]
    by_cases hdiv : (N : ℤ) ∣ k
    · obtain ⟨s, hs⟩ := hdiv
      rw [hs, show (N : ℤ) * s = (d : ℤ) * s from rfl]
      erw [LaurentSeries.coeff_expand_mul]
      obtain ⟨z, hz⟩ := (jInv_pow_coeff_info w).2.2 s
      rw [← hz]; exact (Subfield.closure {z : ℂ | z ^ m = 1}).intCast_mem z
    · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv]; exact Subfield.zero_mem _
  · rw [hmul_act g]
    obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
    rw [map_mul, laurentQExpansion_action_jInvPow hmN w, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := (Finset.mem_antidiagonal.mp hx).2.2
    by_cases hx2 : x.2 < ((w * N : ℕ) : ℤ)
    · have hx2_zero : (LaurentSeries.expand ℂ d
          ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ w)).coeff x.2 = 0 := by
        by_cases hdiv : (N : ℤ) ∣ x.2
        · obtain ⟨s, hs⟩ := hdiv
          rw [hs, show (N : ℤ) * s = (d : ℤ) * s from rfl]
          erw [LaurentSeries.coeff_expand_mul]
          exact (jInv_pow_coeff_info w).2.1 s (by
            have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
            push_cast at hx2; nlinarith)
        · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv
      rw [hx2_zero, mul_zero]
    · have hx1 : x.1 < -((w * N : ℕ) : ℤ) := by omega
      have hx1_zero : (laurentQExpansion (cuspDatumInftyGamma N)
          (unop (modularFunctionActionZMod N (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ))
            (mfPow12DivDelta hmN w f hf_q).1.1)).coeff x.1 = 0 := by
        rw [laurentQExpansion_action_mfPow12DivDelta hmN f hf_q γ, HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hysum : y.1 + y.2 = x.1 := (Finset.mem_antidiagonal.mp hy).2.2
        by_cases hy1 : y.1 < 0
        · rw [coeff_ofPowerSeries_of_lt _ hy1, zero_mul]
        · rw [(zpow_inv_discriminant_order_and_coeff N w).2 y.2 (by omega), mul_zero]
      rw [hx1_zero, zero_mul]
  · rw [hmul_act g]
    obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
    rw [map_mul, laurentQExpansion_action_jInvPow hmN w, HahnSeries.coeff_mul]
    refine SetLike.mem_coe.mp (C.rNToComplex.range.sum_mem fun x _ ↦
      C.rNToComplex.range.mul_mem ?_ ?_)
    · exact mfPow12DivDelta_coeff_mem hmN C f hf_q hf_int γ x.1
    · by_cases hdiv : (N : ℤ) ∣ x.2
      · obtain ⟨s, hs⟩ := hdiv
        rw [hs, show (N : ℤ) * s = (d : ℤ) * s from rfl]
        erw [LaurentSeries.coeff_expand_mul]
        obtain ⟨z, hz⟩ := (jInv_pow_coeff_info w).2.2 s
        exact ⟨(z : C.RLocN), by rw [← hz, map_intCast]⟩
      · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv]; exact C.rNToComplex.range.zero_mem

theorem cuspEvalHom_mfPow12DivE4_isUnit {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA : (pe : ℤ) ∣ A 1 0)
    {w : ℕ} (FA : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ))
    (FA_tr : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma (pe * m)) (w : ℤ))
    (hFA_q : ∀ n : ℕ, (qExpansion 1 FA).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hFA_sl : (FA_tr : ℍ → ℂ) = ((FA : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A))
    {z0 : ℤ} (hz0_ndvd : ¬ (p : ℤ) ∣ z0) (hz0 : (qExpansion (pe * m) FA_tr).coeff 0 = (z0 : ℂ))
    (x₀ : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)))
    (hx₀ : x₀.1 = mfPow12DivE4 (dvd_mul_left m pe) w FA hFA_q) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    IsUnit (cuspEvalHom C hcop_pe A hA x₀) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hE4_eq : mfPow12DivE4 hmN w FA hFA_q =
      mfPow12DivDelta hmN w FA hFA_q * (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w) := by
    rw [mfPow12DivE4, div_eq_mul_inv, ← inv_pow]; rfl
  let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  have heval_C : cyclotomicFieldToComplex m (B.toCyclotomicField (cuspEvalHom C hcop_pe A hA x₀)) =
      (z0 ^ 12 : ℂ) := by
    rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
      ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
    change C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff
        (cuspPowerSeriesHom C hcop_pe A hA x₀))) = (z0 ^ 12 : ℂ)
    rw [← PowerSeries.constantCoeff_map]
    have hcoeff0 : C.rNToComplex ((cuspPowerSeriesHom C hcop_pe A hA x₀).map C.rLocToRN).constantCoeff =
        (laurentSeriesOfRN C ((cuspPowerSeriesHom C hcop_pe A hA x₀).map C.rLocToRN)).coeff 0 := by
      rw [laurentSeriesOfRN, RingHom.comp_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hspec : laurentSeriesOfRN C ((cuspPowerSeriesHom C hcop_pe A hA x₀).map C.rLocToRN) =
        (cuspLOneKFracHom C A x₀.1).1 :=
      (exists_cuspPowerSeries_aux C hcop_pe A hA rfl x₀).choose_spec
    rw [hcoeff0, hspec]
    have hc0 : (cuspLOneKFracHom C A x₀.1).1 =
        laurentQExpansion (cuspDatumInftyGamma N) (unop (modularFunctionActionZMod N gA) x₀.1.1) := by
      change laurentQExpansion (cuspDatumInftyGamma N)
          (((unop (modularFunctionFieldActionZMod N gA) x₀.1.1 : modularFunctionField N) :
            MeromorphicFunction _)) = _
      rw [coe_unop_modularFunctionFieldActionZMod_apply]
    rw [hc0, hx₀, hE4_eq]
    have hmul_act : unop (modularFunctionActionZMod N gA)
        ((mfPow12DivDelta hmN w FA hFA_q * (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w)).1.1) =
        unop (modularFunctionActionZMod N gA) (mfPow12DivDelta hmN w FA hFA_q).1.1 *
          unop (modularFunctionActionZMod N gA)
            ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1) :=
      map_mul (unop (modularFunctionActionZMod N gA)) _ _
    rw [hmul_act, map_mul, laurentQExpansion_action_mfPow12DivDelta hmN FA hFA_q A,
      laurentQExpansion_action_jInvPow hmN w]
    let d : ℕ+ := ⟨N, NeZero.pos N⟩
    let g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ) :=
      _root_.ModularForm.mcast (show (12 : ℕ) • (w : ℤ) = ((12 * w : ℕ) : ℤ) by
        rw [nsmul_eq_mul]; push_cast; rfl) (FA.pow 12)
    have htr_eq : ((_root_.ModularForm.translate g (mapGL ℝ A) :
        _root_.ModularForm _ _) : ℍ → ℂ) = (FA_tr : ℍ → ℂ) ^ 12 := by
      change ((g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ A) = (FA_tr : ℍ → ℂ) ^ 12
      have hg_coe : (g : ℍ → ℂ) = (FA : ℍ → ℂ) ^ 12 := by
        ext τ; change (_root_.ModularForm.mcast _ (FA.pow 12)) τ = ((FA : ℍ → ℂ) ^ 12) τ
        rw [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow]
      rw [hg_coe]
      have hpow_sl : ∀ (k : ℕ) (f : ℍ → ℂ),
          (f ^ k) ∣[((k * w : ℕ) : ℤ)] mapGL ℝ A = (f ∣[(w : ℤ)] mapGL ℝ A) ^ k := fun k f ↦ by
        induction k with
        | zero =>
          rw [pow_zero, Nat.zero_mul, Nat.cast_zero]; ext τ; simp [_root_.ModularForm.slash_apply]
        | succ k ih =>
          have hw : ((k * w : ℕ) : ℤ) + (w : ℤ) = (((k + 1) * w : ℕ) : ℤ) := by push_cast; ring
          have hm := _root_.ModularForm.mul_slash ((k * w : ℕ) : ℤ) (w : ℤ) (mapGL ℝ A) (f ^ k) f
          have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ)| = 1 := by
            have h : (Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ) = 1 :=
              Matrix.SpecialLinearGroup.det_coe _
            rw [h, abs_one]
          rw [hw, hdet, one_smul] at hm
          rw [pow_succ, pow_succ, hm, ih]
      rw [hpow_sl 12 (FA : ℍ → ℂ), ← hFA_sl]
    have hqN_tr : UpperHalfPlane.qExpansion N (_root_.ModularForm.translate g (mapGL ℝ A) : ℍ → ℂ) =
        UpperHalfPlane.qExpansion N (FA_tr.pow 12 : ℍ → ℂ) := by
      rw [htr_eq, ← _root_.ModularForm.coe_pow FA_tr 12]
    have hq_coeff0 : (UpperHalfPlane.qExpansion N (_root_.ModularForm.translate g (mapGL ℝ A) :
        ℍ → ℂ) : LaurentSeries ℂ).coeff 0 = (z0 : ℂ) ^ 12 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, hqN_tr]
      have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
        simpa only [map_one, inv_one, one_smul] using
          natCast_mem_strictPeriods_conjAct_of_Gamma_le
            (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
      have hq12 : qExpansion N (FA_tr.pow 12 : ℍ → ℂ) = qExpansion N FA_tr ^ 12 := by
        simpa using _root_.ModularForm.qExpansion_pow (Nat.cast_pos.mpr (NeZero.pos N)) hN_per
          FA_tr 12
      rw [hq12, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact congrArg (· ^ 12) (by convert hz0 using 2; dsimp only [N]; push_cast; rfl)
    rw [show (0 : ℤ) = -((w * N : ℕ) : ℤ) + ((w * N : ℕ) : ℤ) by ring]
    rw [hahn_mul_coeff_add_of_vanish_lt
      (a := -((w * N : ℕ) : ℤ)) (b := ((w * N : ℕ) : ℤ))
      (fun i hi ↦ by
        rw [HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hysum : y.1 + y.2 = i := (Finset.mem_antidiagonal.mp hy).2.2
        by_cases hy1 : y.1 < 0
        · rw [coeff_ofPowerSeries_of_lt _ hy1, zero_mul]
        · rw [(zpow_inv_discriminant_order_and_coeff N w).2 y.2 (by omega), mul_zero])
      (fun j hj ↦ by
        by_cases hdiv : (N : ℤ) ∣ j
        · obtain ⟨s, hs⟩ := hdiv
          rw [hs, show (N : ℤ) * s = (d : ℤ) * s from rfl]
          erw [LaurentSeries.coeff_expand_mul]
          exact (jInv_pow_coeff_info w).2.1 s (by
            have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N); push_cast at hj; nlinarith)
        · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv)]
    have hL1 : ((UpperHalfPlane.qExpansion N (_root_.ModularForm.translate g (mapGL ℝ A)) :
          LaurentSeries ℂ) *
        (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (-(w : ℤ))).coeff
          (-((w * N : ℕ) : ℤ)) = (z0 : ℂ) ^ 12 := by
      rw [show -((w * N : ℕ) : ℤ) = 0 + -((w * N : ℕ) : ℤ) from (zero_add _).symm,
        hahn_mul_coeff_add_of_vanish_lt
          (fun i hi ↦ coeff_ofPowerSeries_of_lt _ hi)
          (zpow_inv_discriminant_order_and_coeff N w).2,
        hq_coeff0, (zpow_inv_discriminant_order_and_coeff N w).1, mul_one]
    have hL2 : (LaurentSeries.expand ℂ d
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ w)).coeff ((w * N : ℕ) : ℤ) = 1 := by
      rw [show ((w * N : ℕ) : ℤ) = (d : ℤ) * (w : ℤ) by dsimp [d]; ring,
        LaurentSeries.coeff_expand_mul]
      exact (jInv_pow_coeff_info w).1
    have hL2' : (LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ w)).coeff ((w * N : ℕ) : ℤ) = 1 :=
      hL2
    rw [hL1, hL2', mul_one]
  have hrloc_eq : cuspEvalHom C hcop_pe A hA x₀ = ((z0 ^ 12 : ℤ) : B.RLoc) := by
    apply B.toCyclotomicField_injective; apply (cyclotomicFieldToComplex m).injective
    rw [heval_C]; simp
  rw [hrloc_eq]
  have hp_mem_max : (p : B.RLoc) ∈ maximalIdeal B.RLoc := by
    have h0 := (IsLocalization.AtPrime.to_map_mem_maximal_iff B.RLoc B.𝔭 (p : CycAway m m)).mpr
      B.hp_mem
    simpa only [map_natCast] using h0
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨a, b, hab⟩ := hp_int.coprime_iff_not_dvd.mpr
    (show ¬ (p : ℤ) ∣ z0 ^ 12 from fun hd ↦ hz0_ndvd (hp_int.dvd_of_dvd_pow hd))
  by_contra hnu
  have h1_mem : (1 : B.RLoc) ∈ maximalIdeal B.RLoc := by
    have h1eq : (1 : B.RLoc) = ((b : ℤ) : B.RLoc) * ((z0 ^ 12 : ℤ) : B.RLoc) +
        ((a : ℤ) : B.RLoc) * (p : B.RLoc) := by
      have : (1 : ℤ) = b * z0 ^ 12 + a * (p : ℤ) := by linarith
      exact_mod_cast this
    rw [h1eq]
    exact (maximalIdeal B.RLoc).add_mem
      ((maximalIdeal B.RLoc).mul_mem_left _ ((mem_maximalIdeal _).mpr hnu))
      ((maximalIdeal B.RLoc).mul_mem_left _ hp_mem_max)
  exact (maximalIdeal.isMaximal B.RLoc).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)

end ChartIntegralityInf

end Lib.HilbertModularForms.Silliman.DegreeOne
