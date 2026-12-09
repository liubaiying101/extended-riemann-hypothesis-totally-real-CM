module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKInfPolyDescent
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKModularBridge
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKPolyDescent
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Chart Integrality Helpers and `finiteChart` Membership (`g = 1`)

Proves:
1. `cycRoots_mem_rNToComplex_range`: `d`-th roots of unity (`d ∣ L`) lie in `C.rNToComplex.range`.
2. `pow_mem_integralAtCusps` and `zpow_inv_discriminant_order_and_coeff`.
3. `mfPow12DivDelta_mem_finiteChart`: integral `Γ₁(N)`-forms divided by `Δ^w` lie in `finiteChart`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup IsLocalRing Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ChartIntegralityBase

lemma coeff_ofPowerSeries_of_lt {R : Type*} [CommRing R] (P : PowerSeries R)
    {z : ℤ} (hz : z < 0) : (HahnSeries.ofPowerSeries ℤ R P).coeff z = 0 := by
  cases z with
  | ofNat n => exact absurd hz (Int.not_lt.mpr (Int.natCast_nonneg n))
  | negSucc s =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩; change (k : ℤ) = Int.negSucc s at hk; rw [Int.negSucc_eq] at hk; omega

lemma hahn_mul_coeff_add_of_vanish_lt {A B : LaurentSeries ℂ} {a b : ℤ}
    (hA : ∀ i < a, A.coeff i = 0) (hB : ∀ j < b, B.coeff j = 0) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun x hx hne ↦ ?_) fun h ↦ ?_
  · have hsum : x.1 + x.2 = a + b := (Finset.mem_antidiagonal.mp hx).2.2
    by_cases hx1 : x.1 < a
    · rw [hA x.1 hx1, zero_mul]
    · have hx2 : x.2 < b := by
        by_contra hx2; apply hne; ext <;> omega
      rw [hB x.2 hx2, mul_zero]
  · by_cases ha : A.coeff a = 0
    · rw [ha, zero_mul]
    · by_cases hb : B.coeff b = 0
      · rw [hb, mul_zero]
      · exact False.elim (h (Finset.mem_antidiagonal.mpr ⟨ha, hb, rfl⟩))

theorem cycRoots_mem_rNToComplex_range {p : ℕ} [Fact p.Prime] {m L : ℕ} [NeZero m] [NeZero L]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {hmL : m ∣ L} (C : CuspLocalLiftBridge B hmL)
    {d : ℕ} (hdL : d ∣ L) :
    ∀ ζ : ℂ, ζ ^ d = 1 → ζ ∈ C.rNToComplex.range := by
  intro ζ hζ
  obtain ⟨t, rfl⟩ := hdL
  have hζL : ζ ^ (d * t) = 1 := by rw [pow_mul, hζ, one_pow]
  obtain ⟨z, hz⟩ := (cyclotomicFieldComplexEquiv (d * t)).surjective
    ⟨ζ, Subfield.subset_closure hζL⟩
  have hz_eq : cyclotomicFieldToComplex (d * t) z = ζ := by
    simpa [coe_cyclotomicFieldComplexEquiv] using congrArg Subtype.val hz
  have hzL : z ^ (d * t) = 1 := (cyclotomicFieldToComplex (d * t)).injective (by
    rw [map_pow, map_one, hz_eq, hζL])
  let a : 𝓞 (CyclotomicField (d * t) ℚ) := ⟨z,
    ⟨Polynomial.X ^ (d * t) - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne (d * t)), by simp [hzL]⟩⟩
  refine ⟨algebraMap (𝓞 (CyclotomicField (d * t) ℚ)) C.RLocN a, ?_⟩
  rw [CuspLocalLiftBridge.rNToComplex, RingHom.comp_apply, CuspLocalLiftBridge.rNToKN,
    IsLocalization.lift_eq]
  exact hz_eq

theorem pow_mem_integralAtCusps {R : Subring ℂ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] [Γ.IsArithmetic] {w : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {f : _root_.ModularForm Γ (w : ℤ)} (hf : f ∈ integralAtCusps R Γ (w : ℤ)) :
    _root_.ModularForm.mcast (by push_cast; ring) (f.pow k) ∈
      integralAtCusps R Γ ((k * w : ℕ) : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1w : ((1 * w : ℕ) : ℤ) = (w : ℤ) := by simp
    have hm : _root_.ModularForm.mcast h1w (_root_.ModularForm.mcast (by push_cast; ring)
        (f.pow 1) : _root_.ModularForm Γ ((1 * w : ℕ) : ℤ)) = f := by
      ext τ
      rw [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mcast]
      change f τ ^ 1 = f τ
      exact pow_one _
    rw [← mcast_mem_integralAtCusps_iff h1w, hm]
    exact hf
  | succ k _ ih =>
    have hw1 : ((k * w : ℕ) : ℤ) + (w : ℤ) = (((k + 1) * w : ℕ) : ℤ) := by push_cast; ring
    have hmul : _root_.ModularForm.mcast (by push_cast; ring) (f.pow (k + 1)) =
        _root_.ModularForm.mcast hw1
          ((_root_.ModularForm.mcast (by push_cast; ring) (f.pow k)).mul f) := by
      ext τ
      rw [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mcast]
      change (f.pow (k + 1) : ℍ → ℂ) τ =
        ((_root_.ModularForm.mcast (show (k : ℕ) • (w : ℤ) = ((k * w : ℕ) : ℤ) by
          push_cast; ring) (f.pow k) : ℍ → ℂ) * (f : ℍ → ℂ)) τ
      rw [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow,
        _root_.ModularForm.coe_pow, Pi.pow_apply, Pi.pow_apply, pow_succ]
    rw [hmul, mcast_mem_integralAtCusps_iff hw1]
    exact mul_mem_integralAtCusps ih hf

theorem zpow_inv_discriminant_order_and_coeff (N : ℕ) [NeZero N] (w : ℕ) :
    ((qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (-(w : ℤ))).coeff
        (-((w * N : ℕ) : ℤ)) = 1 ∧
      ∀ k : ℤ, k < -((w * N : ℕ) : ℤ) →
        ((qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (-(w : ℤ))).coeff k = 0 := by
  let D : PowerSeries ℂ := qExpansion N _root_.ModularForm.discriminant
  let P : PowerSeries ℂ := PowerSeries.mk fun i ↦ D.coeff (i + N)
  have hP0 : P.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add]
    exact qExpansion_natCast_discriminant_coeff_self
  have hPu : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP0 ▸ isUnit_one)
  let Q : PowerSeries ℂ := (hPu.unit⁻¹ : (PowerSeries ℂ)ˣ).1
  have hPQ : P * Q = 1 := hPu.mul_val_inv
  have hQ0 : Q.constantCoeff = 1 := by
    have hc := congrArg PowerSeries.constantCoeff hPQ
    rw [map_mul, map_one, hP0, one_mul] at hc; exact hc
  have hD_eq : (D : LaurentSeries ℂ) = HahnSeries.single (N : ℤ) 1 * (P : LaurentSeries ℂ) := by
    ext n; cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_single_mul]
      by_cases hm : N ≤ m
      · rw [← Int.natCast_sub hm, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
          one_mul, Nat.sub_add_cancel hm]
      · rw [coeff_ofPowerSeries_of_lt P (by omega),
          qExpansion_natCast_discriminant_coeff_of_lt (by omega), mul_zero]
    | negSucc m =>
      rw [coeff_ofPowerSeries_of_lt D (by rw [Int.negSucc_eq]; omega), HahnSeries.coeff_single_mul,
        coeff_ofPowerSeries_of_lt P (by rw [Int.negSucc_eq]; omega), mul_zero]
  have hD_inv : (D : LaurentSeries ℂ)⁻¹ = HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ) := by
    have hs1 : (HahnSeries.single (N : ℤ) (1 : ℂ) : LaurentSeries ℂ) *
        HahnSeries.single (-(N : ℤ)) 1 = 1 := by
      ext k; rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      by_cases hk : k = 0 <;> simp [HahnSeries.coeff_one, hk]
    have hmul : (D : LaurentSeries ℂ) * (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ)) = 1 := by
      calc (D : LaurentSeries ℂ) * (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ))
          = (HahnSeries.single (N : ℤ) 1 * HahnSeries.single (-(N : ℤ)) 1) *
              ((P : LaurentSeries ℂ) * (Q : LaurentSeries ℂ)) := by rw [hD_eq, mul_mul_mul_comm]
        _ = 1 := by rw [hs1, ← map_mul, hPQ, map_one, mul_one]
    have hD_ne0 : (D : LaurentSeries ℂ) ≠ 0 := fun h0 ↦ by
      have hN1 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (N : ℤ)) h0
      rw [show (N : ℤ) = ((N : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        qExpansion_natCast_discriminant_coeff_self, HahnSeries.coeff_zero] at hN1
      exact one_ne_zero hN1
    calc (D : LaurentSeries ℂ)⁻¹
        = (D : LaurentSeries ℂ)⁻¹ * ((D : LaurentSeries ℂ) *
            (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ))) := by rw [hmul, mul_one]
      _ = HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hD_ne0, one_mul]
  have hD_zpow : (D : LaurentSeries ℂ) ^ (-(w : ℤ)) =
      HahnSeries.single (-((w * N : ℕ) : ℤ)) 1 * ((Q ^ w : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hD_inv, mul_pow, HahnSeries.single_pow, one_pow, ← map_pow]
    congr 2; push_cast; ring_nf
  have hQw0 : (Q ^ w).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hQ0, one_pow]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [hD_zpow, HahnSeries.coeff_single_mul, sub_self, one_mul,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, hQw0]
  · rw [hD_zpow, HahnSeries.coeff_single_mul, one_mul, coeff_ofPowerSeries_of_lt _ (by omega)]

lemma laurentQExpansion_action_mfPow12DivDelta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    {w : ℕ} (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (γ : SL(2, ℤ)) :
    laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionActionZMod N (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ))
          (mfPow12DivDelta hmN w f hf_q).1.1) =
      (UpperHalfPlane.qExpansion N (_root_.ModularForm.translate
          (_root_.ModularForm.mcast (show (12 : ℤ) * (w : ℤ) = ((12 * w : ℕ) : ℤ) by
            push_cast; ring) (f.pow 12)) (mapGL ℝ γ)) : LaurentSeries ℂ) *
        (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (-(w : ℤ)) := by
  rw [modularFunctionActionZMod_map, coe_mfPow12DivDelta]
  exact laurentQExpansion_mfWeight12DivDelta_slash w _ γ

lemma mfPow12DivDelta_coeff_mem {p : ℕ} [Fact p.Prime] {N m L : ℕ}
    [NeZero N] [NeZero m] [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} {B : RLocCyclotomicBridge p hm hcop E}
    (hmN : m ∣ N) {hmL : m ∣ L} (C : CuspLocalLiftBridge B hmL)
    {w : ℕ} (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf_int : f ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (γ : SL(2, ℤ)) (k : ℤ) :
    (laurentQExpansion (cuspDatumInftyGamma N)
      (unop (modularFunctionActionZMod N (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ))
        (mfPow12DivDelta hmN w f hf_q).1.1)).coeff k ∈ C.rNToComplex.range := by
  rw [laurentQExpansion_action_mfPow12DivDelta hmN f hf_q γ, HahnSeries.coeff_mul]
  refine C.rNToComplex.range.sum_mem fun y _ ↦ C.rNToComplex.range.mul_mem ?_
    (zpow_inv_discriminant_qExpansion_mem_subring N C.rNToComplex.range w y.2)
  cases y.1 with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff]
    exact (mem_integralAtCusps_iff_qExpansion_coeff_mem (N := N)
      (Subgroup.map_mono (Gamma_le_Gamma1 N))).mp
      (pow_mem_integralAtCusps (by omega : 1 ≤ 12) hf_int) γ n
  | negSucc n =>
    rw [coeff_ofPowerSeries_of_lt _ (by rw [Int.negSucc_eq]; omega)]
    exact C.rNToComplex.range.zero_mem

lemma mfPow12DivDelta_mem_coeffSubfield {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    ((mfPow12DivDelta hmN w f hf_q).1.1 : MeromorphicFunction _) ∈
      coeffSubfield (cuspDatumInftyGamma N) (Subfield.closure {z : ℂ | z ^ m = 1}) := by
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  let g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ) :=
    _root_.ModularForm.mcast (by push_cast; ring) (f.pow 12)
  have hqN : UpperHalfPlane.qExpansion N g = PowerSeries.expand N (NeZero.ne N) (qExpansion 1 g) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma1_map N))
  rw [coe_mfPow12DivDelta, mem_coeffSubfield]
  intro k
  have hexp := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff k)
    (laurentQExpansion_mfWeight12DivDelta_slash w g 1)
  have hid : unop (modularFunctionAction N 1) (mfWeight12DivDeltaFun w g).meromorphicFunction =
      (mfWeight12DivDeltaFun w g).meromorphicFunction := by simp
  have htr1 : (_root_.ModularForm.translate g (mapGL ℝ (1 : SL(2, ℤ))) : ℍ → ℂ) = g := by
    change ((g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ (1 : SL(2, ℤ))) = g
    rw [map_one, SlashAction.slash_one]
  rw [hid, htr1] at hexp
  rw [hexp, HahnSeries.coeff_mul]
  refine Km.sum_mem fun p _ ↦ Km.mul_mem ?_
    (zpow_inv_discriminant_qExpansion_mem_subring N Km.toSubring w p.2)
  cases p.1 with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      show (UpperHalfPlane.qExpansion N (g : ℍ → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion N g).coeff n from rfl, hqN, PowerSeries.coeff_expand]
    split_ifs
    · exact pow_qExpansion_mem_subfield 12 f hf_q (n / N)
    · exact Km.zero_mem
  | negSucc n =>
    rw [coeff_ofPowerSeries_of_lt _ (by rw [Int.negSucc_eq]; omega)]; exact Km.zero_mem

lemma laurentQExpansion_action_jInvPow {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (g : SL(2, ZMod N)) :
    let d : ℕ+ := ⟨N, NeZero.pos N⟩
    laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionActionZMod N g)
          ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1)) =
      LaurentSeries.expand ℂ d
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ w) := by
  intro d
  have hj_eq : (unop (modularFunctionActionZMod N g)
      ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1)) =
      (Subgroup.compactifiedQuotientComap
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        (ModularGroup.jMeromorphicFunction⁻¹) ^ w) := by
    have hj1 : unop (modularFunctionActionZMod N g) (jUnit hmN : LOneK N m hmN).1.1 =
        (jUnit hmN : LOneK N m hmN).1.1 := by
      obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
      rw [modularFunctionActionZMod_map]
      have hjc : (jUnit hmN : LOneK N m hmN).1.1 =
          Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
            ModularGroup.jMeromorphicFunction :=
        coe_modularFunctionFieldMapOfLevelOne_apply _
      rw [hjc]
      exact unop_modularFunctionAction_compactifiedQuotientComap γ ModularGroup.jMeromorphicFunction
    have hmul : (jUnit hmN : LOneK N m hmN).1.1 *
        unop (modularFunctionActionZMod N g) ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 = 1 := by
      rw [← hj1, ← map_mul]
      have h1 : (jUnit hmN : LOneK N m hmN) * ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 = 1 :=
        Units.mul_inv (jUnit hmN)
      rw [show (jUnit hmN : LOneK N m hmN).1.1 * ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 =
          ((jUnit hmN * ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 : LOneK N m hmN).1.1) from rfl, h1]
      exact map_one _
    have hinv : unop (modularFunctionActionZMod N g) ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 =
        Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (ModularGroup.jMeromorphicFunction⁻¹) := by
      have hjc : ((jLOneK hmN : LOneK N m hmN).1 : MeromorphicFunction _) =
          Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
            ModularGroup.jMeromorphicFunction :=
        coe_modularFunctionFieldMapOfLevelOne_apply _
      apply mul_left_cancel₀ (fun h ↦ jLOneK_ne_zero hmN (Subtype.ext (Subtype.ext h)))
      rw [show ((jLOneK hmN : LOneK N m hmN).1 : MeromorphicFunction _) *
          unop (modularFunctionActionZMod N g) ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 =
          (jUnit hmN : LOneK N m hmN).1.1 *
          unop (modularFunctionActionZMod N g) ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1 from rfl,
        hmul, hjc]
      rw [← map_mul, mul_inv_cancel₀ (by
        simpa using ModularGroup.aeval_jMeromorphicFunction_ne_zero Polynomial.X_ne_zero), map_one]
    rw [show ((((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 ^ w).1.1 : MeromorphicFunction _) =
        (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1.1) ^ w from rfl, map_pow, hinv]
  rw [hj_eq, map_pow]
  have hcomp := Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
    (D := cuspDatumInftyGamma N) (E := ModularGroup.cuspDatumInfty) (d := d)
    (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
    (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
    ModularGroup.jMeromorphicFunction
  rw [ModularGroup.laurentQExpansion_jMeromorphicFunction] at hcomp
  rw [map_inv₀, map_inv₀, hcomp, ← map_inv₀, ← map_pow]

theorem mfPow12DivDelta_mem_finiteChart {p : ℕ} [Fact p.Prime] {N m L : ℕ}
    [NeZero N] [NeZero m] [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)
    (hmN : m ∣ N) (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL)
    [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    {w : ℕ} (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf_int : f ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) :
    ∃ x₀ : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN),
      x₀.1 = mfPow12DivDelta hmN w f hf_q := by
  refine mem_finiteChart_of_qExpansion_mem_rN B hmN hmL C halg (mfPow12DivDelta hmN w f hf_q)
    (fun τ ↦ ?_) (mfPow12DivDelta_mem_coeffSubfield hmN w f hf_q) fun g k ↦ ?_
  · rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
    simp
  · obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
    exact mfPow12DivDelta_coeff_mem hmN C f hf_q hf_int γ k

end ChartIntegralityBase

end Lib.HilbertModularForms.Silliman.DegreeOne
