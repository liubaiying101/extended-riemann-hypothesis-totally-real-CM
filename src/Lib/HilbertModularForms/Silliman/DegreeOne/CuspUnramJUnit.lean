module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramQExp
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# `jUnit`, `Frac(R_N⟦q_N⟧)`, and `jInvPS` at Infinity (`g = 1`)

Constructs `jLOneK_ne_zero`, `jUnit`, `rLocToLOneK`, `IsFractionRing (PowerSeries C.RLocN)
(fracRNPowerSeries C)`, `UniqueFactorizationMonoid (PowerSeries C.RLocN)`, and
`jInvPS : PowerSeries C.RLocN` representing `(jUnit)⁻¹` at `∞`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section JUnitAndFracRN

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m} {B : RLocCyclotomicBridge p hm hcop E}

theorem jLOneK_ne_zero {N : ℕ} [NeZero N] (hmN : m ∣ N) : jLOneK hmN ≠ 0 := by
  have h : jLOneK hmN = polyCycToLOneK hmN Polynomial.X := by simp [polyCycToLOneK]
  rw [h]
  intro h0
  exact Polynomial.X_ne_zero (polyCycToLOneK_injective hmN (h0.trans (map_zero _).symm))

/-- The modular `j`-invariant as a unit of `LOneK N m hmN`. -/
def jUnit {N : ℕ} [NeZero N] (hmN : m ∣ N) : (LOneK N m hmN)ˣ :=
  Units.mk0 (jLOneK hmN) (jLOneK_ne_zero hmN)

/-- Canonical ring homomorphism `B.RLoc →+* LOneK N m hmN`. -/
def rLocToLOneK (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    B.RLoc →+* LOneK N m hmN :=
  (cycFieldToLOneK hmN).comp B.toCyclotomicField

@[simp]
theorem rLocToLOneK_apply {N : ℕ} [NeZero N] (hmN : m ∣ N) (r : B.RLoc) :
    rLocToLOneK B hmN r = cycFieldToLOneK hmN (B.toCyclotomicField r) := rfl

theorem rLocToLOneK_injective {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    Function.Injective (rLocToLOneK B hmN) :=
  (cycFieldToLOneK hmN).injective.comp B.toCyclotomicField_injective

instance isFractionRing_powerSeries_rLocN {N : ℕ} [NeZero N] {hmN : m ∣ N}
    (C : CuspLocalLiftBridge B hmN) :
    @IsFractionRing (PowerSeries C.RLocN) _ (fracRNPowerSeries C) _
      ((laurentSeriesOfRN C).codRestrict (fracRNPowerSeries C).toSubring
        fun P ↦ Subfield.subset_closure ⟨P, rfl⟩).toAlgebra := by
  let f : PowerSeries C.RLocN →+* fracRNPowerSeries C :=
    (laurentSeriesOfRN C).codRestrict (fracRNPowerSeries C).toSubring
      fun P ↦ Subfield.subset_closure ⟨P, rfl⟩
  let _ : Algebra (PowerSeries C.RLocN) (fracRNPowerSeries C) := f.toAlgebra
  have hf_inj : Function.Injective f := fun a b h ↦
    laurentSeriesOfRN_injective C (congrArg Subtype.val h)
  refine ⟨fun y ↦ ?_, fun z ↦ ?_, fun hxy ↦ ?_⟩
  · exact IsUnit.mk0 _ fun h0 ↦
      (nonZeroDivisors.ne_zero y.2) (hf_inj (h0.trans (map_zero f).symm))
  · let S : Subfield (fracRNPowerSeries C) :=
      { carrier := {z | ∃ a : PowerSeries C.RLocN, ∃ b : (PowerSeries C.RLocN)⁰,
          z * f b.1 = f a}
        zero_mem' := ⟨0, 1, by simp⟩
        one_mem' := ⟨1, 1, by simp⟩
        add_mem' := by
          rintro x y ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩
          refine ⟨ax * by_.1 + ay * bx.1, bx * by_, ?_⟩
          calc (x + y) * f (bx.1 * by_.1)
              = (x * f bx.1) * f by_.1 + (y * f by_.1) * f bx.1 := by
                rw [map_mul]; ring
            _ = f (ax * by_.1 + ay * bx.1) := by rw [hx, hy, map_add, map_mul, map_mul]
        neg_mem' := by
          rintro x ⟨ax, bx, hx⟩
          exact ⟨-ax, bx, by rw [neg_mul, hx, map_neg]⟩
        mul_mem' := by
          rintro x y ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩
          refine ⟨ax * ay, bx * by_, ?_⟩
          calc (x * y) * f (bx.1 * by_.1)
              = (x * f bx.1) * (y * f by_.1) := by rw [map_mul]; ring
            _ = f (ax * ay) := by rw [hx, hy, map_mul]
        inv_mem' := by
          rintro x ⟨ax, bx, hx⟩
          by_cases hax : ax = 0
          · have hx0 : x = 0 := by
              have hb0 : f bx.1 ≠ 0 := fun h ↦
                (nonZeroDivisors.ne_zero bx.2) (hf_inj (h.trans (map_zero f).symm))
              rw [hax, map_zero] at hx
              exact (mul_eq_zero.mp hx).resolve_right hb0
            rw [hx0, inv_zero]
            exact ⟨0, 1, by simp⟩
          · refine ⟨bx.1, ⟨ax, mem_nonZeroDivisors_of_ne_zero hax⟩, ?_⟩
            have hfa : f ax ≠ 0 := fun h ↦ hax (hf_inj (h.trans (map_zero f).symm))
            calc x⁻¹ * f ax = x⁻¹ * (x * f bx.1) := by rw [hx]
              _ = f bx.1 := inv_mul_cancel_left₀ (fun hx0 ↦ by
                rw [hx0, zero_mul] at hx; exact hfa hx.symm) _ }
    have hS : S = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      have hw : w.1 ∈ Subfield.closure (Set.range (laurentSeriesOfRN C)) := w.2
      have hle : Subfield.closure (Set.range (laurentSeriesOfRN C)) ≤
          Subfield.map (fracRNPowerSeries C).subtype S := by
        refine Subfield.closure_le.mpr ?_
        rintro _ ⟨P, rfl⟩
        exact ⟨f P, ⟨P, 1, by simp⟩, rfl⟩
      obtain ⟨w', hw', hww'⟩ := hle hw
      exact (Subtype.ext hww'.symm) ▸ hw'
    have hmem : z ∈ S := hS ▸ trivial
    obtain ⟨a, b, hab⟩ := hmem
    exact ⟨⟨a, b⟩, hab⟩
  · exact ⟨1, by simp [hf_inj hxy]⟩

instance uniqueFactorizationMonoid_powerSeries_rLocN {N : ℕ} [NeZero N] {hmN : m ∣ N}
    (C : CuspLocalLiftBridge B hmN) : UniqueFactorizationMonoid (PowerSeries C.RLocN) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible C.RLocN
  have : IsRegularLocalRing C.RLocN := TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) hϖ.maximalIdeal_eq
  have : IsRegularLocalRing (PowerSeries C.RLocN) := TauCeti.PowerSeries.isRegularLocalRing
  exact TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (by rw [TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing])

def jDenomPS {N : ℕ} [NeZero N] {hmN : m ∣ N} (C : CuspLocalLiftBridge B hmN) :
    PowerSeries C.RLocN :=
  let Qℤ : PowerSeries ℤ := PowerSeries.mk fun n ↦
    (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast n).choose
  PowerSeries.expand N (NeZero.ne N) (Qℤ.map (Int.castRingHom C.RLocN))

theorem isUnit_jDenomPS {N : ℕ} [NeZero N] {hmN : m ∣ N} (C : CuspLocalLiftBridge B hmN) :
    IsUnit (jDenomPS C) := by
  let Qℤ : PowerSeries ℤ := PowerSeries.mk fun n ↦
    (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast n).choose
  have h0 : Qℤ.coeff 0 = 1 := Int.cast_injective (α := ℂ) (by
    rw [PowerSeries.coeff_mk,
      ← (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast 0).choose_spec,
      TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero, Int.cast_one])
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change ((PowerSeries.expand N (NeZero.ne N) (Qℤ.map (Int.castRingHom C.RLocN))).coeff 0) ∈
    Set.range (Units.val : (C.RLocN)ˣ → C.RLocN)
  rw [PowerSeries.coeff_expand]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div, PowerSeries.coeff_map, h0, map_one]
  exact isUnit_one

/-- Power series `(expand N (q * j))⁻¹ * X^N` in `C.RLocN⟦X⟧`, matching `j⁻¹` at `∞`. -/
def jInvPS {N : ℕ} [NeZero N] {hmN : m ∣ N} (C : CuspLocalLiftBridge B hmN) :
    PowerSeries C.RLocN :=
  PowerSeries.X ^ N * ((isUnit_jDenomPS C).unit⁻¹ : (PowerSeries C.RLocN)ˣ).1

theorem jInvPS_constantCoeff {N : ℕ} [NeZero N] {hmN : m ∣ N} (C : CuspLocalLiftBridge B hmN) :
    PowerSeries.constantCoeff (jInvPS C) = 0 := by
  dsimp only [jInvPS]
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (NeZero.ne N), zero_mul]

theorem coeff_ofPowerSeries_neg {R : Type*} [CommRing R] (P : PowerSeries R) (s : ℕ) :
    (HahnSeries.ofPowerSeries ℤ R P).coeff (Int.negSucc s) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨k, hk⟩
  change (k : ℤ) = Int.negSucc s at hk
  omega

theorem laurentSeriesOfRN_jInvPS {N : ℕ} [NeZero N] {hmN : m ∣ N}
    (C : CuspLocalLiftBridge B hmN) :
    laurentSeriesOfRN C (jInvPS C) =
      laurentQExpansion (cuspDatumInftyGamma N)
        (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1 : MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) := by
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  let Qℂ : PowerSeries ℂ :=
    UpperHalfPlane.qExpansion 1 (fun τ : UpperHalfPlane ↦
      Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ)
  let Qℤ : PowerSeries ℤ := PowerSeries.mk fun n ↦
    (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast n).choose
  have hQN_eq : laurentSeriesOfRN C (jDenomPS C) =
      (PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ) := by
    rw [laurentSeriesOfRN, RingHom.comp_apply]
    congr 1
    ext n
    rw [PowerSeries.coeff_map, jDenomPS, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast, map_intCast]
      exact (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast _).choose_spec.symm
    · exact map_zero _
  have hj_exp : laurentQExpansion (cuspDatumInftyGamma N)
      ((jLOneK hmN : LOneK N m hmN).1.1 : MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      HahnSeries.single (-(N : ℤ)) 1 * (PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ) := by
    have hcomp : laurentQExpansion (cuspDatumInftyGamma N)
        (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction) =
        LaurentSeries.expand ℂ d (laurentQExpansion ModularGroup.cuspDatumInfty
          ModularGroup.jMeromorphicFunction) :=
      laurentQExpansion_compactifiedQuotientComap (D := cuspDatumInftyGamma N)
        (E := ModularGroup.cuspDatumInfty) (d := d) _
        (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
        (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
        ModularGroup.jMeromorphicFunction
    change laurentQExpansion (cuspDatumInftyGamma N) _ = _
    rw [show ((jLOneK hmN : LOneK N m hmN).1 : modularFunctionField N) =
        modularFunctionFieldMapOfLevelOne N
          ⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩
        from rfl,
      coe_modularFunctionFieldMapOfLevelOne_apply, hcomp,
      ModularGroup.laurentQExpansion_jMeromorphicFunction,
      TauCeti.ModularForm.laurentQExpansion_j, map_mul]
    congr 1
    · ext k
      by_cases hdiv : (N : ℤ) ∣ k
      · obtain ⟨t, rfl⟩ := hdiv
        rw [show (N : ℤ) * t = (d : ℤ) * t from rfl, LaurentSeries.coeff_expand_mul,
          HahnSeries.coeff_single, HahnSeries.coeff_single, show (d : ℤ) = (N : ℤ) from rfl]
        by_cases ht : t = -1
        · subst ht; simp
        · rw [ite_eq_right (fun h ↦ absurd h ht),
            ite_eq_right fun h ↦ ht (mul_left_cancel₀
              (Int.natCast_ne_zero.mpr (NeZero.ne N)) (h.trans (by ring)))]
      · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv, HahnSeries.coeff_single,
          ite_eq_right fun hk ↦ hdiv ⟨-1, by rw [hk]; ring⟩]
    · ext k
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff]
        by_cases hdiv : N ∣ n
        · obtain ⟨t, rfl⟩ := hdiv
          rw [show ((N * t : ℕ) : ℤ) = (d : ℤ) * (t : ℤ) from by push_cast; rfl,
            LaurentSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
          exact HahnSeries.ofPowerSeries_apply_coeff _ _
        · have hdivZ : ¬ (N : ℤ) ∣ (n : ℤ) := fun hd ↦ hdiv (Int.natCast_dvd_natCast.mp hd)
          rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdivZ,
            PowerSeries.coeff_expand_of_not_dvd N (NeZero.ne N) Qℂ hdiv]
      | negSucc n =>
        rw [coeff_ofPowerSeries_neg]
        symm
        by_cases hdiv : (N : ℤ) ∣ Int.negSucc n
        · obtain ⟨t, ht⟩ := hdiv
          rw [ht, show (N : ℤ) * t = (d : ℤ) * t from rfl, LaurentSeries.coeff_expand_mul]
          have ht0 : t < 0 := by
            have hN0 : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
            nlinarith [Int.negSucc_lt_zero n]
          let s : ℕ := (-t - 1).toNat
          have hs : t = Int.negSucc s := by omega
          rw [hs]; exact (coeff_ofPowerSeries_neg Qℂ s).symm
        · exact (LaurentSeries.coeff_expand_of_not_dvd d (Qℂ : LaurentSeries ℂ) hdiv).symm
  have hj_inv_exp : laurentQExpansion (cuspDatumInftyGamma N)
      (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1.1 : MeromorphicFunction _) =
      (laurentQExpansion (cuspDatumInftyGamma N)
        ((jLOneK hmN : LOneK N m hmN).1.1 : MeromorphicFunction _))⁻¹ := by
    have hmul : ((jLOneK hmN : LOneK N m hmN) * ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1) = 1 :=
      Units.mul_inv (jUnit hmN)
    have hm2 := congrArg (fun x : LOneK N m hmN ↦ laurentQExpansion (cuspDatumInftyGamma N)
      (x.1.1 : MeromorphicFunction _)) hmul
    rw [Subfield.coe_mul, Subfield.coe_mul, Subfield.coe_one, Subfield.coe_one,
      map_mul, map_one] at hm2
    exact eq_inv_of_mul_eq_one_right hm2
  rw [hj_inv_exp, hj_exp]
  apply eq_inv_of_mul_eq_one_right
  have hjInv_eq : laurentSeriesOfRN C (jInvPS C) =
      HahnSeries.single (N : ℤ) 1 * (laurentSeriesOfRN C (jDenomPS C))⁻¹ := by
    have heq : jInvPS C = PowerSeries.X ^ N * ((isUnit_jDenomPS C).unit⁻¹ : _).1 := rfl
    rw [heq, map_mul, show laurentSeriesOfRN C (PowerSeries.X ^ N) = HahnSeries.single (N : ℤ) 1 from by
        rw [laurentSeriesOfRN, RingHom.comp_apply, map_pow, PowerSeries.map_X,
          HahnSeries.ofPowerSeries_X_pow],
      show laurentSeriesOfRN C ((isUnit_jDenomPS C).unit⁻¹ : _).1 = (laurentSeriesOfRN C (jDenomPS C))⁻¹ from
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, IsUnit.mul_val_inv, map_one])]
  rw [hjInv_eq, hQN_eq]
  have hQ_ne0 : (PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (0 : ℤ)) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_expand] at h1
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, HahnSeries.coeff_zero] at h1
    exact one_ne_zero (TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero.symm.trans h1)
  calc (HahnSeries.single (-(N : ℤ)) 1 * (PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ)) *
        (HahnSeries.single (N : ℤ) 1 * (PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ)⁻¹)
      = (HahnSeries.single (-(N : ℤ)) 1 * HahnSeries.single (N : ℤ) 1) *
          ((PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ) *
            (PowerSeries.expand N (NeZero.ne N) Qℂ : LaurentSeries ℂ)⁻¹) := by ring
    _ = 1 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, mul_inv_cancel₀ hQ_ne0, mul_one]
        rfl

end JUnitAndFracRN

end Lib.HilbertModularForms.Silliman.DegreeOne
