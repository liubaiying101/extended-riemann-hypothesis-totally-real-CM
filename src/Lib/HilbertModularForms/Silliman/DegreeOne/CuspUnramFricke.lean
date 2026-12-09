module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Fricke
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Fricke-Over-`j` Integrality and Constant-Term Formula (`g = 1`)

Proves:
1. `laurentQExpansion_fricke_eq_single_mul`: `laurentQExpansion` of `frickeMeromorphicFunction a` at
   `∞` equals `q_N⁻¹ * Q_a` for a power series `Q_a ∈ ℂ⟦q_N⟧` with `Q_a(0) = (G₂(a).coeff 0)/(2πi)²`.
2. `fricke_div_j_isIntegral`: `frickeModularFunction a / jMod N` is integral over
   `Algebra.adjoin (CyclotomicField m ℚ) {(jMod N)⁻¹}` inside `modularFunctionField N`.
3. `laurentQExpansion_fricke_div_j_coeff_zero`: constant coefficient at `∞` of
   `frickeMeromorphicFunction a / j` equals `(qExpansion N (weightedG2MF (Pi.single a 1))).coeff 0 / (2πi)²`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FrickeDivJ

/-- Helper: `j` embedded into `modularFunctionField N`. -/
def jMod (N : ℕ) [NeZero N] : modularFunctionField N :=
  modularFunctionFieldMapOfLevelOne N
    ⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩

@[simp]
theorem coe_jMod (N : ℕ) [NeZero N] :
    (jMod N : MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      Subgroup.compactifiedQuotientComap
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction :=
  coe_modularFunctionFieldMapOfLevelOne_apply _

theorem jMod_ne_zero (N : ℕ) [NeZero N] : jMod N ≠ 0 := by
  intro h0
  have h1 := congrArg (laurentQExpansion (cuspDatumInftyGamma N)) (congrArg Subtype.val h0)
  rw [coe_jMod, Subfield.coe_zero, map_zero] at h1
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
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
  rw [hcomp] at h1
  have hc := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (-(N : ℤ))) h1
  rw [show -(N : ℤ) = (d : ℤ) * (-1) from by simp [d], LaurentSeries.coeff_expand_mul,
    ModularGroup.laurentQExpansion_jMeromorphicFunction,
    TauCeti.ModularForm.laurentQExpansion_j_coeff_neg_one] at hc
  exact one_ne_zero hc

private lemma powerSeries_coeff_neg_eq_zero (P : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (P : LaurentSeries ℂ).coeff n = 0 := by
  let k : ℕ := (-n - 1).toNat
  have hk : n = Int.negSucc k := by omega
  exact hk ▸ coeff_ofPowerSeries_neg P k

private lemma single_neg_mul_powerSeries_coeff_lt (k : ℕ) (P : PowerSeries ℂ)
    {n : ℤ} (hn : n < -(k : ℤ)) :
    (HahnSeries.single (-(k : ℤ)) (1 : ℂ) * (P : LaurentSeries ℂ)).coeff n = 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  exact powerSeries_coeff_neg_eq_zero P (by omega)

/-- Decomposition of `laurentQExpansion (cuspDatumInftyGamma N) (frickeMeromorphicFunction a)` as
`q_N⁻¹ * Q_a` for an explicit `Q_a : PowerSeries ℂ`. -/
theorem laurentQExpansion_fricke_eq_single_mul {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) :
    ∃ Q : PowerSeries ℂ,
      laurentQExpansion (cuspDatumInftyGamma N) (frickeMeromorphicFunction a) =
        HahnSeries.single (-(N : ℤ)) (1 : ℂ) * (Q : LaurentSeries ℂ) ∧
      Q.constantCoeff =
        (UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF (Pi.single a (1 : ℂ)))).coeff 0 /
          (2 * π * Complex.I) ^ 2 := by
  let PΔ : PowerSeries ℂ := PowerSeries.mk fun k ↦
    (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant).coeff (k + N)
  have hPΔ0 : PΔ.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
    exact TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_self
  have huΔ : IsUnit PΔ := PowerSeries.isUnit_iff_constantCoeff.mpr (hPΔ0 ▸ isUnit_one)
  have hΔ_eq : (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) =
      HahnSeries.single (N : ℤ) (1 : ℂ) * (PΔ : LaurentSeries ℂ) := by
    ext n
    rw [HahnSeries.coeff_single_mul, one_mul]
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff]
      by_cases hm : m < N
      · rw [TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_of_lt hm,
          powerSeries_coeff_neg_eq_zero PΔ (by omega)]
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + N := ⟨m - N, (Nat.sub_add_cancel (Nat.le_of_not_lt hm)).symm⟩
        rw [show ((k + N : ℕ) : ℤ) - N = ((k : ℕ) : ℤ) from by omega,
          HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    | negSucc m =>
      rw [coeff_ofPowerSeries_neg, powerSeries_coeff_neg_eq_zero PΔ (by omega)]
  have hPΔ_inv : (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ)⁻¹ =
      HahnSeries.single (-(N : ℤ)) (1 : ℂ) *
        (((huΔ.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hΔ_eq, mul_mul_mul_comm, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
      ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ), huΔ.mul_val_inv,
      map_one (HahnSeries.ofPowerSeries ℤ ℂ), mul_one]
    ext t; simp [HahnSeries.coeff_one]
  let E4 := UpperHalfPlane.qExpansion N _root_.ModularForm.E₄
  let E6 := UpperHalfPlane.qExpansion N _root_.ModularForm.E₆
  let G2 := ((2 * π * Complex.I : ℂ) ^ 2)⁻¹ •
    UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF (Pi.single a (1 : ℂ)))
  let Q : PowerSeries ℂ := E4 * E6 * ((huΔ.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * G2
  refine ⟨Q, ?_, ?_⟩
  · rw [laurentQExpansion_frickeMeromorphicFunction, div_eq_mul_inv, hPΔ_inv,
      show ((2 * π * Complex.I : ℂ) ^ 2)⁻¹ • (UpperHalfPlane.qExpansion N
        (EisensteinSeries.weightedG2MF (Pi.single a (1 : ℂ))) : LaurentSeries ℂ) =
        (G2 : LaurentSeries ℂ) from by rw [PowerSeries.coe_smul]]
    have hQ_coe : (Q : LaurentSeries ℂ) = (E4 : LaurentSeries ℂ) * (E6 : LaurentSeries ℂ) *
        (((huΔ.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : LaurentSeries ℂ) *
        (G2 : LaurentSeries ℂ) := by
      simp only [Q, map_mul]
    rw [hQ_coe, mul_left_comm ((E4 : LaurentSeries ℂ) * (E6 : LaurentSeries ℂ)),
      mul_assoc (HahnSeries.single (-(N : ℤ)) (1 : ℂ))]
  · have hE4_0 : E4.constantCoeff = 1 := by
      have hper : E4 = PowerSeries.expand N (NeZero.ne N) (UpperHalfPlane.qExpansion 1 _root_.ModularForm.E₄) := by
        simpa [E4] using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
          (SlashInvariantFormClass.periodic_comp_ofComplex _root_.ModularForm.E₄ one_mem_strictPeriods_SL)
          (ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₄ one_pos one_mem_strictPeriods_SL)
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hper, PowerSeries.coeff_expand,
        TauCeti.ModularForm.qExpansion_E₄_eq]
      simp
    have hE6_0 : E6.constantCoeff = 1 := by
      have hper : E6 = PowerSeries.expand N (NeZero.ne N) (UpperHalfPlane.qExpansion 1 _root_.ModularForm.E₆) := by
        simpa [E6] using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
          (SlashInvariantFormClass.periodic_comp_ofComplex _root_.ModularForm.E₆ one_mem_strictPeriods_SL)
          (ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₆ one_pos one_mem_strictPeriods_SL)
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hper, PowerSeries.coeff_expand,
        TauCeti.ModularForm.qExpansion_E₆_eq]
      simp
    have hinv0 : ((huΔ.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ).constantCoeff = 1 := by
      have h := congrArg PowerSeries.constantCoeff huΔ.mul_val_inv
      rw [map_mul, map_one, hPΔ0, one_mul] at h
      exact h
    have hQ0_mul : Q.constantCoeff = E4.constantCoeff * E6.constantCoeff *
        ((huΔ.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ).constantCoeff * G2.constantCoeff := by
      simp only [Q, map_mul]
    rw [hQ0_mul, hE4_0, hE6_0, hinv0, one_mul, one_mul, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul, smul_eq_mul,
      div_eq_mul_inv, mul_comm]

theorem laurentQExpansion_fricke_div_j_coeff_zero {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) :
    (laurentQExpansion (cuspDatumInftyGamma N)
        ((frickeMeromorphicFunction a : MeromorphicFunction _) / (jMod N : MeromorphicFunction _))).coeff 0 =
      (UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF (Pi.single a (1 : ℂ)))).coeff 0 /
        (2 * π * Complex.I) ^ 2 := by
  obtain ⟨Q, hQ, hQ0⟩ := laurentQExpansion_fricke_eq_single_mul (N := N) a
  let Qℂ : PowerSeries ℂ :=
    UpperHalfPlane.qExpansion 1 (fun τ : UpperHalfPlane ↦
      Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ)
  let QN : PowerSeries ℂ := PowerSeries.expand N (NeZero.ne N) Qℂ
  have hQN0 : QN.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_expand]
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
    exact TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  have huQN : IsUnit QN := PowerSeries.isUnit_iff_constantCoeff.mpr (hQN0 ▸ isUnit_one)
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hj_eq : laurentQExpansion (cuspDatumInftyGamma N) (jMod N : MeromorphicFunction _) =
      HahnSeries.single (-(N : ℤ)) (1 : ℂ) * (QN : LaurentSeries ℂ) := by
    have hcomp : laurentQExpansion (cuspDatumInftyGamma N) (jMod N : MeromorphicFunction _) =
        LaurentSeries.expand ℂ d (laurentQExpansion ModularGroup.cuspDatumInfty
          ModularGroup.jMeromorphicFunction) := by
      rw [coe_jMod]
      exact laurentQExpansion_compactifiedQuotientComap (D := cuspDatumInftyGamma N)
        (E := ModularGroup.cuspDatumInfty) (d := d) _
        (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
        (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
        ModularGroup.jMeromorphicFunction
    rw [hcomp, ModularGroup.laurentQExpansion_jMeromorphicFunction,
      TauCeti.ModularForm.laurentQExpansion_j, map_mul]
    congr 1
    · ext k
      have hdn : (d : ℤ) = (N : ℤ) := rfl
      by_cases hdiv : (N : ℤ) ∣ k
      · obtain ⟨t, rfl⟩ := hdiv
        rw [show (N : ℤ) * t = (d : ℤ) * t from rfl, LaurentSeries.coeff_expand_mul]
        simp only [HahnSeries.coeff_single, d]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; subst h1; rw [hdn, mul_neg_one]
        · exfalso; apply h1
          rw [hdn] at h2
          exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N))
            (h2.trans (mul_neg_one (N : ℤ)).symm)
        · rfl
      · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv]
        simp only [HahnSeries.coeff_single]
        split_ifs with hk
        · exact False.elim (hdiv ⟨-1, by rw [hk]; ring⟩)
        · rfl
    · ext k
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast]
        by_cases hdiv : N ∣ n
        · obtain ⟨t, rfl⟩ := hdiv
          rw [show ((N * t : ℕ) : ℤ) = (d : ℤ) * (t : ℤ) from by push_cast; rfl,
            LaurentSeries.coeff_expand_mul, HahnSeries.ofPowerSeries_apply_coeff,
            show (d : ℤ) * (t : ℤ) = ((N * t : ℕ) : ℤ) from by push_cast; rfl,
            HahnSeries.ofPowerSeries_apply_coeff,
            show QN = PowerSeries.expand N (NeZero.ne N) Qℂ from rfl, PowerSeries.coeff_expand_mul]
        · have hdivZ : ¬ (N : ℤ) ∣ (n : ℤ) := fun hd ↦ hdiv (Int.natCast_dvd_natCast.mp hd)
          rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdivZ, HahnSeries.ofPowerSeries_apply_coeff,
            show QN = PowerSeries.expand N (NeZero.ne N) Qℂ from rfl,
            PowerSeries.coeff_expand_of_not_dvd N (NeZero.ne N) Qℂ hdiv]
      | negSucc n =>
        rw [coeff_ofPowerSeries_neg]
        have h0 : ((LaurentSeries.expand ℂ d (Qℂ : LaurentSeries ℂ)).coeff (Int.negSucc n)) = 0 := by
          by_cases hdiv : (N : ℤ) ∣ Int.negSucc n
          · obtain ⟨t, ht⟩ := hdiv
            rw [ht, show (N : ℤ) * t = (d : ℤ) * t from rfl, LaurentSeries.coeff_expand_mul]
            have ht0 : t < 0 := by have hN0 : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N); nlinarith [Int.negSucc_lt_zero n]
            let s : ℕ := (-t - 1).toNat
            have hs : t = Int.negSucc s := by omega
            rw [hs, coeff_ofPowerSeries_neg]
          · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv
        exact h0
  have hj_inv : (laurentQExpansion (cuspDatumInftyGamma N) (jMod N : MeromorphicFunction _))⁻¹ =
      HahnSeries.single (N : ℤ) (1 : ℂ) *
        (((huQN.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hj_eq, mul_mul_mul_comm, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ), huQN.mul_val_inv,
      map_one (HahnSeries.ofPowerSeries ℤ ℂ), mul_one]
    ext t; simp [HahnSeries.coeff_one]
  rw [map_div₀, hQ, div_eq_mul_inv, hj_inv]
  have hprod : (HahnSeries.single (-(N : ℤ)) (1 : ℂ) * (Q : LaurentSeries ℂ)) *
      (HahnSeries.single (N : ℤ) (1 : ℂ) *
        (((huQN.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : LaurentSeries ℂ)) =
      ((Q * ((huQN.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [mul_mul_mul_comm, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ)]
    have h1 : HahnSeries.single (0 : ℤ) (1 : ℂ) = 1 := by
      ext t; simp [HahnSeries.coeff_one]
    rw [h1, one_mul]
  rw [hprod, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hQ0]
  have hinv0 : ((huQN.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ).constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff huQN.mul_val_inv
    rw [map_mul, map_one, hQN0, one_mul] at h
    exact h
  rw [hinv0, mul_one]

/-- `jMod N` as a unit of `modularFunctionField N`. -/
def jModUnit {N : ℕ} [NeZero N] : (modularFunctionField N)ˣ :=
  Units.mk0 (jMod N) (jMod_ne_zero N)

@[simp]
theorem jModUnit_val {N : ℕ} [NeZero N] : (jModUnit (N := N) : modularFunctionField N) = jMod N := rfl

private lemma laurentJ_pow_ne_zero (m : ℕ) :
    UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ m ≠ 0 := by
  have hj0 : UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, TauCeti.ModularForm.orderTop_laurentQExpansion_j]
    exact WithTop.coe_ne_top
  exact pow_ne_zero m hj0

private lemma laurentJ_pow_order (m : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ m).order = -(m : ℤ) := by
  rw [HahnSeries.order_pow, TauCeti.ModularForm.order_laurentQExpansion_j, nsmul_eq_mul, mul_neg_one]

private lemma laurentJ_pow_coeff_neg (m : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ m).coeff (-(m : ℤ)) = 1 := by
  rw [← laurentJ_pow_order m, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_pow,
    TauCeti.ModularForm.leadingCoeff_laurentQExpansion_j, one_pow]

private lemma laurentJ_pow_coeff_lt (m : ℕ) {t : ℤ} (ht : t < -(m : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ m).coeff t = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (laurentJ_pow_ne_zero m), laurentJ_pow_order m]
  exact WithTop.coe_lt_coe.mpr ht

theorem aeval_j_coeff_neg_deg (q : Polynomial ℂ) :
    (laurentQExpansion ModularGroup.cuspDatumInfty
        (Polynomial.aeval ModularGroup.jMeromorphicFunction q)).coeff (-(q.natDegree : ℤ)) =
      q.leadingCoeff := by
  by_cases hq : q = 0
  · subst hq; simp
  conv_lhs => arg 1; arg 2; rw [Polynomial.as_sum_range_C_mul_X_pow q]
  rw [map_sum, map_sum, HahnSeries.coeff_sum, Finset.sum_eq_single q.natDegree]
  · rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
      AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, ModularGroup.laurentQExpansion_jMeromorphicFunction,
      laurentJ_pow_coeff_neg, mul_one]
    rfl
  · intro i hi hne
    have hik : i < q.natDegree := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
      AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, ModularGroup.laurentQExpansion_jMeromorphicFunction,
      laurentJ_pow_coeff_lt i (by omega), mul_zero]
  · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem aeval_j_mem_coeffSubfield_bot :
    ∀ (n : ℕ) (q : Polynomial ℂ), q.natDegree ≤ n →
      Polynomial.aeval ModularGroup.jMeromorphicFunction q ∈
        coeffSubfield ModularGroup.cuspDatumInfty (⊥ : Subfield ℂ) →
      ∃ q₀ : Polynomial ℚ, q₀.map (algebraMap ℚ ℂ) = q := by
  have hbot (x : ℂ) (hx : x ∈ (⊥ : Subfield ℂ)) : ∃ r : ℚ, (r : ℂ) = x :=
    (bot_le : (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange) hx
  intro n
  induction n with
  | zero =>
    intro q hdeg hmem
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hdeg)
    have h0 := (mem_coeffSubfield _).mp hmem 0
    simp only [Polynomial.aeval_C, AlgHom.commutes, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single, ite_true] at h0
    obtain ⟨r, rfl⟩ := hbot c h0
    exact ⟨Polynomial.C r, by simp⟩
  | succ n ih =>
    intro q hdeg hmem
    by_cases hk0 : q.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hk0
      have h0 := (mem_coeffSubfield _).mp hmem 0
      simp only [Polynomial.aeval_C, AlgHom.commutes, LaurentSeries.algebraMap_apply,
        HahnSeries.C_apply, HahnSeries.coeff_single, ite_true] at h0
      obtain ⟨r, rfl⟩ := hbot c h0
      exact ⟨Polynomial.C r, by simp⟩
    have hlc : q.leadingCoeff ∈ (⊥ : Subfield ℂ) := by
      rw [← aeval_j_coeff_neg_deg q]; exact (mem_coeffSubfield _).mp hmem _
    obtain ⟨r, hr⟩ := hbot q.leadingCoeff hlc
    let q' := q - Polynomial.C q.leadingCoeff * Polynomial.X ^ q.natDegree
    have hne0 : q ≠ 0 := fun h ↦ hk0 (by rw [h, Polynomial.natDegree_zero])
    have hdeg' : q'.natDegree ≤ n := by
      by_cases hq' : q' = 0
      · rw [hq', Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have hlt : q'.natDegree < q.natDegree := Polynomial.natDegree_lt_natDegree hq'
          (Polynomial.degree_sub_lt_left
            (by rw [Polynomial.degree_C_mul_X_pow q.natDegree
                  (Polynomial.leadingCoeff_ne_zero.mpr hne0),
                Polynomial.degree_eq_natDegree hne0])
            hne0 (by simp))
        omega
    have hmem' : Polynomial.aeval ModularGroup.jMeromorphicFunction q' ∈
        coeffSubfield ModularGroup.cuspDatumInfty (⊥ : Subfield ℂ) := by
      rw [show q' = q - Polynomial.C q.leadingCoeff * Polynomial.X ^ q.natDegree from rfl,
        map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact (coeffSubfield _ _).sub_mem hmem ((coeffSubfield _ _).mul_mem
        ((algebraMap_mem_coeffSubfield _).mpr hlc)
        ((coeffSubfield _ _).pow_mem (ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥) q.natDegree))
    obtain ⟨q₀', hq₀'⟩ := ih q' hdeg' hmem'
    refine ⟨q₀' + Polynomial.C r * Polynomial.X ^ q.natDegree, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, eq_ratCast, hr, hq₀']
    dsimp [q']; ring

end FrickeDivJ

end Lib.HilbertModularForms.Silliman.DegreeOne
