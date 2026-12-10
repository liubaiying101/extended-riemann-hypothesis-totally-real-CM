module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# `OUnr`, `jInvPSOne`, `jInvPSN`, and Power-Series Inversion (`g = 1`)

Defines `OUnr B := AdicCompletion (maximalIdeal B.RLoc) B.RLoc`, `jInvPSOne`, `jInvPSN`,
proves `cuspPowerSeriesHom ... (jUnit hmN)⁻¹ = jInvPSN B.RLoc (pe * m)`, and proves
`exists_subst_jInvPSOne_eq` (`R⟦X⟧` is covered by `p ↦ p.subst (jInvPSOne R)`).
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup IsLocalRing Matrix.SpecialLinearGroup MulOpposite NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Ring UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section OUnrAndJInvPS

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- `𝔭`-adic completion of `B.RLoc`. -/
abbrev OUnr (B : RLocCyclotomicBridge p hm hcop E) : Type :=
  AdicCompletion (maximalIdeal B.RLoc) B.RLoc

instance (B : RLocCyclotomicBridge p hm hcop E) : IsDiscreteValuationRing (OUnr B) :=
  inferInstance

instance (B : RLocCyclotomicBridge p hm hcop E) : CharZero (OUnr B) :=
  ⟨fun a b hab ↦ Nat.cast_injective (R := B.RLoc)
    (AdicCompletion.of_injective (maximalIdeal B.RLoc) B.RLoc
      (show algebraMap B.RLoc (OUnr B) (a : B.RLoc) = algebraMap B.RLoc (OUnr B) (b : B.RLoc) by
        simpa only [map_natCast] using hab))⟩

instance (B : RLocCyclotomicBridge p hm hcop E) :
    IsAdicComplete (maximalIdeal (OUnr B)) (OUnr B) := by
  rw [AdicCompletion.maximalIdeal_eq_map (R := B.RLoc)]
  exact AdicCompletion.isAdicComplete_self (maximalIdeal B.RLoc) (IsNoetherian.noetherian _)

/-- Integral power series `q * j(q) ∈ ℤ⟦X⟧`. -/
def qMulJIntPS : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast n).choose

theorem qMulJIntPS_coeff_zero : qMulJIntPS.coeff 0 = 1 :=
  Int.cast_injective (α := ℂ) (by
    rw [qMulJIntPS, PowerSeries.coeff_mk,
      ← (TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast 0).choose_spec,
      TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero, Int.cast_one])

theorem isUnit_qMulJIntPS_map (R : Type*) [CommRing R] :
    IsUnit (qMulJIntPS.map (Int.castRingHom R)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, qMulJIntPS_coeff_zero, map_one]
  exact isUnit_one

theorem isUnit_expand_qMulJIntPS_map (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    IsUnit (PowerSeries.expand N (NeZero.ne N) (qMulJIntPS.map (Int.castRingHom R))) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_expand]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div, PowerSeries.coeff_map, qMulJIntPS_coeff_zero,
    map_one]
  exact isUnit_one

/-- Power series `j⁻¹` of width `1` over any ring `R`: `X * (q * j)⁻¹`. -/
def jInvPSOne (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * ((isUnit_qMulJIntPS_map R).unit⁻¹ : (PowerSeries R)ˣ).val

/-- Power series `j⁻¹` of width `N` over any ring `R`: `X^N * expand N (q * j)⁻¹`. -/
def jInvPSN (R : Type*) [CommRing R] (N : ℕ) [NeZero N] : PowerSeries R :=
  PowerSeries.X ^ N * ((isUnit_expand_qMulJIntPS_map R N).unit⁻¹ : (PowerSeries R)ˣ).val

theorem jInvPSOne_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (jInvPSOne R) = 0 := by
  dsimp only [jInvPSOne]
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

theorem jInvPSN_constantCoeff (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    PowerSeries.constantCoeff (jInvPSN R N) = 0 := by
  dsimp only [jInvPSN]
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (NeZero.ne N), zero_mul]

theorem jInvPSN_eq_expand (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    jInvPSN R N = PowerSeries.expand N (NeZero.ne N) (jInvPSOne R) := by
  let u₁ : (PowerSeries R)ˣ := (isUnit_qMulJIntPS_map R).unit
  let uN : (PowerSeries R)ˣ := (isUnit_expand_qMulJIntPS_map R N).unit
  have hu1 : (uN : PowerSeries R) * PowerSeries.expand N (NeZero.ne N) (u₁⁻¹ : (PowerSeries R)ˣ).val = 1 := by
    change PowerSeries.expand N (NeZero.ne N) (qMulJIntPS.map (Int.castRingHom R)) *
        PowerSeries.expand N (NeZero.ne N) (u₁⁻¹ : (PowerSeries R)ˣ).val = 1
    rw [← map_mul, show (qMulJIntPS.map (Int.castRingHom R)) * (u₁⁻¹ : (PowerSeries R)ˣ).val =
        (u₁ : PowerSeries R) * (u₁⁻¹ : (PowerSeries R)ˣ).val from rfl,
      Units.mul_inv, map_one]
  have hu : PowerSeries.expand N (NeZero.ne N) (u₁⁻¹ : (PowerSeries R)ˣ).val =
      (uN⁻¹ : (PowerSeries R)ˣ).val := by
    calc PowerSeries.expand N (NeZero.ne N) (u₁⁻¹ : (PowerSeries R)ˣ).val
        = (uN⁻¹ : (PowerSeries R)ˣ).val *
            ((uN : PowerSeries R) * PowerSeries.expand N (NeZero.ne N) (u₁⁻¹ : (PowerSeries R)ˣ).val) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (uN⁻¹ : (PowerSeries R)ˣ).val := by rw [hu1, mul_one]
  rw [jInvPSOne, map_mul, PowerSeries.expand_X, hu]
  rfl

theorem jInvPSN_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) [NeZero N] :
    (jInvPSN R N).map f = jInvPSN S N := by
  let uR : (PowerSeries R)ˣ := (isUnit_expand_qMulJIntPS_map R N).unit
  let uS : (PowerSeries S)ˣ := (isUnit_expand_qMulJIntPS_map S N).unit
  have hu : (uR⁻¹ : (PowerSeries R)ˣ).val.map f = (uS⁻¹ : (PowerSeries S)ˣ).val := by
    have hm : (PowerSeries.expand N (NeZero.ne N) (qMulJIntPS.map (Int.castRingHom R))).map f =
        PowerSeries.expand N (NeZero.ne N) (qMulJIntPS.map (Int.castRingHom S)) := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
      split_ifs
      · simp only [PowerSeries.coeff_map, eq_intCast, map_intCast]
      · exact map_zero f
    have hmul : (uS : PowerSeries S) * ((uR⁻¹ : (PowerSeries R)ˣ).val.map f) = 1 := by
      change PowerSeries.expand N (NeZero.ne N) (qMulJIntPS.map (Int.castRingHom S)) *
          ((uR⁻¹ : (PowerSeries R)ˣ).val.map f) = 1
      rw [← hm, ← map_mul, show (PowerSeries.expand N (NeZero.ne N)
            (qMulJIntPS.map (Int.castRingHom R))) * (uR⁻¹ : (PowerSeries R)ˣ).val =
          (uR : PowerSeries R) * (uR⁻¹ : (PowerSeries R)ˣ).val from rfl,
        Units.mul_inv, map_one]
    calc ((uR⁻¹ : (PowerSeries R)ˣ).val.map f)
        = (uS⁻¹ : (PowerSeries S)ˣ).val *
            ((uS : PowerSeries S) * ((uR⁻¹ : (PowerSeries R)ˣ).val.map f)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (uS⁻¹ : (PowerSeries S)ˣ).val := by rw [hmul, mul_one]
  rw [jInvPSN, map_mul, map_pow, PowerSeries.map_X, hu]
  rfl

theorem cuspPowerSeriesHom_jUnit_inv {B : RLocCyclotomicBridge p hm hcop E}
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    [Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe))]
    (halg : algebraMap B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (N := pe * m) (dvd_mul_left m pe))
    (jInv : projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe)))
    (hjInv : jInv.1 = ((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ :
      (LOneK (pe * m) m (dvd_mul_left m pe))ˣ).1) :
    cuspPowerSeriesHom_aux C hcop_pe A hA10 halg jInv = jInvPSN B.RLoc (pe * m) := by
  refine rLocPowerSeries_injective C ?_
  dsimp only
  change laurentSeriesOfRN C (((exists_cuspPowerSeries_aux C hcop_pe A hA10 halg jInv).choose).map
      C.rLocToRN) = laurentSeriesOfRN C ((jInvPSN B.RLoc (pe * m)).map C.rLocToRN)
  rw [(exists_cuspPowerSeries_aux C hcop_pe A hA10 halg jInv).choose_spec]
  have hj1 : (cuspLOneKFracHom C A jInv.1).1 =
      (cuspLOneKFracHom C A ((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ :
        (LOneK (pe * m) m (dvd_mul_left m pe))ˣ).1).1 := by
    rw [hjInv]
  have h1 := congrArg Subtype.val (cuspLOneKFracHom_jInv C A)
  rw [hj1, h1]
  change (laurentSeriesOfRN C (jInvPS C)) = _
  congr 1
  rw [jInvPSN_map]
  rfl

private def shiftPS (R : Type*) [CommRing R] (h : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ h.coeff (n + 1)

private lemma c_add_X_mul_shiftPS (R : Type*) [CommRing R] (h : PowerSeries R) :
    PowerSeries.C (PowerSeries.constantCoeff h) + PowerSeries.X * shiftPS R h = h := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [shiftPS]

private def invStep (R : Type*) [CommRing R] (h : PowerSeries R) : PowerSeries R :=
  (isUnit_qMulJIntPS_map R).unit.val * shiftPS R h

private lemma subst_step_eq (R : Type*) [CommRing R] (h : PowerSeries R) :
    PowerSeries.C (PowerSeries.constantCoeff h) + jInvPSOne R * invStep R h = h := by
  let u : (PowerSeries R)ˣ := (isUnit_qMulJIntPS_map R).unit
  have hm : (u⁻¹ : (PowerSeries R)ˣ).val * u.val = 1 := Units.inv_mul u
  calc PowerSeries.C (PowerSeries.constantCoeff h) + jInvPSOne R * invStep R h
      = PowerSeries.C (PowerSeries.constantCoeff h) +
          (PowerSeries.X * (u⁻¹ : (PowerSeries R)ˣ).val) * (u.val * shiftPS R h) := rfl
    _ = PowerSeries.C (PowerSeries.constantCoeff h) +
          ((u⁻¹ : (PowerSeries R)ˣ).val * u.val) * (PowerSeries.X * shiftPS R h) := by ring
    _ = PowerSeries.C (PowerSeries.constantCoeff h) + 1 * (PowerSeries.X * shiftPS R h) := by
        rw [hm]
    _ = h := by rw [one_mul, c_add_X_mul_shiftPS]

/-- Every power series `h ∈ R⟦X⟧` can be written as `p.subst (jInvPSOne R)`. -/
theorem exists_subst_jInvPSOne_eq (R : Type*) [CommRing R] (h : PowerSeries R) :
    ∃ p : PowerSeries R, p.subst (jInvPSOne R) = h := by
  let p : PowerSeries R :=
    PowerSeries.mk fun n ↦ PowerSeries.constantCoeff ((invStep R)^[n] h)
  refine ⟨p, ?_⟩
  have hhas : PowerSeries.HasSubst (jInvPSOne R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (jInvPSOne_constantCoeff R)
  have hmod : ∀ n : ℕ, ∀ f : PowerSeries R,
      ∃ r : PowerSeries R,
        (PowerSeries.mk fun k ↦ PowerSeries.constantCoeff ((invStep R)^[k] f)).subst
            (jInvPSOne R) - f =
          PowerSeries.X ^ n * r := by
    intro n
    induction n with
    | zero =>
      intro f
      exact ⟨(PowerSeries.mk fun k ↦ PowerSeries.constantCoeff ((invStep R)^[k] f)).subst
        (jInvPSOne R) - f, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro f
      set pf := PowerSeries.mk fun k ↦ PowerSeries.constantCoeff ((invStep R)^[k] f)
      set pf1 := PowerSeries.mk fun k ↦ PowerSeries.constantCoeff ((invStep R)^[k] (invStep R f))
      have hpf_eq : pf = PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X * pf1 := by
        ext k
        cases k with
        | zero => simp [pf]
        | succ k =>
          simp only [pf, pf1, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
            Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul,
            Function.iterate_succ_apply]
      have hsubst_eq : pf.subst (jInvPSOne R) =
          PowerSeries.C (PowerSeries.constantCoeff f) +
            jInvPSOne R * pf1.subst (jInvPSOne R) := by
        rw [hpf_eq]
        let φ : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom hhas
        have hC : φ (PowerSeries.C (PowerSeries.constantCoeff f)) =
            PowerSeries.C (PowerSeries.constantCoeff f) := φ.commutes _
        have hX : φ PowerSeries.X = jInvPSOne R := PowerSeries.substAlgHom_X hhas
        rw [← PowerSeries.coe_substAlgHom hhas]
        change φ _ = PowerSeries.C (PowerSeries.constantCoeff f) + jInvPSOne R * φ pf1
        rw [map_add, map_mul, hC, hX]
      obtain ⟨r, hr⟩ := ih (invStep R f)
      refine ⟨((isUnit_qMulJIntPS_map R).unit⁻¹ : (PowerSeries R)ˣ).val * r, ?_⟩
      calc pf.subst (jInvPSOne R) - f
          = (PowerSeries.C (PowerSeries.constantCoeff f) +
              jInvPSOne R * pf1.subst (jInvPSOne R)) -
            (PowerSeries.C (PowerSeries.constantCoeff f) + jInvPSOne R * invStep R f) := by
              rw [hsubst_eq, subst_step_eq]
        _ = jInvPSOne R * (pf1.subst (jInvPSOne R) - invStep R f) := by ring
        _ = (PowerSeries.X * ((isUnit_qMulJIntPS_map R).unit⁻¹ : (PowerSeries R)ˣ).val) *
              (PowerSeries.X ^ n * r) := by rw [hr]; rfl
        _ = (PowerSeries.X : PowerSeries R) ^ (n + 1) *
              (((isUnit_qMulJIntPS_map R).unit⁻¹ : (PowerSeries R)ˣ).val * r) := by
              rw [pow_succ]; ring
  ext n
  obtain ⟨r, hr⟩ := hmod (n + 1) h
  have hcoeff := congrArg (fun x : PowerSeries R ↦ x.coeff n) hr
  rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hcoeff
  simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hcoeff
  exact sub_eq_zero.mp hcoeff

end OUnrAndJInvPS

end Lib.HilbertModularForms.Silliman.DegreeOne
