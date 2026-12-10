module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModuleBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12ModularForm
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramAction
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartIntegrality
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Cusp Evaluation Homomorphism `cuspRatioEvalHom` on `root12Submodule` (`g = 1`)

Constructs:
1. `CuspUnitFormAt B pe w A`: weight-`w` form `FA` whose `A`-translate `FA_tr` has integer
   `q`-expansion and constant term `z0` not divisible by `p`.
2. `cuspRatioPowerSeries` and `cuspRatioEvalHom : root12Submodule A_inf K W.aInf →ₗ[B.RLoc] B.RLoc`,
   `B.RLoc`-linear and semilinear over `A_inf` along `cuspEvalHom`, sending `u_A ↦ 1`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter IsLocalRing Matrix.SpecialLinearGroup MulOpposite
  NumberField Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspRatioEval

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Weight-`w` modular form `FA` serving as a `p`-adic unit basis section at cusp `A`. -/
structure CuspUnitFormAt (B : RLocCyclotomicBridge p hm hcop E) (pe w : ℕ) [NeZero pe]
    (A : SL(2, ℤ)) where
  FA : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)
  FA_tr : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma (pe * m)) (w : ℤ)
  hFA0 : FA ≠ 0
  hFA_q : ∀ n : ℕ, (qExpansion 1 FA).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}
  hFA_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
    ∀ (C_L : CuspLocalLiftBridge B hmL),
    FA ∈ integralAtCusps C_L.rNToComplex.range ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)
  hFA_sl : (FA_tr : ℍ → ℂ) = ((FA : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A)
  z0 : ℤ
  hz0_ndvd : ¬ (p : ℤ) ∣ z0
  hz0 : (qExpansion (pe * m) FA_tr).coeff 0 = (z0 : ℂ)

def CuspUnitFormAt.u {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe] {A : SL(2, ℤ)}
    (W : BaseCuspWeightForm B pe w) (U : CuspUnitFormAt B pe w A) :
    LOneK (pe * m) m (dvd_mul_left m pe) :=
  mfRatio (dvd_mul_left m pe) w U.FA W.F U.hFA_q W.hF_q

lemma CuspUnitFormAt.u_ne_zero {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    {A : SL(2, ℤ)} (W : BaseCuspWeightForm B pe w) (U : CuspUnitFormAt B pe w A) :
    U.u W ≠ 0 := fun h0 ↦ by
  have h1 := mfRatio_pow_twelve_mul_delta (dvd_mul_left m pe) w U.FA W.F U.hFA_q W.hF_q W.hF0
  change U.u W ^ 12 * _ = _ at h1
  rw [h0, zero_pow (by decide), zero_mul] at h1
  exact mfPow12DivDelta_ne_zero (dvd_mul_left m pe) w U.FA U.hFA_q U.hFA0 h1.symm

lemma CuspUnitFormAt.exists_aInf {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    {A : SL(2, ℤ)} (U : CuspUnitFormAt B pe w A) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    ∃ aInf : projectiveLineNormalization.infinityChart B.RLoc (jUnit (N := pe * m) hmN),
      aInf.1 = mfPow12DivE4 hmN w U.FA U.hFA_q := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let L := 12 * N * p * (p - 1)
  have hp : p.Prime := Fact.out
  have : NeZero L := ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (mul_ne_zero (NeZero.ne pe) (NeZero.ne m))) hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt)⟩
  have hmL : m ∣ L := ⟨12 * pe * p * (p - 1), by dsimp [L, N]; ring⟩
  have hL_div : 12 * p * (p - 1) ∣ L := ⟨N, by dsimp [L]; ring⟩
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let C_L := mkCuspLocalLiftBridge B hmL
  exact mfPow12DivE4_mem_infinityChart B hmN hmL C_L rfl U.FA U.hFA_q (U.hFA_int L hmL hL_div C_L)

lemma CuspUnitFormAt.u_mem_root12Submodule {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ}
    [NeZero pe] {A : SL(2, ℤ)} (W : BaseCuspWeightForm B pe w) (U : CuspUnitFormAt B pe w A) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ : IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
    have _ : IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    U.u W ∈ root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (LOneK (pe * m) m hmN) W.aInf := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  obtain ⟨aInf, haInf⟩ := U.exists_aInf
  refine ⟨aInf, ?_⟩
  change U.u W ^ 12 * W.aInf.1 = aInf.1
  rw [CuspUnitFormAt.u, W.haInf, haInf,
    mfRatio_pow_twelve_mul_E4 hmN w U.FA W.F U.hFA_q W.hF_q W.hF0]

lemma exists_cuspRatioPowerSeries {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ}
    [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A) (x : LOneK (pe * m) m (dvd_mul_left m pe))
    (hx : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ : IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
          (LOneK (pe * m) m hmN) := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ : IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
        (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      x ∈ root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf) :
    ∃ Q : PowerSeries B.RLoc,
      laurentSeriesOfRN C (Q.map C.rLocToRN) = (cuspLOneKFracHom C A (x / U.u W)).1 := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let _ : Algebra (PowerSeries C.RLocN) (fracRNPowerSeries C) := (rnFracMap C).toAlgebra
  let _ : IsFractionRing (PowerSeries C.RLocN) (fracRNPowerSeries C) :=
    isFractionRing_powerSeries_rLocN C
  obtain ⟨r_x, hr_x⟩ := hx
  obtain ⟨aInf, haInf⟩ := U.exists_aInf
  have hu_ps : IsUnit (cuspPowerSeriesHom C hcop_pe A hA10 aInf) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact cuspEvalHom_mfPow12DivE4_isUnit C hcop_pe A hA10 U.FA U.FA_tr U.hFA_q U.hFA_sl
      U.hz0_ndvd U.hz0 aInf haInf
  let P_num := cuspPowerSeriesHom C hcop_pe A hA10 r_x
  let P_denInv : PowerSeries B.RLoc := (hu_ps.unit⁻¹ : (PowerSeries B.RLoc)ˣ).1
  let y := x / U.u W
  have hy12 : y ^ 12 * aInf.1 = r_x.1 := by
    have ha : aInf.1 = U.u W ^ 12 * W.aInf.1 := by
      rw [haInf, CuspUnitFormAt.u, W.haInf,
        mfRatio_pow_twelve_mul_E4 hmN w U.FA W.F U.hFA_q W.hF_q W.hF0]
    rw [div_pow, ha, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 12 (U.u_ne_zero W))]
    exact hr_x
  have h12_eq : cuspLOneKFracHom C A y ^ 12 = rnFracMap C ((P_num * P_denInv).map C.rLocToRN) := by
    have hmul := congrArg (cuspLOneKFracHom C A) hy12
    rw [map_mul, map_pow] at hmul
    have hspec_r : (cuspLOneKFracHom C A r_x.1).1 = laurentSeriesOfRN C (P_num.map C.rLocToRN) :=
      (exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl r_x).choose_spec.symm
    have hspec_a : (cuspLOneKFracHom C A aInf.1).1 =
        laurentSeriesOfRN C ((cuspPowerSeriesHom C hcop_pe A hA10 aInf).map C.rLocToRN) :=
      (exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl aInf).choose_spec.symm
    have ha_inv : cuspLOneKFracHom C A aInf.1 * rnFracMap C (P_denInv.map C.rLocToRN) = 1 := by
      apply Subtype.ext
      change (cuspLOneKFracHom C A aInf.1).1 * laurentSeriesOfRN C (P_denInv.map C.rLocToRN) = 1
      rw [hspec_a, ← map_mul, ← map_mul,
        show cuspPowerSeriesHom C hcop_pe A hA10 aInf * P_denInv = 1 from hu_ps.mul_val_inv,
        map_one, map_one]
    calc cuspLOneKFracHom C A y ^ 12
        = (cuspLOneKFracHom C A y ^ 12 * cuspLOneKFracHom C A aInf.1) *
            rnFracMap C (P_denInv.map C.rLocToRN) := by rw [mul_assoc, ha_inv, mul_one]
      _ = cuspLOneKFracHom C A r_x.1 * rnFracMap C (P_denInv.map C.rLocToRN) := by rw [hmul]
      _ = rnFracMap C ((P_num * P_denInv).map C.rLocToRN) := by
          apply Subtype.ext
          change (cuspLOneKFracHom C A r_x.1).1 * (rnFracMap C (P_denInv.map C.rLocToRN)).1 =
            (rnFracMap C ((P_num * P_denInv).map C.rLocToRN)).1
          rw [hspec_r]; change laurentSeriesOfRN C (P_num.map C.rLocToRN) *
            laurentSeriesOfRN C (P_denInv.map C.rLocToRN) = _
          rw [← map_mul, ← map_mul]; rfl
  have hint : IsIntegral (PowerSeries C.RLocN) (cuspLOneKFracHom C A y) := by
    refine ⟨Polynomial.X ^ 12 - Polynomial.C ((P_num * P_denInv).map C.rLocToRN),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h12_eq]
    exact sub_self _
  obtain ⟨PN, hPN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hPN_eq : laurentSeriesOfRN C PN = (cuspLOneKFracHom C A y).1 := congrArg Subtype.val hPN
  have hcoeff_cyc := (mem_coeffSubfield _).mp
    (unop_modularFunctionAction_mem_coeffSubfield hcop_pe A hA10 y)
  have hcoeff_rLoc (n : ℕ) : ∃ r : B.RLoc, C.rLocToRN r = PN.coeff n := by
    have h1 : C.rNToComplex (PN.coeff n) ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
      have hc := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff n) hPN_eq
      rw [laurentSeriesOfRN, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_map] at hc
      rw [hc]
      change (laurentQExpansion (cuspDatumInftyGamma N)
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)) y.1 :
          modularFunctionField N) : MeromorphicFunction _)).coeff n ∈ _
      rw [coe_unop_modularFunctionFieldActionZMod_apply, modularFunctionActionZMod_map]
      exact hcoeff_cyc n
    obtain ⟨cK, hcK⟩ := (cyclotomicFieldComplexEquiv m).surjective ⟨_, h1⟩
    have hc0 : cyclotomicFieldToComplex m cK = C.rNToComplex (PN.coeff n) := by
      simpa [coe_cyclotomicFieldComplexEquiv] using congrArg Subtype.val hcK
    have hcK_eq : cycFieldEmb hmN cK = C.rNToKN (PN.coeff n) := by
      apply (cyclotomicFieldToComplex N).injective
      rw [cyclotomicFieldToComplex_cycFieldEmb hmN, hc0]; rfl
    obtain ⟨r, hr⟩ := C.inter_eq_rLoc cK ⟨PN.coeff n, hcK_eq.symm⟩
    refine ⟨r, C.rNToKN_injective ?_⟩
    rw [← RingHom.comp_apply, C.rNToKN_comp_rLocToRN, RingHom.comp_apply, hr, hcK_eq]
  refine ⟨PowerSeries.mk fun n ↦ (hcoeff_rLoc n).choose, ?_⟩
  rw [← hPN_eq]; congr 1; ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hcoeff_rLoc n).choose_spec]

/-- `B.RLoc⟦q_N⟧` power series at cusp `A` representing `x / u_A`. -/
def cuspRatioPowerSeries {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A)
    (x : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf) :
    PowerSeries B.RLoc :=
  (exists_cuspRatioPowerSeries C hcop_pe A hA10 W U x.1 x.2).choose

lemma cuspRatioPowerSeries_spec {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A) (x) :
    laurentSeriesOfRN C ((cuspRatioPowerSeries C hcop_pe A hA10 W U x).map C.rLocToRN) =
      (cuspLOneKFracHom C A (x.1 / U.u W)).1 :=
  (exists_cuspRatioPowerSeries C hcop_pe A hA10 W U x.1 x.2).choose_spec

lemma cuspRatioPowerSeries_eq_of {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A) (x) {Q : PowerSeries B.RLoc}
    (hQ : laurentSeriesOfRN C (Q.map C.rLocToRN) = (cuspLOneKFracHom C A (x.1 / U.u W)).1) :
    cuspRatioPowerSeries C hcop_pe A hA10 W U x = Q :=
  rLocPowerSeries_injective C ((cuspRatioPowerSeries_spec C hcop_pe A hA10 W U x).trans hQ.symm)

/-- Additive (and `cuspEvalHom`-semilinear) evaluation on `root12Submodule A_inf K W.aInf`. -/
def cuspRatioEvalHom {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A) :
    (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf) →+ B.RLoc :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  { toFun := fun x ↦ PowerSeries.constantCoeff (cuspRatioPowerSeries C hcop_pe A hA10 W U x)
    map_zero' := by
      have hQ : cuspRatioPowerSeries C hcop_pe A hA10 W U 0 = 0 :=
        cuspRatioPowerSeries_eq_of C hcop_pe A hA10 W U 0 (by
          rw [map_zero (PowerSeries.map C.rLocToRN), map_zero]
          change (0 : LaurentSeries ℂ) = (cuspLOneKFracHom C A ((0 : LOneK (pe * m) m hmN) / U.u W)).1
          rw [zero_div, map_zero]; rfl)
      rw [hQ, map_zero]
    map_add' := fun x y ↦ by
      have hQ : cuspRatioPowerSeries C hcop_pe A hA10 W U (x + y) =
          cuspRatioPowerSeries C hcop_pe A hA10 W U x +
            cuspRatioPowerSeries C hcop_pe A hA10 W U y :=
        cuspRatioPowerSeries_eq_of C hcop_pe A hA10 W U (x + y) (by
          rw [map_add, map_add, cuspRatioPowerSeries_spec, cuspRatioPowerSeries_spec]
          change (cuspLOneKFracHom C A (x.1 / U.u W) + cuspLOneKFracHom C A (y.1 / U.u W)).1 = _
          rw [← map_add (cuspLOneKFracHom C A), ← add_div]; rfl)
      rw [hQ, map_add] }

lemma cuspRatioEvalHom_smul_aInf {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A)
    (x y : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf)
    (a : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
    (hy : y.1 = a.1 * x.1) :
    cuspRatioEvalHom C hcop_pe A hA10 W U y =
      (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      cuspEvalHom C hcop_pe A hA10 a) * cuspRatioEvalHom C hcop_pe A hA10 W U x := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  have hQ : cuspRatioPowerSeries C hcop_pe A hA10 W U y =
      cuspPowerSeriesHom_aux C hcop_pe A hA10 rfl a * cuspRatioPowerSeries C hcop_pe A hA10 W U x :=
    cuspRatioPowerSeries_eq_of C hcop_pe A hA10 W U y (by
      rw [map_mul (PowerSeries.map C.rLocToRN), map_mul (laurentSeriesOfRN C),
        cuspRatioPowerSeries_spec]
      have ha_sp : laurentSeriesOfRN C
          ((cuspPowerSeriesHom_aux C hcop_pe A hA10 rfl a).map C.rLocToRN) =
          (cuspLOneKFracHom C A a.1).1 :=
        (exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl a).choose_spec
      rw [ha_sp]
      have hmul : (cuspLOneKFracHom C A a.1).1 * (cuspLOneKFracHom C A (x.1 / U.u W)).1 =
          (cuspLOneKFracHom C A (y.1 / U.u W)).1 := by
        rw [← Subring.coe_mul, ← map_mul, hy, mul_div_assoc]
      exact hmul)
  have hcc : PowerSeries.constantCoeff (cuspRatioPowerSeries C hcop_pe A hA10 W U y) =
      PowerSeries.constantCoeff (cuspPowerSeriesHom_aux C hcop_pe A hA10 rfl a) *
        PowerSeries.constantCoeff (cuspRatioPowerSeries C hcop_pe A hA10 W U x) := by
    rw [hQ, map_mul]
  exact hcc

lemma cuspRatioEvalHom_smul_rLoc {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A) (c : B.RLoc)
    (x y : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf)
    (hy : y.1 = rLocToLOneK B (dvd_mul_left m pe) c * x.1) :
    cuspRatioEvalHom C hcop_pe A hA10 W U y = c * cuspRatioEvalHom C hcop_pe A hA10 W U x := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let a := algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) c
  have h1 := cuspRatioEvalHom_smul_aInf C hcop_pe A hA10 W U x y a hy
  have hc : cuspEvalHom C hcop_pe A hA10 a = c := (cuspEvalHom C hcop_pe A hA10).commutes c
  exact h1.trans (congrArg (· * cuspRatioEvalHom C hcop_pe A hA10 W U x) hc)

lemma cuspRatioEvalHom_unit {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) (W : BaseCuspWeightForm B pe w)
    (U : CuspUnitFormAt B pe w A) :
    cuspRatioEvalHom C hcop_pe A hA10 W U ⟨U.u W, U.u_mem_root12Submodule W⟩ = 1 := by
  have hQ : cuspRatioPowerSeries C hcop_pe A hA10 W U ⟨U.u W, U.u_mem_root12Submodule W⟩ = 1 :=
    cuspRatioPowerSeries_eq_of C hcop_pe A hA10 W U _ (by
      rw [map_one (PowerSeries.map C.rLocToRN), map_one]
      change (1 : LaurentSeries ℂ) = (cuspLOneKFracHom C A (U.u W / U.u W)).1
      rw [div_self (U.u_ne_zero W), map_one]; rfl)
  exact (congrArg PowerSeries.constantCoeff hQ).trans (map_one _)

end CuspRatioEval

end Lib.HilbertModularForms.Silliman.DegreeOne
