module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramAction
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Cusp Evaluation Homomorphisms `infinityChart B.RLoc jUnit →ₐ[B.RLoc] B.RLoc` (`g = 1`)

Constructs `cuspPowerSeriesHom` and `cuspEvalHom` at every `SL(2, ℤ)`-cusp `A` with `pe ∣ A 1 0`
(for `N = pe * m`, `m.Coprime pe`), using `IsIntegrallyClosed (PowerSeries C.RLocN)` and
`C.inter_eq_rLoc`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspEvalHom

variable {p : ℕ} [Fact p.Prime] {pe m : ℕ} [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
  {B : RLocCyclotomicBridge p hm hcop E}

abbrev rnFracMap (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) :
    PowerSeries C.RLocN →+* fracRNPowerSeries C :=
  (laurentSeriesOfRN C).codRestrict (fracRNPowerSeries C).toSubring
    fun P ↦ Subfield.subset_closure ⟨P, rfl⟩

def cuspLOneKFracHom (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (A : SL(2, ℤ)) : LOneK (pe * m) m (dvd_mul_left m pe) →+* fracRNPowerSeries C where
  toFun x := ⟨laurentQExpansion (cuspDatumInftyGamma (pe * m))
      ((unop (modularFunctionFieldActionZMod (pe * m)
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) A)) x.1 :
        modularFunctionField (pe * m)) : MeromorphicFunction _),
    laurentQExpansion_modularFunctionField_mem_fracRNPowerSeries C _⟩
  map_one' := Subtype.ext (by simp only [Subfield.coe_one, map_one])
  map_mul' x y := Subtype.ext (by simp only [Subfield.coe_mul, map_mul])
  map_zero' := Subtype.ext (by simp only [Subfield.coe_zero, map_zero])
  map_add' x y := Subtype.ext (by simp only [Subfield.coe_add, map_add])

theorem cuspLOneKFracHom_algebraMap (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (A : SL(2, ℤ)) (r : B.RLoc) :
    cuspLOneKFracHom C A (rLocToLOneK B (dvd_mul_left m pe) r) =
      rnFracMap C (PowerSeries.C (C.rLocToRN r)) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  apply Subtype.ext
  change laurentQExpansion (cuspDatumInftyGamma N)
      ((unop (modularFunctionFieldActionZMod N gA) (cycFieldToLOneK hmN (B.toCyclotomicField r)).1 :
        modularFunctionField N) : MeromorphicFunction _) =
    laurentSeriesOfRN C (PowerSeries.C (C.rLocToRN r))
  have hc : ((cycFieldToLOneK hmN (B.toCyclotomicField r)).1 : modularFunctionField N) =
      modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r)) := rfl
  have hact : unop (modularFunctionFieldActionZMod N gA)
        (cycFieldToLOneK hmN (B.toCyclotomicField r)).1 =
      modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r)) := by
    apply Subtype.ext
    rw [coe_unop_modularFunctionFieldActionZMod_apply, hc, coe_modularFunctionFieldConst_apply]
    exact AlgEquiv.commutes (unop (modularFunctionActionZMod N gA))
      (cyclotomicFieldToComplex m (B.toCyclotomicField r))
  rw [hact, coe_modularFunctionFieldConst_apply]
  change laurentQExpansion (cuspDatumInftyGamma N)
      (algebraMap ℂ (MeromorphicFunction _) (cyclotomicFieldToComplex m (B.toCyclotomicField r))) =
    laurentSeriesOfRN C (PowerSeries.C (C.rLocToRN r))
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply,
    laurentSeriesOfRN, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
  exact congrArg HahnSeries.C (RingHom.congr_fun C.rNToComplex_comp_rLocToRN.symm r)

theorem cuspLOneKFracHom_jInv (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (A : SL(2, ℤ)) :
    cuspLOneKFracHom C A ((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ :
        (LOneK (pe * m) m (dvd_mul_left m pe))ˣ).1 =
      rnFracMap C (jInvPS C) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  apply Subtype.ext
  change laurentQExpansion (cuspDatumInftyGamma N)
      ((unop (modularFunctionFieldActionZMod N gA) (((jUnit hmN)⁻¹ : _).1).1 :
        modularFunctionField N) : MeromorphicFunction _) = _
  have hm1 : unop (modularFunctionFieldActionZMod N gA) (jLOneK hmN : LOneK N m hmN).1 =
      (jLOneK hmN : LOneK N m hmN).1 := by
    have hjf : (jLOneK hmN).1 = modularFunctionFieldMapOfLevelOne N
        ⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩ := rfl
    rw [hjf, ← modularFunctionFieldGLAction_toGL,
      unop_modularFunctionFieldGLAction_modularFunctionFieldMapOfLevelOne]
  have hmul : (jLOneK hmN : LOneK N m hmN).1 *
      unop (modularFunctionFieldActionZMod N gA) (((jUnit hmN)⁻¹ : _).1).1 = 1 := by
    rw [← hm1, ← map_mul]
    have h1 : (jLOneK hmN : LOneK N m hmN) * ((jUnit hmN)⁻¹ : _).1 = 1 := Units.mul_inv (jUnit hmN)
    rw [show (jLOneK hmN).1 * (((jUnit hmN)⁻¹ : _).1).1 =
        ((jLOneK hmN * ((jUnit hmN)⁻¹ : _).1 : LOneK N m hmN).1) from rfl, h1]
    exact map_one _
  have hmul' : (jLOneK hmN : LOneK N m hmN).1 * (((jUnit hmN)⁻¹ : _).1).1 = 1 := by
    have h1 : (jLOneK hmN : LOneK N m hmN) * ((jUnit hmN)⁻¹ : _).1 = 1 := Units.mul_inv (jUnit hmN)
    exact congrArg (fun x : LOneK N m hmN ↦ x.1) h1
  have hne0 : (jLOneK hmN : LOneK N m hmN).1 ≠ 0 :=
    fun h ↦ jLOneK_ne_zero hmN (Subtype.ext h)
  rw [mul_left_cancel₀ hne0 (hmul.trans hmul'.symm), ← laurentSeriesOfRN_jInvPS C]
  rfl

theorem exists_cuspPowerSeries_aux (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    [Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe))]
    (halg : algebraMap B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (N := pe * m) (dvd_mul_left m pe))
    (F : projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) :
    ∃ Q : PowerSeries B.RLoc, laurentSeriesOfRN C (Q.map C.rLocToRN) =
      (cuspLOneKFracHom C A F.1).1 := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra (PowerSeries C.RLocN) (fracRNPowerSeries C) := (rnFracMap C).toAlgebra
  let _ : IsFractionRing (PowerSeries C.RLocN) (fracRNPowerSeries C) :=
    isFractionRing_powerSeries_rLocN C
  have hsub : ∀ x ∈ Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1},
      ∃ p₀ : PowerSeries C.RLocN, cuspLOneKFracHom C A x = rnFracMap C p₀ := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy, cuspLOneKFracHom_jInv C A]
      exact ⟨jInvPS C, rfl⟩
    | algebraMap r =>
      refine ⟨PowerSeries.C (C.rLocToRN r), ?_⟩
      rw [RingHom.congr_fun halg r]
      exact cuspLOneKFracHom_algebraMap C A r
    | add a b _ _ ha hb =>
      obtain ⟨pa, hpa⟩ := ha; obtain ⟨pb, hpb⟩ := hb
      exact ⟨pa + pb, by rw [map_add, hpa, hpb, map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨pa, hpa⟩ := ha; obtain ⟨pb, hpb⟩ := hb
      exact ⟨pa * pb, by rw [map_mul, hpa, hpb, map_mul]⟩
  choose g hg using fun x : Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} ↦
    hsub x.1 x.2
  let gh : Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} →+* PowerSeries C.RLocN :=
    { toFun := fun x ↦ g x
      map_one' := laurentSeriesOfRN_injective C
        ((congrArg Subtype.val ((hg 1).symm.trans (map_one _))).trans
          (map_one (laurentSeriesOfRN C)).symm)
      map_mul' a b := laurentSeriesOfRN_injective C (by
        have h := congrArg Subtype.val
          ((hg (a * b)).symm.trans (by rw [Subalgebra.coe_mul, map_mul, hg a, hg b]))
        exact h.trans (map_mul (laurentSeriesOfRN C) (g a) (g b)).symm)
      map_zero' := laurentSeriesOfRN_injective C
        ((congrArg Subtype.val ((hg 0).symm.trans (map_zero _))).trans
          (map_zero (laurentSeriesOfRN C)).symm)
      map_add' a b := laurentSeriesOfRN_injective C (by
        have h := congrArg Subtype.val
          ((hg (a + b)).symm.trans (by rw [Subalgebra.coe_add, map_add, hg a, hg b]))
        exact h.trans (map_add (laurentSeriesOfRN C) (g a) (g b)).symm) }
  have hint : IsIntegral (PowerSeries C.RLocN) (cuspLOneKFracHom C A F.1) := by
    obtain ⟨P, hP_mon, hP_eval⟩ := F.2
    refine ⟨P.map gh, hP_mon.map gh, ?_⟩
    change Polynomial.eval₂ (rnFracMap C) (cuspLOneKFracHom C A F.1) (P.map gh) = 0
    rw [Polynomial.eval₂_map]
    have hcomm : (rnFracMap C).comp gh =
        (cuspLOneKFracHom C A).comp
          (Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1}).val.toRingHom :=
      RingHom.ext fun x ↦ (hg x).symm
    rw [hcomm, ← Polynomial.hom_eval₂]
    exact (congrArg (cuspLOneKFracHom C A) hP_eval).trans (map_zero _)
  obtain ⟨PN, hPN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hPN_eq : laurentSeriesOfRN C PN = (cuspLOneKFracHom C A F.1).1 := congrArg Subtype.val hPN
  have hcoeff_cyc := (mem_coeffSubfield _).mp
    (unop_modularFunctionAction_mem_coeffSubfield hcop_pe A hA10 F.1)
  have hcoeff_rLoc (n : ℕ) : ∃ r : B.RLoc, C.rLocToRN r = PN.coeff n := by
    have h1 : C.rNToComplex (PN.coeff n) ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
      have hc := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff n) hPN_eq
      rw [laurentSeriesOfRN, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_map] at hc
      rw [hc]
      change (laurentQExpansion (cuspDatumInftyGamma N)
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)) F.1.1 :
          modularFunctionField N) : MeromorphicFunction _)).coeff n ∈ _
      rw [coe_unop_modularFunctionFieldActionZMod_apply, modularFunctionActionZMod_map]
      exact hcoeff_cyc n
    obtain ⟨cK, hcK⟩ := (cyclotomicFieldComplexEquiv m).surjective ⟨_, h1⟩
    have hc0 : cyclotomicFieldToComplex m cK = C.rNToComplex (PN.coeff n) := by
      simpa [coe_cyclotomicFieldComplexEquiv] using congrArg Subtype.val hcK
    have hcK_eq : cycFieldEmb hmN cK = C.rNToKN (PN.coeff n) := by
      apply (cyclotomicFieldToComplex N).injective
      rw [cyclotomicFieldToComplex_cycFieldEmb hmN, hc0]
      rfl
    obtain ⟨r, hr⟩ := C.inter_eq_rLoc cK ⟨PN.coeff n, hcK_eq.symm⟩
    refine ⟨r, C.rNToKN_injective ?_⟩
    rw [← RingHom.comp_apply, C.rNToKN_comp_rLocToRN, RingHom.comp_apply, hr, hcK_eq]
  refine ⟨PowerSeries.mk fun n ↦ (hcoeff_rLoc n).choose, ?_⟩
  rw [← hPN_eq]
  congr 1
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hcoeff_rLoc n).choose_spec]

theorem rLocPowerSeries_injective (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) :
    Function.Injective (fun Q : PowerSeries B.RLoc ↦ laurentSeriesOfRN C (Q.map C.rLocToRN)) :=
  (laurentSeriesOfRN_injective C).comp (PowerSeries.map_injective _ fun x y hxy ↦
    B.toCyclotomicField_injective ((cycFieldEmb (dvd_mul_left m pe)).injective (by
      have h1 := congrArg C.rNToKN hxy
      rw [show C.rNToKN (C.rLocToRN x) = cycFieldEmb (dvd_mul_left m pe) (B.toCyclotomicField x)
          from RingHom.congr_fun C.rNToKN_comp_rLocToRN x,
        show C.rNToKN (C.rLocToRN y) = cycFieldEmb (dvd_mul_left m pe) (B.toCyclotomicField y)
          from RingHom.congr_fun C.rNToKN_comp_rLocToRN y] at h1
      exact h1)))

theorem exists_cuspPowerSeries (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    (F : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) :
    ∃ Q : PowerSeries B.RLoc, laurentSeriesOfRN C (Q.map C.rLocToRN) =
      (cuspLOneKFracHom C A F.1).1 :=
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
  exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl F

theorem cuspPowerSeries_commutes_aux (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    [Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe))]
    (halg : algebraMap B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)) (r : B.RLoc) :
    (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg
      (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) r)).choose =
      algebraMap B.RLoc (PowerSeries B.RLoc) r := rLocPowerSeries_injective C (by
  dsimp only
  let Rinf := projectiveLineNormalization.infinityChart B.RLoc
    (jUnit (N := pe * m) (dvd_mul_left m pe))
  rw [(exists_cuspPowerSeries_aux C hcop_pe A hA10 halg (algebraMap B.RLoc Rinf r)).choose_spec,
    PowerSeries.algebraMap_eq, PowerSeries.map_C]
  have h1 : ((algebraMap B.RLoc Rinf r : Rinf).1 : LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (dvd_mul_left m pe) r :=
    RingHom.congr_fun halg r
  rw [show (cuspLOneKFracHom C A ((algebraMap B.RLoc Rinf r : Rinf).1)).1 =
      (cuspLOneKFracHom C A (rLocToLOneK B (dvd_mul_left m pe) r)).1 from by rw [h1]]
  exact congrArg Subtype.val (cuspLOneKFracHom_algebraMap C A r))

def cuspPowerSeriesHom_aux (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    [Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe))]
    (halg : algebraMap B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)) :
    projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe)) →ₐ[B.RLoc] PowerSeries B.RLoc where
  toFun F := (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg F).choose
  map_one' := (congrArg (fun x ↦ (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg x).choose)
    (map_one (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))))).symm).trans
    ((cuspPowerSeries_commutes_aux C hcop_pe A hA10 halg 1).trans (map_one _))
  map_mul' F G := rLocPowerSeries_injective C (by
    dsimp only
    rw [(exists_cuspPowerSeries_aux C hcop_pe A hA10 halg (F * G)).choose_spec,
      map_mul (PowerSeries.map C.rLocToRN), map_mul (laurentSeriesOfRN C),
      (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg F).choose_spec,
      (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg G).choose_spec]
    exact congrArg Subtype.val (map_mul (cuspLOneKFracHom C A) F.1 G.1))
  map_zero' := (congrArg (fun x ↦ (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg x).choose)
    (map_zero (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))))).symm).trans
    ((cuspPowerSeries_commutes_aux C hcop_pe A hA10 halg 0).trans (map_zero _))
  map_add' F G := rLocPowerSeries_injective C (by
    dsimp only
    rw [(exists_cuspPowerSeries_aux C hcop_pe A hA10 halg (F + G)).choose_spec,
      map_add (PowerSeries.map C.rLocToRN), map_add (laurentSeriesOfRN C),
      (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg F).choose_spec,
      (exists_cuspPowerSeries_aux C hcop_pe A hA10 halg G).choose_spec]
    exact congrArg Subtype.val (map_add (cuspLOneKFracHom C A) F.1 G.1))
  commutes' := cuspPowerSeries_commutes_aux C hcop_pe A hA10 halg

/-- Evaluation of `infinityChart B.RLoc (jUnit hmN)` as a power series in `B.RLoc⟦X⟧` at a cusp
`A ∈ SL(2, ℤ)` with `pe ∣ A 1 0`. -/
def cuspPowerSeriesHom (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
    projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe)) →ₐ[B.RLoc] PowerSeries B.RLoc :=
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
  cuspPowerSeriesHom_aux C hcop_pe A hA10 rfl

def cuspEvalHom_aux (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    [Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe))]
    (halg : algebraMap B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)) :
    projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe)) →ₐ[B.RLoc] B.RLoc where
  toRingHom := PowerSeries.constantCoeff.comp (cuspPowerSeriesHom_aux C hcop_pe A hA10 halg).toRingHom
  commutes' r := by
    change PowerSeries.constantCoeff (cuspPowerSeriesHom_aux C hcop_pe A hA10 halg
      (algebraMap B.RLoc _ r)) = r
    rw [AlgHom.commutes, PowerSeries.algebraMap_eq]
    exact PowerSeries.constantCoeff_C r

/-- Point evaluation `infinityChart B.RLoc (jUnit hmN) →ₐ[B.RLoc] B.RLoc` at a cusp `A` with
`pe ∣ A 1 0`. -/
def cuspEvalHom (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
    projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe)) →ₐ[B.RLoc] B.RLoc :=
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (N := pe * m) (dvd_mul_left m pe)).toAlgebra
  cuspEvalHom_aux C hcop_pe A hA10 rfl

end CuspEvalHom

end Lib.HilbertModularForms.Silliman.DegreeOne
