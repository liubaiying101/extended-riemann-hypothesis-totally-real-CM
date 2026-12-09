module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ModularForm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# All-Cusp `infinityChart` Power Series (`g = 1`)

Constructs:
1. `infinityChart_mem_powerSeries_rLocN`: for ANY `A ∈ SL(2, ℤ)` and `F ∈ infinityChart B.RLoc`,
   `cuspLOneKFracHom C A F.1 ∈ PowerSeries C.RLocN`.
2. `cuspLOneKFracHom_jUnit_mul_discriminant`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Manifold Matrix MatrixGroups ModularForm Real Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfinityAllCuspsAndFiniteChart

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma infinityChart_mem_powerSeries_rLocN (B : RLocCyclotomicBridge p hm hcop E)
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (A : SL(2, ℤ))
    (F : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe))) :
    ∃ PN : PowerSeries C.RLocN, laurentSeriesOfRN C PN = (cuspLOneKFracHom C A F.1).1 := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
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
      exact ⟨PowerSeries.C (C.rLocToRN r), cuspLOneKFracHom_algebraMap C A r⟩
    | add a b _ _ ha hb =>
      obtain ⟨pa, hpa⟩ := ha; obtain ⟨pb, hpb⟩ := hb
      exact ⟨pa + pb, by rw [map_add, hpa, hpb, map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨pa, hpa⟩ := ha; obtain ⟨pb, hpb⟩ := hb
      exact ⟨pa * pb, by rw [map_mul, hpa, hpb, map_mul]⟩
  choose g hg using fun x : Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} ↦
    hsub x.1 x.2
  let gh : Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} →+* PowerSeries C.RLocN :=
    { toFun := g
      map_one' := laurentSeriesOfRN_injective C
        ((congrArg Subtype.val ((hg 1).symm.trans (map_one _))).trans (map_one _).symm)
      map_mul' a b := laurentSeriesOfRN_injective C (by
        have h := congrArg Subtype.val
          ((hg (a * b)).symm.trans (by rw [Subalgebra.coe_mul, map_mul, hg a, hg b]))
        exact h.trans (map_mul (laurentSeriesOfRN C) (g a) (g b)).symm)
      map_zero' := laurentSeriesOfRN_injective C
        ((congrArg Subtype.val ((hg 0).symm.trans (map_zero _))).trans (map_zero _).symm)
      map_add' a b := laurentSeriesOfRN_injective C (by
        have h := congrArg Subtype.val
          ((hg (a + b)).symm.trans (by rw [Subalgebra.coe_add, map_add, hg a, hg b]))
        exact h.trans (map_add (laurentSeriesOfRN C) (g a) (g b)).symm) }
  have hint : IsIntegral (PowerSeries C.RLocN) (cuspLOneKFracHom C A F.1) := by
    obtain ⟨P, hP_mon, hP_eval⟩ := F.2
    refine ⟨P.map gh, hP_mon.map gh, ?_⟩
    change Polynomial.eval₂ (rnFracMap C) (cuspLOneKFracHom C A F.1) (P.map gh) = 0
    rw [Polynomial.eval₂_map, show (rnFracMap C).comp gh =
        (cuspLOneKFracHom C A).comp
          (Algebra.adjoin B.RLoc {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1}).val.toRingHom from
      RingHom.ext fun x ↦ (hg x).symm, ← Polynomial.hom_eval₂]
    exact (congrArg (cuspLOneKFracHom C A) hP_eval).trans (map_zero _)
  obtain ⟨PN, hPN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨PN, congrArg Subtype.val hPN⟩

lemma cuspLOneKFracHom_jUnit_mul_discriminant (B : RLocCyclotomicBridge p hm hcop E)
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (g : SL(2, ℤ)) :
    let N := pe * m
    let hmN := dvd_mul_left m pe
    (cuspLOneKFracHom C g (jUnit hmN : LOneK N m hmN)).1 *
        (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) =
      LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩
        (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
          _root_.ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  have hj1 : (cuspLOneKFracHom C g (jUnit hmN : LOneK N m hmN)).1 =
      LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) := by
    have hcomp := Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
      (D := cuspDatumInftyGamma N) (E := ModularGroup.cuspDatumInfty)
      (d := ⟨N, NeZero.pos N⟩)
      (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
      (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
      ModularGroup.jMeromorphicFunction
    rw [ModularGroup.laurentQExpansion_jMeromorphicFunction] at hcomp
    have h_eq : (cuspLOneKFracHom C g (jUnit hmN : LOneK N m hmN)).1 =
        Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma N)
          ((unop (modularFunctionFieldActionZMod N (Matrix.SpecialLinearGroup.map
            (Int.castRingHom (ZMod N)) g)) (jUnit hmN : LOneK N m hmN).1 :
            modularFunctionField N) : MeromorphicFunction _) := rfl
    rw [h_eq, coe_unop_modularFunctionFieldActionZMod_apply]
    have hjf : ((jUnit hmN : LOneK N m hmN).1.1 : MeromorphicFunction _) =
        Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction := coe_modularFunctionFieldMapOfLevelOne_apply _
    rw [modularFunctionActionZMod_map, hjf,
      unop_modularFunctionAction_compactifiedQuotientComap g ModularGroup.jMeromorphicFunction]
    exact hcomp
  have hD_exp : (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) =
      LaurentSeries.expand ℂ (⟨N, NeZero.pos N⟩ : ℕ+)
        (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant : LaurentSeries ℂ) := by
    let d : ℕ+ := ⟨N, NeZero.pos N⟩
    have hqN : UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant =
        PowerSeries.expand N (NeZero.ne N)
          (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant) := by
      simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
        (SlashInvariantFormClass.periodic_comp_ofComplex
          _root_.CuspForm.discriminant one_mem_strictPeriods_SL)
        (ModularFormClass.analyticAt_cuspFunction_zero
          _root_.CuspForm.discriminant one_pos one_mem_strictPeriods_SL)
    ext k; cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, hqN, PowerSeries.coeff_expand]
      split_ifs with hdiv
      · obtain ⟨s, hs⟩ := hdiv
        have hce := LaurentSeries.coeff_expand_mul d
          (HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant)) s
        rw [HahnSeries.ofPowerSeries_apply_coeff] at hce
        have hidx : ((N * s : ℕ) : ℤ) = (d : ℤ) * (s : ℤ) := Int.natCast_mul N s
        rw [hs, Nat.mul_div_cancel_left _ (NeZero.pos N), ← hce]
        exact congrArg (HahnSeries.coeff _) hidx
      · exact (LaurentSeries.coeff_expand_of_not_dvd d _ (by
          intro ⟨s, hs⟩; apply hdiv
          have h0 : (0 : ℤ) ≤ (d : ℕ) * s := by rw [← hs]; exact Int.natCast_nonneg n
          have hd0 : (0 : ℤ) < (d : ℕ) := Int.natCast_pos.mpr (NeZero.pos N)
          obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right h0 hd0)
          exact ⟨u, Int.natCast_inj.mp (by simpa [d, hu] using hs)⟩)).symm
    | negSucc n =>
      have hlhs : (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.expand N (NeZero.ne N)
          (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant))).coeff (Int.negSucc n) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨k, hk⟩; change (k : ℤ) = Int.negSucc n at hk; rw [Int.negSucc_eq] at hk; omega
      have hrhs : (LaurentSeries.expand ℂ d (HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant))).coeff (Int.negSucc n) = 0 := by
        by_cases hdiv : (d : ℤ) ∣ Int.negSucc n
        · obtain ⟨s, hs⟩ := hdiv; rw [hs, LaurentSeries.coeff_expand_mul,
            HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
          rintro ⟨k, hk⟩; change (k : ℤ) = s at hk
          have hsn : s < 0 := by rw [Int.negSucc_eq] at hs; nlinarith [d.2]
          omega
        · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv
      rw [hqN]; exact hlhs.trans hrhs.symm
  have hmul1 : TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j *
      (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant : LaurentSeries ℂ) =
      (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
        _root_.ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) := by
    have hanaD : AnalyticAt ℂ (cuspFunction 1 _root_.ModularForm.discriminant) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero _root_.CuspForm.discriminant
        one_pos one_mem_strictPeriods_SL
    have hanaE : AnalyticAt ℂ (cuspFunction 1 (_root_.ModularForm.E₄.pow 3 :
        _root_.ModularForm 𝒮ℒ 12)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero (_root_.ModularForm.E₄.pow 3)
        one_pos one_mem_strictPeriods_SL
    rw [← UpperHalfPlane.laurentQExpansion_of_analyticAt hanaD,
      ← UpperHalfPlane.laurentQExpansion_of_analyticAt hanaE,
      ← UpperHalfPlane.laurentQExpansion_mul TauCeti.ModularForm.meromorphicAt_cuspFunction_j
        hanaD.meromorphicAt]
    congr 1; ext τ
    change TauCeti.ModularForm.j τ * _root_.ModularForm.discriminant τ =
      _root_.ModularForm.E₄ τ ^ 3
    rw [TauCeti.ModularForm.j_apply, div_mul_cancel₀ _ (_root_.ModularForm.discriminant_ne_zero τ)]
  calc (cuspLOneKFracHom C g (jUnit hmN : LOneK N m hmN)).1 *
        (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ)
      = LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) *
        LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩
          (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant : LaurentSeries ℂ) := by
        rw [hj1, hD_exp]
    _ = LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩
          (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
            _root_.ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) := by
        rw [← map_mul, hmul1]

end InfinityAllCuspsAndFiniteChart

end Lib.HilbertModularForms.Silliman.DegreeOne
