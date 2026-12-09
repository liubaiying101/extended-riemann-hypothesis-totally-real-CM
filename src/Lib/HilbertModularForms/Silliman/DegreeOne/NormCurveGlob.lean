module

public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveAct
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveGlobAux
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma

/-!
# Global Sections of `Y₀` (`g = 1`)

Proves `yZero_globalSections_surj` and `yZeroGlobalSectionsEquiv : Γ(yZero B hmN, ⊤) ≃+* B.RLoc`
(for `N = pe * m` with `Nat.Coprime m pe`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup IsLocalRing MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section YZeroGlobalSections

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma exists_monic_cyc_poly_of_charts {B : RLocCyclotomicBridge p hm hcop E}
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (fFin : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
    (fInf : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
    (heq : fFin.1 = fInf.1) :
    ∃ P₀ : Polynomial (CyclotomicField m ℚ), P₀.Monic ∧
      Polynomial.eval₂ (cycFieldToLOneK hmN) fFin.1 P₀ = 0 := by
  let K := CyclotomicField m ℚ
  let _ : Algebra (RatFunc K) (LOneK N m hmN) := (ratFuncCycToLOneK hmN).toAlgebra
  have _ : FiniteDimensional (RatFunc K) (LOneK N m hmN) := finiteDimensional_lOneK hmN
  have hf_rat : IsIntegral (RatFunc K) fFin.1 := Algebra.IsIntegral.isIntegral fFin.1
  let ev1 : Polynomial K →+* LOneK N m hmN := polyCycToLOneK hmN
  have hev1_sub : ∀ s, s ∈ Algebra.adjoin B.RLoc {(jUnit hmN : LOneK N m hmN)} → s ∈ ev1.range := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem u hu =>
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨Polynomial.X, by simp [ev1, polyCycToLOneK]; rfl⟩
    | algebraMap r =>
      refine ⟨Polynomial.C (B.toCyclotomicField r), ?_⟩
      change ev1 (Polynomial.C (B.toCyclotomicField r)) = algebraMap B.RLoc (LOneK N m hmN) r
      rw [halg]; simp [ev1, polyCycToLOneK, rLocToLOneK]
    | add x y _ _ hx hy =>
      obtain ⟨px, hpx⟩ := hx; obtain ⟨py, hpy⟩ := hy
      exact ⟨px + py, by rw [map_add, hpx, hpy]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨px, hpx⟩ := hx; obtain ⟨py, hpy⟩ := hy
      exact ⟨px * py, by rw [map_mul, hpx, hpy]⟩
  let evInv : Polynomial K →+* RatFunc K :=
    Polynomial.eval₂RingHom (RatFunc.C : K →+* RatFunc K) RatFunc.X⁻¹
  let ev2 : Polynomial K →+* LOneK N m hmN := (ratFuncCycToLOneK hmN).comp evInv
  have hev2_sub : ∀ s, s ∈ Algebra.adjoin B.RLoc
      {(((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN)} → s ∈ ev2.range := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem u hu =>
      rw [Set.mem_singleton_iff.mp hu]
      refine ⟨Polynomial.X, ?_⟩
      simp only [ev2, evInv, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have hX : ratFuncCycToLOneK hmN RatFunc.X = jLOneK hmN := by
        rw [← RatFunc.algebraMap_X, ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
        simp [polyCycToLOneK]
      rw [map_inv₀, hX]
      exact (inv_eq_of_mul_eq_one_right ((Units.val_mul (jUnit hmN) (jUnit hmN)⁻¹).symm.trans
        ((congrArg Units.val (mul_inv_cancel (jUnit hmN))).trans Units.val_one))).symm
    | algebraMap r =>
      refine ⟨Polynomial.C (B.toCyclotomicField r), ?_⟩
      change ev2 (Polynomial.C (B.toCyclotomicField r)) = algebraMap B.RLoc (LOneK N m hmN) r
      rw [halg]
      simp only [ev2, evInv, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [← RatFunc.algebraMap_C, ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
      simp [polyCycToLOneK, rLocToLOneK]
    | add x y _ _ hx hy =>
      obtain ⟨px, hpx⟩ := hx; obtain ⟨py, hpy⟩ := hy
      exact ⟨px + py, by rw [map_add, hpx, hpy]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨px, hpx⟩ := hx; obtain ⟨py, hpy⟩ := hy
      exact ⟨px * py, by rw [map_mul, hpx, hpy]⟩
  have hcoeff1 (i : ℕ) : (minpoly (RatFunc K) fFin.1).coeff i ∈
      Set.range (algebraMap (Polynomial K) (RatFunc K)) := by
    let _ : Algebra (Polynomial K) (LOneK N m hmN) := ev1.toAlgebra
    have _ : IsScalarTower (Polynomial K) (RatFunc K) (LOneK N m hmN) :=
      IsScalarTower.of_algebraMap_eq fun q ↦ by
        change ev1 q = ratFuncCycToLOneK hmN (algebraMap (Polynomial K) (RatFunc K) q)
        rw [ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
    have hint1 : IsIntegral (Polynomial K) fFin.1 :=
      isIntegral_of_subalgebra_le_range _ ev1 hev1_sub fFin.2
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (R := Polynomial K) (K := RatFunc K) hint1,
      Polynomial.coeff_map]
    exact ⟨_, rfl⟩
  have hcoeff2 (i : ℕ) : (minpoly (RatFunc K) fFin.1).coeff i ∈ Set.range evInv := by
    let twRat : RatFunc K →+* LOneK N m hmN :=
      (ratFuncCycToLOneK hmN).comp (ratFuncInvAut K).toRingHom
    have htw_alg (q : Polynomial K) :
        twRat (algebraMap (Polynomial K) (RatFunc K) q) = ev2 q := by
      simp only [twRat, ev2, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        ratFuncInvAut_algebraMap]
      rfl
    have htw_irr : Irreducible ((minpoly (RatFunc K) fFin.1).map (ratFuncInvAut K).toRingHom) :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv (ratFuncInvAut K)).toMulEquiv).mpr
        (minpoly.irreducible hf_rat)
    have htw_mon : ((minpoly (RatFunc K) fFin.1).map (ratFuncInvAut K).toRingHom).Monic :=
      (minpoly.monic hf_rat).map _
    have htw_eq : @minpoly (RatFunc K) (LOneK N m hmN) _ _ twRat.toAlgebra fFin.1 =
        (minpoly (RatFunc K) fFin.1).map (ratFuncInvAut K).toRingHom := by
      have hc : twRat.comp (ratFuncInvAut K).toRingHom = ratFuncCycToLOneK hmN :=
        RingHom.ext fun z ↦ by
          simp only [twRat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            ratFuncInvAut_idem]
      have haev : Polynomial.eval₂ twRat fFin.1
          ((minpoly (RatFunc K) fFin.1).map (ratFuncInvAut K).toRingHom) = 0 := by
        rw [Polynomial.eval₂_map, hc]
        exact minpoly.aeval (RatFunc K) fFin.1
      let _ : Algebra (RatFunc K) (LOneK N m hmN) := twRat.toAlgebra
      exact (minpoly.eq_of_irreducible_of_monic htw_irr haev htw_mon).symm
    have htw_mem : (@minpoly (RatFunc K) (LOneK N m hmN) _ _ twRat.toAlgebra fFin.1).coeff i ∈
        Set.range (algebraMap (Polynomial K) (RatFunc K)) := by
      let _ : Algebra (RatFunc K) (LOneK N m hmN) := twRat.toAlgebra
      let _ : Algebra (Polynomial K) (LOneK N m hmN) := ev2.toAlgebra
      have _ : IsScalarTower (Polynomial K) (RatFunc K) (LOneK N m hmN) :=
        IsScalarTower.of_algebraMap_eq fun q ↦ (htw_alg q).symm
      have hint2 : IsIntegral (Polynomial K) fFin.1 := by
        rw [heq]
        exact isIntegral_of_subalgebra_le_range _ ev2 hev2_sub fInf.2
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' (R := Polynomial K) (K := RatFunc K) hint2,
        Polynomial.coeff_map]
      exact ⟨_, rfl⟩
    obtain ⟨q, hq⟩ := htw_mem
    rw [htw_eq, Polynomial.coeff_map] at hq
    refine ⟨q, ?_⟩
    have hq' := congrArg (ratFuncInvAut K) hq.symm
    exact (by simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ratFuncInvAut_idem,
      ratFuncInvAut_algebraMap] using hq'.symm : evInv q = _)
  have hcoeffC (i : ℕ) : ∃ a : K, (minpoly (RatFunc K) fFin.1).coeff i = RatFunc.C a := by
    obtain ⟨p₁, hp₁⟩ := hcoeff1 i
    obtain ⟨q₁, hq₁⟩ := hcoeff2 i
    exact ⟨p₁.coeff 0, ratFunc_eq_C_of_algebraMap_and_evInv _ p₁ q₁ hp₁ hq₁⟩
  choose c hc using hcoeffC
  let d := (minpoly (RatFunc K) fFin.1).natDegree
  let P₀ : Polynomial K := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ i
  refine ⟨P₀, Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))), ?_⟩
  have hP0_map : P₀.map (RatFunc.C : K →+* RatFunc K) = minpoly (RatFunc K) fFin.1 := by
    conv_rhs => rw [(minpoly (RatFunc K) fFin.1).as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, (minpoly.monic hf_rat).coeff_natDegree, map_one, one_mul, add_comm]
    simp only [P₀, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i]
  have hcomp : (ratFuncCycToLOneK hmN).comp (RatFunc.C : K →+* RatFunc K) = cycFieldToLOneK hmN := by
    refine RingHom.ext fun x ↦ ?_
    change ratFuncCycToLOneK hmN (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C x)) = _
    rw [ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
    simp [polyCycToLOneK]
  have hev := congrArg (Polynomial.eval₂ (ratFuncCycToLOneK hmN) fFin.1) hP0_map
  rw [Polynomial.eval₂_map, hcomp] at hev
  exact hev.trans (minpoly.aeval (RatFunc K) fFin.1)

/-- Every global section of `yZero B (dvd_mul_left m pe)` (when `m.Coprime pe`) comes from
`B.RLoc`. -/
theorem yZero_globalSections_surj (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (hcop_pe : Nat.Coprime m pe) (s : Γ(yZero B (dvd_mul_left m pe), ⊤)) :
    ∃ r : B.RLoc,
      (yZero B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)).appTop
        ((Scheme.ΓSpecIso (.of B.RLoc)).inv r) = s := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ : IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
      (LOneK N m hmN) := isFractionRing_finiteChart_aux B hmN rfl
  let ιFin := projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)
  let ιInf := projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)
  let sFinRes := (yZero B hmN).presheaf.map (homOfLE (le_top : ιFin ''ᵁ ⊤ ≤ ⊤)).op s
  let sInfRes := (yZero B hmN).presheaf.map (homOfLE (le_top : ιInf ''ᵁ ⊤ ≤ ⊤)).op s
  let fFin := projectiveLineNormalization.finiteChartSectionsEquiv B.RLoc (jUnit hmN) sFinRes
  let fInf := projectiveLineNormalization.infinityChartSectionsEquiv B.RLoc (jUnit hmN) sInfRes
  have heq : fFin.1 = fInf.1 := by
    have h1 := projectiveLineNormalization.functionFieldEquiv_germToFunctionField
      B.RLoc (jUnit hmN) (B := LOneK N m hmN) sFinRes
    have h2 := projectiveLineNormalization.functionFieldEquiv_germToFunctionField_infinity
      B.RLoc (jUnit hmN) (B := LOneK N m hmN) sInfRes
    have hg1 : (yZero B hmN).germToFunctionField (ιFin ''ᵁ ⊤) sFinRes =
        (yZero B hmN).germToFunctionField ⊤ s :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have hg2 : (yZero B hmN).germToFunctionField (ιInf ''ᵁ ⊤) sInfRes =
        (yZero B hmN).germToFunctionField ⊤ s :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hg1] at h1; rw [hg2] at h2
    exact (h1.symm.trans h2 : fFin.1 = fInf.1)
  obtain ⟨P₀, hP₀m, hP₀e⟩ := exists_monic_cyc_poly_of_charts hmN rfl fFin fInf heq
  let L := MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  let fMero : L := (fFin.1.1 : MeromorphicFunction _)
  have hfMero : Polynomial.aeval fMero (P₀.map (cyclotomicFieldToComplex m)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℂ L).comp (cyclotomicFieldToComplex m) =
        ((modularFunctionField N).subtype.comp (LOneK N m hmN).subtype).comp
          (cycFieldToLOneK hmN) := by
      refine RingHom.ext fun x ↦ ?_
      change algebraMap ℂ L (cyclotomicFieldToComplex m x) =
        (modularFunctionFieldConst N (cycFieldToCycN hmN x) : L)
      rw [coe_modularFunctionFieldConst_apply]
      rfl
    change Polynomial.eval₂ ((algebraMap ℂ L).comp (cyclotomicFieldToComplex m)) fMero P₀ = 0
    rw [hcomp]
    change Polynomial.eval₂ (((modularFunctionField N).subtype.comp (LOneK N m hmN).subtype).comp
      (cycFieldToLOneK hmN)) (((modularFunctionField N).subtype.comp (LOneK N m hmN).subtype) fFin.1) P₀ = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg ((modularFunctionField N).subtype.comp (LOneK N m hmN).subtype) hP₀e).trans
      (map_zero _)
  obtain ⟨α, hα⟩ := exists_const_of_monic_aeval_zero_complex fMero
    (P₀.map (cyclotomicFieldToComplex m)) (hP₀m.map _) hfMero
  let C := mkCuspLocalLiftBridge B hmN
  let r : B.RLoc := cuspEvalHom C hcop_pe 1 (dvd_zero _) fInf
  let p_inf := cuspPowerSeriesHom C hcop_pe 1 (dvd_zero _) fInf
  have hp_spec : laurentQExpansion (cuspDatumInftyGamma N) fMero =
      laurentSeriesOfRN C (p_inf.map C.rLocToRN) := by
    have hq1 : (cuspLOneKFracHom C 1 fFin.1).1 = laurentQExpansion (cuspDatumInftyGamma N) fMero := by
      change laurentQExpansion (cuspDatumInftyGamma N)
        (((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) 1)) fFin.1) :
          modularFunctionField N) : MeromorphicFunction _) = _
      simp only [map_one, unop_one, RingAut.one_apply]
      rfl
    have hq2 := (exists_cuspPowerSeries_aux C hcop_pe 1 (dvd_zero _) rfl fInf).choose_spec
    have hq3 : p_inf = (exists_cuspPowerSeries_aux C hcop_pe 1 (dvd_zero _) rfl fInf).choose := rfl
    rw [← hq1, heq, hq3, hq2]
  have hα_eq : α = cyclotomicFieldToComplex m (B.toCyclotomicField r) := by
    have hL : laurentQExpansion (cuspDatumInftyGamma N) (algebraMap ℂ L α) =
        algebraMap ℂ (LaurentSeries ℂ) α :=
      (laurentQExpansion (cuspDatumInftyGamma N)).commutes α
    have hcoeff := congrArg (fun l : LaurentSeries ℂ ↦ l.coeff 0) (hL.symm.trans (hα ▸ hp_spec))
    have h0L : (algebraMap ℂ (LaurentSeries ℂ) α).coeff 0 = α := by
      rw [LaurentSeries.algebraMap_apply]
      simp [HahnSeries.C]
    have h0R : (laurentSeriesOfRN C (p_inf.map C.rLocToRN)).coeff 0 =
        C.rNToComplex (C.rLocToRN p_inf.constantCoeff) := by
      simp only [laurentSeriesOfRN, RingHom.comp_apply]
      change (HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.map C.rNToComplex (PowerSeries.map C.rLocToRN p_inf))).coeff ((0 : ℕ) : ℤ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0L, h0R, ← RingHom.comp_apply, C.rNToComplex_comp_rLocToRN] at hcoeff
    exact hcoeff
  have hr_eq : fFin = algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) r := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change fMero = (rLocToLOneK B hmN r).1.1
    rw [hα, hα_eq]
    change _ = (modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r)) : L)
    rw [coe_modularFunctionFieldConst_apply]
    rfl
  refine ⟨r, map_injective_of_isIntegral (yZero B hmN) (homOfLE (le_top : ιFin ''ᵁ ⊤ ≤ ⊤)) ?_⟩
  apply (projectiveLineNormalization.finiteChartSectionsEquiv B.RLoc (jUnit hmN)).injective
  have h1 := projectiveLineNormalization.finiteChartSectionsEquiv_appLE B.RLoc (jUnit hmN)
    ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)
  have hinv_hom : ((Scheme.ΓSpecIso (.of B.RLoc)).hom ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)) = r := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [hinv_hom] at h1
  exact h1.trans hr_eq.symm

/-- Global sections of `yZero B (dvd_mul_left m pe)` identify with `B.RLoc` when `m.Coprime pe`. -/
def yZeroGlobalSectionsEquiv (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (hcop_pe : Nat.Coprime m pe) :
    Γ(yZero B (dvd_mul_left m pe), ⊤) ≃+* B.RLoc :=
  let hmN := dvd_mul_left m pe
  let φ : B.RLoc →+* Γ(yZero B hmN, ⊤) :=
    (yZero B hmN ↘ Spec (.of B.RLoc)).appTop.hom.comp (Scheme.ΓSpecIso (.of B.RLoc)).inv.hom
  have hinj : Function.Injective φ := fun r₁ r₂ h ↦ by
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    let ιFin := projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)
    have h1 := congrArg (fun s : Γ(yZero B hmN, ⊤) ↦
      projectiveLineNormalization.finiteChartSectionsEquiv B.RLoc (jUnit hmN)
        ((yZero B hmN).presheaf.map (homOfLE (le_top : ιFin ''ᵁ ⊤ ≤ ⊤)).op s)) h
    have hres (r : B.RLoc) :
        ((yZero B hmN).presheaf.map (homOfLE (le_top : ιFin ''ᵁ ⊤ ≤ ⊤)).op (φ r)) =
          (yZero B hmN ↘ Spec (.of B.RLoc)).appLE ⊤ (ιFin ''ᵁ ⊤) le_top
            ((Scheme.ΓSpecIso (.of B.RLoc)).inv r) := rfl
    have ha (r : B.RLoc) := projectiveLineNormalization.finiteChartSectionsEquiv_appLE
      B.RLoc (jUnit hmN) ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)
    have hha (r : B.RLoc) :
        ((Scheme.ΓSpecIso (.of B.RLoc)).hom ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)) = r :=
      (Scheme.ΓSpecIso (.of B.RLoc)).commRingCatIsoToRingEquiv.apply_symm_apply r
    rw [hres r₁, hres r₂, ha r₁, ha r₂, hha r₁, hha r₂] at h1
    exact rLocToLOneK_injective hmN (congrArg Subtype.val h1)
  (RingEquiv.ofBijective φ ⟨hinj, yZero_globalSections_surj B hcop_pe⟩).symm

theorem yZeroGlobalSectionsEquiv_symm_apply (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ}
    [NeZero pe] (hcop_pe : Nat.Coprime m pe) (r : B.RLoc) :
    (yZeroGlobalSectionsEquiv B hcop_pe).symm r =
      (yZero B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)).appTop
        ((Scheme.ΓSpecIso (.of B.RLoc)).inv r) := rfl

end YZeroGlobalSections

end Lib.HilbertModularForms.Silliman.DegreeOne
