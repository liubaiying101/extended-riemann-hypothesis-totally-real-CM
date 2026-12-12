module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesGlobalSections
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModuleBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurve
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBridge
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Glued Weight-`w` Cusp Line Bundles `ℱ₀` on `Y₀` and `ℰ₀ = (π_mid)_* ℱ₀` on `Y_mid` (`g = 1`)

Constructs:
1. `ChartBundle` / `mkChartBundle` caching chart rings, instances, and pushout bridge once per `(B, pe)`.
2. `chartGlueDataW W`, `ℱ₀ B W` on `yZero B (dvd_mul_left m pe)`, and `isQuasicoherent_ℱ₀` / `isFiniteType_ℱ₀`.
3. `root12GlobalSubgroup B W`, `ℱ₀_globalEquiv`, and `ℱ₀_globalEquiv_smul`.
4. `ℰ₀ B W := (pushforward (yMidProj B hmN)).obj (ℱ₀ B W)`, `isQuasicoherent_ℰ₀` / `isFiniteType_ℰ₀`,
   `ℰ₀_globalEquiv`, and `ℰ₀_globalEquiv_smul`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing
  Matrix.SpecialLinearGroup Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
  UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractRelHelpers

variable {A_fin A_inf A_ov K : Type}
  [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
  [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K]

def chartGlueDataOfRel (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w) :
    TauCeti.ModulesGlueData (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) :=
  chartGlueData rFin rInf hFin hInf aFin aInf
    (root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel)

lemma chartGlueDataOfRel_qc_ft [IsNoetherianRing A_fin] [IsNoetherianRing A_inf]
    (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (uFin : A_fin) (hlocFin : @IsLocalization A_fin _ (.powers uFin) A_ov _ rFin.toAlgebra)
    (uInf : A_inf) (hlocInf : @IsLocalization A_inf _ (.powers uInf) A_ov _ rInf.toAlgebra)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    {aFin : A_fin} (haFin0 : aFin ≠ 0) {aInf : A_inf} (haInf0 : aInf ≠ 0)
    (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w) :
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    D.glued.IsQuasicoherent ∧ D.glued.IsFiniteType :=
  isQuasicoherent_and_isFiniteType_chartGlueData rFin rInf hFin hInf uFin hlocFin uInf hlocInf
    haFin0 haInf0 (root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel)

def chartGlueDataOfRel_globalAddEquiv (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))] :
    Γ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).glued, ⊤) ≃+
      root12InterAddSubgroup A_fin A_inf K aFin aInf :=
  chartGlueData_globalAddEquiv rFin rInf hFin hInf aFin aInf
    (root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel) (fun _ ↦ rfl)

lemma chartGlueDataOfRel_globalAddEquiv_smul (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K) (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (s : Γ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).glued, ⊤))
    (r : Γ(colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))), ⊤))
    (c : A_fin) (hc : (colimit.ι (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) .left).appTop r = (Scheme.ΓSpecIso (.of A_fin)).inv c) :
    ((chartGlueDataOfRel_globalAddEquiv rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel (r • s) : K)) =
      algebraMap A_fin K c *
        (chartGlueDataOfRel_globalAddEquiv rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel s : K) :=
  chartGlueData_globalAddEquiv_smul rFin rInf hFin hInf aFin aInf
    (root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel) (fun _ ↦ rfl) s r c hc
end AbstractRelHelpers

section CuspModuleDefinition
variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma mfPow12DivE4_ne_zero {N : ℕ} [NeZero N] (hmN : m ∣ N) (w : ℕ)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf0 : f ≠ 0) : mfPow12DivE4 hmN w f hf_q ≠ 0 := by
  rw [mfPow12DivE4]
  exact div_ne_zero (mfPow12DivDelta_ne_zero hmN w f hf_q hf0) (pow_ne_zero _ (Units.ne_zero (jUnit hmN)))

lemma wRelFinInf {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    (W.aFin : LOneK (pe * m) m hmN) =
      (W.aInf : LOneK (pe * m) m hmN) * ((jUnit hmN : (LOneK (pe * m) m hmN)ˣ) : LOneK (pe * m) m hmN) ^ w := by
  let hmN := dvd_mul_left m pe; rw [W.haFin, W.haInf, mfPow12DivE4]
  exact (div_mul_cancel₀ _ (pow_ne_zero w (Units.ne_zero (jUnit hmN)))).symm

/-- Cached concrete chart rings, instances, and `IsOpenImmersion`s for `(B, pe)`. -/
structure ChartBundle (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] where
  A_fin : Type
  A_inf : Type
  A_ov : Type
  K : Type
  crFin : CommRing A_fin
  domFin : IsDomain A_fin
  icFin : IsIntegrallyClosed A_fin
  crInf : CommRing A_inf
  domInf : IsDomain A_inf
  icInf : IsIntegrallyClosed A_inf
  crOv : CommRing A_ov
  domOv : IsDomain A_ov
  icOv : IsIntegrallyClosed A_ov
  fK : Field K
  algFin : Algebra A_fin K
  fracFin : IsFractionRing A_fin K
  algInf : Algebra A_inf K
  fracInf : IsFractionRing A_inf K
  algOv : Algebra A_ov K
  fracOv : IsFractionRing A_ov K
  noethFin : IsNoetherianRing A_fin
  noethInf : IsNoetherianRing A_inf
  rFin : A_fin →+* A_ov
  rInf : A_inf →+* A_ov
  hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K
  hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K
  uFin : A_fin
  locFin : @IsLocalization A_fin _ (.powers uFin) A_ov _ rFin.toAlgebra
  uInf : A_inf
  locInf : @IsLocalization A_inf _ (.powers uInf) A_ov _ rInf.toAlgebra
  openFin : IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))
  openInf : IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))
  algBaseFin : Algebra B.RLoc A_fin
  isoY0 : yZero B (dvd_mul_left m pe) ≅
    colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf)))
  ιFin_over : colimit.ι (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) .left ≫ isoY0.inv ≫
      (yZero B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) =
    Spec.map (CommRingCat.ofHom (@algebraMap B.RLoc A_fin _ crFin.toSemiring algBaseFin))

/-- Construct `ChartBundle` once per `(B, pe)`. -/
def mkChartBundle (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    ChartBundle B pe :=
  let hmN := dvd_mul_left m pe
  let _ : Field (LOneK (pe * m) m hmN) := inferInstance
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hF := finiteChart_finite_frac_ic_aux B hmN rfl
  have hI := infinityChart_finite_frac_ic_aux B hmN rfl
  have hOfrac := isFractionRing_overlapChart B hmN rfl
  have hOic := isIntegrallyClosed_overlapChart (R := B.RLoc) (jUnit hmN)
  have hNoethInf : IsNoetherianRing (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) := by
    let _ : Algebra (Polynomial B.RLoc) (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      (polyToInf_aux B hmN).toRingHom.toAlgebra
    have _ : Module.Finite (Polynomial B.RLoc) (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      moduleFinite_infinityChart_poly B hmN rfl
    exact Algebra.FiniteType.isNoetherianRing (Polynomial B.RLoc) _
  let rFin := projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)
  let rInf := projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
  let iso := (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).isoPushout
  { A_fin := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN),
    A_inf := projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN),
    A_ov := projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN),
    K := LOneK (pe * m) m hmN,
    crFin := inferInstance, domFin := inferInstance, icFin := hF.2.2,
    crInf := inferInstance, domInf := inferInstance, icInf := hI.2.2,
    crOv := inferInstance, domOv := inferInstance, icOv := hOic,
    fK := inferInstance, algFin := inferInstance, fracFin := hF.2.1,
    algInf := inferInstance, fracInf := hI.2.1, algOv := inferInstance, fracOv := hOfrac,
    noethFin := isNoetherianRing_finiteChart_aux B hmN rfl, noethInf := hNoethInf,
    rFin := rFin.toRingHom, rInf := rInf.toRingHom,
    hFin := RingHom.ext fun x ↦ projectiveLineNormalization.coe_finiteChartRestriction B.RLoc (jUnit hmN) x,
    hInf := RingHom.ext fun x ↦ projectiveLineNormalization.coe_infinityChartRestriction B.RLoc (jUnit hmN) x,
    uFin := (jUnit hmN).integralClosureAdjoinGen B.RLoc,
    locFin := projectiveLineNormalization.isLocalization_away_finiteChartRestriction B.RLoc (jUnit hmN),
    uInf := ((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc,
    locInf := projectiveLineNormalization.isLocalization_away_infinityChartRestriction B.RLoc (jUnit hmN),
    openFin := inferInstance, openInf := inferInstance, algBaseFin := inferInstance, isoY0 := iso,
    ιFin_over := by
      have hinl : projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ iso.hom =
          colimit.ι (span (Spec.map (CommRingCat.ofHom rFin.toRingHom))
            (Spec.map (CommRingCat.ofHom rInf.toRingHom))) .left :=
        (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_isoPushout_hom
      have hcol : colimit.ι (span (Spec.map (CommRingCat.ofHom rFin.toRingHom))
            (Spec.map (CommRingCat.ofHom rInf.toRingHom))) .left ≫ iso.inv =
          projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) := by
        rw [← hinl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc, hcol, projectiveLineNormalization.ιFinite_over] }

lemma hj_mul_aux (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    let C := mkChartBundle B pe
    let _ := C.fK; let _ := C.crOv; let _ := C.algOv
    algebraMap C.A_ov C.K (C.rFin C.uFin) * algebraMap C.A_ov C.K (C.rInf C.uInf) = 1 := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  change ((projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)
        ((jUnit hmN).integralClosureAdjoinGen B.RLoc) : _) : LOneK (pe * m) m hmN) *
      ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
        (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) : _) : LOneK (pe * m) m hmN) = 1
  rw [projectiveLineNormalization.coe_finiteChartRestriction, projectiveLineNormalization.coe_infinityChartRestriction,
    Units.coe_integralClosureAdjoinGen, Units.coe_integralClosureAdjoinGen]
  exact (Units.val_mul (jUnit hmN) (jUnit hmN)⁻¹).symm.trans
    ((congrArg Units.val (mul_inv_cancel (jUnit hmN))).trans Units.val_one)

lemma hrel_aux (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    let C := mkChartBundle B pe
    let _ := C.fK; let _ := C.crOv; let _ := C.algOv
    algebraMap C.A_ov C.K (C.rFin W.aFin) =
      algebraMap C.A_ov C.K (C.rInf W.aInf) * (algebraMap C.A_ov C.K (C.rFin C.uFin)) ^ w := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  change ((projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN) W.aFin : _) :
        LOneK (pe * m) m hmN) =
      ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN) W.aInf : _) :
        LOneK (pe * m) m hmN) *
      ((projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)
        ((jUnit hmN).integralClosureAdjoinGen B.RLoc) : _) : LOneK (pe * m) m hmN) ^ w
  rw [projectiveLineNormalization.coe_finiteChartRestriction, projectiveLineNormalization.coe_infinityChartRestriction,
    projectiveLineNormalization.coe_finiteChartRestriction, Units.coe_integralClosureAdjoinGen]
  exact wRelFinInf W

/-- Specialized `chartGlueData` for `W : BaseCuspWeightForm B pe w`. -/
def chartGlueDataW (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
    TauCeti.ModulesGlueData (span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf))) :=
  let C := mkChartBundle B pe
  @chartGlueDataOfRel C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin C.crInf C.domInf C.icInf
    C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv C.fracOv
    C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w
    (hj_mul_aux B (pe := pe)) (hrel_aux B W)

lemma chartGlueDataW_qc_ft (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.crInf; let _ := C.crOv; have _ := C.openFin; have _ := C.openInf
    (chartGlueDataW B W).glued.IsQuasicoherent ∧ (chartGlueDataW B W).glued.IsFiniteType := by
  let C := mkChartBundle B pe; let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have haFin0 : @Ne C.A_fin W.aFin (@Zero.toOfNat0 C.A_fin C.crFin.toZero |>.ofNat) := by
    let _ := C.crFin
    exact fun h0 ↦ mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0 (W.haFin.symm.trans (congrArg Subtype.val h0))
  have haInf0 : @Ne C.A_inf W.aInf (@Zero.toOfNat0 C.A_inf C.crInf.toZero |>.ofNat) := by
    let _ := C.crInf
    exact fun h0 ↦ mfPow12DivE4_ne_zero hmN w W.F W.hF_q W.hF0 (W.haInf.symm.trans (congrArg Subtype.val h0))
  exact @chartGlueDataOfRel_qc_ft C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin C.crInf C.domInf C.icInf
    C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv C.fracOv
    C.noethFin C.noethInf C.rFin C.rInf C.hFin C.hInf C.uFin C.locFin C.uInf C.locInf C.openFin C.openInf
    W.aFin haFin0 W.aInf haInf0 (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W)

/-- Weight-`w` cusp sheaf `ℱ₀` on `yZero B (dvd_mul_left m pe)`. -/
def ℱ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (yZero B (dvd_mul_left m pe)).Modules :=
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv; have _ := C.openFin; have _ := C.openInf
  (Scheme.Modules.pushforward C.isoY0.inv).obj (chartGlueDataW B W).glued

instance isQuasicoherent_ℱ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (ℱ₀ B W).IsQuasicoherent := by
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
  have _ := C.openFin; have _ := C.openInf
  have _ : (chartGlueDataW B W).glued.IsQuasicoherent := (chartGlueDataW_qc_ft B W).1
  have _ : (chartGlueDataW B W).glued.IsFiniteType := (chartGlueDataW_qc_ft B W).2
  exact (isQuasicoherent_and_isFiniteType_pushforward_of_isFinite C.isoY0.inv (chartGlueDataW B W).glued).1

instance isFiniteType_ℱ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (ℱ₀ B W).IsFiniteType := by
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
  have _ := C.openFin; have _ := C.openInf
  have _ : (chartGlueDataW B W).glued.IsQuasicoherent := (chartGlueDataW_qc_ft B W).1
  have _ : (chartGlueDataW B W).glued.IsFiniteType := (chartGlueDataW_qc_ft B W).2
  exact (isQuasicoherent_and_isFiniteType_pushforward_of_isFinite C.isoY0.inv (chartGlueDataW B W).glued).2

/-- Global sections subgroup in `LOneK (pe * m)` corresponding to `ℱ₀ B W`. -/
def root12GlobalSubgroup (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    AddSubgroup (LOneK (pe * m) m (dvd_mul_left m pe)) :=
  let C := mkChartBundle B pe; let _ := C.fK
  let S := @root12InterAddSubgroup C.A_fin C.A_inf C.K
    C.crFin C.domFin C.icFin C.crInf C.domInf C.icInf C.fK C.algFin C.fracFin C.algInf C.fracInf W.aFin W.aInf
  { carrier := S.carrier, zero_mem' := S.zero_mem', add_mem' := S.add_mem', neg_mem' := S.neg_mem' }

/-- Additive identification `Γ(ℱ₀ B W, ⊤) ≃+ root12GlobalSubgroup B W`. -/
def ℱ₀_globalEquiv (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    Γ(ℱ₀ B W, ⊤) ≃+ root12GlobalSubgroup B W :=
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv; let _ := C.fK
  have _ := C.openFin; have _ := C.openInf
  let eTop : Γ(ℱ₀ B W, ⊤) ≃+ Γ((chartGlueDataW B W).glued, ⊤) :=
    ((chartGlueDataW B W).glued.presheaf.mapIso
      (eqToIso (Scheme.Hom.preimage_top C.isoY0.inv)).op).addCommGroupIsoToAddEquiv
  let e := @chartGlueDataOfRel_globalAddEquiv C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin
    C.crInf C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf
    C.algOv C.fracOv C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) C.openFin C.openInf
  let e' := eTop.trans e
  { toFun := fun x ↦ ⟨(e' x).1, (e' x).2⟩
    invFun := fun y ↦ e'.symm ⟨y.1, show (y.1 : C.K) ∈ _ from y.2⟩
    left_inv := fun x ↦ e'.symm_apply_apply x
    right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val
      (e'.apply_symm_apply ⟨y.1, show (y.1 : C.K) ∈ _ from y.2⟩))
    map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (e'.map_add x y)) }

lemma ℱ₀_globalEquiv_smul (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (hcop_pe : Nat.Coprime m pe) (W : BaseCuspWeightForm B pe w)
    (r : Γ(yZero B (dvd_mul_left m pe), ⊤)) (s : Γ(ℱ₀ B W, ⊤)) :
    (ℱ₀_globalEquiv B W (r • s) : LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (dvd_mul_left m pe) (yZeroGlobalSectionsEquiv B hcop_pe r) *
        (ℱ₀_globalEquiv B W s : LOneK (pe * m) m (dvd_mul_left m pe)) := by
  let C := mkChartBundle B pe; let hmN := dvd_mul_left m pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv; let _ := C.fK; let _ := C.algFin; let _ := C.algBaseFin
  have _ := C.openFin; have _ := C.openInf
  let eTop : Γ(ℱ₀ B W, ⊤) ≃+ Γ((chartGlueDataW B W).glued, ⊤) :=
    ((chartGlueDataW B W).glued.presheaf.mapIso
      (eqToIso (Scheme.Hom.preimage_top C.isoY0.inv)).op).addCommGroupIsoToAddEquiv
  have hsm_top : eTop (r • s) = C.isoY0.inv.appTop r • eTop s := by
    let D := (chartGlueDataW B W).glued
    let r₀ : Γ(colimit (span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf))),
        C.isoY0.inv ⁻¹ᵁ ⊤) := C.isoY0.inv.app ⊤ r
    let s₀ : Γ(D, C.isoY0.inv ⁻¹ᵁ ⊤) := s
    change D.presheaf.map (eqToHom (Scheme.Hom.preimage_top C.isoY0.inv).symm).op (r₀ • s₀) =
      C.isoY0.inv.appTop r • eTop s
    rw [D.map_smul]; congr 1
    let X := colimit (span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf)))
    have hmap : ∀ (f : (⊤ : X.Opens) ⟶ ⊤) (x : Γ(X, ⊤)), X.presheaf.map f.op x = x :=
      fun f x ↦ by
        rw [Subsingleton.elim f (𝟙 ⊤), CategoryTheory.op_id, CategoryTheory.Functor.map_id,
          ConcreteCategory.id_apply]
    exact hmap (eqToHom (Scheme.Hom.preimage_top C.isoY0.inv).symm) r₀
  let c := yZeroGlobalSectionsEquiv B hcop_pe r
  have hr_eq : r = (yZero B hmN ↘ Spec (.of B.RLoc)).appTop ((Scheme.ΓSpecIso (.of B.RLoc)).inv c) :=
    ((yZeroGlobalSectionsEquiv B hcop_pe).symm_apply_apply r).symm.trans (yZeroGlobalSectionsEquiv_symm_apply B hcop_pe c)
  have hc : (colimit.ι (span (Spec.map (CommRingCat.ofHom C.rFin))
        (Spec.map (CommRingCat.ofHom C.rInf))) .left).appTop (C.isoY0.inv.appTop r) =
      (Scheme.ΓSpecIso (.of C.A_fin)).inv (algebraMap B.RLoc C.A_fin c) := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hr_eq,
      ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc, C.ιFin_over,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]; rfl
  let e := @chartGlueDataOfRel_globalAddEquiv C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin
    C.crInf C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf
    C.algOv C.fracOv C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) C.openFin C.openInf
  have hmain := @chartGlueDataOfRel_globalAddEquiv_smul C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin
    C.crInf C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf
    C.algOv C.fracOv C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) C.openFin C.openInf (eTop s) (C.isoY0.inv.appTop r)
    (algebraMap B.RLoc C.A_fin c) hc
  change (e (eTop (r • s)) : C.K) = algebraMap C.A_fin C.K (algebraMap B.RLoc C.A_fin c) * (e (eTop s) : C.K)
  rw [hsm_top]; exact hmain

/-- Weight-`w` cusp sheaf `ℰ₀ := (yMidProj)_* ℱ₀` on `yMid B (dvd_mul_left m pe)`. -/
def ℰ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (yMid B (dvd_mul_left m pe)).Modules :=
  (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).obj (ℱ₀ B W)
instance isQuasicoherent_ℰ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (ℰ₀ B W).IsQuasicoherent :=
  (isQuasicoherent_and_isFiniteType_pushforward_of_isFinite (yMidProj B (dvd_mul_left m pe)) (ℱ₀ B W)).1
instance isFiniteType_ℰ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (ℰ₀ B W).IsFiniteType :=
  (isQuasicoherent_and_isFiniteType_pushforward_of_isFinite (yMidProj B (dvd_mul_left m pe)) (ℱ₀ B W)).2
/-- Additive identification `Γ(ℰ₀ B W, ⊤) ≃+ root12GlobalSubgroup B W`. -/
def ℰ₀_globalEquiv (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : Γ(ℰ₀ B W, ⊤) ≃+ root12GlobalSubgroup B W := ℱ₀_globalEquiv B W
lemma ℰ₀_globalEquiv_smul (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (hcop_pe : Nat.Coprime m pe) (W : BaseCuspWeightForm B pe w)
    (r : Γ(yMid B (dvd_mul_left m pe), ⊤)) (s : Γ(ℰ₀ B W, ⊤)) :
    (ℰ₀_globalEquiv B W (r • s) : LOneK (pe * m) m (dvd_mul_left m pe)) =
      rLocToLOneK B (dvd_mul_left m pe) (yMidGlobalSectionsEquiv B hcop_pe r) *
        (ℰ₀_globalEquiv B W s : LOneK (pe * m) m (dvd_mul_left m pe)) := by
  let hmN := dvd_mul_left m pe
  have hrm : yZeroGlobalSectionsEquiv B hcop_pe ((yMidProj B hmN).appTop r) = yMidGlobalSectionsEquiv B hcop_pe r := by
    let c := yMidGlobalSectionsEquiv B hcop_pe r
    have hr : r = (yMid B hmN ↘ Spec (.of B.RLoc)).appTop ((Scheme.ΓSpecIso (.of B.RLoc)).inv c) :=
      (yMidGlobalSectionsEquiv B hcop_pe).injective ((yMidGlobalSectionsEquiv B hcop_pe).apply_symm_apply _).symm
    change yZeroGlobalSectionsEquiv B hcop_pe ((yMidProj B hmN).appTop r) = c
    rw [hr, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, yMidProj_over,
      ← yZeroGlobalSectionsEquiv_symm_apply B hcop_pe c, (yZeroGlobalSectionsEquiv B hcop_pe).apply_symm_apply]
  rw [← hrm]; exact ℱ₀_globalEquiv_smul B hcop_pe W ((yMidProj B hmN).appTop r) s
end CuspModuleDefinition
end Lib.HilbertModularForms.Silliman.DegreeOne
