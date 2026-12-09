module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveBase
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# `(ZMod N)ˣ`-Action on `Y₀`, Invariance of `ν₀`, and Cusp Sections (`g = 1`)

Constructs:
1. `yZeroAut : (ZMod N)ˣ →* Aut (yZero B hmN)` gluing `gActionFinChart` and `gActionInfChart`.
2. `yZeroAut_comp_yZeroProj`: `(yZeroAut B hmN g).asIso.hom ≫ yZeroProj B hmN = yZeroProj B hmN`.
3. `cuspMor C hcop_pe A hA10 : Spec (.of B.RLoc) ⟶ yZero B hmN`, `cuspMor_over`,
   `isClosedImmersion_cuspMor`, and `cuspMor_comp_yZeroAut`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing
  TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section YZeroActionAndCusps

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def yZeroActHom_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    [Algebra B.RLoc (LOneK N m hmN)] (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (a : (ZMod N)ˣ) :
    projectiveLineNormalization B.RLoc (jUnit hmN) ⟶
      projectiveLineNormalization B.RLoc (jUnit hmN) :=
  let ιFin := projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)
  let ιInf := projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)
  let rFin := CommRingCat.ofHom
    (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)).toRingHom
  let rInf := CommRingCat.ofHom
    (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)).toRingHom
  let fFin := gActionIntegralEquiv_aux B hmN halg {(jUnit hmN : LOneK N m hmN)} (hS_fin hmN) a
  let fInf := gActionIntegralEquiv_aux B hmN halg
    {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) a
  let fOv := gActionIntegralEquiv_aux B hmN halg
    {(jUnit hmN : LOneK N m hmN), ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_ov hmN) a
  (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).desc
    (Spec.map (CommRingCat.ofHom fFin.toRingHom) ≫ ιFin)
    (Spec.map (CommRingCat.ofHom fInf.toRingHom) ≫ ιInf) (by
    have hF : rFin ≫ CommRingCat.ofHom fOv.toRingHom =
        CommRingCat.ofHom fFin.toRingHom ≫ rFin :=
      CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
        apply Subtype.ext
        dsimp only [rFin]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
        rw [projectiveLineNormalization.coe_finiteChartRestriction]
        change gActionLOneK hmN a
            ((projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN) x :
              LOneK N m hmN)) =
          gActionLOneK hmN a (x : LOneK N m hmN)
        rw [projectiveLineNormalization.coe_finiteChartRestriction]
    have hI : rInf ≫ CommRingCat.ofHom fOv.toRingHom =
        CommRingCat.ofHom fInf.toRingHom ≫ rInf :=
      CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
        apply Subtype.ext
        dsimp only [rInf]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
        rw [projectiveLineNormalization.coe_infinityChartRestriction]
        change gActionLOneK hmN a
            ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN) x :
              LOneK N m hmN)) =
          gActionLOneK hmN a (x : LOneK N m hmN)
        rw [projectiveLineNormalization.coe_infinityChartRestriction]
    calc Spec.map rFin ≫ Spec.map (CommRingCat.ofHom fFin.toRingHom) ≫ ιFin
        = (Spec.map rFin ≫ Spec.map (CommRingCat.ofHom fFin.toRingHom)) ≫ ιFin := by
          rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom fFin.toRingHom ≫ rFin) ≫ ιFin := by
          rw [← Spec.map_comp]
      _ = Spec.map (rFin ≫ CommRingCat.ofHom fOv.toRingHom) ≫ ιFin := by
          rw [hF]
      _ = Spec.map (CommRingCat.ofHom fOv.toRingHom) ≫ Spec.map rFin ≫ ιFin := by
          rw [Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom fOv.toRingHom) ≫ Spec.map rInf ≫ ιInf := by
          rw [projectiveLineNormalization.condition]
      _ = Spec.map (rInf ≫ CommRingCat.ofHom fOv.toRingHom) ≫ ιInf := by
          rw [← Category.assoc, ← Spec.map_comp]
      _ = Spec.map (CommRingCat.ofHom fInf.toRingHom ≫ rInf) ≫ ιInf := by
          rw [hI]
      _ = Spec.map rInf ≫ Spec.map (CommRingCat.ofHom fInf.toRingHom) ≫ ιInf := by
          rw [Spec.map_comp, Category.assoc])

private lemma yZeroActHom_aux_one (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    yZeroActHom_aux B hmN halg 1 = 𝟙 _ := by
  dsimp only [yZeroActHom_aux]
  refine (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).hom_ext ?_ ?_
  · rw [(projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc, Category.comp_id]
    have hid : CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg {(jUnit hmN : LOneK N m hmN)}
        (hS_fin hmN) 1).toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext <| RingHom.ext fun x ↦
        gActionIntegralEquiv_aux_one B hmN halg _ (hS_fin hmN) x
    rw [hid, Spec.map_id, Category.id_comp]
  · rw [(projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc, Category.comp_id]
    have hid : CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
        {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) 1).toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext <| RingHom.ext fun x ↦
        gActionIntegralEquiv_aux_one B hmN halg _ (hS_inf hmN) x
    rw [hid, Spec.map_id, Category.id_comp]

private lemma yZeroActHom_aux_mul (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) (a b : (ZMod N)ˣ) :
    yZeroActHom_aux B hmN halg (a * b) =
      yZeroActHom_aux B hmN halg b ≫ yZeroActHom_aux B hmN halg a := by
  dsimp only [yZeroActHom_aux]
  refine (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).hom_ext ?_ ?_
  · rw [(projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc, ← Category.assoc,
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc, Category.assoc,
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc,
      ← Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {(jUnit hmN : LOneK N m hmN)} (hS_fin hmN) a).toRingHom ≫
        CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {(jUnit hmN : LOneK N m hmN)} (hS_fin hmN) b).toRingHom =
        CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {(jUnit hmN : LOneK N m hmN)} (hS_fin hmN) (a * b)).toRingHom :=
      CommRingCat.hom_ext <| RingHom.ext fun x ↦
        (gActionIntegralEquiv_aux_mul B hmN halg _ (hS_fin hmN) a b x).symm
    rw [hcomp]
  · rw [(projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc, ← Category.assoc,
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc, Category.assoc,
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc,
      ← Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) a).toRingHom ≫
        CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) b).toRingHom =
        CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) (a * b)).toRingHom :=
      CommRingCat.hom_ext <| RingHom.ext fun x ↦
        (gActionIntegralEquiv_aux_mul B hmN halg _ (hS_inf hmN) a b x).symm
    rw [hcomp]

/-- Left `(ZMod N)ˣ`-action on `yZero B hmN` fixing `yZeroProj B hmN`. -/
def yZeroAut (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    (ZMod N)ˣ →* Aut (yZero B hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  { toFun := fun g ↦
      { asIso :=
          { hom := yZeroActHom_aux B hmN rfl g
            inv := yZeroActHom_aux B hmN rfl g⁻¹
            hom_inv_id := by rw [← yZeroActHom_aux_mul, inv_mul_cancel, yZeroActHom_aux_one]
            inv_hom_id := by rw [← yZeroActHom_aux_mul, mul_inv_cancel, yZeroActHom_aux_one] } }
    map_one' := by
      ext1; apply Iso.ext
      exact yZeroActHom_aux_one B hmN rfl
    map_mul' := fun g h ↦ by
      ext1; apply Iso.ext
      exact yZeroActHom_aux_mul B hmN rfl g h }

theorem yZeroAut_comp_yZeroProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (g : (ZMod N)ˣ) :
    (yZeroAut B hmN g).asIso.hom ≫ yZeroProj B hmN = yZeroProj B hmN := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  change yZeroActHom_aux B hmN rfl g ≫ yZeroProj_aux B hmN = yZeroProj_aux B hmN
  refine (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).hom_ext ?_ ?_
  · rw [← Category.assoc]
    dsimp only [yZeroActHom_aux]
    rw [(projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc, Category.assoc,
      yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc,
      yZeroToProjFin_aux, projectiveLine.SpecMap_polynomialPoint]
    let fFin := gActionIntegralEquiv_aux B hmN rfl {(jUnit hmN : LOneK N m hmN)} (hS_fin hmN) g
    have hcomp : fFin.toRingEquiv.toRingHom.comp
        (algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))) =
        algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
      RingHom.ext fun r ↦ fFin.commutes r
    have hj : fFin ((jUnit hmN).integralClosureAdjoinGen B.RLoc) =
        (jUnit hmN).integralClosureAdjoinGen B.RLoc := Subtype.ext (by
      change gActionLOneK hmN g ((jUnit hmN).integralClosureAdjoinGen B.RLoc : LOneK N m hmN) = _
      rw [Units.coe_integralClosureAdjoinGen]
      exact gActionLOneK_fixes_jLOneK hmN g)
    change projectiveLine.polynomialPoint B.RLoc
        (fFin.toRingEquiv.toRingHom.comp (algebraMap B.RLoc _)) 0
        (fFin ((jUnit hmN).integralClosureAdjoinGen B.RLoc)) = _
    rw [hcomp, hj]
  · rw [← Category.assoc]
    dsimp only [yZeroActHom_aux]
    rw [(projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc, Category.assoc,
      yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc,
      yZeroToProjInf_aux, projectiveLine.SpecMap_polynomialPoint]
    let fInf := gActionIntegralEquiv_aux B hmN rfl
      {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) g
    have hcomp : fInf.toRingEquiv.toRingHom.comp
        (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) =
        algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      RingHom.ext fun r ↦ fInf.commutes r
    have hj : fInf (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) =
        ((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc := Subtype.ext (by
      change gActionLOneK hmN g (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc : LOneK N m hmN) = _
      rw [Units.coe_integralClosureAdjoinGen]
      exact gActionLOneK_fixes_jUnit_inv hmN g)
    change projectiveLine.polynomialPoint B.RLoc
        (fInf.toRingEquiv.toRingHom.comp (algebraMap B.RLoc _)) 1
        (fInf (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc)) = _
    rw [hcomp, hj]

/-- Cusp section `Spec (.of B.RLoc) ⟶ yZero B hmN` at `A ∈ SL(2, ℤ)` with `pe ∣ A 1 0`. -/
def cuspMor {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    Spec (.of B.RLoc) ⟶ yZero B (dvd_mul_left m pe) :=
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe A hA10).toRingHom) ≫
    projectiveLineNormalization.ιInfinity B.RLoc (jUnit (dvd_mul_left m pe))

theorem cuspMor_over {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    cuspMor C hcop_pe A hA10 ≫ (yZero B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) = 𝟙 _ := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  rw [cuspMor, Category.assoc, projectiveLineNormalization.ιInfinity_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hid : ((cuspEvalHom C hcop_pe A hA10).toRingHom.comp
      (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (dvd_mul_left m pe))))) = RingHom.id B.RLoc :=
    RingHom.ext fun r ↦ (cuspEvalHom C hcop_pe A hA10).commutes r
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

instance isSeparated_yZero (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsSeparated (yZero B hmN ↘ Spec (.of B.RLoc)) := by
  rw [← yZeroProj_over B hmN]
  exact MorphismProperty.comp_mem @IsSeparated _ _ inferInstance inferInstance

instance isClosedImmersion_cuspMor {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    IsClosedImmersion (cuspMor C hcop_pe A hA10) :=
  (cuspMor C hcop_pe A hA10).isClosedImmersion_of_comp_eq_id (cuspMor_over C hcop_pe A hA10)

private lemma ιInfinity_comp_yZeroActHom_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) (a : (ZMod N)ˣ) :
    projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yZeroActHom_aux B hmN halg a =
      Spec.map (CommRingCat.ofHom (gActionIntegralEquiv_aux B hmN halg
          {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) a).toRingHom) ≫
        projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) :=
  (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc _ _ _

theorem cuspMor_comp_yZeroAut {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A γ : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) {g : (ZMod (pe * m))ˣ}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ =
      diagSL (pe * m) g) :
    cuspMor C hcop_pe A hA10 ≫ (yZeroAut B (dvd_mul_left m pe) g).asIso.hom =
      cuspMor C hcop_pe (γ * A) (dvd_left_mul_diagSL hA10 hγ) := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  rw [cuspMor, Category.assoc]
  change Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe A hA10).toRingHom) ≫
      (projectiveLineNormalization.ιInfinity B.RLoc (jUnit (dvd_mul_left m pe)) ≫
        yZeroActHom_aux B (dvd_mul_left m pe) rfl g) = _
  rw [ιInfinity_comp_yZeroActHom_aux, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp : ((cuspEvalHom C hcop_pe A hA10).toRingHom.comp
      (gActionIntegralEquiv_aux B (dvd_mul_left m pe) rfl
        {((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ :
          (LOneK (pe * m) m (dvd_mul_left m pe))ˣ).1}
        (hS_inf (dvd_mul_left m pe)) g).toRingHom) =
      (cuspEvalHom C hcop_pe (γ * A) (dvd_left_mul_diagSL hA10 hγ)).toRingHom :=
    RingHom.ext fun x ↦ cuspEvalHom_gActionInfChart C hcop_pe A γ hA10 hγ x
  rw [hcomp, cuspMor]

end YZeroActionAndCusps

end Lib.HilbertModularForms.Silliman.DegreeOne
