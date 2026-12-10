module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommCoherence
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLoc
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTarget
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwist
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZeroBase
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Full-Cusp Boundary Cover and Infinity-Chart Factorization (`g = 1`)

Constructs:
1. Full-cusp boundary cover `fullBdryRing`, `bdryToFullRingHom`, `q_bdry`, `M_full`, `e_qM`,
   `e_qM_hom_app_top` via `tildeRestrictScalarsIsoPushforward`.
2. `evFull`, `i_col_full`, `ptInf`, `p_bdry`, `cuspMor_comp_yZeroProj`,
   `iBdry_comp_yMidVeroneseProj`, `i_full_comp_colimInf_eq`.
3. Infinity-chart evaluation `φ_chart_full` and `φ_chart_full_app_top`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.InvariantQuotient TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FullBoundaryLift

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

abbrev fullBdryRing (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] : Type :=
  Gamma1CuspsUnram pe m → B.RLoc

def bdryToFullRingHom (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    bdryRing B pe →+* fullBdryRing B pe :=
  RingHom.pi fun z ↦ Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) (cuspOrbitProj pe m z)

def q_bdry (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    Spec (.of (fullBdryRing B pe)) ⟶ Spec (.of (bdryRing B pe)) :=
  Spec.map (CommRingCat.ofHom (bdryToFullRingHom B pe))

def M_full (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    (Spec (.of (fullBdryRing B pe))).Modules :=
  tilde (R := CommRingCat.of (fullBdryRing B pe))
    (ModuleCat.of (fullBdryRing B pe) (fullBdryRing B pe))

def tildePushforwardIsoOfSmul {R S M₁ M₂ : Type} [CommRing R] [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : R →+* S) (e : M₁ ≃+ M₂) (hsmul : ∀ (r : R) (x : M₁), e (φ r • x) = r • e x) :
    (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).obj
        (tilde (R := CommRingCat.of S) (ModuleCat.of S M₁)) ≅
      tilde (R := CommRingCat.of R) (ModuleCat.of R M₂) :=
  let N₁ := (ModuleCat.restrictScalars φ).obj (ModuleCat.of S M₁)
  let N₂ := ModuleCat.of R M₂
  let isoM : N₁ ≅ N₂ :=
    { hom := toModHom (A := CommRingCat.of R) (X := N₁) (Y := N₂)
        { toFun := e, map_add' := e.map_add, map_smul' := hsmul }
      inv := toModHom (A := CommRingCat.of R) (X := N₂) (Y := N₁)
        { toFun := e.symm, map_add' := e.symm.map_add,
          map_smul' := fun r y ↦ e.injective (by
            change e (e.symm (r • y)) = e (φ r • e.symm y)
            rw [hsmul, e.apply_symm_apply, e.apply_symm_apply]) }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦ e.symm_apply_apply x)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun y ↦ e.apply_symm_apply y) }
  (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) (ModuleCat.of S M₁)).symm ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso isoM

lemma tildePushforwardIsoOfSmul_inv_app_top {R S M₁ M₂ : Type} [CommRing R] [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : R →+* S) (e : M₁ ≃+ M₂) (hsmul : ∀ (r : R) (x : M₁), e (φ r • x) = r • e x) (y : M₂) :
    (tildePushforwardIsoOfSmul φ e hsmul).inv.val.app (.op ⊤)
        ((tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M₂) ⊤).hom y) =
      (tilde.toOpen (R := CommRingCat.of S) (ModuleCat.of S M₁) ⊤).hom (e.symm y) := by
  dsimp only [tildePushforwardIsoOfSmul, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
  erw [Scheme.Modules.Hom.comp_val_app_apply, tilde_map_val_app_toOpen]
  exact tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom φ) (ModuleCat.of S M₁) (e.symm y)

lemma tildePushforwardIsoOfSmul_hom_app_top {R S M₁ M₂ : Type} [CommRing R] [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : R →+* S) (e : M₁ ≃+ M₂) (hsmul : ∀ (r : R) (x : M₁), e (φ r • x) = r • e x) (x : M₁) :
    (tildePushforwardIsoOfSmul φ e hsmul).hom.val.app (.op ⊤)
        ((tilde.toOpen (R := CommRingCat.of S) (ModuleCat.of S M₁) ⊤).hom x) =
      (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M₂) ⊤).hom (e x) := by
  have h := tildePushforwardIsoOfSmul_inv_app_top φ e hsmul (e x)
  rw [e.symm_apply_apply] at h
  rw [← h]
  exact ConcreteCategory.congr_hom
    (congrArg (fun u ↦ u.val.app (.op ⊤)) (tildePushforwardIsoOfSmul φ e hsmul).inv_hom_id) _

def e_qM (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    (Scheme.Modules.pushforward (q_bdry B pe)).obj (M_full B pe) ≅ M_bdry B pe :=
  tildePushforwardIsoOfSmul (bdryToFullRingHom B pe)
    { toFun := fun f ↦ f, invFun := fun f ↦ f,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ bdryMod_ext fun _ ↦ rfl)

lemma e_qM_hom_app_top (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (f : fullBdryRing B pe) :
    (e_qM B pe).hom.val.app (.op ⊤)
        ((tilde.toOpen (R := CommRingCat.of (fullBdryRing B pe))
          (ModuleCat.of (fullBdryRing B pe) (fullBdryRing B pe)) ⊤).hom f) =
      (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom (f : bdryMod B pe) :=
  tildePushforwardIsoOfSmul_hom_app_top (bdryToFullRingHom B pe) _ _ f

def evFull {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    let C_b := mkChartBundle B pe; let _ := C_b.crInf
    C_b.A_inf →+* fullBdryRing B pe :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let C_b := mkChartBundle B pe; let _ := C_b.crInf
  RingHom.pi fun z ↦ (cuspEvalHom C hcop_pe z.rep z.hrep).toRingHom

def i_col_full {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    let C_b := mkChartBundle B pe; let _ := C_b.crInf
    Spec (.of (fullBdryRing B pe)) ⟶ Spec (.of C_b.A_inf) :=
  let C_b := mkChartBundle B pe; let _ := C_b.crInf
  Spec.map (CommRingCat.ofHom (evFull C hcop_pe))

def ptInf (B : RLocCyclotomicBridge p hm hcop E) :
    Spec (.of B.RLoc) ⟶ projectiveLine B.RLoc :=
  projectiveLine.polynomialPoint B.RLoc (RingHom.id B.RLoc) 1 0

def p_bdry (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    Spec (.of (bdryRing B pe)) ⟶ projectiveLine B.RLoc :=
  Spec.map (CommRingCat.ofHom (Pi.constRingHom (CuspOrbits pe m) B.RLoc)) ≫ ptInf B

lemma cuspMor_comp_yZeroProj {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    cuspMor C hcop_pe A hA10 ≫ yZeroProj B (dvd_mul_left m pe) = ptInf B := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
  dsimp only [cuspMor]
  rw [Category.assoc]
  have h1 : projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yZeroProj B hmN =
      projectiveLine.polynomialPoint B.RLoc
        (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) 1
        (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) := by
    change projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN = _
    rw [yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc]; rfl
  rw [h1, projectiveLine.SpecMap_polynomialPoint]
  have hu0 : (cuspEvalHom C hcop_pe A hA10).toRingHom
      (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) = 0 :=
    cuspEvalHom_uInf_eq_zero C hcop_pe A hA10
  have hcomp : (cuspEvalHom C hcop_pe A hA10).toRingHom.comp
      (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) =
      RingHom.id B.RLoc := by
    ext r; exact (cuspEvalHom C hcop_pe A hA10).commutes r
  rw [hu0, hcomp]; rfl

lemma iBdry_comp_yMidVeroneseProj {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    let hmN := dvd_mul_left m pe
    let _ : NeZero (vgMid B (pe * m)).D := ⟨(vgMid B (pe * m)).hD.ne'⟩
    iBdry C hcop_pe ≫ yMidVeroneseProj B hmN =
      p_bdry B pe ≫ (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
        (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B (pe * m)).D).inv ≫
        Proj.map (veroneseTGradedHom B (pe * m)) (irrelevant_le_map_veroneseTGradedHom B (pe * m)) := by
  let hmN := dvd_mul_left m pe
  have _ : NeZero (vgMid B (pe * m)).D := ⟨(vgMid B (pe * m)).hD.ne'⟩
  let F : CuspOrbits pe m → CommRingCat := fun _ ↦ CommRingCat.of B.RLoc
  let eZ := asIso (AlgebraicGeometry.sigmaSpec F)
  rw [← cancel_epi eZ.hom]
  refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
  have hi := AlgebraicGeometry.ι_sigmaSpec F c
  rw [show eZ.hom = AlgebraicGeometry.sigmaSpec F from rfl]
  simp only [← Category.assoc]
  rw [hi, cuspSectionMid_eq_specEval_comp_iBdry C hcop_pe c]
  have hR : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) c)) ≫
      p_bdry B pe = ptInf B := by
    rw [p_bdry, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom (RingHom.id B.RLoc)) ≫ ptInf B = _
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  rw [hR]
  simp only [Category.assoc]
  change cuspMor C hcop_pe c.rep c.hrep ≫ yMidProj B hmN ≫ yMidVeroneseProj B hmN = _
  rw [yMidProj_comp_yMidVeroneseProj_eq B hmN, ← Category.assoc,
    cuspMor_comp_yZeroProj C hcop_pe c.rep c.hrep]

lemma i_full_comp_colimInf_eq {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := C_b.openFin; have _ := C_b.openInf
    let colι := colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
      (Spec.map (CommRingCat.ofHom C_b.rInf))) .right
    (i_col_full C hcop_pe ≫ colι ≫ C_b.isoY0.inv ≫ yMidProj B hmN = q_bdry B pe ≫ iBdry C hcop_pe) ∧
    (i_col_full C hcop_pe ≫ colι ≫ νColim B = q_bdry B pe ≫ p_bdry B pe) := by
  extract_lets hmN C_b _ _ _ _ _ _ colι
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
  have hcol : colι ≫ C_b.isoY0.inv = projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) := by
    have hin : projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ C_b.isoY0.hom = colι :=
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_isoPushout_hom
    exact (congrArg (· ≫ C_b.isoY0.inv) hin.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) C_b.isoY0.hom_inv_id).trans (Category.comp_id _)))
  let F : Gamma1CuspsUnram pe m → CommRingCat := fun _ ↦ CommRingCat.of B.RLoc
  let eF := asIso (AlgebraicGeometry.sigmaSpec F)
  have hcomp_z (z : Gamma1CuspsUnram pe m) :
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gamma1CuspsUnram pe m ↦ B.RLoc) z)) ≫
        i_col_full C hcop_pe ≫ colι ≫ C_b.isoY0.inv = cuspMor C hcop_pe z.rep z.hrep := by
    have hsp : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gamma1CuspsUnram pe m ↦ B.RLoc) z)) ≫
        i_col_full C hcop_pe =
        Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe z.rep z.hrep).toRingHom) := by
      rw [i_col_full, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (colι ≫ C_b.isoY0.inv)) hsp).trans
      (congrArg (Spec.map (CommRingCat.ofHom (cuspEvalHom C hcop_pe z.rep z.hrep).toRingHom) ≫ ·) hcol))
  have hq_z (z : Gamma1CuspsUnram pe m) :
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gamma1CuspsUnram pe m ↦ B.RLoc) z)) ≫
        q_bdry B pe =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc)
        (cuspOrbitProj pe m z))) := by
    rw [q_bdry, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  constructor
  · rw [← cancel_epi eF.hom]; refine Limits.Sigma.hom_ext _ _ fun z ↦ ?_
    have hi := AlgebraicGeometry.ι_sigmaSpec F z
    rw [← Category.assoc, ← Category.assoc, show eF.hom = AlgebraicGeometry.sigmaSpec F from rfl, hi]
    calc _ = (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B.RLoc) z)) ≫
            i_col_full C hcop_pe ≫ colι ≫ C_b.isoY0.inv) ≫ yMidProj B hmN := by simp only [Category.assoc]
      _ = cuspMor C hcop_pe z.rep z.hrep ≫ yMidProj B hmN := by rw [hcomp_z z]
      _ = cuspSectionMid C hcop_pe (cuspOrbitProj pe m z) := cuspMor_comp_yMidProj C hcop_pe hpe z
      _ = Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B.RLoc) (cuspOrbitProj pe m z))) ≫
            iBdry C hcop_pe := (cuspSectionMid_eq_specEval_comp_iBdry C hcop_pe _).symm
      _ = _ := by rw [← hq_z z, Category.assoc, ← hi, Category.assoc]
  · rw [← cancel_epi eF.hom]; refine Limits.Sigma.hom_ext _ _ fun z ↦ ?_
    have hi := AlgebraicGeometry.ι_sigmaSpec F z
    rw [← Category.assoc, ← Category.assoc, show eF.hom = AlgebraicGeometry.sigmaSpec F from rfl, hi]
    have hR : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc)
        (cuspOrbitProj pe m z))) ≫ p_bdry B pe = ptInf B := by
      rw [p_bdry, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom (RingHom.id B.RLoc)) ≫ ptInf B = _
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    calc _ = (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ B.RLoc) z)) ≫
            i_col_full C hcop_pe ≫ colι ≫ C_b.isoY0.inv) ≫ yZeroProj B hmN := by
            dsimp only [νColim, colimIsoY0Inv, C_b]; simp only [Category.assoc]; rfl
      _ = cuspMor C hcop_pe z.rep z.hrep ≫ yZeroProj B hmN := by rw [hcomp_z z]
      _ = ptInf B := cuspMor_comp_yZeroProj C hcop_pe z.rep z.hrep
      _ = _ := by rw [← hR, ← hq_z z, Category.assoc, ← hi, Category.assoc]

def tildeRoot12PushforwardHom {A K S : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing S]
    (ev : A →+* S) (aInf : A) (f : root12Submodule A K aInf →+ S)
    (hsmul : ∀ (a : A) (x : root12Submodule A K aInf), f (a • x) = ev a * f x) :
    tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K aInf)) ⟶
      (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ev))).obj
        (tilde (R := CommRingCat.of S) (ModuleCat.of S S)) :=
  let M_src := ModuleCat.of A (root12Submodule A K aInf)
  let M_tgt := (ModuleCat.restrictScalars ev).obj (ModuleCat.of S S)
  let f_lin : M_src ⟶ M_tgt :=
    toModHom (A := CommRingCat.of A) (X := M_src) (Y := M_tgt)
      { toFun := f, map_add' := f.map_add, map_smul' := hsmul }
  (tilde.functor (CommRingCat.of A)).map f_lin ≫
    (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom ev) (ModuleCat.of S S)).hom

lemma tildeRoot12PushforwardHom_app_top {A K S : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CommRing S]
    (ev : A →+* S) (aInf : A) (f : root12Submodule A K aInf →+ S)
    (hsmul : ∀ (a : A) (x : root12Submodule A K aInf), f (a • x) = ev a * f x)
    (x : root12Submodule A K aInf) :
    (tildeRoot12PushforwardHom ev aInf f hsmul).val.app (.op ⊤) (chartTopEquiv A (K := K) aInf x) =
      (tilde.toOpen (R := CommRingCat.of S) (ModuleCat.of S S) ⊤).hom (f x) := by
  dsimp only [tildeRoot12PushforwardHom]
  erw [Scheme.Modules.Hom.comp_val_app_apply, tilde_map_val_app_toOpen]
  exact tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom ev) (ModuleCat.of S S) (f x)

def φ_chart_full {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    (chartGlueDataW B W).obj .right ⟶
      (Scheme.Modules.pushforward (i_col_full C hcop_pe)).obj (M_full B pe) :=
  let C_b := mkChartBundle B pe
  let _ := C_b.crInf; let _ := C_b.domInf; let _ := C_b.icInf
  let _ := C_b.fK; let _ := C_b.algInf; let _ := C_b.fracInf
  @tildeRoot12PushforwardHom C_b.A_inf C_b.K (fullBdryRing B pe) C_b.crInf C_b.domInf C_b.icInf
    C_b.fK C_b.algInf C_b.fracInf inferInstance (evFull C hcop_pe) W.aInf
    { toFun := fun x z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z x
      map_zero' := funext fun z ↦ (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z).map_zero
      map_add' := fun x y ↦ funext fun z ↦
        (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z).map_add x y }
    (fun a x ↦ funext fun z ↦
      cuspConstTermHom_smul_aInf C hcop_pe hpe hw_odd hw13 W z x (a • x) a (Submodule.coe_smul a x))

lemma φ_chart_full_app_top {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w)
    (x : let C_b := mkChartBundle B pe
      let _ := C_b.crInf; let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.fK
      let _ := C_b.algInf; let _ := C_b.fracInf
      root12Submodule C_b.A_inf C_b.K W.aInf) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.fK
    let _ := C_b.algInf; let _ := C_b.fracInf
    (φ_chart_full C hcop_pe hpe hw_odd hw13 W).val.app (.op ⊤)
        (chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf x) =
      (tilde.toOpen (R := CommRingCat.of (fullBdryRing B pe))
        (ModuleCat.of (fullBdryRing B pe) (fullBdryRing B pe)) ⊤).hom
        (fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z x) :=
  let C_b := mkChartBundle B pe
  @tildeRoot12PushforwardHom_app_top C_b.A_inf C_b.K (fullBdryRing B pe) C_b.crInf C_b.domInf
    C_b.icInf C_b.fK C_b.algInf C_b.fracInf inferInstance (evFull C hcop_pe) W.aInf _ _ x

end FullBoundaryLift

end Lib.HilbertModularForms.Silliman.DegreeOne
