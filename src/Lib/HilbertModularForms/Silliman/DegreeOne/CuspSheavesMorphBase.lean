module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquiv
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquivAct
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import Mathlib.Tactic.Lemma

/-!
# Infinity-Chart Section Extraction `secToInf` (`g = 1`)

Constructs:
1. `infInvToAInf : A_inf_inv B pe →+* C_b.A_inf` and `colimInf_comp_isoY0_comp_yMidProj`.
2. Infinity chart section extractor
   `secToInf : Γ((restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) →+ root12Submodule C_b.A_inf K W.aInf`,
   with scalar action (`secToInf_smul`), global compatibility (`secToInf_restrict_global`), and
   `(ZMod (pe * m))ˣ`-equivariance (`secToInf_act`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup MonoidalCategory MulOpposite Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.ModularForm
  TauCeti.RiemannSurface TopologicalSpace UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfSectionAndMorphBase

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def infInvToAInf (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    A_inf_inv B pe →+* projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  (eInfRing B hmN).toRingHom.comp (FixedPoints.subring _ _).subtype

lemma colimInf_comp_isoY0_comp_yMidProj (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ)
    [NeZero pe] :
    let hmN := dvd_mul_left m pe
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := C_b.openFin; have _ := C_b.openInf
    colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
        (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ≫
        C_b.isoY0.inv ≫ yMidProj B hmN =
      Spec.map (CommRingCat.ofHom (infInvToAInf B pe)) ≫ j_inf B pe := by
  extract_lets hmN C_b _ _ _ _
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
  have hcol : colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
        (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ≫ C_b.isoY0.inv =
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) := by
    have hin : projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ C_b.isoY0.hom =
        colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
          (Spec.map (CommRingCat.ofHom C_b.rInf))) .right :=
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_isoPushout_hom
    exact (congrArg (· ≫ C_b.isoY0.inv) hin.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) C_b.isoY0.hom_inv_id).trans (Category.comp_id _)))
  have hsp : Spec.map (CommRingCat.ofHom (infInvToAInf B pe)) ≫ j_inf B pe =
      ((eInfSpecIso B hmN).hom ≫
        AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ) ≫
        chartι (yZeroAut B hmN) (T_inf B hmN) := by
    dsimp only [infInvToAInf, j_inf]
    rw [← specMap_eInfRing B hmN, AffineInvariantQuotient.projection_def, ← Spec.map_comp]; rfl
  have h3 : ((eInfSpecIso B hmN).hom ≫ (T_inf B hmN).property.1.fromSpec) ≫ yMidProj B hmN =
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yMidProj B hmN :=
    congrArg (· ≫ yMidProj B hmN) (eInfSpecIso_hom_fromSpec B hmN)
  have h4 : (eInfSpecIso B hmN).hom ≫ (T_inf B hmN).property.1.fromSpec ≫ yMidProj B hmN =
      ((eInfSpecIso B hmN).hom ≫ AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ) ≫
        chartι (yZeroAut B hmN) (T_inf B hmN) :=
    (congrArg ((eInfSpecIso B hmN).hom ≫ ·)
      (fromSpec_projection (hasInvariantAffineCover_yZero B hmN) (T_inf B hmN))).trans (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ yMidProj B hmN) hcol).trans
    (h3.symm.trans ((Category.assoc _ _ _).trans (h4.trans hsp.symm))))

lemma infGluedOpen_eq_top (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
        (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ⁻¹ᵁ
      C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤) = ⊤ := by
  extract_lets hmN C_b _ _ _
  refine top_unique fun z _ ↦ ?_
  have hz : (yMidProj B hmN).base (C_b.isoY0.inv.base ((colimit.ι (span
        (Spec.map (CommRingCat.ofHom C_b.rFin))
        (Spec.map (CommRingCat.ofHom C_b.rInf))) .right).base z)) =
      (j_inf B pe).base ((Spec.map (CommRingCat.ofHom (infInvToAInf B pe))).base z) :=
    congrArg (fun f ↦ f.base z) (colimInf_comp_isoY0_comp_yMidProj B pe)
  change (yMidProj B hmN).base (C_b.isoY0.inv.base ((colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
    (Spec.map (CommRingCat.ofHom C_b.rInf))) .right).base z)) ∈ (j_inf B pe ''ᵁ ⊤).1
  rw [hz]; exact ⟨(Spec.map (CommRingCat.ofHom (infInvToAInf B pe))).base z, trivial, rfl⟩

def secToInf {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) →+
      (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf) := by
  let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.crInf; let _ := C_b.domInf
  let _ := C_b.icInf; let _ := C_b.crOv; let _ := C_b.domOv; let _ := C_b.icOv; let _ := C_b.fK; let _ := C_b.algFin; let _ := C_b.fracFin
  let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv; let _ := C_b.fracOv; have _ := C_b.openFin; have _ := C_b.openInf
  let D := chartGlueDataW B W; let hopen := infGluedOpen_eq_top B pe
  let U_gl : (colimit (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf)))).Opens :=
    C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)
  let f₁ : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) →+ Γ(D.glued, U_gl) :=
    (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom).hom
  let f₂ : Γ(D.glued, U_gl) →+ Γ(D.obj .right, colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
      (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ⁻¹ᵁ U_gl) := ((D.π .right).app _).hom
  let f₃ : Γ(D.obj .right, colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
      (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ⁻¹ᵁ U_gl) →+ Γ(D.obj .right, ⊤) :=
    ((D.obj .right).presheaf.map (eqToHom hopen.symm).op).hom
  exact (chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).symm.toAddMonoidHom.comp (f₃.comp (f₂.comp f₁))

private lemma infInv_fg_app (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (r : A_inf_inv B pe) :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let fg := colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
      (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ≫ C_b.isoY0.inv ≫ yMidProj B hmN
    let r_j := ((j_inf B pe).appIso ⊤).inv ((Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv r)
    ((Spec (.of C_b.A_inf)).presheaf.map (eqToHom (infGluedOpen_eq_top B pe).symm).op)
        (fg.app (j_inf B pe ''ᵁ ⊤) r_j) =
      (Scheme.ΓSpecIso (.of C_b.A_inf)).inv (infInvToAInf B pe r) := by
  extract_lets hmN C_b _ _ _ _ _ fg r_j
  let r_inv := (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv r
  have ha' := ConcreteCategory.congr_hom (IsOpenImmersion.app_eq_appIso_inv_app_of_comp_eq
    (Spec.map (CommRingCat.ofHom (infInvToAInf B pe))) (j_inf B pe) fg (colimInf_comp_isoY0_comp_yMidProj B pe) ⊤) r_inv
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at ha'
  have hs : (Spec.map (CommRingCat.ofHom (infInvToAInf B pe))).app ⊤ r_inv =
      (Scheme.ΓSpecIso (.of C_b.A_inf)).inv (infInvToAInf B pe r) := by
    change (Spec.map (CommRingCat.ofHom (infInvToAInf B pe))).appTop r_inv = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
  exact ha'.symm.trans hs

private lemma pf_smul {X Y : Scheme.{0}} (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens) (r : Γ(Y, U)) (x : Γ(M, f ⁻¹ᵁ U)) :
    @HSMul.hSMul Γ(Y, U) Γ((Scheme.Modules.pushforward f).obj M, U) Γ((Scheme.Modules.pushforward f).obj M, U) _ r x = f.app U r • x := rfl

lemma secToInf_smul {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (r : A_inf_inv B pe) (u : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤)) :
    let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    (secToInf W (((Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv r) • u) : LOneK (pe * m) m hmN) =
      algebraMap (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) (LOneK (pe * m) m hmN) (infInvToAInf B pe r) *
        (secToInf W u : LOneK (pe * m) m hmN) := by
  extract_lets hmN _ _ _; let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv; let _ := C_b.domInf; let _ := C_b.icInf
  let _ := C_b.fK; let _ := C_b.algInf; let _ := C_b.fracInf; have _ := C_b.openFin; have _ := C_b.openInf
  let D := chartGlueDataW B W; let eR := chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf
  let r_inv := (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv r
  let r_j : Γ(yMid B hmN, j_inf B pe ''ᵁ ⊤) := ((j_inf B pe).appIso ⊤).inv r_inv
  let hopen := infGluedOpen_eq_top B pe; have hcomp := infInv_fg_app B pe r
  have hsm : ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (r_inv • u) = r_j • ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u :=
    Scheme.Modules.smul_restrictAppIso_hom_apply (f := j_inf B pe) (ℰ₀ B W) ⊤ r_inv u
  let u₀_r : Γ(ℰ₀ B W, j_inf B pe ''ᵁ ⊤) := ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u
  let U_gl : (colimit (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf)))).Opens :=
    C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)
  let u₁ : Γ(D.glued, U_gl) := u₀_r
  let u₂ : Γ(D.obj .right, ⊤) := (D.obj .right).presheaf.map (eqToHom hopen.symm).op ((D.π .right).app U_gl u₁)
  have hpi : (D.obj .right).presheaf.map (eqToHom hopen.symm).op
      ((D.π .right).app U_gl (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (r_inv • u))) =
      ((Scheme.ΓSpecIso (.of C_b.A_inf)).inv (infInvToAInf B pe r)) • u₂ := by
    let fg := colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ≫
      C_b.isoY0.inv ≫ yMidProj B hmN
    let r₁ : Γ(yZero B hmN, yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) := (yMidProj B hmN).app (j_inf B pe ''ᵁ ⊤) r_j
    let r₂ : Γ(colimit (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))), U_gl) :=
      C_b.isoY0.inv.app (yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) r₁
    have hsm0 : ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (r_inv • u) = r₂ • u₁ := by
      rw [hsm]; exact (pf_smul (yMidProj B hmN) (ℱ₀ B W) (j_inf B pe ''ᵁ ⊤) r_j _).trans
        (pf_smul C_b.isoY0.inv D.glued (yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) r₁ u₁)
    have hsm1 : (D.π .right).app U_gl (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (r_inv • u)) =
        r₂ • ((D.π .right).app U_gl u₁) :=
      (congrArg ((D.π .right).app U_gl) hsm0).trans ((D.π .right).app_smul r₂ u₁)
    have hsm2 : (D.obj .right).presheaf.map (eqToHom hopen.symm).op
        ((D.π .right).app U_gl (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (r_inv • u))) =
        ((Spec (.of C_b.A_inf)).presheaf.map (eqToHom hopen.symm).op (fg.app (j_inf B pe ''ᵁ ⊤) r_j)) • u₂ := by
      let colι := colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
        (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right
      let s_r : Γ(D.obj .right, colι ⁻¹ᵁ U_gl) := (D.π .right).app U_gl u₁
      have hpr : (r₂ • ((D.π .right).app U_gl u₁) : Γ(D.obj .right, colι ⁻¹ᵁ U_gl)) = (colι.app U_gl r₂) • s_r :=
        pf_smul colι (D.obj .right) U_gl r₂ s_r
      have hopen' : colι ⁻¹ᵁ U_gl = ⊤ := hopen
      have hms : (D.obj .right).presheaf.map (eqToHom hopen'.symm).op ((colι.app U_gl r₂) • s_r) =
          ((Spec (.of C_b.A_inf)).presheaf.map (eqToHom hopen'.symm).op (colι.app U_gl r₂)) • u₂ :=
        (D.obj .right).map_smul _ _ _
      have hfg : ((Spec (.of C_b.A_inf)).presheaf.map (eqToHom hopen'.symm).op (colι.app U_gl r₂)) • u₂ =
          ((Spec (.of C_b.A_inf)).presheaf.map (eqToHom hopen.symm).op (fg.app (j_inf B pe ''ᵁ ⊤) r_j)) • u₂ := by
        congr 1
      exact (congrArg ((D.obj .right).presheaf.map (eqToHom hopen.symm).op) hsm1).trans
        ((congrArg ((D.obj .right).presheaf.map (eqToHom hopen'.symm).op) hpr).trans (hms.trans hfg))
    exact hsm2.trans (congrArg (fun x : Γ(Spec (.of C_b.A_inf), ⊤) ↦ x • u₂) hcomp)
  let rA : C_b.A_inf := infInvToAInf B pe r
  let s₁ : root12Submodule C_b.A_inf C_b.K W.aInf := secToInf W (r_inv • u)
  let s₂ : root12Submodule C_b.A_inf C_b.K W.aInf := secToInf W u
  have hm : s₁ = rA • s₂ := by
    apply eR.injective
    have h1 : eR s₁ = (D.obj .right).presheaf.map (eqToHom hopen.symm).op
        ((D.π .right).app U_gl (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (r_inv • u))) := eR.apply_symm_apply _
    have h2 : eR s₂ = u₂ := eR.apply_symm_apply _
    have h3 := (tilde.toOpen (R := CommRingCat.of C_b.A_inf) (ModuleCat.of C_b.A_inf (root12Submodule C_b.A_inf C_b.K W.aInf)) ⊤).hom.map_smul rA s₂
    have h4 : (rA : CommRingCat.of C_b.A_inf) • (tilde.toOpen (R := CommRingCat.of C_b.A_inf) _ ⊤).hom s₂ =
        ((Scheme.ΓSpecIso (.of C_b.A_inf)).inv rA : Γ(Spec (.of C_b.A_inf), ⊤)) • u₂ := by
      have h2' : (tilde.toOpen (R := CommRingCat.of C_b.A_inf) _ ⊤).hom s₂ = u₂ := h2
      rw [h2']; exact ModuleCat.restrictScalars.smul_def (Scheme.ΓSpecIso (.of C_b.A_inf)).inv.hom _ u₂
    exact h1.trans (hpi.trans (h4.symm.trans h3.symm))
  exact (congrArg (fun x : root12Submodule C_b.A_inf C_b.K W.aInf ↦ (x : C_b.K)) hm).trans ((Submodule.coe_smul rA s₂).trans (Algebra.smul_def rA (s₂ : C_b.K)))

lemma secToInf_restrict_global {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (s : Γ(ℰ₀ B W, ⊤)) :
    let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    (secToInf W (((Scheme.Modules.restrictAdjunction (j_inf B pe)).unit.app (ℰ₀ B W)).app ⊤ s) : LOneK (pe * m) m hmN) =
      (ℰ₀_globalEquiv B W s : LOneK (pe * m) m hmN) := by
  extract_lets hmN _ _ _; let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.crInf; let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.crOv; let _ := C_b.domOv; let _ := C_b.icOv; let _ := C_b.fK
  let _ := C_b.algFin; let _ := C_b.fracFin; let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv; let _ := C_b.fracOv; have _ := C_b.openFin; have _ := C_b.openInf
  let D := chartGlueDataW B W; let hopen := infGluedOpen_eq_top B pe
  let U_gl : (colimit (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf)))).Opens := C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)
  let eTop : Γ(ℱ₀ B W, ⊤) ≃+ Γ(D.glued, ⊤) := (D.glued.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top C_b.isoY0.inv)).op).addCommGroupIsoToAddEquiv
  let u₀ := ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom (((Scheme.Modules.restrictAdjunction (j_inf B pe)).unit.app (ℰ₀ B W)).app ⊤ s)
  have hu₀ : (u₀ : Γ(D.glued, U_gl)) = D.glued.presheaf.map (homOfLE (le_top : U_gl ≤ ⊤)).op (eTop s) := by
    have hL : (u₀ : Γ(D.glued, U_gl)) = D.glued.presheaf.map (homOfLE (by
        change C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤) ≤ C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ ⊤
        exact Scheme.Hom.preimage_mono _ (Scheme.Hom.preimage_mono _ le_top))).op s := by dsimp only [u₀]; rw [Scheme.Modules.restrictAdjunction_unit_app_app]; rfl
    let s_gl : Γ(D.glued, C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ ⊤) := s
    have hR : D.glued.presheaf.map (homOfLE (le_top : U_gl ≤ ⊤)).op (eTop s) = D.glued.presheaf.map (homOfLE (le_top : U_gl ≤ ⊤)).op
        (D.glued.presheaf.map (eqToHom (Scheme.Hom.preimage_top C_b.isoY0.inv).symm).op s_gl) := rfl
    have hcomp_op := Functor.map_comp_apply D.glued.presheaf (eqToHom (Scheme.Hom.preimage_top C_b.isoY0.inv).symm).op (homOfLE (le_top : U_gl ≤ ⊤)).op s_gl
    exact hL.trans ((congrArg (fun h ↦ D.glued.presheaf.map h s_gl) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans (hcomp_op.trans hR.symm))
  have hnat := ConcreteCategory.congr_hom ((D.π .right).mapPresheaf.naturality (homOfLE (le_top : U_gl ≤ ⊤)).op) (eTop s)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  have hm_top : ∀ {V W : (Spec (.of C_b.A_inf)).Opens} (hVW : V ≤ W) (hW : W = ⊤) (hV : V = ⊤) (x : Γ(D.obj .right, W)),
      (D.obj .right).presheaf.map (eqToHom hV.symm).op ((D.obj .right).presheaf.map (homOfLE hVW).op x) = (D.obj .right).presheaf.map (eqToHom hW.symm).op x := by
    intro V W hVW rfl rfl x
    rw [← Functor.map_comp_apply, ← op_comp, show (eqToHom rfl : ⊤ ⟶ ⊤) ≫ homOfLE hVW = 𝟙 ⊤ from Subsingleton.elim _ _, op_id, (D.obj .right).presheaf.map_id]; rfl
  have hpi : (D.obj .right).presheaf.map (eqToHom hopen.symm).op ((D.π .right).app U_gl u₀) = (D.π .right).app ⊤ (eTop s) :=
    (congrArg ((D.obj .right).presheaf.map (eqToHom hopen.symm).op) ((congrArg ((D.π .right).app U_gl) hu₀).trans hnat)).trans
      ((hm_top _ (Scheme.Hom.preimage_top _) hopen ((D.π .right).app ⊤ (eTop s))).trans rfl)
  refine (congrArg (fun x : Γ(D.obj .right, ⊤) ↦ ((chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).symm x : C_b.K)) hpi).trans ?_
  let pL := chartProjLeft C_b.rFin C_b.rInf C_b.hFin C_b.hInf W.aFin W.aInf (root12OverlapEquivAux (C_b.rFin W.aFin) (C_b.rInf W.aInf) (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W))
  let pR := chartProjRight C_b.rFin C_b.rInf C_b.hFin C_b.hInf W.aFin W.aInf (root12OverlapEquivAux (C_b.rFin W.aFin) (C_b.rInf W.aInf) (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W))
  have hval : ((pR (eTop s) : root12Submodule C_b.A_inf C_b.K W.aInf) : C_b.K) = ((pL (eTop s) : root12Submodule C_b.A_fin C_b.K W.aFin) : C_b.K) := by
    let eZ := chartTopEquiv C_b.A_ov (K := C_b.K) (C_b.rFin W.aFin); let eL := chartTopEquiv C_b.A_fin (K := C_b.K) W.aFin; let eR := chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf
    have h1 := D.transition_app_π_app WalkingSpan.Hom.fst ⊤ (eTop s); have h2 := D.transition_app_π_app WalkingSpan.Hom.snd ⊤ (eTop s); rw [transition_app_top_eq] at h1 h2
    have h1' : eZ (root12RestrictHom C_b.rFin C_b.hFin W.aFin (pL (eTop s))) = (D.π .zero).app ⊤ (eTop s) :=
      (chartGlueData_map_fst_top _ _ _ _ _ _ _ (pL (eTop s))).symm.trans ((congrArg ((D.map WalkingSpan.Hom.fst).app ⊤) (eL.apply_symm_apply _)).trans h1)
    have h2' : eZ ((root12OverlapEquivAux _ _ _ _ w _ _) (root12RestrictHom C_b.rInf C_b.hInf W.aInf (pR (eTop s)))) = (D.π .zero).app ⊤ (eTop s) :=
      (chartGlueData_map_snd_top _ _ _ _ _ _ _ (pR (eTop s))).symm.trans ((congrArg ((D.map WalkingSpan.Hom.snd).app ⊤) (eR.apply_symm_apply _)).trans h2)
    have hval' := congrArg Subtype.val (eZ.injective (h2'.trans h1'.symm))
    change ((pR (eTop s) : root12Submodule C_b.A_inf C_b.K W.aInf) : C_b.K) =
        ((pL (eTop s) : root12Submodule C_b.A_fin C_b.K W.aFin) : C_b.K) at hval'
    exact hval'
  dsimp only [ℰ₀_globalEquiv, ℱ₀_globalEquiv, chartGlueDataOfRel_globalAddEquiv, chartGlueData_globalAddEquiv]; exact hval

private lemma midPushforward_app_l {X Y : Scheme.{0}} (pr : X ⟶ Y) (M : X.Modules) {α : X ⟶ X}
    (hπ : α ≫ pr = pr) (L : (Scheme.Modules.pushforward α).obj M ⟶ M) (U : Y.Opens)
    (s : Γ((Scheme.Modules.pushforward pr).obj M, U)) :
    (midPushforward pr M hπ L).app U s = L.app (pr ⁻¹ᵁ U) (M.presheaf.map (eqToHom
      (by rw [← Scheme.Hom.comp_preimage, hπ] : α ⁻¹ᵁ pr ⁻¹ᵁ U = pr ⁻¹ᵁ U)).op s) := by
  dsimp only [midPushforward]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change L.app (pr ⁻¹ᵁ U) (((Scheme.Modules.pushforwardCongr hπ.symm).hom.app M).app U s) = _; congr 1

private lemma conjPushforward_app_l {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules) {α : X ⟶ X} {σ : Y ⟶ Y}
    (hsq : σ ≫ e.inv = e.inv ≫ α) (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) (U : X.Opens)
    (s : Γ((Scheme.Modules.pushforward α).obj ((Scheme.Modules.pushforward e.inv).obj M), U)) :
    (conjPushforward e M hsq L).app U s = L.app (e.inv ⁻¹ᵁ U) (M.presheaf.map (eqToHom
      (by rw [← Scheme.Hom.comp_preimage, hsq, Scheme.Hom.comp_preimage] : σ ⁻¹ᵁ e.inv ⁻¹ᵁ U = e.inv ⁻¹ᵁ α ⁻¹ᵁ U)).op s) := by
  dsimp only [conjPushforward]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change L.app (e.inv ⁻¹ᵁ U) (((Scheme.Modules.pushforwardCongr hsq).inv.app M).app U s) = _; congr 1

private lemma chartGlueData_lift_end_π_open {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}}
    (D : TauCeti.ModulesGlueData F) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J]
    (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j) (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ)
    (α_j : ∀ j, (Scheme.Modules.pushforward (σ_j j)).obj (D.obj j) ⟶ D.obj j) (hcompat : ChartLiftCompat D σ σ_j hw α_j)
    (j : J) (U : (colimit F).Opens) (hpre : σ ⁻¹ᵁ U = U) (hopen : colimit.ι F j ⁻¹ᵁ U = ⊤) (u₁ : Γ(D.glued, U)) :
    (D.obj j).presheaf.map (eqToHom hopen.symm).op
        ((D.π j).app U ((chartGlueData_lift_end D σ σ_j hw α_j hcompat).app U (D.glued.presheaf.map (eqToHom hpre).op u₁))) =
      (α_j j).app ⊤ ((D.obj j).presheaf.map (eqToHom hopen.symm).op ((D.π j).app U u₁)) := by
  let u_pf : Γ((Scheme.Modules.pushforward σ).obj D.glued, U) := D.glued.presheaf.map (eqToHom hpre).op u₁
  have hlift := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U)
    (D.lift_π (chartLiftFamily D σ σ_j hw α_j) (chartLiftFamily_compat D σ σ_j hw α_j hcompat) j)) u_pf
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hlift
  change (D.π j).app U ((chartGlueData_lift_end D σ σ_j hw α_j hcompat).app U u_pf) = _ at hlift
  have hfam : (chartLiftFamily D σ σ_j hw α_j j).app U u_pf =
      (α_j j).app (colimit.ι F j ⁻¹ᵁ U) ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op
        ((D.π j).app (σ ⁻¹ᵁ U) u_pf)) := by
    dsimp only [chartLiftFamily]
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
      Scheme.Modules.pushforwardComp_inv_app_app]; rfl
  have hnat_α := ConcreteCategory.congr_hom ((α_j j).mapPresheaf.naturality (eqToHom hopen.symm).op)
    ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op ((D.π j).app (σ ⁻¹ᵁ U) u_pf))
  simp only [Scheme.Modules.mapPresheaf_app] at hnat_α
  have hnat_π := ConcreteCategory.congr_hom ((D.π j).mapPresheaf.naturality (eqToHom hpre).op) u₁
  simp only [Scheme.Modules.mapPresheaf_app, ConcreteCategory.comp_apply] at hnat_π
  let x₀ : (D.obj j).presheaf.obj (Opposite.op (colimit.ι F j ⁻¹ᵁ U)) := (D.π j).app U u₁
  have hpi_u : (D.π j).app (σ ⁻¹ᵁ U) u_pf =
      (D.obj j).presheaf.map (eqToHom (congrArg (colimit.ι F j ⁻¹ᵁ ·) hpre)).op x₀ := hnat_π
  refine (congrArg ((D.obj j).presheaf.map (eqToHom hopen.symm).op) (hlift.trans hfam)).trans (hnat_α.symm.trans (congrArg ((α_j j).app ⊤) ?_))
  change (D.obj j).presheaf.map (eqToHom (congrArg (σ_j j ⁻¹ᵁ ·) hopen.symm)).op
      ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op ((D.π j).app (σ ⁻¹ᵁ U) u_pf)) = _
  rw [hpi_u, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun f ↦ (D.obj j).presheaf.map f x₀) (Subsingleton.elim _ _)

lemma secToInf_act {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ)
    (u : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤)) :
    let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    (secToInf W (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤ u) : LOneK (pe * m) m hmN) =
      σ_act W a (secToInf W u : LOneK (pe * m) m hmN) := by
  extract_lets hmN _ _ _; let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.crInf; let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.crOv; let _ := C_b.domOv; let _ := C_b.icOv; let _ := C_b.fK
  let _ := C_b.algFin; let _ := C_b.fracFin; let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv; let _ := C_b.fracOv; have _ := C_b.openFin; have _ := C_b.openInf
  let D := chartGlueDataW B W; let S := baseChartActionData B W a; let hopen := infGluedOpen_eq_top B pe
  let U_glued : (colimit (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf)))).Opens :=
    C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)
  let u₁ : Γ(D.glued, U_glued) := ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u
  have hpi : (D.obj .right).presheaf.map (eqToHom hopen.symm).op
      ((D.π .right).app U_glued (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom
        (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤ u))) =
      (S.α_j C_b.hFin C_b.hInf (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) .right).app ⊤
        ((D.obj .right).presheaf.map (eqToHom hopen.symm).op ((D.π .right).app U_glued u₁)) := by
    have hpre_σ : S.σ ⁻¹ᵁ U_glued = U_glued := by
      have hp : (yZeroAut B hmN a⁻¹).asIso.hom ≫ yMidProj B hmN = yMidProj B hmN :=
        TauCeti.InvariantQuotient.asIso_hom_projection (hasInvariantAffineCover_yZero B hmN) a⁻¹
      change (S.σ ≫ C_b.isoY0.inv ≫ yMidProj B hmN) ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤) = _
      rw [← Category.assoc, baseChartActionData_sq B W a, Category.assoc, hp]; rfl
    have hact_step1 : (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom
          (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤ u) : Γ(D.glued, U_glued)) =
        ((ρℰ₀ B W a).asHom).app (j_inf B pe ''ᵁ ⊤) u₁ :=
      (ConcreteCategory.congr_hom (Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom (j_inf B pe) (ρℰ₀ B W a).asHom ⊤) u).symm
    let α_end := chartGlueDataOfRel_lift_end C_b.rFin C_b.rInf C_b.hFin C_b.hInf W.aFin W.aInf
      (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) S
    have hact_app : (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom
          (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤ u) : Γ(D.glued, U_glued)) =
        α_end.app U_glued (D.glued.presheaf.map (eqToHom hpre_σ).op u₁) := by
      let hpi_proj : (yZeroAut B hmN a⁻¹).asIso.hom ≫ yMidProj B hmN = yMidProj B hmN :=
        TauCeti.InvariantQuotient.asIso_hom_projection (hasInvariantAffineCover_yZero B hmN) a⁻¹
      let u₁_m : Γ((Scheme.Modules.pushforward (yMidProj B hmN)).obj (ℱ₀ B W), j_inf B pe ''ᵁ ⊤) := u₁
      rw [hact_step1]
      change ((midPushforward (yMidProj B hmN) (ℱ₀ B W) hpi_proj (ℱ₀_act B W a)).app (j_inf B pe ''ᵁ ⊤)) u₁_m = _
      rw [midPushforward_app_l]
      let u₁_c : Γ((Scheme.Modules.pushforward (yZeroAut B hmN a⁻¹).asIso.hom).obj
          ((Scheme.Modules.pushforward C_b.isoY0.inv).obj D.glued), yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) :=
        (ℱ₀ B W).presheaf.map (eqToHom (by rw [← Scheme.Hom.comp_preimage, hpi_proj])).op u₁_m
      change (conjPushforward C_b.isoY0 D.glued (baseChartActionData_sq B W a) α_end).app
          (yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) u₁_c = _
      refine (conjPushforward_app_l C_b.isoY0 D.glued (baseChartActionData_sq B W a) α_end
        (yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) u₁_c).trans ?_
      refine congrArg (α_end.app U_glued) ?_
      dsimp only [u₁_c, u₁_m]
      change D.glued.presheaf.map _ (D.glued.presheaf.map _ u₁) = _
      rw [← Functor.map_comp_apply]
      exact congrArg (fun f ↦ D.glued.presheaf.map f u₁) (Subsingleton.elim _ _)
    rw [hact_app]
    exact chartGlueData_lift_end_π_open D S.σ S.σ_j S.hw
      (S.α_j C_b.hFin C_b.hInf (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W))
      (chartGlueDataOfRel_lift_compat C_b.rFin C_b.rInf C_b.hFin C_b.hInf W.aFin W.aInf
        (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) S)
      .right U_glued hpre_σ hopen u₁
  refine (congrArg (fun x : Γ(D.obj .right, ⊤) ↦ ((chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).symm x : C_b.K)) hpi).trans ?_
  have htop := chartSemilinearLift_app_top C_b.A_inf (K := C_b.K) W.aInf S.τInf S.φK S.hφ_inf S.hsmul_inf (secToInf W u)
  change _ = chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf _ at htop
  rw [show (D.obj .right).presheaf.map (eqToHom hopen.symm).op ((D.π .right).app U_glued u₁) =
      chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf (secToInf W u) from ((chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).apply_symm_apply _).symm]
  dsimp only [ChartSemilinearData.α_j]
  exact (congrArg (fun x : Γ(D.obj .right, ⊤) ↦ ((chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).symm x : C_b.K)) htop).trans
    (by rw [(chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).symm_apply_apply]; rfl)

end InfSectionAndMorphBase

end Lib.HilbertModularForms.Silliman.DegreeOne
