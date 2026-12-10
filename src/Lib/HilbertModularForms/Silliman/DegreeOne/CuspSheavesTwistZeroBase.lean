module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModule
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistChart
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Chart-Glued Weight-12 Discriminant Twist on `colimit F` (`g = 1`)

Constructs:
1. `polynomialPoint_preimage_basicOpen` and `polynomialPoint_appLE_affineCoordinate`.
2. Chartwise `L_j ⊗ D.obj j ≅ D'.obj j` and glued isomorphism
   `colimTwistIso : (pullback ν_colim).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj ⊗ (chartGlueDataW B W).glued ≅ (chartGlueDataW B W').glued`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CongruenceSubgroup
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf TauCeti.SymmetricAlgebra UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ProjectiveLinePointProps

lemma polynomialPoint_preimage_basicOpen {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (i : Fin 2) (a : A) :
    projectiveLine.polynomialPoint R f i a ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R i) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [← projectiveLine.opensRange_polynomialChartι R i, projectiveLine.polynomialPoint_def,
    Scheme.Hom.comp_preimage]
  exact ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a)) x, rfl⟩

lemma comp_polynomialPoint_preimage_basicOpen {R A B : Type} [CommRing R] [CommRing A]
    [CommRing B] (g : Spec (.of B) ⟶ Spec (.of A)) (f : R →+* A) (i : Fin 2) (a : A) :
    (g ≫ projectiveLine.polynomialPoint R f i a) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R i) = ⊤ := by
  rw [Scheme.Hom.comp_preimage, polynomialPoint_preimage_basicOpen]; rfl

lemma polynomialPoint_appLE_affineCoordinate {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (a : A)
    (hpre : projectiveLine.polynomialPoint R f 0 a ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R 0) = ⊤) :
    (projectiveLine.polynomialPoint R f 0 a).appLE
        (Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R 0)) ⊤ hpre.ge
        (projectiveLine.affineCoordinate R 0) =
      (Scheme.ΓSpecIso (.of A)).inv a := by
  let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
  let U₀ := Proj.basicOpen 𝒜 (projectiveLine.coord R 0)
  let ι₀ := projectiveLine.awayι R 0
  let e_ring := (projectiveLine.awayEquivPolynomial R 0).toRingEquiv.toCommRingCatIso
  let p_ev := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a))
  have hfac : projectiveLine.polynomialPoint R f 0 a = (p_ev ≫ Spec.map e_ring.hom) ≫ ι₀ := by
    rw [projectiveLine.polynomialPoint_def, projectiveLine.polynomialChartι_def, Category.assoc]
  have himg : ι₀ ''ᵁ ⊤ = U₀ := projectiveLine.image_awayι_top R 0
  have htop : ι₀ ⁻¹ᵁ U₀ = ⊤ := himg ▸ ι₀.preimage_image_eq ⊤
  let q := p_ev ≫ Spec.map e_ring.hom
  have hpre_q : (q ≫ ι₀) ⁻¹ᵁ U₀ = ⊤ := by rw [← hfac]; exact hpre
  have hcomp_app : (projectiveLine.polynomialPoint R f 0 a).appLE U₀ ⊤ hpre.ge =
      ι₀.appLE U₀ ⊤ htop.ge ≫ q.appTop := by
    have happ_eq : (projectiveLine.polynomialPoint R f 0 a).appLE U₀ ⊤ hpre.ge =
        (q ≫ ι₀).appLE U₀ ⊤ hpre_q.ge := by
      generalize projectiveLine.polynomialPoint R f 0 a = g at hpre hfac ⊢
      cases hfac; rfl
    rw [happ_eq, ← Scheme.Hom.appLE_comp_appLE q ι₀ U₀ ⊤ ⊤ htop.ge le_top]
    change ι₀.appLE U₀ ⊤ htop.ge ≫ q.appLE ⊤ ⊤ le_top = _
    congr 1
  rw [hcomp_app, CommRingCat.comp_apply]
  have hchart := projectiveLine.chartSectionsEquiv_awayToSection R 0
    ((projectiveLine.awayEquivPolynomial R 0).symm Polynomial.X)
  rw [← projectiveLine.affineCoordinate_def, AlgEquiv.apply_symm_apply] at hchart
  change projectiveLine.chartSectionsEquiv R 0
      ((projectiveLine R).presheaf.map (eqToHom himg).op (projectiveLine.affineCoordinate R 0)) =
    Polynomial.X at hchart
  rw [projectiveLine.chartSectionsEquiv_apply] at hchart
  have haway_iso : ((ι₀.appIso ⊤).hom ((projectiveLine R).presheaf.map (eqToHom himg).op
      (projectiveLine.affineCoordinate R 0))) =
      (Scheme.ΓSpecIso _).inv ((projectiveLine.awayEquivPolynomial R 0).symm Polynomial.X) := by
    have h1 := congrArg (projectiveLine.awayEquivPolynomial R 0).symm hchart
    rw [AlgEquiv.symm_apply_apply] at h1
    exact (Iso.hom_inv_id_apply
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord R 0)))) _).symm.trans
      (congrArg (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord R 0)))).inv h1)
  have hι_app : ι₀.appLE U₀ ⊤ htop.ge (projectiveLine.affineCoordinate R 0) =
      (ι₀.appIso ⊤).hom ((projectiveLine R).presheaf.map (eqToHom himg).op
        (projectiveLine.affineCoordinate R 0)) := by
    rw [Scheme.Hom.appIso_hom', ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE']
  have hn1 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality e_ring.hom)
    ((projectiveLine.awayEquivPolynomial R 0).symm Polynomial.X)
  have he_ring_eq : e_ring.hom ((projectiveLine.awayEquivPolynomial R 0).symm Polynomial.X) =
      Polynomial.X := (projectiveLine.awayEquivPolynomial R 0).apply_symm_apply _
  rw [hι_app, haway_iso]
  dsimp only [q]
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    show (Spec.map e_ring.hom).appTop ((Scheme.ΓSpecIso _).inv _) =
      ((Scheme.ΓSpecIso _).inv ≫ (Spec.map e_ring.hom).appTop) _ from rfl,
    ← hn1, ConcreteCategory.comp_apply, he_ring_eq]
  have hn2 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.eval₂RingHom f a))) Polynomial.X
  exact hn2.symm.trans (congrArg (Scheme.ΓSpecIso (.of A)).inv (Polynomial.eval₂_X f a))

end ProjectiveLinePointProps

section ChartGluingTwistSetup

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def colimF (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    WalkingSpan ⥤ Scheme.{0} :=
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
  span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf))

instance instHasColimit_colimF (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    HasColimit (colimF B pe) := by
  unfold colimF
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom C.rFin)) := C.openFin
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom C.rInf)) := C.openInf
  exact inferInstance

@[instance_reducible]
def algBaseInf (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let _ := (mkChartBundle B pe).crInf
    Algebra B.RLoc (mkChartBundle B pe).A_inf :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := (mkChartBundle B pe).crInf
  (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :
    B.RLoc →+* (mkChartBundle B pe).A_inf).toAlgebra

def colimIsoY0Inv (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    colimit (colimF B pe) ⟶ yZero B (dvd_mul_left m pe) :=
  (mkChartBundle B pe).isoY0.inv

def νColim (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit (colimF B pe) ⟶ projectiveLine B.RLoc :=
  colimIsoY0Inv B pe ≫ yZeroProj B (dvd_mul_left m pe)

lemma colimit_ι_left_comp_isoY0_inv (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit.ι (colimF B pe) .left ≫ colimIsoY0Inv B pe =
      let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.ιFinite B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
  have h := (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_isoPushout_hom
  dsimp only [colimIsoY0Inv, colimF, mkChartBundle]
  change pushout.inl _ _ ≫ (projectiveLineNormalization.isPushout B.RLoc _).isoPushout.inv = _
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma colimit_ι_right_comp_isoY0_inv (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit.ι (colimF B pe) .right ≫ colimIsoY0Inv B pe =
      let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
  have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
  have h := (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_isoPushout_hom
  dsimp only [colimIsoY0Inv, colimF, mkChartBundle]
  change pushout.inr _ _ ≫ (projectiveLineNormalization.isPushout B.RLoc _).isoPushout.inv = _
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma colimit_ι_left_comp_νColim (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit.ι (colimF B pe) .left ≫ νColim B =
      let C := mkChartBundle B pe
      let _ := C.crFin; let _ := C.algBaseFin
      projectiveLine.polynomialPoint B.RLoc (algebraMap B.RLoc C.A_fin) 0 C.uFin := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  rw [νColim, ← Category.assoc, colimit_ι_left_comp_isoY0_inv]
  change projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN = _
  rw [yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc]; rfl

lemma colimit_ι_right_comp_νColim (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit.ι (colimF B pe) .right ≫ νColim B =
      let C := mkChartBundle B pe
      let _ := C.crInf
      let _ : Algebra B.RLoc C.A_inf := algBaseInf B pe
      projectiveLine.polynomialPoint B.RLoc (algebraMap B.RLoc C.A_inf) 1 C.uInf := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  rw [νColim, ← Category.assoc, colimit_ι_right_comp_isoY0_inv]
  change projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN = _
  rw [yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc]; rfl

lemma colimit_ι_zero_comp_νColim_fin (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit.ι (colimF B pe) .zero ≫ νColim B =
      let C := mkChartBundle B pe
      let _ := C.crFin; let _ := C.crOv; let _ := C.algBaseFin
      let _ : Algebra B.RLoc C.A_ov := (C.rFin.comp (algebraMap B.RLoc C.A_fin)).toAlgebra
      projectiveLine.polynomialPoint B.RLoc (algebraMap B.RLoc C.A_ov) 0 (C.rFin C.uFin) := by
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.crOv; let _ := C.algBaseFin
  have hw : (colimF B pe).map (.init .left) ≫ colimit.ι (colimF B pe) .left =
      colimit.ι (colimF B pe) .zero := colimit.w (colimF B pe) (.init .left)
  rw [← hw, Category.assoc, colimit_ι_left_comp_νColim]
  exact projectiveLine.SpecMap_polynomialPoint B.RLoc (algebraMap B.RLoc C.A_fin) C.rFin 0 C.uFin

lemma colimit_ι_zero_comp_νColim_inf (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    colimit.ι (colimF B pe) .zero ≫ νColim B =
      let C := mkChartBundle B pe
      let _ := C.crInf; let _ := C.crOv
      let _ : Algebra B.RLoc C.A_inf := algBaseInf B pe
      let _ : Algebra B.RLoc C.A_ov := (C.rInf.comp (algebraMap B.RLoc C.A_inf)).toAlgebra
      projectiveLine.polynomialPoint B.RLoc (algebraMap B.RLoc C.A_ov) 1 (C.rInf C.uInf) := by
  let C := mkChartBundle B pe; let _ := C.crInf; let _ := C.crOv
  let _ : Algebra B.RLoc C.A_inf := algBaseInf B pe
  have hw : (colimF B pe).map (.init .right) ≫ colimit.ι (colimF B pe) .right =
      colimit.ι (colimF B pe) .zero := colimit.w (colimF B pe) (.init .right)
  rw [← hw, Category.assoc, colimit_ι_right_comp_νColim]
  exact projectiveLine.SpecMap_polynomialPoint B.RLoc (algebraMap B.RLoc C.A_inf) C.rInf 1 C.uInf

lemma preimage_colimit_ι_comp_νColim (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    let 𝒜 := homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)
    let U₀ := Proj.basicOpen 𝒜 (projectiveLine.coord B.RLoc 0)
    let U₁ := Proj.basicOpen 𝒜 (projectiveLine.coord B.RLoc 1)
    ((colimit.ι (colimF B pe) .left ≫ νColim B) ⁻¹ᵁ U₀ = ⊤) ∧
      ((colimit.ι (colimF B pe) .right ≫ νColim B) ⁻¹ᵁ U₁ = ⊤) ∧
      ((colimit.ι (colimF B pe) .zero ≫ νColim B) ⁻¹ᵁ U₀ = ⊤) ∧
      ((colimit.ι (colimF B pe) .zero ≫ νColim B) ⁻¹ᵁ U₁ = ⊤) := by
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv; let _ := C.algBaseFin
  let _ : Algebra B.RLoc C.A_inf := algBaseInf B pe
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [colimit_ι_left_comp_νColim]; exact polynomialPoint_preimage_basicOpen _ 0 _
  · rw [colimit_ι_right_comp_νColim]; exact polynomialPoint_preimage_basicOpen _ 1 _
  · rw [colimit_ι_zero_comp_νColim_fin]; exact polynomialPoint_preimage_basicOpen _ 0 _
  · rw [colimit_ι_zero_comp_νColim_inf]; exact polynomialPoint_preimage_basicOpen _ 1 _

def jOvUnit (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    let C := mkChartBundle B pe
    let _ := C.crOv
    C.A_ovˣ := by
  let C := mkChartBundle B pe
  let _ := C.crOv; let _ := C.domOv; let _ := C.fK; let _ := C.algOv; let _ := C.fracOv
  have hmul : C.rFin C.uFin * C.rInf C.uInf = 1 :=
    IsFractionRing.injective C.A_ov C.K (by
      rw [map_mul, map_one]; exact hj_mul_aux B (pe := pe))
  exact ⟨C.rFin C.uFin, C.rInf C.uInf, hmul, mul_comm (C.rFin C.uFin) (C.rInf C.uInf) ▸ hmul⟩

def root12ChartShiftEquivFin (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.fK
    let _ := C.algFin; let _ := C.fracFin
    root12Submodule C.A_fin C.K W.aFin ≃ₗ[C.A_fin] root12Submodule C.A_fin C.K W'.aFin :=
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.fK
  let _ := C.algFin; let _ := C.fracFin
  have hFin : W'.aFin = W.aFin := mfPow12DivDelta_mul_discriminant B W W' hF'
  { toFun := fun x ↦ ⟨x.1, by rw [hFin]; exact x.2⟩
    invFun := fun y ↦ ⟨y.1, by rw [← hFin]; exact y.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl }

def root12ChartShiftEquivInf (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n) :
    let C := mkChartBundle B pe
    let _ := C.crInf; let _ := C.domInf; let _ := C.icInf; let _ := C.fK
    let _ := C.algInf; let _ := C.fracInf
    root12Submodule C.A_inf C.K W.aInf ≃ₗ[C.A_inf] root12Submodule C.A_inf C.K W'.aInf := by
  let C := mkChartBundle B pe; let hmN := dvd_mul_left m pe
  let _ := C.crInf; let _ := C.domInf; let _ := C.icInf; let _ := C.fK
  let _ := C.algInf; let _ := C.fracInf
  let jK : C.K := (jUnit hmN : LOneK (pe * m) m hmN)
  let jInvK : C.K := (((jUnit hmN)⁻¹ : (LOneK (pe * m) m hmN)ˣ) : LOneK (pe * m) m hmN)
  have hmulK : jK * jInvK = 1 := by
    dsimp only [jK, jInvK]
    exact (Units.val_mul (jUnit hmN) (jUnit hmN)⁻¹).symm.trans
      (congrArg Units.val (mul_inv_cancel (jUnit hmN)) |>.trans Units.val_one)
  have haInf : algebraMap C.A_inf C.K W'.aInf =
      algebraMap C.A_inf C.K W.aInf * jInvK ^ (12 * n) :=
    mfPow12DivE4_mul_discriminant B W W' hF'
  have haInf_inv : algebraMap C.A_inf C.K W.aInf =
      algebraMap C.A_inf C.K W'.aInf * jK ^ (12 * n) := by
    rw [haInf, mul_assoc, ← mul_pow, mul_comm jInvK jK, hmulK, one_pow, mul_one]
  exact
    { toFun := fun x ↦ ⟨x.1 * jK ^ n, let ⟨r, hr⟩ := x.2; ⟨r, by
        have h1 : (x.1 * jK ^ n) ^ 12 * algebraMap C.A_inf C.K W'.aInf =
            x.1 ^ 12 * algebraMap C.A_inf C.K W.aInf * (jK * jInvK) ^ (12 * n) := by
          rw [haInf]; ring
        rw [h1, hr, hmulK, one_pow, mul_one]⟩⟩
      invFun := fun y ↦ ⟨y.1 * jInvK ^ n, let ⟨r, hr⟩ := y.2; ⟨r, by
        have h1 : (y.1 * jInvK ^ n) ^ 12 * algebraMap C.A_inf C.K W.aInf =
            y.1 ^ 12 * algebraMap C.A_inf C.K W'.aInf * (jInvK * jK) ^ (12 * n) := by
          rw [haInf_inv]; ring
        rw [h1, hr, mul_comm jInvK jK, hmulK, one_pow, mul_one]⟩⟩
      left_inv := fun x ↦ Subtype.ext (by
        change x.1 * jK ^ n * jInvK ^ n = x.1
        rw [mul_assoc, ← mul_pow, hmulK, one_pow, mul_one])
      right_inv := fun y ↦ Subtype.ext (by
        change y.1 * jInvK ^ n * jK ^ n = y.1
        rw [mul_assoc, ← mul_pow, mul_comm jInvK jK, hmulK, one_pow, mul_one])
      map_add' := fun x y ↦ Subtype.ext (add_mul _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change algebraMap C.A_inf C.K c * x.1 * jK ^ n =
          algebraMap C.A_inf C.K c * (x.1 * jK ^ n); ring) }

def root12ChartShiftEquivOv (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
    let _ := C.algOv; let _ := C.fracOv
    root12Submodule C.A_ov C.K (C.rFin W.aFin) ≃ₗ[C.A_ov]
      root12Submodule C.A_ov C.K (C.rFin W'.aFin) :=
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
  let _ := C.algOv; let _ := C.fracOv
  have hFin : W'.aFin = W.aFin := mfPow12DivDelta_mul_discriminant B W W' hF'
  { toFun := fun x ↦ ⟨x.1, by rw [hFin]; exact x.2⟩
    invFun := fun y ↦ ⟨y.1, by rw [← hFin]; exact y.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl }

def tildeGlobalLinearEquiv {R₀ : Type} [CommRing R₀] {M₀ N₀ : Type} [AddCommGroup M₀] [Module R₀ M₀]
    [AddCommGroup N₀] [Module R₀ N₀] (e : M₀ ≃ₗ[R₀] N₀) :
    Γ(tilde (R := CommRingCat.of R₀) (ModuleCat.of R₀ M₀), ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)]
      Γ(tilde (R := CommRingCat.of R₀) (ModuleCat.of R₀ N₀), ⊤) :=
  let e_iso : tilde (R := CommRingCat.of R₀) (ModuleCat.of R₀ M₀) ≅
      tilde (R := CommRingCat.of R₀) (ModuleCat.of R₀ N₀) :=
    (tilde.functor (CommRingCat.of R₀)).mapIso
      (e.toModuleIso : ModuleCat.of R₀ M₀ ≅ ModuleCat.of R₀ N₀)
  let s_iso := (Scheme.Modules.sectionsFunctor (X := Spec (.of R₀)) ⊤).mapIso e_iso
  LinearEquiv.ofLinearMap s_iso.hom.hom s_iso.inv.hom
    (congrArg ModuleCat.Hom.hom s_iso.inv_hom_id)
    (congrArg ModuleCat.Hom.hom s_iso.hom_inv_id)

end ChartGluingTwistSetup

end Lib.HilbertModularForms.Silliman.DegreeOne

