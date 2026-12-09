module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.HodgeLocalDet
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.ThetaNullTriv
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

/-!
# Analyticity of the Hodge-to-Theta Ratio (`KoecherConstAux`)

Defines `hodgeCanPowSection`, `kConstRatioAt`, and `kConstRatio`, and proves
`hodgeLinePowComplexEval_dzWedge`, `kConstRatio_ne_zero`, and `kConstRatio_analyticAt`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section RMKoecherConstAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} (cl : NarrowClassGroup F) {p0 : ℕ} {e_pol : F}
  (he : IsOddPolChoice (P.t cl) p0 e_pol) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
  (i : ℕ) [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- Canonical `dz^⊗N` basis section of `q^* (rmHodgeLine X)^{⊗N}` at a complex point `q` with
uniformisation `u_q`. -/
def hodgeCanPowSectionAt (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (q : Spec (.of ℂ) ⟶ X.U_ab.toScheme) [New.AddObj ((rmAbelianScheme X).baseChange q).toOver]
    (u_q : Uniformisation ((rmAbelianScheme X).baseChange q).toOver (RMComplexSpace F))
    (h0 : ((rmAbelianScheme X).baseChange q).zeroSection = (u_q.expMap 0).left)
    (N : ℕ) :
    Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow (rmHodgeLine X) N)).obj, ⊤) :=
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q
  (globalHodgeLinePowPullbackIso X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F) N ℂ q).inv.hom.app ⊤
    (sectionTensorPow (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F)) N
      (dzWedge u_q h0 (Module.finrank ℚ F) (rmCardInfinitePlace F)))

/-- Canonical `dz^⊗N` basis section of `(X.ηU τ)^* (rmHodgeLine X)^{⊗N}` on `Spec (.of ℂ)`. -/
def hodgeCanPowSection (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (N : ℕ) :
    Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj (TauCeti.tensorPow (rmHodgeLine X) N)).obj, ⊤) :=
  letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  hodgeCanPowSectionAt cl he hn hr hr1 i X (X.ηU τ) (X.u τ) (rmZeroSectionEq X τ) N

omit [NumberField.IsTotallyReal F] in
lemma hodgeLinePowComplexEval_dzWedge {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (N : ℕ) :
    hodgeLinePowComplexEval u h0 g hg N
      (sectionTensorPow (hodgeLine ℂ A g) N (dzWedge u h0 g hg)) = 1 := by
  let ψ := (hodgeLineComplexIso u h0 g hg).symm
  have hcomp : (ρ_ (hodgeLine ℂ A g)).inv ≫
      (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom = ψ.hom := by
    simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
      TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_succ_hom, TauCeti.tensorPowUnitIso_zero,
      Iso.refl_hom, Category.comp_id]
    rw [unitors_equal, tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h1 : hodgeLinePowComplexEval u h0 g hg 1
      (((ρ_ (hodgeLine ℂ A g)).inv.hom.app ⊤) (dzWedge u h0 g hg)) = 1 := by
    change fromUnitSpecℂ (((TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom.app ⊤)
      (((ρ_ (hodgeLine ℂ A g)).inv.hom.app ⊤) (dzWedge u h0 g hg))) = 1
    have happ : (((TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom.app ⊤)
        (((ρ_ (hodgeLine ℂ A g)).inv.hom.app ⊤) (dzWedge u h0 g hg))) =
        ψ.hom.hom.app ⊤ (dzWedge u h0 g hg) := by
      erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
      exact congrArg (fun a : (hodgeLine ℂ A g).obj ⟶ 𝟙_ (Spec (.of ℂ)).Modules ↦
        a.app ⊤ (dzWedge u h0 g hg)) (congrArg (·.hom) hcomp)
    rw [happ]
    have hdz : dzWedge u h0 g hg = ψ.inv.hom.app ⊤ unitOneℂ := by
      change dzWedge u h0 g hg = (hodgeLineComplexIso u h0 g hg).hom.hom.app ⊤ unitOneℂ
      dsimp only [hodgeLineComplexIso]
      erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
      have hsec : (((hodgeLine ℂ A g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤) =
          dzWedge u h0 g hg :=
        ((hodgeLine ℂ A g).obj.sectionsEquivTop_apply _).symm.trans
          ((hodgeLine ℂ A g).obj.sectionsEquivTop.apply_symm_apply _)
      change _ = (1 : Γ(Spec (.of ℂ), ⊤)) •
        (((hodgeLine ℂ A g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤)
      rw [hsec]
      erw [one_smul]
    rw [hdz, invertIso_app_cancel' ψ ⊤ unitOneℂ]
    exact fromUnitSpecℂ_unitOneℂ
  rw [hodgeLinePowComplexEval_sectionTensorPow, h1, one_pow]

/-- Ratio value `φ(q, u_q, θ)` defined by `e_iso((dz)^⊗N) = φ • e_can(θ)^⊗(2N)`. -/
def kConstRatioAt (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (q : Spec (.of ℂ) ⟶ X.U_ab.toScheme) [New.AddObj ((rmAbelianScheme X).baseChange q).toOver]
    (u_q : Uniformisation ((rmAbelianScheme X).baseChange q).toOver (RMComplexSpace F))
    (h0 : ((rmAbelianScheme X).baseChange q).zeroSection = (u_q.expMap 0).left)
    {θ : RMLevelIndex (P.t cl) e_pol (r * r * n) → ℂ}
    (hθ : ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).IsHomogeneousCoords q θ) : ℂ :=
  (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) q hθ (2 * N)
    (((InvertibleSheaf.pullback q).map e_iso.hom).hom.app ⊤
      (hodgeCanPowSectionAt cl he hn hr hr1 i X q u_q h0 N))).choose

/-- Ratio function `φ : HilbertHalfSpace F → ℂ` on `U_ab(ℂ)`. -/
def kConstRatio (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (τ : HilbertHalfSpace F) : ℂ :=
  letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  kConstRatioAt cl he hn hr hr1 i X e_iso (X.ηU τ) (X.u τ) (rmZeroSectionEq X τ)
    (rmThetaNull_isHomogeneousCoords X τ)

lemma kConstRatioAt_spec (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (q : Spec (.of ℂ) ⟶ X.U_ab.toScheme) [New.AddObj ((rmAbelianScheme X).baseChange q).toOver]
    (u_q : Uniformisation ((rmAbelianScheme X).baseChange q).toOver (RMComplexSpace F))
    (h0 : ((rmAbelianScheme X).baseChange q).zeroSection = (u_q.expMap 0).left)
    {θ : RMLevelIndex (P.t cl) e_pol (r * r * n) → ℂ}
    (hθ : ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).IsHomogeneousCoords q θ) :
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
      (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    ((InvertibleSheaf.pullback q).map e_iso.hom).hom.app ⊤
        (hodgeCanPowSectionAt cl he hn hr hr1 i X q u_q h0 N) =
      kConstRatioAt cl he hn hr hr1 i X e_iso q u_q h0 hθ •
        thetaNullCanPowSection (rmThetaNullProj X) q hθ (2 * N) :=
  (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) q hθ (2 * N) _).choose_spec.1

lemma kConstRatio_spec (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (τ : HilbertHalfSpace F) :
    letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
      (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    ((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom.app ⊤
        (hodgeCanPowSection cl he hn hr hr1 i X τ N) =
      kConstRatio cl he hn hr hr1 i X e_iso τ •
        thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
          (rmThetaNull_isHomogeneousCoords X τ) (2 * N) :=
  letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  kConstRatioAt_spec cl he hn hr hr1 i X e_iso (X.ηU τ) (X.u τ) (rmZeroSectionEq X τ)
    (rmThetaNull_isHomogeneousCoords X τ)

lemma kConstRatio_ne_zero (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (τ : HilbertHalfSpace F) :
    kConstRatio cl he hn hr hr1 i X e_iso τ ≠ 0 := by
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
    (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  intro h0
  have h := kConstRatio_spec cl he hn hr hr1 i X e_iso τ
  rw [h0, zero_smul] at h
  have hdz0 : hodgeCanPowSection cl he hn hr hr1 i X τ N = 0 := by
    have he2 := congrArg (((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.inv).hom.app ⊤) h
    have hc : ((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.inv).hom.app ⊤
        (((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom.app ⊤
          (hodgeCanPowSection cl he hn hr hr1 i X τ N)) =
        hodgeCanPowSection cl he hn hr hr1 i X τ N := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
      have hcomp : ((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom ≫
          ((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.inv).hom = 𝟙 _ := by
        change (((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom ≫
          (InvertibleSheaf.pullback (X.ηU τ)).map e_iso.inv)).hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, e_iso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
      rw [hcomp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rw [hc, map_zero] at he2
    exact he2
  dsimp only [hodgeCanPowSection, hodgeCanPowSectionAt] at hdz0
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have hdz1 := congrArg
    ((globalHodgeLinePowPullbackIso X.U_ab.toScheme (rmAbelianScheme X)
      (Module.finrank ℚ F) N ℂ (X.ηU τ)).hom.hom.app ⊤) hdz0
  rw [invertIso_app_cancel' _ ⊤ _] at hdz1
  erw [map_zero] at hdz1
  have h1 := hodgeLinePowComplexEval_dzWedge
    (A := (rmAbelianScheme X).baseChange (X.ηU τ)) (X.u τ) (rmZeroSectionEq X τ)
    (Module.finrank ℚ F) (rmCardInfinitePlace F) N
  rw [hdz1, map_zero] at h1
  exact zero_ne_one h1

omit [NumberField.IsTotallyReal F] in
private lemma hodgeCanPowSectionAt_eq_of_evalOne {B : AbelianScheme (Spec (.of ℂ))}
    [New.AddObj B.toOver] (u : Uniformisation B.toOver (RMComplexSpace F))
    (h0 : B.zeroSection = (u.expMap 0).left) (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) (N : ℕ)
    (σ_ℂ : Γ((hodgeLine ℂ B g).obj, ⊤)) (c : ℂ)
    (h_ev1 : hodgeLinePowComplexEval u h0 g hg 1
      (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) σ_ℂ) = c) :
    letI : Module ℂ Γ((hodgeLinePow ℂ B g N).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    sectionTensorPow (hodgeLine ℂ B g) N σ_ℂ =
      c ^ N • sectionTensorPow (hodgeLine ℂ B g) N (dzWedge u h0 g hg) := by
  refine (hodgeLinePowComplexEval u h0 g hg N).injective ?_
  have hL : hodgeLinePowComplexEval u h0 g hg N (sectionTensorPow (hodgeLine ℂ B g) N σ_ℂ) =
      c ^ N := by
    rw [hodgeLinePowComplexEval_sectionTensorPow, h_ev1]
  have hR : hodgeLinePowComplexEval u h0 g hg N
      (c ^ N • sectionTensorPow (hodgeLine ℂ B g) N (dzWedge u h0 g hg)) = c ^ N := by
    rw [(hodgeLinePowComplexEval u h0 g hg N).map_smul, smul_eq_mul,
      hodgeLinePowComplexEval_dzWedge, mul_one]
  exact hL.trans hR.symm

omit [NumberField.IsTotallyReal F] in
private lemma pull_hodgePow_of_evalOne {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g) (N : ℕ)
    {V' W : S.Opens} (hWV : W ≤ V') (σ_S : Γ((globalHodgeLine S A g).obj, V'))
    (q : Spec (.of ℂ) ⟶ S) (hVq_le : ⊤ ≤ q ⁻¹ᵁ V') (hWq : ⊤ ≤ q ⁻¹ᵁ W)
    [New.AddObj (A.baseChange q).toOver]
    (u_q : Uniformisation (A.baseChange q).toOver (RMComplexSpace F))
    (h0_q : (A.baseChange q).zeroSection = (u_q.expMap 0).left) (c : ℂ)
    (h_ev1 : haveI := smooth_baseChange A g q
      hodgeLinePowComplexEval u_q h0_q g hg 1
        (((ρ_ (hodgeLine ℂ (A.baseChange q) g)).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤
            (q.pullbackSectionsLE (globalHodgeLine S A g).obj V' ⊤ hVq_le σ_S))) = c) :
    let L_H := globalHodgeLine S A g
    let σ_W : Γ(L_H.obj, W) := L_H.obj.presheaf.map (homOfLE hWV).op σ_S
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    haveI := smooth_baseChange A g q
    q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj W ⊤ hWq (sectionTensorPow L_H N σ_W) =
      c ^ N • (globalHodgeLinePowPullbackIso S A g N ℂ q).inv.hom.app ⊤
        (sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N (dzWedge u_q h0_q g hg)) := by
  intro L_H σ_W
  have := smooth_baseChange A g q
  have hσ_res : sectionTensorPow L_H N σ_W =
      (TauCeti.tensorPow L_H N).obj.presheaf.map (homOfLE hWV : W ⟶ V').op
        (sectionTensorPow L_H N σ_S) :=
    (map_sectionTensorPow L_H N _ σ_S).symm
  rw [hσ_res, Scheme.Hom.pullbackSectionsLE_map q (TauCeti.tensorPow L_H N).obj V' ⊤
    hVq_le (homOfLE hWV : W ⟶ V') hWq (sectionTensorPow L_H N σ_S)]
  let isoPow := globalHodgeLinePowPullbackIso S A g N ℂ q
  let _ : Module ℂ Γ((hodgeLinePow ℂ (A.baseChange q) g N).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let σ_ℂ : Γ((hodgeLine ℂ (A.baseChange q) g).obj, ⊤) :=
    (globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤
      (q.pullbackSectionsLE L_H.obj V' ⊤ hVq_le σ_S)
  have h_secℂ := hodgeCanPowSectionAt_eq_of_evalOne u_q h0_q g hg N σ_ℂ c h_ev1
  have h_pow : isoPow.hom.hom.app ⊤
      (q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj V' ⊤ hVq_le
        (sectionTensorPow L_H N σ_S)) =
      sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N σ_ℂ := by
    dsimp only [isoPow, globalHodgeLinePowPullbackIso, globalHodgeLinePow]
    rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, monoidalTensorPowIso_pullback_sectionTensorPow,
      tensorPowMapIso_hom_app_sectionTensorPow]
    rfl
  have h_inv := congrArg (isoPow.inv.hom.app ⊤) (h_pow.trans h_secℂ)
  erw [invertIso_app_cancel isoPow ⊤ _, hom_app_smul_specC] at h_inv; exact h_inv

lemma kConstRatio_analyticAt (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun z ↦ kConstRatio cl he hn hr hr1 i X e_iso
      (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ := by
  let L_H := rmHodgeLine X
  let L_θ := rmThetaNullLine X
  let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  obtain ⟨V', σ_S, det_fn, hx₀_nv, hdet_an, hdet_ne, hev_all⟩ :=
    exists_rmHodge_localDet_analyticAt X hz₀
  obtain ⟨s₀, hs₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t cl) he hn hr (hτ z₀) hr1 0
  let W : X.U_ab.toScheme.Opens :=
    L_H.obj.nonvanishingLocus σ_S ⊓ L_θ.obj.nonvanishingLocus (thetaNullCoordSection (rmThetaNullProj X) s₀)
  have hx₀W : X.ηU (hτ z₀) (IsLocalRing.closedPoint ℂ) ∈ W := by
    refine ⟨hx₀_nv, ?_⟩
    rw [nonvanishingLocus_thetaNullCoordSection]
    exact ((rmThetaNull_isHomogeneousCoords X (hτ z₀) s₀).1.mpr hs₀.isUnit) (Set.mem_univ _)
  have hW_H : W ≤ L_H.obj.nonvanishingLocus σ_S := inf_le_left
  have hW_θ : W ≤ L_θ.obj.nonvanishingLocus (thetaNullCoordSection (rmThetaNullProj X) s₀) := inf_le_right
  let σ_W : Γ(L_H.obj, W) :=
    L_H.obj.presheaf.map (homOfLE (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S))).op σ_S
  let θ_W : Γ(L_θ.obj, W) :=
    L_θ.obj.presheaf.map (homOfLE (hW_θ.trans (L_θ.obj.nonvanishingLocus_le _))).op
      (thetaNullCoordSection (rmThetaNullProj X) s₀)
  obtain ⟨a, ha⟩ := exists_smul_sectionTensorPow L_θ (thetaNullCoordSection (rmThetaNullProj X) s₀)
    hW_θ (2 * N) (e_iso.hom.hom.app W (sectionTensorPow L_H N σ_W))
  have hC_hol : New.HolomorphicAt (fun z : InfinitePlace F → ℂ ↦ (C.point (hτ z)).left) z₀ :=
    holomorphicAt_rmLevelClosure_point (P.t cl) he hn hr hr1 i ιO C hz₀
  let W_C : C.scheme.left.Opens := (W.ι ≫ X.U_ab.ι).opensRange
  have hx₀W_C : New.LandsIn (C.point (hτ z₀)).left W_C := by
    have h1 : New.LandsIn (X.ηU (hτ z₀) ≫ X.U_ab.ι) W_C := fun x _ ↦ by
      change (X.ηU (hτ z₀) ≫ X.U_ab.ι) x ∈ W_C
      rw [Scheme.Hom.comp_apply, Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
      exact ⟨⟨X.ηU (hτ z₀) (IsLocalRing.closedPoint ℂ), hx₀W⟩, rfl⟩
    rwa [X.ηU_eq] at h1
  have hnear_W : ∀ᶠ z in 𝓝 z₀, New.LandsIn (X.ηU (hτ z)) W := by
    filter_upwards [(hC_hol (New.PointFn.isRegularOn_ofSection (0 : Γ(C.scheme.left, W_C))) hx₀W_C).1]
      with z hz x _
    obtain ⟨y, hy⟩ := hz (Set.mem_univ x)
    have hy' : X.U_ab.ι (W.ι y) = X.U_ab.ι (X.ηU (hτ z) x) := by
      rw [← Scheme.Hom.comp_apply W.ι X.U_ab.ι y, ← Scheme.Hom.comp_apply (X.ηU (hτ z)) X.U_ab.ι x,
        X.ηU_eq]
      exact hy
    change X.ηU (hτ z) x ∈ W
    rw [← X.U_ab.ι.isOpenEmbedding.injective hy']
    exact y.2
  have ha_an : AnalyticAt ℂ (fun z ↦ ofSection a (.of ℂ) (X.ηU (hτ z))) z₀ := by
    let e_iso_W := (W.ι ≫ X.U_ab.ι).isoOpensRange
    let a_C : Γ(C.scheme.left, W_C) := W_C.topIso.hom (e_iso_W.inv.appTop (W.topIso.inv a))
    refine (hC_hol (New.PointFn.isRegularOn_ofSection a_C) hx₀W_C).2.congr ?_
    filter_upwards [hnear_W] with z hzW
    obtain ⟨tW, htW⟩ := hzW.exists_lift
    have hpt : (C.point (hτ z)).left = (tW ≫ e_iso_W.hom) ≫ W_C.ι := by
      rw [← X.ηU_eq, ← htW, Category.assoc, Category.assoc, ← Scheme.Hom.isoOpensRange_inv_comp,
        ← Category.assoc]
      change tW ≫ (W.ι ≫ X.U_ab.ι) = tW ≫ (e_iso_W.hom ≫ e_iso_W.inv) ≫ (W.ι ≫ X.U_ab.ι)
      rw [Iso.hom_inv_id, Category.id_comp]
    rw [hpt, New.PointFn.ofSection_topIso_hom, New.PointFn.ofSection_appTop, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← New.PointFn.ofSection_topIso_hom,
      show W.topIso.hom (W.topIso.inv a) = a from ConcreteCategory.congr_hom W.topIso.inv_hom_id a,
      htW]
  have hθ_an : AnalyticAt ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r (hτ z) s₀ 0) z₀ := by
    refine (rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t cl) he hn.pos.ne'
      (r * r * n) 0 s₀ hz₀).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [rmLevelLift_zero, show rmGaussFactor e_pol (r * r * n) (hτ z) 0 = 1 from by simp [rmGaussFactor],
      inv_one, one_mul]
  have hratio_an : AnalyticAt ℂ (fun z ↦
      ofSection a (.of ℂ) (X.ηU (hτ z)) *
        rmLevelThetaCoord (P.t cl) e_pol n r (hτ z) s₀ 0 ^ (2 * N) / det_fn z ^ N) z₀ :=
    (ha_an.mul (hθ_an.pow _)).div (hdet_an.pow _) (pow_ne_zero _ hdet_ne)
  refine hratio_an.congr ?_
  filter_upwards [hnear_W, hdet_an.continuousAt.eventually_ne hdet_ne,
    isOpen_halfSpaceSet.mem_nhds hz₀] with z hzW hdetz hzhalf
  let q := X.ηU (hτ z)
  have hWq : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ W := ((landsIn_iff_preimage_eq_top q W).mp hzW).ge
  have hVq : New.LandsIn q (L_H.obj.nonvanishingLocus σ_S) := fun x hx ↦ hW_H (hzW hx)
  have hVq_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V' :=
    ((landsIn_iff_preimage_eq_top q V').mp fun _ hx ↦ L_H.obj.nonvanishingLocus_le σ_S (hVq hx)).ge
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_θ (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  have h_pull_θ : q.pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj W ⊤ hWq
      (a • sectionTensorPow L_θ (2 * N) θ_W) =
      (ofSection a (.of ℂ) q * rmLevelThetaCoord (P.t cl) e_pol n r (hτ z) s₀ 0 ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z))
          (2 * N) := by
    rw [pullbackSectionsLE_smul_ofSection]
    have hθ_res : sectionTensorPow L_θ (2 * N) θ_W =
        (TauCeti.tensorPow L_θ (2 * N)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op
          (sectionTensorPow L_θ (2 * N) (thetaNullCoordSection (rmThetaNullProj X) s₀)) :=
      (map_sectionTensorPow L_θ (2 * N) _ (thetaNullCoordSection (rmThetaNullProj X) s₀)).symm
    rw [hθ_res, Scheme.Hom.pullbackSectionsLE_map q (TauCeti.tensorPow L_θ (2 * N)).obj ⊤ ⊤
      (by simp) (homOfLE le_top : W ⟶ ⊤) hWq _]
    erw [pullback_sectionTensorPow_thetaNullCoord (rmThetaNullProj X) q
      (rmThetaNull_isHomogeneousCoords X (hτ z)) (2 * N) s₀, smul_smul]
    rfl
  have h_pull_H : q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj W ⊤ hWq
      (sectionTensorPow L_H N σ_W) =
      det_fn z ^ N • hodgeCanPowSection cl he hn hr hr1 i X (hτ z) N := by
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    let _ : New.AddObj ((rmAbelianScheme X).baseChange q).toOver := liftAddObjRM X q
    exact pull_hodgePow_of_evalOne (rmAbelianScheme X) (Module.finrank ℚ F)
      (rmCardInfinitePlace F) N (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S)) σ_S q hVq_le hWq
      (X.u (hτ z)) (rmZeroSectionEq X (hτ z)) (det_fn z) (hev_all hzhalf hVq)
  have heq : det_fn z ^ N • (((InvertibleSheaf.pullback q).map e_iso.hom).hom.app ⊤
      (hodgeCanPowSection cl he hn hr hr1 i X (hτ z) N)) =
      (ofSection a (.of ℂ) q * rmLevelThetaCoord (P.t cl) e_pol n r (hτ z) s₀ 0 ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z))
          (2 * N) := by
    have hnat : (((InvertibleSheaf.pullback q).map e_iso.hom).hom.app ⊤)
        (q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj W ⊤ hWq
          (sectionTensorPow L_H N σ_W)) =
        q.pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj W ⊤ hWq
          (e_iso.hom.hom.app W (sectionTensorPow L_H N σ_W)) := by
      erw [(Scheme.Hom.pullbackSectionsLE_naturality q (TauCeti.tensorPow L_H N).obj W ⊤ hWq
        e_iso.hom.hom (sectionTensorPow L_H N σ_W)).symm]; rfl
    rw [← hom_app_smul_specC ((InvertibleSheaf.pullback q).map e_iso.hom).hom, ← h_pull_H, hnat,
      ha, h_pull_θ]
  rw [kConstRatio_spec, smul_smul] at heq
  have h_scal : det_fn z ^ N * kConstRatio cl he hn hr hr1 i X e_iso (hτ z) =
      ofSection a (.of ℂ) q * rmLevelThetaCoord (P.t cl) e_pol n r (hτ z) s₀ 0 ^ (2 * N) := by
    have hsub : (det_fn z ^ N * kConstRatio cl he hn hr hr1 i X e_iso (hτ z) -
        ofSection a (.of ℂ) q * rmLevelThetaCoord (P.t cl) e_pol n r (hτ z) s₀ 0 ^ (2 * N)) •
        thetaNullCanPowSection (rmThetaNullProj X) q (rmThetaNull_isHomogeneousCoords X (hτ z))
          (2 * N) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (thetaNullCanPowSection_ne_zero _ _ _ _))
  rw [div_eq_iff (pow_ne_zero N hdetz)]
  linear_combination -h_scal

end RMKoecherConstAux

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
