module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AutomorphyPowHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeLinPowerIso
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeAnalytic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Weight-1 to Weight-`k` Complex Fiber Trivialization Collapse

1. `sectionFamilyOfPullback`, `fiberTriv₁`, `evalViaTriv₁`, and `hodgeEval_sectionFamilyOfPullback_apply`:
   collapses `hodgeEval` on `q^* (ω^{⊗ k})` to the single weight-1 trivialization `fiberTriv₁`.
2. `linωInvHom` & `evalViaTriv₁_linSectionsAct`: lifts a single weight-1 fiber scalar comparison
   for `linω.β g` to
   `evalViaTriv₁ η₁ triv₁ k (linSectionsAct (linω.tensorPow k) g s) = λ ^ k * evalViaTriv₁ η₂ triv₂ k s`
   for every weight `k : ℕ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section FiberEvalCollapse

variable {F : Type} [Field F] [NumberField F]

/-- Underlying open-chart Hodge isomorphism for `sectionFamilyOfPullback`. -/
def sectionFamilyOfPullback_eU {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g)) (k : ℕ) :
    (Scheme.Modules.pullback fam.U.ι).obj
        ((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow ω k)).obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g k).obj :=
  let eInv := (InvertibleSheaf.pullbackComp fam.U.ι q).app (TauCeti.tensorPow ω k) ≪≫
    monoidalTensorPowIso (InvertibleSheaf.pullback (fam.U.ι ≫ q)) ω k ≪≫
    TauCeti.tensorPowMapIso eω k ≪≫
    (monoidalTensorPowIso (InvertibleSheaf.pullback fam.p_U)
      (globalHodgeLine fam.S fam.A fam.g) k).symm
  eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι _).symm ≪≫
    (SheafOfModules.isInvertible fam.U.toScheme).ι.mapIso eInv ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)

/-- `HodgeSectionFamily F` attached to pulling back `ω^{⊗ k}` from `U'` along `q : fam.Y ⟶ U'`. -/
def sectionFamilyOfPullback {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (k : ℕ) : HodgeSectionFamily F where
  fam := fam
  k := k
  ℒ := (InvertibleSheaf.pullback q).obj (TauCeti.tensorPow ω k)
  eU := sectionFamilyOfPullback_eU ω fam q eω k

/-- Weight-1 complex fiber trivialization `(η_U τ)^* ω ≅ 𝒪_{Spec ℂ}` at `τ ∈ ℍ^F`. -/
def fiberTriv₁ {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (τ : HilbertHalfSpace F) :
    (InvertibleSheaf.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)).obj ω ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  letI := fam.h_add τ
  letI := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  (InvertibleSheaf.pullbackComp (fam.D.η τ) (fam.U.ι ≫ q)).symm.app ω ≪≫
    (InvertibleSheaf.pullback (fam.D.η τ)).mapIso eω ≪≫
    (InvertibleSheaf.pullbackComp (fam.D.η τ) fam.p_U).app (globalHodgeLine fam.S fam.A fam.g) ≪≫
    globalHodgeLinePullbackIso fam.S fam.A fam.g ℂ (fam.D.η τ ≫ fam.p_U) ≪≫
    (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm

/-- Direct weight-`k` complex fiber evaluation of `s : Γ(ω^{⊗ k}, ⊤)` via a weight-1 trivialization
`triv : η^* ω ≅ 𝒪_{Spec ℂ}`. -/
def evalViaTriv₁ {U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (η : Spec (.of ℂ) ⟶ U')
    (triv : (InvertibleSheaf.pullback η).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) : ℂ :=
  let ψ : (Scheme.Modules.pullback η).obj (TauCeti.tensorPow ω k).obj ⟶
      𝟙_ (Spec (.of ℂ)).Modules :=
    eqToHom (InvertibleSheaf.pullback_obj_obj η (TauCeti.tensorPow ω k)).symm ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback η) ω k ≪≫
        TauCeti.tensorPowMapIso triv k ≪≫ TauCeti.tensorPowUnitIso k).hom.hom
  fromUnitSpecℂ (ψ.app ⊤ (η.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s))

private lemma hodgeEval_sectionFamily_mor {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (k : ℕ) (τ : HilbertHalfSpace F) :
    let _ := fam.h_add τ
    let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
    let η := fam.D.η τ
    let L_S := globalHodgeLine fam.S fam.A fam.g
    (InvertibleSheaf.pullbackComp η (fam.U.ι ≫ q)).inv.app (TauCeti.tensorPow ω k) ≫
      (InvertibleSheaf.pullback η).map
        (monoidalTensorPowIso (InvertibleSheaf.pullback (fam.U.ι ≫ q)) ω k ≪≫
          TauCeti.tensorPowMapIso eω k ≪≫
          (monoidalTensorPowIso (InvertibleSheaf.pullback fam.p_U) L_S k).symm).hom ≫
      (InvertibleSheaf.pullbackComp η fam.p_U).hom.app (TauCeti.tensorPow L_S k) ≫
      (globalHodgeLinePowPullbackIso fam.S fam.A fam.g k ℂ (η ≫ fam.p_U)).hom ≫
      (TauCeti.tensorPowMapIso (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm k ≪≫
        TauCeti.tensorPowUnitIso k).hom =
    (monoidalTensorPowIso (InvertibleSheaf.pullback (η ≫ fam.U.ι ≫ q)) ω k ≪≫
      TauCeti.tensorPowMapIso (fiberTriv₁ ω fam q eω τ) k ≪≫
      TauCeti.tensorPowUnitIso k).hom := by
  let _ := fam.h_add τ
  let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  let η := fam.D.η τ
  let L_S := globalHodgeLine fam.S fam.A fam.g
  have hnat1 := monoidalTensorPowIso_natIso_inv (InvertibleSheaf.pullbackComp η (fam.U.ι ≫ q)) ω k
  have hnat2 := monoidalTensorPowIso_natIso (InvertibleSheaf.pullbackComp η fam.p_U) L_S k
  have hcomp1 := monoidalTensorPowIso_comp (InvertibleSheaf.pullback (fam.U.ι ≫ q))
    (InvertibleSheaf.pullback η) ω k
  have hcomp2 := monoidalTensorPowIso_comp (InvertibleSheaf.pullback fam.p_U)
    (InvertibleSheaf.pullback η) L_S k
  have hnat_eω := monoidalTensorPowIso_natural (InvertibleSheaf.pullback η) eω k
  have h2 : (InvertibleSheaf.pullback η).map
        (monoidalTensorPowIso (InvertibleSheaf.pullback fam.p_U) L_S k).inv ≫
      (InvertibleSheaf.pullbackComp η fam.p_U).hom.app (TauCeti.tensorPow L_S k) ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback (η ≫ fam.p_U)) L_S k).hom =
    (monoidalTensorPowIso (InvertibleSheaf.pullback η)
        ((InvertibleSheaf.pullback fam.p_U).obj L_S) k).hom ≫
      (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp η fam.p_U).app L_S) k).hom := by
    rw [hnat2, hcomp2, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h1 : (InvertibleSheaf.pullbackComp η (fam.U.ι ≫ q)).inv.app (TauCeti.tensorPow ω k) ≫
      (InvertibleSheaf.pullback η).map
        (monoidalTensorPowIso (InvertibleSheaf.pullback (fam.U.ι ≫ q)) ω k).hom ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback η)
        ((InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω) k).hom =
    (monoidalTensorPowIso (InvertibleSheaf.pullback (η ≫ fam.U.ι ≫ q)) ω k).hom ≫
      (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp η (fam.U.ι ≫ q)).symm.app ω) k).hom := by
    rw [← hcomp1]; exact hnat1
  dsimp only [globalHodgeLinePowPullbackIso, globalHodgeLinePow, fiberTriv₁, Iso.trans_hom,
    Iso.symm_hom]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% h2, reassoc_of% hnat_eω, reassoc_of% h1]
  simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Functor.mapIso_hom, TauCeti.tensorPowMap_comp, Category.assoc]
  rfl

private lemma hom_comp_app_apply {X : Scheme.{0}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (x : Γ(M, ⊤)) : g.app ⊤ (f.app ⊤ x) = (f ≫ g).app ⊤ x := by
  rw [Scheme.Modules.Hom.comp_app]; rfl

private lemma map_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} (h : X = Y) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id X

private lemma pullbackSectionsLE_top_eq {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (h : ⊤ ≤ f ⁻¹ᵁ ⊤) (s : Γ(M, ⊤)) :
    f.pullbackSectionsLE M ⊤ ⊤ h s = f.pullbackSections M ⊤ s := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  have heq : (homOfLE h : (⊤ : Y.Opens) ⟶ ⊤).op = 𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
  have hmap : ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op = 𝟙 _ :=
    (congrArg (((Scheme.Modules.pullback f).obj M).presheaf.map) heq).trans
      (((Scheme.Modules.pullback f).obj M).presheaf.map_id (op (⊤ : Y.Opens)))
  exact ConcreteCategory.congr_hom hmap _

private lemma hodgeEval_apply_eq (fam : HodgePullbackFamily F) (k : ℕ)
    (ℒ : InvertibleSheaf fam.Y)
    (eU : (Scheme.Modules.pullback fam.U.ι).obj ℒ.obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g k).obj)
    [Module ℂ Γ(ℒ.obj, ⊤)]
    (hMod : letI : fam.Y.Over (Spec (.of ℂ)) := ⟨fam.sY⟩
      ∀ (c : ℂ) (s : Γ(ℒ.obj, ⊤)),
        c • s = ((fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    (s : Γ(ℒ.obj, ⊤)) (τ : HilbertHalfSpace F) :
    let _ := fam.h_add τ
    let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
    let η := fam.D.η τ
    let L_pow := globalHodgeLinePow fam.S fam.A fam.g k
    let t0 := eU.hom.app ⊤ (fam.U.ι.pullbackSections ℒ.obj ⊤ s)
    (hodgeEval ⟨fam, k, ℒ, eU⟩ hMod s).1 τ =
      fromUnitSpecℂ ((((Scheme.Modules.pullbackComp η fam.p_U).hom.app L_pow.obj ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.p_U) L_pow).symm ≫
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g k ℂ (η ≫ fam.p_U)).hom.hom ≫
        (TauCeti.tensorPowMapIso
          (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm k ≪≫
          TauCeti.tensorPowUnitIso k).hom.hom).app ⊤) (η.pullbackSections _ ⊤ t0)) := by
  let _ := fam.h_add τ
  let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)
  have hτ : τ₁ = τ := funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  let t0 := eU.hom.app ⊤ (fam.U.ι.pullbackSections ℒ.obj ⊤ s)
  let F_τ : HilbertHalfSpace F → ℂ := fun τ' ↦
    let _ := fam.h_add τ'
    let _ := smooth_baseChange fam.A fam.g (fam.D.η τ' ≫ fam.p_U)
    let e_fib := eqToIso (InvertibleSheaf.pullback_obj_obj (fam.D.η τ' ≫ fam.p_U)
        (globalHodgeLinePow fam.S fam.A fam.g k)).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g k ℂ (fam.D.η τ' ≫ fam.p_U))
    hodgeLinePowComplexEval (fam.u τ') (fam.h0 τ') fam.g fam.hg k
      (e_fib.hom.app ⊤ (((Scheme.Modules.pullbackComp (fam.D.η τ') fam.p_U).hom.app
        (globalHodgeLinePow fam.S fam.A fam.g k).obj).app ⊤
          ((fam.D.η τ').pullbackSectionsLE _ ⊤ ⊤
            ((landsIn_iff_preimage_eq_top (fam.D.η τ') ⊤).mp (fun _ _ ↦ trivial)).ge t0)))
  have h1 : (hodgeEval ⟨fam, k, ℒ, eU⟩ hMod s).1 τ = F_τ τ₁ := rfl
  rw [h1, hτ]; dsimp only [F_τ]; rw [pullbackSectionsLE_top_eq]
  let L_pow := globalHodgeLinePow fam.S fam.A fam.g k
  let x0 : Γ(((Scheme.Modules.pullback fam.p_U ⋙
      Scheme.Modules.pullback (fam.D.η τ)).obj L_pow.obj), ⊤) :=
    (fam.D.η τ).pullbackSections _ ⊤ t0
  let φ₁ := (Scheme.Modules.pullbackComp (fam.D.η τ) fam.p_U).hom.app L_pow.obj
  let φ₂ := eqToHom (InvertibleSheaf.pullback_obj_obj (fam.D.η τ ≫ fam.p_U) L_pow).symm ≫
    (globalHodgeLinePowPullbackIso fam.S fam.A fam.g k ℂ (fam.D.η τ ≫ fam.p_U)).hom.hom
  let φ₃ := (TauCeti.tensorPowMapIso
    (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm k ≪≫
    TauCeti.tensorPowUnitIso k).hom.hom
  change fromUnitSpecℂ (φ₃.app ⊤ (φ₂.app ⊤ (φ₁.app ⊤ x0))) =
    fromUnitSpecℂ ((φ₁ ≫ φ₂ ≫ φ₃).app ⊤ x0)
  rw [hom_comp_app_apply, hom_comp_app_apply, Category.assoc]

/-- **Collapse Theorem:** evaluating `hodgeEval (sectionFamilyOfPullback fam q eω k)` on a pulled-back
section `q^* s` at `τ` equals `evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q) (fiberTriv₁ fam q eω τ) k s`. -/
theorem hodgeEval_sectionFamilyOfPullback_apply {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (k : ℕ)
    [instM : Module ℂ Γ((sectionFamilyOfPullback ω fam q eω k).ℒ.obj, ⊤)]
    (hMod : letI : (sectionFamilyOfPullback ω fam q eω k).fam.Y.Over (Spec (.of ℂ)) := ⟨fam.sY⟩
      ∀ (c : ℂ) (s : Γ((sectionFamilyOfPullback ω fam q eω k).ℒ.obj, ⊤)),
        c • s = (((sectionFamilyOfPullback ω fam q eω k).fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) (τ : HilbertHalfSpace F) :
    (hodgeEval (sectionFamilyOfPullback ω fam q eω k) hMod
        (q.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s)).1 τ =
      evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q) (fiberTriv₁ ω fam q eω τ) k s := by
  let _ := fam.h_add τ
  let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  let η := fam.D.η τ
  let L_S := globalHodgeLine fam.S fam.A fam.g
  let L_pow := globalHodgeLinePow fam.S fam.A fam.g k
  refine Eq.trans (@hodgeEval_apply_eq F _ _ fam k
    ((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow ω k))
    (sectionFamilyOfPullback_eU ω fam q eω k) instM hMod
    (q.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s) τ) ?_
  dsimp only [evalViaTriv₁]; congr 1
  let x0 : Γ((Scheme.Modules.pullback (η ≫ fam.U.ι ≫ q)).obj (TauCeti.tensorPow ω k).obj, ⊤) :=
    (η ≫ fam.U.ι ≫ q).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s
  have hmor' := congrArg (fun φ : (InvertibleSheaf.pullback (η ≫ fam.U.ι ≫ q)).obj
      (TauCeti.tensorPow ω k) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ↦
    (eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.U.ι ≫ q) (TauCeti.tensorPow ω k)).symm ≫
      φ.hom).app ⊤ x0) (hodgeEval_sectionFamily_mor ω fam q eω k τ)
  refine Eq.trans ?_ hmor'
  have hps1 := pullbackSections_top_comp_hom fam.U.ι q (TauCeti.tensorPow ω k).obj s
  have hps2 : η.pullbackSections _ ⊤ ((fam.U.ι ≫ q).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s) =
      ((Scheme.Modules.pullbackComp η (fam.U.ι ≫ q)).inv.app (TauCeti.tensorPow ω k).obj).app ⊤ x0 :=
    (pullbackSections_top_comp η (fam.U.ι ≫ q) (TauCeti.tensorPow ω k).obj s).symm
  let mid : (Scheme.Modules.pullback (fam.U.ι ≫ q)).obj (TauCeti.tensorPow ω k).obj ⟶
      (Scheme.Modules.pullback fam.p_U).obj L_pow.obj :=
    eqToHom (InvertibleSheaf.pullback_obj_obj (fam.U.ι ≫ q) (TauCeti.tensorPow ω k)).symm ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback (fam.U.ι ≫ q)) ω k ≪≫
        TauCeti.tensorPowMapIso eω k ≪≫
        (monoidalTensorPowIso (InvertibleSheaf.pullback fam.p_U) L_S k).symm).hom.hom ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj fam.p_U L_pow)
  have heU_eq : (sectionFamilyOfPullback_eU ω fam q eω k).hom =
      (Scheme.Modules.pullbackComp fam.U.ι q).hom.app (TauCeti.tensorPow ω k).obj ≫ mid := by
    dsimp only [sectionFamilyOfPullback_eU, mid, L_pow, L_S, globalHodgeLinePow, eqToIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, ObjectProperty.ι_map,
      ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_hom_app_hom,
      Category.assoc, eqToHom_trans_assoc]
    erw [eqToHom_refl, Category.id_comp]
  have ht0 : (sectionFamilyOfPullback_eU ω fam q eω k).hom.app ⊤
        (fam.U.ι.pullbackSections ((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow ω k)).obj ⊤
          (q.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s)) =
      mid.app ⊤ ((fam.U.ι ≫ q).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s) := by
    rw [heU_eq, Scheme.Modules.Hom.comp_app]; exact congrArg (mid.app ⊤) hps1
  have hmid_ps : η.pullbackSections ((Scheme.Modules.pullback fam.p_U).obj L_pow.obj) ⊤
        (mid.app ⊤ ((fam.U.ι ≫ q).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s)) =
      ((Scheme.Modules.pullback η).map mid).app ⊤
        (((Scheme.Modules.pullbackComp η (fam.U.ι ≫ q)).inv.app (TauCeti.tensorPow ω k).obj).app ⊤ x0) :=
    (pullbackSections_top_naturality η mid _).symm.trans (congrArg _ hps2)
  rw [ht0, hmid_ps, hom_comp_app_apply, hom_comp_app_apply]
  have hmor_eq :
      (Scheme.Modules.pullbackComp η (fam.U.ι ≫ q)).inv.app (TauCeti.tensorPow ω k).obj ≫
        (Scheme.Modules.pullback η).map mid ≫
        (Scheme.Modules.pullbackComp η fam.p_U).hom.app L_pow.obj ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.p_U) L_pow).symm ≫
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g k ℂ (η ≫ fam.p_U)).hom.hom ≫
        (TauCeti.tensorPowMapIso (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm k ≪≫
          TauCeti.tensorPowUnitIso k).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.U.ι ≫ q) (TauCeti.tensorPow ω k)).symm ≫
        ((InvertibleSheaf.pullbackComp η (fam.U.ι ≫ q)).inv.app (TauCeti.tensorPow ω k) ≫
          (InvertibleSheaf.pullback η).map
            (monoidalTensorPowIso (InvertibleSheaf.pullback (fam.U.ι ≫ q)) ω k ≪≫
              TauCeti.tensorPowMapIso eω k ≪≫
              (monoidalTensorPowIso (InvertibleSheaf.pullback fam.p_U) L_S k).symm).hom ≫
          (InvertibleSheaf.pullbackComp η fam.p_U).hom.app L_pow ≫
          (globalHodgeLinePowPullbackIso fam.S fam.A fam.g k ℂ (η ≫ fam.p_U)).hom ≫
          (TauCeti.tensorPowMapIso (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm k ≪≫
            TauCeti.tensorPowUnitIso k).hom).hom := by
    dsimp only [mid, L_pow, L_S, globalHodgeLinePow]
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_hom_app_hom,
      InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
      CategoryTheory.Functor.map_comp, map_eqToHom, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    erw [map_eqToHom]
  exact congrArg (fun φ : (Scheme.Modules.pullback (η ≫ fam.U.ι ≫ q)).obj
      (TauCeti.tensorPow ω k).obj ⟶ 𝟙_ (Spec (.of ℂ)).Modules ↦ φ.app ⊤ x0) hmor_eq

/-- **Weight-1 → Weight-`k` Linearization Scaling Theorem:** if `η₁ ≫ σU g⁻¹ = η₂` and the
weight-1 fiber comparison of `linω.β g` against `triv₁, triv₂` equals scalar multiplication by `c`,
then for EVERY weight `k : ℕ` and global section `s : Γ(ω^{⊗ k}, ⊤)`:
`evalViaTriv₁ η₁ triv₁ k (linSectionsAct (linω.tensorPow k) g s) = c ^ k * evalViaTriv₁ η₂ triv₂ k s`. -/
theorem evalViaTriv₁_linSectionsAct {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (linω : SheafLinearization σU ω.obj) (g : G)
    {η₁ η₂ : Spec (.of ℂ) ⟶ U'} (hη : η₁ ≫ (σU g⁻¹).asIso.hom = η₂)
    (triv₁ : (InvertibleSheaf.pullback η₁).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (triv₂ : (InvertibleSheaf.pullback η₂).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (c : ℂ)
    (h1 : (InvertibleSheaf.pullbackComp η₁ (σU g⁻¹).asIso.hom).inv.app ω ≫
        (InvertibleSheaf.pullback η₁).map (linωInvHom linω g) ≫ triv₁.hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hη) ≫ triv₂.hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)))
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    evalViaTriv₁ η₁ triv₁ k (linSectionsAct (linω.tensorPow k) g s) =
      c ^ k * evalViaTriv₁ η₂ triv₂ k s := by
  subst hη
  let t := (σU g⁻¹).asIso.hom
  let φc : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c))
  let ψ₁ := (monoidalTensorPowIso (InvertibleSheaf.pullback η₁) ω k ≪≫
    TauCeti.tensorPowMapIso triv₁ k ≪≫ TauCeti.tensorPowUnitIso k).hom
  let ψ₂ := (monoidalTensorPowIso (InvertibleSheaf.pullback (η₁ ≫ t)) ω k ≪≫
    TauCeti.tensorPowMapIso triv₂ k ≪≫ TauCeti.tensorPowUnitIso k).hom
  have h1' : (InvertibleSheaf.pullbackComp η₁ t).inv.app ω ≫
      (InvertibleSheaf.pullback η₁).map (linωInvHom linω g) ≫ triv₁.hom =
    triv₂.hom ≫ φc := by simpa [t, φc] using h1
  have hpow : (InvertibleSheaf.pullbackComp η₁ t).inv.app (TauCeti.tensorPow ω k) ≫
      (InvertibleSheaf.pullback η₁).map
        ((monoidalTensorPowIso (InvertibleSheaf.pullback t) ω k).hom ≫
          TauCeti.tensorPowMap (linωInvHom linω g) k) ≫ ψ₁ =
    ψ₂ ≫ unitEndPowSpec c k := by
    have hnat_c := monoidalTensorPowIso_natIso_inv (InvertibleSheaf.pullbackComp η₁ t) ω k
    have hcomp := monoidalTensorPowIso_comp (InvertibleSheaf.pullback t)
      (InvertibleSheaf.pullback η₁) ω k
    have hnat_l := monoidalTensorPowIso_natural_hom (InvertibleSheaf.pullback η₁)
      (linωInvHom linω g) k
    have hsmul := tensorPowUnitIso_conj_smul c k
    dsimp only [ψ₁, ψ₂, Iso.trans_hom, Iso.symm_hom] at hnat_c ⊢
    rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      reassoc_of% hnat_l, ← Category.assoc ((InvertibleSheaf.pullback η₁).map _),
      ← hcomp, reassoc_of% hnat_c]
    simp only [TauCeti.tensorPowMapIso_hom, Category.assoc]
    rw [← TauCeti.tensorPowMap_comp_assoc, ← TauCeti.tensorPowMap_comp_assoc]
    have hinner : ((InvertibleSheaf.pullbackComp η₁ t).app ω).symm.hom ≫
        (InvertibleSheaf.pullback η₁).map (linωInvHom linω g) ≫ triv₁.hom = triv₂.hom ≫ φc := h1'
    rw [Category.assoc, hinner, TauCeti.tensorPowMap_comp, Category.assoc, hsmul]
  dsimp only [evalViaTriv₁, linSectionsAct]
  let x0 : Γ((Scheme.Modules.pullback (η₁ ≫ t)).obj (TauCeti.tensorPow ω k).obj, ⊤) :=
    (η₁ ≫ t).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s
  have hps_step : η₁.pullbackSections (TauCeti.tensorPow ω k).obj ⊤
        (((linω.tensorPow k).β g).app ⊤ (t.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s)) =
      ((Scheme.Modules.pullback η₁).map ((linω.tensorPow k).β g)).app ⊤
        (((Scheme.Modules.pullbackComp η₁ t).inv.app (TauCeti.tensorPow ω k).obj).app ⊤ x0) :=
    (pullbackSections_top_naturality η₁ ((linω.tensorPow k).β g) _).symm.trans
      (congrArg _ (pullbackSections_top_comp η₁ t (TauCeti.tensorPow ω k).obj s).symm)
  rw [hps_step]
  change fromUnitSpecℂ (((eqToHom _ ≫ ψ₁.hom).app ⊤)
        (((Scheme.Modules.pullback η₁).map ((linω.tensorPow k).β g)).app ⊤
          (((Scheme.Modules.pullbackComp η₁ t).inv.app (TauCeti.tensorPow ω k).obj).app ⊤ x0))) =
      c ^ k * fromUnitSpecℂ (((eqToHom _ ≫ ψ₂.hom).app ⊤) x0)
  rw [hom_comp_app_apply, hom_comp_app_apply]
  have hmod := congrArg (fun f : (InvertibleSheaf.pullback (η₁ ≫ t)).obj (TauCeti.tensorPow ω k) ⟶
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ↦
    fromUnitSpecℂ ((eqToHom (InvertibleSheaf.pullback_obj_obj (η₁ ≫ t) (TauCeti.tensorPow ω k)).symm ≫
      f.hom).app ⊤ x0)) hpow
  have hlhs_mor :
      (Scheme.Modules.pullbackComp η₁ t).inv.app (TauCeti.tensorPow ω k).obj ≫
        (Scheme.Modules.pullback η₁).map ((linω.tensorPow k).β g) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj η₁ (TauCeti.tensorPow ω k)).symm ≫ ψ₁.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (η₁ ≫ t) (TauCeti.tensorPow ω k)).symm ≫
        ((InvertibleSheaf.pullbackComp η₁ t).inv.app (TauCeti.tensorPow ω k) ≫
          (InvertibleSheaf.pullback η₁).map
            ((monoidalTensorPowIso (InvertibleSheaf.pullback t) ω k).hom ≫
              TauCeti.tensorPowMap (linωInvHom linω g) k) ≫ ψ₁).hom := by
    simp only [linω_tensorPow_β_eq linω g k, ObjectProperty.FullSubcategory.comp_hom,
      InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
      CategoryTheory.Functor.map_comp, map_eqToHom, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rfl
  have hlhs := congrArg (fun φ : (Scheme.Modules.pullback (η₁ ≫ t)).obj (TauCeti.tensorPow ω k).obj ⟶
      𝟙_ (Spec (.of ℂ)).Modules ↦ fromUnitSpecℂ (φ.app ⊤ x0)) hlhs_mor
  rw [hlhs, hmod, ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, ← hom_comp_app_apply]
  exact fromUnitSpecℂ_unitEndPowSpec c k _

end FiberEvalCollapse

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
