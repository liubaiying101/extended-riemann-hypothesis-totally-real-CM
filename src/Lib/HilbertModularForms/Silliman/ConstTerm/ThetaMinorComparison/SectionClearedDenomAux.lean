module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFrame
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalPuncturedBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Abstract `InvertibleSheaf` Cleared-Denominator & `evalTrivPow` Helpers (`SectionClearedDenomAux`)

Provides unified weight-`k` section evaluation `evalTrivPow` (specializing to both formal Tate
`FormalTateHodgeTriv.trivSections` and complex `evalViaTriv₁`), its compatibility with
`sectionTensorPow`, restriction, scalar multiplication, and pullback, and the integral-scheme
section comparison lemma `exists_cleared_section_rel_on_open`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField Opposite TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section EvalTrivPow

/-- Unified weight-`k` evaluation of a local section of `L^{⊗ k}` along `f : Z ⟶ X` via a weight-1
trivialization `t : f^* L ≅ 𝟙_ (InvertibleSheaf Z)`. -/
def evalTrivPow {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    (t : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow L k).obj, V)) : Γ(Z, ⊤) :=
  ((monoidalTensorPowIso (InvertibleSheaf.pullback f) L k ≪≫
    TauCeti.tensorPowMapIso t k ≪≫ TauCeti.tensorPowUnitIso k).hom.hom.app ⊤)
    ((eqToHom (InvertibleSheaf.pullback_obj_obj f (TauCeti.tensorPow L k)).symm).app ⊤
      (f.pullbackSectionsLE (TauCeti.tensorPow L k).obj V ⊤ hV s))

lemma evalTrivPow_congr_hom {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    {t₁ t₂ : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z)} (ht : t₁.hom = t₂.hom)
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f L t₁ k V hV s = evalTrivPow f L t₂ k V hV s := by
  have : t₁ = t₂ := Iso.ext ht
  rw [this]

lemma evalTrivPow_smul {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    (t : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V) (a : Γ(X, V)) (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f L t k V hV (a • s) = (f.appLE V ⊤ hV).hom a * evalTrivPow f L t k V hV s := by
  dsimp only [evalTrivPow]
  rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  rfl

lemma evalTrivPow_res {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    (t : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) {V₁ V₂ : X.Opens} (hle : V₁ ≤ V₂) (hV₁ : ⊤ ≤ f ⁻¹ᵁ V₁) (hV₂ : ⊤ ≤ f ⁻¹ᵁ V₂)
    (s : Γ((TauCeti.tensorPow L k).obj, V₂)) :
    evalTrivPow f L t k V₁ hV₁
        ((TauCeti.tensorPow L k).obj.presheaf.map (homOfLE hle).op s) =
      evalTrivPow f L t k V₂ hV₂ s := by
  dsimp only [evalTrivPow]
  rw [Scheme.Hom.pullbackSectionsLE_map f (TauCeti.tensorPow L k).obj V₂ ⊤ hV₂ (homOfLE hle) hV₁ s]

private lemma eqToHom_app_heq {Y : Scheme.{0}} {M₁ M₂ : Y.Modules} (h : M₁ = M₂)
    (U : Y.Opens) (x : Γ(M₁, U)) : HEq ((eqToHom h).app U x) x := by
  subst h; simp

lemma evalTrivPow_sectionTensorPow {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    (t : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V) (σ : Γ(L.obj, V)) :
    let a : Γ(Z, ⊤) := t.hom.hom.app ⊤ ((eqToHom (InvertibleSheaf.pullback_obj_obj f L).symm).app ⊤
      (f.pullbackSectionsLE L.obj V ⊤ hV σ))
    evalTrivPow f L t k V hV (sectionTensorPow L k σ) = a ^ k := by
  intro a
  let σ' : Γ(((InvertibleSheaf.pullback f).obj L).obj, ⊤) := f.pullbackSectionsLE L.obj V ⊤ hV σ
  let a' : Γ(Z, ⊤) := t.hom.hom.app ⊤ σ'
  have ha_eq : a = a' := congrArg (t.hom.hom.app ⊤) (eq_of_heq (eqToHom_app_heq _ _ _))
  rw [ha_eq]
  let one' : Γ((𝟙_ (InvertibleSheaf Z)).obj, ⊤) := (1 : Γ(Z, ⊤))
  have ha_sm : (a' : Γ((𝟙_ (InvertibleSheaf Z)).obj, ⊤)) = a' • one' := (mul_one a').symm
  dsimp only [evalTrivPow, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    show (eqToHom (InvertibleSheaf.pullback_obj_obj f (TauCeti.tensorPow L k)).symm).app ⊤ _ = _ from
      eq_of_heq (eqToHom_app_heq _ _ _),
    monoidalTensorPowIso_pullback_sectionTensorPow f L k hV σ]
  change (TauCeti.tensorPowUnitIso (C := InvertibleSheaf Z) k).hom.hom.app ⊤
      ((TauCeti.tensorPowMapIso t k).hom.hom.app ⊤
        (sectionTensorPow ((InvertibleSheaf.pullback f).obj L) k σ')) = a' ^ k
  rw [tensorPowMapIso_hom_app_sectionTensorPow t k σ']
  trans (TauCeti.tensorPowUnitIso (C := InvertibleSheaf Z) k).hom.hom.app ⊤
      (sectionTensorPow (𝟙_ (InvertibleSheaf Z)) k (a' • one'))
  · exact congrArg (fun z ↦ (TauCeti.tensorPowUnitIso (C := InvertibleSheaf Z) k).hom.hom.app ⊤
      (sectionTensorPow (𝟙_ (InvertibleSheaf Z)) k z)) ha_sm
  · rw [sectionTensorPow_smul_ring, Scheme.Modules.Hom.app_smul,
      show (TauCeti.tensorPowUnitIso (C := InvertibleSheaf Z) k).hom.hom.app ⊤
          (sectionTensorPow (𝟙_ (InvertibleSheaf Z)) k one') = (1 : Γ(Z, ⊤)) from
        tensorPowUnitIso_hom_sectionTensorPow_one_gen k]
    exact mul_one (a' ^ k)

lemma evalTrivPow_pullback_eq {Z X₁ X₂ : Scheme.{0}} (f₁ : Z ⟶ X₁) (f₂ : X₁ ⟶ X₂)
    (L : InvertibleSheaf X₂)
    (t₁ : (InvertibleSheaf.pullback f₁).obj ((InvertibleSheaf.pullback f₂).obj L) ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X₂.Opens) (hV : ⊤ ≤ (f₁ ≫ f₂) ⁻¹ᵁ V)
    (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    let hV₁ : ⊤ ≤ f₁ ⁻¹ᵁ (f₂ ⁻¹ᵁ V) := by rwa [← Scheme.Hom.comp_preimage]
    evalTrivPow f₁ ((InvertibleSheaf.pullback f₂).obj L) t₁ k (f₂ ⁻¹ᵁ V) hV₁
        ((monoidalTensorPowIso (InvertibleSheaf.pullback f₂) L k).hom.hom.app (f₂ ⁻¹ᵁ V)
          ((eqToHom (InvertibleSheaf.pullback_obj_obj f₂ (TauCeti.tensorPow L k)).symm).app (f₂ ⁻¹ᵁ V)
            (f₂.pullbackSectionsLE (TauCeti.tensorPow L k).obj V (f₂ ⁻¹ᵁ V) le_rfl s))) =
      evalTrivPow (f₁ ≫ f₂) L ((InvertibleSheaf.pullbackComp f₁ f₂).symm.app L ≪≫ t₁) k V hV s := by
  intro hV₁
  let Lk := TauCeti.tensorPow L k
  let L₂k := TauCeti.tensorPow ((InvertibleSheaf.pullback f₂).obj L) k
  let m₂ := (monoidalTensorPowIso (InvertibleSheaf.pullback f₂) L k).hom.hom
  have hnat_s : f₁.pullbackSectionsLE L₂k.obj (f₂ ⁻¹ᵁ V) ⊤ hV₁
        (m₂.app (f₂ ⁻¹ᵁ V) (f₂.pullbackSectionsLE Lk.obj V (f₂ ⁻¹ᵁ V) le_rfl s)) =
      ((Scheme.Modules.pullback f₁).map m₂).app ⊤
        (f₁.pullbackSectionsLE ((Scheme.Modules.pullback f₂).obj Lk.obj) (f₂ ⁻¹ᵁ V) ⊤ hV₁
          (f₂.pullbackSectionsLE Lk.obj V (f₂ ⁻¹ᵁ V) le_rfl s)) :=
    (Scheme.Hom.pullbackSectionsLE_naturality f₁ ((Scheme.Modules.pullback f₂).obj Lk.obj)
      (f₂ ⁻¹ᵁ V) ⊤ hV₁ m₂ _).symm
  have hcomp_s : ((Scheme.Modules.pullbackComp f₁ f₂).inv.app Lk.obj).app ⊤
        ((f₁ ≫ f₂).pullbackSectionsLE Lk.obj V ⊤ hV s) =
      f₁.pullbackSectionsLE ((Scheme.Modules.pullback f₂).obj Lk.obj) (f₂ ⁻¹ᵁ V) ⊤ hV₁
        (f₂.pullbackSectionsLE Lk.obj V (f₂ ⁻¹ᵁ V) le_rfl s) := by
    have hc := Scheme.Hom.pullbackSectionsLE_comp_hom f₂ Lk.obj V f₁ (f₂ ⁻¹ᵁ V) le_rfl (W := ⊤) hV₁ s
    rw [← hc, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have hmor : (InvertibleSheaf.pullbackComp f₁ f₂).inv.app Lk ≫
      (InvertibleSheaf.pullback f₁).map (monoidalTensorPowIso (InvertibleSheaf.pullback f₂) L k).hom ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback f₁) ((InvertibleSheaf.pullback f₂).obj L) k).hom =
      (monoidalTensorPowIso (InvertibleSheaf.pullback (f₁ ≫ f₂)) L k).hom ≫
        (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp f₁ f₂).symm.app L) k).hom := by
    rw [← monoidalTensorPowIso_comp (InvertibleSheaf.pullback f₂) (InvertibleSheaf.pullback f₁) L k]
    exact monoidalTensorPowIso_natIso_inv (InvertibleSheaf.pullbackComp f₁ f₂) L k
  have hmor_full : (InvertibleSheaf.pullbackComp f₁ f₂).inv.app Lk ≫
      (InvertibleSheaf.pullback f₁).map (monoidalTensorPowIso (InvertibleSheaf.pullback f₂) L k).hom ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback f₁) ((InvertibleSheaf.pullback f₂).obj L) k).hom ≫
      (TauCeti.tensorPowMapIso t₁ k).hom ≫ (TauCeti.tensorPowUnitIso k).hom =
      (monoidalTensorPowIso (InvertibleSheaf.pullback (f₁ ≫ f₂)) L k).hom ≫
        (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp f₁ f₂).symm.app L ≪≫ t₁) k).hom ≫
        (TauCeti.tensorPowUnitIso k).hom := by
    rw [reassoc_of% hmor]; simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom,
      TauCeti.tensorPowMap_comp, Category.assoc]
  dsimp only [evalTrivPow]
  rw [show (eqToHom (InvertibleSheaf.pullback_obj_obj f₂ Lk).symm).app (f₂ ⁻¹ᵁ V) _ = _ from
        eq_of_heq (eqToHom_app_heq _ _ _),
      show (eqToHom (InvertibleSheaf.pullback_obj_obj f₁ L₂k).symm).app ⊤ _ = _ from
        eq_of_heq (eqToHom_app_heq _ _ _),
      show (eqToHom (InvertibleSheaf.pullback_obj_obj (f₁ ≫ f₂) Lk).symm).app ⊤ _ = _ from
        eq_of_heq (eqToHom_app_heq _ _ _),
      hnat_s, ← hcomp_s]
  have hpc_eq (z) : ((InvertibleSheaf.pullbackComp f₁ f₂).inv.app Lk).hom.app ⊤ z =
      ((Scheme.Modules.pullbackComp f₁ f₂).inv.app Lk.obj).app ⊤ z := by
    rw [InvertibleSheaf.pullbackComp_inv_app_hom, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact eq_of_heq ((eqToHom_app_heq _ _ _).trans
      (congrArg (fun w ↦ ((Scheme.Modules.pullbackComp f₁ f₂).inv.app Lk.obj).app ⊤ w)
        (eq_of_heq (eqToHom_app_heq _ _ _))).heq)
  have hpm_eq (z) : ((InvertibleSheaf.pullback f₁).map
        (monoidalTensorPowIso (InvertibleSheaf.pullback f₂) L k).hom).hom.app ⊤ z =
      ((Scheme.Modules.pullback f₁).map m₂).app ⊤ z := by
    rw [InvertibleSheaf.pullback_map, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact eq_of_heq ((eqToHom_app_heq _ _ _).trans
      (congrArg (fun w ↦ ((Scheme.Modules.pullback f₁).map m₂).app ⊤ w)
        (eq_of_heq (eqToHom_app_heq _ _ _))).heq)
  let x₀ : Γ(((InvertibleSheaf.pullback (f₁ ≫ f₂)).obj Lk).obj, ⊤) :=
    (f₁ ≫ f₂).pullbackSectionsLE Lk.obj V ⊤ hV s
  have happ := ConcreteCategory.congr_hom (congrArg (fun m ↦ m.hom.app ⊤) hmor_full) x₀
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app] at happ ⊢
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at happ
  refine Eq.trans ?_ happ
  exact congrArg _ ((congrArg (fun z ↦ ((Scheme.Modules.pullback f₁).map m₂).app ⊤ z)
    (hpc_eq x₀).symm).trans (hpm_eq _).symm)

lemma mapTensorPowIso_eq_monoidalTensorPowIso {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) (k : ℕ) :
    AnalyticFrame.mapTensorPowIso F X k = monoidalTensorPowIso F X k := by
  induction k with
  | zero =>
    apply Iso.ext
    simp [AnalyticFrame.mapTensorPowIso, monoidalTensorPowIso]
  | succ k ih =>
    apply Iso.ext
    simp [AnalyticFrame.mapTensorPowIso, monoidalTensorPowIso, ih]

lemma trivSections_eq_evalTrivPow {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T} (D : FormalTateHodgeTriv ω T I)
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    D.trivSections k V hV s =
      evalTrivPow D.ι ω (D.triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k V hV s := by
  dsimp only [FormalTateHodgeTriv.trivSections, AnalyticFrame.sectionsEquivOfTriv,
    AnalyticFrame.appLinearEquiv, FormalTateHodgeTriv.trivPow,
    FormalTateHodgeTriv.tensorPowTrivialIso, evalTrivPow, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_mk]
  rw [mapTensorPowIso_eq_monoidalTensorPowIso]
  have htr : ((InvertibleSheaf.trivialIsoTensorUnit (formalPuncturedSpec T I).toScheme).symm.hom).hom ≫
      (InvertibleSheaf.trivialObjIsoUnit (formalPuncturedSpec T I).toScheme).hom = 𝟙 _ := by
    rw [← InvertibleSheaf.trivialIsoTensorUnit_hom_hom]
    exact congrArg (·.hom) (InvertibleSheaf.trivialIsoTensorUnit _).inv_hom_id
  congr 1
  simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map,
    ObjectProperty.FullSubcategory.comp_hom, TauCeti.tensorPowMapIso_hom,
    TauCeti.tensorPowMap_comp, Category.assoc, htr, Category.comp_id]
  ext x; rfl

lemma evalViaTriv₁_eq_evalTrivPow {U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (η : Spec (.of ℂ) ⟶ U')
    (triv : (InvertibleSheaf.pullback η).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    evalViaTriv₁ η triv k s =
      fromUnitSpecℂ (evalTrivPow η ω triv k ⊤ (by simp) s) := by
  dsimp only [evalViaTriv₁, evalTrivPow]
  congr 1
  have htop : η.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ ⊤ (by simp) s =
      η.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s :=
    Scheme.Hom.pullbackSectionsLE_top η (TauCeti.tensorPow ω k).obj s
  rw [htop]
  exact ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app (U := ⊤) _ _) _

lemma evalTrivPow_one_eq_hodgeLinePowComplexEval {F : Type} [Field F] [NumberField F]
    {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (σ : Γ((hodgeLine ℂ A g).obj, ⊤)) :
    fromUnitSpecℂ ((hodgeLineComplexIso u h0 g hg).symm.hom.hom.app ⊤ σ) =
      hodgeLinePowComplexEval u h0 g hg 1 (((ρ_ (hodgeLine ℂ A g)).inv.hom.app ⊤) σ) := by
  have h1 : (ρ_ (hodgeLine ℂ A g)).inv ≫
      (TauCeti.tensorPowMapIso (hodgeLineComplexIso u h0 g hg).symm 1).hom ≫
      (TauCeti.tensorPowUnitIso 1).hom = (hodgeLineComplexIso u h0 g hg).symm.hom := by
    simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ, TauCeti.tensorPowMap_zero,
      TauCeti.tensorPowUnitIso_succ_hom, TauCeti.tensorPowUnitIso_zero, Iso.refl_hom,
      Category.comp_id, tensorHom_id]
    change (ρ_ (hodgeLine ℂ A g)).inv ≫
        (hodgeLineComplexIso u h0 g hg).symm.hom ▷ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≫
        (λ_ (𝟙_ (InvertibleSheaf (Spec (.of ℂ))))).hom = _
    rw [← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id]
  have happ := ConcreteCategory.congr_hom (congrArg (fun m ↦ m.hom.app ⊤) h1) σ
  simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at happ
  exact (congrArg fromUnitSpecℂ happ).symm

end EvalTrivPow

section IntegralSheafRatio

/-- Restriction of sections of an invertible sheaf on an integral scheme to any nonempty sub-open
is injective. -/
lemma invertibleSheaf_res_injective_of_isIntegral {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (L : InvertibleSheaf Y) {U' U : Y.Opens} [Nonempty U'] (hle : U' ≤ U) :
    Function.Injective (L.obj.presheaf.map (homOfLE hle).op) := by
  obtain ⟨ι, V, hV, eL⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
  intro s₁ s₂ hs
  refine TopCat.Presheaf.section_ext ⟨L.obj.presheaf, L.obj.isSheaf⟩ U s₁ s₂ fun x hx ↦ ?_
  have hx' : x ∈ (iSup V : Y.Opens) := by rw [hV]; trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx'
  have hne : Nonempty (V i) := ⟨⟨x, hxi⟩⟩
  have hne' : Nonempty (V i ⊓ U' : Y.Opens) :=
    ⟨⟨genericPoint Y, Scheme.genericPoint_mem (V i), Scheme.genericPoint_mem U'⟩⟩
  have hneU : Nonempty (V i ⊓ U : Y.Opens) := ⟨⟨x, hxi, hx⟩⟩
  let fr := PolFrames.ofTriv (M := L.obj) (fun j ↦ (eL j).some)
  have hres_O : Function.Injective (Y.presheaf.map
      (homOfLE (inf_le_inf_left (V i) hle : V i ⊓ U' ≤ V i ⊓ U)).op) := fun a b hab ↦ by
    apply Y.germToFunctionField_injective (V i ⊓ U)
    rw [← ConcreteCategory.congr_hom (Y.presheaf.germ_res
        (homOfLE (inf_le_inf_left (V i) hle)) (genericPoint Y) (Scheme.genericPoint_mem _)) a,
      ← ConcreteCategory.congr_hom (Y.presheaf.germ_res
        (homOfLE (inf_le_inf_left (V i) hle)) (genericPoint Y) (Scheme.genericPoint_mem _)) b]
    exact congrArg (Y.germToFunctionField (V i ⊓ U')) hab
  have h_inj : Function.Injective (L.obj.presheaf.map
      (homOfLE (inf_le_inf_left (V i) hle : V i ⊓ U' ≤ V i ⊓ U)).op) := fun u v huv ↦ by
    obtain ⟨a, rfl⟩ := (fr.bij i (V i ⊓ U) inf_le_left).2 u
    obtain ⟨b, rfl⟩ := (fr.bij i (V i ⊓ U) inf_le_left).2 v
    change L.obj.presheaf.map _ (a • fr.sec i (V i ⊓ U) inf_le_left) =
      L.obj.presheaf.map _ (b • fr.sec i (V i ⊓ U) inf_le_left) at huv
    rw [L.obj.map_smul, L.obj.map_smul, fr.map_sec] at huv
    rw [hres_O ((fr.bij i (V i ⊓ U') inf_le_left).1 huv)]
  have hres_eq : L.obj.presheaf.map (homOfLE (inf_le_right : V i ⊓ U ≤ U)).op s₁ =
      L.obj.presheaf.map (homOfLE (inf_le_right : V i ⊓ U ≤ U)).op s₂ := by
    apply h_inj
    change (L.obj.presheaf.map (homOfLE inf_le_right).op ≫
        L.obj.presheaf.map (homOfLE (inf_le_inf_left (V i) hle)).op) s₁ =
      (L.obj.presheaf.map (homOfLE inf_le_right).op ≫
        L.obj.presheaf.map (homOfLE (inf_le_inf_left (V i) hle)).op) s₂
    rw [← Functor.map_comp, ← op_comp,
      Subsingleton.elim (homOfLE (inf_le_inf_left (V i) hle) ≫ homOfLE inf_le_right)
        (homOfLE (inf_le_right : V i ⊓ U' ≤ U') ≫ homOfLE hle),
      op_comp, Functor.map_comp]
    exact congrArg (L.obj.presheaf.map (homOfLE inf_le_right).op) hs
  rw [← ConcreteCategory.congr_hom (L.obj.presheaf.germ_res
      (homOfLE (inf_le_right : V i ⊓ U ≤ U)) x ⟨hxi, hx⟩) s₁,
    ← ConcreteCategory.congr_hom (L.obj.presheaf.germ_res
      (homOfLE (inf_le_right : V i ⊓ U ≤ U)) x ⟨hxi, hx⟩) s₂]
  exact congrArg (L.obj.presheaf.germ (V i ⊓ U) x ⟨hxi, hx⟩) hres_eq

/-- Given an invertible sheaf `L` on an integral scheme `Y₀`, sections `s, e ∈ Γ(L, V₀)` with `e`
nonvanishing at `x : Spec ℂ ⟶ Y₀`, returns `V₁ ≤ V₀` (`LandsIn x V₁`), `a, b ∈ Γ(Y₀, V₁)` (`b ≠ 0`)
with `b • s|_{V₁} = a • e|_{V₁}`, and scalar-cancellation of `b` on any nonempty `U ≤ V₁`. -/
lemma exists_local_section_rel {Y₀ : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y₀]
    (L : InvertibleSheaf Y₀) {V₀ : Y₀.Opens} (s e : Γ(L.obj, V₀))
    (x : Spec (.of ℂ) ⟶ Y₀) (hx : LandsIn x V₀)
    (he_nz : x.pullbackSectionsLE L.obj V₀ ⊤ ((landsIn_iff_preimage_eq_top_gen x V₀).mp hx).ge e ≠ 0) :
    ∃ (V₁ : Y₀.Opens) (hle₁ : V₁ ≤ V₀) (_ : LandsIn x V₁) (a b : Γ(Y₀, V₁)) (_ : b ≠ 0),
      b • L.obj.presheaf.map (homOfLE hle₁).op s = a • L.obj.presheaf.map (homOfLE hle₁).op e ∧
      ∀ (U : Y₀.Opens) [Nonempty U] (hU : U ≤ V₁) (z₁ z₂ : Γ(L.obj, U)),
        Y₀.presheaf.map (homOfLE hU).op b • z₁ = Y₀.presheaf.map (homOfLE hU).op b • z₂ →
        z₁ = z₂ := by
  obtain ⟨ι, V, hV, eL⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
  have hxm : x (IsLocalRing.closedPoint ℂ) ∈ (iSup V : Y₀.Opens) := by rw [hV]; trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxm
  let V₁ : Y₀.Opens := V i ⊓ V₀
  have hle₁ : V₁ ≤ V₀ := inf_le_right
  have hx₁ : LandsIn x V₁ := landsIn_iff_mem.mpr ⟨hxi, landsIn_iff_mem.mp hx⟩
  have : Nonempty V₁ := ⟨⟨_, landsIn_iff_mem.mp hx₁⟩⟩
  let fr := PolFrames.ofTriv (M := L.obj) (fun j ↦ (eL j).some)
  let s₁ := L.obj.presheaf.map (homOfLE hle₁).op s
  let e₁ := L.obj.presheaf.map (homOfLE hle₁).op e
  obtain ⟨a, ha⟩ := (fr.bij i V₁ inf_le_left).2 s₁
  obtain ⟨b, hb_eq⟩ := (fr.bij i V₁ inf_le_left).2 e₁
  have hb : b ≠ 0 := fun hb0 ↦ he_nz <| by
    have he₁0 : e₁ = 0 := by dsimp only at hb_eq; rw [← hb_eq, hb0, zero_smul]
    rw [← Scheme.Hom.pullbackSectionsLE_map x L.obj V₀ ⊤
      ((landsIn_iff_preimage_eq_top_gen x V₀).mp hx).ge (homOfLE hle₁)
      ((landsIn_iff_preimage_eq_top_gen x V₁).mp hx₁).ge e]
    change x.pullbackSectionsLE L.obj V₁ ⊤ _ e₁ = 0; rw [he₁0, map_zero]
  have hrel₁ : b • s₁ = a • e₁ := by rw [← ha, ← hb_eq, smul_comm]
  refine ⟨V₁, hle₁, hx₁, a, b, hb, hrel₁, fun U _ hU z₁ z₂ hz ↦ ?_⟩
  let b' := Y₀.presheaf.map (homOfLE hU).op b
  have hb'_ne : b' ≠ 0 := fun h0 ↦ hb <| Y₀.germToFunctionField_injective V₁ <| by
    rw [← ConcreteCategory.congr_hom (Y₀.presheaf.germ_res (homOfLE hU)
      (genericPoint Y₀) (Scheme.genericPoint_mem U)) b]
    change (Y₀.germToFunctionField U).hom b' = _; rw [h0, map_zero, map_zero]
  obtain ⟨c₁, rfl⟩ := (fr.bij i U (hU.trans inf_le_left)).2 z₁
  obtain ⟨c₂, rfl⟩ := (fr.bij i U (hU.trans inf_le_left)).2 z₂
  rw [smul_smul, smul_smul] at hz
  have : IsDomain Γ(Y₀, U) :=
    Function.Injective.isDomain (Y₀.germToFunctionField U).hom (Y₀.germToFunctionField_injective U)
  rw [mul_left_cancel₀ hb'_ne ((fr.bij i U (hU.trans inf_le_left)).1 hz)]

end IntegralSheafRatio

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
