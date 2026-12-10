module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2LineBundleAux
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2LineBundleIsoP3
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2PullbackIso
import Lib.HilbertModularForms.Geometry.Engine.RMRigidifiedAutUnique
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Cocycle Condition & Descent of `N_{U♯}^{⊗2}` to `rmModuli2`

Extracts `rmModuli2_lb_h_comp` and `exists_rmModuli2_lineBundle_descent` from `RMForgetfulModuli`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma rigidified_pullHom_compat {S Y Q R B₃ : Scheme.{0}}
    {z : S ⟶ Y} {π_A : Y ⟶ Q} {p₁ p₂ : R ⟶ S}
    (P₂ : Limits.ChosenPullback π_A π_A)
    {M : InvertibleSheaf Y} (α : (Scheme.Modules.pullback z).obj M.obj ≅ 𝟙_ S.Modules)
    (ψ_rig : (Scheme.Modules.pullback P₂.p₁).obj M.obj ≅ (Scheme.Modules.pullback P₂.p₂).obj M.obj)
    {s₁₂ : R ⟶ P₂.pullback}
    (hs₁₂_1 : s₁₂ ≫ P₂.p₁ = p₁ ≫ z) (hs₁₂_2 : s₁₂ ≫ P₂.p₂ = p₂ ≫ z)
    (hψ_spec : (Scheme.Modules.pullback s₁₂).map ψ_rig.hom ≫
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification hs₁₂_2 M.obj α).hom =
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification hs₁₂_1 M.obj α).hom)
    {P₃_pb : Scheme.{0}} {s₁₂₃ : B₃ ⟶ P₃_pb} {m : B₃ ⟶ R}
    {p_ab : P₃_pb ⟶ P₂.pullback} {pa pb : P₃_pb ⟶ Y} {ba bb : B₃ ⟶ S}
    (hpa : p_ab ≫ P₂.p₁ = pa) (hpb : p_ab ≫ P₂.p₂ = pb) (hs_m : s₁₂₃ ≫ p_ab = m ≫ s₁₂)
    (hba : m ≫ p₁ = ba) (hbb : m ≫ p₂ = bb)
    (wa : s₁₂₃ ≫ pa = ba ≫ z) (wb : s₁₂₃ ≫ pb = bb ≫ z) :
    let Q_MX := (InvertibleSheaf.toQuasicoherent Y).obj M
    let hom_M : (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
      ObjectProperty.homMk ψ_rig.hom
    let R_MX : TauCeti.AlgebraicGeometry.RigidifiedLineBundle z := ⟨M, α⟩
    let La := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullback wa R_MX
    let Lb := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullback wb R_MX
    (Scheme.Modules.pullback s₁₂₃).map
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom hom_M p_ab pa pb hpa hpb).hom ≫
      Lb.rigidification.hom = La.rigidification.hom := by
  dsimp only
  let Q_MX := (InvertibleSheaf.toQuasicoherent Y).obj M
  let hom_M : (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
      (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
    ObjectProperty.homMk ψ_rig.hom
  have hw_a' : s₁₂₃ ≫ p_ab ≫ P₂.p₁ = (m ≫ p₁) ≫ z := by
    rw [← Category.assoc, hs_m, Category.assoc, hs₁₂_1, Category.assoc]
  have hw_b' : s₁₂₃ ≫ p_ab ≫ P₂.p₂ = (m ≫ p₂) ≫ z := by
    rw [← Category.assoc, hs_m, Category.assoc, hs₁₂_2, Category.assoc]
  have hc1 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification_comp
    hs₁₂_1 hs_m hw_a' M.obj α
  have hc2 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification_comp
    hs₁₂_2 hs_m hw_b' M.obj α
  have hnat := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification_naturality
    hs_m ψ_rig.hom _ _ hψ_spec
  have hcg1 := pullbackRigidification_congr_inv hpa hba hw_a' wa M.obj α
  have hcg2 := pullbackRigidification_congr hpb hbb hw_b' wb M.obj α
  have h_pull_eq : (Pseudofunctor.LocallyDiscreteOpToCat.pullHom hom_M p_ab pa pb hpa hpb).hom =
      (Scheme.Modules.pullbackCongr hpa).inv.app M.obj ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₁).inv.app M.obj ≫
        (Scheme.Modules.pullback p_ab).map ψ_rig.hom ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₂).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr hpb).hom.app M.obj :=
    (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_pullHom_hom hom_M p_ab pa pb hpa hpb).trans
      (TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom ψ_rig.hom p_ab pa pb hpa hpb)
  have h_map_eq : (Scheme.Modules.pullback s₁₂₃).map
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom hom_M p_ab pa pb hpa hpb).hom =
      (Scheme.Modules.pullback s₁₂₃).map ((Scheme.Modules.pullbackCongr hpa).inv.app M.obj ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₁).inv.app M.obj ≫
        (Scheme.Modules.pullback p_ab).map ψ_rig.hom ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₂).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr hpb).hom.app M.obj) :=
    congrArg (Scheme.Modules.pullback s₁₂₃).map h_pull_eq
  have h_goal : (Scheme.Modules.pullback s₁₂₃).map ((Scheme.Modules.pullbackCongr hpa).inv.app M.obj ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₁).inv.app M.obj ≫
        (Scheme.Modules.pullback p_ab).map ψ_rig.hom ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₂).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr hpb).hom.app M.obj) ≫
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification wb M.obj α).hom =
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification wa M.obj α).hom := by
    simp only [Functor.map_comp, Category.assoc]
    rw [hcg2, hc2, hnat, ← hc1,
      ← Category.assoc ((Scheme.Modules.pullback s₁₂₃).map
        ((Scheme.Modules.pullbackComp p_ab P₂.p₁).inv.app M.obj)),
      ← Functor.map_comp, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, hcg1]
  exact (congrArg (· ≫ _) h_map_eq).trans h_goal

private lemma iso5_hom {C : Type*} [Category C] {A₁ A₂ A₃ A₄ A₅ A₆ : C}
    (e₁ : A₂ ≅ A₁) (e₂ : A₃ ≅ A₂) (e₃ : A₃ ≅ A₄) (e₄ : A₄ ≅ A₅) (e₅ : A₅ ≅ A₆) :
    (e₁.symm ≪≫ e₂.symm ≪≫ e₃ ≪≫ e₄ ≪≫ e₅).hom =
      e₁.inv ≫ e₂.inv ≫ e₃.hom ≫ e₄.hom ≫ e₅.hom := rfl

private def pullHomIso {Y Q : Scheme.{0}} {π_A : Y ⟶ Q}
    (P₂ : Limits.ChosenPullback π_A π_A) (M : InvertibleSheaf Y)
    (ψ_rig : (Scheme.Modules.pullback P₂.p₁).obj M.obj ≅ (Scheme.Modules.pullback P₂.p₂).obj M.obj)
    {P₃_pb : Scheme.{0}} {pa pb : P₃_pb ⟶ Y} (p_ab : P₃_pb ⟶ P₂.pullback)
    (hpa : p_ab ≫ P₂.p₁ = pa) (hpb : p_ab ≫ P₂.p₂ = pb) :
    (Scheme.Modules.pullback pa).obj M.obj ≅ (Scheme.Modules.pullback pb).obj M.obj :=
  ((Scheme.Modules.pullbackCongr hpa).app M.obj).symm ≪≫
    ((Scheme.Modules.pullbackComp p_ab P₂.p₁).app M.obj).symm ≪≫
    (Scheme.Modules.pullback p_ab).mapIso ψ_rig ≪≫
    (Scheme.Modules.pullbackComp p_ab P₂.p₂).app M.obj ≪≫
    (Scheme.Modules.pullbackCongr hpb).app M.obj

private lemma pullHomIso_hom {Y Q : Scheme.{0}} {π_A : Y ⟶ Q}
    (P₂ : Limits.ChosenPullback π_A π_A) (M : InvertibleSheaf Y)
    (ψ_rig : (Scheme.Modules.pullback P₂.p₁).obj M.obj ≅ (Scheme.Modules.pullback P₂.p₂).obj M.obj)
    {P₃_pb : Scheme.{0}} {pa pb : P₃_pb ⟶ Y} (p_ab : P₃_pb ⟶ P₂.pullback)
    (hpa : p_ab ≫ P₂.p₁ = pa) (hpb : p_ab ≫ P₂.p₂ = pb) :
    (pullHomIso P₂ M ψ_rig p_ab hpa hpb).hom =
      (Scheme.Modules.pullbackCongr hpa).inv.app M.obj ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₁).inv.app M.obj ≫
        (Scheme.Modules.pullback p_ab).map ψ_rig.hom ≫
        (Scheme.Modules.pullbackComp p_ab P₂.p₂).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr hpb).hom.app M.obj := by
  exact iso5_hom _ _ ((Scheme.Modules.pullback p_ab).mapIso ψ_rig) _ _

private lemma pullHom_hom_eq_pullHomIso {Y Q : Scheme.{0}} {π_A : Y ⟶ Q}
    (P₂ : Limits.ChosenPullback π_A π_A) (M : InvertibleSheaf Y)
    (ψ_rig : (Scheme.Modules.pullback P₂.p₁).obj M.obj ≅ (Scheme.Modules.pullback P₂.p₂).obj M.obj)
    {P₃_pb : Scheme.{0}} {pa pb : P₃_pb ⟶ Y} (p_ab : P₃_pb ⟶ P₂.pullback)
    (hpa : p_ab ≫ P₂.p₁ = pa) (hpb : p_ab ≫ P₂.p₂ = pb) :
    let Q_MX := (InvertibleSheaf.toQuasicoherent Y).obj M
    let hom_M : (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
      ObjectProperty.homMk ψ_rig.hom
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom hom_M p_ab pa pb hpa hpb).hom =
      (pullHomIso P₂ M ψ_rig p_ab hpa hpb).hom := by
  dsimp only
  let Q_MX := (InvertibleSheaf.toQuasicoherent Y).obj M
  let hom_M : (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
      (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
    ObjectProperty.homMk ψ_rig.hom
  exact ((TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_pullHom_hom hom_M p_ab pa pb hpa hpb).trans
    (TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom ψ_rig.hom p_ab pa pb hpa hpb)).trans
      (pullHomIso_hom P₂ M ψ_rig p_ab hpa hpb).symm

private lemma rigidified_descentData_pullHom_comp {S Y Q R B₃ : Scheme.{0}}
    {z : S ⟶ Y} {π_A : Y ⟶ Q} {p₁ p₂ : R ⟶ S}
    (P₂ : Limits.ChosenPullback π_A π_A) (P₃ : Limits.ChosenPullback₃ P₂ P₂ P₂)
    (M : InvertibleSheaf Y) (α : (Scheme.Modules.pullback z).obj M.obj ≅ 𝟙_ S.Modules)
    (ψ_rig : (Scheme.Modules.pullback P₂.p₁).obj M.obj ≅ (Scheme.Modules.pullback P₂.p₂).obj M.obj)
    (s₁₂ : R ⟶ P₂.pullback) (hs₁₂_1 : s₁₂ ≫ P₂.p₁ = p₁ ≫ z) (hs₁₂_2 : s₁₂ ≫ P₂.p₂ = p₂ ≫ z)
    (hψ_spec : (Scheme.Modules.pullback s₁₂).map ψ_rig.hom ≫
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification hs₁₂_2 M.obj α).hom =
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification hs₁₂_1 M.obj α).hom)
    (s₁₂₃ : B₃ ⟶ P₃.pullback) (hs₁₂₃_inj : Function.Injective s₁₂₃.appTop.hom)
    (m₁₂ m₂₃ m₁₃ : B₃ ⟶ R) (b₁ b₂ b₃ : B₃ ⟶ S)
    (hm₁₂ : s₁₂₃ ≫ P₃.p₁₂ = m₁₂ ≫ s₁₂) (hm₂₃ : s₁₂₃ ≫ P₃.p₂₃ = m₂₃ ≫ s₁₂)
    (hm₁₃ : s₁₂₃ ≫ P₃.p₁₃ = m₁₃ ≫ s₁₂)
    (hb₁₂_1 : m₁₂ ≫ p₁ = b₁) (hb₁₂_2 : m₁₂ ≫ p₂ = b₂)
    (hb₂₃_1 : m₂₃ ≫ p₁ = b₂) (hb₂₃_2 : m₂₃ ≫ p₂ = b₃)
    (hb₁₃_1 : m₁₃ ≫ p₁ = b₁) (hb₁₃_2 : m₁₃ ≫ p₂ = b₃)
    (hw₁ : s₁₂₃ ≫ P₃.p₁ = b₁ ≫ z) (hw₂ : s₁₂₃ ≫ P₃.p₂ = b₂ ≫ z) (hw₃ : s₁₂₃ ≫ P₃.p₃ = b₃ ≫ z) :
    let Q_MX := (InvertibleSheaf.toQuasicoherent Y).obj M
    let hom_M : ∀ _ _ : PUnit.{1},
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
          (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
      fun _ _ ↦ ObjectProperty.homMk ψ_rig.hom
    ∀ i₁ i₂ i₃ : PUnit.{1},
      Pseudofunctor.DescentData'.pullHom' (i₁ := i₁) (i₂ := i₂) hom_M P₃.p P₃.p₁ P₃.p₂ P₃.w₁ P₃.w₂ ≫
        Pseudofunctor.DescentData'.pullHom' (i₁ := i₂) (i₂ := i₃) hom_M P₃.p P₃.p₂ P₃.p₃ P₃.w₂ P₃.w₃ =
      Pseudofunctor.DescentData'.pullHom' (i₁ := i₁) (i₂ := i₃) hom_M P₃.p P₃.p₁ P₃.p₃ P₃.w₁ P₃.w₃ := by
  intro Q_MX hom_M i₁ i₂ i₃; cases i₁; cases i₂; cases i₃
  let R_MX : TauCeti.AlgebraicGeometry.RigidifiedLineBundle z := ⟨M, α⟩
  let L₁ := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullback hw₁ R_MX
  let L₂ := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullback hw₂ R_MX
  let L₃ := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullback hw₃ R_MX
  let φ₁₂ := Pseudofunctor.DescentData'.pullHom' (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    hom_M P₃.p P₃.p₁ P₃.p₂ P₃.w₁ P₃.w₂
  let φ₂₃ := Pseudofunctor.DescentData'.pullHom' (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    hom_M P₃.p P₃.p₂ P₃.p₃ P₃.w₂ P₃.w₃
  let φ₁₃ := Pseudofunctor.DescentData'.pullHom' (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    hom_M P₃.p P₃.p₁ P₃.p₃ P₃.w₁ P₃.w₃
  have hφ₁₂ := Pseudofunctor.DescentData'.pullHom'_eq_pullHom (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    hom_M P₃.p P₃.p₁ P₃.p₂ P₃.p₁₂ P₃.w₁ P₃.w₂ P₃.p₁₂_p₁ P₃.p₁₂_p₂
  have hφ₂₃ := Pseudofunctor.DescentData'.pullHom'_eq_pullHom (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    hom_M P₃.p P₃.p₂ P₃.p₃ P₃.p₂₃ P₃.w₂ P₃.w₃ P₃.p₂₃_p₂ P₃.p₂₃_p₃
  have hφ₁₃ := Pseudofunctor.DescentData'.pullHom'_eq_pullHom (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    hom_M P₃.p P₃.p₁ P₃.p₃ P₃.p₁₃ P₃.w₁ P₃.w₃ P₃.p₁₃_p₁ P₃.p₁₃_p₃
  have h₁₂ : (Scheme.Modules.pullback s₁₂₃).map φ₁₂.hom ≫ L₂.rigidification.hom = L₁.rigidification.hom :=
    (congrArg (fun x ↦ (Scheme.Modules.pullback s₁₂₃).map x.hom ≫ L₂.rigidification.hom) hφ₁₂).trans
      (rigidified_pullHom_compat P₂ α ψ_rig hs₁₂_1 hs₁₂_2 hψ_spec P₃.p₁₂_p₁ P₃.p₁₂_p₂ hm₁₂ hb₁₂_1 hb₁₂_2 hw₁ hw₂)
  have h₂₃ : (Scheme.Modules.pullback s₁₂₃).map φ₂₃.hom ≫ L₃.rigidification.hom = L₂.rigidification.hom :=
    (congrArg (fun x ↦ (Scheme.Modules.pullback s₁₂₃).map x.hom ≫ L₃.rigidification.hom) hφ₂₃).trans
      (rigidified_pullHom_compat P₂ α ψ_rig hs₁₂_1 hs₁₂_2 hψ_spec P₃.p₂₃_p₂ P₃.p₂₃_p₃ hm₂₃ hb₂₃_1 hb₂₃_2 hw₂ hw₃)
  have h₁₃ : (Scheme.Modules.pullback s₁₂₃).map φ₁₃.hom ≫ L₃.rigidification.hom = L₁.rigidification.hom :=
    (congrArg (fun x ↦ (Scheme.Modules.pullback s₁₂₃).map x.hom ≫ L₃.rigidification.hom) hφ₁₃).trans
      (rigidified_pullHom_compat P₂ α ψ_rig hs₁₂_1 hs₁₂_2 hψ_spec P₃.p₁₃_p₁ P₃.p₁₃_p₃ hm₁₃ hb₁₃_1 hb₁₃_2 hw₁ hw₃)
  let e₁₂ := pullHomIso P₂ M ψ_rig P₃.p₁₂ P₃.p₁₂_p₁ P₃.p₁₂_p₂
  let e₂₃ := pullHomIso P₂ M ψ_rig P₃.p₂₃ P₃.p₂₃_p₂ P₃.p₂₃_p₃
  let e₁₃ := pullHomIso P₂ M ψ_rig P₃.p₁₃ P₃.p₁₃_p₁ P₃.p₁₃_p₃
  have he₁₂ : φ₁₂.hom = e₁₂.hom :=
    (congrArg (fun x ↦ x.hom) hφ₁₂).trans (pullHom_hom_eq_pullHomIso P₂ M ψ_rig P₃.p₁₂ P₃.p₁₂_p₁ P₃.p₁₂_p₂)
  have he₂₃ : φ₂₃.hom = e₂₃.hom :=
    (congrArg (fun x ↦ x.hom) hφ₂₃).trans (pullHom_hom_eq_pullHomIso P₂ M ψ_rig P₃.p₂₃ P₃.p₂₃_p₂ P₃.p₂₃_p₃)
  have he₁₃ : φ₁₃.hom = e₁₃.hom :=
    (congrArg (fun x ↦ x.hom) hφ₁₃).trans (pullHom_hom_eq_pullHomIso P₂ M ψ_rig P₃.p₁₃ P₃.p₁₃_p₁ P₃.p₁₃_p₃)
  have h₁₂' : (Scheme.Modules.pullback s₁₂₃).map e₁₂.hom ≫ L₂.rigidification.hom = L₁.rigidification.hom :=
    (congrArg (fun x ↦ (Scheme.Modules.pullback s₁₂₃).map x ≫ L₂.rigidification.hom) he₁₂.symm).trans h₁₂
  have h₂₃' : (Scheme.Modules.pullback s₁₂₃).map e₂₃.hom ≫ L₃.rigidification.hom = L₂.rigidification.hom :=
    (congrArg (fun x ↦ (Scheme.Modules.pullback s₁₂₃).map x ≫ L₃.rigidification.hom) he₂₃.symm).trans h₂₃
  have h₁₃' : (Scheme.Modules.pullback s₁₂₃).map e₁₃.hom ≫ L₃.rigidification.hom = L₁.rigidification.hom :=
    (congrArg (fun x ↦ (Scheme.Modules.pullback s₁₂₃).map x ≫ L₃.rigidification.hom) he₁₃.symm).trans h₁₃
  have hcoc : e₁₂.hom ≫ e₂₃.hom = e₁₃.hom := congrArg Iso.hom
    (rigidified_cocycle_of_injective_appTop s₁₂₃ hs₁₂₃_inj L₁ L₂ L₃ e₁₂ e₂₃ e₁₃ h₁₂' h₂₃' h₁₃')
  have h1223 : φ₁₂.hom ≫ φ₂₃.hom = e₁₂.hom ≫ e₂₃.hom :=
    (congrArg (· ≫ φ₂₃.hom) he₁₂).trans (congrArg (e₁₂.hom ≫ ·) he₂₃)
  have h_hom : φ₁₂.hom ≫ φ₂₃.hom = φ₁₃.hom := h1223.trans (hcoc.trans he₁₃.symm)
  have h_q : φ₁₂ ≫ φ₂₃ = φ₁₃ := ObjectProperty.hom_ext _ h_hom
  exact h_q

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_lb_h_comp {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    let Q_MX := (InvertibleSheaf.toQuasicoherent Xsh.A_U.left).obj (rmModuli2_lb_MX Xsh)
    let P₂ := rmModuli2_lb_P2 I
    let P₃ := rmModuli2_lb_P3 I
    let hom_M : ∀ _ _ : PUnit.{1},
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
          (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
      fun _ _ ↦ ObjectProperty.homMk (rmModuli2_lb_psiRig I).hom
    ∀ i₁ i₂ i₃ : PUnit.{1},
      Pseudofunctor.DescentData'.pullHom' (i₁ := i₁) (i₂ := i₂) hom_M P₃.p P₃.p₁ P₃.p₂ P₃.w₁ P₃.w₂ ≫
        Pseudofunctor.DescentData'.pullHom' (i₁ := i₂) (i₂ := i₃) hom_M P₃.p P₃.p₂ P₃.p₃ P₃.w₂ P₃.w₃ =
      Pseudofunctor.DescentData'.pullHom' (i₁ := i₁) (i₂ := i₃) hom_M P₃.p P₃.p₁ P₃.p₃ P₃.w₁ P₃.w₃ := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  have hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  exact rigidified_descentData_pullHom_comp (rmModuli2_lb_P2 I) (rmModuli2_lb_P3 I)
    (rmModuli2_lb_MX Xsh) (rmModuli2_lb_α Xsh) (rmModuli2_lb_psiRig I)
    (rmModuli2_lb_s12 I) (rmModuli2_lb_s12_p1 I) (rmModuli2_lb_s12_p2 I)
    (rmModuli2_lb_psiRig_spec I) (rmModuli2_lb_s123 I) (rmModuli2_lb_s123_inj I)
    (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) (rmModuli2_lb_r13 Xsh)
    (pullback.fst p₂ p₁ ≫ p₁) (pullback.snd p₂ p₁ ≫ p₁) (pullback.snd p₂ p₁ ≫ p₂)
    (rmModuli2_lb_s123_p12 I) (rmModuli2_lb_s123_p23 I) (rmModuli2_lb_s123_p13 I)
    rfl pullback.condition rfl rfl (hkp.lift_fst _ _ _) (hkp.lift_snd _ _ _)
    (rmModuli2_lb_s123_w1 I) (rmModuli2_lb_s123_w2 I) (rmModuli2_lb_s123_w3 I)

lemma exists_rmModuli2_lineBundle_descent {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    ∃ L₂ : InvertibleSheaf I.A_Q.left,
      LineBundleClass.pullback (rmModuli2_lb_πA I) (LineBundleClass.mk L₂) =
        (lineBundleToClass Xsh.N_U) ^ 2 *
          (LineBundleClass.pullback (toUnit Xsh.A_U ≫ AddMonObj.zero (X := Xsh.A_U)).left
            (lineBundleToClass Xsh.N_U))⁻¹ ^ 2 := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  have hprops := rmModuli2_quotient_props Xsh
  have : IsFinite (rmModuli2π Xsh) := hprops.1
  have : Flat (rmModuli2π Xsh) := hprops.2.1
  have : Surjective (rmModuli2π Xsh) := hprops.2.2.1
  let M_X := rmModuli2_lb_MX Xsh
  let π_A := rmModuli2_lb_πA I
  let P₂ := rmModuli2_lb_P2 I
  let P₃ := rmModuli2_lb_P3 I
  let Q_MX := (InvertibleSheaf.toQuasicoherent Xsh.A_U.left).obj M_X
  let hom_M : ∀ _ _ : PUnit.{1},
      (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
    fun _ _ ↦ ObjectProperty.homMk (rmModuli2_lb_psiRig I).hom
  have : ∀ (i j : PUnit.{1}), IsIso (hom_M i j) := fun _ _ ↦
    ⟨⟨ObjectProperty.homMk (rmModuli2_lb_psiRig I).inv,
      ObjectProperty.hom_ext _ (rmModuli2_lb_psiRig I).hom_inv_id,
      ObjectProperty.hom_ext _ (rmModuli2_lb_psiRig I).inv_hom_id⟩⟩
  let D'_M : TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.DescentData'
      (fun _ _ : PUnit.{1} ↦ P₂) (fun _ _ _ ↦ P₃) :=
    { obj _ := Q_MX, hom := hom_M,
      pullHom'_hom_self := rmModuli2_lb_h_self I, pullHom'_hom_comp := rmModuli2_lb_h_comp I }
  have hπA_fpqc : Sieve.ofArrows (fun _ : PUnit.{1} ↦ Xsh.A_U.left) (fun _ ↦ π_A) ∈
      Scheme.fpqcTopology I.A_Q.left := by
    have : IsIso I.eA.inv.left := (Over.forget _).map_isIso I.eA.inv
    have hpb_A : IsPullback ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app I.A_Q).left
        ((Over.pullback (rmModuli2π Xsh)).obj I.A_Q).hom I.A_Q.hom (rmModuli2π Xsh) :=
      IsPullback.of_hasPullback I.A_Q.hom (rmModuli2π Xsh)
    have : Flat ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app I.A_Q).left :=
      MorphismProperty.of_isPullback hpb_A.flip inferInstance
    have : Surjective ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app I.A_Q).left :=
      MorphismProperty.of_isPullback hpb_A.flip inferInstance
    have : QuasiCompact ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app I.A_Q).left :=
      MorphismProperty.of_isPullback hpb_A.flip inferInstance
    have : Flat π_A := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have : Surjective π_A := (Surjective.comp_iff _ _).mpr inferInstance
    have : QuasiCompact π_A := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have hs : Sieve.ofArrows (fun _ : PUnit.{1} ↦ Xsh.A_U.left) (fun _ ↦ π_A) =
        Sieve.generate (Presieve.singleton π_A) := le_antisymm
      (by rw [Sieve.ofArrows, Sieve.generate_le_iff]; rintro _ _ ⟨_⟩; exact Sieve.le_generate _ _ _ Presieve.singleton.mk)
      (by rw [Sieve.generate_le_iff]; rintro _ _ ⟨⟩; exact Sieve.ofArrows_mk _ _ PUnit.unit)
    rw [hs]; exact Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage _)
  obtain ⟨L₂, ⟨eL₂⟩⟩ :=
    TauCeti.AlgebraicGeometry.Descent.exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology
      (fun _ : PUnit.{1} ↦ π_A) hπA_fpqc D'_M.descentData fun _ ↦ M_X.property
  have hL₂_class : LineBundleClass.pullback π_A (LineBundleClass.mk L₂) = LineBundleClass.mk M_X := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    let e_app := Pseudofunctor.DescentData.isoApp eL₂ PUnit.unit
    exact ⟨{
      hom := e_app.hom.hom
      inv := e_app.inv.hom
      hom_inv_id := congrArg (fun x ↦ x.hom) e_app.hom_inv_id
      inv_hom_id := congrArg (fun x ↦ x.hom) e_app.inv_hom_id
    }⟩
  exact ⟨L₂, hL₂_class.trans (rmModuli2_lb_MX_eq Xsh)⟩

end Lib.HilbertModularForms.Geometry.Engine
