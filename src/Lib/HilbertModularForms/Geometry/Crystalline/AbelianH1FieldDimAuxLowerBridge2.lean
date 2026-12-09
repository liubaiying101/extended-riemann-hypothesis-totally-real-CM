module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge1
import Lib.HilbertModularForms.Geometry.Engine.RMRigidifiedAutUnique
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Quotient Picard Descent for `B / H`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms.Geometry.Engine
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section QuotientPicardDescent

private lemma mem_fpqcTopology_singleton {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f] :
    Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ X) (fun _ ↦ f) ∈ Scheme.fpqcTopology Y := by
  have hs : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ X) (fun _ ↦ f) = Sieve.generate (Presieve.singleton f) := le_antisymm
    (by rw [Sieve.ofArrows, Sieve.generate_le_iff]; rintro _ _ ⟨_⟩; exact Sieve.le_generate _ _ _ Presieve.singleton.mk)
    (by rw [Sieve.generate_le_iff]; rintro _ _ ⟨⟩; exact Sieve.ofArrows_mk _ _ PUnit.unit)
  rw [hs]; exact Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage f)

private lemma pullHom'_congr_q {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {κ : Type*}
    {S : C} {X : κ → C} {f : ∀ i, X i ⟶ S} {sq : ∀ i j, ChosenPullback (f i) (f j)}
    {obj obj' : ∀ i, F.obj (.mk (op (X i)))}
    (hom : ∀ i j, (F.map (sq i j).p₁.op.toLoc).toFunctor.obj (obj i) ⟶
      (F.map (sq i j).p₂.op.toLoc).toFunctor.obj (obj' j))
    {Y : C} (q₁ q₂ : Y ⟶ S) {i₁ i₂ : κ} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q₁) (hf₂ : f₂ ≫ f i₂ = q₁) (hf₁' : f₁ ≫ f i₁ = q₂) (hf₂' : f₂ ≫ f i₂ = q₂) :
    Pseudofunctor.DescentData'.pullHom' hom q₁ f₁ f₂ hf₁ hf₂ =
      Pseudofunctor.DescentData'.pullHom' hom q₂ f₁ f₂ hf₁' hf₂' := rfl

private lemma isIso_pullHom' {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {κ : Type*}
    {S : C} {X : κ → C} {f : ∀ i, X i ⟶ S} {sq : ∀ i j, ChosenPullback (f i) (f j)}
    {obj obj' : ∀ i, F.obj (.mk (op (X i)))}
    (hom : ∀ i j, (F.map (sq i j).p₁.op.toLoc).toFunctor.obj (obj i) ⟶
      (F.map (sq i j).p₂.op.toLoc).toFunctor.obj (obj' j))
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : κ} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) [IsIso (hom i₁ i₂)] :
    IsIso (Pseudofunctor.DescentData'.pullHom' hom q f₁ f₂ hf₁ hf₂) := by
  dsimp only [Pseudofunctor.DescentData'.pullHom', Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  infer_instance

private lemma comm_of_rigidified_iso {T T' T₂ X X' Y : Scheme.{u}}
    {s : T ⟶ X} {s' : T' ⟶ X'} {s₂ : T₂ ⟶ Y} (hs₂ : Function.Injective s₂.appTop.hom)
    {f : X' ⟶ X} {p₁ p₂ : Y ⟶ X'} {g : T' ⟶ T} {q₁ q₂ : T₂ ⟶ T'}
    (hcomp : p₁ ≫ f = p₂ ≫ f) (hg : q₁ ≫ g = q₂ ≫ g)
    (w : s' ≫ f = g ≫ s) (w₁ : s₂ ≫ p₁ = q₁ ≫ s') (w₂ : s₂ ≫ p₂ = q₂ ≫ s')
    (L₁ L₂ : RigidifiedLineBundle s)
    (e : (Scheme.Modules.pullback f).obj L₁.lineBundle.obj ≅ (Scheme.Modules.pullback f).obj L₂.lineBundle.obj)
    (he : (Scheme.Modules.pullback s').map e.hom ≫
        (RigidifiedLineBundle.pullbackRigidification w L₂.lineBundle.obj L₂.rigidification).hom =
      (RigidifiedLineBundle.pullbackRigidification w L₁.lineBundle.obj L₁.rigidification).hom) :
    (Scheme.Modules.pullback p₁).map e.hom ≫
      ((Scheme.Modules.pullbackComp p₁ f).hom.app L₂.lineBundle.obj ≫
        (Scheme.Modules.pullbackCongr hcomp).hom.app L₂.lineBundle.obj ≫
        (Scheme.Modules.pullbackComp p₂ f).inv.app L₂.lineBundle.obj) =
    ((Scheme.Modules.pullbackComp p₁ f).hom.app L₁.lineBundle.obj ≫
      (Scheme.Modules.pullbackCongr hcomp).hom.app L₁.lineBundle.obj ≫
      (Scheme.Modules.pullbackComp p₂ f).inv.app L₁.lineBundle.obj) ≫
      (Scheme.Modules.pullback p₂).map e.hom := by
  have wq₁ : s₂ ≫ p₁ ≫ f = (q₁ ≫ g) ≫ s := by rw [← Category.assoc, w₁, Category.assoc, w, Category.assoc]
  have wq₂ : s₂ ≫ p₂ ≫ f = (q₂ ≫ g) ≫ s := by rw [← Category.assoc, w₂, Category.assoc, w, Category.assoc]
  let φ₁ := (Scheme.Modules.pullback p₁).mapIso e ≪≫ (Scheme.Modules.pullbackComp p₁ f).app L₂.lineBundle.obj ≪≫
    (Scheme.Modules.pullbackCongr hcomp).app L₂.lineBundle.obj ≪≫ ((Scheme.Modules.pullbackComp p₂ f).app L₂.lineBundle.obj).symm
  let φ₂ := (Scheme.Modules.pullbackComp p₁ f).app L₁.lineBundle.obj ≪≫ (Scheme.Modules.pullbackCongr hcomp).app L₁.lineBundle.obj ≪≫
    ((Scheme.Modules.pullbackComp p₂ f).app L₁.lineBundle.obj).symm ≪≫ (Scheme.Modules.pullback p₂).mapIso e
  let r₁ := RigidifiedLineBundle.pullbackRigidification w₁ ((Scheme.Modules.pullback f).obj L₁.lineBundle.obj)
    (RigidifiedLineBundle.pullbackRigidification w L₁.lineBundle.obj L₁.rigidification)
  let r₂ := RigidifiedLineBundle.pullbackRigidification w₂ ((Scheme.Modules.pullback f).obj L₂.lineBundle.obj)
    (RigidifiedLineBundle.pullbackRigidification w L₂.lineBundle.obj L₂.rigidification)
  let R₁ : RigidifiedLineBundle s₂ := ⟨(InvertibleSheaf.pullback p₁).obj ((InvertibleSheaf.pullback f).obj L₁.lineBundle), r₁⟩
  let R₂ : RigidifiedLineBundle s₂ := ⟨(InvertibleSheaf.pullback p₂).obj ((InvertibleSheaf.pullback f).obj L₂.lineBundle), r₂⟩
  have hrig₁ : (Scheme.Modules.pullback s₂).map φ₁.hom ≫ r₂.hom = r₁.hom := by
    dsimp only [φ₁, r₁, r₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
    simp only [Functor.map_comp, Category.assoc]
    rw [← RigidifiedLineBundle.pullbackRigidification_comp w w₂ wq₂ L₂.lineBundle.obj L₂.rigidification,
      ← Category.assoc _ _ (RigidifiedLineBundle.pullbackRigidification _ _ _).hom, ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      pullbackRigidification_congr hcomp hg wq₁ wq₂ L₂.lineBundle.obj L₂.rigidification,
      RigidifiedLineBundle.pullbackRigidification_comp w w₁ wq₁ L₂.lineBundle.obj L₂.rigidification]
    exact RigidifiedLineBundle.pullbackRigidification_naturality w₁ e.hom _ _ he
  have hrig₂ : (Scheme.Modules.pullback s₂).map φ₂.hom ≫ r₂.hom = r₁.hom := by
    dsimp only [φ₂, r₁, r₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
    simp only [Functor.map_comp, Category.assoc]
    rw [RigidifiedLineBundle.pullbackRigidification_naturality w₂ e.hom _ _ he,
      ← RigidifiedLineBundle.pullbackRigidification_comp w w₂ wq₂ L₁.lineBundle.obj L₁.rigidification,
      ← Category.assoc _ _ (RigidifiedLineBundle.pullbackRigidification _ _ _).hom, ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      pullbackRigidification_congr hcomp hg wq₁ wq₂ L₁.lineBundle.obj L₁.rigidification]
    exact RigidifiedLineBundle.pullbackRigidification_comp w w₁ wq₁ L₁.lineBundle.obj L₁.rigidification
  have hφ := congrArg Iso.hom (rigidifiedLineBundle_iso_unique_of_injective_appTop s₂ hs₂ R₁ R₂ φ₁ φ₂ hrig₁ hrig₂)
  dsimp only [φ₁, φ₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv] at hφ
  rw [Category.assoc, Category.assoc]; exact hφ

private def qcoh_homMkOfIsPullback_gen {X X' Y : Scheme.{u}} {f : X' ⟶ X} {p₁ p₂ : Y ⟶ X'}
    (hpb : IsPullback p₁ p₂ f f)
    {D₁ D₂ : Descent.qcohPseudofunctor.DescentData (fun _ : PUnit.{u + 1} ↦ f)}
    (φ : (D₁.obj PUnit.unit).obj ⟶ (D₂.obj PUnit.unit).obj)
    (hcomm : (Scheme.Modules.pullback p₁).map φ ≫ Descent.qcohDescentDataHom.{u, u} f D₂ p₁ p₂ hpb.w =
      Descent.qcohDescentDataHom.{u, u} f D₁ p₁ p₂ hpb.w ≫ (Scheme.Modules.pullback p₂).map φ) : D₁ ⟶ D₂ :=
  Pseudofunctor.DescentData.homMkOfIsPullback (fun _ ↦ ObjectProperty.homMk φ) (fun _ _ ↦ hpb) fun i j ↦ by
    cases i; cases j; refine ObjectProperty.hom_ext _ ?_
    rw [Descent.qcohDescentDataHom_eq.{u, u} (p₁ ≫ f) p₁ p₂ rfl hpb.w.symm,
      Descent.qcohDescentDataHom_eq.{u, u} (p₁ ≫ f) p₁ p₂ rfl hpb.w.symm] at hcomm
    exact hcomm

private lemma qcoh_homMkOfIsPullback_gen_hom {X X' Y : Scheme.{u}} {f : X' ⟶ X} {p₁ p₂ : Y ⟶ X'}
    (hpb : IsPullback p₁ p₂ f f)
    {D₁ D₂ : Descent.qcohPseudofunctor.DescentData (fun _ : PUnit.{u + 1} ↦ f)}
    (φ : (D₁.obj PUnit.unit).obj ⟶ (D₂.obj PUnit.unit).obj) (hcomm) :
    ((qcoh_homMkOfIsPullback_gen hpb φ hcomm).hom PUnit.unit).hom = φ :=
  congrArg InducedCategory.Hom.hom (Pseudofunctor.DescentData.homMkOfIsPullback_hom _ _ _ PUnit.unit)

private lemma qcoh_iso_of_isPullback {X X' Y : Scheme.{u}} {f : X' ⟶ X} [Flat f] [Surjective f] [QuasiCompact f]
    {p₁ p₂ : Y ⟶ X'} (hpb : IsPullback p₁ p₂ f f) {N₁ N₂ : X.Modules} [N₁.IsQuasicoherent] [N₂.IsQuasicoherent]
    (e : (Scheme.Modules.pullback f).obj N₁ ≅ (Scheme.Modules.pullback f).obj N₂)
    (hcomm : (Scheme.Modules.pullback p₁).map e.hom ≫
        ((Scheme.Modules.pullbackComp p₁ f).hom.app N₂ ≫ (Scheme.Modules.pullbackCongr hpb.w).hom.app N₂ ≫
          (Scheme.Modules.pullbackComp p₂ f).inv.app N₂) =
      ((Scheme.Modules.pullbackComp p₁ f).hom.app N₁ ≫ (Scheme.Modules.pullbackCongr hpb.w).hom.app N₁ ≫
        (Scheme.Modules.pullbackComp p₂ f).inv.app N₁) ≫ (Scheme.Modules.pullback p₂).map e.hom) :
    Nonempty (N₁ ≅ N₂) := by
  let Dp : PUnit.{u + 1} → (X' ⟶ X) := fun _ ↦ f
  have := Descent.qcohPseudofunctor.isEquivalence_toDescentData Dp (mem_fpqcTopology_singleton f)
  let F := Descent.qcohPseudofunctor.toDescentData Dp
  have : F.Full := inferInstance; have : F.Faithful := inferInstance
  let M₁ : QuasicoherentSheaf X := ⟨N₁, inferInstance⟩; let M₂ : QuasicoherentSheaf X := ⟨N₂, inferInstance⟩
  let M₁' : Descent.qcohPseudofunctor.obj (.mk (op X)) := M₁; let M₂' : Descent.qcohPseudofunctor.obj (.mk (op X)) := M₂
  have hcomm_inv : (Scheme.Modules.pullback p₁).map e.inv ≫
      ((Scheme.Modules.pullbackComp p₁ f).hom.app N₁ ≫ (Scheme.Modules.pullbackCongr hpb.w).hom.app N₁ ≫
        (Scheme.Modules.pullbackComp p₂ f).inv.app N₁) =
      ((Scheme.Modules.pullbackComp p₁ f).hom.app N₂ ≫ (Scheme.Modules.pullbackCongr hpb.w).hom.app N₂ ≫
        (Scheme.Modules.pullbackComp p₂ f).inv.app N₂) ≫ (Scheme.Modules.pullback p₂).map e.inv := by
    rw [← cancel_epi ((Scheme.Modules.pullback p₁).map e.hom),
      ← Functor.map_comp_assoc, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc _ _ ((Scheme.Modules.pullback p₂).map e.inv),
      hcomm, Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  let e_hom : F.obj M₁' ⟶ F.obj M₂' := qcoh_homMkOfIsPullback_gen hpb
    (D₁ := Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor) (f := Dp) M₁')
    (D₂ := Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor) (f := Dp) M₂')
    e.hom (by rw [Descent.qcohDescentDataHom_ofObj.{u, u} M₂ p₁ p₂ hpb.w, Descent.qcohDescentDataHom_ofObj.{u, u} M₁ p₁ p₂ hpb.w]; exact hcomm)
  let e_inv : F.obj M₂' ⟶ F.obj M₁' := qcoh_homMkOfIsPullback_gen hpb
    (D₁ := Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor) (f := Dp) M₂')
    (D₂ := Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor) (f := Dp) M₁')
    e.inv (by rw [Descent.qcohDescentDataHom_ofObj.{u, u} M₁ p₁ p₂ hpb.w, Descent.qcohDescentDataHom_ofObj.{u, u} M₂ p₁ p₂ hpb.w]; exact hcomm_inv)
  let e_iso : F.obj M₁' ≅ F.obj M₂' :=
    { hom := e_hom, inv := e_inv
      hom_inv_id := Pseudofunctor.DescentData.hom_ext fun i ↦ by
        cases i; apply ObjectProperty.hom_ext
        have h1 : (e_hom.hom PUnit.unit).hom = e.hom := qcoh_homMkOfIsPullback_gen_hom hpb _ _
        have h2 : (e_inv.hom PUnit.unit).hom = e.inv := qcoh_homMkOfIsPullback_gen_hom hpb _ _
        exact (congrArg₂ (· ≫ ·) h1 h2).trans e.hom_inv_id
      inv_hom_id := Pseudofunctor.DescentData.hom_ext fun i ↦ by
        cases i; apply ObjectProperty.hom_ext
        have h1 : (e_inv.hom PUnit.unit).hom = e.inv := qcoh_homMkOfIsPullback_gen_hom hpb _ _
        have h2 : (e_hom.hom PUnit.unit).hom = e.hom := qcoh_homMkOfIsPullback_gen_hom hpb _ _
        exact (congrArg₂ (· ≫ ·) h1 h2).trans e.inv_hom_id }
  let u := (Functor.FullyFaithful.ofFullyFaithful F).preimageIso e_iso
  exact ⟨⟨u.hom.hom, u.inv.hom, congrArg (·.hom) u.hom_inv_id, congrArg (·.hom) u.inv_hom_id⟩⟩

private lemma lineBundle_eq_of_rigidifiedPullback {L : Type u} [Field L] (B : AbelianVariety L) {T T' : Over (Spec (.of L))} (p : T' ⟶ T)
    [Flat p.left] [Surjective p.left] [IsFinite p.left] (L₁ L₂ : RigidifiedLineBundle (unitSec B T))
    (h12 : RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B p) (RigidifiedLineBundleClass.mk L₁) =
      RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B p) (RigidifiedLineBundleClass.mk L₂)) :
    LineBundleClass.mk L₁.lineBundle = LineBundleClass.mk L₂.lineBundle := by
  rw [RigidifiedLineBundleClass.pullback_mk, RigidifiedLineBundleClass.pullback_mk, RigidifiedLineBundleClass.mk_eq_mk_iff] at h12
  obtain ⟨e, he⟩ := h12; let f := (p ▷ B.toOver).left; have hpb := isPullback_whiskerRight (B := B.toOver) p
  have : Flat f := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have : IsFinite f := MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip inferInstance
  have : L₁.lineBundle.obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj L₁.lineBundle
  have : L₂.lineBundle.obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj L₂.lineBundle
  let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom); let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
  let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
  have hpb2 : IsPullback (q₁ ▷ B.toOver).left (q₂ ▷ B.toOver).left f f := (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).isPullback
  let e' : (Scheme.Modules.pullback f).obj L₁.lineBundle.obj ≅ (Scheme.Modules.pullback f).obj L₂.lineBundle.obj := e
  exact LineBundleClass.mk_eq_mk_iff.mpr <| qcoh_iso_of_isPullback hpb2 e' <|
    comm_of_rigidified_iso (injective_appTop_unitSec B T₂) hpb2.w pullback.condition
      (unitSec_comp_whiskerRight B p) (unitSec_comp_whiskerRight B q₁) (unitSec_comp_whiskerRight B q₂) L₁ L₂ e' he

lemma lineBundle_eq_one_of_pullback_eq_one {L : Type u} [Field L] (B : AbelianVariety L) {T T' : Over (Spec (.of L))} (p : T' ⟶ T)
    [Flat p.left] [Surjective p.left] [IsFinite p.left] (K : InvertibleSheaf (T ⊗ B.toOver).left)
    (hKT : LineBundleClass.pullback (unitSec B T) (LineBundleClass.mk K) = 1) (hKp : LineBundleClass.pullback (p ▷ B.toOver).left (LineBundleClass.mk K) = 1) :
    LineBundleClass.mk K = 1 := by
  obtain ⟨α⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [LineBundleClass.pullback_mk] at hKT)
  obtain ⟨e₀⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [LineBundleClass.pullback_mk] at hKp)
  let α' : (Scheme.Modules.pullback (unitSec B T)).obj K.obj ≅ 𝟙_ T.left.Modules := α
  let e₀' : (Scheme.Modules.pullback (p ▷ B.toOver).left).obj K.obj ≅ 𝟙_ (T' ⊗ B.toOver).left.Modules := e₀
  let fstB := (fst T' B.toOver).left; have hsec : unitSec B T' ≫ fstB = 𝟙 T'.left := baseChangeSection_fst B.toOver.hom (MonObj.one (X := B.toOver)).left ((MonObj.one (X := B.toOver)).w.trans Over.tensorUnit_hom) T'
  let u₀ := (Scheme.Modules.pullbackObjUnitIso (unitSec B T')).symm ≪≫ ((Scheme.Modules.pullback (unitSec B T')).mapIso e₀').symm ≪≫ RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B p) K.obj α'
  let e₁ := e₀' ≪≫ (Scheme.Modules.pullbackObjUnitIso fstB).symm ≪≫ (Scheme.Modules.pullback fstB).mapIso u₀ ≪≫ Scheme.Modules.pullbackObjUnitIso fstB
  have hunit : (Scheme.Modules.pullback (unitSec B T')).map (Scheme.Modules.pullbackObjUnitIso fstB).hom ≫ (Scheme.Modules.pullbackObjUnitIso (unitSec B T')).hom =
      (Scheme.Modules.pullbackComp (unitSec B T') fstB).hom.app (𝟙_ _) ≫ (Scheme.Modules.pullbackCongr hsec).hom.app (𝟙_ _) ≫ (Scheme.Modules.pullbackId T'.left).hom.app (𝟙_ _) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (unitSec B T') fstB).inv.app (𝟙_ _)), Scheme.Modules.pullbackObjUnitIso_comp, ← Scheme.Modules.pullbackObjUnitIso_id, ← Scheme.Modules.pullbackObjUnitIso_congr hsec]
    simp only [Iso.inv_hom_id_app_assoc]
  have he₁ : (Scheme.Modules.pullback (unitSec B T')).map e₁.hom ≫ (Scheme.Modules.pullbackObjUnitIso (unitSec B T')).hom = (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B p) K.obj α').hom := by
    dsimp only [e₁, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]; simp only [Functor.map_comp, Category.assoc]
    rw [hunit, ← Category.assoc _ ((pullbackComp (unitSec B T') fstB).hom.app (𝟙_ _))]
    erw [(Scheme.Modules.pullbackComp (unitSec B T') fstB).hom.naturality u₀.hom]
    rw [Category.assoc, ← Category.assoc _ ((pullbackCongr hsec).hom.app (𝟙_ _)), (Scheme.Modules.pullbackCongr hsec).hom.naturality u₀.hom, Category.assoc,
      (Scheme.Modules.pullbackId T'.left).hom.naturality u₀.hom, Functor.id_map]
    have hfst_inv : (Scheme.Modules.pullback (unitSec B T')).map (Scheme.Modules.pullbackObjUnitIso fstB).inv ≫ (Scheme.Modules.pullbackComp (unitSec B T') fstB).hom.app (𝟙_ _) ≫ (Scheme.Modules.pullbackCongr hsec).hom.app (𝟙_ _) ≫ (Scheme.Modules.pullbackId T'.left).hom.app (𝟙_ _) = (Scheme.Modules.pullbackObjUnitIso (unitSec B T')).hom := by
      rw [← cancel_epi ((Scheme.Modules.pullback (unitSec B T')).map (Scheme.Modules.pullbackObjUnitIso fstB).hom), ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, hunit]
    rw [reassoc_of% hfst_inv]
    dsimp only [u₀, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_hom]; simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]; rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hres := lineBundle_eq_of_rigidifiedPullback B p ⟨K, α'⟩ (RigidifiedLineBundle.trivial (unitSec B T)) (by rw [RigidifiedLineBundleClass.pullback_mk, RigidifiedLineBundleClass.pullback_trivial, RigidifiedLineBundleClass.mk_eq_mk_iff]; exact ⟨e₁, he₁⟩)
  exact hres.trans (by rw [← RigidifiedLineBundleClass.toLineBundleClass_mk, RigidifiedLineBundleClass.toLineBundleClass_trivial])

private lemma pullbackRigidification_congr_left {T Y T' Y' : Scheme.{u}} {s : T ⟶ Y} {s' : T' ⟶ Y'}
    {h : Y' ⟶ Y} {g₁ g₂ : T' ⟶ T} (hg : g₁ = g₂) (w₁ : s' ≫ h = g₁ ≫ s) (w₂ : s' ≫ h = g₂ ≫ s)
    (L : Y.Modules) (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (RigidifiedLineBundle.pullbackRigidification w₁ L α).hom = (RigidifiedLineBundle.pullbackRigidification w₂ L α).hom := by
  subst hg; rfl

private lemma comp_eq_of_pullbackRigidification {T₀ T' Y X' : Scheme.{u}}
    {s₀ : T₀ ⟶ Y} (hs₀ : Function.Injective s₀.appTop.hom) {s' : T' ⟶ X'}
    {f₁ f₂ f₃ : Y ⟶ X'} {g₁ g₂ g₃ : T₀ ⟶ T'}
    (w₁ : s₀ ≫ f₁ = g₁ ≫ s') (w₂ : s₀ ≫ f₂ = g₂ ≫ s') (w₃ : s₀ ≫ f₃ = g₃ ≫ s') (L' : RigidifiedLineBundle s')
    (φ₁₂ : (Scheme.Modules.pullback f₁).obj L'.lineBundle.obj ⟶ (Scheme.Modules.pullback f₂).obj L'.lineBundle.obj)
    (φ₂₃ : (Scheme.Modules.pullback f₂).obj L'.lineBundle.obj ⟶ (Scheme.Modules.pullback f₃).obj L'.lineBundle.obj)
    (φ₁₃ : (Scheme.Modules.pullback f₁).obj L'.lineBundle.obj ⟶ (Scheme.Modules.pullback f₃).obj L'.lineBundle.obj)
    [IsIso φ₁₃]
    (h₁₂ : (Scheme.Modules.pullback s₀).map φ₁₂ ≫ (RigidifiedLineBundle.pullbackRigidification w₂ L'.lineBundle.obj L'.rigidification).hom =
      (RigidifiedLineBundle.pullbackRigidification w₁ L'.lineBundle.obj L'.rigidification).hom)
    (h₂₃ : (Scheme.Modules.pullback s₀).map φ₂₃ ≫ (RigidifiedLineBundle.pullbackRigidification w₃ L'.lineBundle.obj L'.rigidification).hom =
      (RigidifiedLineBundle.pullbackRigidification w₂ L'.lineBundle.obj L'.rigidification).hom)
    (h₁₃ : (Scheme.Modules.pullback s₀).map φ₁₃ ≫ (RigidifiedLineBundle.pullbackRigidification w₃ L'.lineBundle.obj L'.rigidification).hom =
      (RigidifiedLineBundle.pullbackRigidification w₁ L'.lineBundle.obj L'.rigidification).hom) :
    φ₁₂ ≫ φ₂₃ = φ₁₃ := by
  let r₁ := (RigidifiedLineBundle.pullbackRigidification w₁ L'.lineBundle.obj L'.rigidification).hom
  have hinv : (Scheme.Modules.pullback s₀).map (inv φ₁₃) ≫ r₁ =
      (RigidifiedLineBundle.pullbackRigidification w₃ L'.lineBundle.obj L'.rigidification).hom := by
    rw [← cancel_epi ((Scheme.Modules.pullback s₀).map φ₁₃), ← Functor.map_comp_assoc,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]; exact h₁₃.symm
  have hrig : (Scheme.Modules.pullback s₀).map ((φ₁₂ ≫ φ₂₃) ≫ inv φ₁₃) ≫ r₁ = r₁ := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hinv, h₂₃, h₁₂]
  have hid : (φ₁₂ ≫ φ₂₃) ≫ inv φ₁₃ = 𝟙 _ :=
    eq_id_of_pullback_map_eq_id s₀ hs₀ ((InvertibleSheaf.pullback f₁).obj L'.lineBundle) _
      ((cancel_mono r₁).mp (hrig.trans (Category.id_comp _).symm))
  calc φ₁₂ ≫ φ₂₃ = ((φ₁₂ ≫ φ₂₃) ≫ inv φ₁₃) ≫ φ₁₃ := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = φ₁₃ := by rw [hid, Category.id_comp]

private lemma exists_descendLineBundle_self {L : Type u} [Field L] (B : AbelianVariety L) {T T' : Over (Spec (.of L))} (p : T' ⟶ T)
    (L' : RigidifiedLineBundle (unitSec B T'))
    (φ : (Scheme.Modules.pullback (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₁).obj L'.lineBundle.obj ⟶
      (Scheme.Modules.pullback (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₂).obj L'.lineBundle.obj)
    (hφ : let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom)
      let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
      let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
      (Scheme.Modules.pullback (unitSec B T₂)).map φ ≫ (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B q₂) L'.lineBundle.obj L'.rigidification).hom =
        (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B q₁) L'.lineBundle.obj L'.rigidification).hom) :
    let Dp : PUnit.{u + 1} → ((T' ⊗ B.toOver).left ⟶ (T ⊗ B.toOver).left) := fun _ ↦ (p ▷ B.toOver).left
    let sq := sqTensor (B := B.toOver) p
    let M' : Descent.qcohPseudofunctor.obj (.mk (op (T' ⊗ B.toOver).left)) :=
      (⟨L'.lineBundle.obj, InvertibleSheaf.isQuasicoherent_obj L'.lineBundle⟩ : QuasicoherentSheaf (T' ⊗ B.toOver).left)
    let dhom : ∀ i j : PUnit.{u + 1}, (Descent.qcohPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj M' ⟶ (Descent.qcohPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj M' := fun _ _ ↦ ObjectProperty.homMk φ
    ∀ i : PUnit.{u + 1}, Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom (Dp i) (i₁ := i) (i₂ := i) (𝟙 _) (𝟙 _) = 𝟙 _ := by
  intro Dp sq M' dhom i; cases i; apply ObjectProperty.hom_ext
  have h1 : (𝟙 T' ▷ B.toOver).left = 𝟙 (T' ⊗ B.toOver).left := by rw [MonoidalCategory.id_whiskerRight]; rfl
  have hrig := pullbackRigidification_pullHom' B p L' L' φ hφ (𝟙 T') (𝟙 T') rfl h1 h1 (by rw [Over.id_left, Category.id_comp, Category.comp_id]) (by rw [Over.id_left, Category.id_comp, Category.comp_id])
  let L1 : RigidifiedLineBundle (unitSec B T') := ⟨(InvertibleSheaf.pullback (𝟙 (T' ⊗ B.toOver).left)).obj L'.lineBundle, RigidifiedLineBundle.pullbackRigidification (by rw [Category.comp_id, Category.id_comp] : unitSec B T' ≫ 𝟙 _ = 𝟙 _ ≫ unitSec B T') L'.lineBundle.obj L'.rigidification⟩
  have hq := congrArg InducedCategory.Hom.hom (pullHom'_congr_q dhom (Dp PUnit.unit) (𝟙 _ ≫ Dp PUnit.unit) (i₁ := PUnit.unit) (i₂ := PUnit.unit) (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) rfl rfl)
  rw [hq]
  exact eq_id_of_pullback_map_eq_id (unitSec B T') (injective_appTop_unitSec B T') L1.lineBundle _ ((cancel_mono L1.rigidification.hom).mp (hrig.trans (Category.id_comp _).symm))

private lemma exists_descendLineBundle_comp {L : Type u} [Field L] (B : AbelianVariety L) {T T' : Over (Spec (.of L))} (p : T' ⟶ T)
    (L' : RigidifiedLineBundle (unitSec B T'))
    (φ : (Scheme.Modules.pullback (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₁).obj L'.lineBundle.obj ⟶
      (Scheme.Modules.pullback (sqTensor (B := B.toOver) p PUnit.unit PUnit.unit).p₂).obj L'.lineBundle.obj)
    [hφ_iso : IsIso φ]
    (hφ : let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom)
      let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
      let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
      (Scheme.Modules.pullback (unitSec B T₂)).map φ ≫ (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B q₂) L'.lineBundle.obj L'.rigidification).hom =
        (RigidifiedLineBundle.pullbackRigidification (unitSec_comp_whiskerRight B q₁) L'.lineBundle.obj L'.rigidification).hom) :
    let Dp : PUnit.{u + 1} → ((T' ⊗ B.toOver).left ⟶ (T ⊗ B.toOver).left) := fun _ ↦ (p ▷ B.toOver).left
    let sq := sqTensor (B := B.toOver) p; let sq₃ := sq₃Tensor (B := B.toOver) p
    let M' : Descent.qcohPseudofunctor.obj (.mk (op (T' ⊗ B.toOver).left)) :=
      (⟨L'.lineBundle.obj, InvertibleSheaf.isQuasicoherent_obj L'.lineBundle⟩ : QuasicoherentSheaf (T' ⊗ B.toOver).left)
    let dhom : ∀ i j : PUnit.{u + 1}, (Descent.qcohPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj M' ⟶ (Descent.qcohPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj M' := fun _ _ ↦ ObjectProperty.homMk φ
    ∀ i₁ i₂ i₃ : PUnit.{u + 1},
      Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom (sq₃ i₁ i₂ i₃).p (i₁ := i₁) (i₂ := i₂) (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).w₁ (sq₃ i₁ i₂ i₃).w₂ ≫
        Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom (sq₃ i₁ i₂ i₃).p (i₁ := i₂) (i₂ := i₃) (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₃ (sq₃ i₁ i₂ i₃).w₂ (sq₃ i₁ i₂ i₃).w₃ =
      Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom (sq₃ i₁ i₂ i₃).p (i₁ := i₁) (i₂ := i₃) (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₃ (sq₃ i₁ i₂ i₃).w₁ (sq₃ i₁ i₂ i₃).w₃ := by
  intro Dp sq sq₃ M' dhom i₁ i₂ i₃; cases i₁; cases i₂; cases i₃; apply ObjectProperty.hom_ext
  let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom)
  let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
  let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
  let T₃ := Over.mk (pullback.fst q₂.left q₁.left ≫ T₂.hom)
  let r₁ : T₃ ⟶ T₂ := Over.homMk (pullback.fst q₂.left q₁.left) rfl; let r₂ : T₃ ⟶ T₂ := Over.homMk (pullback.snd q₂.left q₁.left) (by rw [← Over.w q₁, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w q₂]; rfl)
  have hrq : r₁ ≫ q₂ = r₂ ≫ q₁ := Over.OverMorphism.ext pullback.condition
  let s3 := sq₃ PUnit.unit PUnit.unit PUnit.unit
  have h1 : ((r₁ ≫ q₁) ▷ B.toOver).left = s3.p₁ := by simp only [MonoidalCategory.comp_whiskerRight, Over.comp_left]; rfl
  have h2a : ((r₁ ≫ q₂) ▷ B.toOver).left = s3.p₂ := by simp only [MonoidalCategory.comp_whiskerRight, Over.comp_left]; rfl
  have h2b : ((r₂ ≫ q₁) ▷ B.toOver).left = s3.p₂ := by rw [← hrq]; exact h2a
  have h3 : ((r₂ ≫ q₂) ▷ B.toOver).left = s3.p₃ := by simp only [MonoidalCategory.comp_whiskerRight, Over.comp_left]; rfl
  have hg12 : (r₁ ≫ q₁) ≫ p = (r₁ ≫ q₂) ≫ p := by rw [Category.assoc, Category.assoc]; congr 1; exact Over.OverMorphism.ext pullback.condition
  have hg23 : (r₂ ≫ q₁) ≫ p = (r₂ ≫ q₂) ≫ p := by rw [Category.assoc, Category.assoc]; congr 1; exact Over.OverMorphism.ext pullback.condition
  have hs1 : s3.p₁ ≫ Dp PUnit.unit = s3.p := s3.w₁
  have hs2 : s3.p₂ ≫ Dp PUnit.unit = s3.p := s3.w₂
  have hs3 : s3.p₃ ≫ Dp PUnit.unit = s3.p := s3.w₃
  let φinv : (Scheme.Modules.pullback (sq PUnit.unit PUnit.unit).p₂).obj L'.lineBundle.obj ⟶
      (Scheme.Modules.pullback (sq PUnit.unit PUnit.unit).p₁).obj L'.lineBundle.obj := @inv _ _ _ _ φ hφ_iso
  have : IsIso (dhom PUnit.unit PUnit.unit) :=
    ⟨ObjectProperty.homMk φinv, ObjectProperty.hom_ext _ (@IsIso.hom_inv_id _ _ _ _ φ hφ_iso), ObjectProperty.hom_ext _ (@IsIso.inv_hom_id _ _ _ _ φ hφ_iso)⟩
  let ψ₁₃ := Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom s3.p (i₁ := PUnit.unit) (i₂ := PUnit.unit) s3.p₁ s3.p₃ hs1 hs3
  have hψ₁₃_iso : IsIso ψ₁₃ := isIso_pullHom' dhom s3.p s3.p₁ s3.p₃ hs1 hs3
  have hφ₁₃_iso : IsIso ψ₁₃.hom := ⟨(inv ψ₁₃).hom, congrArg InducedCategory.Hom.hom (IsIso.hom_inv_id ψ₁₃), congrArg InducedCategory.Hom.hom (IsIso.inv_hom_id ψ₁₃)⟩
  have w1 : unitSec B T₃ ≫ s3.p₁ = (r₁ ≫ q₁).left ≫ unitSec B T' := by rw [← h1, unitSec_comp_whiskerRight]
  have w2a : unitSec B T₃ ≫ s3.p₂ = (r₁ ≫ q₂).left ≫ unitSec B T' := by rw [← h2a, unitSec_comp_whiskerRight]
  have w2b : unitSec B T₃ ≫ s3.p₂ = (r₂ ≫ q₁).left ≫ unitSec B T' := by rw [← h2b, unitSec_comp_whiskerRight]
  have w3 : unitSec B T₃ ≫ s3.p₃ = (r₂ ≫ q₂).left ≫ unitSec B T' := by rw [← h3, unitSec_comp_whiskerRight]
  have hw2ab : (RigidifiedLineBundle.pullbackRigidification w2b L'.lineBundle.obj L'.rigidification).hom = (RigidifiedLineBundle.pullbackRigidification w2a L'.lineBundle.obj L'.rigidification).hom :=
    pullbackRigidification_congr_left (congrArg CommaMorphism.left hrq).symm w2b w2a L'.lineBundle.obj L'.rigidification
  have hrig {g₁ g₂ : T₃ ⟶ T'} (hg : g₁ ≫ p = g₂ ≫ p) {f₁ f₂ : (T₃ ⊗ B.toOver).left ⟶ (T' ⊗ B.toOver).left}
      (hf₁ : (g₁ ▷ B.toOver).left = f₁) (hf₂ : (g₂ ▷ B.toOver).left = f₂)
      (hw1 : unitSec B T₃ ≫ f₁ = g₁.left ≫ unitSec B T') (hw2 : unitSec B T₃ ≫ f₂ = g₂.left ≫ unitSec B T')
      (hsf1 : f₁ ≫ Dp PUnit.unit = s3.p) (hsf2 : f₂ ≫ Dp PUnit.unit = s3.p) :
      (Scheme.Modules.pullback (unitSec B T₃)).map (Pseudofunctor.DescentData'.pullHom' (F := Descent.qcohPseudofunctor) (f := Dp) dhom s3.p (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hsf1 hsf2).hom ≫
        (RigidifiedLineBundle.pullbackRigidification hw2 L'.lineBundle.obj L'.rigidification).hom =
        (RigidifiedLineBundle.pullbackRigidification hw1 L'.lineBundle.obj L'.rigidification).hom := by
    have hq := congrArg InducedCategory.Hom.hom (pullHom'_congr_q dhom s3.p (f₁ ≫ Dp PUnit.unit) (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hsf1 hsf2 rfl (hsf2.trans hsf1.symm))
    rw [hq]; exact pullbackRigidification_pullHom' B p L' L' φ hφ g₁ g₂ hg hf₁ hf₂ hw1 hw2
  have h12 := hrig hg12 h1 h2a w1 w2a hs1 hs2
  have h23 := (hrig hg23 h2b h3 w2b w3 hs2 hs3).trans hw2ab
  have h13 := hrig (hg12.trans (by rw [hrq]; exact hg23)) h1 h3 w1 w3 hs1 hs3
  exact @comp_eq_of_pullbackRigidification _ _ _ _ (unitSec B T₃) (injective_appTop_unitSec B T₃) (unitSec B T')
    s3.p₁ s3.p₂ s3.p₃ (r₁ ≫ q₁).left (r₁ ≫ q₂).left (r₂ ≫ q₂).left w1 w2a w3 L' _ _ _ hφ₁₃_iso h12 h23 h13

lemma exists_descendLineBundle {L : Type u} [Field L] (B : AbelianVariety L) {T T' : Over (Spec (.of L))} (p : T' ⟶ T)
    [Flat p.left] [Surjective p.left] [IsFinite p.left] (L' : RigidifiedLineBundle (unitSec B T'))
    (h12 : let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom)
      let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
      let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
      RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B q₁) (RigidifiedLineBundleClass.mk L') =
        RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B q₂) (RigidifiedLineBundleClass.mk L')) :
    ∃ M₀ : InvertibleSheaf (T ⊗ B.toOver).left, LineBundleClass.pullback (p ▷ B.toOver).left (LineBundleClass.mk M₀) = LineBundleClass.mk L'.lineBundle := by
  dsimp only at h12; rw [RigidifiedLineBundleClass.pullback_mk, RigidifiedLineBundleClass.pullback_mk, RigidifiedLineBundleClass.mk_eq_mk_iff] at h12
  obtain ⟨e, he⟩ := h12; let f := (p ▷ B.toOver).left; have hpb := isPullback_whiskerRight (B := B.toOver) p
  have : Flat f := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have : IsFinite f := MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip inferInstance
  let sq := sqTensor (B := B.toOver) p; let sq₃ := sq₃Tensor (B := B.toOver) p
  let Dp : PUnit.{u + 1} → _ := fun _ ↦ f
  let M' : Descent.qcohPseudofunctor.obj (.mk (op (T' ⊗ B.toOver).left)) := (⟨L'.lineBundle.obj, InvertibleSheaf.isQuasicoherent_obj L'.lineBundle⟩ : QuasicoherentSheaf (T' ⊗ B.toOver).left)
  let dhom : ∀ i j : PUnit.{u + 1}, (Descent.qcohPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj M' ⟶ (Descent.qcohPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj M' := fun _ _ ↦ ObjectProperty.homMk e.hom
  let D' : Descent.qcohPseudofunctor.DescentData' (f := Dp) sq sq₃ :=
    { obj := fun _ ↦ M'
      hom := dhom
      pullHom'_hom_self := exists_descendLineBundle_self B p L' e.hom he
      pullHom'_hom_comp := @exists_descendLineBundle_comp L _ B T T' p L' e.hom e.isIso_hom he }
  obtain ⟨M₀, ⟨isoD⟩⟩ := Descent.exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology Dp (mem_fpqcTopology_singleton f) D'.descentData (fun _ ↦ L'.lineBundle.property)
  exact ⟨M₀, by rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]; exact ⟨⟨(isoD.hom.hom PUnit.unit).hom, (isoD.inv.hom PUnit.unit).hom, congrArg (fun x ↦ (x.hom PUnit.unit).hom) isoD.hom_inv_id, congrArg (fun x ↦ (x.hom PUnit.unit).hom) isoD.inv_hom_id⟩⟩⟩

end QuotientPicardDescent
end Lib.HilbertModularForms.Geometry.Crystalline
