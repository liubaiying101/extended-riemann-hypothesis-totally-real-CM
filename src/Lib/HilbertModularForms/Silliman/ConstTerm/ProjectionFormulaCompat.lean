module

public import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaBaseChange
import Mathlib.Tactic.Lemma

/-!
# Base-Change Compatibility for `tensorPowPushforwardIso`

1. `pullbackTrivializationOfCommSq`: pulls back a boundary trivialization along `CommSq g_Z i' i p_bc`.
2. `tensorPowPushforwardIso_baseChange`: compatibility of `tensorPowPushforwardIso` with
   `pushforwardBaseChange` along any commutative square `w : CommSq g_Z i' i p_bc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section BaseChange

/-- Pulling back a trivialization along a commutative square `w : CommSq g_Z i' i p_bc` of
schemes. -/
def pullbackTrivializationOfCommSq {Z Z' Y Y' : Scheme.{0}} {g_Z : Z' ⟶ Z} {i' : Z' ⟶ Y'}
    {i : Z ⟶ Y} {p_bc : Y' ⟶ Y} (w : CommSq g_Z i' i p_bc) (ℒ : InvertibleSheaf Y)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) :
    (InvertibleSheaf.pullback i').obj ((InvertibleSheaf.pullback p_bc).obj ℒ) ≅
      InvertibleSheaf.trivial Z' :=
  let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ
  let α_i : (pullback i).obj ℒ.obj ≅ 𝟙_ Z.Modules :=
    eqToIso (InvertibleSheaf.pullback_obj_obj i ℒ).symm ≪≫
      (SheafOfModules.isInvertible Z).ι.mapIso (e0 ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj i' ℒ') ≪≫
      (pullback i').mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ)) ≪≫
      RigidifiedLineBundle.pullbackRigidification w.w.symm ℒ.obj α_i ≪≫
      ((SheafOfModules.isInvertible Z').ι.mapIso
        (InvertibleSheaf.trivialIsoTensorUnit Z')).symm)

/-- Under `pullback i' ⊣ pushforward i'`, `(pushforwardBaseChange w).app M` transposes to
`pullbackComp ≫ pullbackCongr ≫ pullbackComp⁻¹ ≫ g_Z^* (counit_i M)`. -/
lemma homEquiv_symm_pushforwardBaseChange {Z Z' Y Y' : Scheme.{0}} {g_Z : Z' ⟶ Z} {i' : Z' ⟶ Y'}
    {i : Z ⟶ Y} {p_bc : Y' ⟶ Y} (w : CommSq g_Z i' i p_bc) (M : Z.Modules) :
    ((pullbackPushforwardAdjunction i').homEquiv _ _).symm
        ((pushforwardBaseChange w).app M) =
      (pullbackComp i' p_bc).hom.app ((pushforward i).obj M) ≫
        (pullbackCongr w.w.symm).hom.app ((pushforward i).obj M) ≫
        (pullbackComp g_Z i).inv.app ((pushforward i).obj M) ≫
        (pullback g_Z).map ((pullbackPushforwardAdjunction i).counit.app M) := by
  apply ((pullbackPushforwardAdjunction i').homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  have h1 := pullback_map_unit_comp_pushforwardBaseChange_app w ((pushforward i).obj M)
  have h2 := (pushforwardBaseChange w).naturality ((pullbackPushforwardAdjunction i).counit.app M)
  dsimp only [Functor.comp_map] at h2
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  erw [← reassoc_of% h1, ← h2]
  rw [← Category.assoc, ← Functor.map_comp,
    (pullbackPushforwardAdjunction i).right_triangle_components, (pullback p_bc).map_id,
    Category.id_comp]
  rfl

private lemma pullbackTensorPowTrivialIso_zero {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (ℒ : InvertibleSheaf Y) (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) :
    (pullbackTensorPowTrivialIso i ℒ e0 0).hom = (pullbackObjUnitIso i).hom := by
  simp only [pullbackTensorPowTrivialIso, pullbackTensorPowIso, InvertibleSheaf.tensorPowTrivialIso_def,
    TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_zero,
    Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map, Iso.refl_hom, eqToIso.hom,
    Category.assoc, Category.id_comp, Iso.symm_hom, Iso.inv_hom_id]
  rfl

private lemma pullbackTensorPowTrivialIso_succ {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (ℒ : InvertibleSheaf Y) (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z)
    (q : ℕ) :
    (pullbackTensorPowTrivialIso i ℒ e0 (q + 1)).hom =
      Functor.OplaxMonoidal.δ (pullback i) ℒ.obj (TauCeti.tensorPow ℒ q).obj ≫
        ((eqToIso (InvertibleSheaf.pullback_obj_obj i ℒ).symm).hom ≫
            (SheafOfModules.isInvertible Z).ι.map
              (e0.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom) ⊗ₘ
          (pullbackTensorPowTrivialIso i ℒ e0 q).hom) ≫
        (λ_ (𝟙_ Z.Modules)).hom := by
  have h_inv_succ : (TauCeti.tensorPowMapIso e0 (q + 1)).hom ≫
      ((InvertibleSheaf.tensorPowTrivialIso Z (q + 1)).hom ≫
        (InvertibleSheaf.trivialIsoTensorUnit Z).hom) =
      ((e0.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom) ⊗ₘ
        ((TauCeti.tensorPowMapIso e0 q).hom ≫
          ((InvertibleSheaf.tensorPowTrivialIso Z q).hom ≫
            (InvertibleSheaf.trivialIsoTensorUnit Z).hom))) ≫
        (λ_ (𝟙_ (InvertibleSheaf Z))).hom := by
    simp only [InvertibleSheaf.tensorPowTrivialIso_def, TauCeti.tensorPowMapIso_hom,
      TauCeti.tensorPowMap_succ, TauCeti.tensorPowUnitIso_succ, Iso.trans_hom, Iso.symm_hom,
      Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, ← leftUnitor_naturality, ← Category.assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    simp only [Category.assoc]
  have h_mod := congrArg (SheafOfModules.isInvertible Z).ι.map h_inv_succ
  have h_ι_tens : ∀ {A B C D : InvertibleSheaf Z} (f : A ⟶ B) (g : C ⟶ D),
      (SheafOfModules.isInvertible Z).ι.map (f ⊗ₘ g) =
        (SheafOfModules.isInvertible Z).ι.map f ⊗ₘ (SheafOfModules.isInvertible Z).ι.map g :=
    fun _ _ ↦ rfl
  simp only [pullbackTensorPowTrivialIso, pullbackTensorPowIso, Iso.trans_hom, asIso_hom,
    eqToIso.hom, Functor.mapIso_hom, Category.assoc]
  erw [tensorIso_hom]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← (SheafOfModules.isInvertible Z).ι.map_comp,
    ← (SheafOfModules.isInvertible Z).ι.map_comp, h_mod,
    (SheafOfModules.isInvertible Z).ι.map_comp, h_ι_tens]
  erw [tensorHom_comp_tensorHom_assoc]
  simp only [ObjectProperty.ι_map]
  rfl

private lemma pullbackTensorPowTrivialIso_baseChange {Z Z' Y Y' : Scheme.{0}} {g_Z : Z' ⟶ Z}
    {i' : Z' ⟶ Y'} {i : Z ⟶ Y} {p_bc : Y' ⟶ Y} (w : CommSq g_Z i' i p_bc)
    (ℒ : InvertibleSheaf Y)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    let e0' := pullbackTrivializationOfCommSq w ℒ e0
    (pullback i').map ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc
        (TauCeti.tensorPow ℒ q))).symm ≪≫ pullbackTensorPowIso p_bc ℒ q).hom ≫
      (pullbackTensorPowTrivialIso i' ((InvertibleSheaf.pullback p_bc).obj ℒ) e0' q).hom =
      (RigidifiedLineBundle.pullbackRigidification w.w.symm (TauCeti.tensorPow ℒ q).obj
        (pullbackTensorPowTrivialIso i ℒ e0 q)).hom := by
  intro e0'
  let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ
  induction q with
  | zero =>
    rw [RigidifiedLineBundle.pullbackRigidification_hom]
    rw [pullbackTensorPowTrivialIso_zero i' ℒ' e0', pullbackTensorPowTrivialIso_zero i ℒ e0]
    simp only [pullbackTensorPowIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    change (pullback i').map (pullbackObjUnitIso p_bc).hom ≫ (pullbackObjUnitIso i').hom =
      (pullbackComp i' p_bc).hom.app (𝟙_ Y.Modules) ≫
        (pullbackCongr w.w.symm).hom.app (𝟙_ Y.Modules) ≫
        (pullbackComp g_Z i).inv.app (𝟙_ Y.Modules) ≫
        (pullback g_Z).map (pullbackObjUnitIso i).hom ≫ (pullbackObjUnitIso g_Z).hom
    rw [← Iso.hom_inv_id_app_assoc (pullbackComp g_Z i) (𝟙_ Y.Modules)
        ((pullback g_Z).map (pullbackObjUnitIso i).hom ≫ (pullbackObjUnitIso g_Z).hom),
      ← Category.assoc _ ((pullbackComp g_Z i).inv.app _),
      Scheme.Modules.pullbackObjUnitIso_comp g_Z i, Category.assoc,
      Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackObjUnitIso_congr w.w.symm,
      ← Scheme.Modules.pullbackObjUnitIso_comp i' p_bc, Iso.hom_inv_id_app_assoc]
  | succ q ih =>
    rw [RigidifiedLineBundle.pullbackRigidification_hom]
    rw [pullbackTensorPowTrivialIso_succ i' ℒ' e0' q, pullbackTensorPowTrivialIso_succ i ℒ e0 q]
    simp only [pullbackTensorPowIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, eqToIso.hom,
      Functor.map_comp, Category.assoc]
    erw [tensorIso_hom]
    rw [← Functor.map_comp_assoc, eqToIso.inv, eqToHom_trans, eqToHom_refl,
      (pullback i').map_id, Category.id_comp]
    have h_e0' : (pullback i').map (eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ).symm).hom ≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj i' ℒ').symm).hom ≫
        (SheafOfModules.isInvertible Z').ι.map
          (e0'.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z').hom) =
        (RigidifiedLineBundle.pullbackRigidification w.w.symm ℒ.obj
          (eqToIso (InvertibleSheaf.pullback_obj_obj i ℒ).symm ≪≫
            (SheafOfModules.isInvertible Z).ι.mapIso
              (e0 ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z))).hom := by
      simp only [e0', pullbackTrivializationOfCommSq, ObjectProperty.isoMk_hom,
        ObjectProperty.ι_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
        eqToIso.hom]
      change (pullback i').map (eqToHom _) ≫ eqToHom _ ≫
          ((eqToHom _ ≫ (pullback i').map (eqToHom _) ≫
            (RigidifiedLineBundle.pullbackRigidification w.w.symm ℒ.obj
              (eqToIso (InvertibleSheaf.pullback_obj_obj i ℒ).symm ≪≫
                (SheafOfModules.isInvertible Z).ι.mapIso
                  (e0 ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z))).hom ≫
              (InvertibleSheaf.trivialIsoTensorUnit Z').inv.hom) ≫
            (InvertibleSheaf.trivialIsoTensorUnit Z').hom.hom) = _
      simp only [Category.assoc]
      rw [show (InvertibleSheaf.trivialIsoTensorUnit Z').inv.hom ≫
            (InvertibleSheaf.trivialIsoTensorUnit Z').hom.hom = 𝟙 (𝟙_ Z'.Modules) from
          congrArg (SheafOfModules.isInvertible Z').ι.map
            (InvertibleSheaf.trivialIsoTensorUnit Z').inv_hom_id,
        Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl, (pullback i').map_id,
        Category.id_comp]
    have h_lhs : (pullback i').map (Functor.OplaxMonoidal.δ (pullback p_bc) ℒ.obj
          (TauCeti.tensorPow ℒ q).obj) ≫
        (pullback i').map ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ).symm).hom ⊗ₘ
          (pullbackTensorPowIso p_bc ℒ q).hom) ≫
        Functor.OplaxMonoidal.δ (pullback i') ℒ'.obj (TauCeti.tensorPow ℒ' q).obj ≫
        ((eqToIso (InvertibleSheaf.pullback_obj_obj i' ℒ').symm).hom ≫
            (SheafOfModules.isInvertible Z').ι.map
              (e0'.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z').hom) ⊗ₘ
          (pullbackTensorPowTrivialIso i' ℒ' e0' q).hom) ≫
        (λ_ (𝟙_ Z'.Modules)).hom =
        (pullback i').map (Functor.OplaxMonoidal.δ (pullback p_bc) ℒ.obj
          (TauCeti.tensorPow ℒ q).obj) ≫
        Functor.OplaxMonoidal.δ (pullback i') ((pullback p_bc).obj ℒ.obj)
          ((pullback p_bc).obj (TauCeti.tensorPow ℒ q).obj) ≫
        ((RigidifiedLineBundle.pullbackRigidification w.w.symm ℒ.obj
            (eqToIso (InvertibleSheaf.pullback_obj_obj i ℒ).symm ≪≫
              (SheafOfModules.isInvertible Z).ι.mapIso
                (e0 ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z))).hom ⊗ₘ
          (RigidifiedLineBundle.pullbackRigidification w.w.symm (TauCeti.tensorPow ℒ q).obj
            (pullbackTensorPowTrivialIso i ℒ e0 q)).hom) ≫
        (λ_ (𝟙_ Z'.Modules)).hom := by
      have ih' : (pullback i').map (pullbackTensorPowIso p_bc ℒ q).hom ≫
          (pullbackTensorPowTrivialIso i' ℒ' e0' q).hom =
          (RigidifiedLineBundle.pullbackRigidification w.w.symm (TauCeti.tensorPow ℒ q).obj
            (pullbackTensorPowTrivialIso i ℒ e0 q)).hom := by
        have h1 := ih
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.inv] at h1
        exact h1
      let g_pow : (pullback p_bc).obj (TauCeti.tensorPow ℒ q).obj ⟶
          (TauCeti.tensorPow ℒ' q).obj := (pullbackTensorPowIso p_bc ℒ q).hom
      have ih'' : (pullback i').map g_pow ≫ (pullbackTensorPowTrivialIso i' ℒ' e0' q).hom =
          (RigidifiedLineBundle.pullbackRigidification w.w.symm (TauCeti.tensorPow ℒ q).obj
            (pullbackTensorPowTrivialIso i ℒ e0 q)).hom := ih'
      have hδ : (pullback i').map ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ).symm).hom ⊗ₘ
            g_pow) ≫ Functor.OplaxMonoidal.δ (pullback i') ℒ'.obj (TauCeti.tensorPow ℒ' q).obj =
          Functor.OplaxMonoidal.δ (pullback i') ((pullback p_bc).obj ℒ.obj)
            ((pullback p_bc).obj (TauCeti.tensorPow ℒ q).obj) ≫
          ((pullback i').map (eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ).symm).hom ⊗ₘ
            (pullback i').map g_pow) :=
        (Functor.OplaxMonoidal.δ_natural (pullback i')
          (eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ).symm).hom g_pow).symm
      congr 1
      change (pullback i').map ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc ℒ).symm).hom ⊗ₘ
          g_pow) ≫ Functor.OplaxMonoidal.δ (pullback i') ℒ'.obj (TauCeti.tensorPow ℒ' q).obj ≫
          _ = _
      rw [reassoc_of% hδ, tensorHom_comp_tensorHom_assoc, h_e0', ih'']
    refine h_lhs.trans ?_
    symm
    change (pullbackComp i' p_bc).hom.app (ℒ.obj ⊗ (TauCeti.tensorPow ℒ q).obj) ≫
        (pullbackCongr w.w.symm).hom.app (ℒ.obj ⊗ (TauCeti.tensorPow ℒ q).obj) ≫
        (pullbackComp g_Z i).inv.app (ℒ.obj ⊗ (TauCeti.tensorPow ℒ q).obj) ≫
        (pullback g_Z).map (Functor.OplaxMonoidal.δ (pullback i) ℒ.obj (TauCeti.tensorPow ℒ q).obj) ≫
        _ = _
    simp only [RigidifiedLineBundle.pullbackRigidification_hom, Iso.trans_hom,
      Functor.mapIso_hom, ObjectProperty.ι_map, Functor.map_comp,
      ← tensorHom_comp_tensorHom, Category.assoc]
    rw [← pullbackComp_hom_app_comp_δ_assoc, ← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc,
      Scheme.Modules.pullback_comp_δ g_Z i]
    simp only [Category.assoc]
    have hc {W : Z'.Modules} (k : (pullback g_Z).obj ((pullback i).obj ℒ.obj) ⊗
        (pullback g_Z).obj ((pullback i).obj (TauCeti.tensorPow ℒ q).obj) ⟶ W) :
        ((pullbackComp g_Z i).hom.app ℒ.obj ⊗ₘ
            (pullbackComp g_Z i).hom.app (TauCeti.tensorPow ℒ q).obj) ≫
          ((pullbackComp g_Z i).inv.app ℒ.obj ⊗ₘ
            (pullbackComp g_Z i).inv.app (TauCeti.tensorPow ℒ q).obj) ≫ k = k := by
      rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
        id_tensorHom_id, Category.id_comp]
    rw [hc]
    simp only [eqToIso.hom]
    let f_e0 : ((InvertibleSheaf.pullback i).obj ℒ).obj ⟶ 𝟙_ Z.Modules :=
      (e0.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom).hom
    have hf_split : eqToHom (InvertibleSheaf.pullback_obj_obj i ℒ).symm ≫
          e0.hom.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom.hom =
          eqToHom (InvertibleSheaf.pullback_obj_obj i ℒ).symm ≫ f_e0 := rfl
    rw [hf_split, ← Category.comp_id (pullbackTensorPowTrivialIso i ℒ e0 q).hom,
      ← tensorHom_comp_tensorHom, Category.comp_id, Functor.map_comp, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_assoc]
    have hη_eq : Functor.OplaxMonoidal.δ (pullback g_Z) (𝟙_ Z.Modules) (𝟙_ Z.Modules) ≫
          (Functor.OplaxMonoidal.η (pullback g_Z) ⊗ₘ Functor.OplaxMonoidal.η (pullback g_Z)) ≫
          (λ_ (𝟙_ Z'.Modules)).hom =
        (pullback g_Z).map (λ_ (𝟙_ Z.Modules)).hom ≫ Functor.OplaxMonoidal.η (pullback g_Z) := by
      rw [Functor.OplaxMonoidal.δ_comp_η_tensorHom_assoc, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
    have hη_sq : Functor.OplaxMonoidal.δ (pullback g_Z) ((InvertibleSheaf.pullback i).obj ℒ).obj
          (𝟙_ Z.Modules) ≫
          (((pullback g_Z).map f_e0 ≫ (pullbackObjUnitIso g_Z).hom) ⊗ₘ
            (pullbackObjUnitIso g_Z).hom) ≫ (λ_ (𝟙_ Z'.Modules)).hom =
        (pullback g_Z).map (f_e0 ⊗ₘ 𝟙 (𝟙_ Z.Modules)) ≫
          (pullback g_Z).map (λ_ (𝟙_ Z.Modules)).hom ≫ (pullbackObjUnitIso g_Z).hom := by
      rw [← Scheme.Modules.pullback_η, ← Category.id_comp (Functor.OplaxMonoidal.η (pullback g_Z)),
        ← tensorHom_comp_tensorHom_assoc, ← (pullback g_Z).map_id (𝟙_ Z.Modules),
        Functor.OplaxMonoidal.δ_natural_assoc, CategoryTheory.Functor.map_id, Category.id_comp,
        hη_eq]
    rw [hη_sq]

/-- Base-change compatibility of `tensorPowPushforwardIso` along `w : CommSq g_Z i' i p_bc`. -/
theorem tensorPowPushforwardIso_baseChange {Z Z' Y Y' : Scheme.{0}} {g_Z : Z' ⟶ Z}
    {i' : Z' ⟶ Y'} {i : Z ⟶ Y} {p_bc : Y' ⟶ Y} (w : CommSq g_Z i' i p_bc)
    (ℒ : InvertibleSheaf Y)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z)
    (M : Z.Modules) (q : ℕ) :
    let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ
    let e0' := pullbackTrivializationOfCommSq w ℒ e0
    let bcDomain : (pullback p_bc).obj ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M) ⟶
        (TauCeti.tensorPow ℒ' q).obj ⊗ (pushforward i').obj ((pullback g_Z).obj M) :=
      Functor.OplaxMonoidal.δ (pullback p_bc) (TauCeti.tensorPow ℒ q).obj ((pushforward i).obj M) ≫
        (((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ q))).symm ≪≫
          pullbackTensorPowIso p_bc ℒ q).hom ⊗ₘ (pushforwardBaseChange w).app M)
    (pullback p_bc).map ((tensorPowPushforwardIso i ℒ e0 q).hom.app M) ≫
        (pushforwardBaseChange w).app M =
      bcDomain ≫ (tensorPowPushforwardIso i' ℒ' e0' q).hom.app ((pullback g_Z).obj M) := by
  intro ℒ' e0' bcDomain
  apply ((pullbackPushforwardAdjunction i').homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
  have hadj' : ((pullbackPushforwardAdjunction i').homEquiv
        ((TauCeti.tensorPow ℒ' q).obj ⊗ (pushforward i').obj ((pullback g_Z).obj M))
        ((pullback g_Z).obj M)).symm
      ((tensorPowPushforwardIso i' ℒ' e0' q).hom.app ((pullback g_Z).obj M)) =
      Functor.OplaxMonoidal.δ (pullback i') (TauCeti.tensorPow ℒ' q).obj
        ((pushforward i').obj ((pullback g_Z).obj M)) ≫
        ((pullbackTensorPowTrivialIso i' ℒ' e0' q).hom ⊗ₘ
          (pullbackPushforwardAdjunction i').counit.app ((pullback g_Z).obj M)) ≫
        (λ_ ((pullback g_Z).obj M)).hom :=
    tensorPowPushforwardIso_adjunct i' ℒ' e0' q ((pullback g_Z).obj M)
  have hbc : ((pullbackPushforwardAdjunction i').homEquiv
        ((pullback p_bc).obj ((pushforward i).obj M)) ((pullback g_Z).obj M)).symm
      ((pushforwardBaseChange w).app M) =
      (pullbackComp i' p_bc).hom.app ((pushforward i).obj M) ≫
        (pullbackCongr w.w.symm).hom.app ((pushforward i).obj M) ≫
        (pullbackComp g_Z i).inv.app ((pushforward i).obj M) ≫
        (pullback g_Z).map ((pullbackPushforwardAdjunction i).counit.app M) :=
    homEquiv_symm_pushforwardBaseChange w M
  rw [hadj', hbc]
  have hnat1 := (pullbackComp i' p_bc).hom.naturality
    ((tensorPowPushforwardIso i ℒ e0 q).hom.app M)
  have hnat2 := (pullbackCongr w.w.symm).hom.naturality
    ((tensorPowPushforwardIso i ℒ e0 q).hom.app M)
  have hnat3 := (pullbackComp g_Z i).inv.naturality
    ((tensorPowPushforwardIso i ℒ e0 q).hom.app M)
  dsimp only [Functor.comp_map] at hnat1 hnat3
  rw [reassoc_of% hnat1, reassoc_of% hnat2, reassoc_of% hnat3,
    ← Functor.map_comp (pullback g_Z)]
  have hadj_i : (pullback i).map ((tensorPowPushforwardIso i ℒ e0 q).hom.app M) ≫
      (pullbackPushforwardAdjunction i).counit.app M =
      Functor.OplaxMonoidal.δ (pullback i) (TauCeti.tensorPow ℒ q).obj ((pushforward i).obj M) ≫
        ((pullbackTensorPowTrivialIso i ℒ e0 q).hom ⊗ₘ
          (pullbackPushforwardAdjunction i).counit.app M) ≫ (λ_ M).hom :=
    ((pullbackPushforwardAdjunction i).homEquiv_counit _ _ _).symm.trans
      (tensorPowPushforwardIso_adjunct i ℒ e0 q M)
  rw [hadj_i]
  simp only [bcDomain, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  have hbc_counit : (pullback i').map ((pushforwardBaseChange w).app M) ≫
      (pullbackPushforwardAdjunction i').counit.app ((pullback g_Z).obj M) =
      (pullbackComp i' p_bc).hom.app ((pushforward i).obj M) ≫
        (pullbackCongr w.w.symm).hom.app ((pushforward i).obj M) ≫
        (pullbackComp g_Z i).inv.app ((pushforward i).obj M) ≫
        (pullback g_Z).map ((pullbackPushforwardAdjunction i).counit.app M) :=
    ((pullbackPushforwardAdjunction i').homEquiv_counit _ _ _).symm.trans hbc
  rw [hbc_counit]
  dsimp only [Functor.comp_obj]
  rw [pullbackTensorPowTrivialIso_baseChange w ℒ e0 q]
  change (pullbackComp i' p_bc).hom.app ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M) ≫
      (pullbackCongr w.w.symm).hom.app ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M) ≫
      (pullbackComp g_Z i).inv.app ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M) ≫
      (pullback g_Z).map (Functor.OplaxMonoidal.δ (pullback i) (TauCeti.tensorPow ℒ q).obj
        ((pushforward i).obj M)) ≫ _ = _
  simp only [RigidifiedLineBundle.pullbackRigidification_hom, Category.assoc,
    ← tensorHom_comp_tensorHom]
  rw [← pullbackComp_hom_app_comp_δ_assoc, ← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc,
    Scheme.Modules.pullback_comp_δ g_Z i]
  simp only [Category.assoc]
  have hc {W : Z'.Modules} (k : (pullback g_Z).obj ((pullback i).obj (TauCeti.tensorPow ℒ q).obj) ⊗
      (pullback g_Z).obj ((pullback i).obj ((pushforward i).obj M)) ⟶ W) :
      ((pullbackComp g_Z i).hom.app (TauCeti.tensorPow ℒ q).obj ⊗ₘ
          (pullbackComp g_Z i).hom.app ((pushforward i).obj M)) ≫
        ((pullbackComp g_Z i).inv.app (TauCeti.tensorPow ℒ q).obj ⊗ₘ
          (pullbackComp g_Z i).inv.app ((pushforward i).obj M)) ≫ k = k := by
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
      id_tensorHom_id, Category.id_comp]
  rw [hc, ← Category.comp_id ((pullback g_Z).map ((pullbackPushforwardAdjunction i).counit.app M)),
    ← tensorHom_comp_tensorHom_assoc, Functor.OplaxMonoidal.δ_natural_assoc,
    ← Scheme.Modules.pullback_η, Functor.OplaxMonoidal.δ_comp_η_tensorHom_assoc,
    whiskerLeft_id, Category.id_comp]
  simp only [Functor.id_obj, Iso.inv_hom_id, Category.comp_id]

end BaseChange

end Lib.HilbertModularForms.Silliman.ConstTerm
