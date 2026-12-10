module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Conjugation Coherence for `pfTensorLeftIso` and `flfPullbackInvTri` (`g = 1`)

Proves:
1. `pfTensorLeftIso_hom_natural_left`, `pfTensorLeftIso_inv_natural_left`, and
   `conjPushforward_tensorLeft_comm`: compatibility of `conjPushforward` with `pfTensorLeftIso`.
2. `flfPullbackInvTri`, `flfPullbackInvTri_hom_hom`, and `flfPullbackInvTri_conj_compat`:
   conjugation compatibility of equivariant `FiniteLocallyFreeSheaf` pullbacks.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ConjTensorLeftCoherence

universe u

lemma pfTensorLeftIso_hom_natural_left {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E₁ E₂ : FiniteLocallyFreeSheaf Y} (κ : E₁ ⟶ E₂) (M : X.Modules) :
    (κ.hom ▷ (Scheme.Modules.pushforward f).obj M) ≫ (pfTensorLeftIso f E₂).hom.app M =
      (pfTensorLeftIso f E₁).hom.app M ≫
        (Scheme.Modules.pushforward f).map (((FiniteLocallyFreeSheaf.pullback f).map κ).hom ▷ M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv (E₁.obj ⊗ (Scheme.Modules.pushforward f).obj M) _).symm.injective
  rw [adj.homEquiv_naturality_left_symm, pfTensorLeftIso_hom_app_eq f E₂ M,
    adj.homEquiv_naturality_right_symm, pfTensorLeftIso_hom_app_eq f E₁ M]
  dsimp only [adj, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc,
    reassoc_of% (Functor.OplaxMonoidal.δ_natural_left (Scheme.Modules.pullback f)
      κ.hom ((Scheme.Modules.pushforward f).obj M)).symm]
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  congr 1
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  congr 1
  rw [FiniteLocallyFreeSheaf.pullback_map_hom]; simp

lemma pfTensorLeftIso_inv_natural_left {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E₁ E₂ : FiniteLocallyFreeSheaf Y} (κ : E₁ ⟶ E₂) (M : X.Modules) :
    (Scheme.Modules.pushforward f).map (((FiniteLocallyFreeSheaf.pullback f).map κ).hom ▷ M) ≫
        (pfTensorLeftIso f E₂).inv.app M =
      (pfTensorLeftIso f E₁).inv.app M ≫ (κ.hom ▷ (Scheme.Modules.pushforward f).obj M) := by
  rw [← cancel_epi ((pfTensorLeftIso f E₁).hom.app M), Iso.hom_inv_id_app_assoc,
    ← Category.assoc, ← pfTensorLeftIso_hom_natural_left f κ M, Category.assoc,
    Iso.hom_inv_id_app]
  dsimp only [Functor.comp_obj, tensorLeft, curriedTensor_obj_obj]
  rw [Category.comp_id]

lemma conjPushforward_tensorLeft_comm {X Y : Scheme.{0}} (e : X ≅ Y)
    (E : FiniteLocallyFreeSheaf X) (M : Y.Modules) {α : X ⟶ X} {σ : Y ⟶ Y}
    (hsq : σ ≫ e.inv = e.inv ≫ α) (L : (Scheme.Modules.pushforward σ).obj M ⟶ M)
    (κ : E ⟶ (FiniteLocallyFreeSheaf.pullback α).obj E)
    (κ' : (FiniteLocallyFreeSheaf.pullback e.inv).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback σ).obj ((FiniteLocallyFreeSheaf.pullback e.inv).obj E))
    (hκ : κ' ≫ ((FiniteLocallyFreeSheaf.pullbackComp σ e.inv).app E).hom =
      (FiniteLocallyFreeSheaf.pullback e.inv).map κ ≫
        ((FiniteLocallyFreeSheaf.pullbackComp e.inv α).app E).hom ≫
        (eqToIso (congrArg (fun g ↦ (FiniteLocallyFreeSheaf.pullback g).obj E) hsq.symm)).hom) :
    let E' := (FiniteLocallyFreeSheaf.pullback e.inv).obj E
    let L_X : (Scheme.Modules.pushforward α).obj (E.obj ⊗ (Scheme.Modules.pushforward e.inv).obj M) ⟶
        E.obj ⊗ (Scheme.Modules.pushforward e.inv).obj M :=
      (Scheme.Modules.pushforward α).map (κ.hom ▷ _) ≫ (pfTensorLeftIso α E).inv.app _ ≫
        (E.obj ◁ conjPushforward e M hsq L)
    let L_Y : (Scheme.Modules.pushforward σ).obj (E'.obj ⊗ M) ⟶ E'.obj ⊗ M :=
      (Scheme.Modules.pushforward σ).map (κ'.hom ▷ M) ≫ (pfTensorLeftIso σ E').inv.app M ≫
        (E'.obj ◁ L)
    L_X ≫ (pfTensorLeftIso e.inv E).hom.app M =
      (Scheme.Modules.pushforward α).map ((pfTensorLeftIso e.inv E).hom.app M) ≫
        conjPushforward e (E'.obj ⊗ M) hsq L_Y := by
  intro E' L_X L_Y
  let κ_σe := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp σ e.inv).app E)
  let κ_eα := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp e.inv α).app E)
  let hκ_eq := eqToHom (congrArg (fun g ↦
    ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) hsq.symm)
  have hκ_mod : (((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M) ≫ κ_eα.hom ▷ M ≫
      hκ_eq ▷ M ≫ κ_σe.inv ▷ M = κ'.hom ▷ M := by
    have h0 := congrArg (·.hom) hκ
    have h0' : κ'.hom ≫ κ_σe.hom =
        ((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ≫ κ_eα.hom ≫ hκ_eq := by
      simpa [κ_σe, κ_eα, hκ_eq] using h0
    rw [← cancel_mono (κ_σe.hom ▷ M), Category.assoc, Category.assoc, Category.assoc,
      ← comp_whiskerRight, Iso.inv_hom_id]
    dsimp only [ObjectProperty.ι_obj]
    rw [id_whiskerRight, Category.comp_id]
    simp only [← comp_whiskerRight, h0']
  have hpf1 : (E.obj ◁ (Scheme.Modules.pushforwardComp σ e.inv).inv.app M) ≫
      (pfTensorLeftIso e.inv E).hom.app ((Scheme.Modules.pushforward σ).obj M) =
      (pfTensorLeftIso (σ ≫ e.inv) E).hom.app M ≫
        (Scheme.Modules.pushforward (σ ≫ e.inv)).map (κ_σe.inv ▷ M) ≫
        (Scheme.Modules.pushforwardComp σ e.inv).inv.app _ ≫
        (Scheme.Modules.pushforward e.inv).map ((pfTensorLeftIso σ E').inv.app M) := by
    rw [pfTensorLeftIso_comp σ e.inv E M]; simp only [Category.assoc]
    rw [← Functor.map_comp_assoc (Scheme.Modules.pushforward (σ ≫ e.inv)), ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight]
    erw [CategoryTheory.Functor.map_id]; rw [Category.id_comp]
    erw [Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hpf2 : (E.obj ◁ (Scheme.Modules.pushforwardCongr hsq).inv.app M) ≫
      (pfTensorLeftIso (σ ≫ e.inv) E).hom.app M =
      (pfTensorLeftIso (e.inv ≫ α) E).hom.app M ≫
        (Scheme.Modules.pushforward (e.inv ≫ α)).map (hκ_eq ▷ M) ≫
        (Scheme.Modules.pushforwardCongr hsq).inv.app _ := by
    have he := pfTensorLeftIso_eq_of_eq hsq E M
    have he2 := congrArg (fun u ↦ (E.obj ◁ (Scheme.Modules.pushforwardCongr hsq).inv.app M) ≫
      u ≫ (Scheme.Modules.pushforwardCongr hsq).inv.app _) he
    simp only [Category.assoc] at he2
    erw [Iso.hom_inv_id_app, Category.comp_id] at he2
    rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id_app, whiskerLeft_id, Category.id_comp] at he2
    simpa [hκ_eq, Category.assoc] using he2
  have hpf3 : (pfTensorLeftIso α E).inv.app ((Scheme.Modules.pushforward e.inv).obj M) ≫
      (E.obj ◁ (Scheme.Modules.pushforwardComp e.inv α).hom.app M) ≫
      (pfTensorLeftIso (e.inv ≫ α) E).hom.app M =
      (Scheme.Modules.pushforward α).map
        ((pfTensorLeftIso e.inv ((FiniteLocallyFreeSheaf.pullback α).obj E)).hom.app M) ≫
      (Scheme.Modules.pushforwardComp e.inv α).hom.app _ ≫
      (Scheme.Modules.pushforward (e.inv ≫ α)).map (κ_eα.hom ▷ M) := by
    rw [pfTensorLeftIso_comp e.inv α E M, ← Category.assoc (E.obj ◁ (Scheme.Modules.pushforwardComp e.inv α).hom.app M),
      ← whiskerLeft_comp, Iso.hom_inv_id_app, whiskerLeft_id, Category.id_comp,
      ← Category.assoc ((pfTensorLeftIso α E).inv.app _), Iso.inv_hom_id_app, Category.id_comp]
  dsimp only [L_X, L_Y, conjPushforward]
  have hnat_pf : (E.obj ◁ (Scheme.Modules.pushforward e.inv).map L) ≫
      (pfTensorLeftIso e.inv E).hom.app M =
      (pfTensorLeftIso e.inv E).hom.app ((Scheme.Modules.pushforward σ).obj M) ≫
        (Scheme.Modules.pushforward e.inv).map (E'.obj ◁ L) :=
    (pfTensorLeftIso e.inv E).hom.naturality L
  rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hnat_pf]
  have hpf1_a := reassoc_of% hpf1
  have hpf2_a := reassoc_of% hpf2
  have hpf3_a := reassoc_of% hpf3
  rw [hpf1_a, hpf2_a, hpf3_a]
  rw [← Category.assoc ((Scheme.Modules.pushforward α).map (κ.hom ▷ _)),
    ← Functor.map_comp, pfTensorLeftIso_hom_natural_left e.inv κ M, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  have hnat_c1 := (Scheme.Modules.pushforwardComp e.inv α).hom.naturality
    (((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M)
  have hnat_c2 := (Scheme.Modules.pushforwardCongr hsq).inv.naturality
    ((((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M) ≫ κ_eα.hom ▷ M ≫ hκ_eq ▷ M)
  have hnat_c3 := (Scheme.Modules.pushforwardComp σ e.inv).inv.naturality
    ((((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M) ≫ κ_eα.hom ▷ M ≫ hκ_eq ▷ M)
  dsimp only [Functor.comp_map, tensorLeft, curriedTensor_obj_obj, ObjectProperty.ι_obj] at hnat_c1 hnat_c2 hnat_c3 ⊢
  have hmap3 : (Scheme.Modules.pushforward (e.inv ≫ α)).map (((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M) ≫
      (Scheme.Modules.pushforward (e.inv ≫ α)).map (κ_eα.hom ▷ M) ≫
      (Scheme.Modules.pushforward (e.inv ≫ α)).map (hκ_eq ▷ M) =
      (Scheme.Modules.pushforward (e.inv ≫ α)).map
        ((((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M) ≫ κ_eα.hom ▷ M ≫ hκ_eq ▷ M) := by
    simp only [Functor.map_comp]
  have hκ_mod' : ((((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M ≫ κ_eα.hom ▷ M ≫
      hκ_eq ▷ M) ≫ κ_σe.inv ▷ M) = κ'.hom ▷ M := by
    simpa only [Category.assoc] using hκ_mod
  rw [← Category.assoc ((Scheme.Modules.pushforward α).map ((Scheme.Modules.pushforward e.inv).map _)),
    hnat_c1, Category.assoc,
    ← Category.assoc _ ((Scheme.Modules.pushforward (e.inv ≫ α)).map (κ_eα.hom ▷ M)),
    ← Category.assoc _ ((Scheme.Modules.pushforward (e.inv ≫ α)).map (hκ_eq ▷ M)),
    Category.assoc ((Scheme.Modules.pushforward (e.inv ≫ α)).map (((FiniteLocallyFreeSheaf.pullback e.inv).map κ).hom ▷ M)),
    hmap3, ← Category.assoc ((Scheme.Modules.pushforward (e.inv ≫ α)).map _), hnat_c2, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pushforward (σ ≫ e.inv)).map _),
    ← Functor.map_comp, hκ_mod']
  rw [← Category.assoc ((Scheme.Modules.pushforward (σ ≫ e.inv)).map (κ'.hom ▷ M)),
    (Scheme.Modules.pushforwardComp σ e.inv).inv.naturality (κ'.hom ▷ M)]
  simp only [Category.assoc]
  rfl

end ConjTensorLeftCoherence

section FLFPullbackInvTri

universe u

def flfPullbackInvTri {X Y : Scheme.{u}} (α : X ⟶ X) (π : X ⟶ Y) (hπ : α ≫ π = π)
    (E : FiniteLocallyFreeSheaf Y) :
    (FiniteLocallyFreeSheaf.pullback π).obj E ≅
      (FiniteLocallyFreeSheaf.pullback α).obj ((FiniteLocallyFreeSheaf.pullback π).obj E) :=
  (eqToIso (congrArg (fun g ↦ (FiniteLocallyFreeSheaf.pullback g).obj E) hπ.symm)) ≪≫
    ((FiniteLocallyFreeSheaf.pullbackComp α π).symm.app E)

lemma flfPullbackInvTri_hom_hom {X Y : Scheme.{u}} (α : X ⟶ X) (π : X ⟶ Y) (hπ : α ≫ π = π)
    (E : FiniteLocallyFreeSheaf Y) :
    let E' := (FiniteLocallyFreeSheaf.pullback π).obj E
    (flfPullbackInvTri α π hπ E).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) ≫
        (pullbackInvTri α π hπ E.obj).hom ≫
        (Scheme.Modules.pullback α).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E').symm := by
  intro E'
  let κ : E'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback α).obj E').obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) ≫
      (pullbackInvTri α π hπ E.obj).hom ≫
      (Scheme.Modules.pullback α).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E').symm
  let κ_iso := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp α π).app E)
  have hκ_id : κ ≫ κ_iso.hom =
      eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) hπ.symm) := by
    dsimp only [κ, κ_iso, pullbackInvTri, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
    have hmap_eq {A B : _} (p : A = B) :
        (Scheme.Modules.pullback α).map (eqToHom p) =
          eqToHom (congrArg (Scheme.Modules.pullback α).obj p) := by subst p; simp
    have hcong : ∀ {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂),
        (Scheme.Modules.pullbackCongr hg).hom.app E.obj =
          eqToHom (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj E.obj) hg) := by
      intro g₁ g₂ hg; subst hg; simp [Scheme.Modules.pullbackCongr]
    change _ ≫ ((FiniteLocallyFreeSheaf.pullbackComp α π).hom.app E).hom = _
    rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom]
    simp only [Category.assoc, hmap_eq, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_app_assoc, hcong, eqToHom_trans]
  rw [← cancel_mono κ_iso.hom, hκ_id]
  have hflf : (flfPullbackInvTri α π hπ E).hom ≫ ((FiniteLocallyFreeSheaf.pullbackComp α π).hom.app E) =
      (eqToIso (congrArg (fun g ↦ (FiniteLocallyFreeSheaf.pullback g).obj E) hπ.symm)).hom := by
    change _ ≫ ((FiniteLocallyFreeSheaf.pullbackComp α π).app E).inv ≫
      ((FiniteLocallyFreeSheaf.pullbackComp α π).app E).hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
  simpa [κ_iso] using congrArg (·.hom) hflf

private lemma pullback_map_pullbackCongr_eq {A B C : Scheme.{u}} (f : A ⟶ B) {g₁ g₂ : B ⟶ C}
    (hg : g₁ = g₂) (M : C.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr hg).hom.app M) ≫
        (Scheme.Modules.pullbackComp f g₂).hom.app M =
      (Scheme.Modules.pullbackComp f g₁).hom.app M ≫
        (Scheme.Modules.pullbackCongr (congrArg (f ≫ ·) hg)).hom.app M := by
  subst hg; simp [Scheme.Modules.pullbackCongr]

private lemma pullbackComp_inv_natural_congr {A B C : Scheme.{u}} {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂)
    (g : B ⟶ C) (M : C.Modules) :
    (Scheme.Modules.pullbackCongr (congrArg (· ≫ g) hf)).hom.app M ≫
        (Scheme.Modules.pullbackComp f₂ g).inv.app M =
      (Scheme.Modules.pullbackComp f₁ g).inv.app M ≫
        (Scheme.Modules.pullbackCongr hf).hom.app ((Scheme.Modules.pullback g).obj M) := by
  subst hf; simp [Scheme.Modules.pullbackCongr]

lemma flfPullbackInvTri_conj_compat {X Y Z : Scheme.{0}} (e : X ≅ Y) (ν : X ⟶ Z)
    (E₀ : FiniteLocallyFreeSheaf Z) {α : X ⟶ X} {σ : Y ⟶ Y}
    (hsq : σ ≫ e.inv = e.inv ≫ α) (hν : α ≫ ν = ν) :
    let E := (FiniteLocallyFreeSheaf.pullback ν).obj E₀
    let hσν : σ ≫ (e.inv ≫ ν) = e.inv ≫ ν := by rw [← Category.assoc, hsq, Category.assoc, hν]
    let E_colim := (FiniteLocallyFreeSheaf.pullback (e.inv ≫ ν)).obj E₀
    let e_CE : (FiniteLocallyFreeSheaf.pullback e.inv).obj E ≅ E_colim :=
      (FiniteLocallyFreeSheaf.pullbackComp e.inv ν).app E₀
    let κ := flfPullbackInvTri α ν hν E₀
    let κ_colim := flfPullbackInvTri σ (e.inv ≫ ν) hσν E₀
    let κ' := e_CE.hom ≫ κ_colim.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map e_CE.inv
    κ' ≫ ((FiniteLocallyFreeSheaf.pullbackComp σ e.inv).app E).hom =
      (FiniteLocallyFreeSheaf.pullback e.inv).map κ.hom ≫
        ((FiniteLocallyFreeSheaf.pullbackComp e.inv α).app E).hom ≫
        (eqToIso (congrArg (fun g ↦ (FiniteLocallyFreeSheaf.pullback g).obj E) hsq.symm)).hom := by
  intro E hσν E_colim e_CE κ κ_colim κ'
  apply ObjectProperty.hom_ext
  dsimp only [κ', e_CE, κ_colim, κ, flfPullbackInvTri,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  simp only [FiniteLocallyFreeSheaf.pullback_map_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    Category.assoc]
  have h_eqToHom_map : ∀ {A B : Y.Modules} (p : A = B),
      (Scheme.Modules.pullback σ).map (eqToHom p) =
        eqToHom (congrArg (Scheme.Modules.pullback σ).obj p) := fun p ↦ by subst p; simp
  have h_eqToHom_e : ∀ {A B : X.Modules} (p : A = B),
      (Scheme.Modules.pullback e.inv).map (eqToHom p) =
        eqToHom (congrArg (Scheme.Modules.pullback e.inv).obj p) := fun p ↦ by subst p; simp
  have h_cong_flf : ∀ {W A : Scheme.{0}} {F₀ : FiniteLocallyFreeSheaf W} {g₁ g₂ : A ⟶ W} (hg : g₁ = g₂),
      (eqToIso (congrArg (fun g ↦ (FiniteLocallyFreeSheaf.pullback g).obj F₀) hg)).hom.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g₁ F₀) ≫
          (Scheme.Modules.pullbackCongr hg).hom.app F₀.obj ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g₂ F₀).symm := fun hg ↦ by
    subst hg; simp [Scheme.Modules.pullbackCongr]
  rw [h_cong_flf hσν.symm, h_cong_flf hν.symm, h_cong_flf hsq.symm]
  simp only [Functor.map_comp, h_eqToHom_map, h_eqToHom_e, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h_invL : (Scheme.Modules.pullbackComp σ (e.inv ≫ ν)).inv.app E₀.obj ≫
      (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackComp e.inv ν).inv.app E₀.obj) ≫
      (Scheme.Modules.pullbackComp σ e.inv).hom.app ((Scheme.Modules.pullback ν).obj E₀.obj) =
      eqToHom (by simp) ≫ (Scheme.Modules.pullbackComp (σ ≫ e.inv) ν).inv.app E₀.obj := by
    rw [← cancel_mono ((Scheme.Modules.pullbackComp (σ ≫ e.inv) ν).hom.app E₀.obj)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact Scheme.Modules.pseudofunctor_associativity_app σ e.inv ν E₀.obj
  have h_invR : (Scheme.Modules.pullback e.inv).map ((Scheme.Modules.pullbackComp α ν).inv.app E₀.obj) ≫
      (Scheme.Modules.pullbackComp e.inv α).hom.app ((Scheme.Modules.pullback ν).obj E₀.obj) =
      (Scheme.Modules.pullbackComp e.inv (α ≫ ν)).hom.app E₀.obj ≫ eqToHom (by simp) ≫
        (Scheme.Modules.pullbackComp (e.inv ≫ α) ν).inv.app E₀.obj := by
    have h_a := Scheme.Modules.pseudofunctor_associativity_app e.inv α ν E₀.obj
    rw [← cancel_epi ((Scheme.Modules.pullbackComp e.inv (α ≫ ν)).inv.app E₀.obj),
      ← Category.assoc _ ((Scheme.Modules.pullbackComp e.inv (α ≫ ν)).hom.app _),
      Iso.inv_hom_id_app, Category.id_comp,
      ← cancel_mono ((Scheme.Modules.pullbackComp (e.inv ≫ α) ν).hom.app E₀.obj)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    simpa [Category.assoc] using h_a
  have h_congR := reassoc_of% (pullback_map_pullbackCongr_eq e.inv hν.symm E₀.obj)
  have h_congL := reassoc_of% (pullbackComp_inv_natural_congr hsq.symm ν E₀.obj)
  have h_split : (Scheme.Modules.pullbackCongr hσν.symm).hom.app E₀.obj ≫
      eqToHom (by rw [← Category.assoc]) =
      (Scheme.Modules.pullbackCongr (congrArg (e.inv ≫ ·) hν.symm)).hom.app E₀.obj ≫
        eqToHom (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj E₀.obj) (Category.assoc e.inv α ν).symm) ≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ ν) hsq.symm)).hom.app E₀.obj := by
    simp [Scheme.Modules.pullbackCongr]
  have h_natL : ∀ {M₁ M₂ : X.Modules} (p : M₁ = M₂),
      eqToHom (congrArg (fun M ↦ (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback e.inv).obj M)) p) ≫
        (Scheme.Modules.pullbackComp σ e.inv).hom.app M₂ =
      (Scheme.Modules.pullbackComp σ e.inv).hom.app M₁ ≫
        eqToHom (congrArg (Scheme.Modules.pullback (σ ≫ e.inv)).obj p) := fun p ↦ by subst p; simp
  have h_natR : ∀ {M₁ M₂ : X.Modules} (p : M₁ = M₂),
      eqToHom (congrArg (fun M ↦ (Scheme.Modules.pullback e.inv).obj ((Scheme.Modules.pullback α).obj M)) p) ≫
        (Scheme.Modules.pullbackComp e.inv α).hom.app M₂ =
      (Scheme.Modules.pullbackComp e.inv α).hom.app M₁ ≫
        eqToHom (congrArg (Scheme.Modules.pullback (e.inv ≫ α)).obj p) := fun p ↦ by subst p; simp
  have h_invR_rev := reassoc_of% h_invR.symm
  rw [reassoc_of% (h_natL (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀).symm),
    reassoc_of% (h_natR (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀).symm),
    reassoc_of% h_invL, reassoc_of% h_split, h_congL, ← h_congR _, h_invR_rev]
  have h_natC : ∀ {M₁ M₂ : X.Modules} (p : M₁ = M₂),
      eqToHom (congrArg (Scheme.Modules.pullback (e.inv ≫ α)).obj p) ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app M₂ =
      (Scheme.Modules.pullbackCongr hsq.symm).hom.app M₁ ≫
        eqToHom (congrArg (Scheme.Modules.pullback (σ ≫ e.inv)).obj p) := fun p ↦ by subst p; simp
  simp only [eqToHom_trans]
  congr 1; congr 1; congr 1; congr 1
  rw [← Category.assoc (eqToHom _), h_natC (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀).symm,
    Category.assoc, eqToHom_trans]

end FLFPullbackInvTri

end Lib.HilbertModularForms.Silliman.DegreeOne
