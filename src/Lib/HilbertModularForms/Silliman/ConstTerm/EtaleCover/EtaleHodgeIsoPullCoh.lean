module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundlePullbackCoh
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPull
import Mathlib.Tactic.Lemma

/-!
# Hodge-Line Pullback Compatibility for Étale Isogenies

Completes `hodgeLineEtaleIso_pull_comm` showing `hodgeLineEtaleIso` commutes with
`hodgeLinePullbackIso` along affine base changes `u : Spec R₂ ⟶ Spec R₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section PullbackCoh

/-- Lower a commutative pullback square of `InvertibleSheaf` morphisms to `Scheme.Modules`. -/
private lemma hab_of_invertible {X Y Z W : Scheme.{0}}
    (pA : W ⟶ X) (f₁ : X ⟶ Y) (f₂ : W ⟶ Z) (pB : Z ⟶ Y) (w : pA ≫ f₁ = f₂ ≫ pB)
    (M_B₁ : InvertibleSheaf Y) (M_A₁ : InvertibleSheaf X)
    (M_B₂ : InvertibleSheaf Z) (M_A₂ : InvertibleSheaf W)
    (α : (InvertibleSheaf.pullback f₁).obj M_B₁ ⟶ M_A₁)
    (β : (InvertibleSheaf.pullback pA).obj M_A₁ ⟶ M_A₂)
    (γ : (InvertibleSheaf.pullback pB).obj M_B₁ ⟶ M_B₂)
    (δ : (InvertibleSheaf.pullback f₂).obj M_B₂ ⟶ M_A₂)
    (h : (InvertibleSheaf.pullback pA).map α ≫ β =
      (InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_B₁) w) ≫
        (InvertibleSheaf.pullbackComp f₂ pB).inv.app M_B₁ ≫
        (InvertibleSheaf.pullback f₂).map γ ≫ δ) :
    let e_α := eqToHom (InvertibleSheaf.pullback_obj_obj f₁ M_B₁).symm ≫ α.hom
    let e_β := eqToHom (InvertibleSheaf.pullback_obj_obj pA M_A₁).symm ≫ β.hom
    let e_γ := eqToHom (InvertibleSheaf.pullback_obj_obj pB M_B₁).symm ≫ γ.hom
    let e_δ := eqToHom (InvertibleSheaf.pullback_obj_obj f₂ M_B₂).symm ≫ δ.hom
    (Scheme.Modules.pullback pA).map e_α ≫ e_β =
      (Scheme.Modules.pullbackComp pA f₁).hom.app M_B₁.obj ≫
        (Scheme.Modules.pullbackCongr w).hom.app M_B₁.obj ≫
        (Scheme.Modules.pullbackComp f₂ pB).inv.app M_B₁.obj ≫
        (Scheme.Modules.pullback f₂).map e_γ ≫ e_δ := by
  intro e_α e_β e_γ e_δ
  have h' := congrArg (·.hom) h
  have hsub : ∀ {S : Scheme.{0}} {N₁ N₂ : InvertibleSheaf S} (q : N₁ = N₂),
      (eqToHom q).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj q) := by
    intro S N₁ N₂ q; subst q; rfl
  have hcongrW : (Scheme.Modules.pullbackCongr w).hom.app M_B₁.obj =
      eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj M_B₁.obj) w) := by
    have : ∀ {h₁ h₂ : W ⟶ Y} (w' : h₁ = h₂),
        (Scheme.Modules.pullbackCongr w').hom.app M_B₁.obj =
          eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj M_B₁.obj) w') := by
      intro h₁ h₂ w'; subst w'; simp [Scheme.Modules.pullbackCongr]
    exact this w
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_map,
    InvertibleSheaf.pullbackComp_hom_app_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    hsub] at h'
  dsimp only [e_α, e_β, e_γ, e_δ]
  rw [hcongrW]
  simp only [Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, Category.assoc] at h' ⊢
  have hfront : ∀ {A₁ A₂ T : W.Modules} (q : A₁ = A₂) (k₁ k₂ : A₂ ⟶ T),
      eqToHom q ≫ k₁ = eqToHom q ≫ k₂ → k₁ = k₂ := by
    intro _ _ _ q k₁ k₂ hq; subst q; simpa using hq
  exact hfront _ _ _ h'

/-- Opaque scheme-module diagram chase relating zero-section pullbacks across a pullback cube. -/
private lemma pull_comm_abstract {S₁ S₂ X Y Z W : Scheme.{0}}
    (u : S₂ ⟶ S₁)
    (pA : W ⟶ X) (f₁ : X ⟶ Y) (f₂ : W ⟶ Z) (pB : Z ⟶ Y)
    (e_A₁ : S₁ ⟶ X) (e_B₁ : S₁ ⟶ Y) (e_A₂ : S₂ ⟶ W) (e_B₂ : S₂ ⟶ Z)
    (hz₁ : e_A₁ ≫ f₁ = e_B₁) (hz₂ : e_A₂ ≫ f₂ = e_B₂)
    (hzA : e_A₂ ≫ pA = u ≫ e_A₁) (hzB : e_B₂ ≫ pB = u ≫ e_B₁)
    (w : pA ≫ f₁ = f₂ ≫ pB)
    (M_B₁ : InvertibleSheaf Y) (M_A₁ : InvertibleSheaf X)
    (M_B₂ : InvertibleSheaf Z) (M_A₂ : InvertibleSheaf W)
    (α : (InvertibleSheaf.pullback f₁).obj M_B₁ ⟶ M_A₁)
    (β : (InvertibleSheaf.pullback pA).obj M_A₁ ⟶ M_A₂)
    (γ : (InvertibleSheaf.pullback pB).obj M_B₁ ⟶ M_B₂)
    (δ : (InvertibleSheaf.pullback f₂).obj M_B₂ ⟶ M_A₂)
    (h : (InvertibleSheaf.pullback pA).map α ≫ β =
      (InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_B₁) w) ≫
        (InvertibleSheaf.pullbackComp f₂ pB).inv.app M_B₁ ≫
        (InvertibleSheaf.pullback f₂).map γ ≫ δ) :
    let M := M_B₁.obj
    let e_α := eqToHom (InvertibleSheaf.pullback_obj_obj f₁ M_B₁).symm ≫ α.hom
    let e_β := eqToHom (InvertibleSheaf.pullback_obj_obj pA M_A₁).symm ≫ β.hom
    let e_γ := eqToHom (InvertibleSheaf.pullback_obj_obj pB M_B₁).symm ≫ γ.hom
    let e_δ := eqToHom (InvertibleSheaf.pullback_obj_obj f₂ M_B₂).symm ≫ δ.hom
    (Scheme.Modules.pullback u).map
        ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp e_A₁ f₁).inv.app M ≫
          (Scheme.Modules.pullback e_A₁).map e_α) ≫
      (Scheme.Modules.pullbackComp u e_A₁).hom.app M_A₁.obj ≫
      (Scheme.Modules.pullbackCongr hzA.symm).hom.app M_A₁.obj ≫
      (Scheme.Modules.pullbackComp e_A₂ pA).inv.app M_A₁.obj ≫
      (Scheme.Modules.pullback e_A₂).map e_β =
    (Scheme.Modules.pullbackComp u e_B₁).hom.app M ≫
      (Scheme.Modules.pullbackCongr hzB.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp e_B₂ pB).inv.app M ≫
      (Scheme.Modules.pullback e_B₂).map e_γ ≫
      (Scheme.Modules.pullbackCongr hz₂.symm).hom.app M_B₂.obj ≫
      (Scheme.Modules.pullbackComp e_A₂ f₂).inv.app M_B₂.obj ≫
      (Scheme.Modules.pullback e_A₂).map e_δ := by
  intro M e_α e_β e_γ e_δ
  have hab : (Scheme.Modules.pullback pA).map e_α ≫ e_β =
      (Scheme.Modules.pullbackComp pA f₁).hom.app M ≫
        (Scheme.Modules.pullbackCongr w).hom.app M ≫
        (Scheme.Modules.pullbackComp f₂ pB).inv.app M ≫
        (Scheme.Modules.pullback f₂).map e_γ ≫ e_δ :=
    hab_of_invertible pA f₁ f₂ pB w M_B₁ M_A₁ M_B₂ M_A₂ α β γ δ h
  have h1 := (Scheme.Modules.pullbackComp u e_A₁).hom.naturality e_α
  have h2 := (Scheme.Modules.pullbackCongr hzA.symm).hom.naturality e_α
  have h3 := (Scheme.Modules.pullbackComp e_A₂ pA).inv.naturality e_α
  have h4 := (Scheme.Modules.pullbackCongr hz₂.symm).hom.naturality e_γ
  have h5 := (Scheme.Modules.pullbackComp e_A₂ f₂).inv.naturality e_γ
  have hab' := congrArg (Scheme.Modules.pullback e_A₂).map hab
  dsimp only [Functor.comp_map] at h1 h2 h3 h4 h5
  simp only [Functor.map_comp, Category.assoc] at hab' ⊢
  have hCongrTrans : ∀ {U V : Scheme.{0}} {a b c : U ⟶ V} (h1 : a = b) (h2 : b = c)
      (N : V.Modules),
      (Scheme.Modules.pullbackCongr h1).hom.app N ≫
        (Scheme.Modules.pullbackCongr h2).hom.app N =
      (Scheme.Modules.pullbackCongr (h1.trans h2)).hom.app N := by
    intro U V a b c h1 h2 N; subst h1; subst h2; simp [Scheme.Modules.pullbackCongr]
  have hEqToPull : ∀ {U V : Scheme.{0}} {a b : U ⟶ V} (h : a = b) (N : V.Modules)
      (h' : (Scheme.Modules.pullback a).obj N = (Scheme.Modules.pullback b).obj N),
      eqToHom h' = (Scheme.Modules.pullbackCongr h).hom.app N := by
    intro U V a b h N h'; subst h; simp [Scheme.Modules.pullbackCongr]
  have hCore : (Scheme.Modules.pullback u).map
        ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp e_A₁ f₁).inv.app M) ≫
      (Scheme.Modules.pullbackComp u e_A₁).hom.app _ ≫
      (Scheme.Modules.pullbackCongr hzA.symm).hom.app _ ≫
      (Scheme.Modules.pullbackComp e_A₂ pA).inv.app _ ≫
      (Scheme.Modules.pullback e_A₂).map
        ((Scheme.Modules.pullbackComp pA f₁).hom.app M ≫
          (Scheme.Modules.pullbackCongr w).hom.app M ≫
          (Scheme.Modules.pullbackComp f₂ pB).inv.app M) =
      (Scheme.Modules.pullbackComp u e_B₁).hom.app M ≫
        (Scheme.Modules.pullbackCongr hzB.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp e_B₂ pB).inv.app M ≫
        (Scheme.Modules.pullbackCongr hz₂.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp e_A₂ f₂).inv.app _ := by
    have hA : (Scheme.Modules.pullback e_A₂).map
          ((Scheme.Modules.pullbackComp pA f₁).hom.app M) =
        (Scheme.Modules.pullbackComp e_A₂ pA).hom.app _ ≫
          (Scheme.Modules.pullbackComp (e_A₂ ≫ pA) f₁).hom.app M ≫
          (Scheme.Modules.pullbackCongr (Category.assoc _ _ _)).hom.app M ≫
          (Scheme.Modules.pullbackComp e_A₂ (pA ≫ f₁)).inv.app M := by
      rw [← cancel_epi ((Scheme.Modules.pullbackComp e_A₂ pA).inv.app _),
        Iso.inv_hom_id_app_assoc,
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app,
        hEqToPull (Category.assoc _ _ _) M]
    have hB : (Scheme.Modules.pullback e_A₂).map
          ((Scheme.Modules.pullbackCongr w).hom.app M) ≫
        (Scheme.Modules.pullback e_A₂).map
          ((Scheme.Modules.pullbackComp f₂ pB).inv.app M) =
        (Scheme.Modules.pullbackComp e_A₂ (pA ≫ f₁)).hom.app M ≫
          (Scheme.Modules.pullbackCongr
            ((congrArg (e_A₂ ≫ ·) w).trans (Category.assoc _ _ _).symm)).hom.app M ≫
          (Scheme.Modules.pullbackComp (e_A₂ ≫ f₂) pB).inv.app M ≫
          (Scheme.Modules.pullbackComp e_A₂ f₂).inv.app _ := by
      rw [← cancel_epi ((Scheme.Modules.pullbackComp e_A₂ (pA ≫ f₁)).inv.app _),
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
        Iso.inv_hom_id_app_assoc,
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app,
        hEqToPull (congrArg (e_A₂ ≫ ·) w) M,
        hEqToPull (Category.assoc e_A₂ f₂ pB).symm M,
        ← Category.assoc _ ((Scheme.Modules.pullbackCongr _).hom.app M),
        hCongrTrans]
    have hC : (Scheme.Modules.pullback u).map
          ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M) ≫
        (Scheme.Modules.pullback u).map
          ((Scheme.Modules.pullbackComp e_A₁ f₁).inv.app M) ≫
        (Scheme.Modules.pullbackComp u e_A₁).hom.app _ =
        (Scheme.Modules.pullbackComp u e_B₁).hom.app M ≫
          (Scheme.Modules.pullbackCongr
            ((congrArg (u ≫ ·) hz₁.symm).trans (Category.assoc _ _ _).symm)).hom.app M ≫
          (Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).inv.app M := by
      have hC1 : (Scheme.Modules.pullback u).map
            ((Scheme.Modules.pullbackComp e_A₁ f₁).inv.app M) ≫
          (Scheme.Modules.pullbackComp u e_A₁).hom.app _ =
          (Scheme.Modules.pullbackComp u (e_A₁ ≫ f₁)).hom.app M ≫
            (Scheme.Modules.pullbackCongr (Category.assoc _ _ _).symm).hom.app M ≫
            (Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).inv.app M := by
        rw [← cancel_epi ((Scheme.Modules.pullback u).map
            ((Scheme.Modules.pullbackComp e_A₁ f₁).hom.app M)),
          ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
          Category.id_comp,
          ← cancel_mono ((Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).hom.app M)]
        simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
        rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
          hEqToPull (Category.assoc u e_A₁ f₁) M]
        have hCancel : ∀ {g₁ g₂ : S₂ ⟶ Y} (q : g₁ = g₂) {T : S₂.Modules}
            (k : T ⟶ (Scheme.Modules.pullback g₁).obj M),
            k ≫ (Scheme.Modules.pullbackCongr q).hom.app M ≫
              (Scheme.Modules.pullbackCongr q.symm).hom.app M = k := by
          intro g₁ g₂ q T k; subst q; simp [Scheme.Modules.pullbackCongr]
        exact (hCancel (Category.assoc u e_A₁ f₁) _).symm
      refine (congrArg ((Scheme.Modules.pullback u).map
          ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M) ≫ ·) hC1).trans ?_
      rw [← Category.assoc]
      have hMapCongr : ∀ {k₁ k₂ : S₁ ⟶ Y} (q : k₁ = k₂),
          (Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackCongr q).hom.app M) ≫
            (Scheme.Modules.pullbackComp u k₂).hom.app M =
          (Scheme.Modules.pullbackComp u k₁).hom.app M ≫
            (Scheme.Modules.pullbackCongr (congrArg (u ≫ ·) q)).hom.app M := by
        intro k₁ k₂ q; subst q; simp [Scheme.Modules.pullbackCongr]
      calc ((Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M) ≫
              (Scheme.Modules.pullbackComp u (e_A₁ ≫ f₁)).hom.app M) ≫
            ((Scheme.Modules.pullbackCongr (Category.assoc u e_A₁ f₁).symm).hom.app M ≫
              (Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).inv.app M)
          = ((Scheme.Modules.pullbackComp u e_B₁).hom.app M ≫
              (Scheme.Modules.pullbackCongr (congrArg (u ≫ ·) hz₁.symm)).hom.app M) ≫
            ((Scheme.Modules.pullbackCongr (Category.assoc u e_A₁ f₁).symm).hom.app M ≫
              (Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).inv.app M) :=
            congrArg (· ≫ _) (hMapCongr hz₁.symm)
        _ = (Scheme.Modules.pullbackComp u e_B₁).hom.app M ≫
              (Scheme.Modules.pullbackCongr _).hom.app M ≫
              (Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).inv.app M := by
            simp only [Category.assoc]
            exact congrArg ((Scheme.Modules.pullbackComp u e_B₁).hom.app M ≫ ·)
              (congrArg (· ≫ (Scheme.Modules.pullbackComp (u ≫ e_A₁) f₁).inv.app M)
                (hCongrTrans (congrArg (u ≫ ·) hz₁.symm)
                  (Category.assoc u e_A₁ f₁).symm M))
    have hR : (Scheme.Modules.pullbackComp e_B₂ pB).inv.app M ≫
        (Scheme.Modules.pullbackCongr hz₂.symm).hom.app ((Scheme.Modules.pullback pB).obj M) =
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ pB) hz₂.symm)).hom.app M ≫
          (Scheme.Modules.pullbackComp (e_A₂ ≫ f₂) pB).inv.app M := by
      have : ∀ {k₁ k₂ : S₂ ⟶ Z} (q : k₁ = k₂),
          (Scheme.Modules.pullbackComp k₁ pB).inv.app M ≫
            (Scheme.Modules.pullbackCongr q).hom.app ((Scheme.Modules.pullback pB).obj M) =
          (Scheme.Modules.pullbackCongr (congrArg (· ≫ pB) q)).hom.app M ≫
            (Scheme.Modules.pullbackComp k₂ pB).inv.app M := by
        intro k₁ k₂ q; subst q; simp [Scheme.Modules.pullbackCongr]
      exact this hz₂.symm
    simp only [Functor.map_comp, Category.assoc]
    slice_lhs 1 3 => rw [hC]
    simp only [Category.assoc]
    slice_lhs 4 7 => rw [hA]
    slice_lhs 4 5 => rw [Iso.inv_hom_id_app]
    simp only [Category.id_comp, Category.assoc]
    have hCompCongr : ∀ {k₁ k₂ : S₂ ⟶ X} (q : k₁ = k₂),
        (Scheme.Modules.pullbackComp k₁ f₁).hom.app M ≫
          (Scheme.Modules.pullbackCongr (congrArg (· ≫ f₁) q)).hom.app M =
        (Scheme.Modules.pullbackCongr q).hom.app ((Scheme.Modules.pullback f₁).obj M) ≫
          (Scheme.Modules.pullbackComp k₂ f₁).hom.app M := by
      intro k₁ k₂ q; subst q; simp [Scheme.Modules.pullbackCongr]
    slice_lhs 4 5 => rw [← hCompCongr hzA.symm]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [Iso.inv_hom_id_app]
    simp only [Category.assoc]
    slice_lhs 7 8 => rw [hB]
    slice_lhs 6 7 => rw [Iso.inv_hom_id_app]
    simp only [Category.id_comp, Category.assoc]
    slice_lhs 2 3 => rw [hCongrTrans]
    slice_lhs 2 3 => rw [hCongrTrans]
    slice_lhs 2 3 => rw [hCongrTrans]
    slice_rhs 3 4 => rw [hR]
    simp only [Category.assoc]
    slice_rhs 2 3 => rw [hCongrTrans]
    rfl
  slice_lhs 3 4 => rw [h1]
  slice_lhs 4 5 => rw [h2]
  slice_lhs 5 6 => rw [h3]
  slice_lhs 6 7 => rw [hab']
  simp only [Functor.map_comp, Category.assoc] at hCore
  slice_lhs 1 8 => rw [hCore]
  simp only [Category.assoc]
  slice_lhs 5 6 => rw [← h5]
  slice_lhs 4 5 => rw [← h4]
  simp only [Category.assoc]

/-- Endpoint-wrapped form of `pull_comm_abstract` matching `hodgeLinePullbackIso` coercions. -/
private lemma pull_comm_abstract_wrapped {S₁ S₂ X Y Z W : Scheme.{0}}
    (u : S₂ ⟶ S₁)
    (pA : W ⟶ X) (f₁ : X ⟶ Y) (f₂ : W ⟶ Z) (pB : Z ⟶ Y)
    (e_A₁ : S₁ ⟶ X) (e_B₁ : S₁ ⟶ Y) (e_A₂ : S₂ ⟶ W) (e_B₂ : S₂ ⟶ Z)
    (hz₁ : e_A₁ ≫ f₁ = e_B₁) (hz₂ : e_A₂ ≫ f₂ = e_B₂)
    (hzA : e_A₂ ≫ pA = u ≫ e_A₁) (hzB : e_B₂ ≫ pB = u ≫ e_B₁)
    (w : pA ≫ f₁ = f₂ ≫ pB)
    (M_B₁ : InvertibleSheaf Y) (M_A₁ : InvertibleSheaf X)
    (M_B₂ : InvertibleSheaf Z) (M_A₂ : InvertibleSheaf W)
    (α : (InvertibleSheaf.pullback f₁).obj M_B₁ ⟶ M_A₁)
    (β : (InvertibleSheaf.pullback pA).obj M_A₁ ⟶ M_A₂)
    (γ : (InvertibleSheaf.pullback pB).obj M_B₁ ⟶ M_B₂)
    (δ : (InvertibleSheaf.pullback f₂).obj M_B₂ ⟶ M_A₂)
    (h : (InvertibleSheaf.pullback pA).map α ≫ β =
      (InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_B₁) w) ≫
        (InvertibleSheaf.pullbackComp f₂ pB).inv.app M_B₁ ≫
        (InvertibleSheaf.pullback f₂).map γ ≫ δ)
    (L₀ R₀ : S₂.Modules)
    (hL : L₀ = (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback e_B₁).obj M_B₁.obj))
    (hR : (Scheme.Modules.pullback e_A₂).obj M_A₂.obj = R₀) :
    eqToHom hL ≫
      (Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M_B₁.obj) ≫
      (Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackComp e_A₁ f₁).inv.app M_B₁.obj) ≫
      eqToHom (congrArg (fun x ↦ (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback e_A₁).obj x))
        (InvertibleSheaf.pullback_obj_obj f₁ M_B₁).symm) ≫
      (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback e_A₁).map α.hom) ≫
      (Scheme.Modules.pullbackComp u e_A₁).hom.app M_A₁.obj ≫
      (Scheme.Modules.pullbackCongr hzA.symm).hom.app M_A₁.obj ≫
      (Scheme.Modules.pullbackComp e_A₂ pA).inv.app M_A₁.obj ≫
      eqToHom (congrArg (Scheme.Modules.pullback e_A₂).obj (InvertibleSheaf.pullback_obj_obj pA M_A₁).symm) ≫
      (Scheme.Modules.pullback e_A₂).map β.hom ≫ eqToHom hR =
    eqToHom hL ≫
      (Scheme.Modules.pullbackComp u e_B₁).hom.app M_B₁.obj ≫
      (Scheme.Modules.pullbackCongr hzB.symm).hom.app M_B₁.obj ≫
      (Scheme.Modules.pullbackComp e_B₂ pB).inv.app M_B₁.obj ≫
      eqToHom (congrArg (Scheme.Modules.pullback e_B₂).obj (InvertibleSheaf.pullback_obj_obj pB M_B₁).symm) ≫
      (Scheme.Modules.pullback e_B₂).map γ.hom ≫
      (Scheme.Modules.pullbackCongr hz₂.symm).hom.app M_B₂.obj ≫
      (Scheme.Modules.pullbackComp e_A₂ f₂).inv.app M_B₂.obj ≫
      eqToHom (congrArg (Scheme.Modules.pullback e_A₂).obj (InvertibleSheaf.pullback_obj_obj f₂ M_B₂).symm) ≫
      (Scheme.Modules.pullback e_A₂).map δ.hom ≫ eqToHom hR := by
  have h0 := congrArg (eqToHom hL ≫ · ≫ eqToHom hR)
    (pull_comm_abstract u pA f₁ f₂ pB e_A₁ e_B₁ e_A₂ e_B₂ hz₁ hz₂ hzA hzB w
      M_B₁ M_A₁ M_B₂ M_A₂ α β γ δ h)
  simpa only [Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, Category.assoc] using h0

/-- Pullback compatibility of `hodgeLineEtaleIso` with `hodgeLinePullbackIso`. -/
lemma hodgeLineEtaleIso_pull_comm {S : Scheme.{0}} {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (u : Spec R₂ ⟶ Spec R₁) (hu : u ≫ p₁ = p₂) :
    letI := smooth_baseChange A g p₁
    letI := smooth_baseChange B g p₁
    letI := smooth_baseChange A g p₂
    letI := smooth_baseChange B g p₂
    let φ₁ : A.baseChange p₁ ⟶ B.baseChange p₁ := (AbelianScheme.baseChangeFunctor p₁).map φ
    let φ₂ : A.baseChange p₂ ⟶ B.baseChange p₂ := (AbelianScheme.baseChangeFunctor p₂).map φ
    letI : Etale (AbelianScheme.toOverHom φ₁).left := etale_baseChangeFunctor_map φ p₁
    letI : Etale (AbelianScheme.toOverHom φ₂).left := etale_baseChangeFunctor_map φ p₂
    (InvertibleSheaf.pullback u).map
        (hodgeLineEtaleIso R₁ g φ₁).hom ≫
        (hodgeLinePullbackIso A g p₁ p₂ u hu).hom =
      (hodgeLinePullbackIso B g p₁ p₂ u hu).hom ≫
        (hodgeLineEtaleIso R₂ g φ₂).hom := by
  have := smooth_baseChange A g p₁; have := smooth_baseChange B g p₁
  have := smooth_baseChange A g p₂; have := smooth_baseChange B g p₂
  intro φ₁ φ₂
  have : Etale (AbelianScheme.toOverHom φ₁).left := etale_baseChangeFunctor_map φ p₁
  have : Etale (AbelianScheme.toOverHom φ₂).left := etale_baseChangeFunctor_map φ p₂
  apply ObjectProperty.hom_ext
  have hz₁ : (A.baseChange p₁).zeroSection ≫ (AbelianScheme.toOverHom φ₁).left =
      (B.baseChange p₁).zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ₁))
  have hz₂ : (A.baseChange p₂).zeroSection ≫ (AbelianScheme.toOverHom φ₂).left =
      (B.baseChange p₂).zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ₂))
  have hL : ((InvertibleSheaf.pullback u).obj (hodgeLine R₁ (B.baseChange p₁) g)).obj =
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (B.baseChange p₁).zeroSection).obj
        (abelianTopDiff R₁ (B.baseChange p₁) g).obj) :=
    (InvertibleSheaf.pullback_obj_obj u _).trans
      (congrArg (Scheme.Modules.pullback u).obj
        (InvertibleSheaf.pullback_obj_obj (B.baseChange p₁).zeroSection _))
  have hR : (Scheme.Modules.pullback (A.baseChange p₂).zeroSection).obj
        (abelianTopDiff R₂ (A.baseChange p₂) g).obj =
      (hodgeLine R₂ (A.baseChange p₂) g).obj :=
    (InvertibleSheaf.pullback_obj_obj (A.baseChange p₂).zeroSection _).symm
  have hAbs := pull_comm_abstract_wrapped u (baseChangeLift A p₁ p₂ u hu)
    (AbelianScheme.toOverHom φ₁).left (AbelianScheme.toOverHom φ₂).left
    (baseChangeLift B p₁ p₂ u hu)
    (A.baseChange p₁).zeroSection (B.baseChange p₁).zeroSection
    (A.baseChange p₂).zeroSection (B.baseChange p₂).zeroSection
    hz₁ hz₂ (zeroSection_baseChangeLift A p₁ p₂ u hu) (zeroSection_baseChangeLift B p₁ p₂ u hu)
    (baseChangeLift_etale_comm φ p₁ p₂ u hu)
    (abelianTopDiff R₁ (B.baseChange p₁) g) (abelianTopDiff R₁ (A.baseChange p₁) g)
    (abelianTopDiff R₂ (B.baseChange p₂) g) (abelianTopDiff R₂ (A.baseChange p₂) g)
    (abelianTopDiffEtaleIso R₁ g φ₁).hom
    (abelianTopDiffMapIso g u (baseChangeLift A p₁ p₂ u hu) (isPullback_baseChangeLift A p₁ p₂ u hu)).hom
    (abelianTopDiffMapIso g u (baseChangeLift B p₁ p₂ u hu) (isPullback_baseChangeLift B p₁ p₂ u hu)).hom
    (abelianTopDiffEtaleIso R₂ g φ₂).hom
    (abelianTopDiffEtaleIso_pull_comm g φ p₁ p₂ u hu)
    ((InvertibleSheaf.pullback u).obj (hodgeLine R₁ (B.baseChange p₁) g)).obj
    (hodgeLine R₂ (A.baseChange p₂) g).obj hL hR
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_map,
    hodgeLinePullbackIso, hodgeLineMapIso_hom_hom, hodgeLineEtaleIso_hom_hom,
    Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.assoc]
  with_reducible exact hAbs

end PullbackCoh

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
