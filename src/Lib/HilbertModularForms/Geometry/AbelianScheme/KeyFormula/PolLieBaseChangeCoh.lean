module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import Mathlib.Tactic.Lemma

/-!
# Abstract Pullback Pseudofunctor Coherence for `invCotangentProj`

Proves the two pure `Scheme.Modules.pullback` coherence squares (`pullback_sectionRetract_coh`
and `pullback_commSq_coh`) for abstract schemes and morphisms, avoiding unfolding of
`AbelianScheme` or `Limits.pullback` limits.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section CoherenceHelpers

private lemma pullback_map_pullbackId_inv {X Y : Scheme.{0}} (g : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).inv.app M) =
      eqToHom (by simp) ≫ (Scheme.Modules.pullbackComp g (𝟙 Y)).inv.app M := by
  have h := Scheme.Modules.pseudofunctor_left_unitality_app g M
  apply (cancel_mono ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).hom.app M))).1
  rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.assoc, h,
    eqToHom_trans, eqToHom_refl]

private lemma pullbackId_inv_app_pullback {X Y : Scheme.{0}} (g : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback g).obj M) =
      eqToHom (by simp) ≫ (Scheme.Modules.pullbackComp (𝟙 X) g).inv.app M := by
  have h := Scheme.Modules.pseudofunctor_right_unitality_app g M
  apply (cancel_mono ((Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M))).1
  rw [Iso.inv_hom_id_app, Category.assoc, h, eqToHom_trans, eqToHom_refl]

private lemma pullbackComp_inv_comp_pullbackCongr_hom {X Y Z : Scheme.{0}} {a b : X ⟶ Y}
    (p : a = b) (f : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp a f).inv.app M ≫
        (Scheme.Modules.pullbackCongr p).hom.app ((Scheme.Modules.pullback f).obj M) =
      eqToHom (by rw [p]) ≫ (Scheme.Modules.pullbackComp b f).inv.app M := by
  subst p
  simp [Scheme.Modules.pullbackCongr]

private lemma pullback_map_pullbackCongr_hom_comp_pullbackComp_hom {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) {a b : Y ⟶ Z} (p : a = b) (M : Z.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr p).hom.app M) ≫
        (Scheme.Modules.pullbackComp f b).hom.app M =
      (Scheme.Modules.pullbackComp f a).hom.app M ≫ eqToHom (by rw [p]) := by
  subst p
  simp [Scheme.Modules.pullbackCongr]

end CoherenceHelpers

lemma pullback_sectionRetract_coh {A A' P P' : Scheme.{0}}
    (gpb : A' ⟶ A) (gP : P' ⟶ P) (σ : A ⟶ P) (σ' : A' ⟶ P') (m : P ⟶ A) (m' : P' ⟶ A')
    (hσm : σ ≫ m = 𝟙 A) (hσm' : σ' ≫ m' = 𝟙 A')
    (hσ_w : gpb ≫ σ = σ' ≫ gP) (hm_w : gP ≫ m = m' ≫ gpb)
    (Ω : A.Modules) (Ω' : A'.Modules) (α : (Scheme.Modules.pullback gpb).obj Ω ≅ Ω') :
    α.hom ≫
        (Scheme.Modules.pullbackCompIsoId hσm').inv.app Ω' ≫
        (Scheme.Modules.pullback σ').map
          ((Scheme.Modules.pullback m').map α.inv ≫
            (Scheme.Modules.pullbackComp m' gpb).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr hm_w).inv.app Ω ≫
            (Scheme.Modules.pullbackComp gP m).inv.app Ω) =
      (Scheme.Modules.pullback gpb).map
          ((Scheme.Modules.pullbackCompIsoId hσm).inv.app Ω) ≫
        (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback m).obj Ω) := by
  have hnat : α.hom ≫ (Scheme.Modules.pullbackCompIsoId hσm').inv.app Ω' =
      (Scheme.Modules.pullbackCompIsoId hσm').inv.app ((Scheme.Modules.pullback gpb).obj Ω) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullback m').map α.hom) := by
    have h := (Scheme.Modules.pullbackCompIsoId hσm').inv.naturality α.hom
    dsimp only [Functor.id_map, Functor.comp_map] at h
    exact h
  have hL : α.hom ≫
        (Scheme.Modules.pullbackCompIsoId hσm').inv.app Ω' ≫
        (Scheme.Modules.pullback σ').map
          ((Scheme.Modules.pullback m').map α.inv ≫
            (Scheme.Modules.pullbackComp m' gpb).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr hm_w).inv.app Ω ≫
            (Scheme.Modules.pullbackComp gP m).inv.app Ω) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj Ω)
        (by rw [Category.assoc, hm_w, ← Category.assoc, hσm', Category.id_comp])) ≫
        (Scheme.Modules.pullbackComp (σ' ≫ gP) m).inv.app Ω ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback m).obj Ω) := by
    rw [← Category.assoc, hnat, Category.assoc, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Scheme.Modules.pullbackCompIsoId_inv_app]
    simp only [Category.assoc]
    rw [pullbackId_inv_app_pullback gpb Ω]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' m').inv.app _),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app σ' m' gpb Ω]
    have hc1 : (Scheme.Modules.pullbackCongr hσm').inv.app ((Scheme.Modules.pullback gpb).obj Ω) ≫
          (Scheme.Modules.pullbackComp (σ' ≫ m') gpb).hom.app Ω =
        (Scheme.Modules.pullbackComp (𝟙 A') gpb).hom.app Ω ≫ eqToHom (by rw [hσm']) :=
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hσm'.symm gpb Ω
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr hσm').inv.app _), hc1]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp (𝟙 A') gpb).inv.app Ω),
      Iso.inv_hom_id_app]
    simp only [Category.id_comp, eqToHom_trans_assoc]
    have hc2 : (Scheme.Modules.pullbackComp σ' (m' ≫ gpb)).inv.app Ω ≫
          (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hm_w).inv.app Ω) =
        eqToHom (by rw [hm_w]) ≫ (Scheme.Modules.pullbackComp σ' (gP ≫ m)).inv.app Ω :=
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app σ' hm_w.symm Ω
    rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' (m' ≫ gpb)).inv.app Ω), hc2]
    simp only [Category.assoc, eqToHom_trans_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app]
  have hR : (Scheme.Modules.pullback gpb).map
          ((Scheme.Modules.pullbackCompIsoId hσm).inv.app Ω) ≫
        (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback m).obj Ω) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj Ω)
        (by rw [Category.assoc, hm_w, ← Category.assoc, hσm', Category.id_comp])) ≫
        (Scheme.Modules.pullbackComp (σ' ≫ gP) m).inv.app Ω ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback m).obj Ω) := by
    rw [Scheme.Modules.pullbackCompIsoId_inv_app, Functor.map_comp, Functor.map_comp,
      pullback_map_pullbackId_inv gpb Ω]
    simp only [Category.assoc]
    have hc1 : (Scheme.Modules.pullbackComp gpb (𝟙 A)).inv.app Ω ≫
          (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackCongr hσm).inv.app Ω) =
        eqToHom (by rw [hσm]) ≫ (Scheme.Modules.pullbackComp gpb (σ ≫ m)).inv.app Ω :=
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app gpb hσm.symm Ω
    rw [← Category.assoc ((Scheme.Modules.pullbackComp gpb (𝟙 A)).inv.app Ω), hc1,
      Category.assoc, ← Category.assoc ((Scheme.Modules.pullbackComp gpb (σ ≫ m)).inv.app Ω),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app gpb σ m Ω]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp gpb σ).inv.app _),
      Iso.inv_hom_id_app, Category.id_comp,
      ← Category.assoc ((Scheme.Modules.pullbackComp (gpb ≫ σ) m).inv.app Ω),
      pullbackComp_inv_comp_pullbackCongr_hom hσ_w m Ω]
    simp only [Category.assoc, eqToHom_trans_assoc]
  exact hL.trans hR.symm

lemma pullback_commSq_coh {A A' P P' B B' : Scheme.{0}}
    (gpb : A' ⟶ A) (gP : P' ⟶ P) (f : B' ⟶ B)
    (σ : A ⟶ P) (σ' : A' ⟶ P') (p₂ : P ⟶ A) (p₂' : P' ⟶ A')
    (π : A ⟶ B) (π' : A' ⟶ B') (e : B ⟶ A) (e' : B' ⟶ A')
    (hσp₂ : σ ≫ p₂ = π ≫ e) (hσp₂' : σ' ≫ p₂' = π' ≫ e')
    (hσ_w : gpb ≫ σ = σ' ≫ gP) (hp₂_w : gP ≫ p₂ = p₂' ≫ gpb)
    (hπ_w : gpb ≫ π = π' ≫ f) (he_w : e' ≫ gpb = f ≫ e)
    (Ω : A.Modules) (Ω' : A'.Modules) (α : (Scheme.Modules.pullback gpb).obj Ω ≅ Ω') :
    let sq : CommSq σ π p₂ e := ⟨hσp₂⟩
    let sq' : CommSq σ' π' p₂' e' := ⟨hσp₂'⟩
    (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullback σ').map
          ((Scheme.Modules.pullbackComp gP p₂).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr hp₂_w).hom.app Ω ≫
            (Scheme.Modules.pullbackComp p₂' gpb).inv.app Ω ≫
            (Scheme.Modules.pullback p₂').map α.hom) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq').hom.app Ω' =
      (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app Ω) ≫
        (Scheme.Modules.pullbackComp gpb π).hom.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hπ_w).hom.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullbackComp π' f).inv.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullback π').map
          ((Scheme.Modules.pullbackComp f e).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr he_w.symm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp e' gpb).inv.app Ω ≫
            (Scheme.Modules.pullback e').map α.hom) := by
  intro sq sq'
  have hnat : (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullback p₂').map α.hom) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq').hom.app Ω' =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq').hom.app ((Scheme.Modules.pullback gpb).obj Ω) ≫
        (Scheme.Modules.pullback π').map ((Scheme.Modules.pullback e').map α.hom) := by
    exact (Scheme.Modules.pullbackCompIsoOfCommSq sq').hom.naturality α.hom
  have hL : (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullback σ').map
          ((Scheme.Modules.pullbackComp gP p₂).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr hp₂_w).hom.app Ω ≫
            (Scheme.Modules.pullbackComp p₂' gpb).inv.app Ω ≫
            (Scheme.Modules.pullback p₂').map α.hom) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq').hom.app Ω' =
      (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackComp σ p₂).hom.app Ω) ≫
        (Scheme.Modules.pullbackComp gpb (σ ≫ p₂)).hom.app Ω ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj Ω)
          (by rw [← Category.assoc, hσ_w, Category.assoc, hp₂_w, ← Category.assoc, hσp₂',
            Category.assoc])) ≫
        (Scheme.Modules.pullbackComp π' (e' ≫ gpb)).inv.app Ω ≫
        (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackComp e' gpb).inv.app Ω) ≫
        (Scheme.Modules.pullback π').map ((Scheme.Modules.pullback e').map α.hom) := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [hnat, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' gP).inv.app _),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app σ' gP p₂ Ω]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' (gP ≫ p₂)).inv.app Ω),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app σ' hp₂_w Ω]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' (p₂' ≫ gpb)).inv.app Ω),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' p₂').inv.app _), Iso.inv_hom_id_app,
      Category.id_comp,
      ← Category.assoc ((Scheme.Modules.pullbackComp (σ' ≫ p₂') gpb).inv.app Ω),
      pullbackComp_inv_comp_pullbackCongr_hom hσp₂' gpb Ω]
    simp only [Category.assoc]
    have hinvL : (Scheme.Modules.pullbackComp (π' ≫ e') gpb).inv.app Ω ≫
          (Scheme.Modules.pullbackComp π' e').inv.app ((Scheme.Modules.pullback gpb).obj Ω) =
        eqToHom (by simp) ≫
          (Scheme.Modules.pullbackComp π' (e' ≫ gpb)).inv.app Ω ≫
          (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackComp e' gpb).inv.app Ω) := by
      rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp (π' ≫ e') gpb).inv.app Ω), hinvL]
    simp only [Category.assoc]
    have hfg : (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
          (Scheme.Modules.pullbackComp (gpb ≫ σ) p₂).hom.app Ω =
        (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackComp σ p₂).hom.app Ω) ≫
          (Scheme.Modules.pullbackComp gpb (σ ≫ p₂)).hom.app Ω ≫ eqToHom (by simp) := by
      symm
      rw [← Category.assoc,
        Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr hσ_w).hom.app _),
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hσ_w p₂ Ω]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp gpb σ).hom.app _), hfg]
    simp only [Category.assoc, eqToHom_trans_assoc]
  have hR : (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app Ω) ≫
        (Scheme.Modules.pullbackComp gpb π).hom.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hπ_w).hom.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullbackComp π' f).inv.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullback π').map
          ((Scheme.Modules.pullbackComp f e).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr he_w.symm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp e' gpb).inv.app Ω ≫
            (Scheme.Modules.pullback e').map α.hom) =
      (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackComp σ p₂).hom.app Ω) ≫
        (Scheme.Modules.pullbackComp gpb (σ ≫ p₂)).hom.app Ω ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj Ω)
          (by rw [← Category.assoc, hσ_w, Category.assoc, hp₂_w, ← Category.assoc, hσp₂',
            Category.assoc])) ≫
        (Scheme.Modules.pullbackComp π' (e' ≫ gpb)).inv.app Ω ≫
        (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackComp e' gpb).inv.app Ω) ≫
        (Scheme.Modules.pullback π').map ((Scheme.Modules.pullback e').map α.hom) := by
    rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    have hcomp_step :=
      Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
        gpb π e hπ_w Ω
    rw [← Category.assoc ((Scheme.Modules.pullbackComp gpb π).hom.app _),
      ← Category.assoc ((Scheme.Modules.pullback gpb).map
        ((Scheme.Modules.pullbackComp π e).inv.app Ω)),
      ← hcomp_step]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp (π' ≫ f) e).inv.app Ω)]
    have hinv : (Scheme.Modules.pullbackComp (π' ≫ f) e).inv.app Ω ≫
          (Scheme.Modules.pullbackComp π' f).inv.app ((Scheme.Modules.pullback e).obj Ω) =
        eqToHom (by simp) ≫
          (Scheme.Modules.pullbackComp π' (f ≫ e)).inv.app Ω ≫
          (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackComp f e).inv.app Ω) := by
      rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hinv, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackComp f e).inv.app Ω)),
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc ((Scheme.Modules.pullbackComp π' (f ≫ e)).inv.app Ω),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app π' he_w.symm Ω]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullbackCongr hσp₂).hom.app Ω)),
      pullback_map_pullbackCongr_hom_comp_pullbackComp_hom gpb hσp₂ Ω]
    simp only [Category.assoc, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app,
      eqToHom_trans_assoc]
  exact hL.trans hR.symm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
