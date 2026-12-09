module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeLinPowerIso
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Pure-Deck Adjunction & Monoidal Compatibility Helpers (`PureDeckCounit`)

Small categorical helpers used by `HodgeWeightLiftO`:
1. `linearizationEquiv_pureDeck_map`: naturality of `pureDeckLinearization`.
2. `pushforwardAction_counit_compat` & `pushforwardAction_counit_pureDeck`: adjunction
   compatibility between `SheafLinearization.pushforwardAction` and `pureDeckLinearization`.
3. `pureDeck_sectionsAct_pullbackSections`: `pureDeckLinearization` fixes pulled-back sections.
4. `pullback_δ_pureDeck_gen`: monoidal `δ` compatibility for `pureDeckLinearization`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

lemma linearizationEquiv_pureDeck_map {X B : Scheme.{0}} {G : Type} [Group G]
    (σX : G →* Aut X) (f : X ⟶ B) (hf : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    {𝒩₁ 𝒩₂ : B.Modules} (φ : 𝒩₁ ⟶ 𝒩₂) :
    LinearizationEquiv (pureDeckLinearization σX f hf 𝒩₁) (pureDeckLinearization σX f hf 𝒩₂)
      ((Scheme.Modules.pullback f).map φ) := fun g ↦ by
  dsimp only [pureDeckLinearization]
  have h1 := ((Scheme.Modules.pullbackComp (σX g⁻¹).asIso.hom f).hom.naturality φ).symm
  have h2 := ((Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.naturality φ).symm
  dsimp only [CategoryTheory.Functor.comp_map] at h1
  rw [← Category.assoc, ← h1, Category.assoc, ← h2, Category.assoc]

/-- Categorical adjunction compatibility of `SheafLinearization.pushforwardAction` with the
pullback–pushforward counit. -/
lemma pushforwardAction_counit_compat {U Y : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (f : U ⟶ Y)
    (hf : ∀ g : G, (σU g).asIso.hom ≫ f = f) (g : G) :
    (Scheme.Modules.pullback f).map (L.pushforwardAction f hf g).asHom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app ℳ =
      (Scheme.Modules.pullbackCongr (hf g⁻¹)).inv.app ((Scheme.Modules.pushforward f).obj ℳ) ≫
        (Scheme.Modules.pullbackComp (σU g⁻¹).asIso.hom f).inv.app
          ((Scheme.Modules.pushforward f).obj ℳ) ≫
        (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app ℳ) ≫ L.β g := by
  let t := (σU g⁻¹).asIso.hom
  let ε := (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app ℳ
  have hcounit : ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ ℳ) ε =
      𝟙 ((Scheme.Modules.pushforward f).obj ℳ) := by
    rw [Adjunction.homEquiv_unit]
    exact (Scheme.Modules.pullbackPushforwardAdjunction f).right_triangle_components ℳ
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ ℳ).injective
  rw [Adjunction.homEquiv_naturality_left, hcounit, Category.comp_id,
    homEquiv_pullbackComp_congr t f f (hf g⁻¹) ((Scheme.Modules.pushforward f).obj ℳ) ℳ
      ((Scheme.Modules.pullback t).map ε ≫ L.β g)]
  have hcomp :
      (((Scheme.Modules.pullbackPushforwardAdjunction f).comp
          (Scheme.Modules.pullbackPushforwardAdjunction t)).homEquiv _ ℳ)
        ((Scheme.Modules.pullback t).map ε ≫ L.β g) =
      (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv ℳ ℳ (L.β g)) := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right]
    change ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ ℳ) ε ≫ _ = _
    rw [hcounit, Category.id_comp]; rfl
  rw [hcomp]
  rfl

/-- Pure-deck form of `pushforwardAction_counit_compat`. -/
lemma pushforwardAction_counit_pureDeck {U Y : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (f : U ⟶ Y)
    (hf : ∀ g : G, (σU g).asIso.hom ≫ f = f) (g : G) :
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app ℳ) ≫ L.β g =
      (pureDeckLinearization σU f hf ((Scheme.Modules.pushforward f).obj ℳ)).β g ≫
        (Scheme.Modules.pullback f).map (L.pushforwardAction f hf g).asHom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app ℳ := by
  rw [pushforwardAction_counit_compat L f hf g]
  dsimp only [pureDeckLinearization]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- `pureDeckLinearization` acts trivially on global sections pulled back along `f`. -/
lemma pureDeck_sectionsAct_pullbackSections {X B : Scheme.{0}} {G : Type} [Group G]
    (σX : G →* Aut X) (f : X ⟶ B) (hf : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (𝒩 : B.Modules) (g : G) (s : Γ(𝒩, ⊤)) :
    linSectionsAct (pureDeckLinearization σX f hf 𝒩) g (f.pullbackSections 𝒩 ⊤ s) =
      f.pullbackSections 𝒩 ⊤ s := by
  dsimp only [linSectionsAct, pureDeckLinearization]
  rw [← Scheme.Hom.pullbackSections_comp_of_eq f 𝒩 (σX g⁻¹).asIso.hom (hf g⁻¹) s]
  have h1 : (((Scheme.Modules.pullbackComp (σX g⁻¹).asIso.hom f).inv.app 𝒩 ≫
      (Scheme.Modules.pullbackComp (σX g⁻¹).asIso.hom f).hom.app 𝒩) ≫
      (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app 𝒩).app ⊤
      (((Scheme.Modules.pullbackCongr (hf g⁻¹)).inv.app 𝒩).app ⊤ (f.pullbackSections 𝒩 ⊤ s)) =
      (((Scheme.Modules.pullbackCongr (hf g⁻¹)).inv.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app 𝒩).app ⊤) (f.pullbackSections 𝒩 ⊤ s) := by
    rw [Iso.inv_hom_id_app, Category.id_comp]; rfl
  have h2 : (((Scheme.Modules.pullbackCongr (hf g⁻¹)).inv.app 𝒩 ≫
      (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app 𝒩).app ⊤) (f.pullbackSections 𝒩 ⊤ s) =
      f.pullbackSections 𝒩 ⊤ s := by
    rw [Iso.inv_hom_id_app]; rfl
  exact h1.trans h2

/-- Monoidal `δ` compatibility for `pureDeckLinearization`. -/
lemma pullback_δ_pureDeck_gen {X B : Scheme.{0}} {G : Type} [Group G]
    (σX : G →* Aut X) (f : X ⟶ B) (hf : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (ℳ₁ ℳ₂ : B.Modules) (g : G) :
    (Scheme.Modules.pullback (σX g⁻¹).asIso.hom).map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℳ₁ ℳ₂) ≫
      ((pureDeckLinearization σX f hf ℳ₁).tensor (pureDeckLinearization σX f hf ℳ₂)).β g =
      (pureDeckLinearization σX f hf (ℳ₁ ⊗ ℳ₂)).β g ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℳ₁ ℳ₂ := by
  let t := (σX g⁻¹).asIso.hom
  dsimp only [pureDeckLinearization, SheafLinearization.tensor]
  rw [← tensorHom_comp_tensorHom]
  have hcomp : (Scheme.Modules.pullback t).map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℳ₁ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback t) _ _ ≫
        ((Scheme.Modules.pullbackComp t f).hom.app ℳ₁ ⊗ₘ
          (Scheme.Modules.pullbackComp t f).hom.app ℳ₂) =
      (Scheme.Modules.pullbackComp t f).hom.app (ℳ₁ ⊗ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (t ≫ f)) ℳ₁ ℳ₂ := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp t f).inv.app (ℳ₁ ⊗ ℳ₂)), Iso.inv_hom_id_app_assoc]
    exact (Scheme.Modules.pullback_comp_δ t f ℳ₁ ℳ₂).symm
  have hcongr : ∀ {f₁ f₂ : X ⟶ B} (h : f₁ = f₂),
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f₁) ℳ₁ ℳ₂ ≫
        ((Scheme.Modules.pullbackCongr h).hom.app ℳ₁ ⊗ₘ (Scheme.Modules.pullbackCongr h).hom.app ℳ₂) =
      (Scheme.Modules.pullbackCongr h).hom.app (ℳ₁ ⊗ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f₂) ℳ₁ ℳ₂ := by
    intro f₁ f₂ h; subst h; simp [Scheme.Modules.pullbackCongr]
  rw [← Category.assoc _ ((Scheme.Modules.pullbackComp t f).hom.app ℳ₁ ⊗ₘ _),
    ← Category.assoc ((Scheme.Modules.pullback t).map _), hcomp, Category.assoc,
    hcongr (hf g⁻¹), Category.assoc]

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
