module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeMapIsoAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.LinearizationBaseChange
import Mathlib.Tactic.Lemma

/-!
# Generic Pullback Compatibility of `fiberTriv₁` and `linωInvHom`

Proves `eωOfPullback`, `fiberTriv₁_ofPullback`, and `pullback_linω_fiberTriv₁_eq`, pulling back
weight-1 complex fiber trivializations and `SheafLinearization.pullback` equivariance identities
along any equivariant morphism `p : U₁ ⟶ U₂` of schemes with `G`-actions.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section PullbackFiberTriv

variable {F : Type} [Field F] [NumberField F]

/-- Pulls back a weight-1 open-chart Hodge identification `eω_g` along `p : U₁ ⟶ U₂` via
`hq : q ≫ p = q_g`. -/
def eωOfPullback {U₁ U₂ : Scheme.{0}} (p : U₁ ⟶ U₂) (ω : InvertibleSheaf U₂)
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U₁) (q_g : fam.Y ⟶ U₂) (hq : q ≫ p = q_g)
    (eω_g : (InvertibleSheaf.pullback (fam.U.ι ≫ q_g)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g)) :
    (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ((InvertibleSheaf.pullback p).obj ω) ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g) :=
  (InvertibleSheaf.pullbackComp (fam.U.ι ≫ q) p).app ω ≪≫
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) (by rw [Category.assoc, hq])) ≪≫
    eω_g

private lemma eqToHom_pullbackComp_inv {X Y Z : Scheme.{0}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (g : X ⟶ Y) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp g f₁).inv.app L ≫
        (InvertibleSheaf.pullback g).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hf)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (g ≫ ·) hf)) ≫
        (InvertibleSheaf.pullbackComp g f₂).inv.app L := by
  subst hf; simp

lemma fiberTriv₁_ofPullback {U₁ U₂ : Scheme.{0}} (p : U₁ ⟶ U₂) (ω : InvertibleSheaf U₂)
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U₁) (q_g : fam.Y ⟶ U₂) (hq : q ≫ p = q_g)
    (eω_g : (InvertibleSheaf.pullback (fam.U.ι ≫ q_g)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (τ : HilbertHalfSpace F) :
    (fiberTriv₁ ((InvertibleSheaf.pullback p).obj ω) fam q (eωOfPullback p ω fam q q_g hq eω_g) τ).hom =
      (InvertibleSheaf.pullbackComp (fam.D.η τ ≫ fam.U.ι ≫ q) p).hom.app ω ≫
        eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω)
          (by rw [Category.assoc, Category.assoc, hq])) ≫
        (fiberTriv₁ ω fam q_g eω_g τ).hom := by
  dsimp only [fiberTriv₁, eωOfPullback, Iso.trans_hom, Iso.symm_hom, Iso.app, Iso.symm,
    Functor.mapIso_hom, eqToIso.hom]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have hassoc := reassoc_of% (invertiblePullback_assoc (fam.D.η τ) (fam.U.ι ≫ q) p ω)
  rw [hassoc]
  congr 1
  have heq := reassoc_of% (eqToHom_pullbackComp_inv
    (f₁ := (fam.U.ι ≫ q) ≫ p) (f₂ := fam.U.ι ≫ q_g) (by rw [Category.assoc, hq]) (fam.D.η τ) ω)
  rw [heq]
  simp only [eqToHom_trans_assoc]

private lemma pullbackComp_inv_assoc {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (ℳ : W.Modules) :
    (Scheme.Modules.pullbackComp f (g ≫ h)).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).inv.app ℳ) ≫
        (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj ℳ) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ) (Category.assoc f g h).symm) ≫
        (Scheme.Modules.pullbackComp (f ≫ g) h).inv.app ℳ := by
  have ha := reassoc_of% (Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app f g h ℳ)
  have h1 : (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app ℳ ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ) (Category.assoc f g h)) ≫
        (Scheme.Modules.pullbackComp f (g ≫ h)).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).inv.app ℳ) ≫
        (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj ℳ) =
      𝟙 _ := by
    rw [← ha, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    have hmid : (Scheme.Modules.pullback f).map
        (𝟙 ((Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback g).obj ℳ)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [hmid]
    dsimp only [Functor.comp_obj]
    rw [Category.id_comp, Iso.inv_hom_id_app]
  have h2 := congrArg (fun u ↦ eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ)
      (Category.assoc f g h).symm) ≫ (Scheme.Modules.pullbackComp (f ≫ g) h).inv.app ℳ ≫ u) h1
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h2

private lemma pullback_linωInvHom_compat_modules {U₁ U₂ X : Scheme.{0}} {G : Type} [Group G]
    {σ₁ : G →* Aut U₁} {σ₂ : G →* Aut U₂} (p : U₁ ⟶ U₂)
    (hp : ∀ g : G, (σ₁ g).asIso.hom ≫ p = p ≫ (σ₂ g).asIso.hom)
    (ℳ : U₂.Modules) (lin : SheafLinearization σ₂ ℳ) (η₁ : X ⟶ U₁) (g : G) :
    (Scheme.Modules.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv.app ((Scheme.Modules.pullback p).obj ℳ) ≫
      (Scheme.Modules.pullback η₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (hp g⁻¹))).hom.app ℳ ≫
          (Scheme.Modules.pullback p).map (lin.β g)) ≫
      (Scheme.Modules.pullbackComp η₁ p).hom.app ℳ =
    (Scheme.Modules.pullbackComp (η₁ ≫ (σ₁ g⁻¹).asIso.hom) p).hom.app ℳ ≫
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ)
        (by rw [Category.assoc, hp g⁻¹, ← Category.assoc])) ≫
      (Scheme.Modules.pullbackComp (η₁ ≫ p) (σ₂ g⁻¹).asIso.hom).inv.app ℳ ≫
      (Scheme.Modules.pullback (η₁ ≫ p)).map (lin.β g) := by
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc η₁
    (σ₁ g⁻¹).asIso.hom p ℳ]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc η₁
    (hp g⁻¹) ℳ]
  have hnat := (Scheme.Modules.pullbackComp η₁ p).hom.naturality (lin.β g)
  dsimp only [Functor.comp_map] at hnat
  rw [hnat]
  have hinv := reassoc_of% (pullbackComp_inv_assoc η₁ p (σ₂ g⁻¹).asIso.hom ℳ)
  rw [hinv]
  simp only [eqToHom_trans_assoc]

private lemma pullback_linωInvHom_compat {U₁ U₂ X : Scheme.{0}} {G : Type} [Group G]
    {σ₁ : G →* Aut U₁} {σ₂ : G →* Aut U₂} (p : U₁ ⟶ U₂)
    (hp : ∀ g : G, (σ₁ g).asIso.hom ≫ p = p ≫ (σ₂ g).asIso.hom)
    (ω : InvertibleSheaf U₂) (lin : SheafLinearization σ₂ ω.obj) (η₁ : X ⟶ U₁) (g : G) :
    (InvertibleSheaf.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv.app
        ((InvertibleSheaf.pullback p).obj ω) ≫
      (InvertibleSheaf.pullback η₁).map
        (linωInvHom (ω := (InvertibleSheaf.pullback p).obj ω) (lin.pullback p hp) g) ≫
      (InvertibleSheaf.pullbackComp η₁ p).hom.app ω =
    (InvertibleSheaf.pullbackComp (η₁ ≫ (σ₁ g⁻¹).asIso.hom) p).hom.app ω ≫
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω)
        (by rw [Category.assoc, hp g⁻¹, ← Category.assoc])) ≫
      (InvertibleSheaf.pullbackComp (η₁ ≫ p) (σ₂ g⁻¹).asIso.hom).inv.app ω ≫
      (InvertibleSheaf.pullback (η₁ ≫ p)).map (linωInvHom lin g) := by
  apply ObjectProperty.hom_ext
  have heq : ∀ {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} (h : L₁ = L₂),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := fun h ↦ by
    subst h; rfl
  have h_obj : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (L : InvertibleSheaf B),
      eqToHom (InvertibleSheaf.pullback_obj_obj f L) = 𝟙 ((Scheme.Modules.pullback f).obj L.obj) :=
    fun _ _ ↦ eqToHom_refl _ _
  have h_obj_s : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (L : InvertibleSheaf B),
      eqToHom (InvertibleSheaf.pullback_obj_obj f L).symm = 𝟙 ((Scheme.Modules.pullback f).obj L.obj) :=
    fun _ _ ↦ eqToHom_refl _ _
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullbackComp_hom_app_hom, InvertibleSheaf.pullback_map, linωInvHom,
    ObjectProperty.homMk_hom, SheafLinearization.pullback, heq, h_obj, h_obj_s]
  exact pullback_linωInvHom_compat_modules p hp ω.obj lin η₁ g

private lemma congr_lin_eqToHom {U₂ X : Scheme.{0}} {G : Type} [Group G] {σ₂ : G →* Aut U₂}
    (ω : InvertibleSheaf U₂) (lin : SheafLinearization σ₂ ω.obj) (g : G)
    {f₁ f₂ : X ⟶ U₂} (hf : f₁ = f₂) :
    (InvertibleSheaf.pullbackComp f₁ (σ₂ g⁻¹).asIso.hom).inv.app ω ≫
        (InvertibleSheaf.pullback f₁).map (linωInvHom lin g) ≫
        eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hf) =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω)
        (congrArg (· ≫ (σ₂ g⁻¹).asIso.hom) hf)) ≫
      (InvertibleSheaf.pullbackComp f₂ (σ₂ g⁻¹).asIso.hom).inv.app ω ≫
        (InvertibleSheaf.pullback f₂).map (linωInvHom lin g) := by
  subst hf; simp

private lemma congr_pbComp_eqToHom {U₁ U₂ X : Scheme.{0}} (p : U₁ ⟶ U₂) (ω : InvertibleSheaf U₂)
    {f₁ f₂ : X ⟶ U₁} (hf : f₁ = f₂) :
    (InvertibleSheaf.pullbackComp f₁ p).hom.app ω =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ((InvertibleSheaf.pullback p).obj ω))
        hf) ≫
      (InvertibleSheaf.pullbackComp f₂ p).hom.app ω ≫
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) (congrArg (· ≫ p) hf.symm)) := by
  subst hf; simp

/-- Pulls back a weight-1 fiber equivariance identity from `(ω, lin)` on `U₂` to
`((InvertibleSheaf.pullback p).obj ω, lin.pullback p hp)` on `U₁`. -/
theorem pullback_linω_fiberTriv₁_eq {U₁ U₂ : Scheme.{0}} {G : Type} [Group G]
    {σ₁ : G →* Aut U₁} {σ₂ : G →* Aut U₂} (p : U₁ ⟶ U₂)
    (hp : ∀ g : G, (σ₁ g).asIso.hom ≫ p = p ≫ (σ₂ g).asIso.hom)
    (ω : InvertibleSheaf U₂) (lin : SheafLinearization σ₂ ω.obj)
    (fam₁ fam₂ : HodgePullbackFamily F) (q₁ : fam₁.Y ⟶ U₁) (q₂ : fam₂.Y ⟶ U₁)
    (q₁_g : fam₁.Y ⟶ U₂) (q₂_g : fam₂.Y ⟶ U₂) (hq₁ : q₁ ≫ p = q₁_g) (hq₂ : q₂ ≫ p = q₂_g)
    (eω₁_g : (InvertibleSheaf.pullback (fam₁.U.ι ≫ q₁_g)).obj ω ≅
      (InvertibleSheaf.pullback fam₁.p_U).obj (globalHodgeLine fam₁.S fam₁.A fam₁.g))
    (eω₂_g : (InvertibleSheaf.pullback (fam₂.U.ι ≫ q₂_g)).obj ω ≅
      (InvertibleSheaf.pullback fam₂.p_U).obj (globalHodgeLine fam₂.S fam₂.A fam₂.g))
    (g : G) (τ₁ τ₂ : HilbertHalfSpace F)
    (hη : (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁) ≫ (σ₁ g⁻¹).asIso.hom = fam₂.D.η τ₂ ≫ fam₂.U.ι ≫ q₂)
    (hη_g : (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁_g) ≫ (σ₂ g⁻¹).asIso.hom = fam₂.D.η τ₂ ≫ fam₂.U.ι ≫ q₂_g)
    (c_scal : ℂ)
    (hglob :
      (InvertibleSheaf.pullbackComp (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁_g) (σ₂ g⁻¹).asIso.hom).inv.app ω ≫
        (InvertibleSheaf.pullback (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁_g)).map (linωInvHom lin g) ≫
        (fiberTriv₁ ω fam₁ q₁_g eω₁_g τ₁).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hη_g) ≫
        (fiberTriv₁ ω fam₂ q₂_g eω₂_g τ₂).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c_scal))) :
    (InvertibleSheaf.pullbackComp (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁) (σ₁ g⁻¹).asIso.hom).inv.app
        ((InvertibleSheaf.pullback p).obj ω) ≫
      (InvertibleSheaf.pullback (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁)).map
        (linωInvHom (ω := (InvertibleSheaf.pullback p).obj ω) (lin.pullback p hp) g) ≫
      (fiberTriv₁ ((InvertibleSheaf.pullback p).obj ω) fam₁ q₁
        (eωOfPullback p ω fam₁ q₁ q₁_g hq₁ eω₁_g) τ₁).hom =
    eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ((InvertibleSheaf.pullback p).obj ω))
        hη) ≫
      (fiberTriv₁ ((InvertibleSheaf.pullback p).obj ω) fam₂ q₂
        (eωOfPullback p ω fam₂ q₂ q₂_g hq₂ eω₂_g) τ₂).hom ≫
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c_scal)) := by
  have h1p : (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁) ≫ p = fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁_g := by
    rw [Category.assoc, Category.assoc, hq₁]
  have hcompat := reassoc_of% (pullback_linωInvHom_compat p hp ω lin (fam₁.D.η τ₁ ≫ fam₁.U.ι ≫ q₁) g)
  have hclin := reassoc_of% (congr_lin_eqToHom ω lin g h1p)
  rw [fiberTriv₁_ofPullback p ω fam₁ q₁ q₁_g hq₁ eω₁_g τ₁,
    fiberTriv₁_ofPullback p ω fam₂ q₂ q₂_g hq₂ eω₂_g τ₂]
  simp only [Category.assoc]
  rw [hcompat, hclin, hglob, congr_pbComp_eqToHom p ω hη]
  simp only [Category.assoc, eqToHom_trans_assoc]

end PullbackFiberTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
