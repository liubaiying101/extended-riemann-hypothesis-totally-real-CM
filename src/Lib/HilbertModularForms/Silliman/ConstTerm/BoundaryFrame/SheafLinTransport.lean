module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# `SheafLinearization` Transport, Pullback, and Scalar Twist

Equivariance combinators for `SheafLinearization`:
1. `SheafLinearization.ofIso`: transport a `G`-linearization along an isomorphism `e : ℳ ≅ 𝒩`.
2. `SheafLinearization.pullback`: pull back a `G`-linearization along a `G`-equivariant morphism
   `f : U ⟶ V`.
3. `SheafLinearization.twistChar`: twist a `G`-linearization by a `G`-invariant character
   `χ : G →* Γ(U, ⊤)ˣ` (giving the `Norm(𝔞)^k` / `Norm(α)^k` normalization).
4. `SheafLinearization.lineBundleClass_invariant`: any invertible sheaf carrying a
   `SheafLinearization` whose `β g` are isomorphisms has `G`-invariant `LineBundleClass`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open Lib.HilbertModularForms.Silliman.ConstTerm
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section LinearizationTransport

/-- Transport a `G`-linearization `SheafLinearization σU ℳ` along any sheaf isomorphism `e : ℳ ≅ 𝒩`. -/
def SheafLinearization.ofIso {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ 𝒩 : U.Modules} (L : SheafLinearization σU ℳ) (e : ℳ ≅ 𝒩) :
    SheafLinearization σU 𝒩 where
  β g := (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map e.inv ≫ L.β g ≫ e.hom
  hβ_one := by
    rw [L.hβ_one]
    have h1 := (Scheme.Modules.pullbackCongr (aut_inv_one_hom σU)).hom.naturality e.inv
    have h2 := (Scheme.Modules.pullbackId U).hom.naturality e.inv
    dsimp only [Functor.id_obj, Functor.id_map] at h2
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback (σU (1 : G)⁻¹).asIso.hom).map e.inv), h1,
      Category.assoc, ← Category.assoc _ ((Scheme.Modules.pullbackId U).hom.app ℳ),
      h2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  hβ_mul g₁ g₂ := by
    rw [L.hβ_mul g₁ g₂]
    have h1 := (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g₁ g₂)).hom.naturality e.inv
    have h2 :=
      (Scheme.Modules.pullbackComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).inv.naturality e.inv
    dsimp only [Functor.comp_obj, Functor.comp_map] at h2
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback (σU (g₁ * g₂)⁻¹).asIso.hom).map e.inv), h1,
      Category.assoc, ← Category.assoc ((Scheme.Modules.pullback _).map e.inv), h2, Category.assoc]
    congr 2
    simp only [Functor.map_comp, Category.assoc]
    congr 2
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma pullbackComp_hom_congr_right {A B C : Scheme.{0}} (a : A ⟶ B) {b₁ b₂ : B ⟶ C}
    (hb : b₁ = b₂) (N : C.Modules) :
    (Scheme.Modules.pullbackComp a b₁).hom.app N ≫
        (Scheme.Modules.pullbackCongr (congrArg (a ≫ ·) hb)).hom.app N =
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr hb).hom.app N) ≫
        (Scheme.Modules.pullbackComp a b₂).hom.app N := by
  subst hb; simp [Scheme.Modules.pullbackCongr]

private lemma pullbackComp_hom_congr_left {A B C : Scheme.{0}} {a₁ a₂ : A ⟶ B} (ha : a₁ = a₂)
    (b : B ⟶ C) (N : C.Modules) :
    (Scheme.Modules.pullbackComp a₁ b).hom.app N ≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ b) ha)).hom.app N =
      (Scheme.Modules.pullbackCongr ha).hom.app ((Scheme.Modules.pullback b).obj N) ≫
        (Scheme.Modules.pullbackComp a₂ b).hom.app N := by
  subst ha; simp [Scheme.Modules.pullbackCongr]

private lemma pullback_lin_one_coh {U V : Scheme.{0}} (f : U ⟶ V) (ℳ : V.Modules)
    {p1 : U ⟶ U} {q1 : V ⟶ V} (hp1 : p1 = 𝟙 U) (hq1 : q1 = 𝟙 V) (hf1 : p1 ≫ f = f ≫ q1) :
    (Scheme.Modules.pullbackComp p1 f).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr hf1).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp f q1).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr hq1).hom.app ℳ) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId V).hom.app ℳ) =
      (Scheme.Modules.pullbackCongr hp1).hom.app ((Scheme.Modules.pullback f).obj ℳ) ≫
        (Scheme.Modules.pullbackId U).hom.app ((Scheme.Modules.pullback f).obj ℳ) := by
  subst hp1; subst hq1
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Category.id_comp ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId V).hom.app ℳ)),
    Scheme.Modules.pseudofunctor_left_unitality_app f ℳ, eqToHom_app, eqToHom_trans]
  apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 U) f).inv.app ℳ)).mp
  rw [Iso.inv_hom_id_app_assoc, Scheme.Modules.pseudofunctor_right_unitality_app f ℳ]

private lemma pullback_lin_mul_coh {U V : Scheme.{0}} (f : U ⟶ V) (ℳ : V.Modules)
    {u₁ u₂ u₁₂ : U ⟶ U} {v₁ v₂ v₁₂ : V ⟶ V} (hu : u₁₂ = u₁ ≫ u₂) (hv : v₁₂ = v₁ ≫ v₂)
    (hf1 : u₁ ≫ f = f ≫ v₁) (hf2 : u₂ ≫ f = f ≫ v₂) (hf12 : u₁₂ ≫ f = f ≫ v₁₂)
    (β₁ : (Scheme.Modules.pullback v₁).obj ℳ ⟶ ℳ) (β₂ : (Scheme.Modules.pullback v₂).obj ℳ ⟶ ℳ) :
    (Scheme.Modules.pullbackComp u₁₂ f).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr hf12).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp f v₁₂).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackCongr hv).hom.app ℳ ≫
            (Scheme.Modules.pullbackComp v₁ v₂).inv.app ℳ ≫
            (Scheme.Modules.pullback v₁).map β₂ ≫ β₁) =
      (Scheme.Modules.pullbackCongr hu).hom.app ((Scheme.Modules.pullback f).obj ℳ) ≫
        (Scheme.Modules.pullbackComp u₁ u₂).inv.app ((Scheme.Modules.pullback f).obj ℳ) ≫
        (Scheme.Modules.pullback u₁).map
          ((Scheme.Modules.pullbackComp u₂ f).hom.app ℳ ≫
            (Scheme.Modules.pullbackCongr hf2).hom.app ℳ ≫
            (Scheme.Modules.pullbackComp f v₂).inv.app ℳ ≫
            (Scheme.Modules.pullback f).map β₂) ≫
        (Scheme.Modules.pullbackComp u₁ f).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr hf1).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp f v₁).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map β₁ := by
  subst hu; subst hv
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl, eqToHom_app, Functor.map_comp,
    NatTrans.id_app, Category.id_comp, Category.assoc]
  have hnat1 := (Scheme.Modules.pullbackComp u₁ f).hom.naturality β₂
  have hnat2 := (Scheme.Modules.pullbackCongr hf1).hom.naturality β₂
  have hnat3 := (Scheme.Modules.pullbackComp f v₁).inv.naturality β₂
  dsimp only [Functor.comp_obj, Functor.comp_map, Scheme.Modules.pullbackCongr,
    eqToIso.hom] at hnat1 hnat2 hnat3
  simp only [eqToHom_app] at hnat2
  rw [reassoc_of% hnat1, reassoc_of% hnat2, reassoc_of% hnat3, ← Functor.map_comp]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback v₁).map β₂ ≫ β₁)) ?_
  simp only [Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc u₁ u₂ f ℳ]
  have h1 : (Scheme.Modules.pullbackComp u₁ (u₂ ≫ f)).inv.app ℳ ≫
      (Scheme.Modules.pullback u₁).map
        (eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ) hf2)) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ) (congrArg (u₁ ≫ ·) hf2)) ≫
        (Scheme.Modules.pullbackComp u₁ (f ≫ v₂)).inv.app ℳ := by
    have hc := pullbackComp_hom_congr_right u₁ hf2 ℳ
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app] at hc
    rw [← cancel_epi ((Scheme.Modules.pullbackComp u₁ (u₂ ≫ f)).hom.app ℳ),
      Iso.hom_inv_id_app_assoc, ← cancel_mono ((Scheme.Modules.pullbackComp u₁ (f ≫ v₂)).hom.app ℳ),
      Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hc.symm
  rw [reassoc_of% h1,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc u₁ f v₂ ℳ]
  simp only [Iso.inv_hom_id_app_assoc]
  have h2 : (Scheme.Modules.pullbackComp (u₁ ≫ f) v₂).inv.app ℳ ≫
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
        ((Scheme.Modules.pullback v₂).obj ℳ)) hf1) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ) (congrArg (· ≫ v₂) hf1)) ≫
        (Scheme.Modules.pullbackComp (f ≫ v₁) v₂).inv.app ℳ := by
    have hc := pullbackComp_hom_congr_left hf1 v₂ ℳ
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app] at hc
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (u₁ ≫ f) v₂).hom.app ℳ),
      Iso.hom_inv_id_app_assoc, ← cancel_mono ((Scheme.Modules.pullbackComp (f ≫ v₁) v₂).hom.app ℳ)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hc.symm
  rw [reassoc_of% h2]
  have h3 : (Scheme.Modules.pullbackComp (f ≫ v₁) v₂).inv.app ℳ ≫
      (Scheme.Modules.pullbackComp f v₁).inv.app ((Scheme.Modules.pullback v₂).obj ℳ) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ℳ) (Category.assoc f v₁ v₂)) ≫
        (Scheme.Modules.pullbackComp f (v₁ ≫ v₂)).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp v₁ v₂).inv.app ℳ) := by
    have hassoc := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
      f v₁ v₂ ℳ
    rw [hassoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [h3]
  simp only [eqToHom_trans_assoc]

/-- Pull back a `G`-linearization `SheafLinearization σV ℳ` along a `G`-equivariant morphism
`f : U ⟶ V` (`∀ g, (σU g).asIso.hom ≫ f = f ≫ (σV g).asIso.hom`). -/
def SheafLinearization.pullback {U V : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {σV : G →* Aut V} (f : U ⟶ V)
    (hf : ∀ g : G, (σU g).asIso.hom ≫ f = f ≫ (σV g).asIso.hom)
    {ℳ : V.Modules} (L : SheafLinearization σV ℳ) :
    SheafLinearization σU ((Scheme.Modules.pullback f).obj ℳ) where
  β g :=
    (Scheme.Modules.pullbackComp (σU g⁻¹).asIso.hom f).hom.app ℳ ≫
      (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app ℳ ≫
      (Scheme.Modules.pullbackComp f (σV g⁻¹).asIso.hom).inv.app ℳ ≫
      (Scheme.Modules.pullback f).map (L.β g)
  hβ_one := by
    rw [L.hβ_one, Functor.map_comp]
    exact pullback_lin_one_coh f ℳ (aut_inv_one_hom σU) (aut_inv_one_hom σV) (hf 1⁻¹)
  hβ_mul g₁ g₂ := by
    rw [L.hβ_mul g₁ g₂]
    exact pullback_lin_mul_coh f ℳ (aut_inv_mul_hom σU g₁ g₂) (aut_inv_mul_hom σV g₁ g₂)
      (hf g₁⁻¹) (hf g₂⁻¹) (hf (g₁ * g₂)⁻¹) (L.β g₁) (L.β g₂)

/-- Twist a `G`-linearization by a `G`-invariant character `χ : G →* Γ(U, ⊤)ˣ`
(satisfying `∀ g₁ g₂, (σU g₁⁻¹).asIso.hom.appTop (χ g₂) = χ g₂`, e.g. constant units from a base
ring `O`). -/
def SheafLinearization.twistChar {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (χ : G →* Γ(U, ⊤)ˣ)
    (hχ_inv : ∀ g₁ g₂ : G, (σU g₁⁻¹).asIso.hom.appTop (χ g₂ : Γ(U, ⊤)) = (χ g₂ : Γ(U, ⊤))) :
    SheafLinearization σU ℳ where
  β g := L.β g ≫ ℳ.globalSectionsSmul (χ g : Γ(U, ⊤))
  hβ_one := by
    rw [L.hβ_one, map_one, Units.val_one, Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
  hβ_mul g₁ g₂ := by
    rw [L.hβ_mul g₁ g₂, map_mul, Units.val_mul]
    simp only [Category.assoc, Functor.map_comp, Scheme.Modules.pullback_map_globalSectionsSmul,
      hχ_inv g₁ g₂]
    congr 3
    rw [← Category.assoc (((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).obj ℳ).globalSectionsSmul _),
      Scheme.Modules.globalSectionsSmul_naturality, Category.assoc,
      ← Scheme.Modules.globalSectionsSmul_mul]

/-- Any invertible sheaf carrying a `SheafLinearization` whose maps `β g` are isomorphisms has
`G`-invariant `LineBundleClass`. -/
theorem SheafLinearization.lineBundleClass_invariant {U : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {ω : InvertibleSheaf U} (L : SheafLinearization σU ω.obj)
    (hiso : ∀ g : G, IsIso (L.β g)) (g : G) :
    LineBundleClass.pullback (σU g⁻¹).asIso.hom (LineBundleClass.mk ω) = LineBundleClass.mk ω := by
  have := hiso g
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr
    ⟨eqToIso (InvertibleSheaf.pullback_obj_obj (σU g⁻¹).asIso.hom ω).symm ≪≫
      @asIso _ _ _ _ _ (hiso g)⟩

end LinearizationTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
