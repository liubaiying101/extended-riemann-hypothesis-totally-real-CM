module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
public import TauCeti.AlgebraicGeometry.Normalization.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Functorial Deck Action and Pure-Deck `SheafLinearization` on `Y_norm U c L`

1. `algEquivHomOfMulSemiringAction` & `deckAut Z L ρ : G →* Aut (normScheme Z L)`:
   lifts any group `G` acting on `L` by `K(Z)`-algebra automorphisms functorially to scheme
   automorphisms of `normScheme Z L` over `Z`, matching `HodgeSheafO.lean` variance.
2. `pureDeckLinearization`: canonical pure-deck `SheafLinearization` on `(pullback f).obj 𝒩`
   for any `G`-invariant `f : X ⟶ B` via `pullbackComp` + `pullbackCongr` + pseudofunctor
   coherence (`pseudofunctor_right_unitality` + `pseudofunctor_associativity`).
3. Specialization to `Y_norm U c L`: `deckAut_Y_norm`, `deckAut_Y_norm_comp_π_norm`,
   `deckAut_Y_norm_over`, `isInvariant_U_norm`, `linω_norm`, `linω_norm_aug`, and
   `linℒ_even_norm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme

section GenericDeckAction

/-- Builds a group homomorphism `G →* (L ≃ₐ[K] L)` from a `MulSemiringAction G L` fixing `K`. -/
def algEquivHomOfMulSemiringAction {K L G : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [Group G] [MulSemiringAction G L]
    (hfix : ∀ (g : G) (k : K), g • algebraMap K L k = algebraMap K L k) :
    G →* (L ≃ₐ[K] L) where
  toFun g :=
    { MulSemiringAction.toRingEquiv G L g with
      commutes' := fun k ↦ hfix g k }
  map_one' := AlgEquiv.ext fun x ↦ one_smul G x
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ mul_smul g₁ g₂ x

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
  (L : Type) [Field L] [Algebra Z.functionField L]
  {G : Type} [Group G] (ρ : G →* (L ≃ₐ[Z.functionField] L))

theorem specMap_symm_comp_normSrc (g : G) :
    Spec.map (CommRingCat.ofHom (ρ g).symm.toRingHom) ≫ normSrc Z L = normSrc Z L := by
  dsimp only [normSrc]
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext z
  exact (ρ g).symm.commutes z

/-- Underlying deck endomorphism of `normScheme Z L` induced by `ρ g : L ≃ₐ[K(Z)] L`
(contravariant via `(ρ g).symm` so `deckAut : G →* Aut (normScheme Z L)` is a group hom). -/
def deckAutHom (g : G) : normScheme Z L ⟶ normScheme Z L :=
  (normSrc Z L).normalizationMap (normSrc Z L)
    (Spec.map (CommRingCat.ofHom (ρ g).symm.toRingHom))
    (specMap_symm_comp_normSrc Z L ρ g)

theorem deckAutHom_comp_normToBase (g : G) :
    deckAutHom Z L ρ g ≫ normToBase Z L = normToBase Z L :=
  (normSrc Z L).normalizationMap_fromNormalization (normSrc Z L) _ _

theorem deckAutHom_one : deckAutHom Z L ρ 1 = 𝟙 (normScheme Z L) := by
  have h1 : Spec.map (CommRingCat.ofHom (ρ 1).symm.toRingHom) = 𝟙 (Spec (.of L)) := by
    have hr : CommRingCat.ofHom (ρ 1).symm.toRingHom = 𝟙 (CommRingCat.of L) := by
      apply CommRingCat.hom_ext; ext x
      change (ρ 1).symm x = x
      rw [map_one]; rfl
    rw [hr, Spec.map_id]
  refine Scheme.Hom.normalization.hom_ext (normSrc Z L) _ _ (normToBase Z L) ?_
    (deckAutHom_comp_normToBase Z L ρ 1) (Category.id_comp _)
  rw [deckAutHom, Scheme.Hom.toNormalization_normalizationMap, h1, Category.id_comp,
    Category.comp_id]

theorem deckAutHom_mul (g₁ g₂ : G) :
    deckAutHom Z L ρ (g₁ * g₂) = deckAutHom Z L ρ g₂ ≫ deckAutHom Z L ρ g₁ := by
  have hcomp : Spec.map (CommRingCat.ofHom (ρ (g₁ * g₂)).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (ρ g₂).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (ρ g₁).symm.toRingHom) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext; ext x
    change (ρ (g₁ * g₂)).symm x = (ρ g₂).symm ((ρ g₁).symm x)
    rw [map_mul]; rfl
  refine Scheme.Hom.normalization.hom_ext (normSrc Z L) _ _ (normToBase Z L) ?_
    (deckAutHom_comp_normToBase Z L ρ (g₁ * g₂))
    (by rw [Category.assoc, deckAutHom_comp_normToBase, deckAutHom_comp_normToBase])
  rw [deckAutHom, Scheme.Hom.toNormalization_normalizationMap, ← Category.assoc,
    deckAutHom, Scheme.Hom.toNormalization_normalizationMap, Category.assoc,
    deckAutHom, Scheme.Hom.toNormalization_normalizationMap, ← Category.assoc, hcomp]

/-- Functorial deck automorphism group homomorphism `G →* Aut (normScheme Z L)` over `Z`,
matching `S7HodgeSheafO.lean` variance:
`(deckAut Z L ρ (g₁ * g₂)).asIso = (deckAut Z L ρ g₂).asIso ≪≫ (deckAut Z L ρ g₁).asIso`. -/
def deckAut : G →* Aut (normScheme Z L) where
  toFun g :=
    ⟨{ hom := deckAutHom Z L ρ g
       inv := deckAutHom Z L ρ g⁻¹
       hom_inv_id := by rw [← deckAutHom_mul, inv_mul_cancel, deckAutHom_one]
       inv_hom_id := by rw [← deckAutHom_mul, mul_inv_cancel, deckAutHom_one] }⟩
  map_one' := Aut.ext <| Iso.ext <| deckAutHom_one Z L ρ
  map_mul' g₁ g₂ := Aut.ext <| Iso.ext <| deckAutHom_mul Z L ρ g₁ g₂

theorem deckAut_comp_normToBase (g : G) :
    (deckAut Z L ρ g).asIso.hom ≫ normToBase Z L = normToBase Z L :=
  deckAutHom_comp_normToBase Z L ρ g

theorem deckAut_one_asIso : (deckAut Z L ρ 1).asIso = Iso.refl (normScheme Z L) := by
  rw [map_one]; rfl

theorem deckAut_mul_asIso (g₁ g₂ : G) :
    (deckAut Z L ρ (g₁ * g₂)).asIso = (deckAut Z L ρ g₂).asIso ≪≫ (deckAut Z L ρ g₁).asIso := by
  rw [map_mul]; rfl

end GenericDeckAction

section PureDeckLinearization

private lemma pullbackCongr_trans_hom_app {X Y : Scheme.{0}} {f g h : X ⟶ Y}
    (h₁ : f = g) (h₂ : g = h) (𝒩 : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).hom.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr h₂).hom.app 𝒩 =
      (Scheme.Modules.pullbackCongr (h₁.trans h₂)).hom.app 𝒩 := by
  subst h₁; subst h₂; exact Category.id_comp _

private lemma pullback_map_pullbackCongr_comp_pullbackComp {X Y Z : Scheme.{0}}
    (t : X ⟶ Y) {f g : Y ⟶ Z} (h : f = g) (𝒩 : Z.Modules) :
    (Scheme.Modules.pullback t).map ((Scheme.Modules.pullbackCongr h).hom.app 𝒩) ≫
        (Scheme.Modules.pullbackComp t g).hom.app 𝒩 =
      (Scheme.Modules.pullbackComp t f).hom.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr (congrArg (t ≫ ·) h)).hom.app 𝒩 := by
  subst h
  have h1 : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app 𝒩 = 𝟙 _ := rfl
  have h2 : (Scheme.Modules.pullbackCongr (rfl : t ≫ f = t ≫ f)).hom.app 𝒩 = 𝟙 _ := rfl
  rw [h1, h2, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

theorem pureDeck_one {X B : Scheme.{0}} {t : X ⟶ X} (ht : t = 𝟙 X)
    (f : X ⟶ B) (htf : t ≫ f = f) (𝒩 : B.Modules) :
    (Scheme.Modules.pullbackComp t f).hom.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr htf).hom.app 𝒩 =
      (Scheme.Modules.pullbackCongr ht).hom.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
        (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj 𝒩) := by
  subst ht
  have h1 : (Scheme.Modules.pullbackCongr (rfl : 𝟙 X = 𝟙 X)).hom.app
      ((Scheme.Modules.pullback f).obj 𝒩) = 𝟙 _ := rfl
  rw [h1, Category.id_comp ((Scheme.Modules.pullbackId X).hom.app _)]
  have hru := congrArg (fun α ↦ α.app 𝒩) (Scheme.Modules.pseudofunctor_right_unitality f)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at hru
  have heq : (eqToHom (by simp) :
      Scheme.Modules.pullback (𝟙 X ≫ f) ⟶ Scheme.Modules.pullback f).app 𝒩 =
      (Scheme.Modules.pullbackCongr htf).hom.app 𝒩 := by
    congr 1
  rw [heq] at hru
  rw [← hru, Iso.hom_inv_id_app_assoc]
  exact Category.comp_id _

theorem pureDeck_mul {X B : Scheme.{0}} {t₁ t₂ t₁₂ : X ⟶ X} (hmul : t₁₂ = t₁ ≫ t₂)
    (f : X ⟶ B) (hf₁ : t₁ ≫ f = f) (hf₂ : t₂ ≫ f = f) (hf₁₂ : t₁₂ ≫ f = f) (𝒩 : B.Modules) :
    (Scheme.Modules.pullbackComp t₁₂ f).hom.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr hf₁₂).hom.app 𝒩 =
      (Scheme.Modules.pullbackCongr hmul).hom.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
        (Scheme.Modules.pullbackComp t₁ t₂).inv.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
        (Scheme.Modules.pullback t₁).map
          ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩 ≫
            (Scheme.Modules.pullbackCongr hf₂).hom.app 𝒩) ≫
        (Scheme.Modules.pullbackComp t₁ f).hom.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr hf₁).hom.app 𝒩 := by
  subst hmul
  have h1 : (Scheme.Modules.pullbackCongr (rfl : t₁ ≫ t₂ = t₁ ≫ t₂)).hom.app
      ((Scheme.Modules.pullback f).obj 𝒩) = 𝟙 _ := rfl
  rw [h1, Category.id_comp ((Scheme.Modules.pullbackComp t₁ t₂).inv.app _ ≫ _),
    CategoryTheory.Functor.map_comp,
    Category.assoc ((Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩)),
    ← Category.assoc ((Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackCongr hf₂).hom.app 𝒩)),
    pullback_map_pullbackCongr_comp_pullbackComp t₁ hf₂ 𝒩,
    Category.assoc ((Scheme.Modules.pullbackComp t₁ (t₂ ≫ f)).hom.app 𝒩),
    pullbackCongr_trans_hom_app _ hf₁ 𝒩]
  have hass := congrArg (fun α ↦ α.app 𝒩) (Scheme.Modules.pseudofunctor_associativity t₁ t₂ f)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at hass
  have hass' : (Scheme.Modules.pullbackComp t₁ t₂).inv.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
      (Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩) ≫
      (Scheme.Modules.pullbackComp t₁ (t₂ ≫ f)).hom.app 𝒩 =
      (Scheme.Modules.pullbackComp (t₁ ≫ t₂) f).hom.app 𝒩 ≫
        (Scheme.Modules.pullbackCongr (Category.assoc t₁ t₂ f)).hom.app 𝒩 := by
    have hstep := congrArg
      (fun m ↦ (Scheme.Modules.pullbackComp t₁ t₂).inv.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
        (Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩) ≫
        (Scheme.Modules.pullbackComp t₁ (t₂ ≫ f)).hom.app 𝒩 ≫ m) hass
    rw [Iso.hom_inv_id_app_assoc] at hstep
    have hcancel : (Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩) ≫
        (Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).inv.app 𝒩) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hcancel, Iso.inv_hom_id_app_assoc] at hstep
    have heq : (eqToHom (by simp) :
        Scheme.Modules.pullback (t₁ ≫ t₂ ≫ f) ⟶ Scheme.Modules.pullback ((t₁ ≫ t₂) ≫ f)).app 𝒩 =
        (Scheme.Modules.pullbackCongr (Category.assoc t₁ t₂ f).symm).hom.app 𝒩 := by
      congr 1
    rw [heq] at hstep
    have hstep2 := congrArg (· ≫ (Scheme.Modules.pullbackCongr (Category.assoc t₁ t₂ f)).hom.app 𝒩)
      hstep.symm
    simp only [Category.assoc] at hstep2
    rw [pullbackCongr_trans_hom_app (Category.assoc t₁ t₂ f).symm (Category.assoc t₁ t₂ f) 𝒩] at hstep2
    have hid : (Scheme.Modules.pullbackCongr
        ((Category.assoc t₁ t₂ f).symm.trans (Category.assoc t₁ t₂ f))).hom.app 𝒩 = 𝟙 _ := rfl
    rw [hid, Category.comp_id] at hstep2
    exact hstep2
  have hrhs : (Scheme.Modules.pullbackComp t₁ t₂).inv.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
      (Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩) ≫
      (Scheme.Modules.pullbackComp t₁ (t₂ ≫ f)).hom.app 𝒩 ≫
      (Scheme.Modules.pullbackCongr ((congrArg (t₁ ≫ ·) hf₂).trans hf₁)).hom.app 𝒩 =
      ((Scheme.Modules.pullbackComp t₁ t₂).inv.app ((Scheme.Modules.pullback f).obj 𝒩) ≫
        (Scheme.Modules.pullback t₁).map ((Scheme.Modules.pullbackComp t₂ f).hom.app 𝒩) ≫
        (Scheme.Modules.pullbackComp t₁ (t₂ ≫ f)).hom.app 𝒩) ≫
      (Scheme.Modules.pullbackCongr ((congrArg (t₁ ≫ ·) hf₂).trans hf₁)).hom.app 𝒩 := by
    simp only [Category.assoc]
  rw [hrhs, hass', Category.assoc ((Scheme.Modules.pullbackComp (t₁ ≫ t₂) f).hom.app 𝒩),
    pullbackCongr_trans_hom_app]

/-- **Pure-deck `SheafLinearization`:** for ANY `G`-action `σX : G →* Aut X`, ANY `G`-invariant
morphism `f : X ⟶ B` (`∀ g, (σX g).asIso.hom ≫ f = f`), and ANY sheaf of modules `𝒩 : B.Modules`,
produces the canonical `G`-linearization on `(Scheme.Modules.pullback f).obj 𝒩` strictly fixing
the pullback via `pullbackComp` + `pullbackCongr`. -/
def pureDeckLinearization {X B : Scheme.{0}} {G : Type} [Group G] (σX : G →* Aut X)
    (f : X ⟶ B) (hf : ∀ g : G, (σX g).asIso.hom ≫ f = f) (𝒩 : B.Modules) :
    SheafLinearization σX ((Scheme.Modules.pullback f).obj 𝒩) where
  β g := (Scheme.Modules.pullbackComp (σX g⁻¹).asIso.hom f).hom.app 𝒩 ≫
    (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app 𝒩
  hβ_one := pureDeck_one (aut_inv_one_hom σX) f (hf 1⁻¹) 𝒩
  hβ_mul g₁ g₂ := pureDeck_mul (aut_inv_mul_hom σX g₁ g₂) f (hf g₁⁻¹) (hf g₂⁻¹)
    (hf (g₁ * g₂)⁻¹) 𝒩

end PureDeckLinearization

section YNormDeckAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Functorial deck action `G →* Aut (Y_norm U c L)` over `Y_tame_unr U c` and `Spec U.S.OUnr`. -/
def deckAut_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    G →* Aut (Y_norm U c L) :=
  deckAut (Y_tame_unr U c) L ρ

theorem deckAut_Y_norm_comp_π_norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) (g : G) :
    (deckAut_Y_norm U c L ρ g).asIso.hom ≫ π_norm U c L = π_norm U c L :=
  deckAut_comp_normToBase (Y_tame_unr U c) L ρ g

theorem deckAut_Y_norm_over (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) (g : G) :
    (deckAut_Y_norm U c L ρ g).asIso.hom ≫ sY_norm U c L = sY_norm U c L := by
  rw [sY_norm, ← Category.assoc, deckAut_Y_norm_comp_π_norm]

/-- `U_norm U c L` is strictly invariant under `deckAut_Y_norm U c L ρ`. -/
theorem isInvariant_U_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    (U_norm U c L).IsInvariant (deckAut_Y_norm U c L ρ) :=
  Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
    change (deckAut_Y_norm U c L ρ g).asIso.hom ⁻¹ᵁ (π_norm U c L ⁻¹ᵁ U_tame_unr U c) =
      π_norm U c L ⁻¹ᵁ U_tame_unr U c
    rw [← Scheme.Hom.comp_preimage, deckAut_Y_norm_comp_π_norm]

theorem restrictDeckAut_U_norm_comp_toTame (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) (g : G) :
    (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ) g).asIso.hom ≫
        U_norm_to_tame U c L =
      U_norm_to_tame U c L := by
  rw [← cancel_mono (U_tame_unr U c).ι, Category.assoc, U_norm_to_tame, Scheme.Hom.resLE_comp_ι,
    restrictAction_hom_ι_assoc, deckAut_Y_norm_comp_π_norm]

theorem restrictDeckAut_U_norm_comp_toUnramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) (g : G) :
    (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ) g).asIso.hom ≫
        U_norm_to_unramifiedCurve U c L =
      U_norm_to_unramifiedCurve U c L := by
  rw [U_norm_to_unramifiedCurve, ← Category.assoc, restrictDeckAut_U_norm_comp_toTame]

theorem restrictDeckAut_U_norm_comp_toAugOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) (g : G) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ) g).asIso.hom ≫
        U_norm_to_augOpen U c L =
      U_norm_to_augOpen U c L := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  rw [U_norm_to_augOpen, ← Category.assoc, restrictDeckAut_U_norm_comp_toTame]

/-- Pure-deck `SheafLinearization` on `ω_norm U c L` over `U_norm U c L`. -/
def linω_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    SheafLinearization (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ))
      (ω_norm U c L).obj :=
  pureDeckLinearization
    (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ))
    (U_norm_to_unramifiedCurve U c L)
    (restrictDeckAut_U_norm_comp_toUnramifiedCurve U c L ρ)
    (ω_tame_unr U c).obj

/-- Pure-deck `SheafLinearization` on `ω_norm_aug U c L` over `U_norm U c L`. -/
def linω_norm_aug (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    SheafLinearization (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ))
      (ω_norm_aug U c L).obj :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  pureDeckLinearization
    (restrictAction (deckAut_Y_norm U c L ρ) (isInvariant_U_norm U c L ρ))
    (U_norm_to_augOpen U c L)
    (restrictDeckAut_U_norm_comp_toAugOpen U c L ρ)
    (augMinCompactHodgeOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).obj

/-- Pure-deck `SheafLinearization` on `ℒ_even_norm U c L` over `Y_norm U c L`. -/
def linℒ_even_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    SheafLinearization (deckAut_Y_norm U c L ρ) (ℒ_even_norm U c L).obj :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  pureDeckLinearization (deckAut_Y_norm U c L ρ) (π_norm U c L)
    (deckAut_Y_norm_comp_π_norm U c L ρ)
    ((InvertibleSheaf.pullback (prY_tame_unr U c)).obj
      (rmMinCompactAugThetaLine (U.G.X c) (U.G.C_aug c))).obj

end YNormDeckAction

end Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
