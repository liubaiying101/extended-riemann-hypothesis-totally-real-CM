module

public import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.Tactic.Lemma

/-!
# Explicit Hartogs Extension of Morphisms of Invertible Sheaves

On a normal locally Noetherian scheme `Y` and an open immersion `j : U ⟶ Y` whose complement has
codimension `≥ 2`:
1. `hartogsExtendHom`: the explicit extension `η₁ ≫ j_* e ≫ η₂⁻¹` of a morphism
   `e : L₁|_U ⟶ L₂|_U` of restricted invertible sheaves, with `restrict_hartogsExtendHom`
   (`(hartogsExtendHom e)|_U = e`) and `hartogsExtendHom_restrict` (uniqueness);
2. `hartogsExtendIso`: the induced isomorphism, and its `InvertibleSheaf.pullback` version
   `hartogsExtendPullbackIso` with `pullback_map_hartogsExtendPullbackIso_hom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

open Lib.HilbertModularForms.Geometry.Engine

universe u

variable {Y U : Scheme.{u}} [IsLocallyNoetherian Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
  (L₁ L₂ : InvertibleSheaf Y) (j : U ⟶ Y) [IsOpenImmersion j]

/-- The explicit Hartogs extension of a morphism of restricted invertible sheaves. -/
def hartogsExtendHom (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) (e : (restrictFunctor j).obj L₁.obj ⟶ (restrictFunctor j).obj L₂.obj) :
    L₁.obj ⟶ L₂.obj :=
  haveI := hartogs_isIso_restrictAdjunction_of_isInvertible L₂ j hcodim
  (restrictAdjunction j).unit.app L₁.obj ≫ (pushforward j).map e ≫
    inv ((restrictAdjunction j).unit.app L₂.obj)

lemma restrict_hartogsExtendHom (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x)
    (e : (restrictFunctor j).obj L₁.obj ⟶ (restrictFunctor j).obj L₂.obj) :
    (restrictFunctor j).map (hartogsExtendHom L₁ L₂ j hcodim e) = e := by
  have := hartogs_isIso_restrictAdjunction_of_isInvertible L₂ j hcodim
  let adj := restrictAdjunction j
  have htri₁ := adj.left_triangle_components L₁.obj
  have htri₂ := adj.left_triangle_components L₂.obj
  have hc₂ : adj.counit.app ((restrictFunctor j).obj L₂.obj) =
      inv ((restrictFunctor j).map (adj.unit.app L₂.obj)) := by
    rw [← cancel_epi ((restrictFunctor j).map (adj.unit.app L₂.obj)), IsIso.hom_inv_id]
    exact htri₂
  have hnat := adj.counit.naturality e
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  unfold hartogsExtendHom
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, ← hc₂]
  change _ ≫ (restrictFunctor j).map ((pushforward j).map e) ≫ _ = e
  rw [hnat, ← Category.assoc]
  change ((restrictFunctor j).map (adj.unit.app L₁.obj) ≫ adj.counit.app _) ≫ e = e
  rw [htri₁]
  exact Category.id_comp e

lemma hartogsExtendHom_restrict (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) (a : L₁.obj ⟶ L₂.obj) :
    hartogsExtendHom L₁ L₂ j hcodim ((restrictFunctor j).map a) = a := by
  have := hartogs_isIso_restrictAdjunction_of_isInvertible L₂ j hcodim
  have hnat := (restrictAdjunction j).unit.naturality a
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  unfold hartogsExtendHom
  rw [← Category.assoc, ← hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

lemma hartogs_hom_ext (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) {a b : L₁.obj ⟶ L₂.obj}
    (h : (restrictFunctor j).map a = (restrictFunctor j).map b) : a = b := by
  rw [← hartogsExtendHom_restrict L₁ L₂ j hcodim a, h, hartogsExtendHom_restrict]

/-- The explicit Hartogs extension of an isomorphism of restricted invertible sheaves. -/
def hartogsExtendIso (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) (e : (restrictFunctor j).obj L₁.obj ≅ (restrictFunctor j).obj L₂.obj) :
    L₁.obj ≅ L₂.obj where
  hom := hartogsExtendHom L₁ L₂ j hcodim e.hom
  inv := hartogsExtendHom L₂ L₁ j hcodim e.inv
  hom_inv_id := hartogs_hom_ext L₁ L₁ j hcodim (by
    rw [Functor.map_comp, restrict_hartogsExtendHom, restrict_hartogsExtendHom, e.hom_inv_id]
    exact ((restrictFunctor j).map_id _).symm)
  inv_hom_id := hartogs_hom_ext L₂ L₂ j hcodim (by
    rw [Functor.map_comp, restrict_hartogsExtendHom, restrict_hartogsExtendHom, e.inv_hom_id]
    exact ((restrictFunctor j).map_id _).symm)

/-- Hartogs extension of an isomorphism of pulled-back invertible sheaves. -/
def hartogsExtendPullbackIso (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x)
    (e : (InvertibleSheaf.pullback j).obj L₁ ≅ (InvertibleSheaf.pullback j).obj L₂) :
    L₁ ≅ L₂ :=
  ObjectProperty.isoMk _ (hartogsExtendIso L₁ L₂ j hcodim
    ((restrictFunctorIsoPullback j).app L₁.obj ≪≫
      (SheafOfModules.isInvertible U).ι.mapIso e ≪≫ ((restrictFunctorIsoPullback j).app L₂.obj).symm))

lemma pullback_map_hartogsExtendPullbackIso_hom (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x)
    (e : (InvertibleSheaf.pullback j).obj L₁ ≅ (InvertibleSheaf.pullback j).obj L₂) :
    (InvertibleSheaf.pullback j).map (hartogsExtendPullbackIso L₁ L₂ j hcodim e).hom = e.hom := by
  refine ObjectProperty.hom_ext _ ?_
  rw [InvertibleSheaf.pullback_map, ← NatIso.naturality_1 (restrictFunctorIsoPullback j)]
  have key : ∀ {A B A' B' : U.Modules} (a : A ≅ B) (M : B ≅ B') (b : A' ≅ B'),
      a.inv ≫ (a ≪≫ M ≪≫ b.symm).hom ≫ b.hom = M.hom := by
    intros; simp
  erw [restrict_hartogsExtendHom L₁ L₂ j hcodim, key, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
