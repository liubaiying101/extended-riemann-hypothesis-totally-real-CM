module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.Lemma

/-!
# Sections of Pullbacks Along Affine Charts

Generic section-level lemmas used for the local model of `globalHodgeLine` on affine opens:

1. `bijective_pullbackSectionsLE_of_isOpenImmersion`: for an open immersion `j : Z ⟶ Y` with image
   `U`, pulling sections over `U` back to global sections of `j^* P` is bijective.
2. `fromSpec_appLE_top`: for an affine open `U`, the map `Γ(X, U) ⟶ Γ(Spec Γ(X, U), ⊤)` induced by
   `fromSpec` is `(ΓSpecIso _).inv`.
3. `pullbackSections_restrict_of_cocycle`: a cocycle identity between morphisms out of pullbacks
   along `p`, `p' = ρ ≫ p` translates to compatibility with restriction on sections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open Opposite TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- For an open immersion `j : Z ⟶ Y` with image `U`, pulling back sections over `U` to global
sections of `j^* P` is bijective. -/
theorem bijective_pullbackSectionsLE_of_isOpenImmersion {Y Z : Scheme.{u}} (j : Z ⟶ Y)
    [IsOpenImmersion j] (P : Y.Modules) (U : Y.Opens) (hU : j ''ᵁ ⊤ = U)
    (hle : (⊤ : Z.Opens) ≤ j ⁻¹ᵁ U) :
    Function.Bijective (j.pullbackSectionsLE P U ⊤ hle) := by
  subst hU
  have h := P.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv j ⊤
  have hfun : (j.pullbackSectionsLE P (j ''ᵁ ⊤) ⊤ hle : Γ(P, j ''ᵁ ⊤) → _) =
      ((restrictFunctorIsoPullback j).hom.app P).app ⊤ ∘ (P.restrictAppIso j ⊤).inv :=
    funext fun s ↦ (h s).symm
  rw [hfun]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

/-- For an affine open `U ⊆ X`, the map on sections `Γ(X, U) ⟶ Γ(Spec Γ(X, U), ⊤)` induced by
`fromSpec` is the inverse of `ΓSpecIso`. -/
lemma fromSpec_appLE_top {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (hle : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ hle = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  have hid : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE hle).op =
      𝟙 (op (⊤ : (Spec Γ(X, U)).Opens)) := by
    rw [← op_comp]; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp, hid,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Cocycle to restriction on sections.** Let `ρ ≫ p = p'`, and let `ε : p^* M ⟶ N`,
`ε' : p'^* M ⟶ N'`, `κ : ρ^* N ⟶ N'` satisfy the cocycle identity
`ρ^* ε ≫ κ = (ρ^* p^* M ≅ p'^* M) ≫ ε'`. Then the maps `Γ(M, U) → Γ(N, ⊤)` and
`Γ(M, V) → Γ(N', ⊤)` given by pullback of sections followed by `ε`, `ε'` intertwine restriction
`U → V` with pullback of sections along `ρ` followed by `κ`. -/
theorem pullbackSections_restrict_of_cocycle {X Y Y' : Scheme.{u}} (M : X.Modules)
    (p : Y ⟶ X) (p' : Y' ⟶ X) (ρ : Y' ⟶ Y) (hρ : ρ ≫ p = p')
    {N : Y.Modules} {N' : Y'.Modules} (ε : (pullback p).obj M ⟶ N)
    (ε' : (pullback p').obj M ⟶ N') (κ : (pullback ρ).obj N ⟶ N')
    (hc : (pullback ρ).map ε ≫ κ =
      (pullbackComp ρ p).hom.app M ≫ (pullbackCongr hρ).hom.app M ≫ ε')
    {U V : X.Opens} (i : V ⟶ U) (hU : (⊤ : Y.Opens) ≤ p ⁻¹ᵁ U)
    (hV : (⊤ : Y'.Opens) ≤ p' ⁻¹ᵁ V) (s : Γ(M, U)) :
    ε'.app ⊤ (p'.pullbackSectionsLE M V ⊤ hV (M.presheaf.map i.op s)) =
      κ.app ⊤ (ρ.pullbackSections N ⊤ (ε.app ⊤ (p.pullbackSectionsLE M U ⊤ hU s))) := by
  have hV' : (⊤ : Y'.Opens) ≤ p' ⁻¹ᵁ U := fun x _ ↦ i.le (hV (Set.mem_univ x))
  have hW : (⊤ : Y'.Opens) ≤ (ρ ≫ p) ⁻¹ᵁ U := by rw [hρ]; exact hV'
  rw [p'.pullbackSectionsLE_map M U ⊤ hV' i hV s]
  have e1 := Scheme.Hom.pullbackSectionsLE_comp_hom p M U ρ ⊤ hU (W := ⊤) ρ.preimage_top.ge s
  rw [Scheme.Hom.pullbackSectionsLE_top] at e1
  have e2 := Scheme.Hom.pullbackSectionsLE_congr (ρ ≫ p) M U ⊤ hW hρ s
  have e3 : ((pullbackCongr hρ).hom.app M).app ⊤ (((pullbackComp ρ p).hom.app M).app ⊤
      (ρ.pullbackSections ((pullback p).obj M) ⊤ (p.pullbackSectionsLE M U ⊤ hU s))) =
      p'.pullbackSectionsLE M U ⊤ hV' s :=
    (congrArg (((pullbackCongr hρ).hom.app M).app ⊤) e1).trans e2
  have h1 := Scheme.Hom.pullbackSections_naturality ρ ((pullback p).obj M) ⊤ ε
    (p.pullbackSectionsLE M U ⊤ hU s)
  calc ε'.app ⊤ (p'.pullbackSectionsLE M U ⊤ hV' s)
      = ((pullbackComp ρ p).hom.app M ≫ (pullbackCongr hρ).hom.app M ≫ ε').app ⊤
          (ρ.pullbackSections ((pullback p).obj M) ⊤ (p.pullbackSectionsLE M U ⊤ hU s)) :=
        (congrArg (ε'.app ⊤) e3).symm
    _ = ((pullback ρ).map ε ≫ κ).app ⊤
          (ρ.pullbackSections ((pullback p).obj M) ⊤ (p.pullbackSectionsLE M U ⊤ hU s)) :=
        (congrArg (fun φ : (pullback ρ).obj ((pullback p).obj M) ⟶ N' ↦ φ.app ⊤
          (ρ.pullbackSections ((pullback p).obj M) ⊤ (p.pullbackSectionsLE M U ⊤ hU s)))
          hc).symm
    _ = κ.app ⊤ (ρ.pullbackSections N ⊤ (ε.app ⊤ (p.pullbackSectionsLE M U ⊤ hU s))) :=
        congrArg (κ.app ⊤) h1

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
