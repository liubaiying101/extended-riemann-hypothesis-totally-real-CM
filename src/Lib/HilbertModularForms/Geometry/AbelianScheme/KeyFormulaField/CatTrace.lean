module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Categorical Trace in Symmetric Monoidal Categories

Defines `catTraceOf` for any right-dualizable object `X` (`ExactPairing X Y`) in a symmetric
monoidal category, proving cyclicity (`catTraceOf_comp_comm`), independence of right dual
(`catTraceOf_eq`), unit trace (`catTraceOf_id_unit`), and preservation under braided strong
monoidal functors (`catTraceOf_map`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- Categorical trace of an endomorphism `φ : X ⟶ X` using a chosen right dual `Y`
(`ExactPairing X Y`): `𝟙_ ⟶ X ⊗ Y ⟶ X ⊗ Y ⟶ Y ⊗ X ⟶ 𝟙_`. -/
def catTraceOf {X Y : C} [ExactPairing X Y] (φ : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Y ≫ (φ ▷ Y) ≫ (β_ X Y).hom ≫ ε_ X Y

/-- **Cyclicity of categorical trace** (also gives independence of chosen right dual when `f = 𝟙`). -/
lemma catTraceOf_comp_comm {A B A' B' : C} [ExactPairing A A'] [ExactPairing B B']
    (f : A ⟶ B) (g : B ⟶ A) :
    catTraceOf (Y := A') (f ≫ g) = catTraceOf (Y := B') (g ≫ f) := by
  let _ : HasRightDual A := ⟨A'⟩
  let _ : HasRightDual B := ⟨B'⟩
  let fm : B' ⟶ A' := rightAdjointMate f
  dsimp only [catTraceOf]
  have hcoev : η_ A A' ≫ f ▷ A' = η_ B B' ≫ B ◁ fm := (coevaluation_comp_rightAdjointMate f).symm
  have hev : fm ▷ A ≫ ε_ A A' = B' ◁ f ≫ ε_ B B' := rightAdjointMate_comp_evaluation f
  calc η_ A A' ≫ (f ≫ g) ▷ A' ≫ (β_ A A').hom ≫ ε_ A A'
      = (η_ A A' ≫ f ▷ A') ≫ g ▷ A' ≫ (β_ A A').hom ≫ ε_ A A' := by
        rw [comp_whiskerRight, Category.assoc, Category.assoc]
    _ = η_ B B' ≫ (B ◁ fm ≫ g ▷ A') ≫ (β_ A A').hom ≫ ε_ A A' := by
        rw [hcoev, Category.assoc, Category.assoc]
    _ = η_ B B' ≫ g ▷ B' ≫ (A ◁ fm ≫ (β_ A A').hom) ≫ ε_ A A' := by
        rw [whisker_exchange g fm, Category.assoc, Category.assoc]
    _ = η_ B B' ≫ g ▷ B' ≫ (β_ A B').hom ≫ (fm ▷ A ≫ ε_ A A') := by
        rw [braiding_naturality_right A fm, Category.assoc]
    _ = η_ B B' ≫ g ▷ B' ≫ ((β_ A B').hom ≫ B' ◁ f) ≫ ε_ B B' := by
        rw [hev, Category.assoc]
    _ = η_ B B' ≫ (g ▷ B' ≫ f ▷ B') ≫ (β_ B B').hom ≫ ε_ B B' := by
        rw [← braiding_naturality_left f B', Category.assoc, Category.assoc]
    _ = η_ B B' ≫ (g ≫ f) ▷ B' ≫ (β_ B B').hom ≫ ε_ B B' := by
        rw [← comp_whiskerRight]

lemma catTraceOf_eq {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) (φ : X ⟶ X) :
    @catTraceOf _ _ _ _ X Y₁ p₁ φ = @catTraceOf _ _ _ _ X Y₂ p₂ φ := by
  have h := @catTraceOf_comp_comm C _ _ _ X X Y₁ Y₂ p₁ p₂ (𝟙 X) φ
  simpa using h

lemma catTraceOf_id_unit :
    @catTraceOf C _ _ _ (𝟙_ C) (𝟙_ C) inferInstance (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  dsimp only [catTraceOf]
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom =
    𝟙 (𝟙_ C)
  rw [id_whiskerRight, Category.id_comp, braiding_rightUnitor]
  monoidal

/-- Braided strong monoidal functors preserve categorical trace (up to the unit isomorphism). -/
lemma catTraceOf_map {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided]
    {X Y : C} [ExactPairing X Y] {Y' : D} [ExactPairing (F.obj X) Y'] (φ : X ⟶ X) :
    @catTraceOf D _ _ _ (F.obj X) Y' _ (F.map φ) =
      Functor.LaxMonoidal.ε F ≫ F.map (@catTraceOf C _ _ _ X Y _ φ) ≫ Functor.OplaxMonoidal.η F := by
  let pF : ExactPairing (F.obj X) (F.obj Y) := F.mapExactPairing X Y
  trans @catTraceOf D _ _ _ (F.obj X) (F.obj Y) pF (F.map φ)
  · exact @catTraceOf_eq D _ _ _ (F.obj X) Y' (F.obj Y) _ pF (F.map φ)
  dsimp only [catTraceOf]
  rw [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation]
  simp only [Functor.map_comp, Category.assoc]
  congr 1; congr 1
  rw [Functor.OplaxMonoidal.δ_natural_left_assoc F φ Y]
  have hbraid : Functor.OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom =
      F.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ F Y X := by
    have h1 := Functor.Braided.braided (F := F) X Y
    have h2 := congrArg (fun k ↦ Functor.OplaxMonoidal.δ F X Y ≫ k ≫ Functor.OplaxMonoidal.δ F Y X) h1
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h2
    exact h2.symm
  rw [← Category.assoc (Functor.OplaxMonoidal.δ F X Y), hbraid, Category.assoc,
    ← Category.assoc (Functor.OplaxMonoidal.δ F Y X), Functor.Monoidal.δ_μ, Category.id_comp]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
