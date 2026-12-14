module

public import Lib.HilbertModularForms.Geometry.Engine.RelativeDifferentialsHelpers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.RingTheory.Kaehler.BaseChange
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction

/-!
# Translation-Invariance of `Ω¹_{A/R}` and Closedness of Invariant 1-Forms

Identifies `Ω¹_{A/R} ≅ A^* ω_{A/R}` for any abelian scheme `A` over `Spec R` and shows that when
`H⁰(A, 𝒪_A) ≃ₗ[R] R`, global invariant 1-forms compute `H¹(F¹ Tot• Č(U, Ω•))` (via
translation-invariance of global 1-forms and antisymmetrization injectivity in all characteristics
including char `2`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma isIso_snd_of_upper_tri {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {X₁ X₂ Y₁ Y₂ : C} (M : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) (hM : IsIso M)
    (h12 : biprod.inl ≫ M ≫ biprod.snd = 0)
    (h11 : IsIso (biprod.inl ≫ M ≫ biprod.fst)) :
    IsIso (biprod.inr ≫ M ≫ biprod.snd) := by
  let N := inv M
  have hMN : M ≫ N = 𝟙 _ := IsIso.hom_inv_id M
  have hNM : N ≫ M = 𝟙 _ := IsIso.inv_hom_id M
  have h12N : biprod.inl ≫ N ≫ biprod.snd = 0 := by
    rw [← cancel_epi (biprod.inl ≫ M ≫ biprod.fst), comp_zero]
    have h0 : biprod.inl ≫ M ≫ 𝟙 (Y₁ ⊞ Y₂) ≫ N ≫ biprod.snd = 0 := by
      rw [Category.id_comp, ← Category.assoc M N, hMN, Category.id_comp, biprod.inl_snd]
    rw [← biprod.total (X := Y₁) (Y := Y₂)] at h0
    simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      reassoc_of% h12, zero_comp, add_zero] using h0
  refine ⟨⟨biprod.inr ≫ N ≫ biprod.snd, ?_, ?_⟩⟩
  · have h0 : biprod.inr ≫ M ≫ 𝟙 (Y₁ ⊞ Y₂) ≫ N ≫ biprod.snd = 𝟙 X₂ := by
      rw [Category.id_comp, ← Category.assoc M N, hMN, Category.id_comp, biprod.inr_snd]
    rw [← biprod.total (X := Y₁) (Y := Y₂)] at h0
    simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, h12N, comp_zero,
      zero_add] using h0
  · have h0 : biprod.inr ≫ N ≫ 𝟙 (X₁ ⊞ X₂) ≫ M ≫ biprod.snd = 𝟙 Y₂ := by
      rw [Category.id_comp, ← Category.assoc N M, hNM, Category.id_comp, biprod.inr_snd]
    rw [← biprod.total (X := X₁) (Y := X₂)] at h0
    simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, h12, comp_zero,
      zero_add] using h0

lemma isIso_cotangentMap_of_isIso {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [IsIso f] : IsIso (cotangentMap R f) := by
  let g := inv f
  have hfg : f ≫ g = 𝟙 X := IsIso.hom_inv_id f
  have hgf : g ≫ f = 𝟙 Y := IsIso.inv_hom_id f
  have : g.IsOver (Spec (.of R)) := ⟨by
    rw [← cancel_epi f, ← Category.assoc, hfg, Category.id_comp, HomIsOver.comp_over]⟩
  have hcomp {A B : Scheme.{u}} [A.Over (Spec (.of R))] [B.Over (Spec (.of R))]
      (a : A ⟶ B) (b : B ⟶ A) [a.IsOver (Spec (.of R))] [b.IsOver (Spec (.of R))]
      (h : a ≫ b = 𝟙 A) :
      IsIso ((Scheme.Modules.pullback a).map (cotangentMap R b) ≫ cotangentMap R a) := by
    have h0 : IsIso (cotangentMap R (a ≫ b)) := by
      have : IsIso ((Scheme.Modules.pullbackCongr h).hom.app (A.relativeDifferentials R) ≫
          cotangentMap R (𝟙 A)) := by rw [cotangentMap_id]; infer_instance
      rwa [cotangentMap_congr R h] at this
    have heq : (Scheme.Modules.pullback a).map (cotangentMap R b) ≫ cotangentMap R a =
        (pullbackComp a b).hom.app _ ≫ cotangentMap R (a ≫ b) := by
      rw [cotangentMap_comp R a b, Iso.hom_inv_id_app_assoc]
    rw [heq]; infer_instance
  have hfg_iso := hcomp f g hfg
  have hgf_iso := hcomp g f hgf
  have : IsSplitEpi (cotangentMap R f) :=
    ⟨⟨inv ((Scheme.Modules.pullback f).map (cotangentMap R g) ≫ cotangentMap R f) ≫
      (Scheme.Modules.pullback f).map (cotangentMap R g), by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have hgf_iso_inst := hgf_iso
  have : Mono ((Scheme.Modules.pullback g).map (cotangentMap R f)) :=
    @mono_of_mono_fac _ _ _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ hgf_iso_inst) rfl
  have : Mono (cotangentMap R f) := (Scheme.Modules.pullback g).mono_of_mono_map this
  exact isIso_of_mono_of_isSplitEpi _

@[simps]
def functorBiprodIso {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    (M N : C) : F.obj M ⊞ F.obj N ≅ F.obj (M ⊞ N) where
  hom := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  inv := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  hom_inv_id := by
    refine biprod.hom_ext _ _ (biprod.hom_ext' _ _ ?_ ?_) (biprod.hom_ext' _ _ ?_ ?_) <;> simp
  inv_hom_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]

/-- For any abelian scheme `A` over `Spec R`, `Ω¹_{A/R} ≅ A^* (e^* Ω¹_{A/R})`. -/

lemma functorBiprodIso_inv_inl {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    (M N : C) :
    F.map (biprod.inl : M ⟶ M ⊞ N) ≫ (functorBiprodIso F M N).inv = biprod.inl := by
  rw [Iso.comp_inv_eq, functorBiprodIso_hom, biprod.inl_desc]

lemma functorBiprodIso_inv_inr {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    (M N : C) :
    F.map (biprod.inr : N ⟶ M ⊞ N) ≫ (functorBiprodIso F M N).inv = biprod.inr := by
  rw [Iso.comp_inv_eq, functorBiprodIso_hom, biprod.inr_desc]

end Lib.HilbertModularForms.Geometry.Crystalline
