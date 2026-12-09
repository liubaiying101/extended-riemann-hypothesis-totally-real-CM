module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import TauCeti.CategoryTheory.EquivalenceRelation

/-!
# Stable Opens and Restrictions of Finite Locally Free Equivalence Relations

Develops stable opens `IsRelStable p₁ p₂ U` (`p₁ ⁻¹ᵁ U = p₂ ⁻¹ᵁ U`), the largest stable open
`relInterior p₁ p₂ W` inside `W`, and restrictions `relRestrict₁`, `relRestrict₂` of a finite
locally free equivalence relation `p₁ p₂ : R ⇉ X` to any stable open.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

variable {R X : Scheme.{u}} (p₁ p₂ : R ⟶ X)

/-- An open `U ⊆ X` is stable under `p₁ p₂ : R ⇉ X` if its preimages along `p₁` and `p₂` agree. -/
def IsRelStable (U : X.Opens) : Prop := p₁ ⁻¹ᵁ U = p₂ ⁻¹ᵁ U

variable {p₁ p₂}

theorem isRelStable_iff_mem {U : X.Opens} :
    IsRelStable p₁ p₂ U ↔ ∀ z : R, p₁ z ∈ U ↔ p₂ z ∈ U := by
  simp [IsRelStable, Opens.ext_iff, Set.ext_iff]

theorem isRelStable_bot : IsRelStable p₁ p₂ ⊥ := by
  simp [IsRelStable]

theorem isRelStable_top : IsRelStable p₁ p₂ ⊤ := by
  simp [IsRelStable]

theorem IsRelStable.inf {U V : X.Opens} (hU : IsRelStable p₁ p₂ U) (hV : IsRelStable p₁ p₂ V) :
    IsRelStable p₁ p₂ (U ⊓ V) := by
  rw [isRelStable_iff_mem] at hU hV ⊢
  intro z
  simp [hU z, hV z]

theorem IsRelStable.sup {U V : X.Opens} (hU : IsRelStable p₁ p₂ U) (hV : IsRelStable p₁ p₂ V) :
    IsRelStable p₁ p₂ (U ⊔ V) := by
  rw [isRelStable_iff_mem] at hU hV ⊢
  intro z
  simp [hU z, hV z]

theorem IsRelStable.iSup {ι : Sort*} {U : ι → X.Opens} (hU : ∀ i, IsRelStable p₁ p₂ (U i)) :
    IsRelStable p₁ p₂ (⨆ i, U i) := by
  rw [isRelStable_iff_mem]
  intro z
  simp [Opens.mem_iSup, fun i => isRelStable_iff_mem.1 (hU i) z]

theorem isFinite_snd [h : IsEquivalenceRelation p₁ p₂] [IsFinite p₁] : IsFinite p₂ := by
  rw [← h.symmetry₁]; infer_instance
theorem flat_snd [h : IsEquivalenceRelation p₁ p₂] [Flat p₁] : Flat p₂ := by
  rw [← h.symmetry₁]; infer_instance
theorem locallyOfFinitePresentation_snd [h : IsEquivalenceRelation p₁ p₂]
    [LocallyOfFinitePresentation p₁] : LocallyOfFinitePresentation p₂ := by
  rw [← h.symmetry₁]; infer_instance
theorem isClosedMap_snd [h : IsEquivalenceRelation p₁ p₂] [IsFinite p₁] : IsClosedMap p₂ := by
  have : IsFinite p₂ := isFinite_snd (p₁ := p₁) (p₂ := p₂); exact p₂.isClosedMap

/-- The largest open inside `W` whose orbits stay inside `W`: `X \ p₂(p₁⁻¹(Wᶜ))`. -/
def relInterior (p₁ p₂ : R ⟶ X) [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] (W : X.Opens) :
    X.Opens :=
  ⟨(p₂ '' (p₁ ⁻¹' (W : Set X)ᶜ))ᶜ,
    ((isClosedMap_snd (p₁ := p₁) (p₂ := p₂)) _
      (W.isOpen.isClosed_compl.preimage p₁.continuous)).isOpen_compl⟩

theorem mem_relInterior_iff [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] {W : X.Opens} {x : X} :
    x ∈ relInterior p₁ p₂ W ↔ ∀ z : R, p₂ z = x → p₁ z ∈ W := by
  simp [relInterior, not_imp_not]

theorem relInterior_le [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] (W : X.Opens) :
    relInterior p₁ p₂ W ≤ W := by
  intro x hx
  rw [mem_relInterior_iff] at hx
  have h := ‹IsEquivalenceRelation p₁ p₂›
  have h1 : p₁ (h.refl x) = x := by
    rw [← Scheme.Hom.comp_apply, h.reflexivity₁]; rfl
  have h2 : p₂ (h.refl x) = x := by
    rw [← Scheme.Hom.comp_apply, h.reflexivity₂]; rfl
  exact h1 ▸ hx (h.refl x) h2

theorem isRelStable_relInterior [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] (W : X.Opens) :
    IsRelStable p₁ p₂ (relInterior p₁ p₂ W) := by
  have h := ‹IsEquivalenceRelation p₁ p₂›
  have forward : ∀ z : R, p₁ z ∈ relInterior p₁ p₂ W → p₂ z ∈ relInterior p₁ p₂ W := by
    intro z hz
    rw [mem_relInterior_iff] at hz ⊢
    intro u hu
    have hsym : p₂ u = p₁ (h.symm z) := by
      rw [← Scheme.Hom.comp_apply, h.symmetry₁]
      exact hu
    obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback u (h.symm z) hsym
    have hp₁ : p₁ (h.trans t) = p₁ u := by
      rw [← Scheme.Hom.comp_apply, h.transitivity₁, Scheme.Hom.comp_apply, ht₁]
    have hp₂ : p₂ (h.trans t) = p₁ z := by
      rw [← Scheme.Hom.comp_apply, h.transitivity₂, Scheme.Hom.comp_apply, ht₂,
        ← Scheme.Hom.comp_apply, h.symmetry₂]
    exact hp₁ ▸ hz (h.trans t) hp₂
  rw [isRelStable_iff_mem]
  intro z
  refine ⟨forward z, fun hz => ?_⟩
  have hz' : p₁ (h.symm z) ∈ relInterior p₁ p₂ W := by
    rw [← Scheme.Hom.comp_apply, h.symmetry₁]; exact hz
  have hz'' := forward (h.symm z) hz'
  rwa [← Scheme.Hom.comp_apply, h.symmetry₂] at hz''

/-- First projection restricted to a stable open `U`. -/
def relRestrict₁ {U : X.Opens} (_ : IsRelStable p₁ p₂ U) : (p₁ ⁻¹ᵁ U).toScheme ⟶ U.toScheme :=
  p₁ ∣_ U

/-- Second projection restricted to a stable open `U`. -/
def relRestrict₂ {U : X.Opens} (hU : IsRelStable p₁ p₂ U) : (p₁ ⁻¹ᵁ U).toScheme ⟶ U.toScheme :=
  (R.isoOfEq hU).hom ≫ (p₂ ∣_ U)

@[reassoc (attr := simp)]
theorem relRestrict₁_ι {U : X.Opens} (hU : IsRelStable p₁ p₂ U) :
    relRestrict₁ hU ≫ U.ι = (p₁ ⁻¹ᵁ U).ι ≫ p₁ := by
  simp [relRestrict₁]

@[reassoc (attr := simp)]
theorem relRestrict₂_ι {U : X.Opens} (hU : IsRelStable p₁ p₂ U) :
    relRestrict₂ hU ≫ U.ι = (p₁ ⁻¹ᵁ U).ι ≫ p₂ := by
  rw [relRestrict₂, Category.assoc, morphismRestrict_ι]
  exact congr($(Scheme.isoOfEq_hom_ι R hU) ≫ p₂)

theorem isEquivalenceRelation_relRestrict [IsEquivalenceRelation p₁ p₂] {U : X.Opens}
    (hU : IsRelStable p₁ p₂ U) : IsEquivalenceRelation (relRestrict₁ hU) (relRestrict₂ hU) := by
  refine TauCeti.CategoryTheory.isEquivalenceRelation_iff.2 ⟨⟨fun {T} f g h₁ h₂ => ?_⟩, fun T => ?_⟩
  · rw [← cancel_mono (p₁ ⁻¹ᵁ U).ι]
    exact JointlyMono₂.right_cancellation (p₁ := p₁) (p₂ := p₂) _ _
      (by simpa [Category.assoc] using congrArg (· ≫ U.ι) h₁)
      (by simpa [Category.assoc] using congrArg (· ≫ U.ι) h₂)
  · have hrel (a b : T ⟶ U.toScheme) :
        TauCeti.CategoryTheory.Rel.ofPairHom (relRestrict₁ hU) (relRestrict₂ hU) T a b ↔
          TauCeti.CategoryTheory.Rel.ofPairHom p₁ p₂ T (a ≫ U.ι) (b ≫ U.ι) := by
      simp only [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
      constructor
      · rintro ⟨r, rfl, rfl⟩
        exact ⟨r ≫ (p₁ ⁻¹ᵁ U).ι, by simp [Category.assoc], by simp [Category.assoc]⟩
      · rintro ⟨r, hr₁, hr₂⟩
        have hr : Set.range r ⊆ Set.range (p₁ ⁻¹ᵁ U).ι := by
          rintro _ ⟨t, rfl⟩
          rw [Scheme.Opens.range_ι]
          change p₁ (r t) ∈ U
          rw [← Scheme.Hom.comp_apply, hr₁, Scheme.Hom.comp_apply]
          exact (Scheme.Opens.range_ι U).le ⟨a t, rfl⟩
        refine ⟨IsOpenImmersion.lift (p₁ ⁻¹ᵁ U).ι r hr, ?_, ?_⟩
        · rw [← cancel_mono U.ι, Category.assoc, relRestrict₁_ι,
            IsOpenImmersion.lift_fac_assoc, hr₁]
        · rw [← cancel_mono U.ι, Category.assoc, relRestrict₂_ι,
            IsOpenImmersion.lift_fac_assoc, hr₂]
    have he := (‹IsEquivalenceRelation p₁ p₂›).equivalence_ofPairHom T
    exact ⟨fun a => (hrel a a).2 (he.refl _),
      fun hab => (hrel _ _).2 (he.symm ((hrel _ _).1 hab)),
      fun hab hbc => (hrel _ _).2 (he.trans ((hrel _ _).1 hab) ((hrel _ _).1 hbc))⟩

theorem isFinite_relRestrict₁ [IsFinite p₁] {U : X.Opens} (hU : IsRelStable p₁ p₂ U) :
    IsFinite (relRestrict₁ hU) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict p₁ U).flip ‹_›

theorem flat_relRestrict₁ [Flat p₁] {U : X.Opens} (hU : IsRelStable p₁ p₂ U) :
    Flat (relRestrict₁ hU) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict p₁ U).flip ‹_›

theorem locallyOfFinitePresentation_relRestrict₁ [LocallyOfFinitePresentation p₁] {U : X.Opens}
    (hU : IsRelStable p₁ p₂ U) : LocallyOfFinitePresentation (relRestrict₁ hU) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict p₁ U).flip ‹_›

variable (p₁ p₂) in
/-- Affine opens of `X` stable under `p₁ p₂ : R ⇉ X`, ordered by inclusion. -/
abbrev RelStableAffineOpens : Type u := {U : X.Opens // IsAffineOpen U ∧ IsRelStable p₁ p₂ U}

variable (p₁ p₂) in
/-- `X` is covered by affine opens stable under `p₁ p₂ : R ⇉ X`. -/
def HasRelStableAffineCover : Prop := ∀ x : X, ∃ U : RelStableAffineOpens p₁ p₂, x ∈ U.val

end Lib.HilbertModularForms.Geometry.Engine
