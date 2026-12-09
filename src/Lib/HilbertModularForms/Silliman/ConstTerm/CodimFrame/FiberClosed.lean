module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Tactic.TypeStar

/-!
# Fibrewise-Closed Points from Finite-over-Base Closed Covers

1. `FiniteClosedCovered g Z`: every point of `Z ⊆ T` lies in the range of a closed immersion
   `ι : W ⟶ T` with `ι ≫ g` integral (e.g. finite) over the base;
   `IsClosedInFiber g t`: every specialization of `t` in its `g`-fibre equals `t`.
2. `isClosedInFiber_of_mem_range`: points in the range of a universally closed `Ψ : W ⟶ T` with
   `Ψ ≫ g` integral are closed in their fibre; `FiniteClosedCovered.isClosedInFiber`.
3. `IsClosedInFiber.of_comp`: pullback of fibre-closedness along an integral (e.g. finite) map.
4. Stability of `FiniteClosedCovered`: `finiteClosedCovered_of_subset_iUnion`, `.mono`,
   `.preimage` (along an integral map), `.baseChange`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

open Lib.HilbertModularForms.Geometry.Engine

/-- `Z ⊆ T` is covered pointwise by closed subschemes of `T` integral (e.g. finite) over the
base along `g : T ⟶ S`. -/
def FiniteClosedCovered {T S : Scheme.{0}} (g : T ⟶ S) (Z : Set T) : Prop :=
  ∀ z ∈ Z, ∃ (W : Scheme.{0}) (ι : W ⟶ T),
    IsClosedImmersion ι ∧ IsIntegralHom (ι ≫ g) ∧ z ∈ Set.range ι

/-- `t` is closed in its fibre over `S`: every specialization of `t` in its `g`-fibre is `t`
(the form required by `two_le_coheight_of_closed_in_fiber_over_dedekind`). -/
def IsClosedInFiber {T S : Scheme.{0}} (g : T ⟶ S) (t : T) : Prop :=
  ∀ t' : T, t ⤳ t' → g t' = g t → t' = t

/-- Points in the range of a universally closed `Ψ : W ⟶ T` with `Ψ ≫ g` integral are closed in
their `g`-fibre. -/
theorem isClosedInFiber_of_mem_range {T S W : Scheme.{0}} (g : T ⟶ S) (Ψ : W ⟶ T)
    [UniversallyClosed Ψ] [IsIntegralHom (Ψ ≫ g)] {t : T} (ht : t ∈ Set.range Ψ) :
    IsClosedInFiber g t := by
  obtain ⟨w, rfl⟩ := ht
  intro t' h hg
  obtain ⟨w', hww', rfl⟩ := Ψ.isClosedMap.specializingMap h
  have hw : (Ψ ≫ g) w' = (Ψ ≫ g) w := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact hg
  rw [eq_of_specializes_of_isIntegralHom (Ψ ≫ g) hww' hw]

/-- Every point of a `FiniteClosedCovered` set is closed in its fibre. -/
theorem FiniteClosedCovered.isClosedInFiber {T S : Scheme.{0}} {g : T ⟶ S} {Z : Set T}
    (hZ : FiniteClosedCovered g Z) {t : T} (ht : t ∈ Z) : IsClosedInFiber g t := by
  obtain ⟨W, ι, hι, hint, hmem⟩ := hZ t ht
  exact isClosedInFiber_of_mem_range g ι hmem

/-- Fibre-closedness pulls back along integral (e.g. finite) morphisms. -/
theorem IsClosedInFiber.of_comp {Y T S : Scheme.{0}} (f : Y ⟶ T) [IsIntegralHom f]
    (g : T ⟶ S) {x : Y} (h : IsClosedInFiber g (f x)) : IsClosedInFiber (f ≫ g) x := by
  intro y hxy hg
  have hg' : g (f y) = g (f x) := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hg; exact hg
  exact eq_of_specializes_of_isIntegralHom f hxy (h (f y) (hxy.map f.continuous) hg')

/-- **Deliverable 1**: for an integral (e.g. finite) `f : Y ⟶ T` and `Z ⊆ T` covered by closed
subschemes integral over the base, every `x` with `f x ∈ Z` is closed in its fibre over `S`. -/
theorem FiniteClosedCovered.isClosedInFiber_comp {Y T S : Scheme.{0}} {g : T ⟶ S} {Z : Set T}
    (hZ : FiniteClosedCovered g Z) (f : Y ⟶ T) [IsIntegralHom f] {x : Y} (hx : f x ∈ Z) :
    IsClosedInFiber (f ≫ g) x :=
  (hZ.isClosedInFiber hx).of_comp f g

/-- A set contained in a union of ranges of closed immersions integral over the base is
`FiniteClosedCovered`. -/
theorem finiteClosedCovered_of_subset_iUnion {T S : Scheme.{0}} (g : T ⟶ S) {K : Type*}
    (W : K → Scheme.{0}) (ι : ∀ k, W k ⟶ T) [∀ k, IsClosedImmersion (ι k)]
    [∀ k, IsIntegralHom (ι k ≫ g)] {Z : Set T} (hZ : Z ⊆ ⋃ k, Set.range (ι k)) :
    FiniteClosedCovered g Z := by
  intro z hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hZ hz)
  exact ⟨W k, ι k, inferInstance, inferInstance, hk⟩

theorem FiniteClosedCovered.mono {T S : Scheme.{0}} {g : T ⟶ S} {Z Z' : Set T}
    (h : FiniteClosedCovered g Z') (hZ : Z ⊆ Z') : FiniteClosedCovered g Z :=
  fun z hz ↦ h z (hZ hz)

/-- `FiniteClosedCovered` pulls back along integral (e.g. closed immersion) morphisms
`q : T ⟶ T'` over the base. -/
theorem FiniteClosedCovered.preimage {T T' S : Scheme.{0}} (q : T ⟶ T') [IsIntegralHom q]
    (g' : T' ⟶ S) {Z' : Set T'} (h : FiniteClosedCovered g' Z') :
    FiniteClosedCovered (q ≫ g') (q ⁻¹' Z') := by
  intro z hz
  obtain ⟨W, ι, hι, hint, hmem⟩ := h _ hz
  refine ⟨pullback q ι, pullback.fst q ι, inferInstance, ?_, ?_⟩
  · rw [← Category.assoc, pullback.condition, Category.assoc]; infer_instance
  · rw [Scheme.Pullback.range_fst]; exact hmem

/-- `FiniteClosedCovered` is stable under base change `s : S' ⟶ S`. -/
theorem FiniteClosedCovered.baseChange {T S S' : Scheme.{0}} (g : T ⟶ S) (s : S' ⟶ S)
    {Z : Set T} (h : FiniteClosedCovered g Z) :
    FiniteClosedCovered (pullback.snd g s) (pullback.fst g s ⁻¹' Z) := by
  intro z hz
  obtain ⟨W, ι, hι, hint, hmem⟩ := h _ hz
  refine ⟨pullback (pullback.fst g s) ι, pullback.fst _ ι, inferInstance, ?_,
    by rw [Scheme.Pullback.range_fst]; exact hmem⟩
  have h1 : IsPullback (pullback.snd (pullback.fst g s) ι) (pullback.fst (pullback.fst g s) ι)
      ι (pullback.fst g s) := (IsPullback.of_hasPullback _ _).flip
  have h2 : IsPullback (pullback.fst g s) (pullback.snd g s) g s := IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback (P := @IsIntegralHom) (h1.paste_vert h2) hint

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
