module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.FiberClosed
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Fibrewise-Closed Points of Finite Products over the Base

For finitely many `T j : Over S` (separated over `S`) with sets `Z j ⊆ (T j).left` covered by
closed subschemes integral over `S`:
1. `prop_pi_hom`: a base-change- and composition-stable property containing identities holds for
   `(∏ᶜ T).hom` once it holds for every `(T j).hom`;
2. `isIso_residueFieldMap_of_isPreimmersion` & `exists_lift_fromSpecResidueField`: residue-field
   points lift along preimmersions (e.g. closed immersions);
3. `mem_range_piMap`: a point of `∏ᶜ T` whose projections lie in the ranges of preimmersions
   `ι j` lies in the range of `Pi.map ι`;
4. `isClosedInFiber_pi`: every `t` with `∀ j, pr_j t ∈ Z j` is closed in its fibre over `S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

/-- A base-change- and composition-stable morphism property containing identities holds for the
structure morphism of a finite product in `Over S` once it holds for every factor. -/
theorem prop_pi_hom (MP : MorphismProperty Scheme.{0}) [MP.IsStableUnderBaseChange]
    [MP.IsStableUnderComposition] [MP.ContainsIdentities] {S : Scheme.{0}} {J : Type} [Finite J]
    (T : J → Over S) (h : ∀ j, MP (T j).hom) : MP (∏ᶜ T).hom := by
  let Q : ObjectProperty (Over S) := MorphismProperty.overObj MP
  have : MP.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs <| (MP.overObj (X := S)).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MP.overObj (X := S)).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_; rintro _ ⟨G, hG⟩
    have : HasLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)) :=
      Limits.hasLimit_of_iso (Limits.diagramIsoPair G)
    have h_pb := Over.isPullback_of_binaryFan_isLimit _
      (Limits.limit.isLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)))
    have h_mem := MorphismProperty.comp_mem MP _ _
      (MorphismProperty.of_isPullback h_pb (hG ⟨.left⟩)) (hG ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair G)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  exact Q.prop_product h

/-- Residue field maps of preimmersions (e.g. closed immersions) are isomorphisms. -/
theorem isIso_residueFieldMap_of_isPreimmersion {W T : Scheme.{0}} (ι : W ⟶ T)
    [IsPreimmersion ι] (w : W) : IsIso (ι.residueFieldMap w) := by
  have hsurj : Function.Surjective (ι.residueFieldMap w) := by
    intro a
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨c, rfl⟩ := ι.stalkMap_surjective w b
    refine ⟨T.residue (ι w) c, ?_⟩
    have := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap ι w) c
    exact this
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(ι.residueFieldMap w).hom.injective, hsurj⟩

/-- The residue-field point `Spec κ(t) ⟶ P ⟶ T` lifts along a preimmersion `ι : W ⟶ T` whose
range contains `f t`. -/
theorem exists_lift_fromSpecResidueField {P T W : Scheme.{0}} (ι : W ⟶ T) [IsPreimmersion ι]
    (f : P ⟶ T) {t : P} (ht : f t ∈ Set.range ι) :
    ∃ g : Spec (P.residueField t) ⟶ W, g ≫ ι = P.fromSpecResidueField t ≫ f := by
  obtain ⟨w, hw⟩ := ht
  have := isIso_residueFieldMap_of_isPreimmersion ι w
  refine ⟨Spec.map (f.residueFieldMap t) ≫ Spec.map (T.residueFieldCongr hw).hom ≫
    Spec.map (inv (ι.residueFieldMap w)) ≫ W.fromSpecResidueField w, ?_⟩
  have e : Spec.map (inv (ι.residueFieldMap w)) ≫ Spec.map (ι.residueFieldMap w) = 𝟙 _ := by
    rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]
  rw [Category.assoc, Category.assoc, Category.assoc,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, reassoc_of% e,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

variable {S : Scheme.{0}} {J : Type} [Finite J]

/-- The factor `ι j ≫ (T j).hom : W j ⟶ S` as an object of `Over S`. -/
abbrev piFactor (T : J → Over S) {W : J → Scheme.{0}} (ι : ∀ j, W j ⟶ (T j).left) (j : J) :
    Over S :=
  Over.mk (ι j ≫ (T j).hom)

/-- The product map `∏ᶜ (W j) ⟶ ∏ᶜ (T j)` over `S` induced by `ι j : W j ⟶ T j`. -/
abbrev piFactorMap (T : J → Over S) {W : J → Scheme.{0}} (ι : ∀ j, W j ⟶ (T j).left) :
    ∏ᶜ piFactor T ι ⟶ ∏ᶜ T :=
  Limits.Pi.map fun j ↦ (Over.homMk (ι j) rfl : piFactor T ι j ⟶ T j)

/-- A point of `∏ᶜ T` whose projections lie in the ranges of preimmersions `ι j` lies in the range
of `piFactorMap T ι`. -/
theorem mem_range_piMap (T : J → Over S) {W : J → Scheme.{0}} (ι : ∀ j, W j ⟶ (T j).left)
    [∀ j, IsPreimmersion (ι j)] {t : (∏ᶜ T).left}
    (ht : ∀ j, (Pi.π T j).left t ∈ Set.range (ι j)) :
    t ∈ Set.range (piFactorMap T ι).left := by
  choose g hg using fun j ↦ exists_lift_fromSpecResidueField (ι j) (Pi.π T j).left (ht j)
  let X : Over S := Over.mk ((∏ᶜ T).left.fromSpecResidueField t ≫ (∏ᶜ T).hom)
  let φ : X ⟶ ∏ᶜ piFactor T ι := Pi.lift fun j ↦ Over.homMk (g j) (by
    simp only [Over.mk_hom, X]; rw [← Category.assoc, hg j, Category.assoc, Over.w])
  have hφ : φ ≫ piFactorMap T ι =
      (Over.homMk ((∏ᶜ T).left.fromSpecResidueField t) rfl : X ⟶ ∏ᶜ T) := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    dsimp only [piFactorMap]
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]
    simp only [φ]
    ext
    simp [hg j]
  obtain ⟨p⟩ : Nonempty X.left := inferInstanceAs (Nonempty (Spec ((∏ᶜ T).left.residueField t)))
  refine ⟨φ.left p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hφ]
  exact Scheme.fromSpecResidueField_apply _ _

/-- **Deliverable 2**: for finitely many `T j` separated over `S` with `FiniteClosedCovered` sets
`Z j`, every point `t` of `∏ᶜ T` with `∀ j, pr_j t ∈ Z j` is closed in its fibre over `S`. -/
theorem isClosedInFiber_pi (T : J → Over S) [∀ j, IsSeparated (T j).hom]
    (Z : ∀ j, Set (T j).left) (hZ : ∀ j, FiniteClosedCovered (T j).hom (Z j))
    {t : (∏ᶜ T).left} (ht : ∀ j, (Pi.π T j).left t ∈ Z j) :
    IsClosedInFiber (∏ᶜ T).hom t := by
  choose W ι hι hint hmem using fun j ↦ hZ j _ (ht j)
  have hW : IsIntegralHom (∏ᶜ piFactor T ι).hom :=
    have : MorphismProperty.ContainsIdentities @IsIntegralHom.{0} := ⟨fun _ ↦ inferInstance⟩
    prop_pi_hom @IsIntegralHom (piFactor T ι) fun j ↦ hint j
  have hT : IsSeparated (∏ᶜ T).hom :=
    have : MorphismProperty.ContainsIdentities @IsSeparated.{0} := ⟨fun _ ↦ inferInstance⟩
    prop_pi_hom @IsSeparated T fun j ↦ inferInstance
  have hw := Over.w (piFactorMap T ι)
  have : IsIntegralHom ((piFactorMap T ι).left ≫ (∏ᶜ T).hom) := by rw [hw]; exact hW
  have : UniversallyClosed ((piFactorMap T ι).left ≫ (∏ᶜ T).hom) := inferInstance
  have : UniversallyClosed (piFactorMap T ι).left :=
    UniversallyClosed.of_comp_of_isSeparated _ (∏ᶜ T).hom
  exact isClosedInFiber_of_mem_range (∏ᶜ T).hom (piFactorMap T ι).left
    (mem_range_piMap T ι fun j ↦ hmem j)

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
