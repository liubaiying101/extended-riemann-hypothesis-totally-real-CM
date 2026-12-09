module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelStableOpen
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import Lib.HilbertModularForms.Geometry.Engine.EquivRelNormOpen
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Order.CompletePartialOrder
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Stable Affine Covers and Quasi-Projective Finite Locally Free Quotients (Mumford §12 / SGA 3 V)

Proves that every orbit of a finite locally free equivalence relation `p₁ p₂ : R ⇉ X` is finite,
constructs a stable affine open cover whenever every orbit lies in an affine open (via
`relInterior` + `EquivRelNormOpen`), applies TauCeti's
`exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver` / `isImmersion_isProjectiveOver`,
and concludes existence of the finite locally free quotient `X / G` (an fppf `G`-torsor) for free
actions of finite flat commutative group schemes on quasi-projective schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

section OrbitCover

variable {R X : Scheme.{u}} {p₁ p₂ : R ⟶ X} [IsEquivalenceRelation p₁ p₂] [IsFinite p₁]
  [Flat p₁] [LocallyOfFinitePresentation p₁]

/-- Every orbit `p₂(p₁⁻¹({x}))` of a finite equivalence relation is finite. -/
theorem finite_orbit_of_isFinite (x : X) : (p₂ '' (p₁ ⁻¹' {x})).Finite :=
  let _ := ‹IsEquivalenceRelation p₁ p₂›
  let _ := ‹Flat p₁›
  let _ := ‹LocallyOfFinitePresentation p₁›
  (p₁.finite_preimage_singleton x).image p₂

/-- **Existence of a stable affine cover**: if every `R`-orbit is contained in some affine open of
`X`, then `X` is covered by `R`-stable affine opens. -/
theorem hasRelStableAffineCover_of_forall_orbit_in_affineOpen
    (h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ p₂ '' (p₁ ⁻¹' {x}) ⊆ (W : Set X)) :
    HasRelStableAffineCover p₁ p₂ := by
  intro x
  obtain ⟨W, hW, horb⟩ := h x
  obtain ⟨⟨e⟩⟩ := ‹IsEquivalenceRelation p₁ p₂›
  have hx_mem : x ∈ p₂ '' (p₁ ⁻¹' {x}) :=
    ⟨e.r x, by simp, by simp⟩
  have hx_int : x ∈ relInterior p₁ p₂ W :=
    mem_relInterior_iff.mpr fun z hz ↦
      horb ⟨e.s z, by rw [Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply,
        e.symmetry₁, hz], by rw [← Scheme.Hom.comp_apply, e.symmetry₂]⟩
  have horb_int : p₂ '' (p₁ ⁻¹' {x}) ⊆ (relInterior p₁ p₂ W : Set X) := by
    rintro y ⟨z, hz, rfl⟩
    have hz' : p₁ z = x := hz
    exact (isRelStable_iff_mem.mp (isRelStable_relInterior W) z).mp (hz'.symm ▸ hx_int)
  have hS_fin : (hW.fromSpec ⁻¹' (p₂ '' (p₁ ⁻¹' {x}))).Finite :=
    (finite_orbit_of_isFinite x).preimage hW.fromSpec.isOpenEmbedding.injective.injOn
  let S : Finset (PrimeSpectrum Γ(X, W)) := hS_fin.toFinset
  have hV_open : IsOpen (hW.fromSpec ⁻¹' (relInterior p₁ p₂ W : Set X) :
      Set (PrimeSpectrum Γ(X, W))) :=
    (relInterior p₁ p₂ W).isOpen.preimage hW.fromSpec.continuous
  have hSV : (S : Set (PrimeSpectrum Γ(X, W))) ⊆
      hW.fromSpec ⁻¹' (relInterior p₁ p₂ W : Set X) := by
    intro p hp
    exact horb_int (hS_fin.mem_toFinset.mp hp)
  obtain ⟨f, hfS, hfV⟩ := exists_basicOpen_containing_finset_le S hV_open hSV
  have hle : X.basicOpen f ≤ relInterior p₁ p₂ W := by
    intro y hy
    obtain ⟨p, rfl⟩ : y ∈ Set.range hW.fromSpec := hW.range_fromSpec.ge (X.basicOpen_le f hy)
    rw [← Scheme.Hom.mem_preimage, hW.fromSpec_preimage_basicOpen] at hy
    exact hfV hy
  have horb_f : p₂ '' (p₁ ⁻¹' {x}) ⊆ (X.basicOpen f : Set X) := by
    intro y hy
    obtain ⟨p, rfl⟩ : y ∈ Set.range hW.fromSpec := hW.range_fromSpec.ge (horb hy)
    have hp : p ∈ PrimeSpectrum.basicOpen f := hfS p (hS_fin.mem_toFinset.mpr hy)
    change hW.fromSpec p ∈ X.basicOpen f
    rwa [← Scheme.Hom.mem_preimage, hW.fromSpec_preimage_basicOpen]
  obtain ⟨U, _, hUx⟩ := exists_relStable_affineOpen_of_basicOpen_le_relInterior hW f hle
  exact ⟨U, hUx x (horb_f hx_mem) fun z hz ↦ horb_f ⟨z, hz, rfl⟩⟩

/-- Every scheme admitting an affine morphism to a scheme projective over a commutative ring `A`
has an `R`-stable affine open cover. -/
theorem hasRelStableAffineCover_of_isAffineHom_isProjectiveOver (A : Type u) [CommRing A]
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] [Y.IsProjectiveOver A] (f : X ⟶ Y) [IsAffineHom f] :
    HasRelStableAffineCover p₁ p₂ :=
  hasRelStableAffineCover_of_forall_orbit_in_affineOpen fun x ↦
    let ⟨W, hW, hsW, _⟩ := f.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver A
      (W := ⊤) (finite_orbit_of_isFinite x) (Set.subset_univ _)
    ⟨W, hW, hsW⟩

/-- Every scheme immersed in a scheme projective over a commutative ring `A` has an `R`-stable
affine open cover. -/
theorem hasRelStableAffineCover_of_isImmersion_isProjectiveOver (A : Type u) [CommRing A]
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] [Y.IsProjectiveOver A] (f : X ⟶ Y) [IsImmersion f] :
    HasRelStableAffineCover p₁ p₂ :=
  hasRelStableAffineCover_of_forall_orbit_in_affineOpen fun x ↦
    let ⟨W, hW, hsW, _⟩ := f.exists_isAffineOpen_superset_of_isImmersion_isProjectiveOver A
      (W := ⊤) (finite_orbit_of_isFinite x) (Set.subset_univ _)
    ⟨W, hW, hsW⟩

end OrbitCover

/-- **Mumford §12 / SGA 3 Exposé V Thm 4.1**: a free action of a finite locally free commutative
group scheme `G` over `S` on a scheme `X` over `S` admitting an immersion into a projective scheme
over a ring `A` admits a finite locally free quotient `π : X ⟶ Q` over `S` that is an fppf
`G`-torsor, universal for `G`-invariant morphisms, with fibrewise rank equal to the rank of `G`. -/
theorem exists_finiteFlat_groupQuotient_of_isImmersion_isProjectiveOver {S : Scheme.{u}}
    (G : FiniteFlatCommGroupScheme S) (X : Over S) [ModObj G.toOver X]
    [Mono (ModObj.leftSMul G.toOver X)] (A : Type u) [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] [Y.IsProjectiveOver A] (j : X.left ⟶ Y) [IsImmersion j] :
    ∃ (Q : Over S) (π : X ⟶ Q),
      IsFinite π.left ∧ Flat π.left ∧ Surjective π.left ∧ LocallyOfFinitePresentation π.left ∧
      (∀ x : X.left, π.left.finrank (π.left x) = G.structureMap.finrank (X.hom x)) ∧
      IsKernelPair π.left (snd G.toOver X).left (ModObj.smul (M := G.toOver) (X := X)).left ∧
      (∀ {Z : Scheme.{u}} (f : X.left ⟶ Z),
        (snd G.toOver X).left ≫ f = (ModObj.smul (M := G.toOver) (X := X)).left ≫ f →
        ∃! g : Q.left ⟶ Z, π.left ≫ g = f) ∧
      ∃ (_ : ModObj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X (Over.mk π.left)),
        (Scheme.fppfTopology.over Q.left).IsTorsor
          ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)) (Over.mk π.left) := by
  have := isEquivalenceRelation_groupAction G X
  have := isFinite_groupAction_snd G X
  have := flat_groupAction_snd G X
  have := locallyOfFinitePresentation_groupAction_snd G X
  exact exists_groupActionQuotient_isTorsor G X
    (hasRelStableAffineCover_of_isImmersion_isProjectiveOver A j)

end Lib.HilbertModularForms.Geometry.Engine
