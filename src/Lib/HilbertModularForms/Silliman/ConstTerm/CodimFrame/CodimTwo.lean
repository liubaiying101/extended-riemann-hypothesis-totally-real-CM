module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.FiberClosed
public import Mathlib.RingTheory.DedekindDomain.Basic
import Lib.HilbertModularForms.Geometry.Engine.CodimTwoFiniteFiber
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.Product

/-!
# Codimension `≥ 2` from Boundary Maps into Finite-over-Base Cusp Loci

Let `O` be a Dedekind domain, `T : J → Over (Spec O)` finitely many separated schemes over `Spec O`
with sets `Z j ⊆ (T j).left` covered by closed subschemes integral (e.g. finite) over `Spec O`
(`FiniteClosedCovered`, e.g. `finiteClosedCovered_rmAugCuspLocus`), and `Y` an integral scheme,
locally of finite type and dominant over `Spec O` with generic fibre of dimension `≥ 2`, with maps
`π j : Y ⟶ (T j).left` whose combined map `Φ : Y ⟶ (∏ᶜ T).left` is integral (e.g. finite). Then:
1. `two_le_coheight_of_forall_mem_cuspLocus`: `(∀ j, π j x ∈ Z j) → 2 ≤ Order.coheight x`;
2. `two_le_coheight_of_not_mem`: the same for every `x ∉ U`, given `∀ x ∉ U, ∀ j, π j x ∈ Z j`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

open Lib.HilbertModularForms.Geometry.Engine

/-- **Abstract boundary codimension `≥ 2`**: if the combined map `Φ : Y ⟶ ∏ᶜ T` over `Spec O` of
the `π j` is integral (e.g. finite), and `x : Y` has `π j x ∈ Z j` for ALL `j`, where each `Z j`
is covered by closed subschemes of `T j` integral over `Spec O`, then `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_of_forall_mem_cuspLocus {O : Type} [CommRing O] [IsDedekindDomain O]
    {J : Type} [Finite J] (T : J → Over (Spec (.of O))) [∀ j, IsSeparated (T j).hom]
    (Z : ∀ j, Set (T j).left) (hZ : ∀ j, FiniteClosedCovered (T j).hom (Z j))
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (h : Y ⟶ Spec (.of O))
    [LocallyOfFiniteType h]
    (hdom : h (genericPoint Y) = genericPoint (Spec (.of O)))
    (hdim : 2 ≤ topologicalKrullDim
      (pullback h ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) : Scheme.{0}))
    (π : ∀ j, Y ⟶ (T j).left) (Φ : Y ⟶ (∏ᶜ T).left) [IsIntegralHom Φ]
    (hΦ : Φ ≫ (∏ᶜ T).hom = h) (hπ : ∀ j, Φ ≫ (Pi.π T j).left = π j)
    {x : Y} (hx : ∀ j, π j x ∈ Z j) : 2 ≤ Order.coheight x := by
  have ht : ∀ j, (Pi.π T j).left (Φ x) ∈ Z j := fun j ↦ by
    rw [← Scheme.Hom.comp_apply, hπ j]; exact hx j
  have hc : IsClosedInFiber (Φ ≫ (∏ᶜ T).hom) x :=
    (isClosedInFiber_pi T Z hZ ht).of_comp Φ _
  rw [hΦ] at hc
  exact two_le_coheight_of_closed_in_fiber_over_dedekind h hdom hdim hc

/-- **Codimension `≥ 2` off the invariant open**: if every `x ∉ U` has `π j x ∈ Z j` for all `j`,
then every `x ∉ U` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_of_not_mem {O : Type} [CommRing O] [IsDedekindDomain O]
    {J : Type} [Finite J] (T : J → Over (Spec (.of O))) [∀ j, IsSeparated (T j).hom]
    (Z : ∀ j, Set (T j).left) (hZ : ∀ j, FiniteClosedCovered (T j).hom (Z j))
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (h : Y ⟶ Spec (.of O))
    [LocallyOfFiniteType h]
    (hdom : h (genericPoint Y) = genericPoint (Spec (.of O)))
    (hdim : 2 ≤ topologicalKrullDim
      (pullback h ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) : Scheme.{0}))
    (π : ∀ j, Y ⟶ (T j).left) (Φ : Y ⟶ (∏ᶜ T).left) [IsIntegralHom Φ]
    (hΦ : Φ ≫ (∏ᶜ T).hom = h) (hπ : ∀ j, Φ ≫ (Pi.π T j).left = π j)
    (U : Set Y) (hU : ∀ x ∉ U, ∀ j, π j x ∈ Z j) {x : Y} (hx : x ∉ U) :
    2 ≤ Order.coheight x :=
  two_le_coheight_of_forall_mem_cuspLocus T Z hZ h hdom hdim π Φ hΦ hπ (hU x hx)

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
