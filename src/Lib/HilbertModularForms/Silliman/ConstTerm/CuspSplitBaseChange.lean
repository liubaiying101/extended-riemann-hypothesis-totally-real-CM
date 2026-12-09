module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedSplitPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelBoundary
import Mathlib.Tactic.HaveI

/-!
# Base Change of `O_unr`-Level Cusp Splittings to `R' = extRing L.E R`

Lifts `Γ`-linear `NarrowRayClassGroup 𝔫`-equivariant completed-stalk splittings of the
`O_unr`-level cusp maps `φ_O r : ℰ_O r ⟶ (iBdry_O)_* C_pk(O_unr)` on `Y_base` to the
`cuspSplit` property on `Y_{R'}`, at every boundary point `y'` (closed char `p` or generic char `0`)
at which the projection `Y_{R'} ⟶ Y_base` is stalkwise finite free (`FiniteFreeStalkData`):

1. `HasCompletedStalkSplit.comp_iso`: transport along an equivariant isomorphism of the target.
2. `S7OLevelBoundaryData.cuspSplit_baseChange`: `hasCompletedStalkSplit_pullback` composed with
   the equivariant isomorphism `cuspSkyscraperBaseChangeHom`.
3. `S7OLevelBoundaryData.cuspSplit_of_oLevel`: `cuspSplit` on `Y_{R'}` from `O_unr`-level
   splittings at the points of the cusp sections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section IsoTransport

/-- A completed-stalk splitting transports along an equivariant isomorphism of the target. -/
theorem HasCompletedStalkSplit.comp_iso {Y : Scheme.{0}} {G : Type*} [Monoid G]
    {ℰ 𝒬 𝒬' : Y.Modules} {ρℰ : G →* CategoryTheory.End ℰ} {ρ𝒬 : G →* CategoryTheory.End 𝒬}
    {ρ𝒬' : G →* CategoryTheory.End 𝒬'} {φ : ℰ ⟶ 𝒬} {y : Y}
    (h : HasCompletedStalkSplit ρℰ ρ𝒬 φ y) (e : 𝒬 ≅ 𝒬')
    (he : SheafEquivariant ρ𝒬 ρ𝒬' e.hom) :
    HasCompletedStalkSplit ρℰ ρ𝒬' (φ ≫ e.hom) y := by
  obtain ⟨s, hsΓ, hsG, hs⟩ := h
  have hcomp : e.hom.stalkₗ y ∘ₗ e.inv.stalkₗ y = LinearMap.id := by
    rw [← Hom.stalkₗ_comp, e.inv_hom_id, Hom.stalkₗ_id]
  have hequiv (g : G) : e.inv.stalkₗ y ∘ₗ (ρ𝒬' g).asHom.stalkₗ y =
      (ρ𝒬 g).asHom.stalkₗ y ∘ₗ e.inv.stalkₗ y := by
    rw [← Hom.stalkₗ_comp, ← Hom.stalkₗ_comp]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, he g, Iso.inv_hom_id_assoc]
  refine ⟨s.comp (AdicCompletion.map (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
    (e.inv.stalkₗ y)).toAddMonoidHom, fun a x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_⟩
  · change s (AdicCompletion.map _ (e.inv.stalkₗ y) (globalToCompletedStalk Y y a • x)) =
      globalToCompletedStalk Y y a • s (AdicCompletion.map _ (e.inv.stalkₗ y) x)
    rw [LinearMap.map_smul, hsΓ]
  · change s (AdicCompletion.map _ (e.inv.stalkₗ y)
        (AdicCompletion.map _ ((ρ𝒬' g).asHom.stalkₗ y) x)) =
      AdicCompletion.map _ ((ρℰ g).asHom.stalkₗ y)
        (s (AdicCompletion.map _ (e.inv.stalkₗ y) x))
    rw [AdicCompletion.map_comp_apply, hequiv, ← AdicCompletion.map_comp_apply]
    exact hsG g _
  · change AdicCompletion.map _ ((φ ≫ e.hom).stalkₗ y)
      (s (AdicCompletion.map _ (e.inv.stalkₗ y) x)) = x
    rw [Hom.stalkₗ_comp, ← AdicCompletion.map_comp_apply, hs, AdicCompletion.map_comp_apply,
      hcomp, AdicCompletion.map_id, LinearMap.id_apply]

end IsoTransport

section CuspSplitBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- `O_unr`-level completed-stalk splitting of the cusp map `φ_O r` at a point `y` of `Y_base`. -/
def S7OLevelBoundaryData.CuspSplitO (D : S7OLevelBoundaryData P L Q)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) (y : ↥(quotient L.σY')) : Prop :=
  letI := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
  HasCompletedStalkSplit (D.hodge.ρℰ_O r)
    (cuspSkyscraperAction D.closedBoundary.iBdry_O
      (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O D.closedBoundary.hσ_O_dia))
    (D.cuspMap.φ_O hpos r) y

/-- **Base change of an `O_unr`-level cusp splitting.** At a point `y'` of `Y_{R'}` at which the
projection to `Y_base` is stalkwise finite free, an `O_unr`-level splitting at the image of `y'`
yields the `R'`-level frontier splitting `CuspSplit r y'`. -/
theorem S7OLevelBoundaryData.cuspSplit_baseChange (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m)
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (FD : FiniteFreeStalkData (pullback.fst Q.sBase
      (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))) y')
    (hO : D.CuspSplitO hpos r ((pullback.fst Q.sBase
      (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))).base y')) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).CuspSplit r y' := by
  let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
  let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) (D.closedBoundary.σ_cusp (extRing L.E R))
  have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
  have hiso : IsIso (cuspSkyscraperBaseChangeHom (R' := extRing L.E R) (2 * r.1 + 1 : ℤ)
      D.closedBoundary) :=
    isIso_cuspSkyscraperBaseChangeHom P hk D.closedBoundary hpos
  have h1 := hasCompletedStalkSplit_pullback
    (pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))))
    (D.hodge.ρℰ_O r)
    (cuspSkyscraperAction D.closedBoundary.iBdry_O
      (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O D.closedBoundary.hσ_O_dia))
    (D.cuspMap.φ_O hpos r) y' FD hO
  exact h1.comp_iso
    (asIso (cuspSkyscraperBaseChangeHom (R' := extRing L.E R) (2 * r.1 + 1 : ℤ) D.closedBoundary))
    (cuspSkyscraperBaseChangeHom_equivariant (R' := extRing L.E R) (2 * r.1 + 1 : ℤ)
      D.closedBoundary)

/-- **Frontier field `cuspSplit` from `O_unr`-level splittings.** If the cusp maps `φ_O r` split
on completed stalks at every point of the cusp sections of `Y_base`, and the projections
`Y_{R'} ⟶ Y_base` are stalkwise finite free at all boundary points, then every boundary point of
every `Y_{R'}` carries the frontier splitting `CuspSplit`. -/
theorem S7OLevelBoundaryData.cuspSplit_of_oLevel (D : S7OLevelBoundaryData P L Q)
    (hO : ∀ hpos (r : Fin D.hodge.m) (y : ↥(quotient L.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (D.sec c).base → D.CuspSplitO hpos r y)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (hFD : ∀ y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y,
      y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base →
      Nonempty (FiniteFreeStalkData (pullback.fst Q.sBase
        (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))) y'))
    (r : Fin D.hodge.m)
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (hy' : y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).CuspSplit r y' :=
  D.cuspSplit_baseChange R hpos r y' (hFD y' hy').some
    (hO hpos r _ (D.fst_mem_iUnion_range_sec R hpos y' hy'))

end CuspSplitBaseChange

end Lib.HilbertModularForms.Silliman.ConstTerm
