module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.RitterWeiss.Module

/-!
# Comparison Between `DyadicCone` and the Ritter–Weiss Presentation Data

Relates the mapping-cone module `DyadicCone F H S T C` (with `S_∞ ⊆ T`) to the comparison diagram
from `Lib.BrumerStark.RitterWeiss.GlobalDiagram` (`GlobalDiagramTop` / `GlobalDiagramBottom`, with
`S_∞ ⊆ S`) via the pullback exact sequence

```text
0 → DyadicCone F H S T C → ∇_{S ∪ S_∞}^T(H) → Y_{H, S_∞} → 0,
```

packaging the resulting stably-free / cohomologically-trivial presentation data
`V^θ → B^θ₁ → DyadicCone F H S T C → 0` (with `0 → B^θ₁ → B^θ → Y_{H, S_∞} → 0`) into
`DyadicPresentationData`. Its existence, `exists_dyadicPresentationData`, is proved in
`Lib.BrumerStark.DyadicRW.ConeCompareProof`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section PresentationData

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- The permutation lattice `Y_{H, S_∞} = ℤ[S_∞(H)]` as a `ℤ[Gal(H/F)]`-module. -/
abbrev infPlacesModule : Type :=
  placeLatticeModule F H Finset.univ ∅

/-- `ℤ[G]`-linear projection `X_{H, S_∞ ∪ S} → Y_{H, S_∞}` forgetting finite places above `S`. -/
def degreeZeroToInfPlaces (S : Finset (HeightOneSpectrum (𝓞 F))) :
    degreeZeroPlacesModule F H Finset.univ S →ₗ[MonoidAlgebra ℤ (GalG F H)]
      infPlacesModule F H :=
  let projMap : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) →ₗ[ℤ]
      MonoidAlgebra ℤ (PlacesAbove F H Finset.univ ∅) :=
    (Finsupp.lsum ℤ fun (p : PlacesAbove F H Finset.univ S) ↦
      match p with
      | Sum.inl w => LinearMap.toSpanSingleton ℤ _ (MonoidAlgebra.single (Sum.inl w : PlacesAbove F H Finset.univ ∅) (1 : ℤ))
      | Sum.inr _ => 0) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  let ρX := (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H Finset.univ S)).toRepresentation
  let ρY := Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ ∅)
  let hcomm (g : GalG F H) (x : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S)) :
      projMap (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S) g x) =
        ρY g (projMap x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single p c =>
      have hs : MonoidAlgebra.single p c = c • MonoidAlgebra.single p (1 : ℤ) := by ext; simp
      rw [hs, map_smul, map_smul, map_smul, map_smul]
      congr 1
      cases p with
      | inl w =>
        rw [Representation.ofMulAction_single]
        simp [projMap, ρY, Representation.ofMulAction_single]
      | inr w =>
        rw [Representation.ofMulAction_single]
        simp [projMap]
  let fRep : Rep.of ρX ⟶ Rep.of ρY :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (projMap ∘ₗ (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S)).toSubmodule.subtype)
      fun g x ↦ hcomm g x.1
  repHomAsLinear fRep

/-- When `S` is nonempty, `degreeZeroToInfPlaces F H S` is surjective onto `Y_{H, S_∞}`. -/
theorem degreeZeroToInfPlaces_surjective (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : S.Nonempty) :
    Function.Surjective (degreeZeroToInfPlaces F H S) := by
  classical
  let _ := ‹IsGalois F H›
  obtain ⟨v₀, hv₀⟩ := hS; obtain ⟨w₀, hw₀⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 H) v₀
  let p₀ : PlacesAbove F H Finset.univ S := Sum.inr ⟨w₀, (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w₀).2 (by simpa [hw₀] using hv₀)⟩
  let A := TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)
  let eX := A.toRepresentation.asModuleEquiv; let eY := (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ ∅)).asModuleEquiv
  let projMap : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) →ₗ[ℤ] MonoidAlgebra ℤ (PlacesAbove F H Finset.univ ∅) :=
    (Finsupp.lsum ℤ fun p : PlacesAbove F H Finset.univ S ↦ match p with
      | .inl w => LinearMap.toSpanSingleton ℤ _ (MonoidAlgebra.single (Sum.inl w : PlacesAbove F H Finset.univ ∅) (1 : ℤ))
      | .inr _ => 0) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hsum (q : PlacesAbove F H Finset.univ S) (c : ℤ) : (MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).sumCoords (MonoidAlgebra.single q c) = c := by
    have hs : MonoidAlgebra.single q c = c • MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ q := by ext; simp [MonoidAlgebra.basis_apply]
    rw [hs, map_smul]; simp
  have hproj (z : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ ∅)) : ∃ x : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S), x ∈ A ∧ projMap x = z := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, A.toSubmodule.zero_mem, map_zero _⟩
    | add a b ha hb => obtain ⟨xa, hxa, ha'⟩ := ha; obtain ⟨xb, hxb, hb'⟩ := hb; exact ⟨xa + xb, A.toSubmodule.add_mem hxa hxb, by rw [map_add, ha', hb']⟩
    | single p c => cases p with
      | inr w => exact False.elim (by simpa [HeightOneSpectrum.mem_primesAbove_iff] using w.2)
      | inl w =>
        refine ⟨MonoidAlgebra.single (.inl w) c - MonoidAlgebra.single p₀ c, by rw [TauCeti.mem_augmentationSubrepresentation_iff, map_sub, hsum, hsum, sub_self], ?_⟩
        have hs (q : PlacesAbove F H Finset.univ S) : MonoidAlgebra.single q c = c • MonoidAlgebra.single q (1 : ℤ) := by ext; simp
        rw [map_sub, hs (.inl w), hs p₀, map_smul, map_smul]; simp [projMap, p₀]
  intro y; obtain ⟨x, hx, hpx⟩ := hproj (eY y); refine ⟨eX.symm ⟨x, hx⟩, eY.injective ?_⟩
  rw [degreeZeroToInfPlaces]; erw [repHomAsLinear_apply]; exact hpx.trans rfl

/-- Presentation data for `DyadicCone F H S T C` extracted from the `T-RW-a` global comparison
diagram (`GlobalDiagramTop` / `GlobalDiagramBottom`). -/
structure DyadicPresentationData (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) where
  Vθ : Rep ℤ (GalG F H)
  Bθ : Rep ℤ (GalG F H)
  Bθ₁ : Type
  [instAddCommGroupBθ₁ : AddCommGroup Bθ₁]
  [instModuleBθ₁ : Module (MonoidAlgebra ℤ (GalG F H)) Bθ₁]
  nablaFull : Type
  [instAddCommGroupNablaFull : AddCommGroup nablaFull]
  [instModuleNablaFull : Module (MonoidAlgebra ℤ (GalG F H)) nablaFull]
  rank : ℕ
  fg_Vθ : Module.Finite ℤ Vθ.V
  ct_Vθ : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
    IsZero (tateCohomology (Rep.res U.subtype Vθ) n)
  Bθ_stablyFree :
    (Bθ.ρ.asModule × MonoidAlgebra ℤ (GalG F H)) ≃ₗ[MonoidAlgebra ℤ (GalG F H)]
      (Fin (rank + 1) → MonoidAlgebra ℤ (GalG F H))
  uToV : (smoothSUnitsRep F H S T).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] Vθ.ρ.asModule
  vToB : Vθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] Bθ.ρ.asModule
  bToNablaFull : Bθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] nablaFull
  uToV_injective : Function.Injective uToV
  exact_uV_vB : Function.Exact uToV vToB
  exact_vB_bN : Function.Exact vToB bToNablaFull
  bToNablaFull_surjective : Function.Surjective bToNablaFull
  clToNablaFull : rayClassSModule F H S T →ₗ[MonoidAlgebra ℤ (GalG F H)] nablaFull
  nablaFullToX : nablaFull →ₗ[MonoidAlgebra ℤ (GalG F H)] degreeZeroPlacesModule F H Finset.univ S
  clToNablaFull_injective : Function.Injective clToNablaFull
  nablaFullToX_surjective : Function.Surjective nablaFullToX
  exact_cl_nablaFull_X : Function.Exact clToNablaFull nablaFullToX
  b1ToB : Bθ₁ →ₗ[MonoidAlgebra ℤ (GalG F H)] Bθ.ρ.asModule
  bToInf : Bθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] infPlacesModule F H
  b1ToB_injective : Function.Injective b1ToB
  bToInf_surjective : Function.Surjective bToInf
  exact_b1_b_inf : Function.Exact b1ToB bToInf
  vToB1 : Vθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] Bθ₁
  b1ToCone : Bθ₁ →ₗ[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C
  exact_v_b1_cone : Function.Exact vToB1 b1ToCone
  b1ToCone_surjective : Function.Surjective b1ToCone

attribute [instance] DyadicPresentationData.instAddCommGroupBθ₁
  DyadicPresentationData.instModuleBθ₁
  DyadicPresentationData.instAddCommGroupNablaFull
  DyadicPresentationData.instModuleNablaFull

end PresentationData

end Lib.BrumerStark.DyadicRW
