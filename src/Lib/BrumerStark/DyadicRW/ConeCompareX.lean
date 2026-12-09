module

public import Lib.BrumerStark.DyadicRW.ConeCompare

/-!
# The Inclusion `X_{H,S} → X_{H,S_∞ ∪ S}` and the Kernel of `degreeZeroToInfPlaces`

* `placesIncl`: the inclusion of places `S_H ↪ S_∞(H) ⊔ S_H`.
* `degZeroIncl`: the induced `ℤ[G]`-linear inclusion `X_{H,S} → X_{H,S_∞ ∪ S}`.
* `degZeroIncl_injective`, `degreeZeroToInfPlaces_eq_zero_iff`: exactness of
  `0 → X_{H,S} → X_{H,S_∞ ∪ S} → Y_{H,S_∞}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- The inclusion of places `PlacesAbove F H ∅ S ↪ PlacesAbove F H univ S`. -/
def placesIncl (S : Finset (HeightOneSpectrum (𝓞 F))) :
    PlacesAbove F H ∅ S → PlacesAbove F H Finset.univ S :=
  Sum.map (fun w ↦ ⟨w.1, Finset.mem_univ _⟩) id

omit [NumberField H] [IsGalois F H] in
theorem placesIncl_injective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (placesIncl F H S) := by
  rintro (a | a) (b | b) h
  · exact absurd a.2 (by simp [infPlacesAbove])
  · exact absurd a.2 (by simp [infPlacesAbove])
  · exact absurd b.2 (by simp [infPlacesAbove])
  · simpa [placesIncl] using h

omit [IsGalois F H] in
theorem placesIncl_smul (S : Finset (HeightOneSpectrum (𝓞 F))) (g : GalG F H)
    (p : PlacesAbove F H ∅ S) : placesIncl F H S (g • p) = g • placesIncl F H S p := by
  rcases p with a | a
  · exact absurd a.2 (by simp [infPlacesAbove])
  · rfl

/-- `ℤ`-linear map `ℤ[PlacesAbove ∅ S] → ℤ[PlacesAbove univ S]` induced by `placesIncl`. -/
def placesInclLinear (S : Finset (HeightOneSpectrum (𝓞 F))) :
    MonoidAlgebra ℤ (PlacesAbove F H ∅ S) →ₗ[ℤ] MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) :=
  (MonoidAlgebra.coeffLinearEquiv ℤ).symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain ℤ ℤ (placesIncl F H S) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

omit [NumberField H] [IsGalois F H] in
theorem placesInclLinear_apply (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : MonoidAlgebra ℤ (PlacesAbove F H ∅ S)) :
    placesInclLinear F H S x = MonoidAlgebra.mapDomain (placesIncl F H S) x := rfl

/-- `ℤ`-linear projection `ℤ[S_∞(H) ⊔ S_H] → ℤ[S_∞(H)]` (as in `degreeZeroToInfPlaces`). -/
def infProjLinear (S : Finset (HeightOneSpectrum (𝓞 F))) :
    MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) →ₗ[ℤ]
      MonoidAlgebra ℤ (PlacesAbove F H Finset.univ ∅) :=
  (Finsupp.lsum ℤ fun (p : PlacesAbove F H Finset.univ S) ↦
    match p with
    | Sum.inl w => LinearMap.toSpanSingleton ℤ _
        (MonoidAlgebra.single (Sum.inl w : PlacesAbove F H Finset.univ ∅) (1 : ℤ))
    | Sum.inr _ => 0) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- `ℤ`-linear projection `ℤ[S_∞(H) ⊔ S_H] → ℤ[S_H]`. -/
def finProjLinear (S : Finset (HeightOneSpectrum (𝓞 F))) :
    MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) →ₗ[ℤ] MonoidAlgebra ℤ (PlacesAbove F H ∅ S) :=
  (Finsupp.lsum ℤ fun (p : PlacesAbove F H Finset.univ S) ↦
    match p with
    | Sum.inl _ => 0
    | Sum.inr q => LinearMap.toSpanSingleton ℤ _
        (MonoidAlgebra.single (Sum.inr q : PlacesAbove F H ∅ S) (1 : ℤ))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

omit [NumberField F] [NumberField H] [IsGalois F H] in
theorem not_mem_primesAbove_empty (q : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
    ((∅ : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))))) : False := by
  simpa [HeightOneSpectrum.mem_primesAbove_iff] using q.2

/-- The inclusion `S_∞(H) ↪ S_∞(H) ⊔ S_H`. -/
def infIncl (S : Finset (HeightOneSpectrum (𝓞 F))) :
    PlacesAbove F H Finset.univ ∅ → PlacesAbove F H Finset.univ S :=
  Sum.map id fun q ↦ (not_mem_primesAbove_empty F H q).elim

omit [NumberField F] [NumberField H] [IsGalois F H] in
theorem single_eq_smul_single {X : Type} (p : X) (c : ℤ) :
    MonoidAlgebra.single p c = c • MonoidAlgebra.single p (1 : ℤ) := by ext; simp

omit [NumberField H] [IsGalois F H] in
theorem infProjLinear_single_inl (S : Finset (HeightOneSpectrum (𝓞 F))) (w) (c : ℤ) :
    infProjLinear F H S (MonoidAlgebra.single (Sum.inl w) c) =
      MonoidAlgebra.single (Sum.inl w) c := by
  change Finsupp.lsum ℤ _ (Finsupp.single _ c) = _
  rw [Finsupp.lsum_single]; exact (single_eq_smul_single _ c).symm

omit [NumberField H] [IsGalois F H] in
theorem infProjLinear_single_inr (S : Finset (HeightOneSpectrum (𝓞 F))) (q) (c : ℤ) :
    infProjLinear F H S (MonoidAlgebra.single (Sum.inr q) c) = 0 := by
  change Finsupp.lsum ℤ _ (Finsupp.single _ c) = _
  rw [Finsupp.lsum_single]; rfl

omit [NumberField H] [IsGalois F H] in
theorem finProjLinear_single_inl (S : Finset (HeightOneSpectrum (𝓞 F))) (w) (c : ℤ) :
    finProjLinear F H S (MonoidAlgebra.single (Sum.inl w) c) = 0 := by
  change Finsupp.lsum ℤ _ (Finsupp.single _ c) = _
  rw [Finsupp.lsum_single]; rfl

omit [NumberField H] [IsGalois F H] in
theorem finProjLinear_single_inr (S : Finset (HeightOneSpectrum (𝓞 F))) (q) (c : ℤ) :
    finProjLinear F H S (MonoidAlgebra.single (Sum.inr q) c) =
      MonoidAlgebra.single (Sum.inr q) c := by
  change Finsupp.lsum ℤ _ (Finsupp.single _ c) = _
  rw [Finsupp.lsum_single]; exact (single_eq_smul_single _ c).symm

omit [NumberField H] [IsGalois F H] in
theorem decomp_places (S : Finset (HeightOneSpectrum (𝓞 F)))
    (z : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S)) :
    z = MonoidAlgebra.mapDomain (placesIncl F H S) (finProjLinear F H S z) +
      MonoidAlgebra.mapDomain (infIncl F H S) (infProjLinear F H S z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add]
    conv_lhs => rw [ha, hb]
    abel
  | single p c =>
    rcases p with w | q
    · rw [finProjLinear_single_inl, infProjLinear_single_inl, MonoidAlgebra.mapDomain_zero,
        MonoidAlgebra.mapDomain_single, zero_add]; rfl
    · rw [finProjLinear_single_inr, infProjLinear_single_inr, MonoidAlgebra.mapDomain_zero,
        MonoidAlgebra.mapDomain_single, add_zero]; rfl

omit [NumberField H] [IsGalois F H] in
theorem infProjLinear_mapDomain_placesIncl (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : MonoidAlgebra ℤ (PlacesAbove F H ∅ S)) :
    infProjLinear F H S (MonoidAlgebra.mapDomain (placesIncl F H S) x) = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, map_add, ha, hb, add_zero]
  | single p c =>
    rcases p with w | q
    · exact absurd w.2 (by simp [infPlacesAbove])
    · rw [MonoidAlgebra.mapDomain_single]; exact infProjLinear_single_inr F H S _ c

omit [NumberField F] [NumberField H] [IsGalois F H] in
theorem sumCoords_mapDomain {X Y : Type} (f : X → Y) (x : MonoidAlgebra ℤ X) :
    (MonoidAlgebra.basis Y ℤ).sumCoords (MonoidAlgebra.mapDomain f x) =
      (MonoidAlgebra.basis X ℤ).sumCoords x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, ha, hb]
  | single p c =>
    rw [MonoidAlgebra.mapDomain_single, single_eq_smul_single _ c,
      single_eq_smul_single p c, map_smul, map_smul]
    simp

omit [IsGalois F H] in
theorem placesInclLinear_comm (S : Finset (HeightOneSpectrum (𝓞 F))) (g : GalG F H)
    (x : MonoidAlgebra ℤ (PlacesAbove F H ∅ S)) :
    placesInclLinear F H S (Representation.ofMulAction ℤ (GalG F H) _ g x) =
      Representation.ofMulAction ℤ (GalG F H) _ g (placesInclLinear F H S x) := by
  simp only [placesInclLinear_apply]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, MonoidAlgebra.mapDomain_add, ha, hb,
      MonoidAlgebra.mapDomain_add, map_add]
  | single p c =>
    rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapDomain_single, Representation.ofMulAction_single, placesIncl_smul]

/-- `ℤ`-linear map between the augmentation submodules induced by `placesIncl`. -/
def degZeroInclAux (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toSubmodule →ₗ[ℤ]
      (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S)).toSubmodule :=
  LinearMap.codRestrict _ (placesInclLinear F H S ∘ₗ Submodule.subtype _) fun x ↦ by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, placesInclLinear_apply]
    exact (TauCeti.mem_augmentationSubrepresentation_iff).2 ((sumCoords_mapDomain _ _).trans
      ((TauCeti.mem_augmentationSubrepresentation_iff).1 x.2))

/-- The `ℤ[G]`-linear inclusion `X_{H,S} → X_{H, S_∞ ∪ S}`. -/
def degZeroIncl (S : Finset (HeightOneSpectrum (𝓞 F))) :
    degreeZeroPlacesModule F H ∅ S →ₗ[MonoidAlgebra ℤ (GalG F H)]
      degreeZeroPlacesModule F H Finset.univ S :=
  repHomAsLinear (Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap
    (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation
    (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
      (PlacesAbove F H Finset.univ S)).toRepresentation
    (degZeroInclAux F H S) fun g x ↦ Subtype.ext (placesInclLinear_comm F H S g x.1)))

omit [IsGalois F H] in
theorem degZeroIncl_coe (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : degreeZeroPlacesModule F H ∅ S) :
    (((TauCeti.augmentationSubrepresentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv (degZeroIncl F H S x)).1 :
      MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S)) =
      MonoidAlgebra.mapDomain (placesIncl F H S)
        ((TauCeti.augmentationSubrepresentation ℤ (GalG F H)
          (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv x).1 := rfl

omit [IsGalois F H] in
theorem degreeZeroToInfPlaces_coe (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : degreeZeroPlacesModule F H Finset.univ S) :
    (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ ∅)).asModuleEquiv
        (degreeZeroToInfPlaces F H S y) =
      infProjLinear F H S ((TauCeti.augmentationSubrepresentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv y).1 := rfl

omit [IsGalois F H] in
theorem degZeroIncl_injective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (degZeroIncl F H S) := by
  intro x y h
  have h' := congrArg (fun z ↦ (((TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv z).1 :
      MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S))) h
  simp only [degZeroIncl_coe] at h'
  exact (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv.injective
      (Subtype.ext (MonoidAlgebra.mapDomain_injective (placesIncl_injective F H S) h'))

omit [IsGalois F H] in
theorem degreeZeroToInfPlaces_eq_zero_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : degreeZeroPlacesModule F H Finset.univ S) :
    degreeZeroToInfPlaces F H S y = 0 ↔ y ∈ LinearMap.range (degZeroIncl F H S) := by
  let eY := (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ ∅)).asModuleEquiv
  let eB := (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv
  let eA := (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv
  constructor
  · intro hy
    have h0 : infProjLinear F H S (eB y).1 = 0 := by
      rw [← degreeZeroToInfPlaces_coe, hy, map_zero]
    have hdec := decomp_places F H S (eB y).1
    rw [h0, MonoidAlgebra.mapDomain_zero, add_zero] at hdec
    have hmem : (MonoidAlgebra.basis _ ℤ).sumCoords (finProjLinear F H S (eB y).1) = 0 := by
      rw [← sumCoords_mapDomain (placesIncl F H S), ← hdec]
      exact (TauCeti.mem_augmentationSubrepresentation_iff).1 (eB y).2
    refine ⟨eA.symm ⟨_, (TauCeti.mem_augmentationSubrepresentation_iff).2 hmem⟩, eB.injective (Subtype.ext ?_)⟩
    rw [degZeroIncl_coe, LinearEquiv.apply_symm_apply]; exact hdec.symm
  · rintro ⟨x, rfl⟩
    apply eY.injective
    rw [degreeZeroToInfPlaces_coe, degZeroIncl_coe, infProjLinear_mapDomain_placesIncl, map_zero]

end Lib.BrumerStark.DyadicRW
