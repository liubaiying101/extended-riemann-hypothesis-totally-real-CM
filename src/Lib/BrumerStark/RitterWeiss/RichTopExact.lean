module

public import Lib.BrumerStark.RitterWeiss.RichDefs
import Lib.BrumerStark.RitterWeiss.CoindTriviality
import Mathlib.Tactic.Lemma
import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi

/-!
# Exactness and Cohomological Triviality for the Enriched Top Diagram

Auxiliary results for `RichTop`: local and global short exactness of the `J → V → W` rows
(`smoothJVWLoc_shortExact`, `richJVW_shortExact`) and cohomological triviality of the restrictions
of `smoothV` (`isZero_res_smoothV_rich`), as used in DK Appendix A, Lemma A.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

private lemma smoothJVWLoc_comp_zero (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothJLocToVLoc F H S S' wInf wFin i ≫ smoothVLocToWLoc F H S S' wInf wFin i = 0 := by
  classical
  cases i with
  | inl v =>
    have := infPlaceOver_liesOver F H (wInf v)
    refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
    exact ConcreteCategory.congr_hom (Rep.splittingModuleIncl_comp_splittingModuleProj
      (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
      (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1)) x
  | inr v =>
    have := (wFin v.1).2
    by_cases hv : v.1 ∈ S
    · have h0 : (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)) ≫
          (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)) = 0 := by
        rw [← CategoryTheory.Functor.map_comp, Rep.splittingModuleIncl_comp_splittingModuleProj,
          CategoryTheory.Functor.map_zero]
      simp only [smoothJLocToVLoc, smoothVLocToWLoc, hv, ↓reduceDIte]
      rw [Category.assoc, show Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ ≫
          Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ ≫ eqToHom _ = 0 by
        rw [← Category.assoc, show Rep.resMap _ _ ≫ Rep.resMap _ _ = 0 from h0, zero_comp], comp_zero]
    · let e1 : smoothJLoc F H S S' wInf wFin (.inr v) ⟶
          Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
            (localIntegralUnitsRep (F := F) (H := H) v.1 (wFin v.1).1) :=
        eqToHom (by simp [smoothJLoc, hv])
      let e2 : Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
          (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) ⟶
          smoothWLoc F H S S' wInf wFin (.inr v) :=
        eqToHom (by simp [smoothWLoc, hv])
      refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
      simp only [smoothJLocToVLoc, smoothVLocToWLoc, hv, ↓reduceDIte]
      change e2.hom ((cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)).hom
        ((localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1).hom (e1.hom x))) = 0
      rw [← rep_hom_comp_apply, cokernel.condition]; exact map_zero e2.hom

lemma richTop_splittingModule_shortExact {G : Type} [Group G] (A : Rep ℤ G)
    (u : groupCohomology A 2) :
    (ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).ShortExact := by
  simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A u

private lemma smoothJVWLoc_shortExact (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    (ShortComplex.mk (smoothJLocToVLoc F H S S' wInf wFin i)
      (smoothVLocToWLoc F H S S' wInf wFin i)
      (smoothJVWLoc_comp_zero F H S S' wInf wFin i)).ShortExact := by
  classical
  cases i with
  | inl v =>
    have := infPlaceOver_liesOver F H (wInf v)
    let SC := ShortComplex.mk
      (Rep.splittingModuleIncl (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
        (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1))
      (Rep.splittingModuleProj (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
        (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1))
      (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)
    exact ShortComplex.shortExact_of_iso (show SC.map (Rep.resFunctor _) ≅ ShortComplex.mk
        (smoothJLocToVLoc F H S S' wInf wFin (.inl v)) (smoothVLocToWLoc F H S S' wInf wFin (.inl v))
        (smoothJVWLoc_comp_zero F H S S' wInf wFin (.inl v)) from
      ShortComplex.isoMk (eqToIso rfl) (Iso.refl _) (eqToIso rfl)
        (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl)
        (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl))
      (shortExact_res (InfinitePlace.decompositionHom v (wInf v).1) SC (richTop_splittingModule_shortExact _ _))
  | inr v =>
    have := (wFin v.1).2
    by_cases hv : v.1 ∈ S
    · let SC := ShortComplex.mk
        (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
          (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
        (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
          (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
        (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)
      exact ShortComplex.shortExact_of_iso (show SC.map (Rep.resFunctor _) ≅ ShortComplex.mk
          (smoothJLocToVLoc F H S S' wInf wFin (.inr v)) (smoothVLocToWLoc F H S S' wInf wFin (.inr v))
          (smoothJVWLoc_comp_zero F H S S' wInf wFin (.inr v)) from
        ShortComplex.isoMk (eqToIso (by simp [SC, smoothJLoc, hv]; rfl)).symm (Iso.refl _)
          (eqToIso (by simp [SC, smoothWLoc, hv]))
          (by simp [SC, smoothJLocToVLoc, hv]) (by simp [SC, smoothVLocToWLoc, hv]))
        (shortExact_res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) SC (richTop_splittingModule_shortExact _ _))
    · let SC := ShortComplex.mk (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)
        (cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)) (cokernel.condition _)
      exact ShortComplex.shortExact_of_iso (show SC.map (Rep.resFunctor _) ≅ ShortComplex.mk
          (smoothJLocToVLoc F H S S' wInf wFin (.inr v)) (smoothVLocToWLoc F H S S' wInf wFin (.inr v))
          (smoothJVWLoc_comp_zero F H S S' wInf wFin (.inr v)) from
        ShortComplex.isoMk (eqToIso (by simp [SC, smoothJLoc, hv])).symm (Iso.refl _)
          (eqToIso (by simp [SC, smoothWLoc, hv]; rfl))
          (by simp [SC, smoothJLocToVLoc, hv]) (by simp [SC, smoothVLocToWLoc, hv]; rfl))
        (shortExact_res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) SC
          (localUnramifiedQuotSES_shortExact (F := F) (H := H) v.1 (wFin v.1).1))

lemma richJVW_shortExact (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS₀S' : S₀ ⊆ S') (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    ∃ h0 : richJToV F H S₀ T S' hS₀S' hS'T wInf wFin ≫
        richVToW F H S₀ T S' wInf wFin = 0,
      (ShortComplex.mk (richJToV F H S₀ T S' hS₀S' hS'T wInf wFin)
        (richVToW F H S₀ T S' wInf wFin) h0).ShortExact := by
  classical
  let D := placeDecomp F H S' wInf wFin
  let j0ToV0 : smoothJ0 F H S₀ S' wInf wFin ⟶ smoothV0 F H S' wInf wFin :=
    Rep.piMap fun i ↦ (Rep.coindFunctor ℤ (D i).subtype).map (smoothJLocToVLoc F H S₀ S' wInf wFin i)
  have hjv0 : j0ToV0 ≫ richV0ToW F H S₀ S' wInf wFin = 0 :=
    Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ by
      dsimp only [richV0ToW, j0ToV0]
      rw [rep_hom_comp_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply]
      change ((Rep.coindFunctor ℤ (D i).subtype).map (smoothJLocToVLoc F H S₀ S' wInf wFin i) ≫
        (Rep.coindFunctor ℤ (D i).subtype).map (smoothVLocToWLoc F H S₀ S' wInf wFin i)).hom (x i) = 0
      rw [← CategoryTheory.Functor.map_comp, smoothJVWLoc_comp_zero, CategoryTheory.Functor.map_zero]; rfl
  have hSE0 : (ShortComplex.mk j0ToV0 (richV0ToW F H S₀ S' wInf wFin) hjv0).ShortExact :=
    shortExact_pi F H _ _ _ _ _
      (fun i ↦ by rw [← CategoryTheory.Functor.map_comp, smoothJVWLoc_comp_zero, CategoryTheory.Functor.map_zero])
      (fun i ↦ shortExact_coind F H _ (smoothJVWLoc_shortExact F H S₀ S' wInf wFin i))
  have hjvw : richJToV F H S₀ T S' hS₀S' hS'T wInf wFin ≫
      richVToW F H S₀ T S' wInf wFin = 0 := by
    dsimp only [richJToV, richVToW]
    rw [Category.assoc, biprod.map_fst_assoc, hjv0, comp_zero, comp_zero]
  refine ⟨hjvw, ShortComplex.shortExact_of_iso
    (show ShortComplex.mk (biprod.map j0ToV0 (𝟙 (smoothJRest F H T S' wFin)))
        (richVToW F H S₀ T S' wInf wFin) _ ≅
        ShortComplex.mk (richJToV F H S₀ T S' hS₀S' hS'T wInf wFin)
          (richVToW F H S₀ T S' wInf wFin) hjvw from
      ShortComplex.isoMk (smoothIdelesDecompIso F H S₀ T S' hS₀S' hS'T wInf wFin).symm
        (Iso.refl _) (Iso.refl _) (by simp [richJToV, j0ToV0]) (by simp [richVToW]))
    (shortExact_biprodLeft F H hSE0)⟩

/-- Cohomological triviality of `smoothV F H T S' wInf wFin` on every subgroup of `Gal(H/F)`. -/
theorem isZero_res_smoothV_rich (T S S' : Finset (HeightOneSpectrum (𝓞 F))) (hSS' : S ⊆ S')
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ) :
    IsZero (tateCohomology (Rep.res U.subtype (smoothV F H T S' wInf wFin)) n) := by
  classical
  refine (TauCeti.TateCohomology.isZero_res_pi (Bool.rec (smoothV0 F H S' wInf wFin)
      (smoothJRest F H T S' wFin)) ?_ U n).of_iso
    ((tateCohomologyFunctor n).mapIso ((Rep.resFunctor U.subtype).mapIso
      (biprodIsoPi F H (smoothV0 F H S' wInf wFin) (smoothJRest F H T S' wFin))))
  intro b U' _ m
  cases b with
  | false =>
    refine TauCeti.TateCohomology.isZero_res_pi _ (fun i U'' _ k ↦ ?_) U' m
    refine isZero_res_coind_of_isZero_res (placeDecomp F H S' wInf wFin i)
      (smoothVLoc F H S' wInf wFin i) (fun U₃ _ k₃ ↦ ?_) U'' k
    let : Fintype (placeDecomp F H S' wInf wFin i) := Fintype.ofFinite _
    cases i with
    | inl v =>
      have := infPlaceOver_liesOver F H (wInf v)
      let f := InfinitePlace.decompositionHom v (wInf v).1
      let hbij : Function.Bijective f := ⟨InfinitePlace.decompositionHom_injective v (wInf v).1,
        InfinitePlace.decompositionHom_surjective v (wInf v).1⟩
      let : Fintype ((wInf v).1.Completion ≃ₐ[v.Completion] (wInf v).1.Completion) :=
        Fintype.ofEquiv _ (Equiv.ofBijective f hbij)
      exact isZero_res_res_of_bijective f hbij _ (fun S₁ _ k₁ ↦
        isZero_tateCohomology_res_infiniteLocalSplittingModule (F := F) (H := H) v (wInf v).1 S₁ k₁) U₃ k₃
    | inr v =>
      have := (wFin v.1).2
      let f := HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1
      let hbij : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
        HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
      let : Fintype ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) :=
        Fintype.ofEquiv _ (Equiv.ofBijective f hbij)
      exact isZero_res_res_of_bijective f hbij _ (fun S₁ _ k₁ ↦
        isZero_tateCohomology_res_localSplittingModule (F := F) (H := H) v.1 (wFin v.1).1 S₁ k₁) U₃ k₃
  | true =>
    refine TauCeti.TateCohomology.isZero_res_pi _ (fun v U'' _ k ↦ ?_) U' m
    have := (wFin v.1).2
    have hvS : v.1 ∉ S := fun hv ↦ v.2 (hSS' hv)
    have : Algebra.IsUnramifiedAt (𝓞 F) (wFin v.1).1.asIdeal :=
      TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v.1
        (TauCeti.NumberField.notMem_ramifiedSupport_of_isUnramifiedIn (hS_ram v.1 hvS)) (wFin v.1).1.asIdeal
    let e := semilocalUnitFiltrationCoindIso F H v.1 (wFin v.1).1 (expOf F H T wFin v.1)
    refine (isZero_res_coind_of_isZero_res _ _ (fun U₃ _ k₃ ↦ ?_) U'' k).of_iso
      ((tateCohomologyFunctor k).mapIso ((Rep.resFunctor U''.subtype).mapIso e))
    let f := HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1
    let hbij : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
      HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
    let : Fintype (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal) := Fintype.ofFinite _
    let : Fintype ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) :=
      Fintype.ofEquiv _ (Equiv.ofBijective f hbij)
    exact isZero_res_res_of_bijective f hbij _
      (fun S₁ _ k₁ ↦ isZero_res_unitFiltration F H v.1 (wFin v.1).1 (expOf F H T wFin v.1) S₁ k₁) U₃ k₃

end Lib.BrumerStark.RitterWeiss
