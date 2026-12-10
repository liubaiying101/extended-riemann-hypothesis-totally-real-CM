module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.DyadicRW.DyRichDefs
import Mathlib.Tactic.Lemma

/-!
# Enriched Top Ritter–Weiss Diagram (`RichTopData`), part 1 (port of `RitterWeiss.RichTop`)

The structure `RichTopData F H S T C`, parameterized by a `DyadicPlaceChoice` `C` supplying `wFin`
and `ψFin`, and the exactness of the local rows.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Enriched top comparison diagram data for `(H/F, S, T)` exposing `S'`, `wInf`, `wFin`, `ψInf`,
`ψFin`, and the exactness/commutativity of `richJToV`, `richVToW`, and `richθ`. -/
structure RichTopData (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H) where
  S' : Finset (HeightOneSpectrum (𝓞 F))
  hSS' : S ⊆ S'
  hS'T : Disjoint S' T
  hray : rayClassSubgroupS F H S' T = ⊤
  hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
    w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal
  wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v
  ψInf : ∀ v : InfinitePlace F,
    letI := infPlaceOver_liesOver F H (wInf v)
    Rep.res (InfinitePlace.decompositionHom v (wInf v).1)
      (infiniteLocalSplittingModule (F := F) (H := H) v (wInf v).1) ⟶
    Rep.res (MulAction.stabilizer (GalG F H) (wInf v).1).subtype (globalSplittingModule F H)
  ψInf_incl : ∀ v : InfinitePlace F, letI := infPlaceOver_liesOver F H (wInf v)
    (Rep.resFunctor (InfinitePlace.decompositionHom v (wInf v).1)).map
      (Rep.splittingModuleIncl (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
        (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1)) ≫ ψInf v =
    infiniteLocalUnitsToIdeleClass (F := F) (H := H) v (wInf v).1 ≫
      (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wInf v).1).subtype).map
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
  ψInf_proj : ∀ v : InfinitePlace F, letI := infPlaceOver_liesOver F H (wInf v)
    ψInf v ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wInf v).1).subtype).map
      (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)) =
    (Rep.resFunctor (InfinitePlace.decompositionHom v (wInf v).1)).map
      (Rep.splittingModuleProj (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
        (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1)) ≫
      resAugIdealMapOfBijective (InfinitePlace.decompositionHom v (wInf v).1)
        ⟨InfinitePlace.decompositionHom_injective v (wInf v).1,
          InfinitePlace.decompositionHom_surjective v (wInf v).1⟩
        (MulAction.stabilizer (GalG F H) (wInf v).1).subtype
  jToV_comp_vToW : richJToV F H S T S' hSS' hS'T wInf C.wFin ≫ richVToW F H S T S' wInf C.wFin = 0
  rowJVW_shortExact : (ShortComplex.mk (richJToV F H S T S' hSS' hS'T wInf C.wFin)
      (richVToW F H S T S' wInf C.wFin) jToV_comp_vToW).ShortExact
  j'ToV_comp_vToW' : richJToV F H S' T S' Finset.Subset.rfl hS'T wInf C.wFin ≫
    richVToW F H S' T S' wInf C.wFin = 0
  rowJVW'_shortExact : (ShortComplex.mk (richJToV F H S' T S' Finset.Subset.rfl hS'T wInf C.wFin)
      (richVToW F H S' T S' wInf C.wFin) j'ToV_comp_vToW').ShortExact
  comm_J : ∀ (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (hS₀S' : S₀ ⊆ S'),
    richJToV F H S₀ T S' hS₀S' hS'T wInf C.wFin ≫ richθ F H S T S' wInf C.wFin ψInf C.ψ =
      smoothIdelesToIdeleClassAux F H S₀ T ≫
        Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  comm_W : richVToW F H S T S' wInf C.wFin ≫ smoothθW F H S S' wInf C.wFin =
    richθ F H S T S' wInf C.wFin ψInf C.ψ ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  comm_W' : richVToW F H S' T S' wInf C.wFin ≫ smoothθW F H S' S' wInf C.wFin =
    richθ F H S T S' wInf C.wFin ψInf C.ψ ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  epi_θ : Epi (richθ F H S T S' wInf C.wFin ψInf C.ψ)
  ct_V : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
    IsZero (tateCohomology (Rep.res U.subtype (smoothV F H T S' wInf C.wFin)) n)

lemma dyr_smoothJVWLoc_comp_zero (S S' : Finset (HeightOneSpectrum (𝓞 F)))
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

lemma dyr_splittingModule_shortExact {G : Type} [Group G] (A : Rep ℤ G)
    (u : groupCohomology A 2) :
    (ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).ShortExact := by
  simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A u

lemma dyr_smoothJVWLoc_shortExact (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    (ShortComplex.mk (smoothJLocToVLoc F H S S' wInf wFin i)
      (smoothVLocToWLoc F H S S' wInf wFin i)
      (dyr_smoothJVWLoc_comp_zero F H S S' wInf wFin i)).ShortExact := by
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
        (dyr_smoothJVWLoc_comp_zero F H S S' wInf wFin (.inl v)) from
      ShortComplex.isoMk (eqToIso rfl) (Iso.refl _) (eqToIso rfl)
        (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl)
        (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl))
      (shortExact_res (InfinitePlace.decompositionHom v (wInf v).1) SC (dyr_splittingModule_shortExact _ _))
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
          (dyr_smoothJVWLoc_comp_zero F H S S' wInf wFin (.inr v)) from
        ShortComplex.isoMk (eqToIso (by simp [SC, smoothJLoc, hv]; rfl)).symm (Iso.refl _)
          (eqToIso (by simp [SC, smoothWLoc, hv]))
          (by simp [SC, smoothJLocToVLoc, hv]) (by simp [SC, smoothVLocToWLoc, hv]))
        (shortExact_res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) SC (dyr_splittingModule_shortExact _ _))
    · let SC := ShortComplex.mk (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)
        (cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)) (cokernel.condition _)
      exact ShortComplex.shortExact_of_iso (show SC.map (Rep.resFunctor _) ≅ ShortComplex.mk
          (smoothJLocToVLoc F H S S' wInf wFin (.inr v)) (smoothVLocToWLoc F H S S' wInf wFin (.inr v))
          (dyr_smoothJVWLoc_comp_zero F H S S' wInf wFin (.inr v)) from
        ShortComplex.isoMk (eqToIso (by simp [SC, smoothJLoc, hv])).symm (Iso.refl _)
          (eqToIso (by simp [SC, smoothWLoc, hv]; rfl))
          (by simp [SC, smoothJLocToVLoc, hv]) (by simp [SC, smoothVLocToWLoc, hv]; rfl))
        (shortExact_res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) SC
          (localUnramifiedQuotSES_shortExact (F := F) (H := H) v.1 (wFin v.1).1))

theorem richJVW_shortExact (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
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
      rw [← CategoryTheory.Functor.map_comp, dyr_smoothJVWLoc_comp_zero, CategoryTheory.Functor.map_zero]; rfl
  have hSE0 : (ShortComplex.mk j0ToV0 (richV0ToW F H S₀ S' wInf wFin) hjv0).ShortExact :=
    shortExact_pi F H _ _ _ _ _
      (fun i ↦ by rw [← CategoryTheory.Functor.map_comp, dyr_smoothJVWLoc_comp_zero, CategoryTheory.Functor.map_zero])
      (fun i ↦ shortExact_coind F H _ (dyr_smoothJVWLoc_shortExact F H S₀ S' wInf wFin i))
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


end Lib.BrumerStark.DyadicRW
