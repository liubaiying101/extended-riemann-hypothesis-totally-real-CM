module

public import Lib.BrumerStark.RitterWeiss.GlobalBottomComponents
public import Lib.BrumerStark.RitterWeiss.GlobalSmoothSplitIso
import Lib.BrumerStark.RitterWeiss.CoindTriviality
import Mathlib.Tactic.Lemma
import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi

/-!
# Top Comparison Diagram `0 → J_{S,T} → V → W → 0` and DK Lemma A.1

Constructs the cohomologically trivial module `V = V₀ ⊞ J_rest` fitting into the short exact
sequence `0 → J_{S,T} → V → W → 0` and the surjective local-to-global morphism `θ : V ⟶ 𝔒`
(Dasgupta–Kakde, *Ann. of Math.* **197** (2023), Appendix A, Lemma A.1 and eq. (136)).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Local splitting module factor `V_w` at each `i ∈ InfinitePlace F ⊕ S'` as a `Rep ℤ D_i`. -/
abbrev smoothVLoc (S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') : Rep ℤ (placeDecomp F H S' wInf wFin i) :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      Rep.res (InfinitePlace.decompositionHom v (wInf v).1)
        (infiniteLocalSplittingModule (F := F) (H := H) v (wInf v).1)
  | .inr v =>
      letI := (wFin v.1).2
      Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
        (localSplittingModule (F := F) (H := H) v.1 (wFin v.1).1)

/-- Product of coinduced local splitting modules over `InfinitePlace F ⊕ S'`. -/
abbrev smoothV0 (S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Rep ℤ (GalG F H) :=
  Rep.pi fun i : InfinitePlace F ⊕ S' ↦
    Rep.coind (placeDecomp F H S' wInf wFin i).subtype (smoothVLoc F H S' wInf wFin i)

/-- The global cohomologically trivial module `V = V₀ ⊞ J_rest`. -/
abbrev smoothV (T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Rep ℤ (GalG F H) :=
  smoothV0 F H S' wInf wFin ⊞ smoothJRest F H T S' wFin

open Classical in
/-- Local inclusion `J_{S₀, w} ⟶ V_w` at each `i ∈ InfinitePlace F ⊕ S'`. -/
def smoothJLocToVLoc (S₀ S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothJLoc F H S₀ S' wInf wFin i ⟶ smoothVLoc F H S' wInf wFin i :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      (Rep.resFunctor (InfinitePlace.decompositionHom v (wInf v).1)).map
        (Rep.splittingModuleIncl (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
          (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1))
  | .inr v =>
      letI := (wFin v.1).2
      if hv : v.1 ∈ S₀ then
        (eqToHom (by simp [smoothJLoc, hv]; rfl)) ≫
          (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
              (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
      else
        (eqToHom (by simp [smoothJLoc, hv])) ≫
          (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)

open Classical in
/-- Local projection `V_w ⟶ W_w` at each `i ∈ InfinitePlace F ⊕ S'`. -/
def smoothVLocToWLoc (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothVLoc F H S' wInf wFin i ⟶ smoothWLoc F H S S' wInf wFin i :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      (Rep.resFunctor (InfinitePlace.decompositionHom v (wInf v).1)).map
        (Rep.splittingModuleProj (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
          (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1))
  | .inr v =>
      letI := (wFin v.1).2
      if hv : v.1 ∈ S then
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
              (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)) ≫
          (eqToHom (by simp [smoothWLoc, hv]))
      else
        let π : localSplittingModule (F := F) (H := H) v.1 (wFin v.1).1 ⟶
            localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1 :=
          cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map π ≫
          (eqToHom (by simp [smoothWLoc, hv]))

private lemma smoothJVWLoc_comp_zero (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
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

private lemma splittingModule_shortExact {G : Type} [Group G] (A : Rep ℤ G) (u : groupCohomology A 2) :
    (ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).ShortExact := by
  simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A u

private lemma smoothJVWLoc_shortExact (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    (ShortComplex.mk (smoothJLocToVLoc F H S S' wInf wFin i)
      (smoothVLocToWLoc F H S S' wInf wFin i)
      (smoothJVWLoc_comp_zero F H S S' wInf wFin i)).ShortExact := by
  classical
  cases i with
  | inl v =>
    have := infPlaceOver_liesOver F H (wInf v)
    let SC := ShortComplex.mk
      (Rep.splittingModuleIncl (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1) (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1))
      (Rep.splittingModuleProj (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1) (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1))
      (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)
    exact ShortComplex.shortExact_of_iso (show SC.map (Rep.resFunctor _) ≅ ShortComplex.mk
        (smoothJLocToVLoc F H S S' wInf wFin (.inl v)) (smoothVLocToWLoc F H S S' wInf wFin (.inl v))
        (smoothJVWLoc_comp_zero F H S S' wInf wFin (.inl v)) from
      ShortComplex.isoMk (eqToIso rfl) (Iso.refl _) (eqToIso rfl)
        (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl)
        (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl))
      (shortExact_res (InfinitePlace.decompositionHom v (wInf v).1) SC (splittingModule_shortExact _ _))
  | inr v =>
    have := (wFin v.1).2
    by_cases hv : v.1 ∈ S
    · let SC := ShortComplex.mk
        (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
        (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
        (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)
      exact ShortComplex.shortExact_of_iso (show SC.map (Rep.resFunctor _) ≅ ShortComplex.mk
          (smoothJLocToVLoc F H S S' wInf wFin (.inr v)) (smoothVLocToWLoc F H S S' wInf wFin (.inr v))
          (smoothJVWLoc_comp_zero F H S S' wInf wFin (.inr v)) from
        ShortComplex.isoMk (eqToIso (by simp [SC, smoothJLoc, hv]; rfl)).symm (Iso.refl _)
          (eqToIso (by simp [SC, smoothWLoc, hv]))
          (by simp [SC, smoothJLocToVLoc, hv]) (by simp [SC, smoothVLocToWLoc, hv]))
        (shortExact_res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) SC (splittingModule_shortExact _ _))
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

private lemma restToSmoothSIdeles_comp_ideleClass_indep
    (S₀ S₁ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    restToSmoothSIdeles F H S₀ T S' wFin ≫ smoothIdelesToIdeleClassAux F H S₀ T =
      restToSmoothSIdeles F H S₁ T S' wFin ≫ smoothIdelesToIdeleClassAux F H S₁ T :=
  Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl

private lemma isZero_res_smoothV (T S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hSS' : S ⊆ S')
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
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
      let : Fintype ((wInf v).1.Completion ≃ₐ[v.Completion] (wInf v).1.Completion) := Fintype.ofEquiv _ (Equiv.ofBijective f hbij)
      exact isZero_res_res_of_bijective f hbij _ (fun S₁ _ k₁ ↦ isZero_tateCohomology_res_infiniteLocalSplittingModule (F := F) (H := H) v (wInf v).1 S₁ k₁) U₃ k₃
    | inr v =>
      have := (wFin v.1).2
      let f := HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1
      let hbij : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
        HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
      let : Fintype ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) := Fintype.ofEquiv _ (Equiv.ofBijective f hbij)
      exact isZero_res_res_of_bijective f hbij _ (fun S₁ _ k₁ ↦ isZero_tateCohomology_res_localSplittingModule (F := F) (H := H) v.1 (wFin v.1).1 S₁ k₁) U₃ k₃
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
    let : Fintype ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) := Fintype.ofEquiv _ (Equiv.ofBijective f hbij)
    exact isZero_res_res_of_bijective f hbij _ (fun S₁ _ k₁ ↦ isZero_res_unitFiltration F H v.1 (wFin v.1).1 (expOf F H T wFin v.1) S₁ k₁) U₃ k₃

/-- Assembles the top comparison diagram `0 → J_{S,T} → V → W → 0` and surjective local-to-global
morphism `θ : V ⟶ 𝔒` (DK Lemma A.1 and eq. (136)). -/
theorem exists_topDiagram (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hSS' : S ⊆ S') (hS'T : Disjoint S' T) (hray : rayClassSubgroupS F H S' T = ⊤)
    (hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    ∃ (V : Rep ℤ (GalG F H)) (jToV : smoothIdelesRepAux F H S T ⟶ V)
      (vToW : V ⟶ smoothW F H S S' wInf wFin) (jToV_comp_vToW : jToV ≫ vToW = 0)
      (θ : V ⟶ globalSplittingModule F H),
      (ShortComplex.mk jToV vToW jToV_comp_vToW).ShortExact ∧
      jToV ≫ θ = smoothIdelesToIdeleClassAux F H S T ≫ Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H) ∧
      vToW ≫ smoothθW F H S S' wInf wFin = θ ≫ Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) ∧
      Epi θ ∧ ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ), IsZero (tateCohomology (Rep.res U.subtype V) n) := by
  classical
  let D := placeDecomp F H S' wInf wFin
  let V := smoothV F H T S' wInf wFin
  let j0ToV0 (S₀ : Finset (HeightOneSpectrum (𝓞 F))) : smoothJ0 F H S₀ S' wInf wFin ⟶ smoothV0 F H S' wInf wFin :=
    Rep.piMap fun i ↦ (Rep.coindFunctor ℤ (D i).subtype).map (smoothJLocToVLoc F H S₀ S' wInf wFin i)
  let v0ToW : smoothV0 F H S' wInf wFin ⟶ smoothW F H S S' wInf wFin :=
    Rep.piMap fun i ↦ (Rep.coindFunctor ℤ (D i).subtype).map (smoothVLocToWLoc F H S S' wInf wFin i)
  have hjv0 : j0ToV0 S ≫ v0ToW = 0 := Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ by
    rw [rep_hom_comp_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply]
    change ((Rep.coindFunctor ℤ (D i).subtype).map (smoothJLocToVLoc F H S S' wInf wFin i) ≫
      (Rep.coindFunctor ℤ (D i).subtype).map (smoothVLocToWLoc F H S S' wInf wFin i)).hom (x i) = 0
    rw [← CategoryTheory.Functor.map_comp, smoothJVWLoc_comp_zero, CategoryTheory.Functor.map_zero]; rfl
  have hSE0 : (ShortComplex.mk (j0ToV0 S) v0ToW hjv0).ShortExact := shortExact_pi F H _ _ _ _ _
    (fun i ↦ by rw [← CategoryTheory.Functor.map_comp, smoothJVWLoc_comp_zero, CategoryTheory.Functor.map_zero])
    (fun i ↦ shortExact_coind F H _ (smoothJVWLoc_shortExact F H S S' wInf wFin i))
  let jToV_of (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (hS₀S' : S₀ ⊆ S') : smoothIdelesRepAux F H S₀ T ⟶ V :=
    (smoothIdelesDecompIso F H S₀ T S' hS₀S' hS'T wInf wFin).hom ≫ biprod.map (j0ToV0 S₀) (𝟙 (smoothJRest F H T S' wFin))
  let jToV := jToV_of S hSS'
  let vToW : V ⟶ smoothW F H S S' wInf wFin := biprod.fst ≫ v0ToW
  have hjvw : jToV ≫ vToW = 0 := by
    dsimp only [jToV, jToV_of, vToW]; rw [Category.assoc, biprod.map_fst_assoc, hjv0, comp_zero, comp_zero]
  have hSE : (ShortComplex.mk jToV vToW hjvw).ShortExact :=
    ShortComplex.shortExact_of_iso
      (show ShortComplex.mk (biprod.map (j0ToV0 S) (𝟙 (smoothJRest F H T S' wFin))) vToW _ ≅
          ShortComplex.mk jToV vToW hjvw from
        ShortComplex.isoMk (smoothIdelesDecompIso F H S T S' hSS' hS'T wInf wFin).symm
          (Iso.refl _) (Iso.refl _) (by simp [jToV, jToV_of]) (by simp [vToW]))
      (shortExact_biprodLeft F H hSE0)
  have hψ_ex (i : InfinitePlace F ⊕ S') :
      ∃ ψ : smoothVLoc F H S' wInf wFin i ⟶ Rep.res (D i).subtype (globalSplittingModule F H),
        (∀ (S₀ : Finset (HeightOneSpectrum (𝓞 F))),
          smoothJLocToVLoc F H S₀ S' wInf wFin i ≫ ψ =
            smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i ≫
              (Rep.resFunctor (D i).subtype).map
                (smoothIdelesToIdeleClassAux F H S₀ T ≫ Rep.splittingModuleIncl _ _)) ∧
        ψ ≫ (Rep.resFunctor (D i).subtype).map (Rep.splittingModuleProj _ _) =
          smoothVLocToWLoc F H S S' wInf wFin i ≫ smoothθWLoc F H S S' wInf wFin i := by
    cases i with
    | inl v =>
      have := infPlaceOver_liesOver F H (wInf v)
      obtain ⟨ψ, hinc, hproj⟩ := exists_infiniteLocalToGlobalSplittingMap (F := F) (H := H) v (wInf v).1
      refine ⟨ψ, fun S₀ ↦ ?_, hproj⟩
      rw [Functor.map_comp, ← Category.assoc]
      exact hinc.trans (congrArg (· ≫ _) (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl))
    | inr v =>
      have := (wFin v.1).2
      obtain ⟨ψ, hinc, hproj⟩ := exists_localToGlobalSplittingMap (F := F) (H := H) v.1 (wFin v.1).1
      refine ⟨ψ, fun S₀ ↦ ?_, ?_⟩
      · by_cases hv : v.1 ∈ S₀
        · simp only [smoothJLocToVLoc, smoothLocToSmooth, hv, ↓reduceDIte, Category.assoc]
          rw [show Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ =
              (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map _ from rfl, hinc]
          congr 1
        · simp only [smoothJLocToVLoc, smoothLocToSmooth, hv, ↓reduceDIte, Category.assoc]
          have hl : (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
              (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1) ≫ ψ =
              (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
                (unitFiltrationZeroIncl (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H)) ≫
                localUnitsToIdeleClass v.1 (wFin v.1).1 ≫
                (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal).subtype).map
                  (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) := by
            rw [localIntegralUnitsToSplitting, CategoryTheory.Functor.map_comp, Category.assoc, hinc]
          rw [show Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ =
              (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map _ from rfl, hl]
          congr 1; refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦
            congrArg (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom <|
              congrArg (idelesToIdeleClass F H).hom <|
                congrArg (fun u : ((wFin v.1).1.adicCompletion H)ˣ ↦
                    Additive.ofMul (IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v.1).1 u))
                  (congrArg Additive.toMul (unitFiltrationZeroIncl_apply
                    (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) x))
      · by_cases hv : v.1 ∈ S
        · simp only [smoothVLocToWLoc, smoothθWLoc, hv, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; exact hproj
        · simp only [smoothVLocToWLoc, smoothθWLoc, hv, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          refine hproj.trans (Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_)
          have hπ := ConcreteCategory.congr_hom (cokernel.π_desc (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)
            (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
            (by rw [localIntegralUnitsToSplitting, Category.assoc, Rep.splittingModuleIncl_comp_splittingModuleProj, comp_zero])) x
          exact congrArg (resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ _).hom hπ.symm
  choose ψ hψJ hψW using hψ_ex
  let θ0 : smoothV0 F H S' wInf wFin ⟶ globalSplittingModule F H := sumPi F H _ fun i ↦ coindCounit F H (ψ i)
  let θRest : smoothJRest F H T S' wFin ⟶ globalSplittingModule F H :=
    restToSmoothSIdeles F H S T S' wFin ≫ smoothIdelesToIdeleClassAux F H S T ≫ Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  let θ : V ⟶ globalSplittingModule F H := biprod.desc θ0 θRest
  have hcommJ (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (hS₀S' : S₀ ⊆ S') :
      jToV_of S₀ hS₀S' ≫ θ = smoothIdelesToIdeleClassAux F H S₀ T ≫ Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H) := by
    let eJ := smoothIdelesDecompIso F H S₀ T S' hS₀S' hS'T wInf wFin
    have hinv : biprod.map (j0ToV0 S₀) (𝟙 (smoothJRest F H T S' wFin)) ≫ θ =
        eJ.inv ≫ smoothIdelesToIdeleClassAux F H S₀ T ≫ Rep.splittingModuleIncl _ _ := by
      refine biprod.hom_ext' _ _ ?_ ?_
      · simp only [θ, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, eJ, smoothIdelesDecompIso, θ0, j0ToV0, smoothInvJ0, sumPi, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, coindCounit_precomp, hψJ i S₀, coindCounit_naturality, Category.assoc]
      · simp only [θ, biprod.inr_map_assoc, Category.id_comp, biprod.inr_desc, biprod.inr_desc_assoc, eJ, smoothIdelesDecompIso, θRest]
        rw [← Category.assoc, restToSmoothSIdeles_comp_ideleClass_indep F H S S₀ T S' wFin, Category.assoc]
    dsimp only [jToV_of]; rw [Category.assoc, hinv, Iso.hom_inv_id_assoc]
  have hcommW : vToW ≫ smoothθW F H S S' wInf wFin = θ ≫ Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [vToW, θ, Category.assoc, biprod.inl_fst_assoc, biprod.inl_desc_assoc, smoothθW, θ0, v0ToW, sumPi, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, coindCounit_precomp, ← hψW i, coindCounit_naturality]
    · simp only [vToW, θ, θRest, biprod.inr_fst_assoc, zero_comp, biprod.inr_desc_assoc, Category.assoc, Rep.splittingModuleIncl_comp_splittingModuleProj, comp_zero]
  have hepi_θ : Epi θ := (Rep.epi_iff_surjective θ).2 fun x ↦ by
    obtain ⟨w₀, hw₀⟩ := (Rep.epi_iff_surjective (smoothθW F H S S' wInf wFin)).1 (epi_smoothθW F H S S' hcov wInf wFin) ((Rep.splittingModuleProj _ _).hom x)
    obtain ⟨y₁, hy₁⟩ := (Rep.epi_iff_surjective vToW).1 hSE.epi_g w₀
    have hpx : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom (x - θ.hom y₁) = 0 := by
      rw [map_sub, sub_eq_zero, ← rep_hom_comp_apply, ← hcommW, rep_hom_comp_apply, hy₁, hw₀]
    obtain ⟨c, hc⟩ := ((Rep.exact_iff_function_exact _).1 (splittingModule_shortExact (ideleClassRep F H) (globalFundamentalClass F H)).exact (x - θ.hom y₁)).1 hpx
    change (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c = x - θ.hom y₁ at hc
    obtain ⟨z', hz'⟩ := smoothIdelesToIdeleClassAux_surjective_of_rayClassSubgroupS F H S' T hray c
    refine ⟨y₁ + (jToV_of S' Finset.Subset.rfl).hom z', ?_⟩
    rw [map_add, ← rep_hom_comp_apply, hcommJ S' Finset.Subset.rfl, rep_hom_comp_apply, hz', hc, add_sub_cancel]
  exact ⟨V, jToV, vToW, hjvw, θ, hSE, hcommJ S hSS', hcommW, hepi_θ,
    isZero_res_smoothV F H T S S' hSS' hS_ram wInf wFin⟩

end Lib.BrumerStark.RitterWeiss
