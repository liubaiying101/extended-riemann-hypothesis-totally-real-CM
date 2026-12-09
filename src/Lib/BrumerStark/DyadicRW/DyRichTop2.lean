module

public import Lib.BrumerStark.DyadicRW.DyRichTop1
import Lib.BrumerStark.RitterWeiss.CoindTriviality
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi

/-!
# Enriched Top Ritter–Weiss Diagram, part 2 (port of `RitterWeiss.RichTop`)

Cohomological triviality of `smoothV` and existence of `RichTopData F H S T C`.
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

/-- Existence of an enriched top comparison diagram for any disjoint finite `S, T` with `S`
containing all finite primes ramified in `H / F`. -/
theorem exists_richTopData (S T : Finset (HeightOneSpectrum (𝓞 F))) (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (C : DyadicPlaceChoice F H) :
    Nonempty (RichTopData F H S T C) := by
  classical
  obtain ⟨S', hSS', hS'T, hray, hcov⟩ := exists_auxiliaryPrimeSet_data F H S T hdisj
  have hexInf (v : InfinitePlace F) : ∃ w : InfinitePlace H, w.comap (algebraMap F H) = v :=
    NumberField.InfinitePlace.comap_surjective v
  let wInf (v : InfinitePlace F) : InfPlaceOver F H v := ⟨(hexInf v).choose, (hexInf v).choose_spec⟩
  choose ψInf hψInf_incl hψInf_proj using fun v ↦
    letI := infPlaceOver_liesOver F H (wInf v)
    exists_infiniteLocalToGlobalSplittingMap (F := F) (H := H) v (wInf v).1
  let wFin := C.wFin
  let ψFin := C.ψ
  have hψFin_proj := C.ψ_proj
  have hψFin_incl := C.ψ_incl
  obtain ⟨hjvw, hSE⟩ := richJVW_shortExact F H S T S' hSS' hS'T wInf wFin
  obtain ⟨hjvw', hSE'⟩ := richJVW_shortExact F H S' T S' Finset.Subset.rfl hS'T wInf wFin
  let ψLoc : ∀ i : InfinitePlace F ⊕ S', smoothVLoc F H S' wInf wFin i ⟶
      Rep.res (placeDecomp F H S' wInf wFin i).subtype (globalSplittingModule F H)
    | .inl v => ψInf v
    | .inr v => ψFin v.1
  have hψJ (i : InfinitePlace F ⊕ S') (S₀ : Finset (HeightOneSpectrum (𝓞 F))) :
      smoothJLocToVLoc F H S₀ S' wInf wFin i ≫ ψLoc i =
        smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i ≫
          (Rep.resFunctor (placeDecomp F H S' wInf wFin i).subtype).map
            (smoothIdelesToIdeleClassAux F H S₀ T ≫ Rep.splittingModuleIncl _ _) := by
    cases i with
    | inl v =>
      have := infPlaceOver_liesOver F H (wInf v)
      rw [Functor.map_comp, ← Category.assoc]
      exact (hψInf_incl v).trans (congrArg (· ≫ _) (Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl))
    | inr v =>
      have := (wFin v.1).2
      by_cases hv : v.1 ∈ S₀
      · simp only [smoothJLocToVLoc, smoothLocToSmooth, hv, ↓reduceDIte, Category.assoc]
        rw [show Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ =
            (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map _ from rfl,
          hψFin_incl v.1]
        congr 1
      · simp only [smoothJLocToVLoc, smoothLocToSmooth, hv, ↓reduceDIte, Category.assoc]
        have hl : (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1) ≫ ψFin v.1 =
            (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
              (unitFiltrationZeroIncl (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H)) ≫
              localUnitsToIdeleClass v.1 (wFin v.1).1 ≫
              (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal).subtype).map
                (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) := by
          rw [localIntegralUnitsToSplitting, CategoryTheory.Functor.map_comp, Category.assoc,
            hψFin_incl v.1]
        rw [show Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ =
            (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map _ from rfl, hl]
        congr 1; refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦
          congrArg (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom <|
            congrArg (idelesToIdeleClass F H).hom <|
              congrArg (fun u : ((wFin v.1).1.adicCompletion H)ˣ ↦
                  Additive.ofMul (IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v.1).1 u))
                (congrArg Additive.toMul (unitFiltrationZeroIncl_apply
                  (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) x))
  have hcomm_J : ∀ (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (hS₀S' : S₀ ⊆ S'),
      richJToV F H S₀ T S' hS₀S' hS'T wInf wFin ≫ richθ F H S T S' wInf wFin ψInf ψFin =
        smoothIdelesToIdeleClassAux F H S₀ T ≫
          Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H) := by
    intro S₀ hS₀S'
    let eJ := smoothIdelesDecompIso F H S₀ T S' hS₀S' hS'T wInf wFin
    have hinv : biprod.map (Rep.piMap fun i ↦
          (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
            (smoothJLocToVLoc F H S₀ S' wInf wFin i)) (𝟙 (smoothJRest F H T S' wFin)) ≫
        richθ F H S T S' wInf wFin ψInf ψFin =
        eJ.inv ≫ smoothIdelesToIdeleClassAux F H S₀ T ≫ Rep.splittingModuleIncl _ _ := by
      refine biprod.hom_ext' _ _ ?_ ?_
      · simp only [richθ, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, eJ,
          smoothIdelesDecompIso, smoothInvJ0, sumPi, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases i <;>
        · erw [← Category.assoc, Rep.piMap_piProj]
          rw [Category.assoc, coindCounit_precomp]
          first | exact (by rw [hψJ (.inl _) S₀, coindCounit_naturality, Category.assoc]; rfl) |
                  exact (by rw [hψJ (.inr _) S₀, coindCounit_naturality, Category.assoc]; rfl)
      · simp only [richθ, biprod.inr_map_assoc, Category.id_comp, biprod.inr_desc,
          biprod.inr_desc_assoc, eJ, smoothIdelesDecompIso]
        rw [← Category.assoc, show restToSmoothSIdeles F H S T S' wFin ≫
            smoothIdelesToIdeleClassAux F H S T =
            restToSmoothSIdeles F H S₀ T S' wFin ≫ smoothIdelesToIdeleClassAux F H S₀ T from
          Rep.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl, Category.assoc]
    dsimp only [richJToV]; rw [Category.assoc]
    exact (congrArg (_ ≫ ·) hinv).trans (Iso.hom_inv_id_assoc _ _)
  have hcomm_W_of (S₀ : Finset (HeightOneSpectrum (𝓞 F))) :
      richVToW F H S₀ T S' wInf wFin ≫ smoothθW F H S₀ S' wInf wFin =
        richθ F H S T S' wInf wFin ψInf ψFin ≫
          Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) := by
    have hψW (i : InfinitePlace F ⊕ S') :
        ψLoc i ≫ (Rep.resFunctor (placeDecomp F H S' wInf wFin i).subtype).map
            (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)) =
          smoothVLocToWLoc F H S₀ S' wInf wFin i ≫ smoothθWLoc F H S₀ S' wInf wFin i := by
      cases i with
      | inl v => exact hψInf_proj v
      | inr v =>
        have := (wFin v.1).2
        by_cases hv : v.1 ∈ S₀
        · simp only [smoothVLocToWLoc, smoothθWLoc, hv, ↓reduceDIte, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact hψFin_proj v.1
        · simp only [smoothVLocToWLoc, smoothθWLoc, hv, ↓reduceDIte, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          refine (hψFin_proj v.1).trans (Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_)
          have hπ := ConcreteCategory.congr_hom (cokernel.π_desc
            (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)
            (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
              (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
            (by rw [localIntegralUnitsToSplitting, Category.assoc,
              Rep.splittingModuleIncl_comp_splittingModuleProj, comp_zero])) x
          exact congrArg (resAugIdealMapOfBijective
            (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1) _ _).hom hπ.symm
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [richVToW, richθ, richV0ToW, smoothθW, Category.assoc, biprod.inl_fst_assoc,
        biprod.inl_desc_assoc, sumPi, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases i with
      | inl v =>
        rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, coindCounit_precomp, ← hψW (.inl v),
          coindCounit_naturality]
      | inr v =>
        rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, coindCounit_precomp, ← hψW (.inr v),
          coindCounit_naturality]
    · simp only [richVToW, richθ, biprod.inr_fst_assoc, zero_comp, biprod.inr_desc_assoc,
        Category.assoc, Rep.splittingModuleIncl_comp_splittingModuleProj, comp_zero]
  have hcomm_W : richVToW F H S T S' wInf wFin ≫ smoothθW F H S S' wInf wFin =
      richθ F H S T S' wInf wFin ψInf ψFin ≫
        Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) :=
    hcomm_W_of S
  have hcomm_W' : richVToW F H S' T S' wInf wFin ≫ smoothθW F H S' S' wInf wFin =
      richθ F H S T S' wInf wFin ψInf ψFin ≫
        Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) :=
    hcomm_W_of S'
  have hepi_θ : Epi (richθ F H S T S' wInf wFin ψInf ψFin) :=
    (Rep.epi_iff_surjective _).2 fun x ↦ by
      obtain ⟨w₀, hw₀⟩ := (Rep.epi_iff_surjective (smoothθW F H S S' wInf wFin)).1
        (epi_smoothθW F H S S' hcov wInf wFin) ((Rep.splittingModuleProj _ _).hom x)
      obtain ⟨y₁, hy₁⟩ := (Rep.epi_iff_surjective (richVToW F H S T S' wInf wFin)).1 hSE.epi_g w₀
      have hpx : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
          (x - (richθ F H S T S' wInf wFin ψInf ψFin).hom y₁) = 0 := by
        rw [map_sub, sub_eq_zero, ← rep_hom_comp_apply, ← hcomm_W, rep_hom_comp_apply, hy₁, hw₀]
      obtain ⟨c, hc⟩ := ((Rep.exact_iff_function_exact _).1
        (dyr_splittingModule_shortExact (ideleClassRep F H) (globalFundamentalClass F H)).exact
          (x - (richθ F H S T S' wInf wFin ψInf ψFin).hom y₁)).1 hpx
      change (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c =
        x - (richθ F H S T S' wInf wFin ψInf ψFin).hom y₁ at hc
      obtain ⟨z', hz'⟩ := smoothIdelesToIdeleClassAux_surjective_of_rayClassSubgroupS F H S' T hray c
      refine ⟨y₁ + (richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin).hom z', ?_⟩
      rw [map_add, ← rep_hom_comp_apply, hcomm_J S' Finset.Subset.rfl, rep_hom_comp_apply, hz', hc,
        add_sub_cancel]
  exact ⟨{
    S' := S'
    hSS' := hSS'
    hS'T := hS'T
    hray := hray
    hcov := hcov
    wInf := wInf
    ψInf := ψInf
    ψInf_incl := hψInf_incl
    ψInf_proj := hψInf_proj
    jToV_comp_vToW := hjvw
    rowJVW_shortExact := hSE
    j'ToV_comp_vToW' := hjvw'
    rowJVW'_shortExact := hSE'
    comm_J := hcomm_J
    comm_W := hcomm_W
    comm_W' := hcomm_W'
    epi_θ := hepi_θ
    ct_V := isZero_res_smoothV_rich F H T S S' hSS' hS_ram wInf wFin }⟩

end Lib.BrumerStark.DyadicRW
