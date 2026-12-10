module

public import Lib.BrumerStark.RitterWeiss.RichDefs
import Lib.BrumerStark.RitterWeiss.RichTopExact
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Enriched Top Ritter–Weiss Diagram (`RichTopData`)

Exposes the explicit auxiliary prime set `S'`, chosen places `wInf`/`wFin`, local-to-global
splitting maps `ψFin`/`ψInf`, and the exactness/commutativity of `richJToV`, `richVToW`, and
`richθ` (DK Appendix A, Lemma A.1 & eq. (136)).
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

/-- Enriched top comparison diagram data for `(H/F, S, T)` exposing `S'`, `wInf`, `wFin`, `ψInf`,
`ψFin`, and the exactness/commutativity of `richJToV`, `richVToW`, and `richθ`. -/
structure RichTopData (S T : Finset (HeightOneSpectrum (𝓞 F))) where
  S' : Finset (HeightOneSpectrum (𝓞 F))
  hSS' : S ⊆ S'
  hS'T : Disjoint S' T
  hray : rayClassSubgroupS F H S' T = ⊤
  hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
    w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal
  wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v
  wFin : ∀ v : HeightOneSpectrum (𝓞 F),
    { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }
  ψInf : ∀ v : InfinitePlace F,
    letI := infPlaceOver_liesOver F H (wInf v)
    Rep.res (InfinitePlace.decompositionHom v (wInf v).1)
      (infiniteLocalSplittingModule (F := F) (H := H) v (wInf v).1) ⟶
    Rep.res (MulAction.stabilizer (GalG F H) (wInf v).1).subtype (globalSplittingModule F H)
  ψFin : ∀ v : HeightOneSpectrum (𝓞 F),
    letI := (wFin v).2
    Rep.res (HeightOneSpectrum.decompositionHom v (wFin v).1)
      (localSplittingModule (F := F) (H := H) v (wFin v).1) ⟶
    Rep.res (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype
      (globalSplittingModule F H)
  ψFin_incl : ∀ v : HeightOneSpectrum (𝓞 F), letI := (wFin v).2
    (Rep.resFunctor (HeightOneSpectrum.decompositionHom v (wFin v).1)).map
      (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v (wFin v).1)
        (localFundamentalClass (F := F) (H := H) v (wFin v).1)) ≫ ψFin v =
    localUnitsToIdeleClass (F := F) (H := H) v (wFin v).1 ≫
      (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype).map
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
  ψFin_proj : ∀ v : HeightOneSpectrum (𝓞 F), letI := (wFin v).2
    ψFin v ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype).map
      (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)) =
    (Rep.resFunctor (HeightOneSpectrum.decompositionHom v (wFin v).1)).map
      (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v (wFin v).1)
        (localFundamentalClass (F := F) (H := H) v (wFin v).1)) ≫
      resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v (wFin v).1)
        ⟨HeightOneSpectrum.decompositionHom_injective v (wFin v).1,
          HeightOneSpectrum.decompositionHom_surjective v (wFin v).1⟩
        (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype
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
  jToV_comp_vToW : richJToV F H S T S' hSS' hS'T wInf wFin ≫ richVToW F H S T S' wInf wFin = 0
  rowJVW_shortExact : (ShortComplex.mk (richJToV F H S T S' hSS' hS'T wInf wFin)
      (richVToW F H S T S' wInf wFin) jToV_comp_vToW).ShortExact
  j'ToV_comp_vToW' : richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
    richVToW F H S' T S' wInf wFin = 0
  rowJVW'_shortExact : (ShortComplex.mk (richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin)
      (richVToW F H S' T S' wInf wFin) j'ToV_comp_vToW').ShortExact
  comm_J : ∀ (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (hS₀S' : S₀ ⊆ S'),
    richJToV F H S₀ T S' hS₀S' hS'T wInf wFin ≫ richθ F H S T S' wInf wFin ψInf ψFin =
      smoothIdelesToIdeleClassAux F H S₀ T ≫
        Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  comm_W : richVToW F H S T S' wInf wFin ≫ smoothθW F H S S' wInf wFin =
    richθ F H S T S' wInf wFin ψInf ψFin ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  comm_W' : richVToW F H S' T S' wInf wFin ≫ smoothθW F H S' S' wInf wFin =
    richθ F H S T S' wInf wFin ψInf ψFin ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  epi_θ : Epi (richθ F H S T S' wInf wFin ψInf ψFin)
  ct_V : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
    IsZero (tateCohomology (Rep.res U.subtype (smoothV F H T S' wInf wFin)) n)

/-- Existence of an enriched top comparison diagram for any disjoint finite `S, T` with `S`
containing all finite primes ramified in `H / F`. -/
theorem exists_richTopData (S T : Finset (HeightOneSpectrum (𝓞 F))) (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nonempty (RichTopData F H S T) := by
  classical
  obtain ⟨S', hSS', hS'T, hray, hcov⟩ := exists_auxiliaryPrimeSet_data F H S T hdisj
  have hexInf (v : InfinitePlace F) : ∃ w : InfinitePlace H, w.comap (algebraMap F H) = v :=
    NumberField.InfinitePlace.comap_surjective v
  let wInf (v : InfinitePlace F) : InfPlaceOver F H v := ⟨(hexInf v).choose, (hexInf v).choose_spec⟩
  have hexFin (v : HeightOneSpectrum (𝓞 F)) :
      ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal := by
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 H) v
    exact ⟨w, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
  let wFin (v : HeightOneSpectrum (𝓞 F)) :
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal } :=
    ⟨(hexFin v).choose, (hexFin v).choose_spec⟩
  choose ψInf hψInf_incl hψInf_proj using fun v ↦
    letI := infPlaceOver_liesOver F H (wInf v)
    exists_infiniteLocalToGlobalSplittingMap (F := F) (H := H) v (wInf v).1
  choose ψFin hψFin_incl hψFin_proj using fun v ↦
    letI := (wFin v).2
    exists_localToGlobalSplittingMap (F := F) (H := H) v (wFin v).1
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
        (richTop_splittingModule_shortExact (ideleClassRep F H) (globalFundamentalClass F H)).exact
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
    wFin := wFin
    ψInf := ψInf
    ψFin := ψFin
    ψFin_incl := hψFin_incl
    ψFin_proj := hψFin_proj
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

end Lib.BrumerStark.RitterWeiss
