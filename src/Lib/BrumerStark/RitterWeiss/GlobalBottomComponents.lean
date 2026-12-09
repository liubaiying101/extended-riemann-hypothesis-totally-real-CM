module

public import Lib.BrumerStark.RitterWeiss.GlobalSmoothSplit
import Lib.Speed
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Per-Place Bottom Envelope Components (DK eq. (143), `S_ram' = ∅`)

Defines `smoothWLoc`, `smoothW`, `smoothθWLoc`, `smoothθW`, `smoothB`, proves `epi_smoothθW`,
and constructs the per-place exact sequence `0 → Coind W_i → ℤ[G] → ℤ[PlaceFiber i] → 0`
together with its maps to `0 → ΔG → ℤ[G] → ℤ → 0`.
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

open Classical in
/-- Local quotient factor `W_w` (equal to `ΔG_w` for `v ∈ S_∞ ∪ S`, and `V_w / 𝒪_{H_w}ˣ` for
`v ∈ S' \ S`) as a `Rep ℤ D_w`. -/
def smoothWLoc (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') : Rep ℤ (placeDecomp F H S' wInf wFin i) :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      Rep.res (InfinitePlace.decompositionHom v (wInf v).1)
        (Rep.augmentationIdeal ℤ ((wInf v).1.Completion ≃ₐ[v.Completion] (wInf v).1.Completion))
  | .inr v =>
      letI := (wFin v.1).2
      if v.1 ∈ S then
        Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
          (Rep.augmentationIdeal ℤ ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H))
      else
        Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
          (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1)

/-- The global quotient module `W = ∏_{v ∈ S_∞ ∪ S'} Coind_{D_w}^G W_w`. -/
abbrev smoothW (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Rep ℤ (GalG F H) :=
  Rep.pi fun i : InfinitePlace F ⊕ S' ↦
    Rep.coind (placeDecomp F H S' wInf wFin i).subtype (smoothWLoc F H S S' wInf wFin i)

open Classical in
def smoothθWLoc (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothWLoc F H S S' wInf wFin i ⟶ Rep.res (placeDecomp F H S' wInf wFin i).subtype (augIdeal F H) :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      resAugIdealMapOfBijective (InfinitePlace.decompositionHom v (wInf v).1)
        ⟨InfinitePlace.decompositionHom_injective v (wInf v).1,
          InfinitePlace.decompositionHom_surjective v (wInf v).1⟩
        (MulAction.stabilizer (GalG F H) (wInf v).1).subtype
  | .inr v =>
      letI := (wFin v.1).2
      if hv : v.1 ∈ S then
        (eqToHom (by simp [smoothWLoc, hv])) ≫
          resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
            ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
              HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
            (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal).subtype
      else
        (eqToHom (by simp [smoothWLoc, hv])) ≫
          (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (localUnramifiedQuotProj (F := F) (H := H) v.1 (wFin v.1).1) ≫
          resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
            ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
              HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
            (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal).subtype

/-- Global map `θW : W ⟶ ΔG`. -/
def smoothθW (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothW F H S S' wInf wFin ⟶ augIdeal F H :=
  sumPi F H _ fun i ↦ coindCounit F H (smoothθWLoc F H S S' wInf wFin i)

/-- The free `ℤ[G]`-module `B = ∏_{i ∈ S_∞ ∪ S'} ℤ[G]`. -/
abbrev smoothB (S' : Finset (HeightOneSpectrum (𝓞 F))) : Rep ℤ (GalG F H) :=
  Rep.pi fun _ : InfinitePlace F ⊕ S' ↦ Rep.leftRegular ℤ (GalG F H)

private lemma resAugIdealMapOfBijective_singleSub {D G_loc G : Type} [Group D] [Group G_loc]
    [Group G] (f : D →* G_loc) (hf : Function.Bijective f) (i : D →* G) (d : D) :
    (resAugIdealMapOfBijective f hf i).hom (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 (f d)) =
      TauCeti.AugmentationIdeal.singleSub ℤ G 1 (i d) := by
  let e := MulEquiv.ofBijective f hf
  change (augIdealMap (k := ℤ) (i.comp e.symm.toMonoidHom)).hom
      (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 (f d)) = _
  rw [augIdealMap_singleSub]
  have he : e.symm (f d) = d := e.symm_apply_apply d
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he]

theorem epi_smoothθW (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Epi (smoothθW F H S S' wInf wFin) := by
  classical
  refine epi_sum_coindAugIdeal F H S' hcov _ _ fun v ↦ ?_
  refine ⟨(wFin v.1).1, (wFin v.1).2, fun g hg ↦ Subgroup.subset_closure ?_⟩
  have := (wFin v.1).2
  let f := HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1
  let hbij : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
    HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
  let δ := TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (f ⟨g, hg⟩)
  by_cases hv : v.1 ∈ S
  · let e : Rep.res f (Rep.augmentationIdeal ℤ _) ⟶ smoothWLoc F H S S' wInf wFin (.inr v) :=
      eqToHom (by simp [smoothWLoc, hv, f])
    have hcomp : e ≫ smoothθWLoc F H S S' wInf wFin (.inr v) =
        resAugIdealMapOfBijective f hbij (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal).subtype := by
      simp only [e, smoothθWLoc, hv, ↓reduceDIte, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, f]
    refine ⟨coindSingle F H _ (e.hom δ), (coindCounit_coindSingle F H _ (e.hom δ)).trans ?_⟩
    rw [← rep_hom_comp_apply, hcomp]
    exact resAugIdealMapOfBijective_singleSub f hbij _ ⟨g, hg⟩
  · have hepi_q : Epi (localUnramifiedQuotProj (F := F) (H := H) v.1 (wFin v.1).1) := by
      have hSpl : (ShortComplex.mk
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1))
          (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)).ShortExact := by
        simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact
          (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)
      have : Epi (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
          (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)) := hSpl.epi_g
      exact epi_of_epi_fac (cokernel.π_desc (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)
        (Rep.splittingModuleProj _ _) _)
    obtain ⟨m₀, hm₀⟩ := (Rep.epi_iff_surjective _).1 hepi_q δ
    let e : Rep.res f (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) ⟶
        smoothWLoc F H S S' wInf wFin (.inr v) := eqToHom (by simp [smoothWLoc, hv, f])
    have hcomp : e ≫ smoothθWLoc F H S S' wInf wFin (.inr v) =
        (Rep.resFunctor f).map (localUnramifiedQuotProj (F := F) (H := H) v.1 (wFin v.1).1) ≫
          resAugIdealMapOfBijective f hbij (MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal).subtype := by
      simp only [e, smoothθWLoc, hv, ↓reduceDIte, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, f]
    refine ⟨coindSingle F H _ (e.hom m₀), (coindCounit_coindSingle F H _ (e.hom m₀)).trans ?_⟩
    rw [← rep_hom_comp_apply, hcomp]
    change (resAugIdealMapOfBijective f hbij _).hom ((localUnramifiedQuotProj v.1 (wFin v.1).1).hom m₀) = _
    rw [hm₀]; exact resAugIdealMapOfBijective_singleSub f hbij _ ⟨g, hg⟩

private lemma resAugMap_comp_augmentationι {D G_loc G : Type} [Group D] [Group G_loc] [Group G]
    (f : D →* G_loc) (hf : Function.Bijective f) (i : D →* G) :
    resAugIdealMapOfBijective f hf i ≫ (Rep.resFunctor i).map (Rep.augmentationι ℤ G) =
      (Rep.resFunctor f).map (Rep.augmentationι ℤ G_loc) ≫ (resLeftRegularIso f hf).hom ≫
        leftRegularMap i := by
  let e := MulEquiv.ofBijective f hf
  refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
  have hc := ConcreteCategory.congr_hom (augIdealMap_comp_augmentationι (k := ℤ)
    (i.comp e.symm.toMonoidHom)) x
  change (Rep.augmentationι ℤ G).hom ((augIdealMap (k := ℤ) (i.comp e.symm.toMonoidHom)).hom x) =
    (MonoidAlgebra.mapDomainAlgHom ℤ ℤ i) ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ e.symm.toMonoidHom)
      ((Rep.augmentationι ℤ G_loc).hom x))
  rw [show (Rep.augmentationι ℤ G).hom ((augIdealMap (k := ℤ) (i.comp e.symm.toMonoidHom)).hom x) =
      (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (i.comp e.symm.toMonoidHom)) ((Rep.augmentationι ℤ G_loc).hom x)
    from hc]
  generalize (Rep.augmentationι ℤ G_loc).hom x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g r => simp [MonoidAlgebra.mapDomain_single]

omit [NumberField F] [NumberField H] [IsGalois F H] in
private lemma stabilizer_infPlaceOver_eq (v : InfinitePlace F) (w : InfPlaceOver F H v) :
    MulAction.stabilizer (GalG F H) w = MulAction.stabilizer (GalG F H) w.1 :=
  Subgroup.ext fun _ ↦ ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

omit [IsGalois F H] in
private lemma stabilizer_finPlaceOverS_eq (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (w : FinPlaceOverS F H S v) :
    MulAction.stabilizer (GalG F H) w = MulAction.stabilizer (GalG F H) w.1.asIdeal := by
  ext g; simp only [MulAction.mem_stabilizer_iff]
  have hval : (g • w).1.asIdeal = g • w.1.asIdeal := by
    change ((HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
      (g • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w.1, w.2.1⟩)).1.asIdeal = _
    rw [HeightOneSpectrum.liesOverEquivPrimesOver_symm_apply,
      TauCeti.coe_smul_primesOver_ringOfIntegers, HeightOneSpectrum.liesOverEquivPrimesOver_apply]
  exact ⟨fun h ↦ hval.symm.trans (congrArg (fun u : FinPlaceOverS F H S v ↦ u.1.asIdeal) h),
    fun h ↦ Subtype.ext (HeightOneSpectrum.ext (hval.trans h))⟩

omit [IsGalois F H] in
/-- Generic coinduced augmentation-sequence component for a place in `S_∞ ∪ S`. -/
private lemma bottomComponentAug {G_loc : Type} [Group G_loc]
    (D : Subgroup (GalG F H)) (f : D →* G_loc) (hf : Function.Bijective f)
    (X : Type) [MulAction (GalG F H) X] [MulAction.IsPretransitive (GalG F H) X]
    (x₀ : X) (hStab : MulAction.stabilizer (GalG F H) x₀ = D) :
    ∃ (γi : Rep.coind D.subtype (Rep.res f (Rep.augmentationIdeal ℤ G_loc)) ⟶ Rep.leftRegular ℤ (GalG F H))
      (bi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.ofMulAction ℤ (GalG F H) X)
      (h0 : γi ≫ bi = 0),
      (ShortComplex.mk γi bi h0).ShortExact ∧
      γi = coindCounit F H (resAugIdealMapOfBijective f hf D.subtype) ≫ Rep.augmentationι ℤ (GalG F H) ∧
      bi ≫ TauCeti.permutationAugmentation ℤ (GalG F H) X = Rep.augmentation ℤ (GalG F H) := by
  let eLR := resLeftRegularIso f hf
  let eC := coindLeftRegularIso F H D
  let eT : Rep.coind D.subtype (Rep.trivial ℤ D ℤ) ≅ Rep.ofMulAction ℤ (GalG F H) X :=
    (eqToIso (by rw [hStab])).symm ≪≫ coindTrivialIsoOfPretransitive F H X x₀
  let eTriv : Rep.trivial ℤ D ℤ ≅ (Rep.resFunctor f).obj (Rep.trivial ℤ G_loc ℤ) :=
    { hom := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id fun _ _ ↦ rfl)
      inv := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id fun _ _ ↦ rfl)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let γloc := (Rep.resFunctor f).map (Rep.augmentationι ℤ G_loc) ≫ eLR.hom
  let γi := (Rep.coindFunctor ℤ D.subtype).map γloc ≫ eC.hom
  let bi := eC.inv ≫ (Rep.coindFunctor ℤ D.subtype).map (Rep.augmentation ℤ D) ≫ eT.hom
  have haug : eLR.hom ≫ Rep.augmentation ℤ D ≫ eTriv.hom =
      (Rep.resFunctor f).map (Rep.augmentation ℤ G_loc) :=
    Rep.hom_ext <| DFunLike.ext _ _ fun y ↦ by
      change (Rep.augmentation ℤ D).hom (eLR.hom.hom y) = (Rep.augmentation ℤ G_loc).hom y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | single g r => simp [eLR, resLeftRegularIso, MonoidAlgebra.mapDomain_single]
  have hloc0 : γloc ≫ Rep.augmentation ℤ D = 0 := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
    have h0' := ConcreteCategory.congr_hom (Rep.augmentationι_comp_augmentation ℤ G_loc) x
    have h1 := ConcreteCategory.congr_hom haug ((Rep.augmentationι ℤ G_loc).hom x)
    change (Rep.augmentation ℤ D).hom (eLR.hom.hom ((Rep.augmentationι ℤ G_loc).hom x)) =
      (Rep.augmentation ℤ G_loc).hom ((Rep.augmentationι ℤ G_loc).hom x) at h1
    exact h1.trans h0'
  have hlocSE : (ShortComplex.mk γloc (Rep.augmentation ℤ D) hloc0).ShortExact := by
    have hS : ((ShortComplex.mk (Rep.augmentationι ℤ G_loc) (Rep.augmentation ℤ G_loc)
        (Rep.augmentationι_comp_augmentation ℤ G_loc)).map (Rep.resFunctor f)).ShortExact := by
      simpa [Rep.augmentationSES_def] using Rep.augmentationSES_res_shortExact ℤ G_loc f
    exact ShortComplex.shortExact_of_iso (show ShortComplex.mk γloc (Rep.augmentation ℤ D) hloc0 ≅
      (ShortComplex.mk (Rep.augmentationι ℤ G_loc) (Rep.augmentation ℤ G_loc)
        (Rep.augmentationι_comp_augmentation ℤ G_loc)).map (Rep.resFunctor f) from
      ShortComplex.isoMk (Iso.refl _) eLR.symm eTriv (by simp [γloc])
        (by change eLR.inv ≫ (Rep.resFunctor f).map (Rep.augmentation ℤ G_loc) = Rep.augmentation ℤ D ≫ eTriv.hom
            rw [← haug, Iso.inv_hom_id_assoc])).symm hS
  have h0 : γi ≫ bi = 0 := by
    dsimp only [γi, bi]; rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hloc0,
      Functor.map_zero, zero_comp]
  have hSE : (ShortComplex.mk γi bi h0).ShortExact :=
    ShortComplex.shortExact_of_iso (show ShortComplex.mk γi bi h0 ≅
      (ShortComplex.mk γloc (Rep.augmentation ℤ D) hloc0).map (Rep.coindFunctor ℤ D.subtype) from
      ShortComplex.isoMk (Iso.refl _) eC.symm eT.symm (by simp [γi]) (by simp [bi])).symm
      (shortExact_coind F H _ hlocSE)
  refine ⟨γi, bi, h0, hSE, ?_, ?_⟩
  · rw [← coindCounit_naturality]
    change (Rep.coindFunctor ℤ D.subtype).map γloc ≫ coindCounit F H (leftRegularMap D.subtype) = _
    rw [coindCounit_precomp]; congr 1
    exact (resAugMap_comp_augmentationι f hf D.subtype).symm
  · refine (Rep.leftRegularHomEquiv _).injective ?_
    change (TauCeti.permutationAugmentation ℤ (GalG F H) X).hom (bi.hom (MonoidAlgebra.single 1 1)) =
      (Rep.augmentation ℤ (GalG F H)).hom (MonoidAlgebra.single 1 1)
    have hbi : bi.hom (MonoidAlgebra.single 1 1) = MonoidAlgebra.single x₀ (1 : ℤ) := by
      have h1 : (eC.inv ≫ (Rep.coindFunctor ℤ D.subtype).map (Rep.augmentation ℤ D)).hom
          (MonoidAlgebra.single 1 1) = coindSingle F H (Rep.trivial ℤ D ℤ) 1 := by
        refine Subtype.ext <| funext fun g ↦ ?_
        change (Rep.augmentation ℤ D).hom ((eC.inv.hom (MonoidAlgebra.single 1 1)).1 g) =
          (coindSingle F H (Rep.trivial ℤ D ℤ) 1).1 g
        dsimp only [eC, coindLeftRegularIso]
        rw [Rep.leftRegularHom_hom_single]; erw [one_smul]; dsimp only [coindSingle]
        split_ifs with hg <;> simp [hg, Representation.ofMulAction_single]
      change (eC.inv ≫ (Rep.coindFunctor ℤ D.subtype).map (Rep.augmentation ℤ D) ≫ eT.hom).hom
        (MonoidAlgebra.single 1 1) = MonoidAlgebra.single x₀ (1 : ℤ)
      rw [← Category.assoc, rep_hom_comp_apply, h1]
      dsimp only [eT]; cases hStab; rw [Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
      exact (coindCounit_coindSingle F H _ (1 : (Rep.trivial ℤ (MulAction.stabilizer (GalG F H) x₀) ℤ).V)).trans (one_smul ℤ _)
    rw [hbi, TauCeti.permutationAugmentation_apply]; simp

/-- Per-place component of DK eq. (143) for each `i ∈ S_∞ ⊕ S'`. -/
theorem exists_bottomComponent (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    ∃ (γi : Rep.coind (placeDecomp F H S' wInf wFin i).subtype
        (smoothWLoc F H S S' wInf wFin i) ⟶ Rep.leftRegular ℤ (GalG F H))
      (bi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' i))
      (h0 : γi ≫ bi = 0)
      (θBi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.leftRegular ℤ (GalG F H)),
      (ShortComplex.mk γi bi h0).ShortExact ∧
      γi ≫ θBi = coindCounit F H (smoothθWLoc F H S S' wInf wFin i) ≫ Rep.augmentationι ℤ (GalG F H) ∧
      bi ≫ TauCeti.permutationAugmentation ℤ (GalG F H) (PlaceFiber F H S S' i) =
        θBi ≫ Rep.augmentation ℤ (GalG F H) ∧
      (∀ v : InfinitePlace F, i = .inl v → θBi = 𝟙 _) := by
  classical
  let D := placeDecomp F H S' wInf wFin
  cases i with
  | inl v =>
    have := infPlaceOver_liesOver F H (wInf v)
    let f := InfinitePlace.decompositionHom v (wInf v).1
    let hbij : Function.Bijective f := ⟨InfinitePlace.decompositionHom_injective v (wInf v).1,
      InfinitePlace.decompositionHom_surjective v (wInf v).1⟩
    obtain ⟨γi, bi, h0, hSE, hγ, hb⟩ := bottomComponentAug F H (D (.inl v)) f hbij
      (InfPlaceOver F H v) (wInf v) (stabilizer_infPlaceOver_eq F H v (wInf v))
    exact ⟨γi, bi, h0, 𝟙 _, hSE, (Category.comp_id γi).trans hγ, hb.trans (Category.id_comp _).symm, fun _ _ ↦ rfl⟩
  | inr v =>
    have := (wFin v.1).2
    let f := HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1
    let hbij : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
      HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
    by_cases hv : v.1 ∈ S
    · let x₀ : FinPlaceOverS F H S v.1 := ⟨(wFin v.1).1, (wFin v.1).2, hv⟩
      obtain ⟨γ₀, bi, h0', hSE', hγ', hb'⟩ := bottomComponentAug F H (D (.inr v)) f hbij
        (FinPlaceOverS F H S v.1) x₀ (stabilizer_finPlaceOverS_eq F H S v.1 x₀)
      let eW : smoothWLoc F H S S' wInf wFin (.inr v) ≅ Rep.res f (Rep.augmentationIdeal ℤ _) :=
        eqToIso (by simp [smoothWLoc, hv, f])
      let γi := (Rep.coindFunctor ℤ (D (.inr v)).subtype).map eW.hom ≫ γ₀
      have h0 : γi ≫ bi = 0 := by rw [Category.assoc, h0', comp_zero]
      have hiso : ShortComplex.mk γ₀ bi h0' ≅ ShortComplex.mk γi bi h0 :=
        ShortComplex.isoMk ((Rep.coindFunctor ℤ (D (.inr v)).subtype).mapIso eW).symm
          (Iso.refl _) (Iso.refl _)
          (by
            change (Rep.coindFunctor ℤ (D (.inr v)).subtype).map eW.inv ≫
              (Rep.coindFunctor ℤ (D (.inr v)).subtype).map eW.hom ≫ γ₀ = γ₀ ≫ 𝟙 _
            rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
          (by simp)
      have hSE : (ShortComplex.mk γi bi h0).ShortExact := ShortComplex.shortExact_of_iso hiso hSE'
      refine ⟨γi, bi, h0, 𝟙 _, hSE, ?_, hb'.trans (Category.id_comp _).symm, fun _ h ↦ absurd h Sum.inr_ne_inl⟩
      rw [Category.comp_id]; dsimp only [γi]
      rw [hγ', ← Category.assoc, coindCounit_precomp]; congr 2
      simp only [smoothθWLoc, hv, ↓reduceDIte, eW, eqToIso.hom]; rfl
    · have : Algebra.IsUnramifiedAt (𝓞 F) (wFin v.1).1.asIdeal :=
        TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v.1
          (TauCeti.NumberField.notMem_ramifiedSupport_of_isUnramifiedIn (hS_ram v.1 hv))
          (wFin v.1).1.asIdeal
      have : IsUnramified (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) :=
        HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v.1 (wFin v.1).1
      have : IsCyclic ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) :=
        HeightOneSpectrum.isCyclic_algEquiv_adicCompletion_of_isUnramifiedAt v.1 (wFin v.1).1
      obtain ⟨eW, heW⟩ := exists_localUnramifiedQuotientIsoLeftRegular (F := F) (H := H) v.1 (wFin v.1).1
      let e0 : smoothWLoc F H S S' wInf wFin (.inr v) ≅
          Rep.res f (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) :=
        eqToIso (by simp [smoothWLoc, hv, f])
      let eLR := resLeftRegularIso f hbij
      let eC := coindLeftRegularIso F H (D (.inr v))
      let γIso : Rep.coind (D (.inr v)).subtype (smoothWLoc F H S S' wInf wFin (.inr v)) ≅
          Rep.leftRegular ℤ (GalG F H) :=
        (Rep.coindFunctor ℤ (D (.inr v)).subtype).mapIso (e0 ≪≫ (Rep.resFunctor f).mapIso eW ≪≫ eLR) ≪≫ eC
      let σ_D : D (.inr v) := (MulEquiv.ofBijective f hbij).symm
        (frobeniusAlgEquiv (K := v.1.adicCompletion F) (L := (wFin v.1).1.adicCompletion H))
      let θBi := rightMulLeftRegular (GalG F H)
        (MonoidAlgebra.single (σ_D : GalG F H) (1 : ℤ) - MonoidAlgebra.single 1 1)
      have hSub : Subsingleton (Rep.ofMulAction ℤ (GalG F H) (FinPlaceOverS F H S v.1)).V := by
        have : IsEmpty (FinPlaceOverS F H S v.1) := ⟨fun x ↦ hv x.2.2⟩
        exact MonoidAlgebra.coeff_injective.subsingleton
      have h0 : γIso.hom ≫ (0 : Rep.leftRegular ℤ (GalG F H) ⟶
          Rep.ofMulAction ℤ (GalG F H) (FinPlaceOverS F H S v.1)) = 0 := comp_zero
      have hSE : (ShortComplex.mk γIso.hom (0 : Rep.leftRegular ℤ (GalG F H) ⟶
          Rep.ofMulAction ℤ (GalG F H) (FinPlaceOverS F H S v.1)) h0).ShortExact :=
        ShortComplex.ShortExact.mk'
          ((Rep.exact_iff_function_exact _).2 fun y ↦
            ⟨fun _ ↦ ⟨γIso.inv.hom y, ConcreteCategory.congr_hom γIso.inv_hom_id y⟩, fun _ ↦ rfl⟩)
          inferInstance ((Rep.epi_iff_surjective _).2 fun z ↦ ⟨0, Subsingleton.elim _ z⟩)
      refine ⟨γIso.hom, 0, h0, θBi, hSE, ?_, ?_, fun _ h ↦ absurd h Sum.inr_ne_inl⟩
      · rw [← coindCounit_naturality]
        change (Rep.coindFunctor ℤ (D (.inr v)).subtype).map _ ≫
          coindCounit F H (leftRegularMap (D (.inr v)).subtype) ≫ θBi = _
        rw [← coindCounit_naturality, coindCounit_precomp]; congr 1
        refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
        simp only [smoothθWLoc, hv, ↓reduceDIte, Category.assoc]
        rw [resAugMap_comp_augmentationι f hbij (D (.inr v)).subtype]
        change ((leftRegularMap (D (.inr v)).subtype).hom (eLR.hom.hom (eW.hom.hom (e0.hom.hom x)))) *
          (MonoidAlgebra.single (σ_D : GalG F H) 1 - MonoidAlgebra.single 1 1) =
          (leftRegularMap (D (.inr v)).subtype).hom (eLR.hom.hom ((Rep.augmentationι ℤ _).hom
            ((localUnramifiedQuotProj v.1 (wFin v.1).1).hom (e0.hom.hom x))))
        let gMap : ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) →* GalG F H :=
          (D (.inr v)).subtype.comp (MulEquiv.ofBijective f hbij).symm.toMonoidHom
        have hLR (y) : (leftRegularMap (D (.inr v)).subtype).hom (eLR.hom.hom y) =
            MonoidAlgebra.mapDomainRingHom ℤ gMap y := by
          induction y using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
          | single a r => simp [leftRegularMap, eLR, resLeftRegularIso, MonoidAlgebra.mapDomain_single, gMap]
        rw [hLR, hLR, heW]
        have hr : MonoidAlgebra.single (σ_D : GalG F H) (1 : ℤ) - MonoidAlgebra.single 1 1 =
            MonoidAlgebra.mapDomainRingHom ℤ gMap
              (MonoidAlgebra.single (frobeniusAlgEquiv (K := v.1.adicCompletion F)
                (L := (wFin v.1).1.adicCompletion H)) (1 : ℤ) - MonoidAlgebra.single 1 1) := by
          simp [map_sub, MonoidAlgebra.mapDomain_single, gMap, σ_D]
        rw [hr, ← map_mul]; congr 1
        let : CommGroup ((wFin v.1).1.adicCompletion H ≃ₐ[v.1.adicCompletion F] (wFin v.1).1.adicCompletion H) :=
          IsCyclic.commGroup
        exact mul_comm _ _
      · rw [zero_comp]
        refine ((Rep.leftRegularHomEquiv _).injective ?_).symm
        change (Rep.augmentation ℤ (GalG F H)).hom (MonoidAlgebra.single 1 1 *
          (MonoidAlgebra.single (σ_D : GalG F H) (1 : ℤ) - MonoidAlgebra.single 1 1)) = 0
        rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
          mul_one, map_sub]; simp

end Lib.BrumerStark.RitterWeiss
