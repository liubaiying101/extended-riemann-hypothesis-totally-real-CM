module

public import Lib.BrumerStark.RitterWeiss.RichDefs
import Lib.Speed
import Mathlib.RingTheory.PiTensorProduct

/-!
# Enriched Bottom Envelope Data and Component Augmentations (`RichBottomData`)

Defines the structure `RichBottomData` (DK eq. (143), `S_ram' = ∅`) and the local ingredients for
its construction in `RichBottom`: freeness of `∏ ℤ[G]`, compatibility of augmentation ideals with
restriction along decomposition groups, stabilizers of chosen places, and the component
augmentation diagram `bottomComponentAug`.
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

/-- Enriched bottom envelope data `0 → W —γ→ B —bToY→ Y_{H,S} → 0` mapping onto
`0 → ΔG → ℤ[G] → ℤ → 0`, with explicit component formulas on `S_∞ ∪ S` and a free `ℤ[G]`-basis
of `kernel θB`. -/
structure RichBottomData (S S' : Finset (HeightOneSpectrum (𝓞 F))) (hSS' : S ⊆ S')
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) where
  γ : smoothW F H S S' wInf wFin ⟶ smoothB F H S'
  bToY : smoothB F H S' ⟶ placeLatticeRep F H S
  γ_comp_bToY : γ ≫ bToY = 0
  rowWBY_shortExact : (ShortComplex.mk γ bToY γ_comp_bToY).ShortExact
  θB : smoothB F H S' ⟶ Rep.leftRegular ℤ (GalG F H)
  comm_γ : γ ≫ θB = smoothθW F H S S' wInf wFin ≫ Rep.augmentationι ℤ (GalG F H)
  comm_Y : bToY ≫ TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S) =
    θB ≫ Rep.augmentation ℤ (GalG F H)
  epi_θB : Epi θB
  fg_ker_θB : Module.Finite ℤ (kernel θB).V
  proj_ker_θB : Module.Projective (MonoidAlgebra ℤ (GalG F H)) (kernel θB).ρ.asModule
  rankB : ℕ
  rankB_pos : 0 < rankB
  basisKerθB : Module.Basis (Fin rankB) (MonoidAlgebra ℤ (GalG F H)) (kernel θB).ρ.asModule
  ker_θY_iso :
    kernel (TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) ≅
      degreeZeroPlacesRep F H S
  ker_θY_iso_apply : ∀ x : (kernel (TauCeti.permutationAugmentation ℤ (GalG F H)
      (PlacesAbove F H Finset.univ S))).V,
    ((ker_θY_iso.hom.hom x : degreeZeroPlacesRep F H S).1 :
      MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S)) =
      (kernel.ι (TauCeti.permutationAugmentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S))).hom x
  θB_inl_single : ∀ (v : InfinitePlace F) (x : MonoidAlgebra ℤ (GalG F H))
      (b : (smoothB F H S').V),
    b (.inl v) = x → (∀ i, i ≠ .inl v → b i = 0) → θB.hom b = x
  θB_inr_single : ∀ (v : S) (x : MonoidAlgebra ℤ (GalG F H))
      (b : (smoothB F H S').V),
    b (.inr ⟨v.1, hSS' v.2⟩) = x → (∀ i, i ≠ .inr ⟨v.1, hSS' v.2⟩ → b i = 0) → θB.hom b = x
  bToY_inl_single : ∀ (v : InfinitePlace F) (b : (smoothB F H S').V),
    b (.inl v) = MonoidAlgebra.single 1 1 → (∀ i, i ≠ .inl v → b i = 0) →
    bToY.hom b = MonoidAlgebra.single (.inl ⟨(wInf v).1, Finset.mem_univ _⟩) (1 : ℤ)
  bToY_inr_single : ∀ (v : S) (b : (smoothB F H S').V),
    b (.inr ⟨v.1, hSS' v.2⟩) = MonoidAlgebra.single 1 1 →
    (∀ i, i ≠ .inr ⟨v.1, hSS' v.2⟩ → b i = 0) →
    bToY.hom b = MonoidAlgebra.single (.inr (wFinAbove F H S wFin v)) (1 : ℤ)
  γ_inl_coindSingle : ∀ (v : InfinitePlace F)
      (g : MulAction.stabilizer (GalG F H) (wInf v).1)
      (w : (smoothW F H S S' wInf wFin).V),
    letI := infPlaceOver_liesOver F H (wInf v)
    w (.inl v) = coindSingle F H (smoothWLoc F H S S' wInf wFin (.inl v))
        (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
          (InfinitePlace.decompositionHom v (wInf v).1 g)) →
    (∀ i, i ≠ .inl v → w i = 0) →
    (γ.hom w) (.inl v) = MonoidAlgebra.single g.1 (1 : ℤ) - MonoidAlgebra.single 1 1 ∧
      ∀ i, i ≠ .inl v → (γ.hom w) i = 0
  γ_inr_coindSingle : ∀ (v : S)
      (g : MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal)
      (w : (smoothW F H S S' wInf wFin).V),
    letI := (wFin v.1).2
    w (.inr ⟨v.1, hSS' v.2⟩) =
        coindSingle F H (smoothWLoc F H S S' wInf wFin (.inr ⟨v.1, hSS' v.2⟩))
          ((eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
              (Rep.augmentationIdeal ℤ _) = smoothWLoc F H S S' wInf wFin (.inr ⟨v.1, hSS' v.2⟩)
              by simp [smoothWLoc, v.2])).hom
            (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
              (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1 g))) →
    (∀ i, i ≠ .inr ⟨v.1, hSS' v.2⟩ → w i = 0) →
    (γ.hom w) (.inr ⟨v.1, hSS' v.2⟩) =
        MonoidAlgebra.single g.1 (1 : ℤ) - MonoidAlgebra.single 1 1 ∧
      ∀ i, i ≠ .inr ⟨v.1, hSS' v.2⟩ → (γ.hom w) i = 0
  γ_support : ∀ (i : InfinitePlace F ⊕ S') (w : (smoothW F H S S' wInf wFin).V),
    (∀ j, j ≠ i → w j = 0) → ∀ j, j ≠ i → (γ.hom w) j = 0

def piLeftRegularAsModuleEquiv {G α : Type} [Group G] :
    (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModule ≃ₗ[MonoidAlgebra ℤ G] (α → MonoidAlgebra ℤ G) where
  toFun x i := ((Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModuleEquiv x) i
  invFun f := (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModuleEquiv.symm f
  left_inv x := (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModuleEquiv.symm_apply_apply x
  right_inv f := funext fun i ↦ congrFun ((Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModuleEquiv.apply_symm_apply f) i
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' r x := by
    funext i; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Representation.asModuleEquiv_map_smul]
    generalize (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModuleEquiv x = f
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, LinearMap.add_apply, Pi.add_apply, ha, hb]
    | single g c =>
      have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℤ) := by ext; simp
      rw [hs, map_smul, LinearMap.smul_apply, Pi.smul_apply, Representation.asAlgebraHom_single_one,
        smul_mul_assoc]
      congr 1
      rw [Representation.pi_apply]
      generalize f i = y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, mul_add, ha, hb]
      | single h d => simp [Representation.ofMulAction_single, MonoidAlgebra.single_mul_single]

lemma finite_piLeftRegular {G α : Type} [Group G] [Finite G] [Finite α] :
    Module.Finite ℤ (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).V := by
  have : Module.Finite ℤ (MonoidAlgebra ℤ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  exact Module.Finite.pi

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
lemma stabilizer_infPlaceOver_eq (v : InfinitePlace F) (w : InfPlaceOver F H v) :
    MulAction.stabilizer (GalG F H) w = MulAction.stabilizer (GalG F H) w.1 :=
  Subgroup.ext fun _ ↦ ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

omit [IsGalois F H] in
lemma stabilizer_finPlaceOverS_eq (S : Finset (HeightOneSpectrum (𝓞 F)))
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

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma map_coindSingle {D : Subgroup (GalG F H)} {M N : Rep ℤ D} (φ : M ⟶ N) (m : M.V) :
    ((Rep.coindFunctor ℤ D.subtype).map φ).hom (coindSingle F H M m) =
      coindSingle F H N (φ.hom m) := by
  refine Subtype.ext <| funext fun h ↦ ?_
  change φ.hom ((coindSingle F H M m).1 h) = (coindSingle F H N (φ.hom m)).1 h
  dsimp only [coindSingle]
  split_ifs with hh
  · exact Rep.hom_comm_apply φ ⟨h, hh⟩ m
  · exact map_zero φ.hom

omit [IsGalois F H] in
lemma bottomComponentAug {G_loc : Type} [Group G_loc]
    (D : Subgroup (GalG F H)) (f : D →* G_loc) (hf : Function.Bijective f)
    (X : Type) [MulAction (GalG F H) X] [MulAction.IsPretransitive (GalG F H) X]
    (x₀ : X) (hStab : MulAction.stabilizer (GalG F H) x₀ = D) :
    ∃ (γi : Rep.coind D.subtype (Rep.res f (Rep.augmentationIdeal ℤ G_loc)) ⟶ Rep.leftRegular ℤ (GalG F H))
      (bi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.ofMulAction ℤ (GalG F H) X)
      (h0 : γi ≫ bi = 0),
      (ShortComplex.mk γi bi h0).ShortExact ∧
      γi = coindCounit F H (resAugIdealMapOfBijective f hf D.subtype) ≫ Rep.augmentationι ℤ (GalG F H) ∧
      bi ≫ TauCeti.permutationAugmentation ℤ (GalG F H) X = Rep.augmentation ℤ (GalG F H) ∧
      (∀ d : D, γi.hom (coindSingle F H _ (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 (f d))) =
        MonoidAlgebra.single d.1 (1 : ℤ) - MonoidAlgebra.single 1 1) ∧
      bi.hom (MonoidAlgebra.single 1 1) = MonoidAlgebra.single x₀ (1 : ℤ) := by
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
  have hloc0 : γloc ≫ Rep.augmentation ℤ D = 0 := Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ by
    have h0' := ConcreteCategory.congr_hom (Rep.augmentationι_comp_augmentation ℤ G_loc) x
    have h1 := ConcreteCategory.congr_hom haug ((Rep.augmentationι ℤ G_loc).hom x)
    exact (show (Rep.augmentation ℤ D).hom (eLR.hom.hom ((Rep.augmentationι ℤ G_loc).hom x)) =
      (Rep.augmentation ℤ G_loc).hom ((Rep.augmentationι ℤ G_loc).hom x) from h1).trans h0'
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
  have hγ_eq : γi = coindCounit F H (resAugIdealMapOfBijective f hf D.subtype) ≫
      Rep.augmentationι ℤ (GalG F H) := by
    rw [← coindCounit_naturality]
    change (Rep.coindFunctor ℤ D.subtype).map γloc ≫ coindCounit F H (leftRegularMap D.subtype) = _
    rw [coindCounit_precomp]; congr 1
    exact (resAugMap_comp_augmentationι f hf D.subtype).symm
  have hbi_single : bi.hom (MonoidAlgebra.single 1 1) = MonoidAlgebra.single x₀ (1 : ℤ) := by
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
  refine ⟨γi, bi, h0, hSE, hγ_eq, ?_, ?_, hbi_single⟩
  · refine (Rep.leftRegularHomEquiv _).injective ?_
    change (TauCeti.permutationAugmentation ℤ (GalG F H) X).hom (bi.hom (MonoidAlgebra.single 1 1)) =
      (Rep.augmentation ℤ (GalG F H)).hom (MonoidAlgebra.single 1 1)
    rw [hbi_single, TauCeti.permutationAugmentation_apply]; simp
  · intro d
    have hγ_app := ConcreteCategory.congr_hom hγ_eq
      (coindSingle F H _ (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 (f d)))
    refine hγ_app.trans ?_
    rw [rep_hom_comp_apply, coindCounit_coindSingle, resAugIdealMapOfBijective_singleSub f hf D.subtype d,
      D.coe_subtype, TauCeti.AugmentationIdeal.ι_singleSub]

end Lib.BrumerStark.RitterWeiss
