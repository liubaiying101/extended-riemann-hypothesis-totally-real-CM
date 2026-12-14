module

public import Lib.BrumerStark.RitterWeiss.RichBottomComponent
import Lib.Adelic.Adeles.Basic

/-!
# Enriched Bottom Envelope Diagram (`RichBottomData`)

Refines `exists_bottomDiagram` (DK eq. (143), `S_ram' = ∅`) by exposing explicit component formulas
for `γ`, `bToY`, and `θB` on every place in `S_∞ ∪ S` together with an explicit free `ℤ[G]`-basis
of `kernel θB` of positive rank `rankB`.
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

/-- Existence of an enriched bottom envelope diagram for `(S, S', wInf, wFin)`. -/
theorem exists_richBottomData (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hSS' : S ⊆ S')
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Nonempty (RichBottomData F H S S' hSS' wInf wFin) := by
  classical
  let I := InfinitePlace F ⊕ S'
  have hinl : ∀ v : InfinitePlace F,
      ∃ (γi : Rep.coind (placeDecomp F H S' wInf wFin (.inl v)).subtype
          (smoothWLoc F H S S' wInf wFin (.inl v)) ⟶ Rep.leftRegular ℤ (GalG F H))
        (bi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' (.inl v)))
        (h0 : γi ≫ bi = 0),
        (ShortComplex.mk γi bi h0).ShortExact ∧
        γi = coindCounit F H (smoothθWLoc F H S S' wInf wFin (.inl v)) ≫ Rep.augmentationι ℤ (GalG F H) ∧
        bi ≫ TauCeti.permutationAugmentation ℤ (GalG F H) (PlaceFiber F H S S' (.inl v)) =
          Rep.augmentation ℤ (GalG F H) ∧
        (∀ g : MulAction.stabilizer (GalG F H) (wInf v).1,
          letI := infPlaceOver_liesOver F H (wInf v)
          γi.hom (coindSingle F H (smoothWLoc F H S S' wInf wFin (.inl v))
            (TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (InfinitePlace.decompositionHom v (wInf v).1 g))) =
            MonoidAlgebra.single g.1 (1 : ℤ) - MonoidAlgebra.single 1 1) ∧
        bi.hom (MonoidAlgebra.single 1 1) = MonoidAlgebra.single (wInf v) (1 : ℤ) := by
    intro v
    have := infPlaceOver_liesOver F H (wInf v)
    exact bottomComponentAug F H (placeDecomp F H S' wInf wFin (.inl v))
      (InfinitePlace.decompositionHom v (wInf v).1)
      ⟨InfinitePlace.decompositionHom_injective v (wInf v).1,
        InfinitePlace.decompositionHom_surjective v (wInf v).1⟩
      (InfPlaceOver F H v) (wInf v) (stabilizer_infPlaceOver_eq F H v (wInf v))
  have hinr : ∀ v : S',
      ∃ (γi : Rep.coind (placeDecomp F H S' wInf wFin (.inr v)).subtype
          (smoothWLoc F H S S' wInf wFin (.inr v)) ⟶ Rep.leftRegular ℤ (GalG F H))
        (bi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' (.inr v)))
        (h0 : γi ≫ bi = 0)
        (θBi : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.leftRegular ℤ (GalG F H)),
        (ShortComplex.mk γi bi h0).ShortExact ∧
        γi ≫ θBi = coindCounit F H (smoothθWLoc F H S S' wInf wFin (.inr v)) ≫ Rep.augmentationι ℤ (GalG F H) ∧
        bi ≫ TauCeti.permutationAugmentation ℤ (GalG F H) (PlaceFiber F H S S' (.inr v)) =
          θBi ≫ Rep.augmentation ℤ (GalG F H) ∧
        (v.1 ∈ S → θBi = 𝟙 _) ∧
        (∀ hv : v.1 ∈ S,
          bi.hom (MonoidAlgebra.single 1 1) = MonoidAlgebra.single ⟨(wFin v.1).1, (wFin v.1).2, hv⟩ (1 : ℤ)) ∧
        (∀ (hv : v.1 ∈ S) (g : MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal),
          letI := (wFin v.1).2
          γi.hom (coindSingle F H (smoothWLoc F H S S' wInf wFin (.inr v))
            ((eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
                (Rep.augmentationIdeal ℤ _) = smoothWLoc F H S S' wInf wFin (.inr v)
                by simp [smoothWLoc, hv])).hom
              (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
                (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1 g)))) =
            MonoidAlgebra.single g.1 (1 : ℤ) - MonoidAlgebra.single 1 1) := by
    intro v
    by_cases hv : v.1 ∈ S
    · have := (wFin v.1).2
      let f := HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1
      let hbij : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v.1 (wFin v.1).1,
        HeightOneSpectrum.decompositionHom_surjective v.1 (wFin v.1).1⟩
      let x₀ : FinPlaceOverS F H S v.1 := ⟨(wFin v.1).1, (wFin v.1).2, hv⟩
      obtain ⟨γ₀, bi, h0', hSE', hγ', hb', hγs, hbs⟩ := bottomComponentAug F H
        (placeDecomp F H S' wInf wFin (.inr v)) f hbij (FinPlaceOverS F H S v.1) x₀
        (stabilizer_finPlaceOverS_eq F H S v.1 x₀)
      let eW : smoothWLoc F H S S' wInf wFin (.inr v) ≅ Rep.res f (Rep.augmentationIdeal ℤ _) :=
        eqToIso (by simp [smoothWLoc, hv, f])
      let γi := (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin (.inr v)).subtype).map eW.hom ≫ γ₀
      have h0 : γi ≫ bi = 0 := by rw [Category.assoc, h0', comp_zero]
      have hiso : ShortComplex.mk γ₀ bi h0' ≅ ShortComplex.mk γi bi h0 :=
        ShortComplex.isoMk ((Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin (.inr v)).subtype).mapIso eW).symm
          (Iso.refl _) (Iso.refl _)
          (by
            change (Rep.coindFunctor ℤ _).map eW.inv ≫ (Rep.coindFunctor ℤ _).map eW.hom ≫ γ₀ = γ₀ ≫ 𝟙 _
            rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
          (by simp)
      refine ⟨γi, bi, h0, 𝟙 _, ShortComplex.shortExact_of_iso hiso hSE', ?_, hb'.trans (Category.id_comp _).symm,
        fun _ ↦ rfl, fun _ ↦ hbs, fun _ g ↦ ?_⟩
      · rw [Category.comp_id]; dsimp only [γi]
        rw [hγ', ← Category.assoc, coindCounit_precomp]; congr 2
        simp only [smoothθWLoc, hv, ↓reduceDIte, eW, eqToIso.hom]; rfl
      · dsimp only [γi]
        change γ₀.hom (((Rep.coindFunctor ℤ _).map eW.hom).hom (coindSingle F H _ _)) = _
        rw [map_coindSingle, ← rep_hom_comp_apply]
        have heq : (eqToHom (show Rep.res f (Rep.augmentationIdeal ℤ _) =
            smoothWLoc F H S S' wInf wFin (.inr v) by simp [smoothWLoc, hv, f])) ≫
            eW.hom = 𝟙 _ := eW.inv_hom_id
        rw [heq]
        exact hγs g
    · obtain ⟨γi, bi, h0, θBi, hSE, hγ, hb, _⟩ := exists_bottomComponent F H S S' hS_ram wInf wFin (.inr v)
      exact ⟨γi, bi, h0, θBi, hSE, hγ, hb, fun h ↦ absurd h hv, fun h ↦ absurd h hv, fun h ↦ absurd h hv⟩
  choose γInl bInl h0Inl hSEInl hγInl hbInl hγsInl hbsInl using hinl
  choose γInr bInr h0Inr θBInr hSEInr hγInr hbInr hθInr hbsInr hγsInr using hinr
  let γi : ∀ i : I, Rep.coind (placeDecomp F H S' wInf wFin i).subtype
      (smoothWLoc F H S S' wInf wFin i) ⟶ Rep.leftRegular ℤ (GalG F H)
    | .inl v => γInl v
    | .inr v => γInr v
  let bi : ∀ i : I, Rep.leftRegular ℤ (GalG F H) ⟶ Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' i)
    | .inl v => bInl v
    | .inr v => bInr v
  let θBi : ∀ i : I, Rep.leftRegular ℤ (GalG F H) ⟶ Rep.leftRegular ℤ (GalG F H)
    | .inl _ => 𝟙 _
    | .inr v => θBInr v
  have h0i : ∀ i : I, γi i ≫ bi i = 0 := fun | .inl v => h0Inl v | .inr v => h0Inr v
  have hSEi : ∀ i : I, (ShortComplex.mk (γi i) (bi i) (h0i i)).ShortExact :=
    fun | .inl v => hSEInl v | .inr v => hSEInr v
  have hγi : ∀ i : I, γi i ≫ θBi i =
      coindCounit F H (smoothθWLoc F H S S' wInf wFin i) ≫ Rep.augmentationι ℤ (GalG F H) :=
    fun | .inl v => (Category.comp_id _).trans (hγInl v) | .inr v => hγInr v
  have hbi : ∀ i : I, bi i ≫ TauCeti.permutationAugmentation ℤ (GalG F H) (PlaceFiber F H S S' i) =
      θBi i ≫ Rep.augmentation ℤ (GalG F H) :=
    fun | .inl v => (hbInl v).trans (Category.id_comp _).symm | .inr v => hbInr v
  let γ := Rep.piMap γi
  let bToY := Rep.piMap bi ≫ (placesAbovePiIso F H S S' hSS').hom
  have hγb : γ ≫ bToY = 0 := by
    have h0 : Rep.piMap γi ≫ Rep.piMap bi = 0 :=
      Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ by
        rw [rep_hom_comp_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply]
        exact congr($(h0i i).hom (x i))
    dsimp only [γ, bToY]; rw [← Category.assoc, h0, zero_comp]
  have hSE : (ShortComplex.mk γ bToY hγb).ShortExact :=
    ShortComplex.shortExact_of_iso
      (show ShortComplex.mk (Rep.piMap γi) (Rep.piMap bi) _ ≅ ShortComplex.mk γ bToY hγb from
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (placesAbovePiIso F H S S' hSS')
          (by simp [γ]) (by simp [bToY]))
      (shortExact_pi F H _ _ _ γi bi h0i hSEi)
  let θB := sumPi F H _ θBi
  let θY := TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)
  let i₀ : I := .inl (Classical.arbitrary (InfinitePlace F))
  let sec : Rep.leftRegular ℤ (GalG F H) ⟶ smoothB F H S' :=
    Rep.piLift fun i ↦ if i = i₀ then 𝟙 _ else 0
  have hsec : sec ≫ θB = 𝟙 _ := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
    change θB.hom (sec.hom x) = x
    rw [sumPi_hom_apply, Finset.sum_eq_single i₀]
    · have h1 : (sec.hom x) i₀ = x := by dsimp only [sec]; rw [Rep.piLift_hom_apply]; simp
      rw [h1]; rfl
    · intro i _ hi; have h0 : (sec.hom x) i = 0 := by dsimp only [sec]; rw [Rep.piLift_hom_apply]; simp [hi]
      rw [h0, map_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hepiB : Epi θB := epi_of_epi_fac hsec
  let J := { i : I // i ≠ i₀ }
  let Krep := Rep.pi fun _ : J ↦ Rep.leftRegular ℤ (GalG F H)
  let kIncl : Krep ⟶ smoothB F H S' :=
    Rep.piLift fun i ↦ if hi : i = i₀ then -(sumPi F H _ fun j : J ↦ θBi j.1)
      else Rep.piProj _ ⟨i, hi⟩
  have hkIncl0 : kIncl ≫ θB = 0 := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
    change θB.hom (kIncl.hom x) = 0
    rw [sumPi_hom_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    change (kIncl.hom x) i₀ + ∑ i ∈ Finset.univ.erase i₀, (θBi i).hom ((kIncl.hom x) i) = 0
    have hi0 : (kIncl.hom x) i₀ = -(∑ j : J, (θBi j.1).hom (x j)) := by
      dsimp only [kIncl]; rw [Rep.piLift_hom_apply, dite_eq_left rfl]
      change -((sumPi F H _ fun j : J ↦ θBi j.1).hom x) = _
      rw [sumPi_hom_apply]
    rw [hi0, neg_add_eq_zero]
    refine Finset.sum_nbij (fun j : J ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.1 hi).1⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    have hki : (kIncl.hom x) j.1 = x j := by
      dsimp only [kIncl]; rw [Rep.piLift_hom_apply, dite_eq_right j.2, Rep.piProj_hom_apply]
    rw [hki]
  let eKer : kernel θB ≅ Krep :=
    { hom := Rep.piLift fun j ↦ kernel.ι θB ≫ Rep.piProj _ j.1
      inv := kernel.lift θB kIncl hkIncl0
      hom_inv_id := (cancel_mono (kernel.ι θB)).1 <| by
        rw [Category.assoc, kernel.lift_ι, Category.id_comp]
        refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          have h0 : θB.hom ((kernel.ι θB).hom x) = 0 := by
            rw [← rep_hom_comp_apply, kernel.condition]; rfl
          rw [sumPi_hom_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
          change ((kernel.ι θB).hom x) i₀ + ∑ j ∈ Finset.univ.erase i₀,
              (θBi j).hom (((kernel.ι θB).hom x) j) = 0 at h0
          have h1 : ((kernel.ι θB).hom x) i₀ = -(∑ j ∈ Finset.univ.erase i₀,
              (θBi j).hom (((kernel.ι θB).hom x) j)) := eq_neg_of_add_eq_zero_left h0
          dsimp only [kIncl]
          rw [rep_hom_comp_apply, Rep.piLift_hom_apply, dite_eq_left rfl]
          change -((sumPi F H _ fun j : J ↦ θBi j.1).hom _) = _
          rw [sumPi_hom_apply, h1]; congr 1
          refine Finset.sum_nbij (fun j : J ↦ j.1)
            (fun j _ ↦ Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.1 hj).1⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
          rw [Rep.piLift_hom_apply, rep_hom_comp_apply, Rep.piProj_hom_apply]
        · dsimp only [kIncl]
          rw [rep_hom_comp_apply, Rep.piLift_hom_apply, dite_eq_right hi,
            Rep.piProj_hom_apply, Rep.piLift_hom_apply, rep_hom_comp_apply, Rep.piProj_hom_apply]
      inv_hom_id := Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun j ↦ by
        rw [rep_hom_comp_apply, Rep.piLift_hom_apply, ← rep_hom_comp_apply, kernel.lift_ι_assoc]
        dsimp only [kIncl]
        rw [rep_hom_comp_apply, Rep.piProj_hom_apply, Rep.piLift_hom_apply,
          dite_eq_right j.2, Rep.piProj_hom_apply]; rfl }
  have : Module.Finite ℤ Krep.V := finite_piLeftRegular
  let eKerMod : (kernel θB).ρ.asModule ≃ₗ[MonoidAlgebra ℤ (GalG F H)] (J → MonoidAlgebra ℤ (GalG F H)) :=
    ((Rep.equivalenceModuleMonoidAlgebra.functor.mapIso eKer).toLinearEquiv).trans piLeftRegularAsModuleEquiv
  let basisKer : Module.Basis (Fin (Fintype.card J)) (MonoidAlgebra ℤ (GalG F H)) (kernel θB).ρ.asModule :=
    ((Pi.basisFun (MonoidAlgebra ℤ (GalG F H)) J).reindex (Fintype.equivFin J)).map eKerMod.symm
  obtain ⟨v_cov, hv_cov, _, _, _⟩ := hcov 1
  have hrank_pos : 0 < Fintype.card J := by
    have : Nonempty J := ⟨⟨.inr ⟨v_cov, hv_cov⟩, Sum.inr_ne_inl⟩⟩
    exact Fintype.card_pos
  have hbToY_single : ∀ (i_0 : I) (x₀ : PlaceFiber F H S S' i_0) (b : (smoothB F H S').V),
      (bi i_0).hom (b i_0) = MonoidAlgebra.single x₀ (1 : ℤ) →
      (∀ i, i ≠ i_0 → b i = 0) →
      (Rep.piMap bi).hom b = Pi.single i_0 (MonoidAlgebra.single x₀ (1 : ℤ)) := by
    intro i_0 x₀ b hb0 hb_other
    ext i
    rw [Rep.piMap_hom_apply]
    by_cases hi : i = i_0
    · subst hi; simp [hb0]
    · simp [hi, hb_other i hi]
  refine ⟨{
    γ := γ
    bToY := bToY
    γ_comp_bToY := hγb
    rowWBY_shortExact := hSE
    θB := θB
    comm_γ := by
      dsimp only [γ, θB, smoothθW, sumPi]
      rw [Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, hγi i, Category.assoc]
    comm_Y := by
      have hθY : (placesAbovePiIso F H S S' hSS').hom ≫ θY =
          sumPi F H _ fun i ↦ TauCeti.permutationAugmentation ℤ (GalG F H) (PlaceFiber F H S S' i) := by
        refine Rep.hom_ext <| DFunLike.ext _ _ fun f ↦ ?_
        rw [rep_hom_comp_apply, sumPi_hom_apply]
        dsimp only [placesAbovePiIso, Iso.trans_hom, rep_hom_comp_apply]
        change θY.hom ((ofMulActionIsoCongr ℤ _ _).hom.hom (∑ i, MonoidAlgebra.mapDomain (Sigma.mk i) (f i))) = _
        rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        generalize f i = u
        induction u using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, ha, hb]
        | single x r =>
          rw [MonoidAlgebra.mapDomain_single, TauCeti.ofMulActionIsoCongr_hom_hom_single]
          dsimp only [θY]
          rw [TauCeti.permutationAugmentation_apply, TauCeti.permutationAugmentation_apply]; simp
      dsimp only [bToY, θB]
      rw [Category.assoc, hθY, sumPi, sumPi, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, hbi i, Category.assoc]
    epi_θB := hepiB
    fg_ker_θB := Module.Finite.equiv (Representation.equivOfIso eKer).toLinearEquiv.symm
    proj_ker_θB := Module.Projective.of_basis basisKer
    rankB := Fintype.card J
    rankB_pos := hrank_pos
    basisKerθB := basisKer
    ker_θY_iso := kernelPermutationAugmentationIso F H S
    ker_θY_iso_apply := fun _ ↦ rfl
    θB_inl_single := fun v x b hb0 hb_other ↦ by
      dsimp only [θB]; rw [sumPi_hom_apply, Finset.sum_eq_single (.inl v)]
      · rw [hb0]; rfl
      · intro i _ hi; rw [hb_other i hi, map_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    θB_inr_single := fun v x b hb0 hb_other ↦ by
      dsimp only [θB]; rw [sumPi_hom_apply, Finset.sum_eq_single (.inr ⟨v.1, hSS' v.2⟩)]
      · rw [hb0]; change (θBInr ⟨v.1, hSS' v.2⟩).hom x = x
        rw [hθInr ⟨v.1, hSS' v.2⟩ v.2]; rfl
      · intro i _ hi; rw [hb_other i hi, map_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    bToY_inl_single := fun v b hb0 hb_other ↦ by
      dsimp only [bToY]
      rw [rep_hom_comp_apply, hbToY_single (.inl v) (wInf v) b (by rw [hb0]; exact hbsInl v) hb_other]
      dsimp only [placesAbovePiIso, Iso.trans_hom, rep_hom_comp_apply]
      let f : ∀ i : I, (Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' i)).V :=
        Pi.single (.inl v) (MonoidAlgebra.single (wInf v) (1 : ℤ))
      change (ofMulActionIsoCongr ℤ _ _).hom.hom (∑ i, MonoidAlgebra.mapDomain (Sigma.mk i) (f i)) = _
      rw [Finset.sum_eq_single (.inl v)]
      · simp only [f, Pi.single_eq_same, MonoidAlgebra.mapDomain_single,
          TauCeti.ofMulActionIsoCongr_hom_hom_single]
        rfl
      · intro i _ hi; simp [f, hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    bToY_inr_single := fun v b hb0 hb_other ↦ by
      dsimp only [bToY]
      rw [rep_hom_comp_apply, hbToY_single (.inr ⟨v.1, hSS' v.2⟩) ⟨(wFin v.1).1, (wFin v.1).2, v.2⟩ b
        (by rw [hb0]; exact hbsInr ⟨v.1, hSS' v.2⟩ v.2) hb_other]
      dsimp only [placesAbovePiIso, Iso.trans_hom, rep_hom_comp_apply]
      let f : ∀ i : I, (Rep.ofMulAction ℤ (GalG F H) (PlaceFiber F H S S' i)).V :=
        Pi.single (.inr ⟨v.1, hSS' v.2⟩) (MonoidAlgebra.single ⟨(wFin v.1).1, (wFin v.1).2, v.2⟩ (1 : ℤ))
      change (ofMulActionIsoCongr ℤ _ _).hom.hom (∑ i, MonoidAlgebra.mapDomain (Sigma.mk i) (f i)) = _
      rw [Finset.sum_eq_single (.inr ⟨v.1, hSS' v.2⟩)]
      · simp only [f, Pi.single_eq_same, MonoidAlgebra.mapDomain_single,
          TauCeti.ofMulActionIsoCongr_hom_hom_single]
        congr 1; apply Sum.inr.inj_iff.mpr; apply Subtype.ext; apply HeightOneSpectrum.ext
        rw [TauCeti.sigmaPrimesOverEquivPrimesAbove_apply_asIdeal,
          HeightOneSpectrum.liesOverEquivPrimesOver_apply]; rfl
      · intro i _ hi; simp [f, hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    γ_inl_coindSingle := fun v g w hw0 hw_other ↦ by
      refine ⟨?_, fun i hi ↦ ?_⟩
      · dsimp only [γ]; rw [Rep.piMap_hom_apply, hw0]
        exact hγsInl v g
      · dsimp only [γ]; rw [Rep.piMap_hom_apply, hw_other i hi, map_zero]
    γ_inr_coindSingle := fun v g w hw0 hw_other ↦ by
      refine ⟨?_, fun i hi ↦ ?_⟩
      · dsimp only [γ]; rw [Rep.piMap_hom_apply, hw0]
        exact hγsInr ⟨v.1, hSS' v.2⟩ v.2 g
      · dsimp only [γ]; rw [Rep.piMap_hom_apply, hw_other i hi, map_zero]
    γ_support := fun i w hw j hj ↦ by
      dsimp only [γ]; rw [Rep.piMap_hom_apply, hw j hj, map_zero]
  }⟩

end Lib.BrumerStark.RitterWeiss
