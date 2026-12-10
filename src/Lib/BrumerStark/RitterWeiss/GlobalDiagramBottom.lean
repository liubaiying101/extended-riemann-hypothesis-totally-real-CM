module

public import Lib.BrumerStark.RitterWeiss.GlobalBottomComponents
import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Bottom Envelope Diagram `0 → W → B → Y_{H,S} → 0` (DK eq. (143), `S_ram' = ∅`)

Assembles the per-place components from `GlobalBottomComponents` into the global bottom envelope
`0 → W —γ→ B —bToY→ Y_{H,S} → 0` mapping onto `0 → ΔG → ℤ[G] → ℤ → 0`, with `B` and `ker θB`
finitely generated over `ℤ` and projective over `ℤ[G]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

private def piLeftRegularAsModuleEquiv {G α : Type} [Group G] :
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

private lemma finite_piLeftRegular {G α : Type} [Group G] [Finite G] [Finite α] :
    Module.Finite ℤ (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).V := by
  have : Module.Finite ℤ (MonoidAlgebra ℤ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  exact Module.Finite.pi

private lemma projective_piLeftRegular {G α : Type} [Group G] [Fintype α] :
    Module.Projective (MonoidAlgebra ℤ G) (Rep.pi fun _ : α ↦ Rep.leftRegular ℤ G).ρ.asModule := by
  have : Module.Free (MonoidAlgebra ℤ G) (α → MonoidAlgebra ℤ G) := Module.Free.pi _ _
  exact Module.Projective.of_equiv (piLeftRegularAsModuleEquiv (G := G) (α := α)).symm

/-- Assembles the bottom envelope `0 → W —γ→ B —bToY→ Y_{H,S} → 0` mapping onto
`0 → ΔG → ℤ[G] → ℤ → 0` (DK eq. (143), `S_ram' = ∅`). -/
theorem exists_bottomDiagram (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hSS' : S ⊆ S')
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    ∃ (γ : smoothW F H S S' wInf wFin ⟶ smoothB F H S')
      (bToY : smoothB F H S' ⟶ Rep.of (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S)))
      (γ_comp_bToY : γ ≫ bToY = 0)
      (θB : smoothB F H S' ⟶ Rep.leftRegular ℤ (GalG F H))
      (θY : Rep.of (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) ⟶
        Rep.trivial ℤ (GalG F H) ℤ),
      (ShortComplex.mk γ bToY γ_comp_bToY).ShortExact ∧
      γ ≫ θB = smoothθW F H S S' wInf wFin ≫ Rep.augmentationι ℤ (GalG F H) ∧
      bToY ≫ θY = θB ≫ Rep.augmentation ℤ (GalG F H) ∧
      Epi (smoothθW F H S S' wInf wFin) ∧ Epi θB ∧
      Module.Finite ℤ (smoothB F H S').V ∧
      Module.Projective (MonoidAlgebra ℤ (GalG F H)) (smoothB F H S').ρ.asModule ∧
      Module.Projective (MonoidAlgebra ℤ (GalG F H)) (kernel θB).ρ.asModule ∧
      Module.Finite ℤ (kernel θB).V ∧
      Nonempty (kernel θY ≅ Rep.of (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
        (PlacesAbove F H Finset.univ S)).toRepresentation) := by
  classical
  let I := InfinitePlace F ⊕ S'
  choose γi bi h0i θBi hSEi hγi hbi hθinl using
    fun i ↦ exists_bottomComponent F H S S' hS_ram wInf wFin i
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
      rw [h1, hθinl i₀ _ rfl]; rfl
    · intro i _ hi; have h0 : (sec.hom x) i = 0 := by dsimp only [sec]; rw [Rep.piLift_hom_apply]; simp [hi]
      rw [h0, map_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hepiB : Epi θB := epi_of_epi_fac hsec
  let Krep := Rep.pi fun _ : { i : I // i ≠ i₀ } ↦ Rep.leftRegular ℤ (GalG F H)
  let kIncl : Krep ⟶ smoothB F H S' :=
    Rep.piLift fun i ↦ if hi : i = i₀ then -(sumPi F H _ fun j : { j : I // j ≠ i₀ } ↦ θBi j.1)
      else Rep.piProj _ ⟨i, hi⟩
  have hkIncl0 : kIncl ≫ θB = 0 := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
    change θB.hom (kIncl.hom x) = 0
    rw [sumPi_hom_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hθinl i₀ _ rfl]
    change (kIncl.hom x) i₀ + ∑ i ∈ Finset.univ.erase i₀, (θBi i).hom ((kIncl.hom x) i) = 0
    have hi0 : (kIncl.hom x) i₀ = -(∑ j : { j : I // j ≠ i₀ }, (θBi j.1).hom (x j)) := by
      dsimp only [kIncl]; rw [Rep.piLift_hom_apply, dite_eq_left rfl]
      change -((sumPi F H _ fun j : { j : I // j ≠ i₀ } ↦ θBi j.1).hom x) = _
      rw [sumPi_hom_apply]
    rw [hi0, neg_add_eq_zero]
    refine Finset.sum_nbij (fun j : { j : I // j ≠ i₀ } ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.1 hi).1⟩, Finset.mem_univ _, rfl⟩) (fun j _ ↦ ?_)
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
          rw [sumPi_hom_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hθinl i₀ _ rfl] at h0
          have h1 : ((kernel.ι θB).hom x) i₀ = -(∑ j ∈ Finset.univ.erase i₀,
              (θBi j).hom (((kernel.ι θB).hom x) j)) := eq_neg_of_add_eq_zero_left h0
          dsimp only [kIncl]
          rw [rep_hom_comp_apply, Rep.piLift_hom_apply, dite_eq_left rfl]
          change -((sumPi F H _ fun j : { j : I // j ≠ i₀ } ↦ θBi j.1).hom _) = _
          rw [sumPi_hom_apply, h1]; congr 1
          refine Finset.sum_nbij (fun j : { j : I // j ≠ i₀ } ↦ j.1)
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
  have : Module.Projective (MonoidAlgebra ℤ (GalG F H)) Krep.ρ.asModule := projective_piLeftRegular
  have : Module.Finite ℤ Krep.V := finite_piLeftRegular
  let eKerMod : (kernel θB).ρ.asModule ≃ₗ[MonoidAlgebra ℤ (GalG F H)] Krep.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.mapIso eKer).toLinearEquiv
  refine ⟨γ, bToY, hγb, θB, θY, hSE, ?_, ?_, epi_smoothθW F H S S' hcov wInf wFin, hepiB,
    finite_piLeftRegular, projective_piLeftRegular,
    Module.Projective.of_equiv eKerMod.symm,
    Module.Finite.equiv (Representation.equivOfIso eKer).toLinearEquiv.symm,
    ⟨kernelPermutationAugmentationIso F H S⟩⟩
  · dsimp only [γ, θB, smoothθW, sumPi]
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, hγi i, Category.assoc]
  · have hθY : (placesAbovePiIso F H S S' hSS').hom ≫ θY =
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
        rw [TauCeti.permutationAugmentation_apply, TauCeti.permutationAugmentation_apply]
        simp
    dsimp only [bToY, θB]
    rw [Category.assoc, hθY, sumPi, sumPi, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, hbi i, Category.assoc]

end Lib.BrumerStark.RitterWeiss
