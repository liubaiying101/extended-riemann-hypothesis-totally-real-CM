module

public import Lib.BrumerStark.DyadicRW.ConeExactRay
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The Maps `coneIncl` and `coneProj` for `DyadicCone` (DKSW Lemma 4.5, BS2 Lemma 2.1)

Defines `coneIncl : Cl_S^T(H) → DyadicCone` and `coneProj : DyadicCone → X_{H, S}` and the auxiliary
lemmas on local relation elements used in the exactness proofs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section ExactSequence

open scoped Pointwise

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [IsGalois F H] in
private lemma under_smul_primesAbove {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : GalG F H) (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _))) :
    (g • w).val.under (𝓞 F) = w.val.under (𝓞 F) := by
  obtain ⟨⟨⟨v, hv⟩, P⟩, rfl⟩ := (sigmaPrimesOverEquivPrimesAbove (𝓞 F) (𝓞 H) (S : Set _)).surjective w
  rw [← TauCeti.sigmaPrimesOverEquivPrimesAbove_smul]
  refine HeightOneSpectrum.ext ?_
  change ((sigmaPrimesOverEquivPrimesAbove (𝓞 F) (𝓞 H) (S : Set _)) ⟨⟨v, hv⟩, g • P⟩).val.asIdeal.comap _ =
    ((sigmaPrimesOverEquivPrimesAbove (𝓞 F) (𝓞 H) (S : Set _)) ⟨⟨v, hv⟩, P⟩).val.asIdeal.comap _
  simp only [sigmaPrimesOverEquivPrimesAbove_apply_asIdeal]
  exact (g • P).2.2.over.symm.trans P.2.2.over

lemma cex_chosenPlaceAbove_smul_eq_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (v₁ v₂ : S) (g₁ g₂ : GalG F H) :
    g₁ • chosenPlaceAbove F H S C v₁ = g₂ • chosenPlaceAbove F H S C v₂ ↔
      v₁ = v₂ ∧ g₂⁻¹ * g₁ ∈ MulAction.stabilizer (GalG F H) (C.wFin v₁.1).1.asIdeal := by
  have hw_eq (v : S) : ∃ w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _)),
      chosenPlaceAbove F H S C v = Sum.inr w ∧ w.val = (C.wFin v.1).1 ∧ w.val.under (𝓞 F) = v.1 :=
    ⟨_, rfl, rfl, HeightOneSpectrum.ext (C.wFin v.1).2.over.symm⟩
  obtain ⟨w₁, hw₁, hw₁_val, hw₁_u⟩ := hw_eq v₁; obtain ⟨w₂, hw₂, hw₂_val, hw₂_u⟩ := hw_eq v₂
  rw [hw₁, hw₂]; change (Sum.inr (g₁ • w₁) : PlacesAbove F H ∅ S) = Sum.inr (g₂ • w₂) ↔ _; rw [Sum.inr.inj_iff]
  constructor
  · intro h
    have hu : v₁ = v₂ := Subtype.ext <| by
      have := congrArg (fun w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _)) ↦ w.val.under (𝓞 F)) h
      rwa [under_smul_primesAbove, under_smul_primesAbove, hw₁_u, hw₂_u] at this
    subst hu; have hw12 : w₁ = w₂ := Subtype.ext (hw₁_val.trans hw₂_val.symm); subst hw12
    refine ⟨rfl, ?_⟩; change (g₂⁻¹ * g₁) • (C.wFin v₁.1).1.asIdeal = (C.wFin v₁.1).1.asIdeal
    rw [← hw₁_val, ← TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, mul_smul, h, inv_smul_smul]
  · rintro ⟨rfl, hstab⟩; have hw12 : w₁ = w₂ := Subtype.ext (hw₁_val.trans hw₂_val.symm); subst hw12
    have hinv : (g₂⁻¹ * g₁) • w₁ = w₁ := by
      apply Subtype.ext; apply HeightOneSpectrum.ext
      rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, hw₁_val]
      exact MulAction.mem_stabilizer_iff.mp hstab
    rw [mul_smul, inv_smul_eq_iff] at hinv; exact hinv

lemma cex_splittingToGroupRing_apply (y : (globalSplittingModule F H).ρ.asModule) :
    splittingToGroupRing F H y = (Rep.augmentationι ℤ (GalG F H)).hom
      ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((globalSplittingModule F H).ρ.asModuleEquiv y)) := by
  erw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply]

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma cex_coeff_mapDomain_ {α β : Type*} (f : α → β) (x : MonoidAlgebra ℤ α) (b : β) :
    (MonoidAlgebra.mapDomain f x).coeff b = (Finsupp.mapDomain f x.coeff) b := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [MonoidAlgebra.mapDomain_add, Finsupp.mapDomain_add]
  | single a r => simp [MonoidAlgebra.mapDomain_single, Finsupp.mapDomain_single]

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma cex_monoidAlgebra_mapDomain_comp {α β γ : Type*} (g : β → γ) (f : α → β) (x : MonoidAlgebra ℤ α) :
    MonoidAlgebra.mapDomain (g ∘ f) x = MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) := by
  ext a
  rw [cex_coeff_mapDomain_, cex_coeff_mapDomain_]
  have hfc : (MonoidAlgebra.mapDomain f x).coeff = Finsupp.mapDomain f x.coeff := by
    ext b; exact cex_coeff_mapDomain_ f x b
  rw [hfc]
  exact congrArg (fun h : γ →₀ ℤ ↦ h a) Finsupp.mapDomain_comp

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma cex_monoidAlgebra_mapDomain_sum {ι α β : Type*} (f : α → β) (s : Finset ι)
    (g : ι → MonoidAlgebra ℤ α) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.mapDomain_add, ih]

lemma cex_splittingToGroupRing_psi (C : DyadicPlaceChoice F H) (v : HeightOneSpectrum (𝓞 F))
    (x : letI := (C.wFin v).2; (localSplittingModule (F := F) (H := H) v (C.wFin v).1).V) :
    letI := (C.wFin v).2
    let e := MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v (C.wFin v).1)
      ⟨HeightOneSpectrum.decompositionHom_injective v (C.wFin v).1,
       HeightOneSpectrum.decompositionHom_surjective v (C.wFin v).1⟩
    splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v).hom x)) =
      MonoidAlgebra.mapDomain (MulAction.stabilizer (GalG F H) (C.wFin v).1.asIdeal).subtype
        (MonoidAlgebra.mapDomain e.symm.toMonoidHom ((Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom x))) := by
  let f := HeightOneSpectrum.decompositionHom v (C.wFin v).1
  let hf : Function.Bijective f := ⟨HeightOneSpectrum.decompositionHom_injective v (C.wFin v).1, HeightOneSpectrum.decompositionHom_surjective v (C.wFin v).1⟩
  let e := MulEquiv.ofBijective f hf
  let D := MulAction.stabilizer (GalG F H) (C.wFin v).1.asIdeal
  rw [cex_splittingToGroupRing_apply, LinearEquiv.apply_symm_apply]
  have hproj := ConcreteCategory.congr_hom (C.ψ_proj v) x
  have hproj' : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom ((C.ψ v).hom x) =
      (augIdealMap (k := ℤ) (D.subtype.comp e.symm.toMonoidHom)).hom ((Rep.splittingModuleProj _ _).hom x) := hproj
  rw [hproj']
  have hcomp := ConcreteCategory.congr_hom (augIdealMap_comp_augmentationι (k := ℤ) (D.subtype.comp e.symm.toMonoidHom))
    ((Rep.splittingModuleProj (localUnitsRep v (C.wFin v).1) (localFundamentalClass v (C.wFin v).1)).hom x)
  have hcomp' : (Rep.augmentationι ℤ (GalG F H)).hom ((augIdealMap (k := ℤ) (D.subtype.comp e.symm.toMonoidHom)).hom ((Rep.splittingModuleProj _ _).hom x)) =
      MonoidAlgebra.mapDomain (D.subtype.comp e.symm.toMonoidHom) ((Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom x)) := hcomp
  rw [hcomp']
  exact cex_monoidAlgebra_mapDomain_comp D.subtype e.symm.toMonoidHom _

private lemma mapDomain_subtype_smul_chosenPlace (S : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (v : S) (a : MonoidAlgebra ℤ (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal)) :
    MonoidAlgebra.mapDomain (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal).subtype a •
        (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv.symm (MonoidAlgebra.single (chosenPlaceAbove F H S C v) (1 : ℤ)) =
      (MonoidAlgebra.augmentation ℤ _ a) •
        (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv.symm (MonoidAlgebra.single (chosenPlaceAbove F H S C v) (1 : ℤ)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, zero_smul, zero_smul]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, add_smul, map_add, add_smul, hx, hy]
  | single d c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.augmentation_single]
    apply (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply,
      LinearEquiv.apply_symm_apply, map_zsmul, LinearEquiv.apply_symm_apply]
    change c • Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S) (d : GalG F H) (MonoidAlgebra.single (chosenPlaceAbove F H S C v) (1 : ℤ)) = _
    rw [Representation.ofMulAction_single, (cex_chosenPlaceAbove_smul_eq_iff F H S C v v d.1 1).mpr ⟨rfl, by simp⟩, one_smul]

/-- The local relation submodule `coneRelSubmodule` lies in `ker(coneKerToX)`. -/
theorem coneRelSubmodule_le_ker_coneKerToX (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) :
    coneRelSubmodule F H S T C ≤ LinearMap.ker (coneKerToX F H S C) := by
  classical
  rw [coneRelSubmodule, Submodule.span_le]; rintro z (⟨j, rfl⟩ | ⟨v, x, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv.injective
    apply Subtype.ext; rw [map_zero, Submodule.coe_zero]
    erw [LinearEquiv.apply_symm_apply]
    change (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv (conePlaceMap F H S C 0) = 0
    rw [map_zero, map_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv.injective
    apply Subtype.ext; rw [map_zero, Submodule.coe_zero]
    erw [LinearEquiv.apply_symm_apply]
    change (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
      (conePlaceMap F H S C (localRelElem F H S C v x).1.2) = 0
    rw [← map_zero (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv]
    apply congrArg (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
    change conePlaceMap F H S C (localRelElem F H S C v x).1.2 = 0
    simp only [conePlaceMap, LinearMap.coe_mk, AddHom.coe_mk, localRelElem, Pi.neg_apply, neg_smul]
    rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by rw [Pi.single_eq_of_ne hv', zero_smul, neg_zero]) (fun hv ↦ absurd (Finset.mem_univ v) hv),
      Pi.single_eq_same, cex_splittingToGroupRing_psi F H C v.1 x, mapDomain_subtype_smul_chosenPlace]
    have hlo := (C.wFin v.1).2
    let e := MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1)
      ⟨HeightOneSpectrum.decompositionHom_injective v.1 (C.wFin v.1).1, HeightOneSpectrum.decompositionHom_surjective v.1 (C.wFin v.1).1⟩
    have haug : MonoidAlgebra.augmentation ℤ _ (MonoidAlgebra.mapDomain e.symm.toMonoidHom ((Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom x))) = 0 := by
      have h1 : ∀ y : MonoidAlgebra ℤ _, MonoidAlgebra.augmentation ℤ _ (MonoidAlgebra.mapDomain e.symm.toMonoidHom y) = MonoidAlgebra.augmentation ℤ _ y := fun y ↦ by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [MonoidAlgebra.mapDomain_add, map_add]; erw [hp, hq]
        | single g r => simp [MonoidAlgebra.mapDomain_single]
      rw [h1, ← Rep.augmentation_hom_apply, Rep.augmentationι_comp_augmentation_apply]
    change -(MonoidAlgebra.augmentation ℤ _ (MonoidAlgebra.mapDomain e.symm.toMonoidHom ((Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom x))) • _) = 0
    rw [haug, zero_smul, neg_zero]

/-- Canonical `ℤ[G]`-linear inclusion `Cl_S^T(H) → DyadicCone F H S T C` (DKSW eq. (5)). -/
def coneIncl (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H) :
    rayClassSModule F H S T →ₗ[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C :=
  (Submodule.liftQ (LinearMap.ker (ideleClassToRayClassSLinear F H S T))
      ((coneRelSubmodule F H S T C).mkQ ∘ₗ ideleClassToConeKer F H S)
      (ideleClass_to_rayClassS_ker_le_coneRel F H S T C)) ∘ₗ
    ((ideleClassToRayClassSLinear F H S T).quotKerEquivOfSurjective
      (ideleClassToRayClassSLinear_surjective F H S T)).symm.toLinearMap

/-- Canonical `ℤ[G]`-linear projection `DyadicCone F H S T C → X_{H, S}` (DKSW eq. (5)). -/
def coneProj (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H) :
    DyadicCone F H S T C →ₗ[MonoidAlgebra ℤ (GalG F H)] degreeZeroPlacesModule F H ∅ S :=
  Submodule.liftQ (coneRelSubmodule F H S T C) (coneKerToX F H S C)
    (coneRelSubmodule_le_ker_coneKerToX F H S T C)

lemma cex_coneIncl_apply_ideleClass (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (c : (ideleClassRep F H).ρ.asModule) :
    coneIncl F H S T C (ideleClassToRayClassSLinear F H S T c) = (coneRelSubmodule F H S T C).mkQ (ideleClassToConeKer F H S c) := by
  have hq : ((ideleClassToRayClassSLinear F H S T).quotKerEquivOfSurjective
      (ideleClassToRayClassSLinear_surjective F H S T)).symm (ideleClassToRayClassSLinear F H S T c) =
      Submodule.Quotient.mk c := by rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [coneIncl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]

lemma cex_localRelElem_zero {S : Finset (HeightOneSpectrum (𝓞 F))} (C : DyadicPlaceChoice F H) (v : S) :
    localRelElem F H S C v 0 = 0 := by
  classical
  apply Subtype.ext; apply Prod.ext
  · simp [localRelElem, map_zero]
  · simp [localRelElem, map_zero]

lemma cex_localRelElem_add {S : Finset (HeightOneSpectrum (𝓞 F))} (C : DyadicPlaceChoice F H) (v : S)
    (x₁ x₂ : letI := (C.wFin v.1).2; (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V) :
    localRelElem F H S C v (x₁ + x₂) = localRelElem F H S C v x₁ + localRelElem F H S C v x₂ := by
  classical
  apply Subtype.ext; apply Prod.ext
  · simp [localRelElem, map_add]
  · funext v'
    rw [Submodule.coe_add, Prod.snd_add, Pi.add_apply]
    dsimp only [localRelElem, Submodule.coe_mk]
    rw [map_add, map_add, map_add, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
      Pi.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> abel

lemma cex_localRelElem_zsmul {S : Finset (HeightOneSpectrum (𝓞 F))} (C : DyadicPlaceChoice F H) (v : S) (k : ℤ)
    (x : letI := (C.wFin v.1).2; (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V) :
    localRelElem F H S C v (k • x) = k • localRelElem F H S C v x := by
  classical
  apply Subtype.ext; apply Prod.ext
  · simp [localRelElem, map_zsmul]
  · funext v'
    rw [Submodule.coe_smul_of_tower, Prod.smul_snd, Pi.smul_apply]
    dsimp only [localRelElem, Submodule.coe_mk]
    rw [Pi.neg_apply, Pi.neg_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with hv
    · subst hv
      rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, smul_neg, zsmul_eq_mul]
    · simp

lemma cex_localRelElem_smul_decomp {S : Finset (HeightOneSpectrum (𝓞 F))} (C : DyadicPlaceChoice F H) (v : S)
    (d : MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal)
    (x : letI := (C.wFin v.1).2; (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V) :
    letI := (C.wFin v.1).2
    localRelElem F H S C v ((localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).ρ (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1 d) x) =
      MonoidAlgebra.single (d : GalG F H) (1 : ℤ) • localRelElem F H S C v x := by
  classical
  have hcomm := Rep.hom_comm_apply (C.ψ v.1) d x
  have hcomm' : (C.ψ v.1).hom ((localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).ρ (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1 d) x) =
      (globalSplittingModule F H).ρ d.1 ((C.ψ v.1).hom x) := hcomm
  have hy : (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom ((localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).ρ (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1 d) x)) =
      MonoidAlgebra.single (d : GalG F H) (1 : ℤ) • (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x) := by
    apply (globalSplittingModule F H).ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]
    exact hcomm'
  apply Subtype.ext; apply Prod.ext; exact hy
  funext v'
  rw [Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply]
  dsimp only [localRelElem, Submodule.coe_mk]
  rw [Pi.neg_apply, Pi.neg_apply, hy, LinearMap.map_smul (splittingToGroupRing F H),
    Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [smul_eq_mul]

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma cex_single_one_mul_mapDomain {D : Subgroup (GalG F H)} (g : GalG F H) (a : MonoidAlgebra ℤ D) :
    MonoidAlgebra.single g (1 : ℤ) * MonoidAlgebra.mapDomain D.subtype a = MonoidAlgebra.mapDomain (fun d : D ↦ g * d.1) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, mul_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single d c => simp [MonoidAlgebra.mapDomain_single]

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma cex_monoidAlgebra_coeff_sum {ι α : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℤ α) (a : α) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

omit [NumberField F] [NumberField H] [IsGalois F H] in
private lemma monoidAlgebra_mapDomain_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapDomain f : MonoidAlgebra ℤ α → MonoidAlgebra ℤ β) :=
  MonoidAlgebra.mapDomain_injective hf

lemma cex_ofAdicCompletion_mem_smoothSIdeles (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (C : DyadicPlaceChoice F H) (v : S) (u : ((C.wFin v.1).1.adicCompletion H)ˣ) :
    IdeleGroup.ofAdicCompletion (𝓞 H) H (C.wFin v.1).1 u ∈ smoothSIdeles F H S T := by
  classical
  set w := (C.wFin v.1).1; have hu : w.under (𝓞 F) = v.1 := HeightOneSpectrum.ext (C.wFin v.1).2.over.symm
  refine ⟨mem_sIdeles_iff.2 fun w' hw' ↦ ?_, mem_ideleCongrOneSubgroup_iff.2 ⟨fun w' hw' ↦ ?_, fun _ h ↦ by simp [smoothingModulusT] at h⟩⟩
  · have hne : w' ≠ w := fun h ↦ hw' (h ▸ hu.symm ▸ v.2)
    rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne, Units.val_one, map_one]
  · have hne : w' ≠ w := fun h ↦ by
      rw [h] at hw'
      have hprod : ∀ T' : Finset (HeightOneSpectrum (𝓞 F)), (∏ t ∈ T', rayIdeal F H t) ≤ w.asIdeal → ∃ t ∈ T', rayIdeal F H t ≤ w.asIdeal := by
        intro T'; induction T' using Finset.induction_on with
        | empty => simp [Ideal.one_eq_top, top_le_iff, w.isPrime.ne_top]
        | insert t s hts ih =>
          rw [Finset.prod_insert hts]; intro hd; rcases w.isPrime.mul_le.mp hd with ht | hs
          · exact ⟨t, Finset.mem_insert_self t s, ht⟩
          · obtain ⟨t', ht', hle⟩ := ih hs; exact ⟨t', Finset.mem_insert_of_mem ht', hle⟩
      obtain ⟨t, htT, hle⟩ := hprod T (Ideal.dvd_iff_le.mp hw')
      have htv : t = v.1 := HeightOneSpectrum.ext <| t.isMaximal.eq_of_le v.1.isPrime.ne_top <| (Ideal.le_comap_of_map_le hle).trans (le_of_eq (C.wFin v.1).2.over.symm)
      exact Finset.disjoint_left.mp hST v.2 (htv ▸ htT)
    rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne, Units.val_one, sub_self, map_zero]; exact OrderBot.bot_le _

end ExactSequence

end Lib.BrumerStark.DyadicRW
