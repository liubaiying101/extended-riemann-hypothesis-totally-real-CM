module

public import Lib.BrumerStark.DyadicRW.ConeExactIncl
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import Mathlib.Tactic.Lemma

/-!
# Independence of `DyadicCone` from the Splitting Maps `ψ_v`

For two `DyadicPlaceChoice`s with the same chosen primes `wFin`, the cones are isomorphic
compatibly with `coneIncl` and `coneProj` (via `H¹(D_v, C_H) = 0`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise AdicCompletionExtension AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section SplittingIndependence

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Independence of `DyadicCone` from the choice of local-to-global splitting maps `ψ_v` for the
same chosen primes `wFin` (via `H¹(D_v, C_H) = 0`), preserving `coneIncl` and `coneProj`. -/
private lemma isZero_H1_res_ideleClassRep (F H : Type) [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsGalois F H] (D : Subgroup (GalG F H)) :
    IsZero (groupCohomology (Rep.res D.subtype (ideleClassRep F H)) 1) := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  have := (globalClassFormation F).h1_subgroupLayer L (D.comap (layerGalEquiv ι).toMonoidHom)
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (globalLayerSubgroupIso F H D 1).symm

private lemma exists_splittingDiff_elem (F H : Type) [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsGalois F H]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (ψ₁ ψ₂ : Rep.res (HeightOneSpectrum.decompositionHom v w)
        (localSplittingModule (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (globalSplittingModule F H))
    (hi : (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl _ _) ≫ ψ₁ =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl _ _) ≫ ψ₂)
    (hp₁ : ψ₁ ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype)
    (hp₂ : ψ₂ ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype) :
    ∃ c : (ideleClassRep F H).ρ.asModule,
      ∀ x : (localSplittingModule (F := F) (H := H) v w).V,
        (globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x) -
          (globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₂.hom x) =
          splittingToGroupRing F H
            ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x)) •
            repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) c := by
  classical
  let f := HeightOneSpectrum.decompositionHom v w
  have hf : Function.Bijective f :=
    ⟨HeightOneSpectrum.decompositionHom_injective v w, HeightOneSpectrum.decompositionHom_surjective v w⟩
  let e := MulEquiv.ofBijective f hf
  let D := MulAction.stabilizer (GalG F H) w.asIdeal
  let G_loc := w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H
  let inclG := Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  let projG := Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  let inclL := Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w)
    (localFundamentalClass (F := F) (H := H) v w)
  let projL := Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
    (localFundamentalClass (F := F) (H := H) v w)
  let δ_spl := ψ₁ - ψ₂
  have hδ_inc : (Rep.resFunctor f).map inclL ≫ δ_spl = 0 := by
    change (Rep.resFunctor f).map inclL ≫ (ψ₁ - ψ₂) = 0
    rw [Preadditive.comp_sub, hi, sub_self]
  have hδ_proj : δ_spl ≫ (Rep.resFunctor D.subtype).map projG = 0 := by
    change (ψ₁ - ψ₂) ≫ (Rep.resFunctor D.subtype).map projG = 0
    rw [Preadditive.sub_comp, hp₁, hp₂, sub_self]
  let δ_aug : Rep.augmentationIdeal ℤ G_loc →+ (ideleClassRep F H).V :=
    { toFun := fun u ↦ (Rep.splittingModuleEquiv (ideleClassRep F H) (globalFundamentalClass F H)
        (δ_spl.hom (Rep.splittingModuleMk (localUnitsRep (F := F) (H := H) v w)
          (localFundamentalClass (F := F) (H := H) v w) u 0))).2
      map_zero' := by
        have hmk : Rep.splittingModuleMk (localUnitsRep (F := F) (H := H) v w)
            (localFundamentalClass (F := F) (H := H) v w) 0 0 = 0 := by
          apply (Rep.splittingModuleEquiv _ _).injective; ext <;> simp
        simp [hmk]
      map_add' := fun u₁ u₂ ↦ by
        have hmk : Rep.splittingModuleMk (localUnitsRep (F := F) (H := H) v w)
            (localFundamentalClass (F := F) (H := H) v w) (u₁ + u₂) 0 =
            Rep.splittingModuleMk _ _ u₁ 0 + Rep.splittingModuleMk _ _ u₂ 0 := by
          apply (Rep.splittingModuleEquiv _ _).injective; ext <;> simp
        simp [hmk] }
  have hδ_eq (x : (localSplittingModule (F := F) (H := H) v w).V) :
      δ_spl.hom x = inclG.hom (δ_aug (projL.hom x)) := by
    let x₀ := Rep.splittingModuleMk (localUnitsRep (F := F) (H := H) v w)
      (localFundamentalClass (F := F) (H := H) v w) (projL.hom x) 0
    have hdiff_fst : (Rep.splittingModuleEquiv _ _ (x - x₀)).1 = 0 := by
      apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ G_loc; simp [x₀, projL]
    have hdiff : x - x₀ = inclL.hom (Rep.splittingModuleEquiv _ _ (x - x₀)).2 := by
      apply (Rep.splittingModuleEquiv _ _).injective
      rw [Rep.splittingModuleEquiv_incl_apply]; exact Prod.ext hdiff_fst rfl
    have h0 : δ_spl.hom x = δ_spl.hom x₀ := sub_eq_zero.mp <| by
      rw [← map_sub, hdiff]; exact ConcreteCategory.congr_hom hδ_inc _
    have hp0 : (Rep.splittingModuleEquiv _ _ (δ_spl.hom x₀)).1 = 0 := by
      rw [← Rep.splittingModuleProj_apply]; exact ConcreteCategory.congr_hom hδ_proj x₀
    rw [h0]; apply (Rep.splittingModuleEquiv _ _).injective
    rw [Rep.splittingModuleEquiv_incl_apply]; exact Prod.ext hp0 rfl
  have hδ_comm (d : D) (u : Rep.augmentationIdeal ℤ G_loc) :
      δ_aug ((Rep.augmentationIdeal ℤ G_loc).ρ (f d) u) =
        (ideleClassRep F H).ρ d.1 (δ_aug u) := by
    apply Rep.splittingModuleIncl_injective (ideleClassRep F H) (globalFundamentalClass F H)
    let x₀ := Rep.splittingModuleMk (localUnitsRep (F := F) (H := H) v w)
      (localFundamentalClass (F := F) (H := H) v w) u 0
    have hp_act : projL.hom ((Rep.res f (localSplittingModule (F := F) (H := H) v w)).ρ d x₀) =
        (Rep.augmentationIdeal ℤ G_loc).ρ (f d) u :=
      (Rep.hom_comm_apply projL (f d) x₀).trans <| congrArg _ <| by
        rw [Rep.splittingModuleProj_apply, Rep.splittingModuleEquiv_mk]
    calc inclG.hom (δ_aug ((Rep.augmentationIdeal ℤ G_loc).ρ (f d) u))
        = δ_spl.hom ((Rep.res f _).ρ d x₀) := by rw [hδ_eq, hp_act]
      _ = (Rep.res D.subtype (globalSplittingModule F H)).ρ d (δ_spl.hom x₀) :=
            Rep.hom_comm_apply δ_spl d x₀
      _ = (globalSplittingModule F H).ρ d.1 (inclG.hom (δ_aug u)) := by
            rw [hδ_eq x₀]
            have hu₀ : projL.hom x₀ = u := by
              apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ G_loc; simp [x₀, projL]
            rw [hu₀]; rfl
      _ = inclG.hom ((ideleClassRep F H).ρ d.1 (δ_aug u)) := (Rep.hom_comm_apply inclG d.1 _).symm
  let zFun : D → (ideleClassRep F H).V :=
    fun d ↦ δ_aug (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 (f d))
  have hz_cocycle : zFun ∈ groupCohomology.cocycles₁ (Rep.res D.subtype (ideleClassRep F H)) := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro d₁ d₂
    have hcomm1 := hδ_comm d₁ (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 (f d₂))
    rw [TauCeti.AugmentationIdeal.ρ_singleSub, map_sub, ← map_mul] at hcomm1
    exact eq_add_of_sub_eq hcomm1
  have hz0 : (groupCohomology.H1π (Rep.res D.subtype (ideleClassRep F H))) ⟨zFun, hz_cocycle⟩ = 0 := by
    have h0 : groupCohomology.H1π (Rep.res D.subtype (ideleClassRep F H)) = 0 :=
      (isZero_H1_res_ideleClassRep F H D).eq_of_tgt _ 0
    exact ConcreteCategory.congr_hom h0 ⟨zFun, hz_cocycle⟩
  rw [groupCohomology.H1π_eq_zero_iff] at hz0
  obtain ⟨c₀, hc₀⟩ := hz0
  let c : (ideleClassRep F H).ρ.asModule := (ideleClassRep F H).ρ.asModuleEquiv.symm c₀
  refine ⟨c, fun x ↦ ?_⟩
  let u := projL.hom x
  let w_alg : MonoidAlgebra ℤ G_loc := (Rep.augmentationι ℤ G_loc).hom u
  let w_fin : G_loc →₀ ℤ := MonoidAlgebra.coeffAddEquiv w_alg
  have hsum_w : ∑ γ ∈ w_fin.support, w_fin γ = 0 := by
    simpa [w_alg, w_fin, Finsupp.sum] using TauCeti.AugmentationIdeal.sum_coeff_augmentationι ℤ G_loc u
  have hu_eq : u = ∑ γ ∈ w_fin.support,
      w_fin γ • TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 γ := by
    apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ G_loc
    rw [map_sum]
    have hterm : ∀ γ, (Rep.augmentationι ℤ G_loc).hom
        (w_fin γ • TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 γ) =
        w_fin γ • MonoidAlgebra.single γ (1 : ℤ) - w_fin γ • MonoidAlgebra.single 1 (1 : ℤ) := by
      intro γ
      rw [map_zsmul, TauCeti.AugmentationIdeal.ι_singleSub, smul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, zero_smul, sub_zero]
    change MonoidAlgebra.coeffAddEquiv.symm w_fin = _
    conv_lhs => rw [← Finsupp.sum_single w_fin, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
  have hr_eq : splittingToGroupRing F H
        ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x)) =
      ∑ γ ∈ w_fin.support, w_fin γ • (MonoidAlgebra.single (e.symm γ).1 (1 : ℤ) -
        MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) := by
    have hp1x : projG.hom (ψ₁.hom x) = (resAugIdealMapOfBijective f hf D.subtype).hom u :=
      ConcreteCategory.congr_hom hp₁ x
    have hsplit : splittingToGroupRing F H
          ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x)) =
        (Rep.augmentationι ℤ (GalG F H)).hom (projG.hom (ψ₁.hom x)) := by
      change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear (projG ≫ Rep.augmentationι ℤ (GalG F H))
        ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x))) = _
      rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply]; rfl
    rw [hsplit, hp1x]
    conv_lhs => rw [hu_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_zsmul, map_zsmul]
    congr 1
    have hcomm := ConcreteCategory.congr_hom
      (augIdealMap_comp_augmentationι (k := ℤ) (D.subtype.comp e.symm.toMonoidHom))
      (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 γ)
    change (Rep.augmentationι ℤ (GalG F H)).hom ((resAugIdealMapOfBijective f hf D.subtype).hom _) =
      (leftRegularMap (D.subtype.comp e.symm.toMonoidHom)).hom ((Rep.augmentationι ℤ G_loc).hom _) at hcomm
    rw [hcomm, TauCeti.AugmentationIdeal.ι_singleSub]
    change (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (D.subtype.comp e.symm.toMonoidHom))
        (MonoidAlgebra.single γ 1 - MonoidAlgebra.single 1 1) = _
    rw [map_sub, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]; rfl
  have hsingle_smul (d : D) :
      (MonoidAlgebra.single d.1 (1 : ℤ) - MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) • c =
        (ideleClassRep F H).ρ.asModuleEquiv.symm (zFun d) := by
    apply (ideleClassRep F H).ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, sub_smul, map_sub, Representation.asModuleEquiv_map_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single]
    erw [one_smul, one_smul]
    rw [map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply]
    exact congrFun (congrArg (fun m ↦ (m : D → (ideleClassRep F H).V)) hc₀) d
  have hδ_c : (ideleClassRep F H).ρ.asModuleEquiv.symm (δ_aug u) =
      splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x)) • c := by
    rw [hr_eq, Finset.sum_smul]
    conv_lhs => rw [hu_eq, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_zsmul, map_zsmul, smul_assoc]
    congr 1
    have hfe : f (e.symm γ) = γ := e.apply_symm_apply γ
    have hz_d : zFun (e.symm γ) = δ_aug (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 γ) := by
      dsimp only [zFun]; rw [hfe]
    rw [← hz_d, hsingle_smul]
  have hspl_diff : (globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom x) -
        (globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₂.hom x) =
      repHomAsLinear inclG ((ideleClassRep F H).ρ.asModuleEquiv.symm (δ_aug u)) := by
    rw [← map_sub]
    change (globalSplittingModule F H).ρ.asModuleEquiv.symm (δ_spl.hom x) = _
    rw [hδ_eq x]
    apply (globalSplittingModule F H).ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply]
  rw [hspl_diff, hδ_c, map_smul]

/-- Independence of `DyadicCone` from the choice of local-to-global splitting maps `ψ_v` for the
same chosen primes `wFin` (via `H¹(D_v, C_H) = 0`), preserving `coneIncl` and `coneProj`. -/
theorem exists_dyadicCone_equiv_of_same_wFin (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C₁ C₂ : DyadicPlaceChoice F H) (hw : C₁.wFin = C₂.wFin) :
    ∃ e : DyadicCone F H S T C₁ ≃ₗ[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C₂,
      e.toLinearMap ∘ₗ coneIncl F H S T C₁ = coneIncl F H S T C₂ ∧
      coneProj F H S T C₂ ∘ₗ e.toLinearMap = coneProj F H S T C₁ := by
  classical
  rcases C₁ with ⟨w₁, ψ₁, h1i, h1p⟩
  rcases C₂ with ⟨w₂, ψ₂, h2i, h2p⟩
  dsimp only at hw; subst hw
  let C₁ : DyadicPlaceChoice F H := ⟨w₁, ψ₁, h1i, h1p⟩
  let C₂ : DyadicPlaceChoice F H := ⟨w₁, ψ₂, h2i, h2p⟩
  let inclG := repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
  have hc_ex (v : HeightOneSpectrum (𝓞 F)) :
      ∃ c : (ideleClassRep F H).ρ.asModule,
        ∀ x : (letI := (w₁ v).2; localSplittingModule (F := F) (H := H) v (w₁ v).1).V,
          (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₁ v).hom x) -
            (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₂ v).hom x) =
            splittingToGroupRing F H
              ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₁ v).hom x)) • inclG c :=
    letI := (w₁ v).2
    exists_splittingDiff_elem F H v (w₁ v).1 (ψ₁ v) (ψ₂ v) ((h1i v).trans (h2i v).symm) (h1p v) (h2p v)
  choose c hc using hc_ex
  let corr : (S → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)]
      (globalSplittingModule F H).ρ.asModule :=
    { toFun := fun b ↦ ∑ v : S, b v • inclG (c v.1)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let ΦAmb : coneAmbient F H S ≃ₗ[MonoidAlgebra ℤ (GalG F H)] coneAmbient F H S :=
    { toFun := fun p ↦ (p.1 + corr p.2, p.2)
      invFun := fun p ↦ (p.1 - corr p.2, p.2)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun p ↦ Prod.ext (sub_add_cancel _ _) rfl
      map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]; rfl) rfl }
  have hΦ_diff (p : coneAmbient F H S) : coneDiff₁ F H S (ΦAmb p) = coneDiff₁ F H S p := by
    change splittingToGroupRing F H (p.1 + corr p.2) + ∑ v : S, p.2 v =
      splittingToGroupRing F H p.1 + ∑ v : S, p.2 v
    have hsplit_corr : splittingToGroupRing F H (corr p.2) = 0 := by
      simp only [corr, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have h0 : splittingToGroupRing F H (inclG (c v.1)) = 0 := by
        have hz := (ideleClassToConeKer F H S (c v.1)).2
        rw [LinearMap.mem_ker] at hz; simpa [ideleClassToConeKer, coneDiff₁, inclG] using hz
      rw [h0, mul_zero]
    rw [map_add, hsplit_corr, add_zero]
  let ΦKer : coneKer F H S ≃ₗ[MonoidAlgebra ℤ (GalG F H)] coneKer F H S :=
    { toFun := fun z ↦ ⟨ΦAmb z.1, by rw [LinearMap.mem_ker, hΦ_diff]; exact z.2⟩
      invFun := fun z ↦ ⟨ΦAmb.symm z.1, by
        rw [LinearMap.mem_ker, ← hΦ_diff (ΦAmb.symm z.1), ΦAmb.apply_symm_apply]; exact z.2⟩
      left_inv := fun z ↦ Subtype.ext (ΦAmb.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (ΦAmb.apply_symm_apply z.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (ΦAmb.map_add z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (ΦAmb.map_smul r z.1) }
  have hΦ_idele (j : (ideleClassRep F H).ρ.asModule) :
      ΦKer (ideleClassToConeKer F H S j) = ideleClassToConeKer F H S j :=
    Subtype.ext (Prod.ext (by change inclG j + corr 0 = inclG j; rw [map_zero, add_zero]) rfl)
  have hΦ_local (v : S) (x : letI := (w₁ v.1).2;
      (localSplittingModule (F := F) (H := H) v.1 (w₁ v.1).1).V) :
      ΦKer (localRelElem F H S C₁ v x) = localRelElem F H S C₂ v x := by
    let y₁ := (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₁ v.1).hom x)
    let y₂ := (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₂ v.1).hom x)
    have hsp : splittingToGroupRing F H y₁ = splittingToGroupRing F H y₂ := by
      have hp := ConcreteCategory.congr_hom ((h1p v.1).trans (h2p v.1).symm) x
      change (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom ((ψ₁ v.1).hom x) =
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom ((ψ₂ v.1).hom x) at hp
      change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ y₁) =
        leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ y₂)
      rw [leftRegularAsModuleEquiv_apply, leftRegularAsModuleEquiv_apply,
        repHomAsLinear_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      change (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj _ _).hom ((ψ₁ v.1).hom x)) =
        (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj _ _).hom ((ψ₂ v.1).hom x))
      rw [hp]
    apply Subtype.ext; apply Prod.ext
    · change y₁ + ∑ v' : S, (-Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v
          (splittingToGroupRing F H y₁)) v' • inclG (c v'.1) = y₂
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by simp [hv']) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
      simp only [Pi.single_eq_same]
      rw [← hc v.1 x]; abel
    · change -Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v (splittingToGroupRing F H y₁) =
        -Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v (splittingToGroupRing F H y₂)
      rw [hsp]
  have hrel_map : (coneRelSubmodule F H S T C₁).map ΦKer.toLinearMap =
      coneRelSubmodule F H S T C₂ := by
    rw [coneRelSubmodule, coneRelSubmodule, Submodule.map_span]
    congr 1; ext z; constructor
    · rintro ⟨_, (⟨j, rfl⟩ | ⟨v, x, rfl⟩), rfl⟩
      · exact Or.inl ⟨j, (hΦ_idele (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)).symm⟩
      · exact Or.inr ⟨v, x, hΦ_local v x⟩
    · rintro (⟨j, rfl⟩ | ⟨v, x, rfl⟩)
      · exact ⟨_, Or.inl ⟨j, rfl⟩, hΦ_idele (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)⟩
      · exact ⟨_, Or.inr ⟨v, x, rfl⟩, hΦ_local v x⟩
  let e := Submodule.Quotient.equiv (coneRelSubmodule F H S T C₁) (coneRelSubmodule F H S T C₂)
    ΦKer hrel_map
  refine ⟨e, LinearMap.ext fun cl ↦ ?_, LinearMap.ext fun q ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := ideleClassToRayClassSLinear_surjective F H S T cl
    have hincl (C : DyadicPlaceChoice F H) :
        coneIncl F H S T C (ideleClassToRayClassSLinear F H S T j) =
          Submodule.Quotient.mk (ideleClassToConeKer F H S j) := by simp [coneIncl]
    rw [LinearMap.comp_apply, hincl C₁, hincl C₂]
    exact (Submodule.Quotient.equiv_apply _ _ _ _ _).trans (congrArg Submodule.Quotient.mk (hΦ_idele j))
  · induction q using Submodule.Quotient.induction_on with | _ z =>
    rw [LinearMap.comp_apply]; change coneProj F H S T C₂ (e (Submodule.Quotient.mk z)) = _
    rw [Submodule.Quotient.equiv_apply]; rfl

end SplittingIndependence

end Lib.BrumerStark.DyadicRW
