module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer

/-!
# Rigidity of Local-to-Global Splitting Maps for `CocycleDuality`

Two local-to-global splitting maps `ψ₁, ψ₂ : Res_{D_w}(V_w) ⟶ Res_{D_w}(𝔒_H)` with matching
`incl` and `proj` compatibilities differ on `u_d` (projecting to `[d] - [1]`) by the coboundary
`d · incl(c₀) - incl(c₀)` of a single global idele class `c₀ ∈ C_H`, via `H¹(D_w, C_H) = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Pointwise AdicCompletionExtension AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Vanishing of `H¹(D, C_H)` for any subgroup `D ≤ Gal(H/F)`. -/
theorem rwCocycle_isZero_H1_res_ideleClassRep (D : Subgroup (GalG F H)) :
    IsZero (groupCohomology (Rep.res D.subtype (ideleClassRep F H)) 1) := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  have := (globalClassFormation F).h1_subgroupLayer L (D.comap (layerGalEquiv ι).toMonoidHom)
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (globalLayerSubgroupIso F H D 1).symm

/-- Two local-to-global splitting maps with the same `incl`/`proj` compatibilities differ by
`y ↦ ι(proj y) • incl(c)` for a global idele class `c` (via `H¹(D_w, C_H) = 0`). -/
theorem rwCocycle_exists_splittingDiff_elem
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
      (rwCocycle_isZero_H1_res_ideleClassRep F H D).eq_of_tgt _ 0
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

/-- **Rigidity of local-to-global splitting maps**: if `ψ₁, ψ₂` have the same `incl` and `proj`
compatibilities at `w ∣ v`, then there exists `c₀ ∈ (ideleClassRep F H).V` such that for every
`d ∈ D_w` and every `u_d ∈ V_w` projecting to `singleSub 1 (decompositionHom v w d)`,
`ψ₁(u_d) - ψ₂(u_d) = d · incl(c₀) - incl(c₀)`. -/
theorem rwCocycle_exists_splittingDiff_coboundary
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
    ∃ c₀ : (ideleClassRep F H).V,
      ∀ (d : MulAction.stabilizer (GalG F H) w.asIdeal)
        (u_d : (localSplittingModule (F := F) (H := H) v w).V),
        (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
          (localFundamentalClass (F := F) (H := H) v w)).hom u_d =
          TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (HeightOneSpectrum.decompositionHom v w d) →
        ψ₁.hom u_d - ψ₂.hom u_d =
          (globalSplittingModule F H).ρ d.1
            ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c₀) -
            (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c₀ := by
  classical
  obtain ⟨c, hc⟩ := rwCocycle_exists_splittingDiff_elem F H v w ψ₁ ψ₂ hi hp₁ hp₂
  refine ⟨(ideleClassRep F H).ρ.asModuleEquiv c, fun d u_d hu_d ↦ ?_⟩
  let f := HeightOneSpectrum.decompositionHom v w
  have hf : Function.Bijective f :=
    ⟨HeightOneSpectrum.decompositionHom_injective v w,
      HeightOneSpectrum.decompositionHom_surjective v w⟩
  let y₁ := (globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ₁.hom u_d)
  have hsp : splittingToGroupRing F H y₁ =
      MonoidAlgebra.single d.1 (1 : ℤ) - MonoidAlgebra.single (1 : GalG F H) (1 : ℤ) := by
    have hp1u := ConcreteCategory.congr_hom hp₁ u_d
    change (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψ₁.hom u_d) =
      (resAugIdealMapOfBijective f hf (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).hom
        ((Rep.splittingModuleProj _ _).hom u_d) at hp1u
    change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ y₁) = _
    rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply]
    change (Rep.augmentationι ℤ (GalG F H)).hom
        ((Rep.splittingModuleProj _ _).hom (ψ₁.hom u_d)) = _
    rw [hp1u, hu_d]
    let e := MulEquiv.ofBijective f hf
    let g_hom := (MulAction.stabilizer (GalG F H) w.asIdeal).subtype.comp e.symm.toMonoidHom
    have hcomm := ConcreteCategory.congr_hom (augIdealMap_comp_augmentationι (k := ℤ) g_hom)
      (TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (f d))
    change (Rep.augmentationι ℤ (GalG F H)).hom
        ((resAugIdealMapOfBijective f hf (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).hom
          (TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (f d))) =
      (leftRegularMap g_hom).hom
        ((Rep.augmentationι ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)).hom
          (TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (f d))) at hcomm
    rw [hcomm, TauCeti.AugmentationIdeal.ι_singleSub]
    change (MonoidAlgebra.mapDomainAlgHom ℤ ℤ g_hom)
        (MonoidAlgebra.single (f d) 1 - MonoidAlgebra.single 1 1) = _
    rw [map_sub, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]
    congr 2; exact congrArg Subtype.val (e.symm_apply_apply d)
  have hres := congrArg (globalSplittingModule F H).ρ.asModuleEquiv (hc u_d)
  rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hsp, sub_smul,
    map_sub, Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
    ← MonoidAlgebra.one_def, map_one, one_apply_eq_self, Representation.asAlgebraHom_single_one,
    repHomAsLinear_apply] at hres
  exact hres

/-- **Reduction of the local coboundary condition to a descended splitting map.** If `ψ'` has the
same `incl`/`proj` compatibilities as `ψ` and `f ∘ ψ' = ι(proj) • x'` for every admissible `x'`,
then `f ∘ ψ = ι(proj) • (x' + f(incl c_v))` for one global idele class `c_v`. -/
theorem rwCocycle_local_of_descent
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N) (P : N → Prop)
    (ψ ψ' : Rep.res (HeightOneSpectrum.decompositionHom v w)
        (localSplittingModule (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (globalSplittingModule F H))
    (hi : (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl _ _) ≫ ψ =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl _ _) ≫ ψ')
    (hp : ψ ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype)
    (hp' : ψ' ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype)
    (hψ' : ∀ x' : N, P x' → ∀ x : (localSplittingModule (F := F) (H := H) v w).V,
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) =
        splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) • x') :
    ∃ c_v : IdeleClassGroup (𝓞 H) H, ∀ x' : N, P x' →
      ∀ x : (localSplittingModule (F := F) (H := H) v w).V,
        f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ.hom x)) =
          splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ.hom x)) •
            (x' + f (repHomAsLinear
              (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
              ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))) := by
  obtain ⟨c, hc⟩ := rwCocycle_exists_splittingDiff_elem F H v w ψ ψ' hi hp hp'
  refine ⟨Additive.toMul ((ideleClassRep F H).ρ.asModuleEquiv c), fun x' hx' x ↦ ?_⟩
  have hcc : (ideleClassRep F H).ρ.asModuleEquiv.symm
      (Additive.ofMul (Additive.toMul ((ideleClassRep F H).ρ.asModuleEquiv c))) = c :=
    LinearEquiv.symm_apply_apply _ c
  erw [hcc]
  have hinc0 : splittingToGroupRing F H (repHomAsLinear
      (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) c) = 0 := by
    change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ (repHomAsLinear _ c)) = 0
    have hpi (z : (ideleClassRep F H).V) :
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
          ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom z) = 0 :=
      ConcreteCategory.congr_hom (Rep.splittingModuleIncl_comp_splittingModuleProj _ _) z
    rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, repHomAsLinear_apply]
    change (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj (ideleClassRep F H)
      (globalFundamentalClass F H)).hom ((Rep.splittingModuleIncl (ideleClassRep F H)
        (globalFundamentalClass F H)).hom _)) = 0
    rw [hpi, map_zero]
  have hy := (sub_eq_iff_eq_add').1 (hc x)
  have hs : splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) =
      splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ.hom x)) := by
    conv_rhs => rw [hy]
    rw [map_add, map_smul, hinc0, smul_zero, add_zero]
  calc f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ.hom x))
      = f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x) +
          splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ.hom x)) •
            repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
              c) := congrArg f hy
    _ = _ := by rw [map_add, map_smul, hψ' x' hx' x, hs, smul_add]

end Lib.BrumerStark.RitterWeiss
