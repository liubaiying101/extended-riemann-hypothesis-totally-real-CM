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
open scoped NumberField MonoidAlgebra Pointwise AdicCompletionExtension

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
  let f := HeightOneSpectrum.decompositionHom v w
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
  refine ⟨c₀, fun d u_d hu_d ↦ ?_⟩
  have h1 : ψ₁.hom u_d - ψ₂.hom u_d = inclG.hom (zFun d) := by
    change δ_spl.hom u_d = _
    rw [hδ_eq u_d, hu_d]
  have h2 : zFun d = (ideleClassRep F H).ρ d.1 c₀ - c₀ :=
    (congrFun (congrArg (fun m ↦ (m : D → (ideleClassRep F H).V)) hc₀) d).symm
  rw [h1, h2, map_sub, Rep.hom_comm_apply]

end Lib.BrumerStark.RitterWeiss
