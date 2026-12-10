module

public import Lib.BrumerStark.RitterWeiss.LocalModules
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import Lib.BrumerStark.RitterWeiss.LocalGlobalCocycle

/-!
# Infinite-Place Local–Global `H²` Compatibility

Helper module for `Lib.BrumerStark.RitterWeiss.LocalGlobalCompat` proving the archimedean
equivariance (`ofCompletion_smul_aux`) and local-to-global fundamental class compatibility
(`infiniteLocalFundamentalClass_map_eq_res_global_aux`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

omit [NumberField F] in
theorem ofCompletion_smul_aux (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v]
    (d : MulAction.stabilizer (H ≃ₐ[F] H) w) (x : w.Completionˣ) :
    (d : H ≃ₐ[F] H) • IdeleGroup.ofCompletion (𝓞 H) H w x =
      IdeleGroup.ofCompletion (𝓞 H) H w (InfinitePlace.decompositionHom v w d • x) := by
  refine NumberField.IdeleGroup.ext (fun w' ↦ Units.ext ?_) (fun u ↦ Units.ext ?_)
  · let e := (d : H ≃ₐ[F] H).toRingEquiv
    let : Algebra H H := e.toRingHom.toAlgebra
    have hu_fix : w.comap (algebraMap H H) = w := Subtype.ext (AbsoluteValue.ext fun z ↦ by
      change w (e z) = w z
      exact InfinitePlace.apply_eq_of_eq_smul (d : H ≃ₐ[F] H)
        (MulAction.mem_stabilizer_iff.mp d.property).symm z)
    rw [InfinitePlace.coe_ideleInfiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_fst, GlobalNumberFields.infiniteAdeleGaloisAction_apply,
      GlobalNumberFields.infiniteAdeleEquiv_apply, InfinitePlace.coe_ideleInfiniteCoord]
    have hmap : ∀ (u : InfinitePlace H) [w.val.LiesOver u.val] (hu : u = w),
        AbsoluteValue.Completion.map u.val w.val
          ((IdeleGroup.ofCompletion (𝓞 H) H w x : AdeleRing (𝓞 H) H).1 u) =
          InfinitePlace.decompositionHom v w d x := by
      intro u _ hu; subst u
      rw [show (IdeleGroup.ofCompletion (𝓞 H) H w x : AdeleRing (𝓞 H) H).1 w = (x : w.Completion) from
        by rw [← InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.ideleInfiniteCoord_ofCompletion_self]]
      refine (InfinitePlace.eq_completionCongr_of_continuous (v := v) (d : H ≃ₐ[F] H)
        (MulAction.mem_stabilizer_iff.mp d.property).symm
        (f := AbsoluteValue.Completion.map w.val w.val)
        (AbsoluteValue.Completion.continuous_map w.val w.val) fun y ↦ ?_).symm ▸
          by rw [InfinitePlace.decompositionHom_apply]
      rw [InfinitePlace.Completion.algebraMap_apply_eq_coe, InfinitePlace.Completion.algebraMap_apply_eq_coe,
        AbsoluteValue.Completion.map_coe]; rfl
    by_cases hw : w' = w
    · subst w'; rw [hmap (w.comap (algebraMap H H)) hu_fix, ← InfinitePlace.coe_ideleInfiniteCoord,
        InfinitePlace.ideleInfiniteCoord_ofCompletion_self]; rfl
    · have hne : w'.comap (algebraMap H H) ≠ w := fun h ↦ hw (Subtype.ext (AbsoluteValue.ext fun z ↦ by
        have h2 := congrFun (congrArg DFunLike.coe h) ((d : H ≃ₐ[F] H)⁻¹ z)
        have hfix := InfinitePlace.apply_eq_of_eq_smul (w := w) (w' := w) (d : H ≃ₐ[F] H)⁻¹
          (MulAction.mem_stabilizer_iff.mp (inv_mem d.property)).symm z
        change (w' : H → ℝ) (e ((d : H ≃ₐ[F] H)⁻¹ z)) = (w : H → ℝ) ((d : H ≃ₐ[F] H)⁻¹ z) at h2
        exact (by simpa [e] using h2.trans hfix : (w' : H → ℝ) z = (w : H → ℝ) z)))
      rw [← InfinitePlace.coe_ideleInfiniteCoord (w'.comap (algebraMap H H)),
        InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hne, Units.val_one, map_one,
        ← InfinitePlace.coe_ideleInfiniteCoord w', InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hw,
        Units.val_one]
  · have h2 : (IdeleGroup.ofCompletion (𝓞 H) H w x : AdeleRing (𝓞 H) H).2 = 1 :=
      FiniteAdeleRing.ext H fun u' ↦ by rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.ideleFiniteCoord_ofCompletion u' w x, Units.val_one]; rfl
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_snd, h2, map_one,
      HeightOneSpectrum.ideleFiniteCoord_ofCompletion u w _, Units.val_one]; rfl

def infiniteLocalUnitsToIdelesAux [IsGalois F H] (v : InfinitePlace F) (w : InfinitePlace H)
    [w.LiesOver v] :
    Rep.res (InfinitePlace.decompositionHom v w) (infiniteLocalUnitsRep (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (H ≃ₐ[F] H) w).subtype (idelesRep F H) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (IdeleGroup.ofCompletion (𝓞 H) H w).toAdditive.toIntLinearMap
    fun d x ↦ congrArg Additive.ofMul (ofCompletion_smul_aux v w d x.toMul).symm

theorem infiniteLocalFundamentalClass_map_eq_res_global_aux [IsGalois F H]
    (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    groupCohomology.map (MonoidHom.id _)
        (infiniteLocalUnitsToIdelesAux (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (H ≃ₐ[F] H) w).subtype).map
            (idelesToIdeleClass F H)) 2
      (groupCohomology.map (InfinitePlace.decompositionHom v w) (𝟙 _) 2
        (infiniteLocalFundamentalClass (F := F) (H := H) v w)) =
      groupCohomology.map (MulAction.stabilizer (H ≃ₐ[F] H) w).subtype
        (𝟙 (Rep.res (MulAction.stabilizer (H ≃ₐ[F] H) w).subtype (ideleClassRep F H))) 2
        (globalLayerCohomologyEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) 2
          ((globalClassFormation F).fundamentalClass
            (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)))) := by
  let D := MulAction.stabilizer (H ≃ₐ[F] H) w
  let Kv := v.Completion; let Lw := w.Completion
  have : IsGalois Kv Lw := InfinitePlace.isGalois_completion v w
  let ι_loc : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let V_loc := fixingOpenNormalSubgroup Kv Lw; let L_loc := NormalLayer.ofOpenNormal V_loc
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift; let := fieldRangeNumberField ι
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let S' := D.comap (layerGalEquiv (K := F) (L := H) ι).toMonoidHom; let L' := L.subgroupLayer S'
  let eS : L'.Gal ≃* D := (L.subgroupGalEquiv S').trans
    (subgroupComapEquiv (layerGalEquiv (K := F) (L := H) ι) D)
  let u_id := groupCohomology.map (MonoidHom.id _) (infiniteLocalUnitsToIdelesAux (F := F) (H := H) v w) 2
    (groupCohomology.map (InfinitePlace.decompositionHom v w) (𝟙 _) 2
      (infiniteLocalFundamentalClass (F := F) (H := H) v w))
  refine localToGlobal_of_ideleSumLocalInv F H D u_id _ (by
    dsimp only [u_id]
    conv_rhs => rw [← ModuleCat.comp_apply, ← groupCohomology.map_comp]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr (by ext; rfl) (by ext; rfl) 2) _) ?_
  obtain ⟨c_loc, c, hc_loc, hdeg, hy_eq, hcoeff⟩ := exists_pushed_idele_cocycle D
    (InfinitePlace.decompositionHom v w) ⟨InfinitePlace.decompositionHom_injective v w,
      InfinitePlace.decompositionHom_surjective v w⟩ (infiniteLocalUnitsToIdelesAux v w)
    ((infiniteClassFormation v).fundamentalClass L_loc)
  dsimp only [u_id, infiniteLocalFundamentalClass]; rw [hy_eq, hdeg]
  let φ₀ : ι.fieldRange →ₐ[F] SeparableClosure Kv := (ι_loc.restrictScalars F).comp
    ((IsScalarTower.toAlgHom F H Lw).comp ι.equivFieldRange.symm.toAlgHom)
  obtain ⟨τ, hτ_dom⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable ι.fieldRange
    (E := SeparableClosure F) (K := F) (M := SeparableClosure Kv) φ₀
  have hτ : ∀ h : H, τ (ι h) = ι_loc (algebraMap H Lw h) := fun h ↦ by
    have := AlgHom.congr_fun hτ_dom (ι.equivFieldRange h)
    change τ (ι h) = φ₀ (ι.equivFieldRange h) at this; simpa [φ₀] using this
  let φ_τ : AbsoluteGaloisGroup Kv →ₜ* AbsoluteGaloisGroup F := absoluteGaloisGroupMap τ
  have hτ_mem : ∀ g : AbsoluteGaloisGroup Kv, φ_τ g ∈ L'.ground.toSubgroup := fun g ↦ by
    obtain ⟨d, hd⟩ := InfinitePlace.decompositionHom_surjective v w (ι_loc.restrictNormalHom g)
    exact mem_subgroupGround_of_act D (φ_τ g) d fun h ↦ τ.injective (by
      change τ ((φ_τ g) (ι h)) = τ (ι ((d : H ≃ₐ[F] H) h))
      rw [absoluteGaloisGroupMap_commutes, hτ, hτ]
      have hda := InfinitePlace.decompositionHom_algebraMap (v := v) (w := w) d h
      rw [← InfinitePlace.Completion.algebraMap_apply_eq_coe,
        ← InfinitePlace.Completion.algebraMap_apply_eq_coe] at hda
      rw [← hda, hd, AlgHom.restrictNormalHom_commutes])
  have hfin0 : ∀ v' : HeightOneSpectrum (𝓞 F),
      ideleLocalInvAt F L' v' (groupCohomology.H2π _ c) = 0 := fun v' ↦ by
    rw [ideleLocalInvAt_apply, ideleLayerCorInfl_apply, NormalLayer.explicitInfl2_H2π]
    let τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F) := IsSepClosed.lift
    rw [ideleBrLocalization_apply τ₁, ContCohomology.explicitCor2_mk, ContCohomology.explicitMap2_mk,
      cor2_map2_eq_zero L'.ground.isOpen (absoluteGaloisGroupMap τ₁) (ideleCoeffComponent τ₁)
        continuous_of_discreteTopology (ideleCoeffComponent_smul τ₁) _ fun s q ↦ by
          rw [← ideleCoeffComponent_comp, NormalLayer.inflCocycle2_apply, hcoeff]
          apply Additive.toMul.injective
          rw [toMul_zero, ← Units.val_eq_one, toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField]
          have h2 : ∀ y : w.Completionˣ,
              (IdeleGroup.ofCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H).2 = 1 := fun y ↦
            FiniteAdeleRing.ext H fun u' ↦ by rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
              HeightOneSpectrum.ideleFiniteCoord_ofCompletion u' w y, Units.val_one]; rfl
          have h_snd : ∀ y : Additive w.Completionˣ,
              ((Units.map (GlobalNumberFields.adeleEquiv H ι.fieldRange
                ι.equivFieldRange.toRingEquiv).toMonoidHom
                (Additive.toMul ((infiniteLocalUnitsToIdelesAux v w).hom y)) :
                AdeleRing (𝓞 ι.fieldRange) ι.fieldRange).2) = 1 := fun y ↦ by
            rw [Units.coe_map]
            change (GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
              (IdeleGroup.ofCompletion (𝓞 H) H w y.toMul : AdeleRing (𝓞 H) H)).2 = 1
            rw [GlobalNumberFields.adeleEquiv_snd, h2, map_one]
          erw [h_snd]; rw [map_one, map_one],
      QuotientAddGroup.mk_zero, unitsRepH2Equiv_zero, (invMap _).map_zero]
  have hsupp : ideleSupport F L' (groupCohomology.H2π _ c) ⊆ ∅ := fun v' hv' ↦
    absurd (hfin0 v') (by rwa [mem_ideleSupport] at hv')
  rw [ideleSumLocalInv_eq_sum F L' (groupCohomology.H2π _ c) hsupp, Finset.sum_empty, zero_add]
  have hvanish_inf : ∀ (w' : InfinitePlace F)
      (τ₁ : SeparableClosure F →ₐ[F] SeparableClosure w'.Completion)
      (s : AbsoluteGaloisGroup F) (hne : w' ≠ v ∨ (w' = v ∧ HEq τ₁ τ ∧ s ∉ L'.ground.toSubgroup))
      (q : L'.ground.toSubgroup × L'.ground.toSubgroup),
      ideleCoeffInfiniteComponent (τ₁.comp s) ((L'.inflCocycle2 (ideleCoeffEquivIdeleFormation F)
        (ideleCoeffEquivIdeleFormation_smul F) c).1 q) = 0 := fun w' τ₁ s hne q ↦ by
    let : Algebra H ι.fieldRange := ι.equivFieldRange.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower F H ι.fieldRange := IsScalarTower.of_algebraMap_eq fun z ↦
      (AlgEquiv.commutes ι.equivFieldRange z).symm
    obtain ⟨w₁, hw₁_over, τ₁', hτ₁'⟩ := exists_algHom_infiniteCompletion_eq w'
      ((τ₁.comp s).comp ι.fieldRange.val)
    have hw₁_ne : w₁.comap (algebraMap H ι.fieldRange) ≠ w := fun heq ↦ by
      rcases hne with hw' | ⟨hw'_eq, hτ₁_eq, hs_nmem⟩
      · apply hw'
        have h1 : (w₁.comap (algebraMap H ι.fieldRange)).comap (algebraMap F H) = w' := by
          rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq F H ι.fieldRange]
          exact InfinitePlace.LiesOver.comap_eq w₁ w'
        rw [← h1, heq]; exact InfinitePlace.LiesOver.comap_eq w v
      · cases hw'_eq.symm; cases hτ₁_eq
        have hw₁_over_w : w₁.LiesOver w := ⟨AbsoluteValue.ext fun z ↦ by
          change (w₁.comap (algebraMap H ι.fieldRange) : H → ℝ) z = (w : H → ℝ) z; rw [heq]⟩
        let τH : Lw →ₐ[Kv] SeparableClosure Kv :=
          { toRingHom := τ₁'.toRingHom.comp (AbsoluteValue.Completion.map w.val w₁.val),
            commutes' := fun a ↦ by
              change τ₁' ((AbsoluteValue.Completion.map w.val w₁.val) (algebraMap Kv Lw a)) =
                algebraMap Kv _ a
              rw [infiniteCompletionMap_comp_apply _ w w₁ a, τ₁'.commutes] }
        obtain ⟨σ₀, hσ₀⟩ := AlgHom.exists_comp_eq_of_normal ι_loc τH
        obtain ⟨d₀, hd₀⟩ := InfinitePlace.decompositionHom_surjective v w σ₀
        exact hs_nmem <| mem_subgroupGround_of_act D s d₀ fun h ↦ τ.injective (by
          have h1 := hτ₁' (ι.equivFieldRange h)
          change τ (s (ι h)) = τ₁' (algebraMap ι.fieldRange w₁.Completion (algebraMap H ι.fieldRange h)) at h1
          have h2 : algebraMap ι.fieldRange w₁.Completion (algebraMap H ι.fieldRange h) =
              (AbsoluteValue.Completion.map w.val w₁.val) (algebraMap H Lw h) := by
            rw [InfinitePlace.Completion.algebraMap_apply_eq_coe,
              InfinitePlace.Completion.algebraMap_apply_eq_coe, AbsoluteValue.Completion.map_coe]; rfl
          rw [h2] at h1; change τ (s (ι h)) = τH (algebraMap H Lw h) at h1
          have hda := InfinitePlace.decompositionHom_algebraMap (v := v) (w := w) d₀ h
          rw [← InfinitePlace.Completion.algebraMap_apply_eq_coe,
            ← InfinitePlace.Completion.algebraMap_apply_eq_coe] at hda
          change τ (s (ι h)) = τ (ι ((d₀ : H ≃ₐ[F] H) h))
          rw [h1, ← hσ₀, AlgHom.coe_comp, Function.comp_apply]
          change ι_loc (σ₀ (algebraMap H Lw h)) = τ (ι ((d₀ : H ≃ₐ[F] H) h))
          rw [← hd₀, hda, ← hτ])
    rw [NormalLayer.inflCocycle2_apply, hcoeff]; apply Additive.toMul.injective
    rw [toMul_zero, ← Units.val_eq_one,
      toMul_ideleCoeffInfiniteComponent_ideleCoeffOfIntermediateField_eq_map_ideleInfiniteCoord
        w₁ τ₁' (τ₁.comp s) hτ₁', Units.coe_map, MonoidHom.coe_ofClass]
    have hinf_zero : ∀ y : Additive w.Completionˣ,
        w₁.ideleInfiniteCoord (Units.map (GlobalNumberFields.adeleEquiv H ι.fieldRange
          ι.equivFieldRange.toRingEquiv).toMonoidHom
          (Additive.toMul ((infiniteLocalUnitsToIdelesAux v w).hom y))) = 1 := fun y ↦ Units.ext <| by
      rw [InfinitePlace.coe_ideleInfiniteCoord, Units.coe_map]
      change ((GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
        (IdeleGroup.ofCompletion (𝓞 H) H w y.toMul : AdeleRing (𝓞 H) H)).1) w₁ = 1
      rw [GlobalNumberFields.adeleEquiv_fst]
      erw [GlobalNumberFields.infiniteAdeleEquiv_apply]
      rw [← InfinitePlace.coe_ideleInfiniteCoord,
        InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hw₁_ne, Units.val_one, map_one]
    erw [hinf_zero]; rw [Units.val_one, map_one]
  rw [Finset.sum_eq_single v (fun w' _ hne ↦ by
      rw [ideleInfiniteInvAt_apply, ideleLayerCorInfl_apply, NormalLayer.explicitInfl2_H2π]
      let τ₁ : SeparableClosure F →ₐ[F] SeparableClosure w'.Completion := IsSepClosed.lift
      rw [ideleInfiniteBrLocalization_apply τ₁, ContCohomology.explicitCor2_mk, ContCohomology.explicitMap2_mk,
        cor2_map2_eq_zero L'.ground.isOpen (absoluteGaloisGroupMap τ₁) (ideleCoeffInfiniteComponent τ₁)
          continuous_of_discreteTopology (ideleCoeffInfiniteComponent_smul τ₁) _ fun s q ↦ by
            rw [← ideleCoeffInfiniteComponent_comp]; exact hvanish_inf w' τ₁ s (Or.inl hne) q,
        QuotientAddGroup.mk_zero, unitsRepH2Equiv_zero, (infiniteInvMap w').map_zero])
    (fun hm ↦ absurd (Finset.mem_univ v) hm)]
  classical
  let q1 : AbsoluteGaloisGroup F ⧸ L'.ground.toSubgroup := QuotientGroup.mk 1
  let t : AbsoluteGaloisGroup F ⧸ L'.ground.toSubgroup → AbsoluteGaloisGroup F :=
    fun u ↦ if u = q1 then 1 else Quotient.out u
  have ht : ∀ u, (t u : AbsoluteGaloisGroup F ⧸ L'.ground.toSubgroup) = u := fun u ↦ by
    dsimp [t]; split_ifs with h <;> [exact h ▸ rfl; exact Quotient.out_eq u]
  have ht1 : t q1 = 1 := by simp [t]
  have htn : ∀ u ≠ q1, t u ∉ L'.ground.toSubgroup := fun u hu hmem ↦ hu (by
    rw [← ht u]; exact QuotientGroup.eq.mpr (by simpa using hmem))
  let f_g : AbsoluteGaloisGroup Kv →* L'.Gal :=
    { toFun := fun g ↦ QuotientGroup.mk ⟨φ_τ g, hτ_mem g⟩
      map_one' := by
        rw [show (⟨φ_τ 1, hτ_mem 1⟩ : L'.ground.toSubgroup) = 1 from Subtype.ext (map_one φ_τ),
          QuotientGroup.mk_one]
      map_mul' := fun g₁ g₂ ↦ congrArg QuotientGroup.mk (Subtype.ext (map_mul φ_τ g₁ g₂)) }
  have hfg : ∀ g, ((layerGalEquiv ι_loc).symm : Gal(Lw/Kv) →* L_loc.Gal)
      (InfinitePlace.decompositionHom v w (eS (f_g g))) = (NormalLayer.galOfOpenNormalEquiv V_loc).symm ↑g := fun g ↦ by
    obtain ⟨d, hd⟩ := InfinitePlace.decompositionHom_surjective v w (ι_loc.restrictNormalHom g)
    have hact : ∀ h : H, (φ_τ g) (ι h) = ι ((d : H ≃ₐ[F] H) h) := fun h ↦ τ.injective (by
      change τ ((φ_τ g) (ι h)) = τ (ι ((d : H ≃ₐ[F] H) h))
      rw [absoluteGaloisGroupMap_commutes, hτ, hτ]
      have hda := InfinitePlace.decompositionHom_algebraMap (v := v) (w := w) d h
      rw [← InfinitePlace.Completion.algebraMap_apply_eq_coe,
        ← InfinitePlace.Completion.algebraMap_apply_eq_coe] at hda
      rw [← hda, hd, AlgHom.restrictNormalHom_commutes])
    have hgal : ι.restrictNormalHom (φ_τ g) = (d : H ≃ₐ[F] H) := AlgEquiv.ext fun h ↦ ι.injective (by
      change ι ((ι.restrictNormalHom (φ_τ g)) h) = ι ((d : H ≃ₐ[F] H) h)
      rw [AlgHom.restrictNormalHom_commutes, hact])
    have heS_g : eS (f_g g) = d := by
      let R := L.subgroupRestriction S'
      have hk : (layerGalEquiv ι) (R.galHom (f_g g)) = (d : H ≃ₐ[F] H) := by
        change (layerGalEquiv ι) (R.galHom (QuotientGroup.mk ⟨φ_τ g, hτ_mem g⟩)) = (d : H ≃ₐ[F] H)
        rw [LayerRestriction.galHom_mk,
          ← NormalLayer.galOfOpenNormalEquiv_symm_mk (fixingOpenNormalSubgroup F H) _]
        change (layerGalEquiv ι) ((NormalLayer.galOfOpenNormalEquiv
          (fixingOpenNormalSubgroup F H)).symm ↑(φ_τ g)) = (d : H ≃ₐ[F] H)
        rw [← layerGalEquiv_symm_restrictNormalHom ι (φ_τ g), MulEquiv.apply_symm_apply, hgal]
      apply Subtype.ext; rw [← hk, L.galHom_subgroupRestriction S']; rfl
    rw [heS_g, hd]; exact layerGalEquiv_symm_restrictNormalHom ι_loc g
  let topEq : AbsoluteGaloisGroup Kv →ₜ* L_loc.ground.toSubgroup :=
    { toFun := fun g ↦ ⟨g, (NormalLayer.ground_ofOpenNormal V_loc).symm ▸ trivial⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, continuous_toFun := continuous_id.subtype_mk _ }
  let z : ContCohomology.Z2 (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv) := ContCohomology.cocyclesMap2
    L_loc.ground.toSubgroup (UnitsCoeff Kv) (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv) topEq
    (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
    (L_loc.inflCocycle2 (unitsCoeffEquivUnitsFormation Kv) (unitsCoeffEquivUnitsFormation_smul Kv) c_loc)
  have hz : ∀ g h : AbsoluteGaloisGroup Kv, z.1 (g, h) = (unitsCoeffEquivUnitsFormation Kv).symm
      ↑(c_loc.1 ((NormalLayer.galOfOpenNormalEquiv V_loc).symm ↑g,
        (NormalLayer.galOfOpenNormalEquiv V_loc).symm ↑h)) := fun g h ↦ by
    rw [ContCohomology.cocyclesMap2_apply, AddMonoidHom.id_apply, NormalLayer.inflCocycle2_apply]
    change (unitsCoeffEquivUnitsFormation Kv).symm ↑(c_loc.1 (QuotientGroup.mk ⟨g, _⟩, QuotientGroup.mk ⟨h, _⟩)) = _
    rw [← NormalLayer.galOfOpenNormalEquiv_symm_mk V_loc ⟨g, _⟩,
      ← NormalLayer.galOfOpenNormalEquiv_symm_mk V_loc ⟨h, _⟩]
  let : Algebra ι.fieldRange H := ι.equivFieldRange.symm.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower F ι.fieldRange H := IsScalarTower.of_algebraMap_eq fun z' ↦
    (AlgEquiv.commutes ι.equivFieldRange.symm z').symm
  let w_img : InfinitePlace ι.fieldRange := w.comap (algebraMap ι.fieldRange H)
  have hw_img_over : w_img.LiesOver v := ⟨AbsoluteValue.ext fun x ↦ by
    change (w : H → ℝ) (algebraMap ι.fieldRange H (algebraMap F ι.fieldRange x)) = (v : F → ℝ) x
    rw [← IsScalarTower.algebraMap_apply F ι.fieldRange H]
    exact congrArg (fun u : InfinitePlace F ↦ u x) (InfinitePlace.LiesOver.comap_eq w v)⟩
  let τ_img : w_img.Completion →ₐ[Kv] SeparableClosure Kv :=
    { toRingHom := ι_loc.toRingHom.comp (AbsoluteValue.Completion.map w_img.val w.val),
      commutes' := fun a ↦ by
        change ι_loc ((AbsoluteValue.Completion.map w_img.val w.val) (algebraMap Kv _ a)) =
          algebraMap Kv _ a
        rw [infiniteCompletionMap_comp_apply v w_img w a, ι_loc.commutes] }
  have hτ_img : ∀ z' : ι.fieldRange, τ ↑z' = τ_img (algebraMap ι.fieldRange _ z') := fun z' ↦ by
    obtain ⟨h, rfl⟩ := ι.equivFieldRange.surjective z'
    have he1 : algebraMap ι.fieldRange H (ι.equivFieldRange h) = h := ι.equivFieldRange.symm_apply_apply h
    change τ (ι h) = ι_loc ((AbsoluteValue.Completion.map w_img.val w.val)
      (algebraMap ι.fieldRange _ (ι.equivFieldRange h)))
    rw [hτ, InfinitePlace.Completion.algebraMap_apply_eq_coe,
      InfinitePlace.Completion.algebraMap_apply_eq_coe, AbsoluteValue.Completion.map_coe]
    change ι_loc ↑(WithAbs.toAbs w.val h) =
      ι_loc ↑(WithAbs.toAbs w.val (algebraMap ι.fieldRange H (ι.equivFieldRange h)))
    rw [he1]
  rw [ideleInfiniteInvAt_apply, ideleInfiniteBrLocalization_apply τ, ideleLayerCorInfl_apply,
    NormalLayer.explicitInfl2_H2π, ContCohomology.explicitCor2_eq_transversal _ _ _ t ht L'.ground.isOpen,
    ContCohomology.explicitCor2Transversal_mk, ContCohomology.explicitMap2_mk]
  have hcoc_eq : ContCohomology.cocyclesMap2 (AbsoluteGaloisGroup F) (IdeleCoeff F)
      (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv) φ_τ (ideleCoeffInfiniteComponent τ)
      continuous_of_discreteTopology (ideleCoeffInfiniteComponent_smul τ)
      ((ContCohomology.cocyclesCor2 (AbsoluteGaloisGroup F) (IdeleCoeff F) L'.ground.toSubgroup t ht
        L'.ground.isOpen) (L'.inflCocycle2 (ideleCoeffEquivIdeleFormation F)
          (ideleCoeffEquivIdeleFormation_smul F) c)) = z := by
    refine Subtype.ext (funext fun p ↦ ?_)
    rw [cor2_map2_single L'.ground.isOpen φ_τ (ideleCoeffInfiniteComponent τ) continuous_of_discreteTopology
      (ideleCoeffInfiniteComponent_smul τ) hτ_mem t ht ht1 _ p fun u hu q ↦ by
        rw [← ideleCoeffInfiniteComponent_comp]; exact hvanish_inf v τ (t u) (Or.inr ⟨rfl, HEq.rfl, htn u hu⟩) q]
    rw [NormalLayer.inflCocycle2_apply, hz]
    change ideleCoeffInfiniteComponent τ ((ideleCoeffEquivIdeleFormation F).symm
        ↑(c (f_g p.1, f_g p.2))) = _
    rw [hcoeff]; apply Additive.toMul.injective
    rw [toMul_ideleCoeffInfiniteComponent_ideleCoeffOfIntermediateField_eq_map_ideleInfiniteCoord
      w_img τ_img τ hτ_img]
    have hlhs_u : ∀ y : w.Completionˣ, Units.map τ_img.toMonoidHom (w_img.ideleInfiniteCoord
        (Units.map (GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv).toMonoidHom
          (IdeleGroup.ofCompletion (𝓞 H) H w y))) = Units.map ι_loc.toMonoidHom y := fun y ↦ by
      apply Units.ext; rw [Units.coe_map, Units.coe_map, InfinitePlace.coe_ideleInfiniteCoord]
      have hid := congrFun (congrArg DFunLike.coe (GlobalNumberFields.infiniteAdeleEquiv_trans H ι.fieldRange H
        ι.equivFieldRange.toRingEquiv ι.equivFieldRange.symm.toRingEquiv))
        (IdeleGroup.ofCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H).1
      rw [show ι.equivFieldRange.toRingEquiv.trans ι.equivFieldRange.symm.toRingEquiv = RingEquiv.refl H
          from by ext; simp, GlobalNumberFields.infiniteAdeleEquiv_refl] at hid
      have hidw := congrFun hid w
      change (GlobalNumberFields.infiniteAdeleEquiv ι.fieldRange H ι.equivFieldRange.symm.toRingEquiv
        (GlobalNumberFields.infiniteAdeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
          (IdeleGroup.ofCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H).1)) w = _ at hidw
      rw [GlobalNumberFields.infiniteAdeleEquiv_apply, RingEquiv.refl_apply,
        ← InfinitePlace.coe_ideleInfiniteCoord,
        InfinitePlace.ideleInfiniteCoord_ofCompletion_self] at hidw
      change ι_loc (AbsoluteValue.Completion.map w_img.val w.val
        ((GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
          (IdeleGroup.ofCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H)).1 w_img)) = ι_loc y
      rw [GlobalNumberFields.adeleEquiv_fst]
      exact congrArg ι_loc hidw
    erw [hlhs_u]
    exact (congrArg (fun y ↦ Units.map ι_loc.toMonoidHom (Additive.toMul (Rep.toAdditive y)))
        (layerCoefficientHom_apply ι_loc _)).trans <|
      (congrArg (fun q ↦ Units.map ι_loc.toMonoidHom
          (Additive.toMul (Rep.toAdditive (layerCoefficientEquiv ι_loc (c_loc q)))))
        (congrArg₂ Prod.mk (hfg p.1) (hfg p.2))).trans
        (congrArg Additive.toMul (layerCoefficientEquiv_apply_coe ι_loc _))
  rw [hcoc_eq, show (unitsRepH2Equiv Kv) (QuotientAddGroup.mk z) =
      brInfl V_loc (groupCohomology.H2π _ c_loc) from (brInfl_H2π V_loc c_loc z hz).symm,
    ← infiniteClassFormation_inv v V_loc, ← hc_loc, (infiniteClassFormation v).inv_fundamentalClass]

end Lib.BrumerStark.RitterWeiss
