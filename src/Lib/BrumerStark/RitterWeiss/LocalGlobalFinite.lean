module

public import Lib.BrumerStark.RitterWeiss.LocalModules
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import Lib.BrumerStark.RitterWeiss.LocalGlobalCocycle

/-!
# Finite-Place Local–Global `H²` Compatibility

Helper module for `Lib.BrumerStark.RitterWeiss.LocalGlobalCompat` proving the finite-place
equivariance (`ofAdicCompletion_smul_aux`) and local-to-global fundamental class compatibility
(`localFundamentalClass_map_eq_res_global_aux`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

theorem ofAdicCompletion_smul_aux (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal]
    (d : MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal) (x : (w.adicCompletion H)ˣ) :
    (d : H ≃ₐ[F] H) • IdeleGroup.ofAdicCompletion (𝓞 H) H w x =
      IdeleGroup.ofAdicCompletion (𝓞 H) H w (decompositionHom v w d • x) := by
  refine NumberField.IdeleGroup.ext (fun u ↦ Units.ext ?_) (fun w' ↦ Units.ext ?_)
  · have h1 : (IdeleGroup.ofAdicCompletion (𝓞 H) H w x : AdeleRing (𝓞 H) H).1 = 1 :=
      funext fun u' ↦ by rw [← InfinitePlace.coe_ideleInfiniteCoord u',
        InfinitePlace.ideleInfiniteCoord_ofAdicCompletion u' w x, Units.val_one]; rfl
    rw [InfinitePlace.coe_ideleInfiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_fst, h1, map_one, Pi.one_apply,
      InfinitePlace.ideleInfiniteCoord_ofAdicCompletion u w _, Units.val_one]
  · let e := (d : H ≃ₐ[F] H).toRingEquiv
    let eInt := MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) (d : H ≃ₐ[F] H)
    have hne_bot : Ideal.comap eInt.toRingHom w'.asIdeal ≠ ⊥ := fun h ↦ w'.ne_bot
      ((Submodule.eq_bot_iff _).2 fun z hz ↦ by
        have h0 := ((Submodule.eq_bot_iff _).1 h) (eInt.symm z) (by rw [Ideal.mem_comap]; simpa using hz)
        simpa using congrArg eInt h0)
    let w'' : HeightOneSpectrum (𝓞 H) := ⟨Ideal.comap eInt.toRingHom w'.asIdeal, inferInstance, hne_bot⟩
    have hw'_smul : w'.asIdeal = (d : H ≃ₐ[F] H) • w''.asIdeal := by
      rw [Ideal.pointwise_smul_def]; exact (Ideal.map_comap_of_surjective _ eInt.surjective w'.asIdeal).symm
    have hw'' : ∀ z, w'.valuation H (e z) = w''.valuation H z :=
      valuation_apply_eq_of_asIdeal_eq_smul (d : H ≃ₐ[F] H) hw'_smul
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_snd, GlobalNumberFields.finiteAdeleGaloisAction_apply,
      GlobalNumberFields.finiteAdeleEquiv_apply_eq_adicCompletionCongr e hw'',
      HeightOneSpectrum.coe_ideleFiniteCoord]
    by_cases hw : w' = w
    · have hw''eq : w'' = w := HeightOneSpectrum.ext (by
        have hfix : (d : H ≃ₐ[F] H) • w.asIdeal = w.asIdeal := MulAction.mem_stabilizer_iff.mp d.property
        have h1 : (d : H ≃ₐ[F] H) • w''.asIdeal = (d : H ≃ₐ[F] H) • w.asIdeal := (hw ▸ hw'_smul).symm.trans hfix.symm
        simpa using congrArg ((d : H ≃ₐ[F] H)⁻¹ • ·) h1)
      have hsub : ∀ (u : HeightOneSpectrum (𝓞 H)) (hu : u = w)
          (hu' : ∀ z, w'.valuation H (e z) = u.valuation H z),
          HeightOneSpectrum.adicCompletionCongr u w' e hu'
            ((IdeleGroup.ofAdicCompletion (𝓞 H) H w x : AdeleRing (𝓞 H) H).2 u) =
            (hw ▸ decompositionHom v w d x : w'.adicCompletion H) := by
        intro u hu hu'; subst hu hw
        rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
          HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, HeightOneSpectrum.decompositionHom_apply]
        exact congrFun (congrArg DFunLike.coe (HeightOneSpectrum.eq_completionCongr_of_continuous
          (v := v) (d : H ≃ₐ[F] H) (MulAction.mem_stabilizer_iff.mp d.property).symm
          (f := (w'.adicCompletionCongr w' e hu').toRingHom)
          (HeightOneSpectrum.continuous_adicCompletionCongr _)
          (HeightOneSpectrum.adicCompletionCongr_algebraMap _))) _
      rw [hsub w'' hw''eq hw'']; subst hw
      rw [← HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]; rfl
    · have hw''ne : w'' ≠ w := fun h ↦ hw (HeightOneSpectrum.ext <| by
        rw [hw'_smul, h]; exact MulAction.mem_stabilizer_iff.mp d.property)
      rw [← HeightOneSpectrum.coe_ideleFiniteCoord w'',
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w'' hw''ne, Units.val_one, map_one,
        ← HeightOneSpectrum.coe_ideleFiniteCoord w', HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hw,
        Units.val_one]

private theorem adicCompletionExtension_comp_apply {F K L : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [Field L] [NumberField L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (v : HeightOneSpectrum (𝓞 F)) (w₁ : HeightOneSpectrum (𝓞 K))
    (w₂ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v.asIdeal]
    [w₂.asIdeal.LiesOver v.asIdeal] [w₂.asIdeal.LiesOver w₁.asIdeal] (a : v.adicCompletion F) :
    (HeightOneSpectrum.adicCompletionExtension K L w₁ w₂)
        (algebraMap (v.adicCompletion F) (w₁.adicCompletion K) a) =
      algebraMap (v.adicCompletion F) (w₂.adicCompletion L) a := by
  have hcoe {A R' B' C : Type} [Field A] [CommRing R'] [IsDedekindDomain R'] [Algebra R' A]
      [IsFractionRing R' A] [CommRing B'] [IsDedekindDomain B'] [Field C] [Algebra B' C]
      [IsFractionRing B' C] [Algebra A C] [Algebra R' B'] [Algebra R' C] [IsScalarTower R' A C]
      [IsScalarTower R' B' C] (u₁ : HeightOneSpectrum R') (u₂ : HeightOneSpectrum B')
      [u₂.asIdeal.LiesOver u₁.asIdeal] (z : A) :
      (HeightOneSpectrum.adicCompletionExtension A C u₁ u₂) (algebraMap A _ z) =
        algebraMap C _ (algebraMap A C z) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, HeightOneSpectrum.algebraMap_adicCompletion,
      Function.comp_apply, Function.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]; rfl
  have halg {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
      (u₁ : HeightOneSpectrum (𝓞 A)) (u₂ : HeightOneSpectrum (𝓞 B)) [u₂.asIdeal.LiesOver u₁.asIdeal] :
      (algebraMap (u₁.adicCompletion A) (u₂.adicCompletion B) : u₁.adicCompletion A → u₂.adicCompletion B) =
        HeightOneSpectrum.adicCompletionExtension A B u₁ u₂ :=
    (HeightOneSpectrum.denseRange_algebraMap A u₁).equalizer
      ((continuous_id.smul continuous_const).congr fun z ↦ (Algebra.algebraMap_eq_smul_one z).symm)
      (HeightOneSpectrum.continuous_adicCompletionExtension A B u₁ u₂) (funext fun x ↦ by
        change algebraMap (u₁.adicCompletion A) (u₂.adicCompletion B) (algebraMap A _ x) =
          (HeightOneSpectrum.adicCompletionExtension A B u₁ u₂) (algebraMap A _ x)
        rw [← IsScalarTower.algebraMap_apply A (u₁.adicCompletion A) (u₂.adicCompletion B),
          IsScalarTower.algebraMap_apply A B (u₂.adicCompletion B), hcoe u₁ u₂ x])
  rw [halg v w₁, halg v w₂]
  exact congrFun ((HeightOneSpectrum.denseRange_algebraMap F v).equalizer
    ((HeightOneSpectrum.continuous_adicCompletionExtension K L w₁ w₂).comp
      (HeightOneSpectrum.continuous_adicCompletionExtension F K v w₁))
    (HeightOneSpectrum.continuous_adicCompletionExtension F L v w₂) (funext fun x ↦ by
      change (HeightOneSpectrum.adicCompletionExtension K L w₁ w₂)
        ((HeightOneSpectrum.adicCompletionExtension F K v w₁) (algebraMap F _ x)) =
        (HeightOneSpectrum.adicCompletionExtension F L v w₂) (algebraMap F _ x)
      rw [hcoe v w₁ x, hcoe w₁ w₂ _, hcoe v w₂ x, IsScalarTower.algebraMap_apply F K L x])) a

def localUnitsToIdelesAux [IsGalois F H] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    Rep.res (decompositionHom v w) (localUnitsRep (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal).subtype (idelesRep F H) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (IdeleGroup.ofAdicCompletion (𝓞 H) H w).toAdditive.toIntLinearMap
    fun d x ↦ congrArg Additive.ofMul (ofAdicCompletion_smul_aux v w d x.toMul).symm

theorem localFundamentalClass_map_eq_res_global_aux [IsGalois F H]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    groupCohomology.map (MonoidHom.id _)
        (localUnitsToIdelesAux (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal).subtype).map
            (idelesToIdeleClass F H)) 2
      (groupCohomology.map (decompositionHom v w) (𝟙 _) 2
        (localFundamentalClass (F := F) (H := H) v w)) =
      groupCohomology.map (MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal).subtype
        (𝟙 (Rep.res (MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal).subtype (ideleClassRep F H))) 2
        (globalLayerCohomologyEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) 2
          ((globalClassFormation F).fundamentalClass
            (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)))) := by
  let D := MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal
  let Kv := v.adicCompletion F; let Lw := w.adicCompletion H
  let ι_loc : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let V_loc := fixingOpenNormalSubgroup Kv Lw; let L_loc := NormalLayer.ofOpenNormal V_loc
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift; let := fieldRangeNumberField ι
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let S' := D.comap (layerGalEquiv (K := F) (L := H) ι).toMonoidHom; let L' := L.subgroupLayer S'
  let eS : L'.Gal ≃* D := (L.subgroupGalEquiv S').trans
    (subgroupComapEquiv (layerGalEquiv (K := F) (L := H) ι) D)
  let u_id := groupCohomology.map (MonoidHom.id _) (localUnitsToIdelesAux (F := F) (H := H) v w) 2
    (groupCohomology.map (decompositionHom v w) (𝟙 _) 2 (localFundamentalClass (F := F) (H := H) v w))
  refine localToGlobal_of_ideleSumLocalInv F H D u_id _ (by
    dsimp only [u_id]
    conv_rhs => rw [← ModuleCat.comp_apply, ← groupCohomology.map_comp]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr (by ext; rfl) (by ext; rfl) 2) _) ?_
  obtain ⟨c_loc, c, hc_loc, hdeg, hy_eq, hcoeff⟩ := exists_pushed_idele_cocycle D
    (decompositionHom v w) ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩
    (localUnitsToIdelesAux v w) ((localClassFormation Kv).fundamentalClass L_loc)
  dsimp only [u_id, localFundamentalClass]; rw [hy_eq, hdeg]
  let φ₀ : ι.fieldRange →ₐ[F] SeparableClosure Kv := (ι_loc.restrictScalars F).comp
    ((IsScalarTower.toAlgHom F H Lw).comp ι.equivFieldRange.symm.toAlgHom)
  obtain ⟨τ, hτ_dom⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable ι.fieldRange
    (E := SeparableClosure F) (K := F) (M := SeparableClosure Kv) φ₀
  have hτ : ∀ h : H, τ (ι h) = ι_loc (algebraMap H Lw h) := fun h ↦ by
    have := AlgHom.congr_fun hτ_dom (ι.equivFieldRange h)
    change τ (ι h) = φ₀ (ι.equivFieldRange h) at this; simpa [φ₀] using this
  let φ_τ : AbsoluteGaloisGroup Kv →ₜ* AbsoluteGaloisGroup F := absoluteGaloisGroupMap τ
  have hτ_mem : ∀ g : AbsoluteGaloisGroup Kv, φ_τ g ∈ L'.ground.toSubgroup := fun g ↦ by
    obtain ⟨d, hd⟩ := decompositionHom_surjective v w (ι_loc.restrictNormalHom g)
    exact mem_subgroupGround_of_act D (φ_τ g) d fun h ↦ τ.injective (by
      change τ ((φ_τ g) (ι h)) = τ (ι ((d : H ≃ₐ[F] H) h))
      rw [absoluteGaloisGroupMap_commutes, hτ, hτ, ← decompositionHom_algebraMap (v := v) (w := w) d h, hd,
        AlgHom.restrictNormalHom_commutes])
  have hvanish : ∀ (v' : HeightOneSpectrum (𝓞 F))
      (τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F))
      (s : AbsoluteGaloisGroup F) (hne : v' ≠ v ∨ (v' = v ∧ HEq τ₁ τ ∧ s ∉ L'.ground.toSubgroup))
      (q : L'.ground.toSubgroup × L'.ground.toSubgroup),
      ideleCoeffComponent (τ₁.comp s) ((L'.inflCocycle2 (ideleCoeffEquivIdeleFormation F)
        (ideleCoeffEquivIdeleFormation_smul F) c).1 q) = 0 := fun v' τ₁ s hne q ↦ by
    let : Algebra H ι.fieldRange := ι.equivFieldRange.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower F H ι.fieldRange := IsScalarTower.of_algebraMap_eq fun z ↦
      (AlgEquiv.commutes ι.equivFieldRange z).symm
    obtain ⟨w', hw'_over, τ₁', hτ₁'⟩ := exists_algHom_adicCompletion_eq ι.fieldRange v'
      ((τ₁.comp s).comp ι.fieldRange.val)
    have hw'_ne : HeightOneSpectrum.under (𝓞 H) w' ≠ w := fun heq ↦ by
      rcases hne with hv' | ⟨hv'_eq, hτ₁_eq, hs_nmem⟩
      · apply hv'; apply HeightOneSpectrum.ext
        have h1 : (HeightOneSpectrum.under (𝓞 H) w').asIdeal = Ideal.under (𝓞 H) w'.asIdeal :=
          HeightOneSpectrum.under_asIdeal _ _
        have h2 : (w.asIdeal.under (𝓞 F)) = v.asIdeal := (w.asIdeal.over_def v.asIdeal).symm
        have hcomap : (algebraMap (𝓞 H) (𝓞 ι.fieldRange)).comp (algebraMap (𝓞 F) (𝓞 H)) =
            algebraMap (𝓞 F) (𝓞 ι.fieldRange) :=
          (IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H) (𝓞 ι.fieldRange)).symm
        rw [hw'_over.over, Ideal.under_def, ← hcomap, ← Ideal.comap_comap]
        change Ideal.under (𝓞 F) (Ideal.under (𝓞 H) w'.asIdeal) = v.asIdeal
        rw [← h1, heq, h2]
      · cases hv'_eq.symm; cases hτ₁_eq
        have hunder_over : w'.asIdeal.LiesOver w.asIdeal := by
          constructor; rw [← heq, HeightOneSpectrum.under_asIdeal, Ideal.under_def]
        let τH : Lw →ₐ[Kv] SeparableClosure Kv :=
          { toRingHom := τ₁'.toRingHom.comp (HeightOneSpectrum.adicCompletionExtension H ι.fieldRange w w'),
            commutes' := fun a ↦ by
              change τ₁' ((HeightOneSpectrum.adicCompletionExtension H ι.fieldRange w w')
                (algebraMap Kv Lw a)) = algebraMap Kv _ a
              rw [adicCompletionExtension_comp_apply _ w w' a, τ₁'.commutes] }
        obtain ⟨σ₀, hσ₀⟩ := AlgHom.exists_comp_eq_of_normal ι_loc τH
        obtain ⟨d₀, hd₀⟩ := decompositionHom_surjective v w σ₀
        exact hs_nmem <| mem_subgroupGround_of_act D s d₀ fun h ↦ τ.injective (by
          have h1 := hτ₁' (ι.equivFieldRange h)
          change τ (s (ι h)) = τ₁' (algebraMap ι.fieldRange _ (algebraMap H ι.fieldRange h)) at h1
          have h2 : algebraMap ι.fieldRange (w'.adicCompletion ι.fieldRange) (algebraMap H ι.fieldRange h) =
              (HeightOneSpectrum.adicCompletionExtension H ι.fieldRange w w') (algebraMap H Lw h) := by
            rw [HeightOneSpectrum.algebraMap_adicCompletion, HeightOneSpectrum.algebraMap_adicCompletion,
              Function.comp_apply, Function.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]; rfl
          rw [h2] at h1; change τ (s (ι h)) = τH (algebraMap H Lw h) at h1
          change τ (s (ι h)) = τ (ι ((d₀ : H ≃ₐ[F] H) h))
          rw [h1, ← hσ₀, AlgHom.coe_comp, Function.comp_apply]
          change ι_loc (σ₀ (algebraMap H Lw h)) = τ (ι ((d₀ : H ≃ₐ[F] H) h))
          rw [← hd₀, decompositionHom_algebraMap (v := v) (w := w), ← hτ])
    rw [NormalLayer.inflCocycle2_apply, hcoeff]; apply Additive.toMul.injective
    rw [toMul_zero, ← Units.val_eq_one,
      toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq_map_ideleFiniteCoord w' τ₁'
        (τ₁.comp s) hτ₁', Units.coe_map, MonoidHom.coe_ofClass]
    have hfin_zero : ∀ y : Additive (w.adicCompletion H)ˣ,
        w'.ideleFiniteCoord (Units.map (GlobalNumberFields.adeleEquiv H ι.fieldRange
          ι.equivFieldRange.toRingEquiv).toMonoidHom
          (Additive.toMul ((localUnitsToIdelesAux v w).hom y))) = 1 := fun y ↦ Units.ext <| by
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, Units.coe_map]
      change ((GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
        (IdeleGroup.ofAdicCompletion (𝓞 H) H w y.toMul : AdeleRing (𝓞 H) H)).2) w' = 1
      rw [GlobalNumberFields.adeleEquiv_snd]
      erw [GlobalNumberFields.finiteAdeleEquiv_apply]
      rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hw'_ne, Units.val_one, map_one]
    erw [hfin_zero]; rw [Units.val_one, map_one]
  have hsupp : ideleSupport F L' (groupCohomology.H2π _ c) ⊆ {v} := fun v' hv' ↦ by
    rw [Finset.mem_singleton]; by_contra hne
    rw [mem_ideleSupport, ideleLocalInvAt_apply, ideleLayerCorInfl_apply,
      NormalLayer.explicitInfl2_H2π] at hv'
    apply hv'; let τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F) := IsSepClosed.lift
    rw [ideleBrLocalization_apply τ₁, ContCohomology.explicitCor2_mk, ContCohomology.explicitMap2_mk,
      cor2_map2_eq_zero L'.ground.isOpen (absoluteGaloisGroupMap τ₁) (ideleCoeffComponent τ₁)
        continuous_of_discreteTopology (ideleCoeffComponent_smul τ₁) _ fun s q ↦ by
          rw [← ideleCoeffComponent_comp]; exact hvanish v' τ₁ s (Or.inl hne) q,
      QuotientAddGroup.mk_zero, unitsRepH2Equiv_zero, (invMap _).map_zero]
  have hinf0 : ∀ w' : InfinitePlace F, ideleInfiniteInvAt F L' w' (groupCohomology.H2π _ c) = 0 := fun w' ↦ by
    rw [ideleInfiniteInvAt_apply, ideleLayerCorInfl_apply, NormalLayer.explicitInfl2_H2π]
    let τ₁ : SeparableClosure F →ₐ[F] SeparableClosure w'.Completion := IsSepClosed.lift
    rw [ideleInfiniteBrLocalization_apply τ₁, ContCohomology.explicitCor2_mk, ContCohomology.explicitMap2_mk,
      cor2_map2_eq_zero L'.ground.isOpen (absoluteGaloisGroupMap τ₁) (ideleCoeffInfiniteComponent τ₁)
        continuous_of_discreteTopology (ideleCoeffInfiniteComponent_smul τ₁) _ fun s q ↦ by
          rw [← ideleCoeffInfiniteComponent_comp, NormalLayer.inflCocycle2_apply, hcoeff]
          apply Additive.toMul.injective
          rw [toMul_zero, ← Units.val_eq_one, toMul_ideleCoeffInfiniteComponent_ideleCoeffOfIntermediateField]
          have h1 : ∀ y : (w.adicCompletion H)ˣ,
              (IdeleGroup.ofAdicCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H).1 = 1 := fun y ↦
            funext fun u ↦ by rw [← InfinitePlace.coe_ideleInfiniteCoord,
              InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Units.val_one]; rfl
          have h_fst : ∀ y : Additive (w.adicCompletion H)ˣ,
              ((Units.map (GlobalNumberFields.adeleEquiv H ι.fieldRange
                ι.equivFieldRange.toRingEquiv).toMonoidHom
                (Additive.toMul ((localUnitsToIdelesAux v w).hom y)) :
                AdeleRing (𝓞 ι.fieldRange) ι.fieldRange).1) = 1 := fun y ↦ by
            rw [Units.coe_map]
            change (GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
              (IdeleGroup.ofAdicCompletion (𝓞 H) H w y.toMul : AdeleRing (𝓞 H) H)).1 = 1
            rw [GlobalNumberFields.adeleEquiv_fst, h1, map_one]
          erw [h_fst]; rw [map_one, map_one],
      QuotientAddGroup.mk_zero, unitsRepH2Equiv_zero, (infiniteInvMap w').map_zero]
  rw [ideleSumLocalInv_eq_sum F L' (groupCohomology.H2π _ c) hsupp, Finset.sum_singleton]
  simp only [hinf0, Finset.sum_const_zero, add_zero]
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
      (decompositionHom v w (eS (f_g g))) = (NormalLayer.galOfOpenNormalEquiv V_loc).symm ↑g := fun g ↦ by
    obtain ⟨d, hd⟩ := decompositionHom_surjective v w (ι_loc.restrictNormalHom g)
    have hact : ∀ h : H, (φ_τ g) (ι h) = ι ((d : H ≃ₐ[F] H) h) := fun h ↦ τ.injective (by
      change τ ((φ_τ g) (ι h)) = τ (ι ((d : H ≃ₐ[F] H) h))
      rw [absoluteGaloisGroupMap_commutes, hτ, hτ, ← decompositionHom_algebraMap (v := v) (w := w) d h, hd,
        AlgHom.restrictNormalHom_commutes])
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
  let w_img := HeightOneSpectrum.under (𝓞 ι.fieldRange) w
  have hw_img_over : w_img.asIdeal.LiesOver v.asIdeal := by
    constructor; rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.comap_comap]
    have hc : (algebraMap (𝓞 ι.fieldRange) (𝓞 H)).comp (algebraMap (𝓞 F) (𝓞 ι.fieldRange)) =
        algebraMap (𝓞 F) (𝓞 H) := (IsScalarTower.algebraMap_eq _ _ _).symm
    rw [hc, ← Ideal.under_def, w.asIdeal.over_def v.asIdeal]
  let τ_img : w_img.adicCompletion ι.fieldRange →ₐ[Kv] SeparableClosure Kv :=
    { toRingHom := ι_loc.toRingHom.comp (HeightOneSpectrum.adicCompletionExtension ι.fieldRange H w_img w),
      commutes' := fun a ↦ by
        change ι_loc ((HeightOneSpectrum.adicCompletionExtension ι.fieldRange H w_img w)
          (algebraMap Kv _ a)) = algebraMap Kv _ a
        rw [adicCompletionExtension_comp_apply v w_img w a, ι_loc.commutes] }
  have hτ_img : ∀ z' : ι.fieldRange, τ ↑z' = τ_img (algebraMap ι.fieldRange _ z') := fun z' ↦ by
    obtain ⟨h, rfl⟩ := ι.equivFieldRange.surjective z'
    have he1 : algebraMap ι.fieldRange H (ι.equivFieldRange h) = h := ι.equivFieldRange.symm_apply_apply h
    change τ (ι h) = ι_loc ((HeightOneSpectrum.adicCompletionExtension ι.fieldRange H w_img w)
      (algebraMap ι.fieldRange _ (ι.equivFieldRange h)))
    rw [hτ, show (HeightOneSpectrum.adicCompletionExtension ι.fieldRange H w_img w)
        (algebraMap ι.fieldRange _ (ι.equivFieldRange h)) = algebraMap H Lw h from by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, HeightOneSpectrum.algebraMap_adicCompletion,
        Function.comp_apply, Function.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]
      congr 2; simpa using he1]
  rw [ideleLocalInvAt_apply, ideleBrLocalization_apply τ, ideleLayerCorInfl_apply,
    NormalLayer.explicitInfl2_H2π, ContCohomology.explicitCor2_eq_transversal _ _ _ t ht L'.ground.isOpen,
    ContCohomology.explicitCor2Transversal_mk, ContCohomology.explicitMap2_mk]
  have hcoc_eq : ContCohomology.cocyclesMap2 (AbsoluteGaloisGroup F) (IdeleCoeff F)
      (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv) φ_τ (ideleCoeffComponent τ)
      continuous_of_discreteTopology (ideleCoeffComponent_smul τ)
      ((ContCohomology.cocyclesCor2 (AbsoluteGaloisGroup F) (IdeleCoeff F) L'.ground.toSubgroup t ht
        L'.ground.isOpen) (L'.inflCocycle2 (ideleCoeffEquivIdeleFormation F)
          (ideleCoeffEquivIdeleFormation_smul F) c)) = z := by
    refine Subtype.ext (funext fun p ↦ ?_)
    rw [cor2_map2_single L'.ground.isOpen φ_τ (ideleCoeffComponent τ) continuous_of_discreteTopology
      (ideleCoeffComponent_smul τ) hτ_mem t ht ht1 _ p fun u hu q ↦ by
        rw [← ideleCoeffComponent_comp]; exact hvanish v τ (t u) (Or.inr ⟨rfl, HEq.rfl, htn u hu⟩) q]
    rw [NormalLayer.inflCocycle2_apply, hz]
    change ideleCoeffComponent τ ((ideleCoeffEquivIdeleFormation F).symm
        ↑(c (f_g p.1, f_g p.2))) = _
    rw [hcoeff]; apply Additive.toMul.injective
    rw [toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq_map_ideleFiniteCoord w_img τ_img τ hτ_img]
    have hlhs_u : ∀ y : (w.adicCompletion H)ˣ, Units.map τ_img.toMonoidHom (w_img.ideleFiniteCoord
        (Units.map (GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv).toMonoidHom
          (IdeleGroup.ofAdicCompletion (𝓞 H) H w y))) = Units.map ι_loc.toMonoidHom y := fun y ↦ by
      apply Units.ext; rw [Units.coe_map, Units.coe_map, HeightOneSpectrum.coe_ideleFiniteCoord]
      have hid := congrFun (congrArg DFunLike.coe (GlobalNumberFields.finiteAdeleEquiv_trans H ι.fieldRange H
        ι.equivFieldRange.toRingEquiv ι.equivFieldRange.symm.toRingEquiv))
        (IdeleGroup.ofAdicCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H).2
      rw [show ι.equivFieldRange.toRingEquiv.trans ι.equivFieldRange.symm.toRingEquiv = RingEquiv.refl H
          from by ext; simp, GlobalNumberFields.finiteAdeleEquiv_refl] at hid
      have hidw := congrFun (congrArg DFunLike.coe hid) w
      change (GlobalNumberFields.finiteAdeleEquiv ι.fieldRange H ι.equivFieldRange.symm.toRingEquiv
        (GlobalNumberFields.finiteAdeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
          (IdeleGroup.ofAdicCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H).2)) w = _ at hidw
      rw [GlobalNumberFields.finiteAdeleEquiv_apply, RingEquiv.refl_apply,
        ← HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self] at hidw
      change ι_loc (HeightOneSpectrum.adicCompletionExtension ι.fieldRange H w_img w
        ((GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv
          (IdeleGroup.ofAdicCompletion (𝓞 H) H w y : AdeleRing (𝓞 H) H)).2 w_img)) = ι_loc y
      rw [GlobalNumberFields.adeleEquiv_snd]
      exact congrArg ι_loc hidw
    erw [hlhs_u]
    exact (congrArg (fun y ↦ Units.map ι_loc.toMonoidHom (Additive.toMul (Rep.toAdditive y)))
        (layerCoefficientHom_apply ι_loc _)).trans <|
      (congrArg (fun q ↦ Units.map ι_loc.toMonoidHom
          (Additive.toMul (Rep.toAdditive (layerCoefficientEquiv ι_loc (c_loc q)))))
        (congrArg₂ Prod.mk (hfg p.1) (hfg p.2))).trans
        (congrArg Additive.toMul (layerCoefficientEquiv_apply_coe ι_loc _))
  rw [hcoc_eq, show (unitsRepH2Equiv Kv) (QuotientAddGroup.mk z) = brInfl V_loc (groupCohomology.H2π _ c_loc) from
    (brInfl_H2π V_loc c_loc z hz).symm, ← localClassFormation_inv Kv V_loc, ← hc_loc, (localClassFormation Kv).inv_fundamentalClass]

end Lib.BrumerStark.RitterWeiss
