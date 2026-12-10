module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import Mathlib.Tactic.TypeStar

/-!
# Global Layer-to-Subgroup Cohomology Equivalences

Helper module for `Lib.BrumerStark.RitterWeiss.LocalGlobalCompat` providing the subgroup
cohomology isomorphisms identifying layer cohomology of `globalFormation F` and `ideleFormation F`
with `groupCohomology (Rep.res S.subtype (ideleClassRep F H))` and
`groupCohomology (Rep.res S.subtype (idelesRep F H))`, together with the invariant-sum reduction
`localToGlobal_of_ideleSumLocalInv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

theorem fieldRangeNumberField {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (ι : H →ₐ[F] SeparableClosure F) : NumberField ι.fieldRange :=
  have : FiniteDimensional F ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  .of_module_finite F _

def globalLayerClassEquiv (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsGalois F H] :
    ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep (globalFormation F)).V ≃ₗ[ℤ]
      (ideleClassRep F H).V :=
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  letI := fieldRangeNumberField ι
  ((ideleClassLevelEquiv (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)).symm.trans
    (GlobalNumberFields.ideleClassEquiv (ι.equivFieldRange.symm : ι.fieldRange ≃+* H)).toAdditive
    ).toIntLinearEquiv

theorem globalLayerClassEquiv_ρ (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsGalois F H]
    (γ : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).Gal) :
    (globalLayerClassEquiv F H).toLinearMap ∘ₗ
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep (globalFormation F)).ρ γ =
      (ideleClassRep F H).ρ (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) γ) ∘ₗ
        (globalLayerClassEquiv F H).toLinearMap := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let hE := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι
  let := fieldRangeNumberField ι
  let e₁ := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr
  ext x; obtain ⟨y, rfl⟩ := (ideleClassLevelEquiv hE).surjective x
  have h1 := L.ideleClassLevelEquiv_ρ hE (e := e₁) (coe_autCongr_layerGalEquiv_mk_apply ι) (e₁ γ) y
  rw [MulEquiv.symm_apply_apply] at h1
  have h2 := (congrArg (ideleClassLevelEquiv hE).symm h1).symm.trans
    (AddEquiv.symm_apply_apply (ideleClassLevelEquiv hE) _)
  have h3 := GlobalNumberFields.ideleClassEquiv_smul ι.equivFieldRange.symm (e₁ γ) (Additive.toMul y)
  have h4 : ι.equivFieldRange.symm.autCongr (e₁ γ) = layerGalEquiv ι γ :=
    AlgEquiv.ext fun z ↦ by simp [e₁, AlgEquiv.autCongr_apply]
  rw [h4] at h3
  change (GlobalNumberFields.ideleClassEquiv _).toAdditive
      ((ideleClassLevelEquiv hE).symm (((L.rep (globalFormation F)).ρ γ) ((ideleClassLevelEquiv hE) y))) =
    (ideleClassRep F H).ρ (layerGalEquiv ι γ) ((GlobalNumberFields.ideleClassEquiv _).toAdditive
      ((ideleClassLevelEquiv hE).symm ((ideleClassLevelEquiv hE) y)))
  rw [h2, AddEquiv.symm_apply_apply]; exact congrArg Additive.ofMul h3

def globalLayerIdeleEquiv (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsGalois F H] :
    ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep (ideleFormation F)).V ≃ₗ[ℤ]
      (idelesRep F H).V :=
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  letI := fieldRangeNumberField ι
  ((ideleLevelEquiv (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)).symm.trans
    (Units.mapEquiv (GlobalNumberFields.adeleEquiv ι.fieldRange H
      ι.equivFieldRange.symm).toMulEquiv).toAdditive).toIntLinearEquiv

theorem globalLayerIdeleEquiv_ρ (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsGalois F H]
    (γ : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).Gal) :
    (globalLayerIdeleEquiv F H).toLinearMap ∘ₗ
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep (ideleFormation F)).ρ γ =
      (idelesRep F H).ρ (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) γ) ∘ₗ
        (globalLayerIdeleEquiv F H).toLinearMap := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let hE := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι
  let := fieldRangeNumberField ι
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective γ; ext x
  obtain ⟨y, rfl⟩ := (ideleLevelEquiv hE).surjective x; obtain ⟨a, rfl⟩ := Additive.ofMul.surjective y
  have hres : u.1.restrictNormal ι.fieldRange =
      ((layerGalEquiv ι).trans ι.equivFieldRange.autCongr) (QuotientGroup.mk u) :=
    AlgEquiv.ext fun z ↦ Subtype.ext ((AlgHom.restrictNormal_commutes u.1.toAlgHom ι.fieldRange z).trans
      (coe_autCongr_layerGalEquiv_mk_apply ι u z).symm)
  have hsm := ideleLevelEquiv_smul hE u.1 a; rw [hres] at hsm
  have hact : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep (ideleFormation F)).ρ
        (QuotientGroup.mk u) ((ideleLevelEquiv hE) (.ofMul a)) =
      (ideleLevelEquiv hE) (.ofMul (Units.map ↑((GlobalNumberFields.adeleGaloisAction F ι.fieldRange)
        (((layerGalEquiv ι).trans ι.equivFieldRange.autCongr) (QuotientGroup.mk u))) a)) :=
    Subtype.ext hsm.symm
  change (globalLayerIdeleEquiv F H) (((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep
      (ideleFormation F)).ρ (QuotientGroup.mk u) ((ideleLevelEquiv hE) (.ofMul a))) = _
  rw [hact]
  have h_eq : (GlobalNumberFields.adeleEquiv ι.fieldRange H ι.equivFieldRange.symm)
      (((GlobalNumberFields.adeleGaloisAction F ι.fieldRange)
        (((layerGalEquiv ι).trans ι.equivFieldRange.autCongr) (QuotientGroup.mk u))) (a : AdeleRing _ _)) =
      ((GlobalNumberFields.adeleGaloisAction F H) (layerGalEquiv ι (QuotientGroup.mk u)))
        ((GlobalNumberFields.adeleEquiv ι.fieldRange H ι.equivFieldRange.symm) (a : AdeleRing _ _)) := by
    rw [GlobalNumberFields.adeleGaloisAction_apply, GlobalNumberFields.adeleGaloisAction_apply]
    change ((GlobalNumberFields.adeleEquiv ι.fieldRange ι.fieldRange _).trans
      (GlobalNumberFields.adeleEquiv ι.fieldRange H ι.equivFieldRange.symm)) _ =
      ((GlobalNumberFields.adeleEquiv ι.fieldRange H ι.equivFieldRange.symm).trans
      (GlobalNumberFields.adeleEquiv H H _)) _
    rw [GlobalNumberFields.adeleEquiv_trans, GlobalNumberFields.adeleEquiv_trans]
    congr 2; ext z; simp [AlgEquiv.autCongr_apply]
  change (Units.mapEquiv _).toAdditive ((ideleLevelEquiv hE).symm ((ideleLevelEquiv hE) (.ofMul _))) =
    ((idelesRep F H).ρ _) ((Units.mapEquiv _).toAdditive ((ideleLevelEquiv hE).symm
      ((ideleLevelEquiv hE) (.ofMul a))))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  apply Additive.toMul.injective; apply Units.ext
  erw [GlobalNumberFields.coe_idele_smul]; exact h_eq

def subgroupComapEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (S : Subgroup G₂) : S.comap e.toMonoidHom ≃* S where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

def globalSubgroupIso (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsGalois F H] (F' : Formation (AbsoluteGaloisGroup F)) (B : Rep ℤ (H ≃ₐ[F] H))
    (eV : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep F').V ≃ₗ[ℤ] B.V)
    (he : ∀ γ, eV.toLinearMap ∘ₗ
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep F').ρ γ =
      B.ρ (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) γ) ∘ₗ eV.toLinearMap)
    (S : Subgroup (H ≃ₐ[F] H)) (n : ℕ) :
    ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
        (S.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).H F' n ≅
      groupCohomology (Rep.res S.subtype B) n :=
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let eG := layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)
  let S' : Subgroup L.Gal := S.comap eG.toMonoidHom
  let eS : (L.subgroupLayer S').Gal ≃* S := (L.subgroupGalEquiv S').trans (subgroupComapEquiv eG S)
  let R := L.subgroupRestriction S'
  groupCohomology.mapIso eS ((Representation.equivOfIso (R.repIso F')).toLinearEquiv.trans eV)
    (fun γ ↦ by
      ext x
      have hgal : eG (R.galHom γ) = (eS γ : H ≃ₐ[F] H) := by
        rw [L.galHom_subgroupRestriction S']; rfl
      change eV ((R.repIso F').hom.hom _) = B.ρ (eS γ : H ≃ₐ[F] H) (eV ((R.repIso F').hom.hom x))
      rw [← hgal]
      exact (congrArg eV (Rep.hom_comm_apply (R.repIso F').hom γ x)).trans
        (LinearMap.congr_fun (he (R.galHom γ)) ((R.repIso F').hom.hom x))) n

abbrev globalLayerSubgroupIso (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsGalois F H] (S : Subgroup (H ≃ₐ[F] H)) (n : ℕ) :=
  globalSubgroupIso F H (globalFormation F) (ideleClassRep F H)
    (globalLayerClassEquiv F H) (globalLayerClassEquiv_ρ F H) S n

abbrev globalIdeleSubgroupIso (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsGalois F H] (S : Subgroup (H ≃ₐ[F] H)) (n : ℕ) :=
  globalSubgroupIso F H (ideleFormation F) (idelesRep F H)
    (globalLayerIdeleEquiv F H) (globalLayerIdeleEquiv_ρ F H) S n

theorem globalLayerSubgroupIso_hom_res (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsGalois F H] (S : Subgroup (H ≃ₐ[F] H)) :
    (globalLayerSubgroupIso F H S 2).hom
        (((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupRestriction
          (S.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).cohomologyRes
            (globalFormation F) 2 ((globalClassFormation F).fundamentalClass _)) =
      groupCohomology.map S.subtype (𝟙 _) 2
        (globalLayerCohomologyEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) 2
          ((globalClassFormation F).fundamentalClass
            (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)))) := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let S' := S.comap (layerGalEquiv ι).toMonoidHom; let R := L.subgroupRestriction S'
  let ecls : Rep.res (layerGalEquiv ι).symm (L.rep (globalFormation F)) ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(globalLayerClassEquiv F H).toLinearMap, fun g ↦ by
      have := globalLayerClassEquiv_ρ F H ((layerGalEquiv ι).symm g)
      rwa [MulEquiv.apply_symm_apply] at this⟩
  have hfund : globalLayerCohomologyEquiv ι 2 ((globalClassFormation F).fundamentalClass L) =
      groupCohomology.map (layerGalEquiv ι).symm ecls 2
        ((globalClassFormation F).fundamentalClass L) := by
    let := fieldRangeNumberField ι
    rw [globalLayerCohomologyEquiv_apply]
    erw [NormalLayer.ideleClassCohomologyEquiv_apply]
    rw [TauCeti.ClassFieldTheory.ideleClassCohomologyCongr_apply]
    simp only [groupCohomology.mapIso_inv, groupCohomology.mapIso_hom,
      ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
    refine ConcreteCategory.congr_hom (groupCohomology.map_congr ?_ (by ext x; rfl) 2) _
    ext g; change (layerGalEquiv ι).symm (ι.equivFieldRange.autCongr.symm
      (ι.equivFieldRange.symm.autCongr.symm g)) = (layerGalEquiv ι).symm g
    congr 1; exact AlgEquiv.ext fun z ↦ by simp [AlgEquiv.autCongr_apply]
  rw [hfund, globalLayerSubgroupIso, globalSubgroupIso, groupCohomology.mapIso_hom]
  change (groupCohomology.map _ _ 2) (R.cohomologyRes (globalFormation F) 2 _) = _
  rw [R.cohomologyRes_def, ← ModuleCat.comp_apply, ← groupCohomology.map_comp, ← ModuleCat.comp_apply]
  have hcomp := congrArg
    (fun f : groupCohomology (L.rep (globalFormation F)) 2 ⟶
        groupCohomology (Rep.res S.subtype (ideleClassRep F H)) 2 ↦
      f ((globalClassFormation F).fundamentalClass L))
    (groupCohomology.map_comp ((layerGalEquiv ι).symm : (H ≃ₐ[F] H) →* L.Gal) S.subtype ecls
      (𝟙 (Rep.res S.subtype (ideleClassRep F H))) 2).symm
  rw [hcomp]
  refine ConcreteCategory.congr_hom (groupCohomology.map_congr ?_ ?_ 2) _
  · ext γ; rw [L.galHom_subgroupRestriction S']
    dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    erw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]; rfl
  · ext x
    exact congrArg (globalLayerClassEquiv F H) (LinearMap.congr_fun
      (congrArg (fun f : Rep.res R.galHom (L.rep (globalFormation F)) ⟶
          Rep.res R.galHom (L.rep (globalFormation F)) ↦ f.hom.toLinearMap)
        (R.repIso (globalFormation F)).inv_hom_id)
      (x : Rep.res R.galHom (L.rep (globalFormation F))))

theorem globalLayerSubgroupIso_ideleToClassH2 (F H : Type) [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsGalois F H] (S : Subgroup (H ≃ₐ[F] H))
    (y : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
        (S.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).H
        (ideleFormation F) 2) :
    (globalLayerSubgroupIso F H S 2).hom
        (ideleToClassH2 F ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
          (S.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)) y) =
      groupCohomology.map (MonoidHom.id S)
        ((Rep.resFunctor S.subtype).map (idelesToIdeleClass F H)) 2
        ((globalIdeleSubgroupIso F H S 2).hom y) := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let S' := S.comap (layerGalEquiv ι).toMonoidHom; let R := L.subgroupRestriction S'
  let hE := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι; let := fieldRangeNumberField ι
  rw [ideleToClassH2_apply]; dsimp only [globalLayerSubgroupIso, globalIdeleSubgroupIso, globalSubgroupIso]
  simp only [groupCohomology.mapIso_hom, ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  refine ConcreteCategory.congr_hom (groupCohomology.map_congr (by ext; rfl) (by
    ext x; obtain ⟨z, hz⟩ := (ideleLevelEquiv hE).surjective ((R.repIso (ideleFormation F)).hom.hom x)
    obtain ⟨a, rfl⟩ := Additive.ofMul.surjective z
    have h1 : (R.repIso (globalFormation F)).hom.hom
          (((L.subgroupLayer S').repMap (ideleClassHom F)).hom x) =
        (L.repMap (ideleClassHom F)).hom ((R.repIso (ideleFormation F)).hom.hom x) :=
      Subtype.ext (by
        rw [LayerRestriction.repIso_hom_apply_coe, NormalLayer.repMap_hom_apply_coe,
          NormalLayer.repMap_hom_apply_coe, LayerRestriction.repIso_hom_apply_coe])
    have h2 : (L.repMap (ideleClassHom F)).hom ((ideleLevelEquiv hE) (.ofMul a)) =
        (ideleClassLevelEquiv hE) (.ofMul (↑a : IdeleClassGroup (𝓞 ι.fieldRange) ι.fieldRange)) :=
      Subtype.ext (by rw [NormalLayer.repMap_hom_apply_coe, ideleClassHom_ideleLevelEquiv])
    change (globalLayerClassEquiv F H) ((R.repIso (globalFormation F)).hom.hom
        (((L.subgroupLayer S').repMap (ideleClassHom F)).hom x)) =
      (idelesToIdeleClass F H).hom ((globalLayerIdeleEquiv F H) ((R.repIso (ideleFormation F)).hom.hom x))
    rw [h1, ← hz, h2]
    change (GlobalNumberFields.ideleClassEquiv _).toAdditive ((ideleClassLevelEquiv hE).symm
        ((ideleClassLevelEquiv hE) (.ofMul ↑a))) =
      (idelesToIdeleClass F H).hom ((Units.mapEquiv _).toAdditive
        ((ideleLevelEquiv hE).symm ((ideleLevelEquiv hE) (.ofMul a))))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    erw [idelesToIdeleClass_hom_apply]
    exact congrArg Additive.ofMul (GlobalNumberFields.ideleClassEquiv_mk
      ι.equivFieldRange.symm.toRingEquiv a)) 2) y

theorem localToGlobal_of_ideleSumLocalInv (F H : Type) [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsGalois F H] (S : Subgroup (H ≃ₐ[F] H))
    (u_id : groupCohomology (Rep.res S.subtype (idelesRep F H)) 2)
    (lhs : groupCohomology (Rep.res S.subtype (ideleClassRep F H)) 2)
    (hlhs : lhs = groupCohomology.map (MonoidHom.id S)
        ((Rep.resFunctor S.subtype).map (idelesToIdeleClass F H)) 2 u_id)
    (hsum : ideleSumLocalInv F ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
        (S.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom))
        ((globalIdeleSubgroupIso F H S 2).inv u_id) =
      ((1 / ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
        (S.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).degree : ℚ) :
        AddCircle (1 : ℚ))) :
    lhs = groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (ideleClassRep F H))) 2
      (globalLayerCohomologyEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) 2
        ((globalClassFormation F).fundamentalClass
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)))) := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let S' := S.comap (layerGalEquiv ι).toMonoidHom; let L' := L.subgroupLayer S'
  have h1 := ((globalClassFormation F).eq_fundamentalClass_iff
    (ideleToClassH2 F L' ((globalIdeleSubgroupIso F H S 2).inv u_id))).mpr
    (by rw [globalClassFormation_inv, globalInv_ideleToClassH2]; exact hsum)
  have h2 := congrArg (globalLayerSubgroupIso F H S 2).hom h1
  rwa [globalLayerSubgroupIso_ideleToClassH2, Iso.inv_hom_id_apply, ← hlhs,
    ← (globalClassFormation F).fundamentalClass_restrict (L.subgroupRestriction S'),
    globalLayerSubgroupIso_hom_res] at h2

theorem mem_subgroupGround_of_act {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsGalois F H] (D : Subgroup (H ≃ₐ[F] H))
    (s : AbsoluteGaloisGroup F) (d : D)
    (hact : ∀ h : H, s ((IsSepClosed.lift : H →ₐ[F] SeparableClosure F) h) =
      (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) ((d : H ≃ₐ[F] H) h)) :
    s ∈ ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
      (D.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).ground.toSubgroup := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  have hgal : ι.restrictNormalHom s = (d : H ≃ₐ[F] H) := AlgEquiv.ext fun h ↦ ι.injective (by
    change ι ((ι.restrictNormalHom s) h) = ι ((d : H ≃ₐ[F] H) h)
    rw [AlgHom.restrictNormalHom_commutes, hact])
  have hgs : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
      (D.comap (layerGalEquiv ι).toMonoidHom)).ground.toSubgroup =
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupGround
        (D.comap (layerGalEquiv ι).toMonoidHom) :=
    NormalLayer.ground_subgroupLayer _ _
  change s ∈ ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
    (D.comap (layerGalEquiv ι).toMonoidHom)).ground.toSubgroup
  rw [hgs]
  refine (NormalLayer.mem_subgroupGround _ _).mpr
    ⟨(NormalLayer.ground_ofOpenNormal (fixingOpenNormalSubgroup F H)).symm ▸ trivial, ?_⟩
  show (layerGalEquiv ι) (QuotientGroup.mk ⟨s,
    (NormalLayer.ground_ofOpenNormal (fixingOpenNormalSubgroup F H)).symm ▸ trivial⟩) ∈ D
  rw [← NormalLayer.galOfOpenNormalEquiv_symm_mk (fixingOpenNormalSubgroup F H) _,
    ← layerGalEquiv_symm_restrictNormalHom ι s, MulEquiv.apply_symm_apply, hgal]
  exact d.2

end Lib.BrumerStark.RitterWeiss
