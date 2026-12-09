module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Lib.BrumerStark.DyadicRW.CocycleBridgeAux
import Lib.BrumerStark.DyadicRW.CocycleBridgeLocal
import Lib.BrumerStark.DyadicRW.CoinflationAux
import Lib.ClassField.ClassFormationDuality.AugCoinv
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Construction of the cocycle-dual splitting map for `CocycleBridge`

`exists_splittingHom_of_cocycle_aux` is `exists_splittingHom_of_cocycle` with
`cocycleOnAbelianization` replaced by any additive `φ` agreeing with `κ` on `Gal(L/H)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section CocycleBridgeSplit

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **Finite class-formation duality on `𝔒_H` (DKSW Thm 5.1, BS2 Lemma 3.3)**: every `1`-cocycle
`κ : Gal(L/F) → N` induces `f : 𝔒_H →ₗ[ℤ[G]] N` with `range f = span(range κ)`, killing idele
classes in `ker(cocycleOnAbelianization ∘ globalArtinMap)`, and matching local coboundary
conditions on `C.ψ v` up to a global idele class `c_v ∈ C_H`. -/
theorem exists_splittingHom_of_cocycle_aux
    (C : DyadicPlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (φ : Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N)
    (hφ : ∀ τ : L ≃ₐ[H] L,
      φ (Additive.ofMul (Group.Abelianization.of τ)) = κ (AlgEquiv.restrictScalars F τ)) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    ∃ f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N,
      LinearMap.range f = Submodule.span (MonoidAlgebra ℤ (GalG F H)) (Set.range κ) ∧
      (∀ σ : L ≃ₐ[F] L, ∃ y : (globalSplittingModule F H).ρ.asModule,
        f y = κ σ ∧
        splittingToGroupRing F H y =
          MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
            MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) ∧
      (∀ c : IdeleClassGroup (𝓞 H) H,
        φ (globalArtinMap H L ι c) = 0 →
        f (repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
          ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) = 0) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
          [Q.LiesOver (C.wFin v).1.asIdeal],
        letI : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
        ∃ c_v : IdeleClassGroup (𝓞 H) H,
          let n_v : N := f (repHomAsLinear
            (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))
          ∀ x' : N,
            (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
              κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
            ∀ x : (localSplittingModule (F := F) (H := H) v (C.wFin v).1).V,
              let y : (globalSplittingModule F H).ρ.asModule :=
                (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v).hom x)
              f y = splittingToGroupRing F H y • (x' + n_v)) := by
  classical
  intro ι
  have hκ1 : κ 1 = 0 := by have h := hκ 1 1; rw [mul_one, map_one, ← MonoidAlgebra.one_def, one_smul] at h; exact left_eq_add.mp h
  have hκ_inv (σ : L ≃ₐ[F] L) : κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ σ⁻¹ = 0 := by rw [← hκ σ σ⁻¹, mul_inv_cancel, hκ1]
  let M_sub : Subgroup (L ≃ₐ[F] L) :=
    { carrier := { g | AlgEquiv.restrictNormalHom H g = 1 ∧ κ g = 0 }
      one_mem' := ⟨map_one _, hκ1⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨by rw [map_mul, ha.1, hb.1, mul_one], by rw [hκ, ha.1, ha.2, hb.2, ← MonoidAlgebra.one_def, one_smul, add_zero]⟩
      inv_mem' := fun {a} ha ↦ ⟨by rw [map_inv, ha.1, inv_one], by have h := hκ_inv a; rw [ha.1, ha.2, ← MonoidAlgebra.one_def, one_smul, zero_add] at h; exact h⟩ }
  have hM_norm : M_sub.Normal := ⟨fun τ hτ σ ↦ ⟨by simp [hτ.1], by
    rw [mul_assoc, hκ, hκ, hτ.1, ← MonoidAlgebra.one_def, one_smul, hτ.2, zero_add, ← hκ, mul_inv_cancel, hκ1]⟩⟩
  let E := IntermediateField.fixedField M_sub; have : IsGalois F E := IsGalois.of_fixedField_normal_subgroup M_sub
  have : NumberField E := .of_module_finite F E;   let hH_alg : H →+* E := { toFun := fun h ↦ ⟨algebraMap H L h, fun ⟨τ, hτ⟩ ↦ (AlgEquiv.restrictNormal_commutes τ H h).symm.trans (by rw [show τ.restrictNormal H = 1 from hτ.1]; rfl)⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _), map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let : Algebra H E := hH_alg.toAlgebra
  have : IsScalarTower F H E := IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply F H L x)
  have : IsScalarTower H E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let resE := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E
  have hsurjE : Function.Surjective resE := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) L
  have hresE_ker : resE.ker = M_sub := by rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  have hresH (g : L ≃ₐ[F] L) : AlgEquiv.restrictNormalHom H (resE g) = AlgEquiv.restrictNormalHom H g := by
    ext x; apply (algebraMap H L).injective
    change algebraMap H L ((resE g).restrictNormal H x) = algebraMap H L (g.restrictNormal H x)
    rw [AlgEquiv.restrictNormal_commutes g H x, IsScalarTower.algebraMap_apply H E L,
      AlgEquiv.restrictNormal_commutes (resE g) H x]
    change algebraMap E L ((g.restrictNormal E) (algebraMap H E x)) = _
    rw [AlgEquiv.restrictNormal_commutes g E, ← IsScalarTower.algebraMap_apply]
  let κ_E (σ : E ≃ₐ[F] E) : N := κ (Function.surjInv hsurjE σ)
  have hκ_E_res (g : L ≃ₐ[F] L) : κ_E (resE g) = κ g := by
    let g₀ := Function.surjInv hsurjE (resE g)
    have hmem : g₀⁻¹ * g ∈ M_sub := hresE_ker ▸ by simp [g₀, resE, MonoidHom.mem_ker, Function.surjInv_eq hsurjE]
    calc κ g₀ = κ g₀ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g₀) (1 : ℤ) • κ (g₀⁻¹ * g) := by rw [hmem.2, smul_zero, add_zero]
      _ = κ (g₀ * (g₀⁻¹ * g)) := (hκ g₀ _).symm
      _ = κ g := by rw [mul_inv_cancel_left]
  have hκ_E (σ τ : E ≃ₐ[F] E) : κ_E (σ * τ) = κ_E σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ_E τ := by
    obtain ⟨g, rfl⟩ := hsurjE σ; obtain ⟨h, rfl⟩ := hsurjE τ
    rw [← map_mul, hκ_E_res, hκ_E_res, hκ_E_res, hκ, hresH]
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift; let ιE : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιH' : H →ₐ[F] SeparableClosure F := ιE.comp (IsScalarTower.toAlgHom F H E)
  obtain ⟨γ₀, hγ₀⟩ := AlgHom.exists_comp_eq_of_normal ιH ιH'
  let cf := globalClassFormation F; let old := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)
  have htop_le : new.top ≤ old.top := by
    change new.top.toSubgroup ≤ old.top.toSubgroup
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal, fixingOpenNormalSubgroup_toSubgroup ιE, fixingOpenNormalSubgroup_toSubgroup ιH']
    exact IntermediateField.fixingSubgroup_antitone (by rintro _ ⟨h, rfl⟩; exact ⟨algebraMap H E h, rfl⟩)
  let T : LayerRefinement old new :=
    ⟨(NormalLayer.ground_ofOpenNormal _).trans (NormalLayer.ground_ofOpenNormal _).symm, htop_le⟩
  let eG : old.Gal ≃* GalG F H := layerGalEquiv ιH; let eE : new.Gal ≃* (E ≃ₐ[F] E) := layerGalEquiv ιE
  have hh2 (x : H) : ιH (γ₀ x) = ιH' x := congrFun (congrArg DFunLike.coe hγ₀) x
  have heG_gal (g : new.Gal) : eG (T.galHom g) = AlgEquiv.restrictNormalHom H (eE g) := by
    obtain ⟨s, rfl⟩ := Quot.exists_rep g
    have he1 : eE (Quot.mk _ s) = ιE.restrictNormalHom s.1 := layerGalEquiv_mk ιE s
    have he2 : eG (T.galHom (Quot.mk _ s)) = ιH.restrictNormalHom s.1 := by
      rw [show T.galHom (Quot.mk _ s) = QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.ge s) from T.galHom_mk s]
      exact layerGalEquiv_mk ιH _
    rw [he1, he2];     have hA : ιH'.restrictNormalHom s.1 = AlgEquiv.restrictNormalHom H (ιE.restrictNormalHom s.1) := by
      ext h; apply ιH'.injective; change ιH' ((ιH'.restrictNormalHom s.1) h) = ιH' _
      rw [AlgHom.restrictNormalHom_commutes];       change s.1 (ιE (algebraMap H E h)) = ιE (algebraMap H E ((ιE.restrictNormalHom s.1).restrictNormal H h))
      rw [AlgEquiv.restrictNormal_commutes, AlgHom.restrictNormalHom_commutes]
    have hc : γ₀ * ιH'.restrictNormalHom s.1 = ιH.restrictNormalHom s.1 * γ₀ := by
      ext h; apply ιH.injective
      change ιH (γ₀ ((ιH'.restrictNormalHom s.1) h)) = ιH ((ιH.restrictNormalHom s.1) (γ₀ h))
      rw [hh2, AlgHom.restrictNormalHom_commutes ιH' s.1 h, AlgHom.restrictNormalHom_commutes ιH s.1 (γ₀ h), hh2]
    rw [(inferInstance : IsAbelianGalois F H).is_comm.comm (ιH.restrictNormalHom s.1) γ₀, mul_right_inj] at hc
    rw [← hc, hA]
  let repN : Representation ℤ (GalG F H) N :=
    { toFun := fun g ↦ DistribSMul.toLinearMap ℤ N (MonoidAlgebra.single g (1 : ℤ))
      map_one' := LinearMap.ext fun n ↦ by simp [← MonoidAlgebra.one_def]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun n ↦ by
        change MonoidAlgebra.single (g₁ * g₂) (1 : ℤ) • n = MonoidAlgebra.single g₁ (1 : ℤ) • MonoidAlgebra.single g₂ (1 : ℤ) • n
        rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }
  let A_N : Rep ℤ (GalG F H) := Rep.of repN
  let eN_lin : A_N.ρ.asModule ≃ₗ[MonoidAlgebra ℤ (GalG F H)] N :=
    { toFun := fun x ↦ A_N.ρ.asModuleEquiv x, invFun := fun n ↦ A_N.ρ.asModuleEquiv.symm n,
      left_inv := A_N.ρ.asModuleEquiv.symm_apply_apply, right_inv := A_N.ρ.asModuleEquiv.apply_symm_apply,
      map_add' := fun _ _ ↦ map_add _ _ _,
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Representation.asModuleEquiv_map_smul]
        generalize A_N.ρ.asModuleEquiv x = y
        induction r using MonoidAlgebra.induction_linear with
        | zero => rw [map_zero, LinearMap.zero_apply, zero_smul]
        | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_smul]
        | single g c =>
          rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
          have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℤ) := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs, smul_assoc]; rfl }
  let eclsH : Rep.res eG.symm.toMonoidHom (old.rep (globalFormation F)) ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(globalLayerClassEquiv F H).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F H (eG.symm g)) x; rwa [MulEquiv.apply_symm_apply] at h⟩
  let actγ : ideleClassRep F H ⟶ ideleClassRep F H :=
    repCentralHom (ideleClassRep F H) γ₀⁻¹ (fun g ↦ (inferInstance : IsAbelianGalois F H).is_comm.comm γ₀⁻¹ g)
  let eclsH' : Rep.res eG.symm.toMonoidHom (old.rep (globalFormation F)) ⟶ ideleClassRep F H :=
    eclsH ≫ actγ
  have hfundH' : groupCohomology.map eG.symm.toMonoidHom eclsH' 2 (cf.fundamentalClass old) = globalFundamentalClass F H := by
    have h1 := cocycleGlobalFund_eq F H
    change groupCohomology.map eG.symm.toMonoidHom (eclsH ≫ actγ) 2 (cf.fundamentalClass old) = globalFundamentalClass F H
    rw [show groupCohomology.map eG.symm.toMonoidHom (eclsH ≫ actγ) 2 =
        groupCohomology.map eG.symm.toMonoidHom eclsH 2 ≫ groupCohomology.map (MonoidHom.id _) actγ 2 from by
      rw [← groupCohomology.map_comp]; exact groupCohomology.map_congr (by ext; rfl) (by ext x; rfl) 2]
    rw [ModuleCat.comp_apply]; erw [h1]; exact H2_map_repCentralHom (ideleClassRep F H) γ₀⁻¹ (fun g ↦ (inferInstance : IsAbelianGalois F H).is_comm.comm γ₀⁻¹ g) _
  have hρbij : Function.Bijective ((ideleClassRep F H).ρ γ₀⁻¹) :=
    Function.bijective_iff_has_inverse.2 ⟨(ideleClassRep F H).ρ γ₀,
      fun x ↦ by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl,
      fun x ↦ by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
  have heclsH'_bij : Function.Bijective eclsH'.hom := hρbij.comp (globalLayerClassEquiv F H).bijective
  obtain ⟨ψH, hψH_bij, hψH_inc, hψH_proj⟩ := cocycleSplittingEquivOfIso eG.symm eclsH' heclsH'_bij (cf.fundamentalClass old) (globalFundamentalClass F H) hfundH'
  let e_ψH : (tateSplittingModule cf old).V ≃+ (globalSplittingModule F H).V := AddEquiv.ofBijective ψH.hom hψH_bij
  obtain ⟨e_coinv, he₁, he₂, he₃, he₄⟩ := exists_coinflation_splittingEquiv_strong cf T
  let B_N : Rep ℤ new.Gal := Rep.res (eG.toMonoidHom.comp T.galHom) A_N
  let z_cocycle : groupCohomology.cocycles₁ B_N :=
    ⟨fun g ↦ κ_E (eE g), (groupCohomology.mem_cocycles₁_iff _).2 fun g₁ g₂ ↦ by
      change κ_E (eE (g₁ * g₂)) = MonoidAlgebra.single (eG (T.galHom g₁)) (1 : ℤ) • κ_E (eE g₂) + κ_E (eE g₁)
      rw [map_mul, hκ_E, heG_gal g₁, add_comm]⟩
  let f_I : Rep.augmentationIdeal ℤ new.Gal ⟶ B_N := (AddEquiv.ofBijective (homAugmentationIdealToCocycles₁ B_N) (homAugmentationIdealToCocycles₁_bijective B_N)).symm z_cocycle
  have hf_I_univ (g : new.Gal) : f_I.hom (univCocycleOne new.Gal g) = κ_E (eE g) :=
    congrArg (fun z : groupCohomology.cocycles₁ B_N ↦ z.1 g) ((AddEquiv.ofBijective _ (homAugmentationIdealToCocycles₁_bijective B_N)).apply_symm_apply z_cocycle)
  let f_coinv : AugIdealCoinvariants T →+ N :=
    QuotientAddGroup.lift (Representation.Coinvariants.ker (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
      f_I.hom.toAddMonoidHom fun x hx ↦ coinvariantsKer_augIdeal_le T.galHom.ker f_I.hom.toAddMonoidHom (fun n hn v ↦ by
        change f_I.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n v) = f_I.hom v
        rw [Rep.hom_comm_apply]; change MonoidAlgebra.single (eG (T.galHom n)) (1 : ℤ) • f_I.hom v = f_I.hom v
        rw [MonoidHom.mem_ker.1 hn, map_one, ← MonoidAlgebra.one_def, one_smul]) hx
  let f_add : (globalSplittingModule F H).V →+ N :=
    f_coinv.comp ((splittingCoinvProj cf T).comp (e_coinv.symm.toAddMonoidHom.comp e_ψH.symm.toAddMonoidHom))
  have hf_equiv (γ : GalG F H) (y : (globalSplittingModule F H).V) :
      f_add ((globalSplittingModule F H).ρ γ y) = MonoidAlgebra.single γ (1 : ℤ) • f_add y := by
    obtain ⟨g, hg⟩ := T.galHom_surjective (eG.symm γ); have hγ : eG (T.galHom g) = γ := by rw [hg, eG.apply_symm_apply]
    have h1 : e_ψH.symm ((globalSplittingModule F H).ρ γ y) = (tateSplittingModule cf old).ρ (T.galHom g) (e_ψH.symm y) :=
      e_ψH.injective (by simp only [e_ψH, AddEquiv.apply_symm_apply]; exact ((Rep.hom_comm_apply ψH (T.galHom g) _).trans (by simp [hg]; exact congrArg _ (e_ψH.apply_symm_apply y))).symm)
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective _ (e_coinv.symm (e_ψH.symm y))
    have h2 : e_coinv.symm ((tateSplittingModule cf old).ρ (T.galHom g) (e_ψH.symm y)) =
        Representation.Coinvariants.mk _ ((tateSplittingModule cf new).ρ g v) :=
      e_coinv.injective (by rw [e_coinv.apply_symm_apply, he₂, show e_coinv (Representation.Coinvariants.mk _ v) = e_ψH.symm y by rw [show Representation.Coinvariants.mk _ v = e_coinv.symm (e_ψH.symm y) from hv, e_coinv.apply_symm_apply]])
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm ((globalSplittingModule F H).ρ γ y)))) = _
    rw [h1, h2, splittingCoinvProj_mk, Rep.hom_comm_apply]
    change f_I.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ g ((tateSplittingProj cf new).hom v)) = _
    rw [Rep.hom_comm_apply]; change MonoidAlgebra.single (eG (T.galHom g)) (1 : ℤ) • f_I.hom ((tateSplittingProj cf new).hom v) = _
    rw [hγ]; congr 1; change _ = f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y))); rw [← show Representation.Coinvariants.mk _ v = e_coinv.symm (e_ψH.symm y) from hv, splittingCoinvProj_mk]; rfl
  let f_rep : globalSplittingModule F H ⟶ A_N := mkRepHomOfAddHom _ _ f_add hf_equiv
  let f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N := eN_lin.toLinearMap ∘ₗ repHomAsLinear f_rep
  have hf_apply (y : (globalSplittingModule F H).V) : f ((globalSplittingModule F H).ρ.asModuleEquiv.symm y) = f_add y := by
    change A_N.ρ.asModuleEquiv (repHomAsLinear f_rep ((globalSplittingModule F H).ρ.asModuleEquiv.symm y)) = f_add y
    rw [repHomAsLinear_apply, LinearEquiv.apply_symm_apply]; exact mkRepHomOfAddHom_apply _ A_N f_add hf_equiv y
  have hf_cond2 : ∀ σ : L ≃ₐ[F] L, ∃ y : (globalSplittingModule F H).ρ.asModule,
      f y = κ σ ∧ splittingToGroupRing F H y = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) - MonoidAlgebra.single (1 : GalG F H) (1 : ℤ) := fun σ ↦ by
    let g := eE.symm (resE σ)
    obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective _).1 (tateSplittingModule_shortExact cf new).epi_g (univCocycleOne new.Gal g)
    have hpz : (tateSplittingProj cf old).hom (e_coinv (Representation.Coinvariants.mk _ v)) = univCocycleOne old.Gal (T.galHom g) :=
      TauCeti.AugmentationIdeal.augmentationι_injective ℤ old.Gal (by
        rw [he₄, hv, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, map_sub, MonoidAlgebra.mapDomainLinearMap_single, MonoidAlgebra.mapDomainLinearMap_single, map_one, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub])
    have hglob_se : (ShortComplex.mk (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)) (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)).ShortExact := by
      simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
    obtain ⟨y₀, hy₀⟩ := (Rep.epi_iff_surjective _).1 hglob_se.epi_g (univCocycleOne (GalG F H) (AlgEquiv.restrictNormalHom H σ))
    have hdiff_p : (tateSplittingProj cf old).hom (e_coinv (Representation.Coinvariants.mk _ v) - e_ψH.symm y₀) = 0 := by
      rw [map_sub, hpz, sub_eq_zero]
      apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ old.Gal
      apply MonoidAlgebra.mapDomain_injective (R := ℤ) (f := (eG.symm.symm.toMonoidHom : old.Gal → GalG F H)) (fun a b h ↦ eG.injective h)
      have hpr : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom (ψH.hom (e_ψH.symm y₀)) =
          (augIdealMap (k := ℤ) eG.symm.symm.toMonoidHom).hom ((tateSplittingProj cf old).hom (e_ψH.symm y₀)) := hψH_proj _
      have hψy : ψH.hom (e_ψH.symm y₀) = y₀ := e_ψH.apply_symm_apply y₀
      rw [hψy, hy₀] at hpr; have h2 := congrArg (Rep.augmentationι ℤ (GalG F H)).hom hpr
      rw [augmentationι_augIdealMap] at h2
      rw [← h2, univCocycleOne, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub,
        TauCeti.AugmentationIdeal.ι_singleSub, mapDomain_single_sub_single]
      congr 2; change eG (T.galHom g) = _;       rw [heG_gal, show eE g = resE σ from eE.apply_symm_apply _, hresH]
    obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 (tateSplittingModule_shortExact cf old).exact _).1 hdiff_p
    let y_V : (globalSplittingModule F H).V := y₀ + (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (eclsH'.hom a)
    have hy_V : e_ψH.symm y_V = e_coinv (Representation.Coinvariants.mk _ v) := by
      rw [AddEquiv.symm_apply_eq]
      have h1 : e_ψH ((tateSplittingIncl cf old).hom a) = (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (eclsH'.hom a) := hψH_inc a
      have h2 : (tateSplittingIncl cf old).hom a = e_coinv (Representation.Coinvariants.mk _ v) - e_ψH.symm y₀ := ha
      rw [h2, map_sub, AddEquiv.apply_symm_apply] at h1
      show y₀ + _ = _; rw [← h1]; abel
    refine ⟨(globalSplittingModule F H).ρ.asModuleEquiv.symm y_V, ?_, ?_⟩
    · rw [hf_apply]; change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y_V))) = κ σ
      rw [hy_V, e_coinv.symm_apply_apply, splittingCoinvProj_mk]; change f_I.hom ((tateSplittingProj cf new).hom v) = κ σ
      rw [hv, hf_I_univ, show eE g = resE σ from eE.apply_symm_apply _, hκ_E_res]
    · change (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom y_V) = _
      have hpr : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom y_V = univCocycleOne (GalG F H) (AlgEquiv.restrictNormalHom H σ) := by
        dsimp only [y_V]; rw [map_add, ← ConcreteCategory.comp_apply, Rep.splittingModuleIncl_comp_splittingModuleProj]; simp [hy₀]
      rw [hpr, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub]
  refine ⟨f, le_antisymm ?_ ?_, hf_cond2, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩;     obtain ⟨y_V, rfl⟩ := (globalSplittingModule F H).ρ.asModuleEquiv.symm.surjective y
    rw [hf_apply]; obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective _ (e_coinv.symm (e_ψH.symm y_V))
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y_V))) ∈ _
    rw [← show Representation.Coinvariants.mk _ v = e_coinv.symm (e_ψH.symm y_V) from hv, splittingCoinvProj_mk]
    change f_I.hom ((tateSplittingProj cf new).hom v) ∈ _
    rw [augIdeal_eq_sum_univCocycleOne' ((tateSplittingProj cf new).hom v), Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [map_zsmul, hf_I_univ]; obtain ⟨σ, hσ⟩ := hsurjE (eE g)
    exact zsmul_mem (Submodule.subset_span (show κ_E (eE g) ∈ Set.range κ from ⟨σ, by rw [← hκ_E_res, hσ]⟩)) _
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; obtain ⟨y, hy, _⟩ := hf_cond2 σ; exact LinearMap.mem_range.2 ⟨y, hy⟩
  · intro c hc
    have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L; have : IsGalois H E := IsGalois.tower_top_of_isGalois F H E
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk'_surjective (commutator (L ≃ₐ[H] L))
      (Additive.toMul (globalArtinMap H L ι c))
    have hτ' : Additive.ofMul (Group.Abelianization.of τ) = globalArtinMap H L ι c :=
      congrArg Additive.ofMul hτ
    have hres1 : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 := by
      ext x; apply (algebraMap H L).injective
      exact (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F τ) H x).trans (τ.commutes x)
    have hτ0 : κ (AlgEquiv.restrictScalars F τ) = 0 := by
      have h1 := hc; rw [← hτ', hφ] at h1; exact h1
    have hmem : AlgEquiv.restrictScalars F τ ∈ M_sub := ⟨hres1, hτ0⟩
    have hfres : (IsScalarTower.toAlgHom H E L).restrictNormalHom τ = 1 := by
      ext z; change (IsScalarTower.toAlgHom H E L) (((IsScalarTower.toAlgHom H E L).restrictNormalHom τ) z) = (z : L)
      rw [AlgHom.restrictNormalHom_commutes]; exact z.2 ⟨_, hmem⟩
    have hc_E : globalArtinMap H E (ι.comp (IsScalarTower.toAlgHom H E L)) c = 0 := by
      rw [← globalArtinMap_comp H L (IsScalarTower.toAlgHom H E L) ι]
      change (MonoidHom.toAdditive (Group.Abelianization.map (IsScalarTower.toAlgHom H E L).restrictNormalHom))
        (globalArtinMap H L ι c) = 0
      rw [← hτ', MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of, hfres, map_one, ofMul_one]
    obtain ⟨d, hd⟩ := (globalArtinMap_eq_zero_iff H E _ c).1 hc_E
    let : Fintype T.galHom.ker := Fintype.ofFinite _
    have hNres (n : T.galHom.ker) : AlgEquiv.restrictNormalHom H (eE n.1) = 1 := by
      rw [← heG_gal, MonoidHom.mem_ker.1 n.2, map_one]
    let toGalEH (n : T.galHom.ker) : E ≃ₐ[H] E :=
      { (eE n.1 : E ≃ₐ[F] E) with
        commutes' := fun h ↦ by
          have h1 := AlgEquiv.restrictNormal_commutes (eE n.1) H h
          rw [show (eE n.1).restrictNormal H = 1 from hNres n] at h1
          exact h1.symm }
    have htoGal (n : T.galHom.ker) (z : E) : toGalEH n z = eE n.1 z := rfl
    have hbij : Function.Bijective toGalEH := by
      refine ⟨fun n m hnm ↦ Subtype.ext (eE.injective (AlgEquiv.ext fun z ↦ by
        rw [← htoGal, ← htoGal, hnm])), fun σ ↦ ?_⟩
      have hσ : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F σ) = 1 := by
        ext x; apply (algebraMap H E).injective
        exact (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F σ) H x).trans (σ.commutes x)
      refine ⟨⟨eE.symm (AlgEquiv.restrictScalars F σ), MonoidHom.mem_ker.2 (eG.injective ?_)⟩, ?_⟩
      · rw [heG_gal, MulEquiv.apply_symm_apply, hσ, map_one]
      · exact AlgEquiv.ext fun z ↦ by
          rw [htoGal]; change (eE (eE.symm (AlgEquiv.restrictScalars F σ))) z = σ z
          rw [MulEquiv.apply_symm_apply]; rfl
    have hρρ (x : (ideleClassRep F H).V) : (ideleClassRep F H).ρ γ₀⁻¹ ((ideleClassRep F H).ρ γ₀ x) = x := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    let a_old : (old.rep (globalFormation F)).V :=
      (globalLayerClassEquiv F H).symm ((ideleClassRep F H).ρ γ₀ (Additive.ofMul c))
    have ha_old : eclsH'.hom a_old = Additive.ofMul c := by
      change (ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a_old) = _
      rw [LinearEquiv.apply_symm_apply]; exact hρρ _
    let b : (new.rep (globalFormation F)).V := (globalLayerClassEquiv F E).symm (Additive.ofMul d)
    have hrep : (T.repHom (globalFormation F)).hom a_old =
        ∑ n : T.galHom.ker, (new.rep (globalFormation F)).ρ n.1 b := by
      apply (globalLayerClassEquiv F E).injective
      rw [cocycleBridge_layerClass_ext F H E γ₀ hγ₀ T a_old, map_sum, LinearEquiv.apply_symm_apply]
      erw [hρρ]; show Additive.ofMul (ideleClassExtension H E c) = _
      have hterm (n : T.galHom.ker) : globalLayerClassEquiv F E ((new.rep (globalFormation F)).ρ n.1 b) =
          Additive.ofMul (ideleClassEquiv (eE n.1).toRingEquiv d) := by
        have h1 := LinearMap.congr_fun (globalLayerClassEquiv_ρ F E n.1) b
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
        rw [h1]; change (ideleClassRep F E).ρ _ (globalLayerClassEquiv F E ((globalLayerClassEquiv F E).symm (Additive.ofMul d))) = _
        erw [LinearEquiv.apply_symm_apply]; exact coinf_ideleClassRep_ρ_apply _ _
      have key : ideleClassExtension H E c = ∏ n : T.galHom.ker, ideleClassEquiv (eE n.1).toRingEquiv d := by
        rw [← hd]; induction d using QuotientGroup.induction_on with | H x =>
        exact (ideleClassExtension_ideleClassNormMap (K := H) (L := E) x).trans
          (Fintype.prod_bijective toGalEH hbij
            (fun n ↦ ideleClassEquiv (eE n.1).toRingEquiv (x : IdeleClassGroup (𝓞 E) E)) _ (fun n ↦ by
              rw [ideleClassEquiv_mk]
              exact congrArg _ (Units.ext (adeleGaloisAction_apply H E (toGalEH n) x).symm))).symm
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, key]; exact ofMul_prod _ _
    let w : SplittingCoinvariants cf T := Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom b)
    have hw : ((splittingNormCoinvariantsToInvariants cf T) w).1 =
        (tateSplittingIncl cf new).hom ((T.repHom (globalFormation F)).hom a_old) := by
      have hval : ((splittingNormCoinvariantsToInvariants cf T) w).1 =
          (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.norm ((tateSplittingIncl cf new).hom b) := by
        simp only [w, splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]
        erw [QuotientAddGroup.lift_mk']; convert rfl
      rw [hval, hrep, map_sum, Representation.norm, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun n _ ↦ (Rep.hom_comm_apply (tateSplittingIncl cf new) n.1 b).symm
    have he_ψ : e_ψH.symm ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (Additive.ofMul c)) = (tateSplittingIncl cf old).hom a_old := by
      rw [AddEquiv.symm_apply_eq]; exact ((hψH_inc a_old).trans (congrArg _ ha_old)).symm
    have hy : repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
        ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c)) =
        (globalSplittingModule F H).ρ.asModuleEquiv.symm
          ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (Additive.ofMul c)) := by
      change (globalSplittingModule F H).ρ.asModuleEquiv.symm
          ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
            ((ideleClassRep F H).ρ.asModuleEquiv ((ideleClassRep F H).ρ.asModuleEquiv.symm _))) = _
      exact congrArg (fun t ↦ (globalSplittingModule F H).ρ.asModuleEquiv.symm
        ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom t))
        ((ideleClassRep F H).ρ.asModuleEquiv.apply_symm_apply _)
    rw [hy, hf_apply]; change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm _))) = 0
    rw [he_ψ, ← he₃ a_old w hw, AddEquiv.symm_apply_apply, splittingCoinvProj_mk]
    change f_coinv (Representation.Coinvariants.mk _ ((tateSplittingProj cf new).hom ((tateSplittingIncl cf new).hom b))) = 0
    rw [← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; exact map_zero _
  · have hf_b (v : (tateSplittingModule cf new).V) :
        f ((globalSplittingModule F H).ρ.asModuleEquiv.symm
          (ψH.hom (e_coinv (Representation.Coinvariants.mk _ v)))) =
        f_I.hom ((tateSplittingProj cf new).hom v) := by
      rw [hf_apply]
      change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm
        (e_ψH (e_coinv (Representation.Coinvariants.mk _ v)))))) = _
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, splittingCoinvProj_mk]; rfl
    have hΦ (g : L ≃ₐ[F] L) : f_I.hom (univCocycleOne _ (eE.symm (resE g))) = κ g :=
      (hf_I_univ _).trans (by rw [MulEquiv.apply_symm_apply, hκ_E_res])
    exact cocycleBridge_localCoboundary F H C N L κ hκ E T γ₀ hγ₀ ψH hψH_bij (fun a ↦ hψH_inc a)
      (fun x ↦ hψH_proj x) e_coinv he₁ he₂ he₃ he₄ (f_I.hom.toAddMonoidHom : _ →+ N) hΦ f hf_b

end CocycleBridgeSplit

end Lib.BrumerStark.DyadicRW
