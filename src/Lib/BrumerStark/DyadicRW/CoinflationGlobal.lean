module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Lib.ClassField.ClassFormationDuality.FiniteDescent
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Global coinflation for the Tate splitting module `𝔒`

For a tower `F ⊆ K ⊆ H` of abelian extensions, `coinf_exists_globalCoinflationEquiv` builds
`ℤ[Gal(K/F)] ⊗_{ℤ[Gal(H/F)]} 𝔒_H ≃ 𝔒_K` from `exists_coinflation_splittingEquiv_strong`,
compatibly with the idele-class norm, the projection to the group ring and the extension of
idele classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory NumberField IsDedekindDomain
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss Lib.ClassField.ClassFormationDuality
open scoped NumberField TensorProduct

namespace Lib.BrumerStark.DyadicRW

/-- Iterated `mapDomain` is `mapDomain` of the composite. -/
theorem coinf_mapDomain_mapDomain {A B C : Type} (f : A → B) (g : B → C)
    (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f z) = MonoidAlgebra.mapDomain (g ∘ f) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb,
      MonoidAlgebra.mapDomain_add]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

section Global

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
  [IsScalarTower F K H] [IsGalois F K] [IsGalois F H]

/-- **Level inclusion is extension of idele classes**: reading the inclusion of levels
`C^{Gal(Kˢ/K)} ⊆ C^{Gal(Kˢ/H)}` through the layer identifications of `K` (twisted by `γ₀⁻¹`,
which matches the two embeddings of `K`) and `H` gives `ideleClassExtension K H`. -/
theorem coinf_layerClass_ext (γ₀ : K ≃ₐ[F] K)
    (hγ₀ : (IsSepClosed.lift : K →ₐ[F] SeparableClosure F).comp (γ₀ : K →ₐ[F] K) =
      (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F K H))
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)))
    (a : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K)).rep (globalFormation F)).V) :
    globalLayerClassEquiv F H ((T.repHom (globalFormation F)).hom a) =
      Additive.ofMul (ideleClassExtension K H
        ((ideleClassRep F K).ρ γ₀⁻¹ (globalLayerClassEquiv F K a)).toMul) := by
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιK : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let _ := fieldRangeNumberField ιH
  let _ := fieldRangeNumberField ιK
  have hK := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιK
  have hH := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιH
  have hγ (k : K) : ιK (γ₀ k) = ιH (algebraMap K H k) := DFunLike.congr_fun hγ₀ k
  have hinv (k : K) : γ₀ (γ₀⁻¹ k) = k := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hle : ιK.fieldRange ≤ ιH.fieldRange := by
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K H (γ₀⁻¹ k), (hγ _).symm.trans (congrArg ιK (hinv k))⟩
  let _ : Algebra ιK.fieldRange ιH.fieldRange := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ιK.fieldRange ιH.fieldRange (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨c', hc'⟩ := (ideleClassLevelEquiv hK).surjective a
  subst hc'
  have hlev : (T.repHom (globalFormation F)).hom (ideleClassLevelEquiv hK c') =
      ideleClassLevelEquiv hH (Additive.ofMul
        (ideleClassExtension ιK.fieldRange ιH.fieldRange c'.toMul)) :=
    Subtype.ext ((T.repHom_hom_apply_coe _ _).trans
      (coe_ideleClassLevelEquiv_ideleClassExtension hK hH c'.toMul).symm)
  have hcompat (x : ιK.fieldRange) :
      (ιH.equivFieldRange.symm : ιH.fieldRange ≃+* H)
          (algebraMap ιK.fieldRange ιH.fieldRange x) =
        algebraMap K H (((ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K).trans
          (γ₀⁻¹).toRingEquiv) x) := by
    obtain ⟨k, rfl⟩ := ιK.equivFieldRange.surjective x
    change ιH.equivFieldRange.symm (algebraMap _ _ (ιK.equivFieldRange k)) =
      algebraMap K H (γ₀⁻¹ (ιK.equivFieldRange.symm (ιK.equivFieldRange k)))
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    change ιK k = ιH (algebraMap K H (γ₀⁻¹ k))
    rw [← hγ, hinv]
  rw [hlev]
  change Additive.ofMul (ideleClassEquiv (ιH.equivFieldRange.symm : ιH.fieldRange ≃+* H)
      ((ideleClassLevelEquiv hH).symm (ideleClassLevelEquiv hH _)).toMul) =
    Additive.ofMul (ideleClassExtension K H ((ideleClassRep F K).ρ γ₀⁻¹
      (Additive.ofMul (ideleClassEquiv (ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K)
        ((ideleClassLevelEquiv hK).symm (ideleClassLevelEquiv hK c')).toMul))).toMul)
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  erw [tateCoinf_ideleClassRep_ρ_apply]
  exact congrArg Additive.ofMul ((tateCoinf_ideleClassEquiv_ideleClassExtension _ _ hcompat c'.toMul).trans
    (congrArg (ideleClassExtension K H) (DFunLike.congr_fun (ideleClassEquiv_trans
      (ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K) (γ₀⁻¹).toRingEquiv) c'.toMul).symm))

end Global

section Abelian

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
  [IsScalarTower F K H] [IsAbelianGalois F K] [IsAbelianGalois F H]

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- An additive map commutes with an arbitrary `ℤ`-module scalar multiplication. -/
theorem coinf_addHom_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] (m : Module ℤ M)
    (f : M →+ N) (r : ℤ) (x : M) :
    f (@HSMul.hSMul ℤ M M (@instHSMul _ _ m.toSMul) r x) = r • f x := by
  cases Subsingleton.elim m (AddCommGroup.toIntModule M); exact f.map_zsmul r x

/-- The action of `single g 1` on `asModule` is the representation. -/
theorem coinf_asModuleEquiv_smul {G : Type} [Group G] (R : Rep ℤ G) (g : G) (m : R.ρ.asModule) :
    R.ρ.asModuleEquiv (MonoidAlgebra.single g (1 : ℤ) • m) = R.ρ g (R.ρ.asModuleEquiv m) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]

/-- The underlying semilinear coinflation map `𝔒_H → 𝔒_K` with its properties. -/
theorem coinf_exists_globalCoinflationMap :
    ∃ φ : (globalSplittingModule F H).ρ.asModule →+ (globalSplittingModule F K).ρ.asModule,
      (∀ (g : GalG F H) (m : (globalSplittingModule F H).ρ.asModule),
        φ (MonoidAlgebra.single g (1 : ℤ) • m) =
          MonoidAlgebra.single (AlgEquiv.restrictNormalHom K g) (1 : ℤ) • φ m) ∧
      Function.Surjective φ ∧
      (∀ m, φ m = 0 → m ∈ AddSubgroup.closure {z | ∃ n : GalG F H,
        AlgEquiv.restrictNormalHom K n = 1 ∧ ∃ x, z = MonoidAlgebra.single n (1 : ℤ) • x - x}) ∧
      (∀ y, splittingToGroupRing F K (φ y) = groupRingRestrict F H K (splittingToGroupRing F H y)) ∧
      (∀ (c_K : IdeleClassGroup (𝓞 K) K) (y : (globalSplittingModule F H).ρ.asModule),
        (∑ σ : H ≃ₐ[K] H, MonoidAlgebra.single (AlgEquiv.restrictScalars F σ) (1 : ℤ) • y) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm
              (Additive.ofMul (ideleClassExtension K H c_K))) →
        φ y = repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K))
            ((ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul c_K))) := by
  classical
  have hcomm (a b : K ≃ₐ[F] K) : a * b = b * a := Std.Commutative.comm a b
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιK : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιK' : K →ₐ[F] SeparableClosure F := ιH.comp (IsScalarTower.toAlgHom F K H)
  obtain ⟨γ₀, hγ₀⟩ := ιK.exists_comp_eq_of_normal ιK'
  let cf := globalClassFormation F
  let old := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K)
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  have htop_le : new.top ≤ old.top := by
    change new.top.toSubgroup ≤ old.top.toSubgroup
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal,
      fixingOpenNormalSubgroup_toSubgroup ιH, fixingOpenNormalSubgroup_toSubgroup ιK']
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    rintro _ ⟨k, rfl⟩
    exact hg _ ⟨algebraMap K H k, rfl⟩
  let T : LayerRefinement old new :=
    ⟨(NormalLayer.ground_ofOpenNormal _).trans (NormalLayer.ground_ofOpenNormal _).symm, htop_le⟩
  let eH : new.Gal ≃* (H ≃ₐ[F] H) := layerGalEquiv ιH
  let eK : old.Gal ≃* (K ≃ₐ[F] K) := layerGalEquiv ιK
  have heK_gal (g : new.Gal) : eK (T.galHom g) = AlgEquiv.restrictNormalHom K (eH g) := by
    induction g using QuotientGroup.induction_on with | H s =>
    have h1 : eK (T.galHom s) = layerGalEquiv ιK' (T.galHom s) := by
      rw [← hγ₀, layerGalEquiv_comp, hcomm γ₀⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rw [h1, T.galHom_mk, layerGalEquiv_mk]
    change ιK'.restrictNormalHom s.1 = AlgEquiv.restrictNormalHom K (layerGalEquiv ιH s)
    rw [layerGalEquiv_mk]
    ext k
    apply ιK'.injective
    change ιK' ((ιK'.restrictNormalHom s.1) k) =
      ιK' ((AlgEquiv.restrictNormalHom K (ιH.restrictNormalHom s.1)) k)
    rw [AlgHom.restrictNormalHom_commutes]
    change s.1 (ιH (algebraMap K H k)) = ιH (algebraMap K H _)
    rw [← AlgHom.restrictNormalHom_commutes]
    exact congrArg ιH (AlgEquiv.restrictNormal_commutes (ιH.restrictNormalHom s.1) K k).symm
  let eclsH : Rep.res eH.symm.toMonoidHom (new.rep (globalFormation F)) ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(globalLayerClassEquiv F H).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F H (eH.symm g)) x
      rwa [MulEquiv.apply_symm_apply] at h⟩
  have hfundH : groupCohomology.map eH.symm.toMonoidHom eclsH 2 (cf.fundamentalClass new) =
      globalFundamentalClass F H := tateCoinf_globalFund_eq F H
  let eclsK : Rep.res eK.symm.toMonoidHom (old.rep (globalFormation F)) ⟶ ideleClassRep F K :=
    Rep.ofHom ⟨(globalLayerClassEquiv F K).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F K (eK.symm g)) x
      rwa [MulEquiv.apply_symm_apply] at h⟩
  have hρρ (a b : K ≃ₐ[F] K) (x : (ideleClassRep F K).V) :
      (ideleClassRep F K).ρ a ((ideleClassRep F K).ρ b x) = (ideleClassRep F K).ρ (a * b) x := by
    rw [map_mul]; rfl
  let actγ : ideleClassRep F K ⟶ ideleClassRep F K := Rep.ofHom ⟨(ideleClassRep F K).ρ γ₀⁻¹,
    fun g ↦ LinearMap.ext fun x ↦ by
      change ((ideleClassRep F K).ρ γ₀⁻¹ * (ideleClassRep F K).ρ g) x =
        ((ideleClassRep F K).ρ g * (ideleClassRep F K).ρ γ₀⁻¹) x
      rw [← map_mul, ← map_mul, hcomm]⟩
  let eclsK' := eclsK ≫ actγ
  have hfundK : groupCohomology.map eK.symm.toMonoidHom eclsK' 2 (cf.fundamentalClass old) =
      globalFundamentalClass F K := by
    have hsplit : groupCohomology.map eK.symm.toMonoidHom eclsK' 2 =
        groupCohomology.map eK.symm.toMonoidHom eclsK 2 ≫
          groupCohomology.map (MonoidHom.id _) actγ 2 := by
      rw [← groupCohomology.map_comp]
      exact groupCohomology.map_congr (by ext; rfl) (by ext x; rfl) 2
    rw [hsplit, ModuleCat.comp_apply]
    erw [tateCoinf_globalFund_eq F K]
    exact tateCoinf_H2_map_rho_central (ideleClassRep F K) γ₀⁻¹ (fun g ↦ hcomm _ _) _
  have hbijH : Function.Bijective eclsH.hom := (globalLayerClassEquiv F H).bijective
  have hbijK : Function.Bijective eclsK'.hom := by
    have hρ : Function.Bijective ((ideleClassRep F K).ρ γ₀⁻¹) :=
      ⟨fun x y h ↦ by
        have h' := congrArg ((ideleClassRep F K).ρ γ₀) h
        rwa [hρρ, hρρ, mul_inv_cancel, map_one] at h',
        fun y ↦ ⟨(ideleClassRep F K).ρ γ₀ y, by rw [hρρ, inv_mul_cancel, map_one]; rfl⟩⟩
    exact hρ.comp (globalLayerClassEquiv F K).bijective
  obtain ⟨ψH, hψH_bij, hψH_inc, hψH_proj⟩ := tateCoinfSplittingEquivOfIso eH.symm eclsH hbijH
    (cf.fundamentalClass new) (globalFundamentalClass F H) hfundH
  obtain ⟨ψK, hψK_bij, hψK_inc, hψK_proj⟩ := tateCoinfSplittingEquivOfIso eK.symm eclsK' hbijK
    (cf.fundamentalClass old) (globalFundamentalClass F K) hfundK
  obtain ⟨e_coinv, -, he₂, he₃, he₄⟩ := exists_coinflation_splittingEquiv_strong cf T
  let ψHe := AddEquiv.ofBijective ψH.hom hψH_bij
  let asH := (globalSplittingModule F H).ρ.asModuleEquiv
  let asK := (globalSplittingModule F K).ρ.asModuleEquiv
  let mkN := Representation.Coinvariants.mk
    (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ
  let φ : (globalSplittingModule F H).ρ.asModule →+ (globalSplittingModule F K).ρ.asModule :=
    { toFun := fun y ↦ asK.symm (ψK.hom (e_coinv (mkN (ψHe.symm (asH y)))))
      map_zero' := by rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
      map_add' := fun a b ↦ by rw [map_add, map_add, map_add, map_add, map_add, map_add] }
  have hφ_def (y : (globalSplittingModule F H).ρ.asModule) :
      φ y = asK.symm (ψK.hom (e_coinv (mkN (ψHe.symm (asH y))))) := rfl
  have hψH_comm (h : new.Gal) (v : (tateSplittingModule cf new).V) :
      ψH.hom ((tateSplittingModule cf new).ρ h v) =
        (globalSplittingModule F H).ρ (eH h) (ψH.hom v) := Rep.hom_comm_apply ψH h v
  have hψK_comm (h : old.Gal) (v : (tateSplittingModule cf old).V) :
      ψK.hom ((tateSplittingModule cf old).ρ h v) =
        (globalSplittingModule F K).ρ (eK h) (ψK.hom v) := Rep.hom_comm_apply ψK h v
  have hψHi (g : GalG F H) (x : (globalSplittingModule F H).V) :
      ψHe.symm ((globalSplittingModule F H).ρ g x) =
        (tateSplittingModule cf new).ρ (eH.symm g) (ψHe.symm x) := by
    apply ψHe.injective
    rw [AddEquiv.apply_symm_apply]
    change _ = ψH.hom _
    rw [hψH_comm, MulEquiv.apply_symm_apply]
    exact congrArg _ (ψHe.apply_symm_apply x).symm
  have hφ (g : GalG F H) (m : (globalSplittingModule F H).ρ.asModule) :
      φ (MonoidAlgebra.single g (1 : ℤ) • m) =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom K g) (1 : ℤ) • φ m := by
    apply asK.injective
    rw [coinf_asModuleEquiv_smul, hφ_def, hφ_def, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, coinf_asModuleEquiv_smul, hψHi, he₂, hψK_comm, heK_gal,
      MulEquiv.apply_symm_apply]
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨w, hw⟩ := hψK_bij.2 (asK z)
    obtain ⟨c, rfl⟩ := e_coinv.surjective w
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
    refine ⟨asH.symm (ψHe v), ?_⟩
    rw [hφ_def, LinearEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
    exact asK.injective (by rw [LinearEquiv.apply_symm_apply]; exact hw)
  have hker (m : (globalSplittingModule F H).ρ.asModule) (hm : φ m = 0) :
      m ∈ AddSubgroup.closure {z | ∃ n : GalG F H, AlgEquiv.restrictNormalHom K n = 1 ∧
        ∃ x, z = MonoidAlgebra.single n (1 : ℤ) • x - x} := by
    have h1 : mkN (ψHe.symm (asH m)) = 0 := e_coinv.injective (by
      rw [map_zero]; refine hψK_bij.1 ?_; rw [map_zero]
      exact asK.symm.injective (hm.trans (map_zero asK.symm).symm))
    have h2 := (Representation.Coinvariants.mk_eq_zero _).1 h1
    have hm' : m = asH.symm (ψHe (ψHe.symm (asH m))) := by simp
    rw [hm']
    refine Submodule.span_induction
      (p := fun x _ ↦ asH.symm (ψHe x) ∈ AddSubgroup.closure _) ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨⟨n, x⟩, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨eH n.1, ?_, asH.symm (ψHe x), ?_⟩
      · rw [← heK_gal, MonoidHom.mem_ker.1 n.2, map_one]
      · apply asH.injective
        rw [map_sub ψHe, LinearEquiv.apply_symm_apply, map_sub asH, coinf_asModuleEquiv_smul,
          LinearEquiv.apply_symm_apply]
        change ψH.hom ((tateSplittingModule cf new).ρ n.1 x) - ψH.hom x = _
        rw [hψH_comm]; rfl
    · simp
    · intro a b _ _ ha hb; rw [map_add, map_add]; exact add_mem ha hb
    · intro r a _ ha
      convert AddSubgroup.zsmul_mem _ ha r using 1
      exact coinf_addHom_smul _ ((asH.symm.toAddMonoidHom).comp ψHe.toAddMonoidHom) r a
  refine ⟨φ, hφ, hsurj, hker, ?_, ?_⟩
  · intro y
    set v := ψHe.symm (asH y) with hv
    have hy : asH y = ψH.hom v := (ψHe.apply_symm_apply _).symm
    change leftRegularAsModuleEquiv _ (repHomAsLinear (Rep.splittingModuleProj (ideleClassRep F K)
        (globalFundamentalClass F K) ≫ Rep.augmentationι ℤ _) (φ y)) =
      groupRingRestrict F H K (leftRegularAsModuleEquiv _ (repHomAsLinear
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) ≫
          Rep.augmentationι ℤ _) y))
    rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, leftRegularAsModuleEquiv_apply,
      repHomAsLinear_apply, hφ_def, LinearEquiv.apply_symm_apply]
    change (Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom (ψK.hom _)) =
      groupRingRestrict F H K ((Rep.augmentationι ℤ _).hom
        ((Rep.splittingModuleProj _ _).hom (asH y)))
    rw [hy, hψK_proj, hψH_proj, tateCoinf_augIdealMap_apply, tateCoinf_augIdealMap_apply]
    erw [he₄]
    have hmdl (z : MonoidAlgebra ℤ new.Gal) :
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom z = MonoidAlgebra.mapDomain T.galHom z := rfl
    simp only [groupRingRestrict, MonoidAlgebra.mapDomainRingHom_apply, hmdl]
    rw [coinf_mapDomain_mapDomain, coinf_mapDomain_mapDomain]
    congr 1
    · funext g
      exact heK_gal g
    · erw [ψHe.symm_apply_apply]; rfl
  · intro c_K y hy
    obtain ⟨a, ha⟩ := hbijK.2 (Additive.ofMul c_K)
    set v := ψHe.symm (asH y) with hv
    have hψv : ψH.hom v = asH y := ψHe.apply_symm_apply _
    have hres1 (σ : H ≃ₐ[K] H) :
        AlgEquiv.restrictNormalHom K (AlgEquiv.restrictScalars F σ) = 1 := by
      ext k; apply (algebraMap K H).injective
      rw [AlgEquiv.one_apply, ← σ.commutes k]
      exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F σ) K k
    let i : (H ≃ₐ[K] H) → T.galHom.ker := fun σ ↦ ⟨eH.symm (AlgEquiv.restrictScalars F σ), by
      rw [MonoidHom.mem_ker]; apply eK.injective
      rw [heK_gal, MulEquiv.apply_symm_apply, hres1, map_one]⟩
    have hi : Function.Bijective i := by
      refine ⟨fun σ τ h ↦ AlgEquiv.restrictScalars_injective F
        (eH.symm.injective (congrArg Subtype.val h)), fun n ↦ ?_⟩
      have hn : AlgEquiv.restrictNormalHom K (eH n.1) = 1 := by
        rw [← heK_gal, MonoidHom.mem_ker.1 n.2, map_one]
      have hfix (k : K) : eH n.1 (algebraMap K H k) = algebraMap K H k := by
        rw [← AlgEquiv.restrictNormal_commutes]
        exact congrArg (algebraMap K H) (DFunLike.congr_fun hn k)
      refine ⟨AlgEquiv.ofRingEquiv (f := (eH n.1).toRingEquiv) hfix, Subtype.ext ?_⟩
      change eH.symm _ = n.1
      rw [MulEquiv.symm_apply_eq]; ext x; rfl
    have hval : (splittingNormCoinvariantsToInvariants cf T (mkN v)).1 =
        ∑ n : T.galHom.ker, (tateSplittingModule cf new).ρ n.1 v := by
      simp only [splittingNormCoinvariantsToInvariants, mkN, Representation.Coinvariants.mk]
      erw [QuotientAddGroup.lift_mk']
      simp only [Representation.norm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [LinearMap.sum_apply]
      convert rfl
      rfl
    have hnorm : (splittingNormCoinvariantsToInvariants cf T (mkN v)).1 =
        (tateSplittingIncl cf new).hom ((T.repHom (globalFormation F)).hom a) := by
      rw [hval]
      apply ψHe.injective
      rw [map_sum]
      change ∑ n : T.galHom.ker, ψH.hom ((tateSplittingModule cf new).ρ n.1 v) =
        ψH.hom ((Rep.splittingModuleIncl _ _).hom _)
      rw [hψH_inc]
      simp_rw [hψH_comm, hψv]
      have hy' := congrArg asH hy
      rw [map_sum, repHomAsLinear_apply] at hy'
      erw [LinearEquiv.apply_symm_apply] at hy'
      simp only [asH, coinf_asModuleEquiv_smul] at hy'
      rw [← Fintype.sum_bijective i hi
        (fun σ ↦ (globalSplittingModule F H).ρ (AlgEquiv.restrictScalars F σ) (asH y))
        (fun n ↦ (globalSplittingModule F H).ρ (eH n.1) (asH y))
        (fun σ ↦ by
          change _ = (globalSplittingModule F H).ρ (eH (eH.symm _)) _
          rw [MulEquiv.apply_symm_apply])]
      refine hy'.trans ?_
      congr 1
      change _ = globalLayerClassEquiv F H ((T.repHom (globalFormation F)).hom a)
      rw [coinf_layerClass_ext F K H γ₀ hγ₀ T a]
      change _ = Additive.ofMul (ideleClassExtension K H (eclsK'.hom a).toMul)
      rw [ha]; rfl
    apply asK.injective
    rw [hφ_def, LinearEquiv.apply_symm_apply, he₃ a (mkN v) hnorm, repHomAsLinear_apply]
    erw [LinearEquiv.apply_symm_apply]
    change ψK.hom ((Rep.splittingModuleIncl _ _).hom a) = _
    rw [hψK_inc, ha]

end Abelian

end Lib.BrumerStark.DyadicRW
