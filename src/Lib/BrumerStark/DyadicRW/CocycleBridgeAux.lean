module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.ClassField.ClassFormationDuality.BarResolution
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.BrumerStark.DyadicRW.CoinflationAux

/-!
# Auxiliary lemmas for `CocycleBridge`

Representation-theoretic and idele-class helper lemmas used to construct the cocycle-dual
splitting map `f_κ : 𝔒_H → N` in `CocycleBridgeSplit`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section LayerClassExt

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
  [IsScalarTower F K H] [IsGalois F K] [IsGalois F H]

theorem cocycleBridge_layerClass_ext (γ₀ : K ≃ₐ[F] K)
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
  let : Algebra ιK.fieldRange ιH.fieldRange := (IntermediateField.inclusion hle).toAlgebra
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
  erw [coinf_ideleClassRep_ρ_apply]
  exact congrArg Additive.ofMul ((coinf_ideleClassEquiv_ideleClassExtension _ _ hcompat c'.toMul).trans
    (congrArg (ideleClassExtension K H) (DFunLike.congr_fun (ideleClassEquiv_trans
      (ιK.equivFieldRange.symm : ιK.fieldRange ≃+* K) (γ₀⁻¹).toRingEquiv) c'.toMul).symm))

end LayerClassExt

/-- The endomorphism `ρ(g₀)` of a representation, for central `g₀`. -/
def repCentralHom {G : Type} [Group G] (A : Rep ℤ G) (g₀ : G) (hg₀ : ∀ g, g₀ * g = g * g₀) : A ⟶ A :=
  Rep.ofHom ⟨A.ρ g₀, fun g ↦ LinearMap.ext fun a ↦ by
    change A.ρ g₀ (A.ρ g a) = A.ρ g (A.ρ g₀ a)
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hg₀ g, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_apply]⟩

theorem H2_map_repCentralHom {G : Type} [Group G] (A : Rep ℤ G) (g₀ : G) (hg₀ : ∀ g, g₀ * g = g * g₀) (u : groupCohomology A 2) :
    groupCohomology.map (MonoidHom.id G) (repCentralHom A g₀ hg₀) 2 u = u := by
  rw [← Rep.H2π_h2Representative A u, groupCohomology.H2π_comp_map_apply, groupCohomology.H2π_eq_iff]
  refine ⟨fun g ↦ Rep.h2Representative A u (g₀, g) - Rep.h2Representative A u (g, g₀), funext fun ⟨x, y⟩ ↦ ?_⟩
  have hc := (groupCohomology.mem_cocycles₂_iff (Rep.h2Representative A u)).mp (Rep.h2Representative A u).property
  have h1 := (eq_sub_iff_add_eq.mpr (hc g₀ x y).symm); have h2 := (eq_sub_iff_add_eq.mpr (hc x g₀ y).symm); have h3 := (eq_sub_iff_add_eq.mpr (hc x y g₀).symm)
  simp only [groupCohomology.d₁₂_hom_apply, map_sub]
  change A.ρ x (Rep.h2Representative A u (g₀, y)) - A.ρ x (Rep.h2Representative A u (y, g₀)) -
      (Rep.h2Representative A u (g₀, x * y) - Rep.h2Representative A u (x * y, g₀)) +
      (Rep.h2Representative A u (g₀, x) - Rep.h2Representative A u (x, g₀)) =
    A.ρ g₀ (Rep.h2Representative A u (x, y)) - Rep.h2Representative A u (x, y)
  rw [h1, h2, h3, hg₀ x, hg₀ y]; abel

theorem augmentationι_augIdealMap {G₁ G₂ : Type} [Group G₁] [Group G₂] (f : G₂ →* G₁)
    (x : Rep.augmentationIdeal ℤ G₂) :
    (Rep.augmentationι ℤ G₁).hom ((augIdealMap (k := ℤ) f).hom x) =
      MonoidAlgebra.mapDomain f ((Rep.augmentationι ℤ G₂).hom x) := by
  refine (ConcreteCategory.congr_hom (augIdealMap_comp_augmentationι (k := ℤ) f) x).trans ?_
  change (MonoidAlgebra.mapDomainAlgHom ℤ ℤ f) _ = _
  rw [MonoidAlgebra.mapDomainAlgHom_apply]; rfl

theorem augIdeal_eq_sum_univCocycleOne' {Γ : Type} [Group Γ] (x : (Rep.augmentationIdeal ℤ Γ).V) :
    x = ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g r => r • univCocycleOne Γ g := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ; rw [Finsupp.sum, map_sum]
  have h (g : Γ) (r : ℤ) : (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) = MonoidAlgebra.single g r - MonoidAlgebra.single 1 r := by have hsm := (Rep.augmentationι ℤ Γ).hom.toAddMonoidHom.map_zsmul r (univCocycleOne Γ g); change (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) = r • (Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g) at hsm; have h1 (a : Γ) : r • MonoidAlgebra.single a (1 : ℤ) = MonoidAlgebra.single a r := (by ext k; change (r • Finsupp.single a (1 : ℤ)) k = (Finsupp.single a r) k; simp); rw [hsm, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, zsmul_sub, h1 g, h1 1]
  have hc : ∑ g ∈ ((Rep.augmentationι ℤ Γ).hom x).coeff.support, MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) = 0 := by have hs (g : Γ) : MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) = ((Rep.augmentationι ℤ Γ).hom x).coeff g • MonoidAlgebra.single (1 : Γ) 1 := (by ext k; change (Finsupp.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) : Γ →₀ ℤ) k = (((Rep.augmentationι ℤ Γ).hom x).coeff g • Finsupp.single (1 : Γ) (1 : ℤ) : Γ →₀ ℤ) k; simp); simp_rw [hs, ← Finset.sum_smul]; have hsum := TauCeti.AugmentationIdeal.sum_coeff_augmentationι ℤ Γ x; rw [Finsupp.sum] at hsum; rw [hsum, zero_smul]
  simp_rw [h, Finset.sum_sub_distrib]; rw [hc, sub_zero]; exact (MonoidAlgebra.sum_coeff_single ((Rep.augmentationι ℤ Γ).hom x)).symm

theorem addHom_smul_inst {M N : Type} [AddCommGroup M] [AddCommGroup N] (m : Module ℤ M)
    (n : Module ℤ N) (f : M →+ N) (r : ℤ) (x : M) :
    f (@HSMul.hSMul ℤ M M (@instHSMul _ _ m.toDistribMulAction.toDistribSMul.toSMul) r x) =
      @HSMul.hSMul ℤ N N (@instHSMul _ _ n.toDistribMulAction.toDistribSMul.toSMul) r (f x) := by
  cases Subsingleton.elim m (AddCommGroup.toIntModule M)
  cases Subsingleton.elim n (AddCommGroup.toIntModule N)
  exact f.map_zsmul r x

/-- A `G`-equivariant additive map between integral representations, as a morphism of `Rep`. -/
def mkRepHomOfAddHom {G : Type} [Monoid G] (A B : Rep ℤ G) (f : A.V →+ B.V)
    (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) : A ⟶ B :=
  Rep.ofHom ⟨⟨⟨f, f.map_add⟩, fun r a ↦ addHom_smul_inst A.hV2 B.hV2 f r a⟩,
    fun g ↦ LinearMap.ext (hf g)⟩

theorem mkRepHomOfAddHom_apply {G : Type} [Monoid G] (A B : Rep ℤ G) (f : A.V →+ B.V)
    (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) (x : A.V) : (mkRepHomOfAddHom A B f hf).hom x = f x :=
  rfl

theorem mapDomain_single_sub_single {G G' : Type} [Group G] [Group G'] (f : G →* G') (g : G) :
    MonoidAlgebra.mapDomain f (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single (f g) 1 - MonoidAlgebra.single 1 1 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← MonoidAlgebra.single_neg, ← MonoidAlgebra.single_neg,
    MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]

/-- Splitting modules of isomorphic representations with matching classes are isomorphic. -/
def cocycleSplittingEquivOfIso {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {A : Rep ℤ G₁} {B : Rep ℤ G₂}
    (φ : Rep.res e.toMonoidHom B ⟶ A) (hφ : Function.Bijective φ.hom) (uB : groupCohomology B 2) (uA : groupCohomology A 2)
    (hu : groupCohomology.map e.toMonoidHom φ 2 uB = uA) :
    Σ' ψ : Rep.splittingModule B uB ⟶ Rep.res e.symm.toMonoidHom (Rep.splittingModule A uA),
      Function.Bijective ψ.hom ∧
      (∀ x : B.V, ψ.hom ((Rep.splittingModuleIncl B uB).hom x) = (Rep.splittingModuleIncl A uA).hom (φ.hom x)) ∧
      (∀ y : (Rep.splittingModule B uB).V, (Rep.splittingModuleProj A uA).hom (ψ.hom y) = (augIdealMap (k := ℤ) e.symm.toMonoidHom).hom ((Rep.splittingModuleProj B uB).hom y)) := by
  let φ' : B ⟶ Rep.res e.symm.toMonoidHom A := Rep.ofHom ⟨φ.hom.toLinearMap, fun g ↦ LinearMap.ext fun b ↦ by
    have h := Rep.hom_comm_apply φ (e.symm g) b; change φ.hom (B.ρ (e (e.symm g)) b) = A.ρ (e.symm g) (φ.hom b) at h; rwa [e.apply_symm_apply] at h⟩
  have hu' : groupCohomology.map (MonoidHom.id G₂) φ' 2 uB = groupCohomology.map e.symm.toMonoidHom (𝟙 (Rep.res e.symm.toMonoidHom A)) 2 uA := by
    rw [← hu, ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr (MonoidHom.ext fun g ↦ (e.apply_symm_apply g).symm) (by ext x; rfl) 2) uB
  let hex := exists_splittingModuleMap e.symm.toMonoidHom φ' uB uA hu'
  let ψ := hex.choose; have hinc := hex.choose_spec.1; have hproj := hex.choose_spec.2
  have hB_se : (ShortComplex.mk (Rep.splittingModuleIncl B uB) (Rep.splittingModuleProj B uB) (Rep.splittingModuleIncl_comp_splittingModuleProj B uB)).ShortExact := by simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact B uB
  have hA_se : (ShortComplex.mk (Rep.splittingModuleIncl A uA) (Rep.splittingModuleProj A uA) (Rep.splittingModuleIncl_comp_splittingModuleProj A uA)).ShortExact := by simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A uA
  have hinc_a (x : B.V) : ψ.hom ((Rep.splittingModuleIncl B uB).hom x) = (Rep.splittingModuleIncl A uA).hom (φ.hom x) := ConcreteCategory.congr_hom hinc x
  have hproj_a (y : (Rep.splittingModule B uB).V) : (Rep.splittingModuleProj A uA).hom (ψ.hom y) = (augIdealMap (k := ℤ) e.symm.toMonoidHom).hom ((Rep.splittingModuleProj B uB).hom y) := ConcreteCategory.congr_hom hproj y
  have haug_bij : Function.Bijective (augIdealMap (k := ℤ) e.symm.toMonoidHom).hom := by
    refine ⟨fun x y hxy ↦ TauCeti.AugmentationIdeal.augmentationι_injective ℤ G₂ ?_, fun z ↦ ?_⟩
    · have h := congrArg (Rep.augmentationι ℤ G₁).hom hxy
      rw [augmentationι_augIdealMap, augmentationι_augIdealMap] at h
      exact MonoidAlgebra.mapDomain_injective e.symm.injective h
    · refine ⟨(augIdealMap (k := ℤ) e.toMonoidHom).hom z, TauCeti.AugmentationIdeal.augmentationι_injective ℤ G₁ ?_⟩
      rw [augmentationι_augIdealMap, augmentationι_augIdealMap]
      generalize (Rep.augmentationι ℤ G₁).hom z = r
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb]
      | single g c => simp
  have hbij : Function.Bijective ψ.hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hp0 : (Rep.splittingModuleProj B uB).hom x = 0 := haug_bij.1 (by rw [← hproj_a, hx, map_zero, map_zero])
      obtain ⟨b, rfl⟩ := ((Rep.exact_iff_function_exact _).1 hB_se.exact x).1 hp0
      rw [hinc_a] at hx; rw [show b = 0 from hφ.1 (by rw [map_zero]; exact (Rep.mono_iff_injective _).1 hA_se.mono_f (hx.trans (map_zero _).symm)), map_zero]
    · obtain ⟨x₀, hx₀⟩ := (Rep.epi_iff_surjective _).1 hB_se.epi_g ((haug_bij.2 ((Rep.splittingModuleProj A uA).hom y)).choose)
      have hp0 : (Rep.splittingModuleProj A uA).hom (y - ψ.hom x₀) = 0 := by rw [map_sub, hproj_a, hx₀, (haug_bij.2 _).choose_spec, sub_self]
      obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 hA_se.exact _).1 hp0; obtain ⟨b, rfl⟩ := hφ.2 a
      exact ⟨x₀ + (Rep.splittingModuleIncl B uB).hom b, by rw [map_add, hinc_a]; exact (congrArg (fun t ↦ ψ.hom x₀ + t) ha).trans (add_sub_cancel _ _)⟩
  exact ⟨ψ, hbij, hinc_a, hproj_a⟩

/-- The global fundamental class is the class-formation fundamental class of the layer. -/
theorem cocycleGlobalFund_eq (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] :
    let ι : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
    let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K)
    let ecls : Rep.res (layerGalEquiv ι).symm.toMonoidHom (L.rep (globalFormation F)) ⟶ ideleClassRep F K :=
      Rep.ofHom ⟨(globalLayerClassEquiv F K).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
        have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F K ((layerGalEquiv ι).symm g)) x; rwa [MulEquiv.apply_symm_apply] at h⟩
    groupCohomology.map (layerGalEquiv ι).symm.toMonoidHom ecls 2 ((globalClassFormation F).fundamentalClass L) = globalFundamentalClass F K := by
  intro ι L ecls; let := fieldRangeNumberField ι
  rw [globalFundamentalClass, globalLayerCohomologyEquiv_apply]; erw [NormalLayer.ideleClassCohomologyEquiv_apply]
  rw [TauCeti.ClassFieldTheory.ideleClassCohomologyCongr_apply]
  simp only [groupCohomology.mapIso_inv, groupCohomology.mapIso_hom, ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  refine (ConcreteCategory.congr_hom (groupCohomology.map_congr ?_ (by ext x; rfl) 2) _).symm
  ext g; change (layerGalEquiv ι).symm (ι.equivFieldRange.autCongr.symm (ι.equivFieldRange.symm.autCongr.symm g)) = (layerGalEquiv ι).symm g
  congr 1; exact AlgEquiv.ext fun z ↦ by simp [AlgEquiv.autCongr_apply]

end Lib.BrumerStark.DyadicRW
