module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer

/-!
# Auxiliary lemmas for tateCoinflation of Tate splitting modules

* `tateCoinf_adeleEquiv_adeleExtension`, `tateCoinf_ideleClassEquiv_ideleClassExtension`: extension of
  adeles and idele classes is natural with respect to compatible field isomorphisms.
* `tateCoinf_H2_map_rho_central`, `tateCoinfSplittingEquivOfIso`, `tateCoinf_globalFund_eq`: transport of
  splitting modules along isomorphisms of coefficient modules, and the identification of the
  fundamental class of a global layer with `globalFundamentalClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti TauCeti.ClassFieldTheory

namespace Lib.BrumerStark.RitterWeiss

section Naturality

variable {K₁ L₁ K₂ L₂ : Type} [Field K₁] [NumberField K₁] [Field L₁] [NumberField L₁]
  [Field K₂] [NumberField K₂] [Field L₂] [NumberField L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]

/-- Extension of adeles commutes with transport along compatible field isomorphisms. -/
theorem tateCoinf_adeleEquiv_adeleExtension (σK : K₁ ≃+* K₂) (σL : L₁ ≃+* L₂)
    (h : ∀ x : K₁, σL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (σK x))
    (a : AdeleRing (𝓞 K₁) K₁) :
    adeleEquiv L₁ L₂ σL (NumberField.adeleExtension (𝓞 K₁) K₁ (𝓞 L₁) L₁ a) =
      NumberField.adeleExtension (𝓞 K₂) K₂ (𝓞 L₂) L₂ (adeleEquiv K₁ K₂ σK a) := by
  have h' (y : K₂) : σL (algebraMap K₁ L₁ (σK.symm y)) = algebraMap K₂ L₂ y := by
    rw [h, RingEquiv.apply_symm_apply]
  have hi := eq_infiniteAdeleExtension_of_continuous K₂ L₂
    (f := (infiniteAdeleEquiv L₁ L₂ σL).toRingHom.comp
      ((infiniteAdeleExtension K₁ L₁).comp (infiniteAdeleEquiv K₂ K₁ σK.symm).toRingHom))
    ((continuous_infiniteAdeleEquiv L₁ L₂ σL).comp ((continuous_infiniteAdeleExtension K₁ L₁).comp
      (continuous_infiniteAdeleEquiv K₂ K₁ σK.symm)))
    (fun y ↦ by simp [infiniteAdeleEquiv_algebraMap, infiniteAdeleExtension_algebraMap, h'])
  have hf := eq_finiteAdeleExtension_of_continuous (𝓞 K₂) K₂ (𝓞 L₂) L₂
    (f := (finiteAdeleEquiv L₁ L₂ σL).toRingHom.comp
      ((finiteAdeleExtension (𝓞 K₁) K₁ (𝓞 L₁) L₁).comp (finiteAdeleEquiv K₂ K₁ σK.symm).toRingHom))
    ((continuous_finiteAdeleEquiv L₁ L₂ σL).comp
      ((continuous_finiteAdeleExtension (𝓞 K₁) K₁ (𝓞 L₁) L₁).comp
        (continuous_finiteAdeleEquiv K₂ K₁ σK.symm)))
    (fun y ↦ by simp [finiteAdeleEquiv_algebraMap, finiteAdeleExtension_algebraMap, h'])
  apply Prod.ext
  · rw [adeleEquiv_fst, NumberField.adeleExtension_fst, NumberField.adeleExtension_fst,
      adeleEquiv_fst, ← hi]
    simp [← infiniteAdeleEquiv_symm]
  · rw [adeleEquiv_snd, NumberField.adeleExtension_snd, NumberField.adeleExtension_snd,
      adeleEquiv_snd, ← hf]
    simp [← finiteAdeleEquiv_symm]

/-- Extension of idele classes commutes with transport along compatible field isomorphisms. -/
theorem tateCoinf_ideleClassEquiv_ideleClassExtension (σK : K₁ ≃+* K₂) (σL : L₁ ≃+* L₂)
    (h : ∀ x : K₁, σL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (σK x))
    (c : IdeleClassGroup (𝓞 K₁) K₁) :
    ideleClassEquiv σL (ideleClassExtension K₁ L₁ c) =
      ideleClassExtension K₂ L₂ (ideleClassEquiv σK c) := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [ideleClassExtension_mk, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClassExtension_mk]
    refine congrArg _ (Units.ext ?_)
    rw [Units.coe_map, coe_ideleExtension, coe_ideleExtension, Units.coe_map]
    exact tateCoinf_adeleEquiv_adeleExtension σK σL h a

end Naturality

section Splitting

/-- On `H²`, the action of a central element is trivial. -/
theorem tateCoinf_H2_map_rho_central {G : Type} [Group G] (A : Rep ℤ G) (g₀ : G)
    (hg₀ : ∀ g, g₀ * g = g * g₀) (u : groupCohomology A 2) :
    groupCohomology.map (MonoidHom.id G) (Rep.ofHom ⟨A.ρ g₀, fun g ↦
      LinearMap.ext fun a ↦ by
        change (A.ρ g₀ * A.ρ g) a = (A.ρ g * A.ρ g₀) a
        rw [← map_mul, ← map_mul, hg₀ g]⟩) 2 u =
      u := by
  rw [← Rep.H2π_h2Representative A u, groupCohomology.H2π_comp_map_apply,
    groupCohomology.H2π_eq_iff]
  refine ⟨fun g ↦ Rep.h2Representative A u (g₀, g) - Rep.h2Representative A u (g, g₀),
    funext fun ⟨x, y⟩ ↦ ?_⟩
  have hc := (groupCohomology.mem_cocycles₂_iff (Rep.h2Representative A u)).mp
    (Rep.h2Representative A u).property
  have h1 := (eq_sub_iff_add_eq.mpr (hc g₀ x y).symm)
  have h2 := (eq_sub_iff_add_eq.mpr (hc x g₀ y).symm)
  have h3 := (eq_sub_iff_add_eq.mpr (hc x y g₀).symm)
  simp only [groupCohomology.d₁₂_hom_apply, map_sub]
  change A.ρ x (Rep.h2Representative A u (g₀, y)) - A.ρ x (Rep.h2Representative A u (y, g₀)) -
      (Rep.h2Representative A u (g₀, x * y) - Rep.h2Representative A u (x * y, g₀)) +
      (Rep.h2Representative A u (g₀, x) - Rep.h2Representative A u (x, g₀)) =
    A.ρ g₀ (Rep.h2Representative A u (x, y)) - Rep.h2Representative A u (x, y)
  rw [h1, h2, h3, hg₀ x, hg₀ y]; abel

/-- `augIdealMap f` followed by the inclusion into the group ring is `mapDomain f`. -/
theorem tateCoinf_augIdealMap_apply {G₁ G₂ : Type} [Group G₁] [Group G₂] (f : G₁ →* G₂)
    (x : Rep.augmentationIdeal ℤ G₁) :
    (Rep.augmentationι ℤ G₂).hom ((augIdealMap (k := ℤ) f).hom x) =
      MonoidAlgebra.mapDomain f ((Rep.augmentationι ℤ G₁).hom x) :=
  ConcreteCategory.congr_hom (augIdealMap_comp_augmentationι (k := ℤ) f) x

/-- An isomorphism of coefficient modules along a group isomorphism, compatible with the
classes, induces an isomorphism of splitting modules compatible with inclusions and
projections. -/
def tateCoinfSplittingEquivOfIso {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {A : Rep ℤ G₁}
    {B : Rep ℤ G₂} (φ : Rep.res e.toMonoidHom B ⟶ A) (hφ : Function.Bijective φ.hom)
    (uB : groupCohomology B 2) (uA : groupCohomology A 2)
    (hu : groupCohomology.map e.toMonoidHom φ 2 uB = uA) :
    Σ' ψ : Rep.splittingModule B uB ⟶ Rep.res e.symm.toMonoidHom (Rep.splittingModule A uA),
      Function.Bijective ψ.hom ∧
      (∀ x : B.V, ψ.hom ((Rep.splittingModuleIncl B uB).hom x) =
        (Rep.splittingModuleIncl A uA).hom (φ.hom x)) ∧
      (∀ y : (Rep.splittingModule B uB).V, (Rep.splittingModuleProj A uA).hom (ψ.hom y) =
        (augIdealMap (k := ℤ) e.symm.toMonoidHom).hom ((Rep.splittingModuleProj B uB).hom y)) := by
  let φ' : B ⟶ Rep.res e.symm.toMonoidHom A := Rep.ofHom ⟨φ.hom.toLinearMap, fun g ↦
    LinearMap.ext fun b ↦ by
      have h := Rep.hom_comm_apply φ (e.symm g) b
      change φ.hom (B.ρ (e (e.symm g)) b) = A.ρ (e.symm g) (φ.hom b) at h
      rwa [e.apply_symm_apply] at h⟩
  have hu' : groupCohomology.map (MonoidHom.id G₂) φ' 2 uB =
      groupCohomology.map e.symm.toMonoidHom (𝟙 (Rep.res e.symm.toMonoidHom A)) 2 uA := by
    rw [← hu, ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr
      (MonoidHom.ext fun g ↦ (e.apply_symm_apply g).symm) (by ext x; rfl) 2) uB
  let hex := exists_splittingModuleMap e.symm.toMonoidHom φ' uB uA hu'
  let ψ := hex.choose; have hinc := hex.choose_spec.1; have hproj := hex.choose_spec.2
  have hB_se : (ShortComplex.mk (Rep.splittingModuleIncl B uB) (Rep.splittingModuleProj B uB)
      (Rep.splittingModuleIncl_comp_splittingModuleProj B uB)).ShortExact := by
    simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact B uB
  have hA_se : (ShortComplex.mk (Rep.splittingModuleIncl A uA) (Rep.splittingModuleProj A uA)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A uA)).ShortExact := by
    simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A uA
  have hinc_a (x : B.V) : ψ.hom ((Rep.splittingModuleIncl B uB).hom x) =
      (Rep.splittingModuleIncl A uA).hom (φ.hom x) := ConcreteCategory.congr_hom hinc x
  have hproj_a (y : (Rep.splittingModule B uB).V) : (Rep.splittingModuleProj A uA).hom (ψ.hom y) =
      (augIdealMap (k := ℤ) e.symm.toMonoidHom).hom ((Rep.splittingModuleProj B uB).hom y) :=
    ConcreteCategory.congr_hom hproj y
  have haug_bij : Function.Bijective (augIdealMap (k := ℤ) e.symm.toMonoidHom).hom := by
    refine ⟨fun x y hxy ↦ TauCeti.AugmentationIdeal.augmentationι_injective ℤ G₂ ?_, fun z ↦ ?_⟩
    · have h := congrArg (Rep.augmentationι ℤ G₁).hom hxy
      rw [tateCoinf_augIdealMap_apply, tateCoinf_augIdealMap_apply] at h
      exact (MonoidAlgebra.mapDomain_injective e.symm.injective) h
    · refine ⟨(augIdealMap (k := ℤ) e.toMonoidHom).hom z,
        TauCeti.AugmentationIdeal.augmentationι_injective ℤ G₁ ?_⟩
      rw [tateCoinf_augIdealMap_apply, tateCoinf_augIdealMap_apply, MonoidAlgebra.mapDomain,
        MonoidAlgebra.mapDomain, ← Finsupp.mapDomain_comp]
      have hid : (⇑e.symm.toMonoidHom ∘ ⇑e.toMonoidHom) = id :=
        funext fun g ↦ e.symm_apply_apply g
      rw [hid, Finsupp.mapDomain_id]
  have hbij : Function.Bijective ψ.hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hp0 : (Rep.splittingModuleProj B uB).hom x = 0 :=
        haug_bij.1 (by rw [← hproj_a, hx, map_zero, map_zero])
      obtain ⟨b, rfl⟩ := ((Rep.exact_iff_function_exact _).1 hB_se.exact x).1 hp0
      rw [hinc_a] at hx
      rw [show b = 0 from hφ.1 (by
        rw [map_zero]; exact (Rep.mono_iff_injective _).1 hA_se.mono_f (hx.trans (map_zero _).symm)),
        map_zero]
    · obtain ⟨x₀, hx₀⟩ := (Rep.epi_iff_surjective _).1 hB_se.epi_g
        ((haug_bij.2 ((Rep.splittingModuleProj A uA).hom y)).choose)
      have hp0 : (Rep.splittingModuleProj A uA).hom (y - ψ.hom x₀) = 0 := by
        rw [map_sub, hproj_a, hx₀, (haug_bij.2 _).choose_spec, sub_self]
      obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 hA_se.exact _).1 hp0
      obtain ⟨b, rfl⟩ := hφ.2 a
      exact ⟨x₀ + (Rep.splittingModuleIncl B uB).hom b, by rw [map_add, hinc_a, ha, add_sub_cancel]⟩
  exact ⟨ψ, hbij, hinc_a, hproj_a⟩

/-- The layer identification `globalLayerClassEquiv` carries the fundamental class of the layer
of `K` to `globalFundamentalClass F K`. -/
theorem tateCoinf_globalFund_eq (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] :
    let ι : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
    let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F K)
    let ecls : Rep.res (layerGalEquiv ι).symm.toMonoidHom (L.rep (globalFormation F)) ⟶
        ideleClassRep F K :=
      Rep.ofHom ⟨(globalLayerClassEquiv F K).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
        have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F K ((layerGalEquiv ι).symm g)) x
        rwa [MulEquiv.apply_symm_apply] at h⟩
    groupCohomology.map (layerGalEquiv ι).symm.toMonoidHom ecls 2
      ((globalClassFormation F).fundamentalClass L) = globalFundamentalClass F K := by
  intro ι L ecls; let := fieldRangeNumberField ι
  rw [globalFundamentalClass, globalLayerCohomologyEquiv_apply]
  erw [NormalLayer.ideleClassCohomologyEquiv_apply]
  rw [TauCeti.ClassFieldTheory.ideleClassCohomologyCongr_apply]
  simp only [groupCohomology.mapIso_inv, groupCohomology.mapIso_hom, ← ModuleCat.comp_apply,
    ← groupCohomology.map_comp]
  refine (ConcreteCategory.congr_hom (groupCohomology.map_congr ?_ (by ext x; rfl) 2) _).symm
  ext g; change (layerGalEquiv ι).symm (ι.equivFieldRange.autCongr.symm
    (ι.equivFieldRange.symm.autCongr.symm g)) = (layerGalEquiv ι).symm g
  congr 1; exact AlgEquiv.ext fun z ↦ by simp [AlgEquiv.autCongr_apply]

/-- The Galois action on idele classes is transport along the underlying ring automorphism. -/
theorem tateCoinf_ideleClassRep_ρ_apply {F K : Type} [Field F] [Field K] [NumberField K]
    [Algebra F K] (σ : K ≃ₐ[F] K) (x : (ideleClassRep F K).V) :
    (ideleClassRep F K).ρ σ x = Additive.ofMul (ideleClassEquiv σ.toRingEquiv x.toMul) := by
  obtain ⟨c, rfl⟩ := Additive.ofMul.surjective x
  induction c using QuotientGroup.induction_on with
  | H a =>
    exact (ideleClassRep_ρ_mk (σ := σ) (a := a)).trans
      (congrArg Additive.ofMul (ideleClassEquiv_mk σ.toRingEquiv a).symm)

end Splitting

end Lib.BrumerStark.RitterWeiss
