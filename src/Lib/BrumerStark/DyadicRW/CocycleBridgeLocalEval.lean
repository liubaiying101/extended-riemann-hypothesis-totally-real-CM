module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.ClassField.ClassFormationDuality.BarResolution
import Lib.BrumerStark.DyadicRW.CocycleBridgeAux
import Lib.BrumerStark.DyadicRW.CocycleBridgeLocalCoinf
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Evaluating the cocycle-dual splitting map on descended local splitting maps

`cocycleBridge_eval_descent`: if `Coinf : 𝔒_E → 𝔒_H` satisfies `f_κ ∘ Coinf = Φ ∘ proj` and is
compatible with the projections, and `ψL : V_{w'} → 𝔒_E` is a local-to-global splitting map at a
prime `w'` of `E` below `Q`, then `f_κ(Coinf(ψL x)) = ι(proj(Coinf(ψL x))) • x'` whenever `κ` is
the coboundary of `x'` on the decomposition group `D_Q`. The input is the surjectivity of
`D_Q → D_{w'}` (`Ideal.map_stabilizer_of_surjective`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section Eval

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [IsGalois F H]
  (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
  [IsGalois F L] (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [Algebra E L]
  [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]

omit [NumberField F] [NumberField H] [NumberField L] [NumberField E] [IsGalois F L] in
/-- Restricting to `H` through `E` is restricting to `H`. -/
theorem cocycleBridge_restrictNormal_restrictNormal (g : L ≃ₐ[F] L) :
    AlgEquiv.restrictNormalHom H (AlgEquiv.restrictNormalHom E g) = AlgEquiv.restrictNormalHom H g := by
  ext x; apply (algebraMap H L).injective
  change algebraMap H L (((AlgEquiv.restrictNormalHom E) g).restrictNormal H x) =
    algebraMap H L (g.restrictNormal H x)
  rw [AlgEquiv.restrictNormal_commutes g H x, IsScalarTower.algebraMap_apply H E L,
    AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictNormalHom E g) H x]
  change algebraMap E L ((g.restrictNormal E) (algebraMap H E x)) = _
  rw [AlgEquiv.restrictNormal_commutes g E, ← IsScalarTower.algebraMap_apply]

omit [NumberField F] in
/-- **Lifting decomposition elements**: every element of the decomposition group of `w'` in
`Gal(E/F)` is the restriction of an element of the decomposition group of `Q` in `Gal(L/F)`. -/
theorem cocycleBridge_exists_decomp_lift (w' : Ideal (𝓞 E)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver w'] (d : E ≃ₐ[F] E) (hd : d ∈ MulAction.stabilizer (E ≃ₐ[F] E) w') :
    ∃ g : L ≃ₐ[F] L, AlgEquiv.restrictNormalHom E g = d ∧ IsInDecompGroup g Q := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) L d
  have hQ_over : (g₀ • Q).LiesOver w' := by
    refine ⟨Ideal.ext fun x ↦ ?_⟩
    rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← NumberField.algebraMap_restrictNormal_smul g₀⁻¹,
      show g₀⁻¹.restrictNormal E = AlgEquiv.restrictNormalHom E g₀⁻¹ from rfl,
      map_inv, hg₀,
      ← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.LiesOver.over (P := Q) (p := w'),
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact Ideal.ext_iff.mp (MulAction.mem_stabilizer_iff.mp hd).symm x
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w' (g₀ • Q) Q (L ≃ₐ[E] L)
  refine ⟨AlgEquiv.restrictScalars F τ * g₀, ?_, ?_⟩
  · rw [map_mul, hg₀]
    have hτ1 : AlgEquiv.restrictNormalHom E (AlgEquiv.restrictScalars F τ) = 1 := by
      ext y; apply (algebraMap E L).injective
      rw [AlgEquiv.one_apply, ← τ.commutes y]
      exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F τ) E y
    rw [hτ1, one_mul]
  · have hEq : (AlgEquiv.restrictScalars F τ * g₀) • Q = Q := by
      rw [mul_smul, AlgEquiv.restrictScalars_smul_ideal, hτ]
    rw [Ideal.pointwise_smul_def] at hEq
    refine Eq.trans ?_ hEq
    congr 1

/-- Additive maps out of `I_Γ` agreeing on the universal cocycle `g ↦ [g] - [1]` are equal. -/
theorem cocycleBridge_augIdeal_addHom_ext {Γ M : Type} [Group Γ] [AddCommGroup M]
    (A B : (Rep.augmentationIdeal ℤ Γ).V →+ M) (h : ∀ g, A (univCocycleOne Γ g) = B (univCocycleOne Γ g)) :
    A = B := by
  ext u
  rw [augIdeal_eq_sum_univCocycleOne' u, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_zsmul, map_zsmul, h]

/-- **Evaluation of `f_κ` on a descended local splitting map.** -/
theorem cocycleBridge_eval_descent
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (κ : (L ≃ₐ[F] L) → N)
    (Φ : (Rep.augmentationIdeal ℤ (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal).V →+ N)
    (hΦ : ∀ g : L ≃ₐ[F] L, Φ (univCocycleOne _
      ((layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm
        (AlgEquiv.restrictNormalHom E g))) = κ g)
    (f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N)
    (Coinf : (globalSplittingModule F E).V →+ (globalSplittingModule F H).V)
    (hC_proj : ∀ y, (Rep.augmentationι ℤ (GalG F H)).hom
        ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom (Coinf y)) =
      MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom H) ((Rep.augmentationι ℤ (GalG F E)).hom
        ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom y)))
    (hCf : ∀ y, f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf y)) =
      Φ ((augIdealMap (k := ℤ)
        (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm.toMonoidHom).hom
        ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom y)))
    (v : HeightOneSpectrum (𝓞 F)) (w' : HeightOneSpectrum (𝓞 E)) [w'.asIdeal.LiesOver v.asIdeal]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w'.asIdeal]
    (ψL : Rep.res (HeightOneSpectrum.decompositionHom v w')
        (localSplittingModule (F := F) (H := E) v w') ⟶
      Rep.res (MulAction.stabilizer (GalG F E) w'.asIdeal).subtype (globalSplittingModule F E))
    (hpL : ψL ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F E) w'.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w')).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w')
          ⟨HeightOneSpectrum.decompositionHom_injective v w',
            HeightOneSpectrum.decompositionHom_surjective v w'⟩
          (MulAction.stabilizer (GalG F E) w'.asIdeal).subtype)
    (x' : N) (hx' : ∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x')
    (x : (localSplittingModule (F := F) (H := E) v w').V) :
    f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf (ψL.hom x))) =
      splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf (ψL.hom x))) •
        x' := by
  classical
  let D := MulAction.stabilizer (GalG F E) w'.asIdeal
  let f₀ := HeightOneSpectrum.decompositionHom v w'
  have hf₀ : Function.Bijective f₀ := ⟨HeightOneSpectrum.decompositionHom_injective v w',
    HeightOneSpectrum.decompositionHom_surjective v w'⟩
  let e₀ := MulEquiv.ofBijective f₀ hf₀
  let G_loc := w'.adicCompletion E ≃ₐ[v.adicCompletion F] w'.adicCompletion E
  let eE := layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)
  have hz : (Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom (ψL.hom x) =
      (resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom ((Rep.splittingModuleProj _ _).hom x) :=
    ConcreteCategory.congr_hom hpL x
  have hkey (d : D) : Φ ((augIdealMap (k := ℤ) eE.symm.toMonoidHom).hom (univCocycleOne _ d.1)) =
      (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H d.1) (1 : ℤ) - MonoidAlgebra.single 1 1) • x' := by
    obtain ⟨g, hg, hgQ⟩ := cocycleBridge_exists_decomp_lift F L E w'.asIdeal Q d.1 d.2
    rw [univCocycleOne, augIdealMap_singleSub, ← hg]
    change Φ (univCocycleOne _ (eE.symm (AlgEquiv.restrictNormalHom E g))) = _
    rw [hΦ, hx' g hgQ, cocycleBridge_restrictNormal_restrictNormal F H L E g, sub_smul,
      ← MonoidAlgebra.one_def, one_smul]
  have hR (γ : G_loc) : (resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom (univCocycleOne G_loc γ) =
      univCocycleOne _ (e₀.symm γ).1 := by
    change (augIdealMap (k := ℤ) (D.subtype.comp e₀.symm.toMonoidHom)).hom
      (TauCeti.AugmentationIdeal.singleSub ℤ G_loc 1 γ) = _
    rw [augIdealMap_singleSub]; rfl
  have hs : splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf (ψL.hom x))) =
      MonoidAlgebra.mapDomainLinearMap ℤ ℤ (AlgEquiv.restrictNormalHom H) ((Rep.augmentationι ℤ (GalG F E)).hom
        ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom (ψL.hom x))) := by
    change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear (Rep.splittingModuleProj (ideleClassRep F H)
      (globalFundamentalClass F H) ≫ Rep.augmentationι ℤ (GalG F H))
        ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf (ψL.hom x)))) = _
    rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply,
      cocycleBridge_mapDomainLinearMap_eq]
    exact hC_proj _
  rw [hCf, hs, hz]
  let A : (Rep.augmentationIdeal ℤ G_loc).V →+ N :=
    Φ.comp ((augIdealMap (k := ℤ) eE.symm.toMonoidHom).hom.toAddMonoidHom.comp
      (resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom.toAddMonoidHom)
  let B : (Rep.augmentationIdeal ℤ G_loc).V →+ N :=
    (LinearMap.toSpanSingleton (MonoidAlgebra ℤ (GalG F H)) N x').toAddMonoidHom.comp
      ((MonoidAlgebra.mapDomainLinearMap ℤ ℤ (AlgEquiv.restrictNormalHom H)).toAddMonoidHom.comp
        ((Rep.augmentationι ℤ (GalG F E)).hom.toAddMonoidHom.comp
          (resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom.toAddMonoidHom))
  have hAB : A = B := cocycleBridge_augIdeal_addHom_ext A B fun γ ↦ by
    change Φ ((augIdealMap (k := ℤ) eE.symm.toMonoidHom).hom
        ((resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom (univCocycleOne G_loc γ))) =
      (MonoidAlgebra.mapDomainLinearMap ℤ ℤ (AlgEquiv.restrictNormalHom H))
        ((Rep.augmentationι ℤ (GalG F E)).hom
          ((resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom (univCocycleOne G_loc γ))) • x'
    rw [hR, hkey (e₀.symm γ), univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, map_sub,
      MonoidAlgebra.mapDomainLinearMap_single, MonoidAlgebra.mapDomainLinearMap_single, map_one]
  exact DFunLike.congr_fun hAB _

end Eval

end Lib.BrumerStark.DyadicRW
