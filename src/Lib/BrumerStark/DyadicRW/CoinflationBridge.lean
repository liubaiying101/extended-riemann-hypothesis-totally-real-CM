module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Lib.BrumerStark.RitterWeiss.CoinflationDescent
import Lib.BrumerStark.DyadicRW.CoinflationGlobal
import Lib.BrumerStark.DyadicRW.CoinflationNorm

/-!
# Coinflation Bridge for Global and Local Tate Splitting Modules (BS2 Prop. 3.1, DKSW Lemma 5.2)

Instantiates `Lib.ClassField.ClassFormationDuality.FiniteDescent` (`exists_coinflation_splittingEquiv_strong`)
for a tower of number fields `F ⊆ K ⊆ H` (with `H / F` and `K / F` Galois):

* `exists_globalCoinflationEquiv`: `ℤ[Gal(K/F)] ⊗_{ℤ[Gal(H/F)]} 𝔒_H ≃ₗ[ℤ[Gal(K/F)]] 𝔒_K`,
  intertwining `ideleClassNormMap K H` on `C_H → C_K` and `groupRingRestrict F H K` on `ΔG_H → ΔG_K`.
* `exists_localCoinflation_splittingMap`: descent of `C_H.ψ v : V_{w_H}(H) ⟶ Res(𝔒_H)` along
  local coinflation `(V_{w_H}(H))_{N_w} ≃ V_{w_K}(K)` to a local-to-global splitting map `ψ_K` for
  `K / F` with identical image in `𝔒_K`.
* `smoothSIdeles_norm_away_surjective`: for CM intermediate `K` (`F ⊆ K ⊆ H`) with `S_ram(H/F) ⊆ S`,
  every `j_K ∈ smoothSIdeles F K S T` factors as `ideleNormMap K H j_H * j_S` with
  `j_H ∈ smoothSIdeles F H S T` and `j_S` supported only at primes of `K` above `S`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra TensorProduct AdicCompletionExtension AdeleGaloisAction Pointwise IsMulCommutative

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section Coinflation

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
  [IsScalarTower F K H] [IsAbelianGalois F K] [IsAbelianGalois F H]

/-- **Global coinflation (BS2 Prop. 3.1 / DKSW Lemma 5.2)**: for a tower `F ⊆ K ⊆ H` of Galois
extensions over `F`, `ℤ[Gal(K/F)] ⊗_{ℤ[Gal(H/F)]} 𝔒_H ≃ 𝔒_K` compatibly with `N_{H/K} : C_H → C_K`
and `groupRingRestrict F H K`. -/
theorem exists_globalCoinflationEquiv :
    letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
      (groupRingRestrict F H K).toAlgebra
    ∃ e : (MonoidAlgebra ℤ (GalG F K) ⊗[MonoidAlgebra ℤ (GalG F H)]
        (globalSplittingModule F H).ρ.asModule) ≃ₗ[MonoidAlgebra ℤ (GalG F K)]
        (globalSplittingModule F K).ρ.asModule,
      (∀ c : IdeleClassGroup (𝓞 H) H,
        e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ
            repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
              ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K))
            ((ideleClassRep F K).ρ.asModuleEquiv.symm
              (Additive.ofMul (ideleClassNormMap K H c)))) ∧
      (∀ y : (globalSplittingModule F H).ρ.asModule,
        splittingToGroupRing F K (e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ y)) =
          groupRingRestrict F H K (splittingToGroupRing F H y)) ∧
      (∀ (c_K : IdeleClassGroup (𝓞 K) K) (y : (globalSplittingModule F H).ρ.asModule),
        (∑ σ : H ≃ₐ[K] H, MonoidAlgebra.single (AlgEquiv.restrictScalars F σ) (1 : ℤ) • y) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm
              (Additive.ofMul (ideleClassExtension K H c_K))) →
        e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ y) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K))
            ((ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul c_K))) := by
  obtain ⟨φ, hφ, hsurj, hker, hproj, hext⟩ := coinf_exists_globalCoinflationMap F K H
  let _ : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
    (groupRingRestrict F H K).toAlgebra
  have : IsGalois K H := IsGalois.tower_top_of_isGalois F K H
  obtain ⟨e, he⟩ := tateCoinf_exists_tensorEquiv _
    (AlgEquiv.restrictNormalHom_surjective H) (groupRingRestrict F H K)
    (fun g ↦ by simp [groupRingRestrict]) φ hφ hsurj hker
  refine ⟨e, fun c ↦ ?_, fun y ↦ by rw [he]; exact hproj y,
    fun c_K y hy ↦ by rw [he]; exact hext c_K y hy⟩
  have hsum : (∑ σ : H ≃ₐ[K] H, MonoidAlgebra.single (AlgEquiv.restrictScalars F σ) (1 : ℤ) •
      (ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c)) =
      (ideleClassRep F H).ρ.asModuleEquiv.symm
        (Additive.ofMul (ideleClassExtension K H (ideleClassNormMap K H c))) := by
    apply (ideleClassRep F H).ρ.asModuleEquiv.injective
    rw [map_sum]
    simp only [coinf_asModuleEquiv_smul]
    erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    induction c using QuotientGroup.induction_on with | H x =>
    rw [ideleClassExtension_ideleClassNormMap]
    have hp (t : Finset (H ≃ₐ[K] H)) (g : (H ≃ₐ[K] H) → IdeleClassGroup (𝓞 H) H) :
        Additive.ofMul (∏ σ ∈ t, g σ) = ∑ σ ∈ t, Additive.ofMul (g σ) := ofMul_prod t g
    refine Eq.trans ?_ (hp _ _).symm
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    refine (ideleClassRep_ρ_mk (σ := AlgEquiv.restrictScalars F σ) (a := x)).trans
      (congrArg _ (congrArg _ (Units.ext ?_)))
    rw [Units.coe_map, Units.coe_map]
    exact (adeleGaloisAction_apply K H σ (x : AdeleRing (𝓞 H) H)).symm
  rw [he]
  apply hext
  rw [← hsum, map_sum]
  simp only [map_smul]


/-- **Local coinflation descent of `ψ_v`**: for a finite prime `v` of `F`, descending `C_H.ψ v`
through a global coinflation equivalence `e` yields a local-to-global splitting map `ψ_K` at
`w_K = (C_H.wFin v).1.under (𝓞 K)` with the exact same image in `𝔒_K` as `e(1 ⊗ C_H.ψ v)`. -/
theorem exists_localCoinflation_splittingMap
    (C_H : DyadicPlaceChoice F H)
    (e : letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
          (groupRingRestrict F H K).toAlgebra
        (MonoidAlgebra ℤ (GalG F K) ⊗[MonoidAlgebra ℤ (GalG F H)]
          (globalSplittingModule F H).ρ.asModule) ≃ₗ[MonoidAlgebra ℤ (GalG F K)]
          (globalSplittingModule F K).ρ.asModule)
    (he_norm : ∀ c : IdeleClassGroup (𝓞 H) H,
      letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
        (groupRingRestrict F H K).toAlgebra
      e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) =
        repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K))
          ((ideleClassRep F K).ρ.asModuleEquiv.symm
            (Additive.ofMul (ideleClassNormMap K H c))))
    (he_proj : ∀ y : (globalSplittingModule F H).ρ.asModule,
      letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
        (groupRingRestrict F H K).toAlgebra
      splittingToGroupRing F K (e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ y)) =
        groupRingRestrict F H K (splittingToGroupRing F H y))
    (he_ext : ∀ (c_K : IdeleClassGroup (𝓞 K) K) (y : (globalSplittingModule F H).ρ.asModule),
      letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
        (groupRingRestrict F H K).toAlgebra
      (∑ σ : H ≃ₐ[K] H, MonoidAlgebra.single (AlgEquiv.restrictScalars F σ) (1 : ℤ) • y) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm
              (Additive.ofMul (ideleClassExtension K H c_K))) →
        e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ y) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K))
            ((ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul c_K)))
    (v : HeightOneSpectrum (𝓞 F)) :
    let w_K : HeightOneSpectrum (𝓞 K) := (C_H.wFin v).1.under (𝓞 K)
    haveI hw_K : w_K.asIdeal.LiesOver v.asIdeal := by
      have hlo := (C_H.wFin v).2
      refine ⟨Ideal.ext fun x ↦ ?_⟩
      change x ∈ v.asIdeal ↔
        algebraMap (𝓞 F) (𝓞 K) x ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) (C_H.wFin v).1.asIdeal
      rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 H)]
      exact Ideal.ext_iff.mp hlo.over x
    haveI : (C_H.wFin v).1.asIdeal.LiesOver v.asIdeal := (C_H.wFin v).2
    letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
      (groupRingRestrict F H K).toAlgebra
    ∃ ψ_K : Rep.res (HeightOneSpectrum.decompositionHom v w_K)
        (localSplittingModule (F := F) (H := K) v w_K) ⟶
        Rep.res (MulAction.stabilizer (GalG F K) w_K.asIdeal).subtype
          (globalSplittingModule F K),
      ((Rep.resFunctor (HeightOneSpectrum.decompositionHom v w_K)).map
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := K) v w_K)
            (localFundamentalClass (F := F) (H := K) v w_K)) ≫ ψ_K =
        localUnitsToIdeleClass (F := F) (H := K) v w_K ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F K) w_K.asIdeal).subtype).map
            (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K))) ∧
      (ψ_K ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F K) w_K.asIdeal).subtype).map
          (Rep.splittingModuleProj (ideleClassRep F K) (globalFundamentalClass F K)) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w_K)).map
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := K) v w_K)
            (localFundamentalClass (F := F) (H := K) v w_K)) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w_K)
          ⟨HeightOneSpectrum.decompositionHom_injective v w_K,
            HeightOneSpectrum.decompositionHom_surjective v w_K⟩
          (MulAction.stabilizer (GalG F K) w_K.asIdeal).subtype) ∧
      (Set.range (fun x : (localSplittingModule (F := F) (H := K) v w_K).V ↦
          (globalSplittingModule F K).ρ.asModuleEquiv.symm (ψ_K.hom x)) =
        Set.range (fun x : (localSplittingModule (F := F) (H := H) v (C_H.wFin v).1).V ↦
          e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ
            (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C_H.ψ v).hom x)))) := by
  have _ := he_norm
  let w_K : HeightOneSpectrum (𝓞 K) := (C_H.wFin v).1.under (𝓞 K)
  have hw_K : w_K.asIdeal.LiesOver v.asIdeal := by
    have hlo := (C_H.wFin v).2
    refine ⟨Ideal.ext fun x ↦ ?_⟩
    change x ∈ v.asIdeal ↔
      algebraMap (𝓞 F) (𝓞 K) x ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) (C_H.wFin v).1.asIdeal
    rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 H)]
    exact Ideal.ext_iff.mp hlo.over x
  have : (C_H.wFin v).1.asIdeal.LiesOver v.asIdeal := (C_H.wFin v).2
  have : (C_H.wFin v).1.asIdeal.LiesOver w_K.asIdeal := ⟨rfl⟩
  let _ : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) :=
    (groupRingRestrict F H K).toAlgebra
  let asH := (globalSplittingModule F H).ρ.asModuleEquiv
  let asK := (globalSplittingModule F K).ρ.asModuleEquiv
  let Coinf : (globalSplittingModule F H).V →+ (globalSplittingModule F K).V :=
    { toFun := fun y ↦ asK (e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ asH.symm y))
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [map_add, TensorProduct.tmul_add, map_add, map_add] }
  have hC_eq (g : GalG F H) (y : (globalSplittingModule F H).V) :
      Coinf ((globalSplittingModule F H).ρ g y) =
        (globalSplittingModule F K).ρ (AlgEquiv.restrictNormalHom K g) (Coinf y) := by
    have h1 : asH.symm ((globalSplittingModule F H).ρ g y) =
        MonoidAlgebra.single g (1 : ℤ) • asH.symm y := by
      apply asH.injective
      rw [LinearEquiv.apply_symm_apply, coinf_asModuleEquiv_smul, LinearEquiv.apply_symm_apply]
    have h2 : (1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ[MonoidAlgebra ℤ (GalG F H)]
        (MonoidAlgebra.single g (1 : ℤ) • asH.symm y) =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom K g) (1 : ℤ) •
          ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ[MonoidAlgebra ℤ (GalG F H)] asH.symm y) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      congr 1
      change groupRingRestrict F H K (MonoidAlgebra.single g (1 : ℤ)) = _
      simp [groupRingRestrict]
    change asK (e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ asH.symm ((globalSplittingModule F H).ρ g y))) = _
    rw [h1, h2, map_smul, coinf_asModuleEquiv_smul]
    rfl
  have hC_proj (y : (globalSplittingModule F H).V) :
      (Rep.augmentationι ℤ (GalG F K)).hom
          ((Rep.splittingModuleProj (ideleClassRep F K) (globalFundamentalClass F K)).hom (Coinf y)) =
        MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom K) ((Rep.augmentationι ℤ (GalG F H)).hom
          ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom y)) := by
    have hp := he_proj (asH.symm y)
    change leftRegularAsModuleEquiv _ (repHomAsLinear (Rep.splittingModuleProj (ideleClassRep F K)
        (globalFundamentalClass F K) ≫ Rep.augmentationι ℤ _) _) =
      groupRingRestrict F H K (leftRegularAsModuleEquiv _ (repHomAsLinear
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) ≫
          Rep.augmentationι ℤ _) (asH.symm y))) at hp
    rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, leftRegularAsModuleEquiv_apply,
      repHomAsLinear_apply, LinearEquiv.apply_symm_apply] at hp
    simp only [groupRingRestrict, MonoidAlgebra.mapDomainRingHom_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply] at hp
    exact hp
  have hC_ext (y : (globalSplittingModule F H).V) (c : IdeleClassGroup (𝓞 K) K)
      (hy : (∑ σ : H ≃ₐ[K] H, (globalSplittingModule F H).ρ (AlgEquiv.restrictScalars F σ) y) =
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
          (Additive.ofMul (ideleClassExtension K H c))) :
      Coinf y = (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K)).hom
        (Additive.ofMul c) := by
    have hy' : (∑ σ : H ≃ₐ[K] H,
        MonoidAlgebra.single (AlgEquiv.restrictScalars F σ) (1 : ℤ) • asH.symm y) =
        repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
          ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul (ideleClassExtension K H c))) := by
      apply asH.injective
      rw [map_sum, repHomAsLinear_apply]
      have hterm (σ : H ≃ₐ[K] H) :
          asH (MonoidAlgebra.single (AlgEquiv.restrictScalars F σ) (1 : ℤ) • asH.symm y) =
            (globalSplittingModule F H).ρ (AlgEquiv.restrictScalars F σ) y := by
        rw [coinf_asModuleEquiv_smul, LinearEquiv.apply_symm_apply]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
      exact hy.trans (congrArg _ ((ideleClassRep F H).ρ.asModuleEquiv.apply_symm_apply _).symm)
    have h := congrArg asK (he_ext c (asH.symm y) hy')
    rw [repHomAsLinear_apply] at h
    erw [LinearEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨ψ_K, π, hπ_surj, hψ_K_π, hψ_K_incl, hψ_K_proj⟩ :=
    rwCoinf_descend_localSplittingMap v w_K (C_H.wFin v).1 Coinf hC_eq hC_proj hC_ext
      (C_H.ψ v) (C_H.ψ_incl v) (C_H.ψ_proj v)
  refine ⟨ψ_K, hψ_K_incl, hψ_K_proj, ?_⟩
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hπ_surj y
    refine ⟨x, ?_⟩
    dsimp only
    rw [hψ_K_π]
    exact (asK.symm_apply_apply _).symm
  · rintro ⟨x, rfl⟩
    refine ⟨π x, ?_⟩
    dsimp only
    rw [hψ_K_π]
    exact asK.symm_apply_apply _

omit [IsAbelianGalois F K] [IsAbelianGalois F H] in
/-- **Norm surjectivity on `smoothSIdeles` away from `S`**: when `K` and `H` are CM and `H / F`
is unramified outside `S`, every `(S, T)`-smoothed idele `j_K` of `K` equals `N_{H/K}(j_H)` times
an idele of `K` supported solely at primes of `K` above `S`. -/
theorem smoothSIdeles_norm_away_surjective
    [NumberField.IsCMField K] [NumberField.IsCMField H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (j_K : smoothSIdeles F K S T) :
    ∃ (j_H : smoothSIdeles F H S T) (j_S : IdeleGroup (𝓞 K) K),
      j_K.1 = ideleNormMap K H j_H.1 * j_S ∧
      (∀ u : InfinitePlace K, u.ideleInfiniteCoord j_S = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) ∉ S → w.ideleFiniteCoord j_S = 1) :=
  smoothSIdeles_norm_away_surjective_aux F K H S T hS_ram j_K

end Coinflation

end Lib.BrumerStark.DyadicRW
