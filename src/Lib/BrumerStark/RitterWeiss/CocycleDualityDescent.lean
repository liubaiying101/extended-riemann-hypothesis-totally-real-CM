module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.CocycleDualityCoinf
public import Lib.BrumerStark.RitterWeiss.CocycleDualityRigid
public import Lib.BrumerStark.RitterWeiss.CoinflationDescent
public import Lib.BrumerStark.RitterWeiss.CoinflationLocalArtin
public import Lib.BrumerStark.RitterWeiss.CoinflationPlaces
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Lib.BrumerStark.RitterWeiss.LocalGlobalFinite
public import Lib.ClassField.ClassFormationDuality.BarResolution
public import Lib.TateThesis.LocalFieldAtPlace
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.BrumerStark.RitterWeiss.CocycleDualityAux
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Lib.BrumerStark.RitterWeiss.CoinflationOrbit
import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap

/-!
# Local Evaluation on Descended Local Splitting Maps for `CocycleDuality`

Combines `rwCoinf_descend_localSplittingMap` (from `CoinflationDescent`) and
`tateCoinf_localProj_eq_artinMap` (from `CoinflationLocalArtin`) to prove
`rwCocycle_eval_local_of_coinf`:

1. For every `u ∈ H_wˣ` and `σ ∈ Gal(L_{wL}/H_w)` representing `normResidue H_w L_{wL} u`,
   `Φ(incl(ofAdicCompletion w u)) = κ(restrictScalars F τ)` where `τ ∈ D_{wL}(L/H)` corresponds to `σ`.
2. When `κ` vanishes on `D_{wL} ∩ Gal(L/H)`, `Φ(ψ'(u_g)) = κ(g)` for every `g ∈ D_{wL}` and
   `u_g ∈ V_w` projecting to `[res_H(g)] - [1]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

section Descent

variable (F H L : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [IsAbelianGalois F H] [Field L] [NumberField L] [Algebra F L] [Algebra H L]
  [IsScalarTower F H L] [IsGalois F L]

/-- **Local evaluation on `ofAdicCompletion w u` and on descended `ψ'`**:
1. For every `u ∈ H_wˣ` and `σ ∈ Gal(L_{wL}/H_w)` representing `normResidue H_w L_{wL} u`,
   `Φ(incl(ofAdicCompletion w u)) = κ(restrictScalars F τ)` where `τ ∈ D_{wL}(L/H)` corresponds to `σ`.
2. If moreover `κ` vanishes on `D_{wL} ∩ Gal(L/H)`, then `Φ(ψ'(u_g)) = κ(g)` for every `g ∈ D_{wL}`
   and `u_g ∈ V_w` projecting to `[res_H(g)] - [1]`. -/
theorem rwCocycle_eval_local_of_coinf
    {B₀ : Type} [AddCommGroup B₀]
    (κ : (L ≃ₐ[F] L) → B₀)
    (Φ_add : (globalSplittingModule F H).V →+ B₀)
    (f_I : (Rep.augmentationIdeal ℤ (GalG F L)).V →+ B₀)
    (hf_I_inv : ∀ (n : L ≃ₐ[H] L) (z : (Rep.augmentationIdeal ℤ (GalG F L)).V),
      f_I ((Rep.augmentationIdeal ℤ (GalG F L)).ρ (AlgEquiv.restrictScalars F n) z) = f_I z)
    (hf_I_univ : ∀ g : L ≃ₐ[F] L, f_I (univCocycleOne (GalG F L) g) = κ g)
    (Coinf : (globalSplittingModule F L).V →+ (globalSplittingModule F H).V)
    (hC_equiv : ∀ g y, Coinf ((globalSplittingModule F L).ρ g y) =
      (globalSplittingModule F H).ρ (AlgEquiv.restrictNormalHom H g) (Coinf y))
    (hC_proj : ∀ y, (Rep.augmentationι ℤ (GalG F H)).hom
        ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom (Coinf y)) =
      MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom H) ((Rep.augmentationι ℤ (GalG F L)).hom
        ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y)))
    (hC_ext : ∀ y (c : IdeleClassGroup (𝓞 H) H),
      (∑ n : L ≃ₐ[H] L, (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F n) y) =
        (Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)).hom
          (Additive.ofMul (ideleClassExtension H L c)) →
      Coinf y = (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (Additive.ofMul c))
    (hΦ_Coinf : ∀ y, Φ_add (Coinf y) =
      f_I ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y))
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (wL : HeightOneSpectrum (𝓞 L)) [wL.asIdeal.LiesOver w.asIdeal]
    [wL.asIdeal.LiesOver v.asIdeal] :
    ∃ ψ' : Rep.res (HeightOneSpectrum.decompositionHom v w)
        (localSplittingModule (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (globalSplittingModule F H),
      ((Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w)
            (localFundamentalClass (F := F) (H := H) v w)) ≫ ψ' =
        localUnitsToIdeleClass (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
            (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))) ∧
      (ψ' ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
            (localFundamentalClass (F := F) (H := H) v w)) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype) ∧
      (∀ (u : (w.adicCompletion H)ˣ)
          (σ : wL.adicCompletion L ≃ₐ[w.adicCompletion H] wL.adicCompletion L),
        haveI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
        Group.Abelianization.of σ =
          normResidue (w.adicCompletion H) (wL.adicCompletion L)
            (u : (w.adicCompletion H)ˣ ⧸ normGroup (w.adicCompletion H) (wL.adicCompletion L)) →
        let τ := (HeightOneSpectrum.decompositionEquiv w wL).symm σ
        Φ_add ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
            (Additive.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 H) H w u))) =
          κ (AlgEquiv.restrictScalars F τ.1)) ∧
      ((∀ g : L ≃ₐ[F] L, IsInDecompGroup g wL.asIdeal → AlgEquiv.restrictNormalHom H g = 1 →
          κ g = 0) →
        ∀ (g : L ≃ₐ[F] L) (hg : g ∈ MulAction.stabilizer (GalG F L) wL.asIdeal)
          (u_g : (localSplittingModule (F := F) (H := H) v w).V),
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
            (localFundamentalClass (F := F) (H := H) v w)).hom u_g =
            TauCeti.AugmentationIdeal.singleSub ℤ _ 1
              (HeightOneSpectrum.decompositionHom v w (rwCoinfResStab v w wL ⟨g, hg⟩)) →
          Φ_add (ψ'.hom u_g) = κ g) := by
  classical
  have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
  have : FiniteDimensional (w.adicCompletion H) (wL.adicCompletion L) :=
    FiniteDimensional.right (v.adicCompletion F) (w.adicCompletion H) (wL.adicCompletion L)
  obtain ⟨ψL, hψL_incl, hψL_proj⟩ := exists_localToGlobalSplittingMap (F := F) (H := L) v wL
  obtain ⟨ψ', π, -, hψ'_π, hψ'_incl, hψ'_proj⟩ :=
    rwCoinf_descend_localSplittingMap v w wL Coinf hC_equiv hC_proj hC_ext ψL hψL_incl hψL_proj
  let resAugL := resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v wL)
    ⟨HeightOneSpectrum.decompositionHom_injective v wL,
      HeightOneSpectrum.decompositionHom_surjective v wL⟩
    (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype
  let resAugH := resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
    ⟨HeightOneSpectrum.decompositionHom_injective v w,
      HeightOneSpectrum.decompositionHom_surjective v w⟩
    (MulAction.stabilizer (GalG F H) w.asIdeal).subtype
  have hresAugL_single (d : MulAction.stabilizer (GalG F L) wL.asIdeal) :
      resAugL.hom (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
        (HeightOneSpectrum.decompositionHom v wL d)) =
      univCocycleOne (GalG F L) d.1 := by
    change (augIdealMap (k := ℤ) _).hom _ = _
    rw [augIdealMap_singleSub]
    congr 1
    exact congrArg Subtype.val ((MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v wL)
      ⟨HeightOneSpectrum.decompositionHom_injective v wL,
        HeightOneSpectrum.decompositionHom_surjective v wL⟩).symm_apply_apply d)
  have hresAugH_single (d : MulAction.stabilizer (GalG F H) w.asIdeal) :
      resAugH.hom (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
        (HeightOneSpectrum.decompositionHom v w d)) =
      TauCeti.AugmentationIdeal.singleSub ℤ (GalG F H) 1 d.1 := by
    change (augIdealMap (k := ℤ) _).hom _ = _
    rw [augIdealMap_singleSub]
    congr 1
    exact congrArg Subtype.val ((MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v w)
      ⟨HeightOneSpectrum.decompositionHom_injective v w,
        HeightOneSpectrum.decompositionHom_surjective v w⟩).symm_apply_apply d)
  have hresAugH_inj : Function.Injective resAugH.hom := by
    intro a b hab
    apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ _
    have h := congrArg (Rep.augmentationι ℤ (GalG F H)).hom hab
    change (Rep.augmentationι ℤ (GalG F H)).hom ((augIdealMap (k := ℤ) _).hom a) =
      (Rep.augmentationι ℤ (GalG F H)).hom ((augIdealMap (k := ℤ) _).hom b) at h
    rw [tateCoinf_augIdealMap_apply, tateCoinf_augIdealMap_apply] at h
    refine (MonoidAlgebra.mapDomain_injective ?_) h
    exact Subtype.val_injective.comp
      (MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v w)
        ⟨HeightOneSpectrum.decompositionHom_injective v w,
          HeightOneSpectrum.decompositionHom_surjective v w⟩).symm.injective
  have h_eval_u : ∀ (u : (w.adicCompletion H)ˣ)
      (σ : wL.adicCompletion L ≃ₐ[w.adicCompletion H] wL.adicCompletion L),
      Group.Abelianization.of σ =
        normResidue (w.adicCompletion H) (wL.adicCompletion L)
          (u : (w.adicCompletion H)ˣ ⧸ normGroup (w.adicCompletion H) (wL.adicCompletion L)) →
      let τ := (HeightOneSpectrum.decompositionEquiv w wL).symm σ
      Φ_add ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
          (Additive.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 H) H w u))) =
        κ (AlgEquiv.restrictScalars F τ.1) := by
    intro u σ hσ τ
    obtain ⟨π₀, _, _, _, _, _, hπ_lift⟩ :=
      tateCoinf_exists_localCoinflation (Kv := v.adicCompletion F) (M := w.adicCompletion H)
        (L := wL.adicCompletion L) (localClassFormation (v.adicCompletion F))
    obtain ⟨x, _, hxsum⟩ := hπ_lift u
    have hsum := rwCoinf_orbitSum v w wL ψL hψL_incl x u hxsum
    rw [← hC_ext (ψL.hom x) (IdeleClassGroup.ofAdicCompletion (𝓞 H) H w u) hsum, hΦ_Coinf]
    have hpL := ConcreteCategory.congr_hom hψL_proj x
    change (Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom (ψL.hom x) =
      resAugL.hom ((Rep.splittingModuleProj (localUnitsRep (F := F) (H := L) v wL)
        (localFundamentalClass (F := F) (H := L) v wL)).hom x) at hpL
    rw [hpL]
    let Λ : (Rep.augmentationIdeal ℤ
        (wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)).V →+ B₀ :=
      f_I.comp resAugL.hom.toAddMonoidHom
    have hΛ : ∀ (n : wL.adicCompletion L ≃ₐ[w.adicCompletion H] wL.adicCompletion L)
        (z : (Rep.augmentationIdeal ℤ
          (wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)).V),
        Λ ((Rep.augmentationIdeal ℤ
            (wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)).ρ
          (AlgEquiv.restrictScalars (v.adicCompletion F) n) z) = Λ z := by
      intro n z
      let d : MulAction.stabilizer (GalG F L) wL.asIdeal :=
        (HeightOneSpectrum.decompositionEquiv v wL).symm
          (AlgEquiv.restrictScalars (v.adicCompletion F) n)
      have hd : HeightOneSpectrum.decompositionHom v wL d =
          AlgEquiv.restrictScalars (v.adicCompletion F) n := by
        rw [← HeightOneSpectrum.coe_decompositionEquiv]
        exact (HeightOneSpectrum.decompositionEquiv v wL).apply_symm_apply _
      have hdH : AlgEquiv.restrictNormalHom H (d : GalG F L) = 1 := by
        rw [← coe_rwCoinfResStab v w wL]
        have h1 : rwCoinfResStab v w wL d = 1 := (HeightOneSpectrum.decompositionEquiv v w).injective (by
          rw [HeightOneSpectrum.coe_decompositionEquiv, rwCoinfResStab_decompositionHom, hd, map_one,
            rwCoinf_restrictNormalHom_restrictScalars])
        rw [h1]; rfl
      let n_glob : L ≃ₐ[H] L := AlgEquiv.ofRingEquiv (f := (d : GalG F L).toRingEquiv)
        (rwCoinf_fix_of_restrictNormalHom_eq_one _ hdH)
      have hdn : (d : GalG F L) = AlgEquiv.restrictScalars F n_glob := by ext y; rfl
      have hcomm := Rep.hom_comm_apply resAugL d z
      change resAugL.hom ((Rep.augmentationIdeal ℤ _).ρ (HeightOneSpectrum.decompositionHom v wL d) z) =
        (Rep.augmentationIdeal ℤ (GalG F L)).ρ d.1 (resAugL.hom z) at hcomm
      change f_I (resAugL.hom _) = f_I (resAugL.hom z)
      rw [← hd, hcomm, hdn, hf_I_inv n_glob (resAugL.hom z)]
    have hArtin := tateCoinf_localProj_eq_artinMap (Kv := v.adicCompletion F)
      (M := w.adicCompletion H) (L := wL.adicCompletion L) Λ hΛ u x hxsum σ hσ
    change Λ ((Rep.splittingModuleProj (localUnitsRep (F := F) (H := L) v wL)
        (localFundamentalClass (F := F) (H := L) v wL)).hom x) =
      Λ (univCocycleOne (wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)
        (AlgEquiv.restrictScalars (v.adicCompletion F) σ)) at hArtin
    change Λ ((Rep.splittingModuleProj (localUnitsRep (F := F) (H := L) v wL)
        (localFundamentalClass (F := F) (H := L) v wL)).hom x) = _
    rw [hArtin]
    let d' : MulAction.stabilizer (GalG F L) wL.asIdeal :=
      ⟨AlgEquiv.restrictScalars F τ.1, by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalars_smul_ideal]; exact τ.2⟩
    have hd'_eq : HeightOneSpectrum.decompositionHom v wL d' =
        AlgEquiv.restrictScalars (v.adicCompletion F) σ := by
      have hστ : σ = HeightOneSpectrum.decompositionHom w wL τ := by
        rw [← HeightOneSpectrum.coe_decompositionEquiv]
        exact ((HeightOneSpectrum.decompositionEquiv w wL).apply_symm_apply σ).symm
      rw [HeightOneSpectrum.decompositionHom_apply]
      apply AlgEquiv.toRingEquiv_injective; apply RingEquiv.toRingHom_injective
      refine (HeightOneSpectrum.eq_completionCongr_of_continuous (v := v) d'.1 _
        (f := (AlgEquiv.restrictScalars (v.adicCompletion F) σ).toRingHom) ?_ fun y ↦ ?_).symm
      · rw [show ⇑(AlgEquiv.restrictScalars (v.adicCompletion F) σ).toRingHom = ⇑σ from rfl, hστ]
        exact HeightOneSpectrum.continuous_decompositionHom w τ
      · change σ (algebraMap L (wL.adicCompletion L) y) = algebraMap L (wL.adicCompletion L) (τ.1 y)
        rw [hστ, HeightOneSpectrum.decompositionHom_algebraMap]
    change f_I (resAugL.hom (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
      (AlgEquiv.restrictScalars (v.adicCompletion F) σ))) = _
    rw [← hd'_eq, hresAugL_single d', hf_I_univ]
  refine ⟨ψ', hψ'_incl, hψ'_proj, h_eval_u, ?_⟩
  intro hκ_loc g hg u_g hu_g
  have hΦ_loc : ∀ u : (w.adicCompletion H)ˣ,
      Φ_add ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (Additive.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 H) H w u))) = 0 := by
    intro u
    obtain ⟨σ, hσ⟩ := (QuotientGroup.mk'_surjective _ :
      Function.Surjective (Group.Abelianization.of
        (G := wL.adicCompletion L ≃ₐ[w.adicCompletion H] wL.adicCompletion L)))
      (normResidue (w.adicCompletion H) (wL.adicCompletion L)
        (u : (w.adicCompletion H)ˣ ⧸ normGroup (w.adicCompletion H) (wL.adicCompletion L)))
    rw [h_eval_u u σ hσ]
    set τ := (HeightOneSpectrum.decompositionEquiv w wL).symm σ
    refine hκ_loc (AlgEquiv.restrictScalars F τ.1) ?_
      (rwCoinf_restrictNormalHom_restrictScalars τ.1)
    change Ideal.map (RingOfIntegers.mapRingEquiv
      (AlgEquiv.restrictScalars F τ.1).toRingEquiv).toRingHom wL.asIdeal = wL.asIdeal
    have hmap : (RingOfIntegers.mapRingEquiv
        (AlgEquiv.restrictScalars F τ.1).toRingEquiv).toRingHom =
        MulSemiringAction.toRingHom (GalG F L) (𝓞 L) (AlgEquiv.restrictScalars F τ.1) := by
      ext z; rfl
    rw [hmap, ← Ideal.pointwise_smul_def, AlgEquiv.restrictScalars_smul_ideal]
    exact MulAction.mem_stabilizer_iff.mp τ.2
  let d_g : MulAction.stabilizer (GalG F L) wL.asIdeal := ⟨g, hg⟩
  let x₀ : (localSplittingModule (F := F) (H := L) v wL).V :=
    Rep.splittingModuleMk (localUnitsRep (F := F) (H := L) v wL)
      (localFundamentalClass (F := F) (H := L) v wL)
      (TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (HeightOneSpectrum.decompositionHom v wL d_g)) 0
  have hx₀_proj : (Rep.splittingModuleProj (localUnitsRep (F := F) (H := L) v wL)
      (localFundamentalClass (F := F) (H := L) v wL)).hom x₀ =
      TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (HeightOneSpectrum.decompositionHom v wL d_g) := by
    rw [Rep.splittingModuleProj_apply, Rep.splittingModuleEquiv_mk]
  have hp_eq : (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
      (localFundamentalClass (F := F) (H := H) v w)).hom (π x₀) =
      (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
        (localFundamentalClass (F := F) (H := H) v w)).hom u_g := by
    apply hresAugH_inj
    have hpH := ConcreteCategory.congr_hom hψ'_proj (π x₀)
    change (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψ'.hom (π x₀)) =
      resAugH.hom ((Rep.splittingModuleProj _ _).hom (π x₀)) at hpH
    rw [← hpH, hψ'_π x₀, hu_g, hresAugH_single]
    apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ (GalG F H)
    rw [hC_proj]
    have hpL := ConcreteCategory.congr_hom hψL_proj x₀
    change (Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom
        (ψL.hom x₀) =
      resAugL.hom ((Rep.splittingModuleProj _ _).hom x₀) at hpL
    rw [hpL, hx₀_proj, hresAugL_single d_g, univCocycleOne, ← tateCoinf_augIdealMap_apply,
      augIdealMap_singleSub, coe_rwCoinfResStab v w wL d_g]
  let a : (localUnitsRep (F := F) (H := H) v w).V :=
    (Rep.splittingModuleEquiv (localUnitsRep (F := F) (H := H) v w)
      (localFundamentalClass (F := F) (H := H) v w) (u_g - π x₀)).2
  have hdiff : u_g - π x₀ =
      (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w)
        (localFundamentalClass (F := F) (H := H) v w)).hom a := by
    apply (Rep.splittingModuleEquiv (localUnitsRep (F := F) (H := H) v w)
      (localFundamentalClass (F := F) (H := H) v w)).injective
    rw [Rep.splittingModuleEquiv_incl_apply]
    refine Prod.ext ?_ rfl
    rw [← Rep.splittingModuleProj_apply, map_sub, hp_eq, sub_self]
  have hu_g_eq : u_g = π x₀ +
      (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w)
        (localFundamentalClass (F := F) (H := H) v w)).hom a :=
    sub_eq_iff_eq_add'.mp hdiff
  have hinc_a := ConcreteCategory.congr_hom hψ'_incl a
  change ψ'.hom ((Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w)
      (localFundamentalClass (F := F) (H := H) v w)).hom a) =
    (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
      ((localUnitsToIdeleClass (F := F) (H := H) v w).hom a) at hinc_a
  have hloc_a : (localUnitsToIdeleClass (F := F) (H := H) v w).hom a =
      (Additive.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 H) H w (Rep.toAdditive a).toMul) :
        (ideleClassRep F H).V) := by
    change (idelesToIdeleClass F H).hom ((localUnitsToIdeles v w).hom a) = _
    rw [IdeleClassGroup.ofAdicCompletion_apply]
    exact idelesToIdeleClass_hom_apply (K := F) (L := H) _
  rw [hu_g_eq, map_add, hψ'_π x₀, hinc_a, hloc_a, map_add,
    hΦ_loc (Rep.toAdditive a).toMul, add_zero, hΦ_Coinf]
  have hpL := ConcreteCategory.congr_hom hψL_proj x₀
  change (Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom
      (ψL.hom x₀) =
    resAugL.hom ((Rep.splittingModuleProj _ _).hom x₀) at hpL
  rw [hpL, hx₀_proj, hresAugL_single d_g, hf_I_univ]

end Descent

section PlaceChoiceDescent

variable (F H L : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [IsAbelianGalois F H] [Field L] [NumberField L] [Algebra F L] [Algebra H L]
  [IsScalarTower F H L] [IsGalois F L]

omit [NumberField F] [NumberField H] [NumberField L] [IsGalois F L] in
/-- Restricting to `H` through `E` is restricting to `H`. -/
theorem rwCocycle_restrictNormal_restrictNormal
    (E : Type) [Field E] [Algebra F E] [Algebra H E] [Algebra E L]
    [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]
    (g : L ≃ₐ[F] L) :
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
theorem rwCocycle_exists_decomp_lift
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E L]
    [IsScalarTower F E L] [IsGalois F E]
    (w' : Ideal (𝓞 E)) (Q : Ideal (𝓞 L))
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

/-- **Evaluation of `f_κ` on a descended local splitting map.** -/
theorem rwCocycle_eval_descent
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [Algebra E L]
    [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]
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
    obtain ⟨g, hg, hgQ⟩ := rwCocycle_exists_decomp_lift F L E w'.asIdeal Q d.1 d.2
    rw [univCocycleOne, augIdealMap_singleSub, ← hg]
    change Φ (univCocycleOne _ (eE.symm (AlgEquiv.restrictNormalHom E g))) = _
    rw [hΦ, hx' g hgQ, rwCocycle_restrictNormal_restrictNormal F H L E g, sub_smul,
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
      rwCocycle_mapDomainLinearMap_eq]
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
  have hAB : A = B := rwCocycle_augIdeal_addHom_ext A B fun γ ↦ by
    change Φ ((augIdealMap (k := ℤ) eE.symm.toMonoidHom).hom
        ((resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom (univCocycleOne G_loc γ))) =
      (MonoidAlgebra.mapDomainLinearMap ℤ ℤ (AlgEquiv.restrictNormalHom H))
        ((Rep.augmentationι ℤ (GalG F E)).hom
          ((resAugIdealMapOfBijective f₀ hf₀ D.subtype).hom (univCocycleOne G_loc γ))) • x'
    rw [hR, hkey (e₀.symm γ), univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, map_sub,
      MonoidAlgebra.mapDomainLinearMap_single, MonoidAlgebra.mapDomainLinearMap_single, map_one]
  exact DFunLike.congr_fun hAB _

/-- **Existence of a descended local splitting map** for `PlaceChoice`-based cocycle duality. -/
theorem rwCocycle_exists_descent
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (κ : (L ≃ₐ[F] L) → N)
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [Algebra E L]
    [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E))
    (ψH : tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)) ⟶
      Rep.res (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom
        (globalSplittingModule F H))
    (hψH_inc : ∀ a, ψH.hom ((tateSplittingIncl (globalClassFormation F) _).hom a) =
      (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a)))
    (hψH_proj : ∀ x, (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψH.hom x) =
      (augIdealMap (k := ℤ)
        (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom).hom
        ((tateSplittingProj (globalClassFormation F) _).hom x))
    (e : SplittingCoinvariants (globalClassFormation F) T ≃+
      (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).V)
    (he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal)
        (v : (tateSplittingModule (globalClassFormation F) _).V),
      e (Representation.Coinvariants.mk _
          ((tateSplittingModule (globalClassFormation F) _).ρ g v)) =
        (tateSplittingModule (globalClassFormation F) _).ρ (T.galHom g)
          (e (Representation.Coinvariants.mk _ v)))
    (he₃ : ∀ (a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).top)
        (w : SplittingCoinvariants (globalClassFormation F) T),
      ((splittingNormCoinvariantsToInvariants (globalClassFormation F) T) w).1 =
          (tateSplittingIncl (globalClassFormation F) _).hom ((T.repHom (globalFormation F)).hom a) →
        e w = (tateSplittingIncl (globalClassFormation F) _).hom a)
    (he₄ : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      (Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom
          (e (Representation.Coinvariants.mk _ v))) =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom
          ((Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom v)))
    (Φ : (Rep.augmentationIdeal ℤ
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal).V →+ N)
    (hΦ : ∀ g : L ≃ₐ[F] L, Φ (univCocycleOne _
      ((layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm
        (AlgEquiv.restrictNormalHom E g))) = κ g)
    (f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N)
    (hf : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm
          (ψH.hom (e (Representation.Coinvariants.mk _ v)))) =
        Φ ((tateSplittingProj (globalClassFormation F) _).hom v))
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    ∃ ψ' : Rep.res (HeightOneSpectrum.decompositionHom v w)
        (localSplittingModule (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (globalSplittingModule F H),
      (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleIncl _ _) ≫ ψ' =
        localUnitsToIdeleClass (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
            (Rep.splittingModuleIncl _ _) ∧
      ψ' ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (HeightOneSpectrum.decompositionHom v w)).map
          (Rep.splittingModuleProj _ _) ≫
        resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v w)
          ⟨HeightOneSpectrum.decompositionHom_injective v w,
            HeightOneSpectrum.decompositionHom_surjective v w⟩
          (MulAction.stabilizer (GalG F H) w.asIdeal).subtype ∧
      ∀ x' : N, (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
          κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
        ∀ x : (localSplittingModule (F := F) (H := H) v w).V,
          f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) =
            splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm (ψ'.hom x)) •
              x' := by
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hQ
    apply w.ne_bot
    rw [Ideal.LiesOver.over (P := Q) (p := w.asIdeal), hQ, Ideal.under_def,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 H) (𝓞 L))]
  let Q_h1 : HeightOneSpectrum (𝓞 L) := ⟨Q, ‹Q.IsPrime›, hQ_ne_bot⟩
  let w' : HeightOneSpectrum (𝓞 E) := Q_h1.under (𝓞 E)
  have hQw' : Q.LiesOver w'.asIdeal := ⟨rfl⟩
  have hw'w : w'.asIdeal.LiesOver w.asIdeal := by
    refine ⟨Ideal.ext fun x ↦ ?_⟩
    change x ∈ w.asIdeal ↔
      algebraMap (𝓞 H) (𝓞 E) x ∈ Ideal.comap (algebraMap (𝓞 E) (𝓞 L)) Q
    rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 H) (𝓞 E) (𝓞 L)]
    exact Ideal.ext_iff.mp (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)) x
  have hw'v : w'.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans w'.asIdeal w.asIdeal v.asIdeal
  obtain ⟨Coinf, hC_eq, hC_proj, hC_ext, hC_v⟩ :=
    rwCocycle_exists_coinf F H E T γ₀ hγ₀ ψH hψH_inc hψH_proj e he₂ he₃ he₄
  have hCf (y : (globalSplittingModule F E).V) :
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm (Coinf y)) =
        Φ ((augIdealMap (k := ℤ)
          (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm.toMonoidHom).hom
          ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom y)) := by
    obtain ⟨v_tate, hv_eq, hv_proj⟩ := hC_v y
    rw [hv_eq, hf v_tate, hv_proj]
  obtain ⟨ψE, hψE_incl, hψE_proj⟩ := exists_localToGlobalSplittingMap (F := F) (H := E) v w'
  obtain ⟨ψ', π, hπ_surj, hψ'_π, hψ'_incl, hψ'_proj⟩ :=
    rwCoinf_descend_localSplittingMap v w w' Coinf hC_eq hC_proj hC_ext ψE hψE_incl hψE_proj
  refine ⟨ψ', hψ'_incl, hψ'_proj, fun x' hx' y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ_surj y
  rw [hψ'_π]
  exact rwCocycle_eval_descent F H L E N κ Φ hΦ f Coinf hC_proj hCf v w' Q ψE hψE_proj
    x' hx' x

/-- **Local coboundary condition for the cocycle-dual splitting map relative to a `PlaceChoice`.** -/
theorem rwCocycle_localCoboundary
    (C : PlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (κ : (L ≃ₐ[F] L) → N)
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [Algebra E L]
    [IsScalarTower F H E] [IsScalarTower F E L] [IsScalarTower H E L] [IsGalois F E]
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E))
    (ψH : tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)) ⟶
      Rep.res (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom
        (globalSplittingModule F H))
    (hψH_inc : ∀ a, ψH.hom ((tateSplittingIncl (globalClassFormation F) _).hom a) =
      (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a)))
    (hψH_proj : ∀ x, (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψH.hom x) =
      (augIdealMap (k := ℤ)
        (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom).hom
        ((tateSplittingProj (globalClassFormation F) _).hom x))
    (e : SplittingCoinvariants (globalClassFormation F) T ≃+
      (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).V)
    (he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal)
        (v : (tateSplittingModule (globalClassFormation F) _).V),
      e (Representation.Coinvariants.mk _
          ((tateSplittingModule (globalClassFormation F) _).ρ g v)) =
        (tateSplittingModule (globalClassFormation F) _).ρ (T.galHom g)
          (e (Representation.Coinvariants.mk _ v)))
    (he₃ : ∀ (a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).top)
        (w : SplittingCoinvariants (globalClassFormation F) T),
      ((splittingNormCoinvariantsToInvariants (globalClassFormation F) T) w).1 =
          (tateSplittingIncl (globalClassFormation F) _).hom ((T.repHom (globalFormation F)).hom a) →
        e w = (tateSplittingIncl (globalClassFormation F) _).hom a)
    (he₄ : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      (Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom
          (e (Representation.Coinvariants.mk _ v))) =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom
          ((Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom v)))
    (Φ : (Rep.augmentationIdeal ℤ
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal).V →+ N)
    (hΦ : ∀ g : L ≃ₐ[F] L, Φ (univCocycleOne _
      ((layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm
        (AlgEquiv.restrictNormalHom E g))) = κ g)
    (f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N)
    (hf : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm
          (ψH.hom (e (Representation.Coinvariants.mk _ v)))) =
        Φ ((tateSplittingProj (globalClassFormation F) _).hom v)) :
    ∀ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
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
            f y = splittingToGroupRing F H y • (x' + n_v) := by
  intro v Q _ _
  let : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
  obtain ⟨ψ', hi', hp', hψ'⟩ := rwCocycle_exists_descent F H L N κ E T γ₀ hγ₀ ψH
    hψH_inc hψH_proj e he₂ he₃ he₄ Φ hΦ f hf v (C.wFin v).1 Q
  obtain ⟨c_v, hc⟩ := rwCocycle_local_of_descent F H v (C.wFin v).1 N f _ (C.ψ v) ψ'
    ((C.ψ_incl v).trans hi'.symm) (C.ψ_proj v) hp' hψ'
  exact ⟨c_v, fun x' hx' x ↦ hc x' hx' x⟩

end PlaceChoiceDescent

end Lib.BrumerStark.RitterWeiss
