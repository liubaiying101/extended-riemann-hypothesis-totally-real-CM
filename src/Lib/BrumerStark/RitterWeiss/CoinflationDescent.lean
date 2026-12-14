module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Lib.BrumerStark.RitterWeiss.CoinflationLocal
import Lib.BrumerStark.RitterWeiss.CoinflationOrbit
import Mathlib.Tactic.TypeStar

/-!
# Descent of Local-to-Global Splitting Maps Along Coinflation

For a tower `F ⊆ M ⊆ L` of finite Galois extensions of number fields and finite places
`w_L ∣ w_M ∣ v`, given a global coinflation map `Coinf : 𝔒_L → 𝔒_M` (equivariant along
`Gal(L/F) → Gal(M/F)`, compatible with projections to the augmentation ideals and with
extension of idele classes via orbit sums) and a local-to-global splitting map
`ψ_L : V_{w_L} ⟶ Res_{D_{w_L}}(𝔒_L)`, `rwCoinf_descend_localSplittingMap` descends `Coinf ∘ ψ_L`
along the local coinflation `π : V_{w_L} → V_{w_M}` to a local-to-global splitting map
`ψ_M : V_{w_M} ⟶ Res_{D_{w_M}}(𝔒_M)` satisfying the `incl` and `proj` compatibilities.
-/

@[expose] public section

noncomputable section

open CategoryTheory NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

private def rwCoinf_addHom_toIntLinearMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (mA : Module ℤ A) (mB : Module ℤ B) (f : A →+ B) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A B _ _ mA mB :=
  { toAddHom := f.toAddHom
    map_smul' := fun r x ↦ by
      cases Subsingleton.elim mA (AddCommGroup.toIntModule A)
      cases Subsingleton.elim mB (AddCommGroup.toIntModule B)
      exact f.map_zsmul r x }

variable {F M L : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field L]
  [NumberField L] [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]
  [IsGalois F M] [IsGalois F L]
  (v : HeightOneSpectrum (𝓞 F)) (wM : HeightOneSpectrum (𝓞 M))
  (wL : HeightOneSpectrum (𝓞 L)) [wM.asIdeal.LiesOver v.asIdeal]
  [wL.asIdeal.LiesOver wM.asIdeal] [wL.asIdeal.LiesOver v.asIdeal]

/-- **Descent of a local-to-global splitting map** along a compatible global coinflation
`Coinf : 𝔒_L → 𝔒_M` and the local coinflation `π : V_{w_L} → V_{w_M}`. -/
theorem rwCoinf_descend_localSplittingMap
    (Coinf : (globalSplittingModule F L).V →+ (globalSplittingModule F M).V)
    (hC_eq : ∀ g y, Coinf ((globalSplittingModule F L).ρ g y) =
      (globalSplittingModule F M).ρ (AlgEquiv.restrictNormalHom M g) (Coinf y))
    (hC_proj : ∀ y, (Rep.augmentationι ℤ (GalG F M)).hom
        ((Rep.splittingModuleProj (ideleClassRep F M) (globalFundamentalClass F M)).hom (Coinf y)) =
      MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom M) ((Rep.augmentationι ℤ (GalG F L)).hom
        ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y)))
    (hC_ext : ∀ y (c : IdeleClassGroup (𝓞 M) M),
      (∑ σ : L ≃ₐ[M] L, (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F σ) y) =
        (Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)).hom
          (Additive.ofMul (ideleClassExtension M L c)) →
      Coinf y = (Rep.splittingModuleIncl (ideleClassRep F M) (globalFundamentalClass F M)).hom
        (Additive.ofMul c))
    (ψL : Rep.res (decompositionHom v wL) (localSplittingModule (F := F) (H := L) v wL) ⟶
      Rep.res (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype (globalSplittingModule F L))
    (hψL_incl : (Rep.resFunctor (decompositionHom v wL)).map
        (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := L) v wL)
          (localFundamentalClass (F := F) (H := L) v wL)) ≫ ψL =
      localUnitsToIdeleClass (F := F) (H := L) v wL ≫
        (Rep.resFunctor (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype).map
          (Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)))
    (hψL_proj : ψL ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype).map
        (Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)) =
      (Rep.resFunctor (decompositionHom v wL)).map
        (Rep.splittingModuleProj (localUnitsRep (F := F) (H := L) v wL)
          (localFundamentalClass (F := F) (H := L) v wL)) ≫
      resAugIdealMapOfBijective (decompositionHom v wL)
        ⟨decompositionHom_injective v wL, decompositionHom_surjective v wL⟩
        (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype) :
    ∃ (ψM : Rep.res (decompositionHom v wM) (localSplittingModule (F := F) (H := M) v wM) ⟶
        Rep.res (MulAction.stabilizer (GalG F M) wM.asIdeal).subtype (globalSplittingModule F M))
      (π : (localSplittingModule (F := F) (H := L) v wL).V →+
        (localSplittingModule (F := F) (H := M) v wM).V),
      Function.Surjective π ∧
      (∀ x, ψM.hom (π x) = Coinf (ψL.hom x)) ∧
      ((Rep.resFunctor (decompositionHom v wM)).map
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := M) v wM)
            (localFundamentalClass (F := F) (H := M) v wM)) ≫ ψM =
        localUnitsToIdeleClass (F := F) (H := M) v wM ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F M) wM.asIdeal).subtype).map
            (Rep.splittingModuleIncl (ideleClassRep F M) (globalFundamentalClass F M))) ∧
      (ψM ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F M) wM.asIdeal).subtype).map
          (Rep.splittingModuleProj (ideleClassRep F M) (globalFundamentalClass F M)) =
        (Rep.resFunctor (decompositionHom v wM)).map
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := M) v wM)
            (localFundamentalClass (F := F) (H := M) v wM)) ≫
        resAugIdealMapOfBijective (decompositionHom v wM)
          ⟨decompositionHom_injective v wM, decompositionHom_surjective v wM⟩
          (MulAction.stabilizer (GalG F M) wM.asIdeal).subtype) := by
  classical
  have : FiniteDimensional (wM.adicCompletion M) (wL.adicCompletion L) :=
    FiniteDimensional.right (v.adicCompletion F) (wM.adicCompletion M) (wL.adicCompletion L)
  obtain ⟨π₀, hπ_eq₀, hπ_surj₀, hπ_ker₀, hπ_proj₀, -, hπ_lift₀⟩ :=
    tateCoinf_exists_localCoinflation (Kv := v.adicCompletion F) (M := wM.adicCompletion M)
      (L := wL.adicCompletion L) (localClassFormation (v.adicCompletion F))
  let π : (localSplittingModule (F := F) (H := L) v wL).V →+
      (localSplittingModule (F := F) (H := M) v wM).V := π₀
  have hπ_eq : ∀ (g : wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)
      (x : (localSplittingModule (F := F) (H := L) v wL).V),
      π ((localSplittingModule (F := F) (H := L) v wL).ρ g x) =
        (localSplittingModule (F := F) (H := M) v wM).ρ
          (AlgEquiv.restrictNormalHom (wM.adicCompletion M) g) (π x) := hπ_eq₀
  have hπ_surj : Function.Surjective π := hπ_surj₀
  have hπ_ker : ∀ x : (localSplittingModule (F := F) (H := L) v wL).V, π x = 0 →
      x ∈ AddSubgroup.closure {z | ∃ n : wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L,
        AlgEquiv.restrictNormalHom (wM.adicCompletion M) n = 1 ∧
        ∃ y, z = (localSplittingModule (F := F) (H := L) v wL).ρ n y - y} := hπ_ker₀
  have hπ_proj : ∀ x : (localSplittingModule (F := F) (H := L) v wL).V,
      (Rep.augmentationι ℤ (wM.adicCompletion M ≃ₐ[v.adicCompletion F] wM.adicCompletion M)).hom
          ((Rep.splittingModuleProj (localUnitsRep (F := F) (H := M) v wM)
            (localFundamentalClass (F := F) (H := M) v wM)).hom (π x)) =
        MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom (wM.adicCompletion M))
          ((Rep.augmentationι ℤ (wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)).hom
            ((Rep.splittingModuleProj (localUnitsRep (F := F) (H := L) v wL)
              (localFundamentalClass (F := F) (H := L) v wL)).hom x)) := hπ_proj₀
  have hπ_lift : ∀ u : (wM.adicCompletion M)ˣ,
      ∃ x : (localSplittingModule (F := F) (H := L) v wL).V,
        π x = (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := M) v wM)
            (localFundamentalClass (F := F) (H := M) v wM)).hom
          ((Rep.toAdditive (M := wM.adicCompletion M ≃ₐ[v.adicCompletion F] wM.adicCompletion M)
            (G := (wM.adicCompletion M)ˣ)).symm (Additive.ofMul u)) ∧
        (∑ n : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L,
          (localSplittingModule (F := F) (H := L) v wL).ρ
            (AlgEquiv.restrictScalars (v.adicCompletion F) n) x) =
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := L) v wL)
            (localFundamentalClass (F := F) (H := L) v wL)).hom
          ((Rep.toAdditive (M := wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)
            (G := (wL.adicCompletion L)ˣ)).symm
            (Additive.ofMul (Units.map (algebraMap (wM.adicCompletion M) (wL.adicCompletion L) : _ →* _) u))) :=
    hπ_lift₀
  let Fcomp : (localSplittingModule (F := F) (H := L) v wL).V →+ (globalSplittingModule F M).V :=
    Coinf.comp ψL.hom.toAddMonoidHom
  have hker : ∀ x, π x = 0 → Fcomp x = 0 := fun x hx ↦ by
    refine AddSubgroup.closure_induction
      (p := fun z _ ↦ Fcomp z = 0) ?_ (map_zero Fcomp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ ha ↦ by rw [map_neg, ha, neg_zero]) (hπ_ker x hx)
    rintro _ ⟨n, hn, y, rfl⟩
    let d := (decompositionEquiv v wL).symm n
    have hd : decompositionHom v wL d = n := by
      rw [← coe_decompositionEquiv]; exact (decompositionEquiv v wL).apply_symm_apply n
    have hres : rwCoinfResStab v wM wL d = 1 := (decompositionEquiv v wM).injective (by
      rw [coe_decompositionEquiv, rwCoinfResStab_decompositionHom, hd, hn, map_one])
    have hdM : AlgEquiv.restrictNormalHom M (d : GalG F L) = 1 := by
      rw [← coe_rwCoinfResStab v wM wL d, hres]; rfl
    change Coinf (ψL.hom ((localSplittingModule (F := F) (H := L) v wL).ρ n y - y)) = 0
    rw [map_sub, map_sub, ← hd]
    have hc := Rep.hom_comm_apply ψL d y
    change ψL.hom ((localSplittingModule v wL).ρ (decompositionHom v wL d) y) =
      (globalSplittingModule F L).ρ d.1 (ψL.hom y) at hc
    rw [hc, hC_eq, hdM, map_one]
    exact sub_self _
  have hπ_surj' := hπ_surj
  choose sec hsec using hπ_surj'
  have hdesc : ∀ x, Fcomp (sec (π x)) = Fcomp x := fun x ↦
    sub_eq_zero.mp ((map_sub Fcomp _ _).symm.trans (hker _ (by rw [map_sub π, hsec, sub_self])))
  let ψM_add : (localSplittingModule (F := F) (H := M) v wM).V →+ (globalSplittingModule F M).V :=
    { toFun := fun y ↦ Fcomp (sec y)
      map_zero' := by rw [← map_zero π, hdesc, map_zero]
      map_add' := fun y₁ y₂ ↦ by
        rw [← hsec y₁, ← hsec y₂, ← map_add π, hdesc, hdesc, hdesc, map_add] }
  have hψM_π (x : (localSplittingModule (F := F) (H := L) v wL).V) :
      ψM_add (π x) = Coinf (ψL.hom x) := hdesc x
  let ψM_lin : (localSplittingModule (F := F) (H := M) v wM).V →ₗ[ℤ]
      (globalSplittingModule F M).V :=
    rwCoinf_addHom_toIntLinearMap (localSplittingModule (F := F) (H := M) v wM).hV2
      (globalSplittingModule F M).hV2 ψM_add
  let ψM : Rep.res (decompositionHom v wM) (localSplittingModule (F := F) (H := M) v wM) ⟶
      Rep.res (MulAction.stabilizer (GalG F M) wM.asIdeal).subtype (globalSplittingModule F M) :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ ψM_lin
      fun dM y ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj y
        obtain ⟨dL, hdL⟩ := rwCoinfResStab_surjective v wM wL dM
        have hd_loc : decompositionHom v wM dM =
            AlgEquiv.restrictNormalHom (wM.adicCompletion M) (decompositionHom v wL dL) := by
          rw [← hdL, rwCoinfResStab_decompositionHom]
        have hd_glob : (dM : GalG F M) = AlgEquiv.restrictNormalHom M (dL : GalG F L) := by
          rw [← hdL, coe_rwCoinfResStab]
        change ψM_add ((localSplittingModule v wM).ρ (decompositionHom v wM dM) (π x)) =
          (globalSplittingModule F M).ρ dM.1 (ψM_add (π x))
        rw [hd_loc, ← hπ_eq, hψM_π, hψM_π]
        have hc := Rep.hom_comm_apply ψL dL x
        change ψL.hom ((localSplittingModule v wL).ρ (decompositionHom v wL dL) x) =
          (globalSplittingModule F L).ρ dL.1 (ψL.hom x) at hc
        rw [hc, hC_eq, ← hd_glob]
  refine ⟨ψM, π, hπ_surj, fun x ↦ hψM_π x, ?_, ?_⟩
  · ext a
    set u : (wM.adicCompletion M)ˣ :=
      (Rep.toAdditive (M := wM.adicCompletion M ≃ₐ[v.adicCompletion F] wM.adicCompletion M)
        (G := (wM.adicCompletion M)ˣ) a).toMul
    have ha : a = (Rep.toAdditive
        (M := wM.adicCompletion M ≃ₐ[v.adicCompletion F] wM.adicCompletion M)
        (G := (wM.adicCompletion M)ˣ)).symm (Additive.ofMul u) := rfl
    obtain ⟨x, hxπ, hxsum⟩ := hπ_lift u
    have hsum := rwCoinf_orbitSum v wM wL ψL hψL_incl x u hxsum
    have hC := hC_ext (ψL.hom x) (IdeleClassGroup.ofAdicCompletion (𝓞 M) M wM u) hsum
    change ψM_add ((Rep.splittingModuleIncl (localUnitsRep (F := F) (H := M) v wM)
        (localFundamentalClass (F := F) (H := M) v wM)).hom a) =
      (Rep.splittingModuleIncl (ideleClassRep F M) (globalFundamentalClass F M)).hom
        ((localUnitsToIdeleClass v wM).hom a)
    rw [ha, ← hxπ, hψM_π, hC]
    congr 1
    change Additive.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 M) M wM u) =
      (idelesToIdeleClass F M).hom ((localUnitsToIdeles v wM).hom _)
    rw [IdeleClassGroup.ofAdicCompletion_apply]
    exact (idelesToIdeleClass_hom_apply (K := F) (L := M) _).symm
  · ext y
    obtain ⟨x, rfl⟩ := hπ_surj y
    apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ (GalG F M)
    change (Rep.augmentationι ℤ (GalG F M)).hom ((Rep.splittingModuleProj _ _).hom (ψM_add (π x))) =
      (Rep.augmentationι ℤ (GalG F M)).hom
        ((resAugIdealMapOfBijective (decompositionHom v wM) _ _).hom
          ((Rep.splittingModuleProj _ _).hom (π x)))
    rw [hψM_π, hC_proj]
    have hpL := ConcreteCategory.congr_hom hψL_proj x
    change (Rep.splittingModuleProj _ _).hom (ψL.hom x) =
      (resAugIdealMapOfBijective (decompositionHom v wL) _ _).hom
        ((Rep.splittingModuleProj _ _).hom x) at hpL
    rw [hpL]
    change MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom M)
        ((Rep.augmentationι ℤ (GalG F L)).hom ((augIdealMap (k := ℤ) _).hom _)) =
      (Rep.augmentationι ℤ (GalG F M)).hom ((augIdealMap (k := ℤ) _).hom _)
    rw [tateCoinf_augIdealMap_apply, tateCoinf_augIdealMap_apply, hπ_proj,
      tateCoinf_mapDomain_mapDomain', tateCoinf_mapDomain_mapDomain']
    congr 1
    funext γ
    change AlgEquiv.restrictNormalHom M
        ((MulEquiv.ofBijective (decompositionHom v wL) _).symm γ : GalG F L) =
      ((MulEquiv.ofBijective (decompositionHom v wM) _).symm
        (AlgEquiv.restrictNormalHom (wM.adicCompletion M) γ) : GalG F M)
    have h1 : (MulEquiv.ofBijective (decompositionHom v wL)
        ⟨decompositionHom_injective v wL, decompositionHom_surjective v wL⟩).symm γ =
        (decompositionEquiv v wL).symm γ := (decompositionEquiv v wL).injective (by
      rw [MulEquiv.apply_symm_apply, coe_decompositionEquiv]
      exact (MulEquiv.ofBijective (decompositionHom v wL) _).apply_symm_apply γ)
    have h2 : (MulEquiv.ofBijective (decompositionHom v wM)
        ⟨decompositionHom_injective v wM, decompositionHom_surjective v wM⟩).symm
          (AlgEquiv.restrictNormalHom (wM.adicCompletion M) γ) =
        (decompositionEquiv v wM).symm
          (AlgEquiv.restrictNormalHom (wM.adicCompletion M) γ) := (decompositionEquiv v wM).injective (by
      rw [MulEquiv.apply_symm_apply, coe_decompositionEquiv]
      exact (MulEquiv.ofBijective (decompositionHom v wM) _).apply_symm_apply _)
    rw [h1, h2, ← coe_rwCoinfResStab v wM wL]
    congr 1
    exact (decompositionEquiv v wM).injective (by
      rw [coe_decompositionEquiv, rwCoinfResStab_decompositionHom, ← coe_decompositionEquiv v wL,
        MulEquiv.apply_symm_apply, ← coe_decompositionEquiv v wM, MulEquiv.apply_symm_apply])

end Lib.BrumerStark.RitterWeiss
