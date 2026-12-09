module

public import Lib.BrumerStark.RitterWeiss.CoinflationPlaces
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

/-!
# Orbit sums of local-to-global splitting maps (coinflation glue)

For a tower `F ⊆ M ⊆ L` of Galois extensions, places `w_L ∣ w_M ∣ v` and a local-to-global
splitting map `ψ_L : V_{w_L} ⟶ 𝔒_L`:

* `rwCoinf_sum_stabilizer`: the sum over the decomposition group of `w_L` in `Gal(L/M)` of the
  translates of `ψ_L x` is `ψ_L` of the sum over `Gal(L_{w_L}/M_{w_M})`.
* `rwCoinf_orbitSum`: if moreover `∑_{Gal(L_w/M_w)} x = incl(u)` for `u ∈ M_{w_M}ˣ`, then
  `∑_{Gal(L/M)} σ ψ_L(x) = incl(ext_{L/M}(u_{w_M}))`.
-/

@[expose] public section

noncomputable section

open CategoryTheory NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable {F M L : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field L]
  [NumberField L] [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]
  [IsGalois F M] [IsGalois F L]
  (v : HeightOneSpectrum (𝓞 F)) (wM : HeightOneSpectrum (𝓞 M))
  (wL : HeightOneSpectrum (𝓞 L)) [wM.asIdeal.LiesOver v.asIdeal]
  [wL.asIdeal.LiesOver wM.asIdeal] [wL.asIdeal.LiesOver v.asIdeal]

/-- Elements of `Gal(L/M)` restrict trivially to `M`. -/
theorem rwCoinf_restrictNormalHom_restrictScalars {K₀ M₀ L₀ : Type} [Field K₀] [Field M₀] [Field L₀]
    [Algebra K₀ M₀] [Algebra M₀ L₀] [Algebra K₀ L₀] [IsScalarTower K₀ M₀ L₀] [Normal K₀ M₀]
    (σ : L₀ ≃ₐ[M₀] L₀) : AlgEquiv.restrictNormalHom M₀ (AlgEquiv.restrictScalars K₀ σ) = 1 := by
  ext k; apply (algebraMap M₀ L₀).injective
  rw [AlgEquiv.one_apply, ← σ.commutes k]
  exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars K₀ σ) M₀ k

/-- An `F`-automorphism restricting trivially to `M` is `M`-linear. -/
theorem rwCoinf_fix_of_restrictNormalHom_eq_one {K₀ M₀ L₀ : Type} [Field K₀] [Field M₀] [Field L₀]
    [Algebra K₀ M₀] [Algebra M₀ L₀] [Algebra K₀ L₀] [IsScalarTower K₀ M₀ L₀] [Normal K₀ M₀]
    (g : L₀ ≃ₐ[K₀] L₀) (hg : AlgEquiv.restrictNormalHom M₀ g = 1) (k : M₀) :
    g (algebraMap M₀ L₀ k) = algebraMap M₀ L₀ k := by
  rw [← AlgEquiv.restrictNormal_commutes]
  exact congrArg (algebraMap M₀ L₀) (DFunLike.congr_fun hg k)

/-- The decomposition group of `w_L` in `Gal(L/M)` sums like `Gal(L_{w_L}/M_{w_M})`. -/
theorem rwCoinf_sum_stabilizer
    (ψL : Rep.res (decompositionHom v wL) (localSplittingModule (F := F) (H := L) v wL) ⟶
      Rep.res (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype (globalSplittingModule F L))
    (x : (localSplittingModule (F := F) (H := L) v wL).V) :
    (∑ n : MulAction.stabilizer (L ≃ₐ[M] L) wL.asIdeal,
        (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F n.1) (ψL.hom x)) =
      ψL.hom (∑ m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L,
        (localSplittingModule (F := F) (H := L) v wL).ρ
          (AlgEquiv.restrictScalars (v.adicCompletion F) m) x) := by
  classical
  let dm (m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L) :
      MulAction.stabilizer (GalG F L) wL.asIdeal :=
    (decompositionEquiv v wL).symm (AlgEquiv.restrictScalars (v.adicCompletion F) m)
  have hdm (m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L) :
      decompositionHom v wL (dm m) = AlgEquiv.restrictScalars (v.adicCompletion F) m := by
    rw [← coe_decompositionEquiv]; exact (decompositionEquiv v wL).apply_symm_apply _
  have hres (m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L) :
      AlgEquiv.restrictNormalHom M ((dm m : GalG F L)) = 1 := by
    rw [← coe_rwCoinfResStab v wM wL]
    have h1 : rwCoinfResStab v wM wL (dm m) = 1 := (decompositionEquiv v wM).injective (by
      rw [coe_decompositionEquiv, rwCoinfResStab_decompositionHom, hdm, map_one,
        rwCoinf_restrictNormalHom_restrictScalars])
    rw [h1]; rfl
  have hmem (m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L) :
      AlgEquiv.ofRingEquiv (f := (dm m : GalG F L).toRingEquiv)
        (rwCoinf_fix_of_restrictNormalHom_eq_one _ (hres m)) ∈
        MulAction.stabilizer (L ≃ₐ[M] L) wL.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, ← AlgEquiv.restrictScalars_smul_ideal (R := F)]
    exact (dm m).2
  let j (m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L) :
      MulAction.stabilizer (L ≃ₐ[M] L) wL.asIdeal := ⟨_, hmem m⟩
  have hj : Function.Bijective j := by
    refine ⟨fun m m' h ↦ AlgEquiv.restrictScalars_injective (v.adicCompletion F)
      ((decompositionEquiv v wL).symm.injective (Subtype.ext ?_)), fun n ↦ ?_⟩
    · exact AlgEquiv.ext fun y ↦ DFunLike.congr_fun (congrArg Subtype.val h) y
    · let d : MulAction.stabilizer (GalG F L) wL.asIdeal :=
        ⟨AlgEquiv.restrictScalars F n.1, by
          rw [MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalars_smul_ideal]; exact n.2⟩
      have hd : rwCoinfResStab v wM wL d = 1 := Subtype.ext (by
        rw [coe_rwCoinfResStab]; exact rwCoinf_restrictNormalHom_restrictScalars n.1)
      have hg : AlgEquiv.restrictNormalHom (wM.adicCompletion M) (decompositionHom v wL d) = 1 := by
        rw [← rwCoinfResStab_decompositionHom, hd, map_one]
      refine ⟨AlgEquiv.ofRingEquiv (f := (decompositionHom v wL d).toRingEquiv)
        (rwCoinf_fix_of_restrictNormalHom_eq_one _ hg), Subtype.ext ?_⟩
      have hdd : dm (AlgEquiv.ofRingEquiv (f := (decompositionHom v wL d).toRingEquiv)
          (rwCoinf_fix_of_restrictNormalHom_eq_one _ hg)) = d := by
        change (decompositionEquiv v wL).symm _ = d
        rw [MulEquiv.symm_apply_eq, coe_decompositionEquiv]; ext; rfl
      ext y
      change (dm _ : GalG F L) y = n.1 y
      rw [hdd]; rfl
  rw [map_sum]
  refine (Fintype.sum_bijective j hj _ _ fun m ↦ ?_).symm
  have hc := Rep.hom_comm_apply ψL (dm m) x
  change ψL.hom ((localSplittingModule v wL).ρ (decompositionHom v wL (dm m)) x) =
    (globalSplittingModule F L).ρ (dm m : GalG F L) (ψL.hom x) at hc
  rw [hdm] at hc
  rw [hc]; rfl

/-- **Orbit sum of a local-to-global splitting map.** -/
theorem rwCoinf_orbitSum
    (ψL : Rep.res (decompositionHom v wL) (localSplittingModule (F := F) (H := L) v wL) ⟶
      Rep.res (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype (globalSplittingModule F L))
    (hψL_incl : (Rep.resFunctor (decompositionHom v wL)).map
        (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := L) v wL)
          (localFundamentalClass (F := F) (H := L) v wL)) ≫ ψL =
      localUnitsToIdeleClass (F := F) (H := L) v wL ≫
        (Rep.resFunctor (MulAction.stabilizer (GalG F L) wL.asIdeal).subtype).map
          (Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)))
    (x : (localSplittingModule (F := F) (H := L) v wL).V) (u : (wM.adicCompletion M)ˣ)
    (hx : (∑ m : wL.adicCompletion L ≃ₐ[wM.adicCompletion M] wL.adicCompletion L,
        (localSplittingModule (F := F) (H := L) v wL).ρ
          (AlgEquiv.restrictScalars (v.adicCompletion F) m) x) =
      (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := L) v wL)
        (localFundamentalClass (F := F) (H := L) v wL)).hom
          (Rep.toAdditive.symm (Additive.ofMul
            (Units.map (algebraMap (wM.adicCompletion M) (wL.adicCompletion L) : _ →* _) u)))) :
    (∑ σ : L ≃ₐ[M] L, (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F σ) (ψL.hom x)) =
      (Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)).hom
        (Additive.ofMul (ideleClassExtension M L (IdeleClassGroup.ofAdicCompletion (𝓞 M) M wM u))) := by
  classical
  have : IsGalois M L := IsGalois.tower_top_of_isGalois F M L
  let P := {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver wM.asIdeal}
  let _ : Fintype P := Fintype.ofFinite _
  have hlies (σ : L ≃ₐ[M] L) : (σ • wL).asIdeal.LiesOver wM.asIdeal :=
    ⟨by
      rw [asIdeal_smul, Ideal.under_smul (𝓞 M) wL.asIdeal σ]
      exact Ideal.LiesOver.over⟩
  let pt : (L ≃ₐ[M] L) → P := fun σ ↦ ⟨σ • wL, hlies σ⟩
  let incl := Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)
  have hp (t : Finset P) (g : P → IdeleClassGroup (𝓞 L) L) :
      incl.hom (Additive.ofMul (∏ w ∈ t, g w : IdeleClassGroup (𝓞 L) L)) =
        ∑ w ∈ t, incl.hom (Additive.ofMul (g w : IdeleClassGroup (𝓞 L) L)) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact map_zero incl.hom
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]; exact map_add incl.hom _ _
  rw [ideleClassExtension_ofAdicCompletion, finprod_eq_prod_of_fintype]
  rw [hp, ← Finset.sum_fiberwise Finset.univ pt]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have : w.1.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w.1.asIdeal wM.asIdeal v.asIdeal
  have : w.1.asIdeal.LiesOver wM.asIdeal := w.2
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup wM.asIdeal wL.asIdeal w.1.asIdeal
    (L ≃ₐ[M] L)
  rw [Finset.sum_subtype _ (fun σ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
  have hfib : Function.Bijective (fun n : MulAction.stabilizer (L ≃ₐ[M] L) wL.asIdeal ↦
      (⟨τ * n.1, Subtype.ext (HeightOneSpectrum.ext (by
        rw [asIdeal_smul, mul_smul, MulAction.mem_stabilizer_iff.mp n.2, hτ]))⟩ :
        {σ // pt σ = w})) := by
    refine ⟨fun n n' h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h)), fun σ ↦ ?_⟩
    have hσ : σ.1 • wL.asIdeal = w.1.asIdeal := by
      have h0 := congrArg HeightOneSpectrum.asIdeal (congrArg Subtype.val σ.2)
      change (σ.1 • wL).asIdeal = _ at h0
      rwa [asIdeal_smul] at h0
    refine ⟨⟨τ⁻¹ * σ.1, MulAction.mem_stabilizer_iff.mpr ?_⟩, Subtype.ext (mul_inv_cancel_left _ _)⟩
    rw [mul_smul, hσ, ← hτ, inv_smul_smul]
  rw [← Fintype.sum_bijective _ hfib
    (fun n ↦ (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F τ)
      ((globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F n.1) (ψL.hom x))) _
    (fun n ↦ by
      change _ = (globalSplittingModule F L).ρ
        (AlgEquiv.restrictScalars F τ * AlgEquiv.restrictScalars F n.1) _
      rw [map_mul]; rfl)]
  rw [← map_sum, rwCoinf_sum_stabilizer v wM wL ψL x, hx]
  have hinc := ConcreteCategory.congr_hom hψL_incl ((Rep.toAdditive
    (M := wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)).symm (Additive.ofMul
    (Units.map (algebraMap (wM.adicCompletion M) (wL.adicCompletion L) : _ →* _) u)))
  change ψL.hom ((Rep.splittingModuleIncl _ _).hom _) =
    incl.hom ((localUnitsToIdeleClass v wL).hom _) at hinc
  rw [hinc, ← Rep.hom_comm_apply]
  congr 1
  have hτ' : w.1.asIdeal = AlgEquiv.restrictScalars F τ • wL.asIdeal := by
    rw [AlgEquiv.restrictScalars_smul_ideal, hτ]
  have hloc : (localUnitsToIdeleClass (F := F) (H := L) v wL).hom
      ((Rep.toAdditive (M := wL.adicCompletion L ≃ₐ[v.adicCompletion F] wL.adicCompletion L)
        (G := (wL.adicCompletion L)ˣ)).symm
        (Additive.ofMul (Units.map (algebraMap (wM.adicCompletion M) (wL.adicCompletion L) : _ →* _) u))) =
      Additive.ofMul ((IdeleGroup.ofAdicCompletion (𝓞 L) L wL
        (Units.map (algebraMap (wM.adicCompletion M) (wL.adicCompletion L) : _ →* _) u) :
          IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) := by
    change (idelesToIdeleClass F L).hom ((localUnitsToIdeles v wL).hom _) = _
    exact (idelesToIdeleClass_hom_apply (K := F) (L := L) _).trans rfl
  rw [hloc, Rep.ofMulDistribMulAction_ρ_apply_apply, IdeleClassGroup.ofAdicCompletion_apply]
  refine congrArg Additive.ofMul ?_
  change ((AlgEquiv.restrictScalars F τ • IdeleGroup.ofAdicCompletion (𝓞 L) L wL _ :
      IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) = _
  rw [rwCoinf_ofAdicCompletion_smul v (AlgEquiv.restrictScalars F τ) hτ']
  congr 2
  apply Units.ext
  change completionCongr v (AlgEquiv.restrictScalars F τ) hτ'
      (algebraMap (wM.adicCompletion M) (wL.adicCompletion L) (u : wM.adicCompletion M)) =
    adicCompletionExtension M L wM w.1 (u : wM.adicCompletion M)
  rw [algebraMap_adicCompletionExtensionAlgebra]
  exact rwCoinf_completionCongr_adicCompletionExtension v wM τ hτ' (u : wM.adicCompletion M)

end Lib.BrumerStark.RitterWeiss
