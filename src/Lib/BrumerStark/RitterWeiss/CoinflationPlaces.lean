module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

/-!
# Places and completions in a tower `F ⊆ M ⊆ L` (coinflation glue)

* `rwCoinf_ofAdicCompletion_smul`: `σ • ofAdicCompletion w x = ofAdicCompletion w' (σ_w x)` for
  `w' = σ • w`, with `σ_w = completionCongr v σ`.
* `rwCoinf_completionCongr_adicCompletionExtension`: `completionCongr` of `τ ∈ Gal(L/M)` commutes
  with the completion maps `M_{w_M} → L_w`.
* `rwCoinfResStab`: restriction `D_{w_L} → D_{w_M}` of decomposition groups, compatible with
  `decompositionHom` (`rwCoinfResStab_decompositionHom`) and with restriction `Gal(L/F) → Gal(M/F)`
  (`coe_rwCoinfResStab`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

section Smul

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- **The Galois action moves local ideles**: `σ • ofAdicCompletion w x` is the local idele at
`w' = σ • w` of the transport of `x` along `completionCongr v σ`. -/
theorem rwCoinf_ofAdicCompletion_smul (v : HeightOneSpectrum (𝓞 F)) (σ : L ≃ₐ[F] L)
    {w w' : HeightOneSpectrum (𝓞 L)} [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
    (h : w'.asIdeal = σ • w.asIdeal) (x : (w.adicCompletion L)ˣ) :
    σ • IdeleGroup.ofAdicCompletion (𝓞 L) L w x =
      IdeleGroup.ofAdicCompletion (𝓞 L) L w'
        (Units.map (completionCongr v σ h : w.adicCompletion L →* w'.adicCompletion L) x) := by
  refine NumberField.IdeleGroup.ext (fun u ↦ Units.ext ?_) (fun w'' ↦ Units.ext ?_)
  · have h1 : (IdeleGroup.ofAdicCompletion (𝓞 L) L w x : AdeleRing (𝓞 L) L).1 = 1 :=
      funext fun u' ↦ by rw [← InfinitePlace.coe_ideleInfiniteCoord u',
        InfinitePlace.ideleInfiniteCoord_ofAdicCompletion u' w x, Units.val_one]; rfl
    rw [InfinitePlace.coe_ideleInfiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_fst, h1, map_one, Pi.one_apply,
      InfinitePlace.ideleInfiniteCoord_ofAdicCompletion u w' _, Units.val_one]
  · let w₀ : HeightOneSpectrum (𝓞 L) := σ⁻¹ • w''
    have hw₀ : w''.asIdeal = σ • w₀.asIdeal := by
      rw [← asIdeal_smul, smul_inv_smul]
    have hval : ∀ z, w''.valuation L (σ.toRingEquiv z) = w₀.valuation L z :=
      valuation_apply_eq_of_asIdeal_eq_smul σ hw₀
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_snd, GlobalNumberFields.finiteAdeleGaloisAction_apply,
      GlobalNumberFields.finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv hval,
      HeightOneSpectrum.coe_ideleFiniteCoord]
    by_cases hw : w'' = w'
    · subst hw
      have hw₀w : w₀ = w := HeightOneSpectrum.ext (by
        rw [asIdeal_smul, h, inv_smul_smul])
      have hsub : ∀ (u : HeightOneSpectrum (𝓞 L)) (hu : u = w)
          (hu' : ∀ z, w''.valuation L (σ.toRingEquiv z) = u.valuation L z),
          HeightOneSpectrum.adicCompletionCongr u w'' σ.toRingEquiv hu'
            ((IdeleGroup.ofAdicCompletion (𝓞 L) L w x : AdeleRing (𝓞 L) L).2 u) =
            completionCongr v σ h (x : w.adicCompletion L) := by
        intro u hu hu'; subst hu
        rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
          HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
        exact congrFun (congrArg DFunLike.coe (HeightOneSpectrum.eq_completionCongr_of_continuous
          (v := v) σ h (f := (u.adicCompletionCongr w'' σ.toRingEquiv hu').toRingHom)
          (HeightOneSpectrum.continuous_adicCompletionCongr _)
          (HeightOneSpectrum.adicCompletionCongr_algebraMap _))) _
      rw [hsub w₀ hw₀w hval, ← HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      rfl
    · have hw₀ne : w₀ ≠ w := fun h' ↦ hw (HeightOneSpectrum.ext <| by
        rw [hw₀, h', h])
      rw [← HeightOneSpectrum.coe_ideleFiniteCoord w₀,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w₀ hw₀ne, Units.val_one,
        map_one, ← HeightOneSpectrum.coe_ideleFiniteCoord w'',
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w'' hw, Units.val_one]

end Smul

section Tower

variable {F M L : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field L]
  [NumberField L] [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]

/-- The completions `F_v ⊆ M_{w_M} ⊆ L_{w_L}` form a scalar tower. -/
instance rwCoinf_isScalarTower_completion {v : HeightOneSpectrum (𝓞 F)}
    {wM : HeightOneSpectrum (𝓞 M)} {wL : HeightOneSpectrum (𝓞 L)} [wM.asIdeal.LiesOver v.asIdeal]
    [wL.asIdeal.LiesOver wM.asIdeal] [wL.asIdeal.LiesOver v.asIdeal] :
    IsScalarTower (v.adicCompletion F) (wM.adicCompletion M) (wL.adicCompletion L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_eq_completionAlgHom, algebraMap_eq_completionAlgHom,
      algebraMap_eq_completionAlgHom]
    exact (DFunLike.congr_fun (completionAlgHom_comp v wM wL) x).symm

variable (v : HeightOneSpectrum (𝓞 F)) (wM : HeightOneSpectrum (𝓞 M))
  (wL : HeightOneSpectrum (𝓞 L)) [wM.asIdeal.LiesOver v.asIdeal]
  [wL.asIdeal.LiesOver wM.asIdeal] [wL.asIdeal.LiesOver v.asIdeal]

/-- The two routes `M → L_{w_L}` agree. -/
theorem rwCoinf_algebraMap_completion_tower (m : M) :
    algebraMap (wM.adicCompletion M) (wL.adicCompletion L) (algebraMap M (wM.adicCompletion M) m) =
      algebraMap L (wL.adicCompletion L) (algebraMap M L m) := by
  rw [algebraMap_adicCompletionExtensionAlgebra]
  exact HeightOneSpectrum.adicCompletionExtension_coe M L wM wL m

omit [wM.asIdeal.LiesOver v.asIdeal] [wL.asIdeal.LiesOver wM.asIdeal] in
/-- `completionCongr` of `τ ∈ Gal(L/M)` commutes with the completion maps `M_{w_M} → L_w`. -/
theorem rwCoinf_completionCongr_adicCompletionExtension (τ : L ≃ₐ[M] L)
    {w w' : HeightOneSpectrum (𝓞 L)} [w.asIdeal.LiesOver wM.asIdeal]
    [w'.asIdeal.LiesOver wM.asIdeal] [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
    (h : w'.asIdeal = AlgEquiv.restrictScalars F τ • w.asIdeal) (u : wM.adicCompletion M) :
    completionCongr v (AlgEquiv.restrictScalars F τ) h (adicCompletionExtension M L wM w u) =
      adicCompletionExtension M L wM w' u := by
  have hf := wM.eq_adicCompletionExtension_of_continuous M L w'
    (f := (completionCongr v (AlgEquiv.restrictScalars F τ) h).toRingEquiv.toRingHom.comp
      (adicCompletionExtension M L wM w))
    ((continuous_completionCongr v _ h).comp (continuous_adicCompletionExtension M L wM w))
    (fun m ↦ by
      rw [RingHom.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]
      change completionCongr v _ h (algebraMap L (w.adicCompletion L) (algebraMap M L m)) = _
      rw [completionCongr_algebraMap, AlgEquiv.restrictScalars_apply, τ.commutes]; rfl)
  exact RingHom.congr_fun hf u

variable [IsGalois F M] [IsGalois F L]

/-- Restriction `D_{w_L} → D_{w_M}` of decomposition groups, read through the local Galois
groups. -/
def rwCoinfResStab :
    MulAction.stabilizer (L ≃ₐ[F] L) wL.asIdeal →* MulAction.stabilizer (M ≃ₐ[F] M) wM.asIdeal :=
  (decompositionEquiv v wM).symm.toMonoidHom.comp
    ((AlgEquiv.restrictNormalHom (wM.adicCompletion M)).comp (decompositionHom v wL))

omit [IsGalois F L] in
theorem rwCoinfResStab_decompositionHom (d : MulAction.stabilizer (L ≃ₐ[F] L) wL.asIdeal) :
    decompositionHom v wM (rwCoinfResStab v wM wL d) =
      AlgEquiv.restrictNormalHom (wM.adicCompletion M) (decompositionHom v wL d) := by
  rw [← coe_decompositionEquiv]
  exact (decompositionEquiv v wM).apply_symm_apply _

theorem coe_rwCoinfResStab (d : MulAction.stabilizer (L ≃ₐ[F] L) wL.asIdeal) :
    ((rwCoinfResStab v wM wL d : M ≃ₐ[F] M)) = AlgEquiv.restrictNormalHom M (d : L ≃ₐ[F] L) := by
  have h1 := restrictNormalHom_restrictScalarsHom_decompositionHom (v := v) (w := wM)
    (rwCoinfResStab v wM wL d)
  have h2 := restrictNormalHom_restrictScalarsHom_decompositionHom (v := v) (w := wL) d
  rw [← h1, ← h2, rwCoinfResStab_decompositionHom]
  ext m
  refine (algebraMap M L).injective ((algebraMap L (wL.adicCompletion L)).injective ?_)
  set g := decompositionHom v wL d
  change algebraMap L _ (algebraMap M L
      (((g.restrictNormal (wM.adicCompletion M)).restrictScalars F).restrictNormal M m)) =
    algebraMap L _ (algebraMap M L (((g.restrictScalars F).restrictNormal L).restrictNormal M m))
  rw [← rwCoinf_algebraMap_completion_tower wM wL, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictScalars_apply, AlgEquiv.restrictNormal_commutes,
    rwCoinf_algebraMap_completion_tower wM wL, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply]

theorem rwCoinfResStab_surjective : Function.Surjective (rwCoinfResStab v wM wL) := fun dM ↦ by
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (wL.adicCompletion L)
    (decompositionHom v wM dM)
  refine ⟨(decompositionEquiv v wL).symm g, (decompositionEquiv v wM).injective ?_⟩
  rw [coe_decompositionEquiv, rwCoinfResStab_decompositionHom, ← coe_decompositionEquiv v wL,
    MulEquiv.apply_symm_apply, hg]

end Tower

end Lib.BrumerStark.RitterWeiss
