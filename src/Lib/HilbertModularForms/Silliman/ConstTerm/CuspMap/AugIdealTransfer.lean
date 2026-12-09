module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableAugIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CompletionCuspSep
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Augmentation-Ideal Prime Containment Transfer (`CuspMap`)

Transfers the `ModPCuspSep` prime-containment hypothesis (`FormalRingQ0Lat.augIdeal O ≤ Q`):
1. `augIdeal_le_prime_ofOpenImmersion` (and `augIdeal_le_prime_ofAut`): along any open immersion
   or automorphism via `FormalCuspChartData.ofOpenImmersion`.
2. `augIdeal_le_prime_ofFiniteCover`: along any finite cover `FormalCuspChartData.ofFiniteCover`
   via `CommensurableAugIdeal.augIdeal_le_prime_of_commensurable`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section AugIdealTransfer

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

theorem formalRingQ0LatOfLeUnitLe_constHom
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (R : Type*) [CommRing R] (r : R) :
    formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := hL₀) (hL₁ := hL₁)
        (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) R (FormalRingQ0Lat.constHom R r) =
      FormalRingQ0Lat.constHom R r := by
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      (if (⟨ν.1, h, ν.2.2⟩ : PosSupport M_hi₀) = PosSupport.zero M_hi₀ then r else 0)
    else 0) = if ν = PosSupport.zero M_hi₁ then r else 0
  by_cases h0 : ν = PosSupport.zero M_hi₁
  · subst h0
    have hm : (PosSupport.zero M_hi₁ : F) ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) :=
      FractionalIdeal.zero_mem _
    rw [dite_eq_left hm]; simp [PosSupport.zero]
  · split_ifs with h1 h2
    · have hval : ν.1 = (PosSupport.zero M_hi₁).1 :=
        congrArg (fun p : PosSupport M_hi₀ ↦ p.1) h2
      exact absurd (Subtype.ext hval) h0
    · rfl
    · rfl

/-- Transfers the `ModPCuspSep` prime-containment property (`FormalRingQ0Lat.augIdeal O ≤ Q`)
along `FormalCuspChartData.ofFiniteCover` via `augIdeal_le_prime_of_commensurable`. -/
theorem augIdeal_le_prime_ofFiniteCover [CharZero O]
    {Y Z : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)} {toBase_Z : Z ⟶ Spec (.of O)}
    [IsLocallyNoetherian Z]
    (D_Z : FormalCuspChartData (F := F) O toBase_Z)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (hnorm_Y : IsNormalScheme Y) (hgring_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] (htoZ_over : toZ ≫ toBase_Z = toBase)
    (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W))
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : D_Z.L ≤ L') (hM_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L', (d_lat : ℤ) • ν ∈ D_Z.L)
    {U' : Subgroup (𝓞 F)ˣ} (hU_le : U' ≤ D_Z.U)
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    [(U'.subgroupOf D_Z.U).FiniteIndex]
    (hι_int : (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O).IsIntegral)
    (qExpK : letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_Z.hU) hUL' O) :=
        isDomain_formalRingQ0Lat
      Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_Z.hU) hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_Z.hU) hUL' O) :=
        isDomain_formalRingQ0Lat
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
          (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O (D_Z.φ b)))
    (sec₂ : Spec (.of O) ⟶ Y)
    (hpt : sec₂ (closedPoint O) =
      (D_Z.ofFiniteCover hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
        (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
          (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O)
        (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
        (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O)
        qExpK hqExpK).c)
    (haug_Z : ∀ (hptZ : (sec₂ ≫ toZ) (closedPoint O) = D_Z.c) (Q_Z : Ideal D_Z.T), Q_Z.IsPrime →
      Q_Z.comap (formalRingQ0LatAdicLiftHom D_Z.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_Z (sec₂ ≫ toZ) hptZ) →
      FormalRingQ0Lat.augIdeal O ≤ Q_Z)
    (Q : Ideal (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_Z.hU) hUL' O)) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom (D_Z.ofFiniteCover hdim_Z hnorm_Y hgring_Y toZ
        htoZ_over hW_ne (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
          (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O)
        (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
        (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O)
        qExpK hqExpK).ψ) =
      RingHom.ker (sectionCompletedEvalHom _ sec₂ hpt)) :
    FormalRingQ0Lat.augIdeal (L := L') (M_hi := M_hi') (hL_hi := hL')
      (U := U') (hU := hU_le.trans D_Z.hU) (hUL := hUL') O ≤ Q := by
  let ι_T := formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
    (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O
  let D_Y := D_Z.ofFiniteCover hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne ι_T
    (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
    (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O) qExpK hqExpK
  let ι_TY : D_Z.T →+* D_Y.T := ι_T
  let Q_Y : Ideal D_Y.T := Q
  have _ : Q_Y.IsPrime := ‹Q.IsPrime›
  have _ : IsIntegrallyClosed (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_Z.hU) hUL' O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have htoZ_c : toZ D_Y.c = D_Z.c := by
    have hc_Z_mem : toZ D_Y.c ∈ D_Z.W := D_Y.hc_mem
    have hp_eq : D_Z.hW.primeIdealOf ⟨toZ D_Y.c, hc_Z_mem⟩ =
        D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩ := by
      rw [D_Z.primeIdeal_eq]; refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
      rw [mem_primeIdealOf_iff_not_isUnit_germ D_Z.hW hc_Z_mem b, Ideal.mem_comap, mem_maximalIdeal,
        mem_nonunits_iff]
      have _ : IsLocalRing D_Z.T := isLocalRing_formalRingQ0Lat
      have _ : IsLocalRing D_Y.T := isLocalRing_formalRingQ0Lat
      have _ : IsLocalHom ι_TY := hι_int.isLocalHom (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O)
      have h1 : IsUnit (Z.presheaf.germ D_Z.W (toZ D_Y.c) hc_Z_mem b) ↔
          IsUnit (Y.presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D_Y.c hc_Z_mem (toZ.app D_Z.W b)) := by
        rw [← Scheme.Hom.germ_stalkMap_apply toZ D_Z.W D_Y.c hc_Z_mem b]
        exact ⟨fun h ↦ h.map (toZ.stalkMap D_Y.c).hom,
          fun h ↦ isUnit_of_map_unit (toZ.stalkMap D_Y.c).hom _ h⟩
      have hφ_comp : D_Y.φ (toZ.app D_Z.W b) = ι_TY (D_Z.φ b) :=
        finiteCoverSectionHom_comp toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK b
      have h2 : IsUnit (Y.presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D_Y.c hc_Z_mem (toZ.app D_Z.W b)) ↔
          IsUnit (ι_TY (D_Z.φ b)) := by
        have hg : D_Y.ψ (Y.presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D_Y.c hc_Z_mem (toZ.app D_Z.W b)) =
            ι_TY (D_Z.φ b) :=
          (D_Y.hψ_germ (toZ.app D_Z.W b)).trans hφ_comp
        rw [← hg]
        exact ⟨fun h ↦ h.map D_Y.ψ, fun h ↦ isUnit_of_map_unit D_Y.ψ _ h⟩
      have h3 : IsUnit (ι_TY (D_Z.φ b)) ↔ IsUnit (D_Z.evalHom b) := by
        rw [show IsUnit (ι_TY (D_Z.φ b)) ↔ IsUnit (D_Z.φ b) from
          ⟨fun h ↦ isUnit_of_map_unit ι_TY _ h, fun h ↦ h.map ι_TY⟩,
          isUnit_iff_constCoeff_formalRingQ0Lat]; rfl
      rw [h1, h2, h3]
    have hpt' := congrArg D_Z.hW.fromSpec hp_eq
    rwa [D_Z.hW.fromSpec_primeIdealOf ⟨toZ D_Y.c, hc_Z_mem⟩,
      D_Z.hW.fromSpec_primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩] at hpt'
  have hptZ : (sec₂ ≫ toZ) (closedPoint O) = D_Z.c := by
    change toZ (sec₂ (closedPoint O)) = D_Z.c; rw [hpt, htoZ_c]
  let e_st := eqToHom (congrArg Z.presheaf.stalk htoZ_c.symm)
  let f_st : Z.presheaf.stalk D_Z.c →+* Y.presheaf.stalk D_Y.c := (e_st ≫ toZ.stalkMap D_Y.c).hom
  have _ : IsLocalHom f_st :=
    have _ : IsLocalHom (toZ.stalkMap D_Y.c).hom := inferInstance
    have _ : IsLocalHom e_st.hom := isLocalHom_stalk_eqToHom htoZ_c.symm
    RingHom.isLocalHom_comp (toZ.stalkMap D_Y.c).hom e_st.hom
  have hle_st : (maximalIdeal (Z.presheaf.stalk D_Z.c)).map f_st ≤
      maximalIdeal (Y.presheaf.stalk D_Y.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_st x hu)
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal (Z.presheaf.stalk D_Z.c))
    (maximalIdeal (Y.presheaf.stalk D_Y.c)) f_st hle_st
  have hf_val (r : Z.presheaf.stalk D_Z.c) :
      f_hat (AdicCompletion.of _ _ r) = AdicCompletion.of _ _ (f_st r) :=
    AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ f_st hle_st _ k r rfl
  have hf_st_germ (b : Γ(Z, D_Z.W)) :
      f_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b) =
        Y.presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D_Y.c D_Y.hc_mem (toZ.app D_Z.W b) := by
    change toZ.stalkMap D_Y.c (e_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b)) = _
    rw [stalk_eqToHom_germ htoZ_c.symm D_Z.hc_mem b]
    exact Scheme.Hom.germ_stalkMap_apply toZ D_Z.W D_Y.c D_Y.hc_mem b
  have hψ_f_st : D_Y.ψ.comp f_st = ι_TY.comp D_Z.ψ := by
    let _ : Algebra Γ(Z, D_Z.W) (Z.presheaf.stalk D_Z.c) :=
      (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem).hom.toAlgebra
    have _ : IsLocalization (D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩).asIdeal.primeCompl
        (Z.presheaf.stalk D_Z.c) := D_Z.hW.isLocalization_stalk ⟨D_Z.c, D_Z.hc_mem⟩
    refine IsLocalization.ringHom_ext (D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩).asIdeal.primeCompl
      (RingHom.ext fun b ↦ ?_)
    change D_Y.ψ (f_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b)) =
      ι_TY (D_Z.ψ (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b))
    rw [hf_st_germ, D_Z.hψ_germ]
    exact (D_Y.hψ_germ (toZ.app D_Z.W b)).trans
      (finiteCoverSectionHom_comp toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK b)
  have hcomp_hat : (formalRingQ0LatAdicLiftHom D_Y.ψ).comp f_hat =
      ι_TY.comp (formalRingQ0LatAdicLiftHom D_Z.ψ) := by
    have _ : IsNoetherianRing (Z.presheaf.stalk D_Z.c) := inferInstance
    have _ : IsLocalRing D_Z.T := isLocalRing_formalRingQ0Lat
    have _ : IsLocalRing D_Y.T := isLocalRing_formalRingQ0Lat
    have _ : IsLocalHom ι_TY := hι_int.isLocalHom (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O)
    refine adicCompletion_hom_eq_of_of_eq _ _ (fun m hm ↦ ?_) (fun m hm ↦ ?_) fun r ↦ ?_
    · rw [RingHom.comp_apply, hf_val, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp (hle_st (Ideal.mem_map_of_mem _ hm)) (isUnit_of_map_unit D_Y.ψ _ hu)
    · rw [RingHom.comp_apply, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hm (isUnit_of_map_unit (ι_TY.comp D_Z.ψ) _ hu)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hf_val,
        formalRingQ0LatAdicLiftHom_of, formalRingQ0LatAdicLiftHom_of]
      exact RingHom.congr_fun hψ_f_st r
  have hev_comp : (sectionCompletedEvalHom D_Y sec₂ hpt).comp f_hat =
      sectionCompletedEvalHom D_Z (sec₂ ≫ toZ) hptZ := by
    have hst_ev : (sectionStalkEvalHom D_Y sec₂ hpt).comp f_st =
        sectionStalkEvalHom D_Z (sec₂ ≫ toZ) hptZ := by
      let _ : Algebra Γ(Z, D_Z.W) (Z.presheaf.stalk D_Z.c) :=
        (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem).hom.toAlgebra
      have _ : IsLocalization (D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩).asIdeal.primeCompl
          (Z.presheaf.stalk D_Z.c) := D_Z.hW.isLocalization_stalk ⟨D_Z.c, D_Z.hc_mem⟩
      refine IsLocalization.ringHom_ext (D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩).asIdeal.primeCompl
        (RingHom.ext fun b ↦ ?_)
      change sectionStalkEvalHom D_Y sec₂ hpt (f_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b)) =
        sectionStalkEvalHom D_Z (sec₂ ≫ toZ) hptZ (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b)
      rw [hf_st_germ, sectionStalkEvalHom_germ D_Z (sec₂ ≫ toZ) hptZ b]
      have hgy : sectionStalkEvalHom D_Y sec₂ hpt
          (Y.presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D_Y.c D_Y.hc_mem (toZ.app D_Z.W b)) =
          sectionOpenEvalHom D_Y sec₂ hpt (toZ.app D_Z.W b) :=
        sectionStalkEvalHom_germ D_Y sec₂ hpt (toZ.app D_Z.W b)
      rw [hgy]
      let fW : Γ(Z, D_Z.W) →+* Γ(Y, D_Y.W) := (toZ.app D_Z.W).hom
      have hspec : Spec.map (CommRingCat.ofHom ((sectionOpenEvalHom D_Y sec₂ hpt).comp fW)) ≫
            D_Z.hW.fromSpec =
          Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D_Z (sec₂ ≫ toZ) hptZ)) ≫ D_Z.hW.fromSpec := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        have hW := D_Z.hW.SpecMap_appLE_fromSpec toZ (D_Z.hW.preimage toZ) le_rfl
        rw [Scheme.Hom.appLE_eq_app] at hW
        have hW' : Spec.map (CommRingCat.ofHom fW) ≫ D_Z.hW.fromSpec = D_Y.hW.fromSpec ≫ toZ := hW
        rw [hW', ← Category.assoc, specMap_sectionOpenEvalHom, specMap_sectionOpenEvalHom]
      exact RingHom.congr_fun
        (CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono D_Z.hW.fromSpec).mp hspec))) b
    apply RingHom.ext; intro x
    dsimp only [RingHom.comp_apply, sectionCompletedEvalHom]
    congr 1
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hfx : (f_hat x).val k = Ideal.Quotient.mk _ (f_st r) :=
      adicCompletionLiftQuotHom_val _ _ f_st hle_st x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D_Y sec₂ hpt)
          (sectionStalkEvalHom_map_maxIdeal D_Y sec₂ hpt) (f_hat x) k (f_st r) hfx,
        adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D_Z (sec₂ ≫ toZ) hptZ)
          (sectionStalkEvalHom_map_maxIdeal D_Z (sec₂ ≫ toZ) hptZ) x k r hr.symm]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hst_ev r)
  have hQ_Z : (Q_Y.comap ι_TY).comap (formalRingQ0LatAdicLiftHom D_Z.ψ) =
      RingHom.ker (sectionCompletedEvalHom D_Z (sec₂ ≫ toZ) hptZ) := by
    have hQ' : Q_Y.comap (formalRingQ0LatAdicLiftHom D_Y.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_Y sec₂ hpt) := hQ
    rw [Ideal.comap_comap, ← hcomp_hat, ← Ideal.comap_comap, hQ', RingHom.comap_ker, hev_comp]
  have haug0 : FormalRingQ0Lat.augIdeal O ≤ Q.comap ι_T :=
    haug_Z hptZ (Q_Y.comap ι_TY) (Ideal.comap_isPrime ι_TY Q_Y) hQ_Z
  exact augIdeal_le_prime_of_commensurable hL_le hM_le hd hd_mem hU_le haug0

/-- Transfers the `ModPCuspSep` prime-containment property (`FormalRingQ0Lat.augIdeal O ≤ Q`)
along `FormalCuspChartData.ofOpenImmersion` (hence also along `ofAut`). -/
theorem augIdeal_le_prime_ofOpenImmersion {Y₁ Y₂ : Scheme.{0}}
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι_over : ι ≫ toBase₂ = toBase₁)
    (sec₂ : Spec (.of O) ⟶ Y₂)
    (hpt : sec₂ (closedPoint O) = (chartOfOpenImmersion D ι hι_over).c)
    (sec₁ : Spec (.of O) ⟶ Y₁) (hsec₁ : sec₁ ≫ ι = sec₂)
    (haug₁ : ∀ (hpt₁ : sec₁ (closedPoint O) = D.c) (Q : Ideal D.T), Q.IsPrime →
      Q.comap (formalRingQ0LatAdicLiftHom D.ψ) =
        RingHom.ker (sectionCompletedEvalHom D sec₁ hpt₁) →
      FormalRingQ0Lat.augIdeal O ≤ Q)
    (Q : Ideal (chartOfOpenImmersion D ι hι_over).T) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom (chartOfOpenImmersion D ι hι_over).ψ) =
      RingHom.ker (sectionCompletedEvalHom (chartOfOpenImmersion D ι hι_over) sec₂ hpt)) :
    FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O ≤ Q := by
  let D₂ := chartOfOpenImmersion D ι hι_over
  have hpt₁ : sec₁ (closedPoint O) = D.c :=
    ι.isOpenEmbedding.injective (by
      change (sec₁ ≫ ι) (closedPoint O) = D₂.c
      rw [hsec₁, hpt])
  let st : Y₂.presheaf.stalk D₂.c →+* Y₁.presheaf.stalk D.c := (ι.stalkMap D.c).hom
  let st_inv : Y₁.presheaf.stalk D.c →+* Y₂.presheaf.stalk D₂.c := (inv (ι.stalkMap D.c)).hom
  have hst_inv_comp : st.comp st_inv = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.inv_hom_id (ι.stalkMap D.c))
  have _ : IsLocalHom st := show IsLocalHom (ι.stalkMap D.c).hom from inferInstance
  have _ : IsLocalHom st_inv := ⟨fun r hr ↦ by
    have h := hr.map st
    rwa [← RingHom.comp_apply, hst_inv_comp, RingHom.id_apply] at h⟩
  have _ : IsLocalHom D₂.ψ := D₂.instLocal
  have hle_inv : (maximalIdeal (Y₁.presheaf.stalk D.c)).map st_inv ≤
      maximalIdeal (Y₂.presheaf.stalk D₂.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st_inv x hu)
  let g_hat := adicCompletionLiftQuotHom (maximalIdeal (Y₁.presheaf.stalk D.c))
    (maximalIdeal (Y₂.presheaf.stalk D₂.c)) st_inv hle_inv
  have hcomp_hat : (formalRingQ0LatAdicLiftHom D₂.ψ).comp g_hat =
      formalRingQ0LatAdicLiftHom D.ψ := by
    have hψ_eq : D₂.ψ.comp st_inv = D.ψ := by
      change (D.ψ.comp st).comp st_inv = D.ψ
      rw [RingHom.comp_assoc, hst_inv_comp, RingHom.comp_id]
    rw [← formalRingQ0LatAdicLiftHom_comp_liftQuot st_inv hle_inv D₂.ψ]
    simp only [hψ_eq]
    rfl
  have hev_comp : (sectionCompletedEvalHom D₂ sec₂ hpt).comp g_hat =
      sectionCompletedEvalHom D sec₁ hpt₁ := by
    have hst_ev : (sectionStalkEvalHom D₂ sec₂ hpt).comp st_inv =
        sectionStalkEvalHom D sec₁ hpt₁ := by
      have hst_fwd : (sectionStalkEvalHom D sec₁ hpt₁).comp st =
          sectionStalkEvalHom D₂ sec₂ hpt := by
        let _ : Algebra Γ(Y₂, D₂.W) (Y₂.presheaf.stalk D₂.c) :=
          (Y₂.presheaf.germ D₂.W D₂.c D₂.hc_mem).hom.toAlgebra
        have _ : IsLocalization (D₂.hW.primeIdealOf ⟨D₂.c, D₂.hc_mem⟩).asIdeal.primeCompl
            (Y₂.presheaf.stalk D₂.c) := D₂.hW.isLocalization_stalk ⟨D₂.c, D₂.hc_mem⟩
        refine IsLocalization.ringHom_ext (D₂.hW.primeIdealOf ⟨D₂.c, D₂.hc_mem⟩).asIdeal.primeCompl
          (RingHom.ext fun a ↦ ?_)
        have hpre : ι ⁻¹ᵁ D₂.W = D.W := openImmersion_preimage_opensRange ι D.hW
        have hcmem : D.c ∈ ι ⁻¹ᵁ D₂.W := D₂.hc_mem
        change sectionStalkEvalHom D sec₁ hpt₁ (ι.stalkMap D.c (Y₂.presheaf.germ D₂.W (ι D.c) hcmem a)) =
          sectionStalkEvalHom D₂ sec₂ hpt (Y₂.presheaf.germ D₂.W D₂.c D₂.hc_mem a)
        rw [Scheme.Hom.germ_stalkMap_apply ι D₂.W D.c hcmem a,
          ← Y₁.presheaf.germ_res_apply (homOfLE hpre.ge) D.c D.hc_mem (ι.app D₂.W a),
          sectionStalkEvalHom_germ, sectionStalkEvalHom_germ]
        have hspec : Spec.map (CommRingCat.ofHom ((sectionOpenEvalHom D sec₁ hpt₁).comp
              (ι.appLE D₂.W D.W hpre.ge).hom)) ≫ D₂.hW.fromSpec =
            Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D₂ sec₂ hpt)) ≫ D₂.hW.fromSpec := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
          have hW := D₂.hW.SpecMap_appLE_fromSpec ι D.hW hpre.ge
          rw [show CommRingCat.ofHom (ι.appLE D₂.W D.W hpre.ge).hom = ι.appLE D₂.W D.W hpre.ge from rfl,
            hW, ← Category.assoc, specMap_sectionOpenEvalHom, hsec₁, specMap_sectionOpenEvalHom]
        exact RingHom.congr_fun
          (CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono D₂.hW.fromSpec).mp hspec))) a
      rw [← hst_fwd, RingHom.comp_assoc, hst_inv_comp, RingHom.comp_id]
    apply RingHom.ext; intro x
    dsimp only [RingHom.comp_apply, sectionCompletedEvalHom]
    congr 1
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hgx : (g_hat x).val k = Ideal.Quotient.mk _ (st_inv r) :=
      adicCompletionLiftQuotHom_val _ _ st_inv hle_inv x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D₂ sec₂ hpt)
          (sectionStalkEvalHom_map_maxIdeal D₂ sec₂ hpt)
          (g_hat x) k (st_inv r) hgx,
        adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D sec₁ hpt₁)
          (sectionStalkEvalHom_map_maxIdeal D sec₁ hpt₁) x k r hr.symm]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hst_ev r)
  refine haug₁ hpt₁ Q ‹Q.IsPrime› (Ideal.ext fun x ↦ ?_)
  have hx1 : x ∈ Ideal.comap (formalRingQ0LatAdicLiftHom D.ψ) Q ↔
      formalRingQ0LatAdicLiftHom D₂.ψ (g_hat x) ∈ Q := by
    change formalRingQ0LatAdicLiftHom D.ψ x ∈ Q ↔ _
    rw [← hcomp_hat]; rfl
  have hx2 : formalRingQ0LatAdicLiftHom D₂.ψ (g_hat x) ∈ Q ↔
      g_hat x ∈ RingHom.ker (sectionCompletedEvalHom D₂ sec₂ hpt) := by
    rw [← Ideal.mem_comap (f := formalRingQ0LatAdicLiftHom D₂.ψ), hQ]
  exact hx1.trans (hx2.trans (by
    rw [RingHom.mem_ker, RingHom.mem_ker, ← RingHom.comp_apply, hev_comp]))

end AugIdealTransfer

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
