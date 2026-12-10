module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.CycAwayRingBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ChartBasicOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CompletionCuspSep
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
import Mathlib.Tactic.Ext

/-!
# Augmentation Ideal Prime Containment Along `restrictBasicOpen`, `restrictToOpen`, and `chartMapBaseRing`

Extends `CuspMap/AugIdealTransfer.lean` to the remaining `FormalCuspChartData` combinators used in
`FormalCusp/ProperChartTransfer.lean`:
1. `augIdeal_le_prime_of_restrictBasicOpen`
2. `augIdeal_le_prime_of_restrictToOpen`
3. `augIdeal_le_prime_of_chartMapBaseRing`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section AugIdealCombinators

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Transfers `augIdeal ≤ Q` along `FormalCuspChartData.restrictBasicOpen`. -/
theorem augIdeal_le_prime_of_restrictBasicOpen {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (s : Γ(Y, D.W))
    (hcs : D.c ∈ Y.basicOpen s)
    (sec₂ : Spec (.of O) ⟶ Y) (hpt : sec₂ (closedPoint O) = (D.restrictBasicOpen s hcs).c)
    (haug_D : ∀ (hpt₀ : sec₂ (closedPoint O) = D.c) (Q₀ : Ideal D.T), Q₀.IsPrime →
      Q₀.comap (formalRingQ0LatAdicLiftHom D.ψ) =
        RingHom.ker (sectionCompletedEvalHom D sec₂ hpt₀) →
      FormalRingQ0Lat.augIdeal O ≤ Q₀)
    (Q : Ideal (D.restrictBasicOpen s hcs).T) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom (D.restrictBasicOpen s hcs).ψ) =
      RingHom.ker (sectionCompletedEvalHom (D.restrictBasicOpen s hcs) sec₂ hpt)) :
    FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O ≤ Q := by
  let D_s := D.restrictBasicOpen s hcs
  have hst_ev : sectionStalkEvalHom D_s sec₂ hpt = sectionStalkEvalHom D sec₂ hpt := by
    let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.c) :=
      (Y.presheaf.germ D.W D.c D.hc_mem).hom.toAlgebra
    have _ : IsLocalization (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
        (Y.presheaf.stalk D.c) := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    let f₁ : Y.presheaf.stalk D.c →+* O := sectionStalkEvalHom D_s sec₂ hpt
    suffices h : f₁ = sectionStalkEvalHom D sec₂ hpt from h
    refine IsLocalization.ringHom_ext (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
      (RingHom.ext fun a ↦ ?_)
    let res : Γ(Y, D.W) →+* Γ(Y, D_s.W) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom
    have hgerm : Y.presheaf.germ D.W D.c D.hc_mem a =
        Y.presheaf.germ D_s.W D_s.c hcs (res a) :=
      (Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le s)) D.c hcs a).symm
    change sectionStalkEvalHom D_s sec₂ hpt (Y.presheaf.germ D.W D.c D.hc_mem a) =
      sectionStalkEvalHom D sec₂ hpt (Y.presheaf.germ D.W D.c D.hc_mem a)
    rw [sectionStalkEvalHom_germ D sec₂ hpt, hgerm, sectionStalkEvalHom_germ D_s sec₂ hpt]
    have hspec : Spec.map (CommRingCat.ofHom ((sectionOpenEvalHom D_s sec₂ hpt).comp res)) ≫
          D.hW.fromSpec =
        Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D sec₂ hpt)) ≫ D.hW.fromSpec := by
      have hpt₀ : sec₂ (closedPoint O) = D.c := hpt
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      have hW := D.hW.SpecMap_appLE_fromSpec (𝟙 Y) D_s.hW (Y.basicOpen_le s)
      have hW' : Spec.map (CommRingCat.ofHom res) ≫ D.hW.fromSpec = D_s.hW.fromSpec := by
        unfold Scheme.Hom.appLE at hW
        simp only [Category.comp_id] at hW
        exact hW
      rw [hW', specMap_sectionOpenEvalHom, specMap_sectionOpenEvalHom D sec₂ hpt₀]
    exact RingHom.congr_fun
      (CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono D.hW.fromSpec).mp hspec))) a
  have hev_eq : sectionCompletedEvalHom D_s sec₂ hpt = sectionCompletedEvalHom D sec₂ hpt := by
    apply RingHom.ext; intro x
    refine congrArg (AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm
      (AdicCompletion.ext fun k ↦ ?_)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    rw [adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D_s sec₂ hpt)
          (sectionStalkEvalHom_map_maxIdeal D_s sec₂ hpt) x k r hr.symm,
        adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D sec₂ hpt)
          (sectionStalkEvalHom_map_maxIdeal D sec₂ hpt) x k r hr.symm]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hst_ev r)
  exact haug_D hpt Q ‹Q.IsPrime› (hQ.trans (congrArg RingHom.ker hev_eq))

/-- Transfers `augIdeal ≤ Q` along `FormalCuspChartData.restrictToOpen`. -/
theorem augIdeal_le_prime_of_restrictToOpen {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (V : Y.Opens) (hWV : D.W ≤ V)
    (sec_V : Spec (.of O) ⟶ V.toScheme)
    (hpt_V : sec_V (closedPoint O) = (D.restrictToOpen V hWV).c)
    (haug_D : ∀ (hpt : (sec_V ≫ V.ι) (closedPoint O) = D.c) (Q₀ : Ideal D.T), Q₀.IsPrime →
      Q₀.comap (formalRingQ0LatAdicLiftHom D.ψ) =
        RingHom.ker (sectionCompletedEvalHom D (sec_V ≫ V.ι) hpt) →
      FormalRingQ0Lat.augIdeal O ≤ Q₀)
    (Q : Ideal (D.restrictToOpen V hWV).T) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom (D.restrictToOpen V hWV).ψ) =
      RingHom.ker (sectionCompletedEvalHom (D.restrictToOpen V hWV) sec_V hpt_V)) :
    FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O ≤ Q := by
  let D_V := D.restrictToOpen V hWV
  let sec_Y := sec_V ≫ V.ι
  have hpt : sec_Y (closedPoint O) = D.c := by
    change V.ι (sec_V (closedPoint O)) = D.c
    rw [hpt_V]; rfl
  let st : V.toScheme.presheaf.stalk D_V.c →+* Y.presheaf.stalk D.c :=
    (inv (V.ι.stalkMap D_V.c)).hom
  let st_inv : Y.presheaf.stalk D.c →+* V.toScheme.presheaf.stalk D_V.c :=
    (V.ι.stalkMap D_V.c).hom
  have hst_comp : st.comp st_inv = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.hom_inv_id (V.ι.stalkMap D_V.c))
  have hst_inv_comp : st_inv.comp st = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.inv_hom_id (V.ι.stalkMap D_V.c))
  have _ : IsLocalHom st := ⟨fun a ha ↦ by
    have : IsUnit (st_inv (st a)) := ha.map st_inv
    rwa [← RingHom.comp_apply, hst_inv_comp, RingHom.id_apply] at this⟩
  have _ : IsLocalHom st_inv := ⟨fun a ha ↦ by
    have : IsUnit (st (st_inv a)) := ha.map st
    rwa [← RingHom.comp_apply, hst_comp, RingHom.id_apply] at this⟩
  have _ : IsLocalHom D.ψ := D.instLocal
  have _ : IsLocalHom D_V.ψ := D_V.instLocal
  have hle_st : (maximalIdeal (V.toScheme.presheaf.stalk D_V.c)).map st ≤
      maximalIdeal (Y.presheaf.stalk D.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st x hu)
  have hle_inv : (maximalIdeal (Y.presheaf.stalk D.c)).map st_inv ≤
      maximalIdeal (V.toScheme.presheaf.stalk D_V.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st_inv x hu)
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal (V.toScheme.presheaf.stalk D_V.c))
    (maximalIdeal (Y.presheaf.stalk D.c)) st hle_st
  let g_hat := adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk D.c))
    (maximalIdeal (V.toScheme.presheaf.stalk D_V.c)) st_inv hle_inv
  have hfg_hat : f_hat.comp g_hat = RingHom.id _ := by
    apply RingHom.ext; intro x; apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hgx : (g_hat x).val k = Ideal.Quotient.mk _ (st_inv r) :=
      adicCompletionLiftQuotHom_val _ _ st_inv hle_inv x k r hr.symm
    rw [RingHom.comp_apply, adicCompletionLiftQuotHom_val _ _ st hle_st (g_hat x) k (st_inv r) hgx,
      ← RingHom.comp_apply, hst_comp, RingHom.id_apply]
    exact hr
  have hcomp_hat : (formalRingQ0LatAdicLiftHom D.ψ).comp f_hat =
      formalRingQ0LatAdicLiftHom D_V.ψ :=
    (formalRingQ0LatAdicLiftHom_comp_liftQuot st hle_st D.ψ).symm
  have hev_comp : (sectionCompletedEvalHom D sec_Y hpt).comp f_hat =
      sectionCompletedEvalHom D_V sec_V hpt_V := by
    have hst_ev : (sectionStalkEvalHom D sec_Y hpt).comp st =
        sectionStalkEvalHom D_V sec_V hpt_V := by
      have hst_back : (sectionStalkEvalHom D_V sec_V hpt_V).comp st_inv =
          sectionStalkEvalHom D sec_Y hpt := by
        let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.c) :=
          (Y.presheaf.germ D.W D.c D.hc_mem).hom.toAlgebra
        have _ : IsLocalization (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
            (Y.presheaf.stalk D.c) := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
        refine IsLocalization.ringHom_ext (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
          (RingHom.ext fun a ↦ ?_)
        have hg := Scheme.Hom.germ_stalkMap_apply V.ι D.W D_V.c D_V.hc_mem a
        let b_V : Γ(V.toScheme, D_V.W) := V.ι.app D.W a
        change sectionStalkEvalHom D_V sec_V hpt_V
            (st_inv (Y.presheaf.germ D.W (V.ι D_V.c) D_V.hc_mem a)) =
          sectionStalkEvalHom D sec_Y hpt (Y.presheaf.germ D.W D.c D.hc_mem a)
        rw [show st_inv (Y.presheaf.germ D.W (V.ι D_V.c) D_V.hc_mem a) =
            V.toScheme.presheaf.germ D_V.W D_V.c D_V.hc_mem b_V from hg,
          sectionStalkEvalHom_germ D_V sec_V hpt_V, sectionStalkEvalHom_germ D sec_Y hpt]
        let iV : Γ(Y, D.W) →+* Γ(V.toScheme, D_V.W) := (V.ι.app D.W).hom
        have hspec : Spec.map (CommRingCat.ofHom ((sectionOpenEvalHom D_V sec_V hpt_V).comp iV)) ≫
              D.hW.fromSpec =
            Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D sec_Y hpt)) ≫ D.hW.fromSpec := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
          have hW := D.hW.SpecMap_appLE_fromSpec V.ι D_V.hW le_rfl
          dsimp only [D_V, FormalCuspChartData.restrictToOpen] at hW
          rw [Scheme.Hom.appLE_eq_app] at hW
          rw [show Spec.map (CommRingCat.ofHom iV) ≫ D.hW.fromSpec =
              D_V.hW.fromSpec ≫ V.ι from hW,
            ← Category.assoc, specMap_sectionOpenEvalHom, specMap_sectionOpenEvalHom]
        exact RingHom.congr_fun
          (CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono D.hW.fromSpec).mp hspec))) a
      rw [← hst_back, RingHom.comp_assoc, hst_inv_comp, RingHom.comp_id]
    apply RingHom.ext; intro x
    refine congrArg (AdicCompletion.ofLinearEquiv (maximalIdeal O) O).symm
      (AdicCompletion.ext fun k ↦ ?_)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hfx : (f_hat x).val k = Ideal.Quotient.mk _ (st r) :=
      adicCompletionLiftQuotHom_val _ _ st hle_st x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D sec_Y hpt)
          (sectionStalkEvalHom_map_maxIdeal D sec_Y hpt) (f_hat x) k (st r) hfx,
        adicCompletionLiftQuotHom_val _ _ (sectionStalkEvalHom D_V sec_V hpt_V)
          (sectionStalkEvalHom_map_maxIdeal D_V sec_V hpt_V) x k r hr.symm]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hst_ev r)
  refine haug_D hpt Q ‹Q.IsPrime› (Ideal.ext fun y ↦ ?_)
  have hy : y = f_hat (g_hat y) := by
    rw [← RingHom.comp_apply, hfg_hat, RingHom.id_apply]
  have hx1 : y ∈ Ideal.comap (formalRingQ0LatAdicLiftHom D.ψ) Q ↔
      formalRingQ0LatAdicLiftHom D_V.ψ (g_hat y) ∈ Q := by
    conv_lhs => rw [hy]
    change formalRingQ0LatAdicLiftHom D.ψ (f_hat (g_hat y)) ∈ Q ↔ _
    rw [← RingHom.comp_apply, hcomp_hat]
    rfl
  have hx2 : formalRingQ0LatAdicLiftHom D_V.ψ (g_hat y) ∈ Q ↔
      g_hat y ∈ RingHom.ker (sectionCompletedEvalHom D_V sec_V hpt_V) := by
    rw [← Ideal.mem_comap (f := formalRingQ0LatAdicLiftHom D_V.ψ), hQ]
  exact hx1.trans (hx2.trans (by
    rw [RingHom.mem_ker, RingHom.mem_ker, ← hev_comp, RingHom.comp_apply, ← hy]))

/-- Transfers `augIdeal ≤ Q` along `chartMapBaseRing`. -/
theorem augIdeal_le_prime_of_chartMapBaseRing
    {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase₁ : Y ⟶ Spec (.of O₁)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    {toBase₂ : Y ⟶ Spec (.of O₂)}
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom))
    (sec₂ : Spec (.of O₂) ⟶ Y)
    (hpt₂ : sec₂ (closedPoint O₂) = (chartMapBaseRing D e hto).c)
    (haug₁ :
      let sec₁ : Spec (.of O₁) ⟶ Y := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ sec₂
      ∀ (hpt₁ : sec₁ (closedPoint O₁) = D.c) (Q₁ : Ideal D.T), Q₁.IsPrime →
        Q₁.comap (formalRingQ0LatAdicLiftHom D.ψ) =
          RingHom.ker (sectionCompletedEvalHom D sec₁ hpt₁) →
        FormalRingQ0Lat.augIdeal O₁ ≤ Q₁)
    (Q₂ : Ideal (chartMapBaseRing D e hto).T) [Q₂.IsPrime]
    (hQ₂ : Q₂.comap (formalRingQ0LatAdicLiftHom (chartMapBaseRing D e hto).ψ) =
      RingHom.ker (sectionCompletedEvalHom (chartMapBaseRing D e hto) sec₂ hpt₂)) :
    FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O₂ ≤ Q₂ := by
  let D₂ := chartMapBaseRing D e hto
  let sec₁ : Spec (.of O₁) ⟶ Y := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ sec₂
  have hpt₁ : sec₁ (closedPoint O₁) = D.c := by
    have hcl : Spec.map (CommRingCat.ofHom e.symm.toRingHom) (closedPoint O₁) = closedPoint O₂ := by
      apply PrimeSpectrum.ext
      change Ideal.comap e.symm.toRingHom (maximalIdeal O₁) = maximalIdeal O₂
      ext z
      simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      exact ⟨fun h hu ↦ h (by simpa using hu.map e.symm.toRingHom),
        fun h hu ↦ h (by simpa using hu.map e.toRingHom)⟩
    change sec₂ (Spec.map (CommRingCat.ofHom e.symm.toRingHom) (closedPoint O₁)) = D.c
    rw [hcl]
    exact hpt₂
  let eT := formalRingQ0LatRingEquiv (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) e
  let Q₁ : Ideal D.T := Q₂.comap eT.toRingHom
  have hQ₁_prime : Q₁.IsPrime := Ideal.comap_isPrime eT.toRingHom Q₂
  have hev_comp : sectionCompletedEvalHom D₂ sec₂ hpt₂ =
      e.toRingHom.comp (sectionCompletedEvalHom D sec₁ hpt₁) := by
    have hst_ev : sectionStalkEvalHom D₂ sec₂ hpt₂ =
        e.toRingHom.comp (sectionStalkEvalHom D sec₁ hpt₁) := by
      let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.c) :=
        (Y.presheaf.germ D.W D.c D.hc_mem).hom.toAlgebra
      have _ : IsLocalization (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
          (Y.presheaf.stalk D.c) := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
      let f₁ : Y.presheaf.stalk D.c →+* O₂ := sectionStalkEvalHom D₂ sec₂ hpt₂
      suffices h : f₁ = e.toRingHom.comp (sectionStalkEvalHom D sec₁ hpt₁) from h
      refine IsLocalization.ringHom_ext (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
        (RingHom.ext fun a ↦ ?_)
      let a₂ : Γ(Y, D₂.W) := a
      change sectionStalkEvalHom D₂ sec₂ hpt₂ (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem a₂) =
        e (sectionStalkEvalHom D sec₁ hpt₁ (Y.presheaf.germ D.W D.c D.hc_mem a))
      rw [sectionStalkEvalHom_germ D₂ sec₂ hpt₂, sectionStalkEvalHom_germ D sec₁ hpt₁]
      have hspec : Spec.map (CommRingCat.ofHom ((e.toRingHom).comp (sectionOpenEvalHom D sec₁ hpt₁))) ≫
            D.hW.fromSpec =
          Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D₂ sec₂ hpt₂)) ≫ D.hW.fromSpec := by
        have hspec₂ : Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D₂ sec₂ hpt₂)) ≫
            D.hW.fromSpec = sec₂ := specMap_sectionOpenEvalHom D₂ sec₂ hpt₂
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, specMap_sectionOpenEvalHom,
          hspec₂]
        change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ sec₂) = sec₂
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have heid : e.toRingHom.comp e.symm.toRingHom = RingHom.id O₂ := by
          ext x; exact e.apply_symm_apply x
        rw [heid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      exact (RingHom.congr_fun
        (CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono D.hW.fromSpec).mp hspec))) a).symm
    apply RingHom.ext; intro x
    have hval1 : AdicCompletion.of (maximalIdeal O₂) O₂ (sectionCompletedEvalHom D₂ sec₂ hpt₂ x) =
        adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk D₂.c)) (maximalIdeal O₂)
          (sectionStalkEvalHom D₂ sec₂ hpt₂) (sectionStalkEvalHom_map_maxIdeal D₂ sec₂ hpt₂) x := by
      change AdicCompletion.of (maximalIdeal O₂) O₂
          ((AdicCompletion.ofLinearEquiv (maximalIdeal O₂) O₂).symm _) = _
      apply AdicCompletion.of_ofLinearEquiv_symm
    have hval2 : AdicCompletion.of (maximalIdeal O₁) O₁ (sectionCompletedEvalHom D sec₁ hpt₁ x) =
        adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk D.c)) (maximalIdeal O₁)
          (sectionStalkEvalHom D sec₁ hpt₁) (sectionStalkEvalHom_map_maxIdeal D sec₁ hpt₁) x := by
      change AdicCompletion.of (maximalIdeal O₁) O₁
          ((AdicCompletion.ofLinearEquiv (maximalIdeal O₁) O₁).symm _) = _
      apply AdicCompletion.of_ofLinearEquiv_symm
    apply (AdicCompletion.ofLinearEquiv (maximalIdeal O₂) O₂).injective
    change AdicCompletion.of (maximalIdeal O₂) O₂ (sectionCompletedEvalHom D₂ sec₂ hpt₂ x) =
      AdicCompletion.of (maximalIdeal O₂) O₂ (e (sectionCompletedEvalHom D sec₁ hpt₁ x))
    rw [hval1]
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    rw [adicCompletionLiftQuotHom_val _ _ _ _ x k r hr.symm]
    have h2 : ((AdicCompletion.of (maximalIdeal O₁) O₁
        (sectionCompletedEvalHom D sec₁ hpt₁ x)).val k) =
        Submodule.Quotient.mk (p := maximalIdeal O₁ ^ k • ⊤) (sectionStalkEvalHom D sec₁ hpt₁ r) := by
      rw [hval2]
      exact adicCompletionLiftQuotHom_val _ _ _ _ x k r hr.symm
    have heq_mod : (sectionCompletedEvalHom D sec₁ hpt₁ x) - sectionStalkEvalHom D sec₁ hpt₁ r ∈
        maximalIdeal O₁ ^ k := by
      have hm := (Submodule.Quotient.eq _).mp h2
      rwa [smul_eq_mul, Ideal.mul_top] at hm
    have hpow : (maximalIdeal O₁ ^ k).map e.toRingHom ≤ maximalIdeal O₂ ^ k := by
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono ?_ k
      exact Ideal.map_le_iff_le_comap.mpr fun z hz ↦
        (mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp hz (by simpa using hu.map e.symm.toRingHom)
    have heq_mod2 : e (sectionCompletedEvalHom D sec₁ hpt₁ x) - e (sectionStalkEvalHom D sec₁ hpt₁ r) ∈
        maximalIdeal O₂ ^ k := by
      rw [← map_sub]
      exact hpow (Ideal.mem_map_of_mem e.toRingHom heq_mod)
    have hsm : (sectionStalkEvalHom D₂ sec₂ hpt₂ r) - e (sectionCompletedEvalHom D sec₁ hpt₁ x) ∈
        maximalIdeal O₂ ^ k • (⊤ : Submodule O₂ O₂) := by
      rw [smul_eq_mul, Ideal.mul_top, hst_ev]
      change e (sectionStalkEvalHom D sec₁ hpt₁ r) - e (sectionCompletedEvalHom D sec₁ hpt₁ x) ∈
        maximalIdeal O₂ ^ k
      simpa [neg_sub] using (maximalIdeal O₂ ^ k).neg_mem heq_mod2
    exact ((Submodule.Quotient.eq _).mpr hsm).trans rfl
  have hQ₁ : Q₁.comap (formalRingQ0LatAdicLiftHom D.ψ) =
      RingHom.ker (sectionCompletedEvalHom D sec₁ hpt₁) := by
    have hlift : formalRingQ0LatAdicLiftHom D₂.ψ = eT.toRingHom.comp (formalRingQ0LatAdicLiftHom D.ψ) :=
      formalRingQ0LatAdicLiftHom_comp_ringEquiv e D.ψ
    refine Ideal.ext fun x ↦ ?_
    have hx1 : formalRingQ0LatAdicLiftHom D.ψ x ∈ Q₁ ↔
        formalRingQ0LatAdicLiftHom D₂.ψ x ∈ Q₂ := by
      have h1 : formalRingQ0LatAdicLiftHom D₂.ψ x = eT (formalRingQ0LatAdicLiftHom D.ψ x) :=
        RingHom.congr_fun hlift x
      change eT (formalRingQ0LatAdicLiftHom D.ψ x) ∈ Q₂ ↔ formalRingQ0LatAdicLiftHom D₂.ψ x ∈ Q₂
      rw [← h1]
      rfl
    have hx2 : formalRingQ0LatAdicLiftHom D₂.ψ x ∈ Q₂ ↔
        sectionCompletedEvalHom D₂ sec₂ hpt₂ x = 0 :=
      Ideal.ext_iff.mp hQ₂ x
    refine hx1.trans (hx2.trans ?_)
    rw [hev_comp]
    change e (sectionCompletedEvalHom D sec₁ hpt₁ x) = 0 ↔
      sectionCompletedEvalHom D sec₁ hpt₁ x = 0
    exact ⟨fun hx ↦ e.injective (hx.trans (map_zero e).symm), fun hx ↦ by rw [hx, map_zero]⟩
  have haug_Q₁ := haug₁ hpt₁ Q₁ hQ₁_prime hQ₁
  intro y hy
  have hy' : eT.symm y ∈ FormalRingQ0Lat.augIdeal O₁ := by
    change FormalRingQ0Lat.constCoeffHom O₁ (eT.symm y) = 0
    have hc : FormalRingQ0Lat.constCoeffHom O₂ y = 0 := hy
    change e.symm (FormalRingQ0Lat.constCoeffHom O₂ y) = 0
    rw [hc, map_zero]
  have hmem := haug_Q₁ hy'
  change eT (eT.symm y) ∈ Q₂ at hmem
  rwa [eT.apply_symm_apply] at hmem

end AugIdealCombinators

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
