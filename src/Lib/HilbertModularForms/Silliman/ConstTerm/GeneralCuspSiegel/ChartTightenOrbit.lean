module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.OrbitChartGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ChartTighten
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Orbit-Chart Tightening and Self-Evaluation Kernel

1. `sectionCompletedEvalHom_self_eq` and `ker_sectionCompletedEvalHom_self`: relates
   `OrbitChartAugLocusProp` applied to `D.section_` directly to `CuspChartAugLocus D`.
2. `ChartTightenSpec` and `tightenS7OrbitChartInstData`: tightens every orbit chart in
   `S7OrbitChartInstData`, preserving all fields.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section SelfEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

/-- `sectionCompletedEvalHom` for `D.section_` equals `constCoeffHom ∘ formalRingQ0LatAdicLiftHom D.ψ`. -/
theorem sectionCompletedEvalHom_self_eq (D : FormalCuspChartData (F := F) O toBase) :
    sectionCompletedEvalHom D D.section_ D.section_closedPoint =
      (FormalRingQ0Lat.constCoeffHom O).comp (formalRingQ0LatAdicLiftHom D.ψ) := by
  have hopen : sectionOpenEvalHom D D.section_ D.section_closedPoint = D.evalHom :=
    CommRingCat.hom_ext_iff.mp (Spec.map_injective
      ((cancel_mono D.hW.fromSpec).mp (specMap_sectionOpenEvalHom D D.section_ D.section_closedPoint)))
  have hstalk : sectionStalkEvalHom D D.section_ D.section_closedPoint = D.evalStalkHom := by
    let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D.c, D.hc_mem⟩
    let _ := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    refine IsLocalization.ringHom_ext
      (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    have hga : algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.c) a =
        Y.presheaf.germ D.W D.c D.hc_mem a := by
      rw [TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D.c, D.hc_mem⟩]
    change sectionStalkEvalHom D D.section_ D.section_closedPoint (algebraMap _ _ a) =
      D.evalStalkHom (algebraMap _ _ a)
    rw [hga, sectionStalkEvalHom_germ, hopen, D.evalStalkHom_germ]
  let σ := Fin (Fintype.card (InfinitePlace F))
  let := isAdicComplete_maximalIdeal_mvPowerSeries (σ := σ) (O := O)
  let B : DualPosBasis D.M_hi := (exists_dualPosBasis D.M_hi).some
  have h0 : B.natCoord (PosSupport.zero D.M_hi).1 = 0 := by
    ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord]
  let R := Y.presheaf.stalk D.c
  ext x
  refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val k)
  have hL : sectionCompletedEvalHom D D.section_ D.section_closedPoint x -
      D.evalStalkHom r ∈ maximalIdeal O ^ k := by
    let eO := AdicCompletion.ofLinearEquiv (maximalIdeal O) O
    let y := adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal O)
      (sectionStalkEvalHom D D.section_ D.section_closedPoint)
      (sectionStalkEvalHom_map_maxIdeal D D.section_ D.section_closedPoint) x
    have hy : (AdicCompletion.of (maximalIdeal O) O (eO.symm y)).val k = y.val k :=
      congrArg (fun z ↦ z.val k) (AdicCompletion.of_ofLinearEquiv_symm (I := maximalIdeal O) y)
    have hval := hy.trans (adicCompletionLiftQuotHom_val _ _ _ _ x k r hr.symm)
    rw [hstalk] at hval
    have hsub_mem : eO.symm y - D.evalStalkHom r ∈ (maximalIdeal O ^ k • (⊤ : Submodule O O)) :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hval)
    rwa [smul_eq_mul, Ideal.mul_top] at hsub_mem
  have hR : ((FormalRingQ0Lat.constCoeffHom O).comp (formalRingQ0LatAdicLiftHom D.ψ)) x -
      D.evalStalkHom r ∈ maximalIdeal O ^ k := by
    let emb : D.T →+* MvPowerSeries σ O :=
      B.embedSeriesHom.comp ((FormalRingQ0 D.M_hi D.U D.hU O).subtype.comp
        (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL O).subtype)
    have hmax : (maximalIdeal R).map (emb.comp D.ψ) ≤ maximalIdeal _ :=
      Ideal.map_le_iff_le_comap.mpr fun s hs ↦ by
        have hs' : ¬ IsUnit (D.ψ s) := fun hu ↦
          (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hs)) (IsLocalHom.map_nonunit s hu)
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
        change ¬ IsUnit (B.embedSeries (D.ψ s).1.1 0)
        rw [← h0, B.embedSeries_natCoord]
        exact (isUnit_iff_constCoeff_formalRingQ0Lat (D.ψ s)).not.mp hs'
    let ΦP := adicCompletionLiftHom (maximalIdeal R) (maximalIdeal _) (emb.comp D.ψ) hmax
    have hdiff : ΦP x - emb (D.ψ r) ∈ maximalIdeal (MvPowerSeries σ O) ^ k := by
      have hr_ev : AdicCompletion.evalₐ (maximalIdeal R) k x =
          Ideal.Quotient.mk (maximalIdeal R ^ k) r := by
        rw [← AdicCompletion.evalₐ_of (maximalIdeal R) k r]
        exact congrArg (Ideal.quotEquivOfEq (by simp [R, smul_eq_mul, Ideal.mul_top])) hr.symm
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change Ideal.Quotient.mk _ (ΦP x) = Ideal.Quotient.mk _ ((emb.comp D.ψ) r)
      rw [← adicCompletionLiftHom_of (maximalIdeal R) (maximalIdeal _) (emb.comp D.ψ) hmax r]
      simp only [ΦP, adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom, RingHom.comp_apply,
        RingHom.coe_coe, AdicCompletion.evalₐ_of, hr_ev]
    have hcc_le : (maximalIdeal (MvPowerSeries σ O)).map MvPowerSeries.constantCoeff ≤
        maximalIdeal O := Ideal.map_le_iff_le_comap.mpr fun p hp ↦ by
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at hp
      exact hp
    have hcc : MvPowerSeries.constantCoeff (ΦP x - emb (D.ψ r)) ∈ maximalIdeal O ^ k := by
      have hm := Ideal.mem_map_of_mem MvPowerSeries.constantCoeff hdiff
      rw [Ideal.map_pow] at hm
      exact Ideal.pow_right_mono hcc_le k hm
    rw [map_sub] at hcc
    have h1 : ((FormalRingQ0Lat.constCoeffHom O).comp (formalRingQ0LatAdicLiftHom D.ψ)) x =
        MvPowerSeries.constantCoeff (ΦP x) := by
      change MvPowerSeries.coeff (B.natCoord (PosSupport.zero D.M_hi).1) (ΦP x) =
        MvPowerSeries.coeff 0 (ΦP x)
      rw [h0]
    have h2 : D.evalStalkHom r = MvPowerSeries.constantCoeff (emb (D.ψ r)) := by
      change (D.ψ r).1.1.coeff (PosSupport.zero D.M_hi) = B.embedSeries (D.ψ r).1.1 0
      rw [← h0, B.embedSeries_natCoord]
    rwa [h1, h2]
  simpa [sub_sub_sub_cancel_right] using sub_mem hL hR

theorem ker_sectionCompletedEvalHom_self (D : FormalCuspChartData (F := F) O toBase) :
    RingHom.ker (sectionCompletedEvalHom D D.section_ D.section_closedPoint) =
      (FormalRingQ0Lat.augIdeal O).comap (formalRingQ0LatAdicLiftHom D.ψ) := by
  rw [sectionCompletedEvalHom_self_eq]; rfl

end SelfEval

section TightenOrbitData

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Per-orbit-cusp tightening specification for `S7OrbitChartInstData`. -/
structure ChartTightenSpec
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) : Type where
  L₀ : Submodule ℤ F
  hL_le : L₀ ≤ D.L
  hL₀_ne : L₀ ≠ ⊥
  d_lat : ℕ
  hd_pos : 0 < d_lat
  hd_mem : ∀ ν ∈ D.L, (d_lat : ℤ) • ν ∈ L₀
  U₀ : Subgroup (𝓞 F)ˣ
  hU_le : D.U ≤ U₀
  hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀
  hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
    FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1
  hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
    ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0

/-- Tightened chart associated to a `ChartTightenSpec`. -/
def ChartTightenSpec.chart
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    {D : FormalCuspChartData (F := F) O toBase} (sp : ChartTightenSpec D) :
    FormalCuspChartData (F := F) O toBase :=
  tightenChart D sp.hL_le sp.hU_le sp.hU₀ sp.hUL₀ sp.hφ_inv sp.hφ_supp

theorem ChartTightenSpec.chart_section_
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    {D : FormalCuspChartData (F := F) O toBase} (sp : ChartTightenSpec D) :
    sp.chart.section_ = D.section_ := rfl

/-- Tighten every orbit chart in `S7OrbitChartInstData`, preserving all fields. -/
def tightenS7OrbitChartInstData
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg)
    (sp : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ChartTightenSpec (I.chartOrb q)) :
    S7OrbitChartInstData U 𝔫 pkg where
  chartOrb q :=
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    (sp q).chart
  hL_ne_orb q := (sp q).hL₀_ne
  hU_fin_orb q :=
    letI : (I.chartOrb q).U.FiniteIndex := I.hU_fin_orb q
    Subgroup.finiteIndex_of_le (sp q).hU_le
  hsec_cusp q := by
    let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    simpa only [ChartTightenSpec.chart_section_] using I.hsec_cusp q
  haug_locus q sec hpt hcusp Q₀ hQ₀ hQ₀_comap := by
    let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let _ : (I.chartOrb q).U.FiniteIndex := I.hU_fin_orb q
    let _ : CharZero U.G.OGlob := U.G.charZero_OGlob
    let _ : CharZero U.S.OUnr := charZero_of_injective_ringHom U.S.toUnr_injective
    exact tightenChart_aug_prime (I.chartOrb q) (sp q).hL_le (sp q).hU_le (sp q).hU₀
      (sp q).hUL₀ (sp q).hφ_inv (sp q).hφ_supp (sp q).hd_pos (sp q).hd_mem
      (I.haug_locus q sec hpt hcusp) Q₀ hQ₀ hQ₀_comap
  hdisj_same_orb q₁ q₂ hne ho h := by
    let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    simpa only [ChartTightenSpec.chart_section_] using I.hdisj_same_orb q₁ q₂ hne ho h
  hstab_orb q 𝔞 := by
    let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    simpa only [ChartTightenSpec.chart_section_] using I.hstab_orb q 𝔞

end TightenOrbitData

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
