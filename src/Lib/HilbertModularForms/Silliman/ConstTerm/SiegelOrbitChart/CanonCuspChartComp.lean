module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChartHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.CanonCuspChartCompAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRep
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitCompQExp
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrStdCompat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Compositum-Compatible `FormalCuspChartData` on `yOrbUnr U 𝔫 o` (`CanonCuspChartComp`)

Replaces `yOrbUnrStdTwistedQExp` inside `canonCuspChart_yOrbUnr` with `yOrbUnrStdTwistedQExp_comp`
(from `OrbitCompQExp.exists_orbitTwistedQExpData_comp`), yielding `canonCuspChart_yOrbUnr_comp`
whose `B_ℂ` admits unconditional convergent `q`-series representations (`exists_convergent_qExp_rep_of_B_comp`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section CanonCuspChartComp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Compositum-compatible `OrbitTwistedQExpData` at the standard `∞`-cusp `g_q`. -/
def yOrbUnrStdTwistedQExp_comp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) :
    OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbUnrStdCuspParams U 𝔫 o j) :=
  (exists_orbitTwistedQExpData_comp U.G 𝔫 (orbitBaseClass 𝔫 o)
    (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2))
    (yOrbUnrStdCuspParams U 𝔫 o j) hpr).choose

lemma yOrbUnrStdTwistedQExp_comp_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) :
    let cp := yOrbUnrStdCuspParams U 𝔫 o j
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ x : OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o),
      mapFracFormalQSeriesRing (f := oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) cp.M_big
        (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
          (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp
            (IsFractionRing.injective U.G.OGlob U.G.KGlob))
        ((yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qExpO x) =
        orbitCompQExpPub (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qd
          (orbitTwistedValHom U.G 𝔫 (orbitBaseClass 𝔫 o) x) :=
  (exists_orbitTwistedQExpData_comp U.G 𝔫 (orbitBaseClass 𝔫 o)
    (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2))
    (yOrbUnrStdCuspParams U 𝔫 o j) hpr).choose_spec

lemma yOrbUnrChartSection_comp_exists (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j
    let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
    let D_Z := canonYTameUnrChart U hg c_q
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, W_Y),
      ∃ t : YOrbUnrChartT U 𝔫 o j,
        algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ t.1.1 =
          formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
            (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a)) := by
  intro c_q ref cp td D_Z W_Y a
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ := isIntegral_yOrbUnr U 𝔫 o
  have : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  have _ : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  let ψ_Z : Γ(Y_tame_unr U c_q, D_Z.W) →+* FormalQSeries F ref.M_hi U.S.OUnr :=
    (formalQSeriesOfLe ref.hM₀_le U.S.OUnr).comp
      (((FormalRingQ0 _ _ _ U.S.OUnr).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ U.S.OUnr).subtype).comp D_Z.φ)
  refine chartSection_exists_aux (yOrbUnrToTame U 𝔫 o j) D_Z.hW ref.hM₁_le rfl
    (yOrbUnrChartU_le_totPos U 𝔫 o j) (yOrbUnrChartL_smul U 𝔫 o j)
    (yOrbUnrQExpO U 𝔫 o td) ψ_Z
    (fun b ↦ (yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j td ref.hM₁_le ref.hM₀_le b).symm)
    (fun v a' ↦ ?_) a
  obtain ⟨u, hu, hu2⟩ := (sqCongUnitSubgroup_eq_map (F := F) cp.C_unit ▸ v.2.2 :
    v.1 ∈ (congUnitSubgroup (F := F) cp.C_unit).map (powMonoidHom 2))
  rw [formalQSeriesFracOfLe_comm_smulUnitFrac ref.hM₁_le U.S.OUnr]
  congr 1
  have hsm : ∀ (w₁ w₂ : (𝓞 F)ˣ) (h1 : w₁ ∈ NumberField.totallyPositiveIntegerUnits (K := F))
      (h2 : w₂ ∈ NumberField.totallyPositiveIntegerUnits (K := F)), w₁ = w₂ →
      smulUnitFrac (R := U.S.OUnr) cp.M_big w₁ h1 = smulUnitFrac (R := U.S.OUnr) cp.M_big w₂ h2 := by
    rintro w _ h1 h2 rfl; rfl
  rw [hsm _ _ _ _ hu2.symm]; exact yOrbUnrQExpO_unit U 𝔫 o td u hu _

/-- Compositum-compatible chart-level section hom on `yOrbUnr U 𝔫 o`. -/
def yOrbUnrChartSectionHom_comp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Γ(yOrbUnr U 𝔫 o, yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ (canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).W) →+*
      YOrbUnrChartT U 𝔫 o j :=
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ := isIntegral_yOrbUnr U 𝔫 o; let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  let _ : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  chartSectionHom_aux W_Y ref.hM₁_le (yOrbUnrQExpO U 𝔫 o td)
    (yOrbUnrChartSection_comp_exists U hg 𝔫 o j hpr)

lemma yOrbUnrChartSectionHom_comp_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o; let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
    let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, W_Y),
      algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ (yOrbUnrChartSectionHom_comp U hg 𝔫 o j hpr a).1.1 =
        formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a)) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ := isIntegral_yOrbUnr U 𝔫 o; let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  have : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  exact chartSectionHom_spec_aux W_Y ref.hM₁_le (yOrbUnrQExpO U 𝔫 o td)
    (yOrbUnrChartSection_comp_exists U hg 𝔫 o j hpr)

/-- Compositum-compatible `qExpK` on `K(yOrbUnr U 𝔫 o)`. -/
def qExpK_yOrbUnr_comp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
    (yOrbUnr U 𝔫 o).functionField →+* FractionRing (YOrbUnrChartT U 𝔫 o j) :=
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ := isIntegral_yOrbUnr U 𝔫 o; let ref := yOrbUnrChartRefine U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  have : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  let _ : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  qExpK_aux W_Y (D_Z.hW.preimage _) ref.hM₁_le (yOrbUnrQExpO U 𝔫 o td)
    (yOrbUnrChartSectionHom_comp U hg 𝔫 o j hpr) (yOrbUnrChartSectionHom_comp_spec U hg 𝔫 o j hpr)

/-- Compositum-compatible `FormalCuspChartData` on `yOrbUnr U 𝔫 o`. -/
def canonCuspChart_yOrbUnr_comp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o) :=
  let c₀ := orbitBaseClass 𝔫 o; let c_q := orbitClass 𝔫 c₀ j.2
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have _ : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  have _ : IsLocallyNoetherian (Y_tame_unr U c_q) :=
    have := isProper_sY_tame_unr U c_q; LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c_q)
  have _ : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  have _ : CharZero U.G.OGlob := U.G.charZero_OGlob
  have _ : CharZero U.S.OUnr := charZero_of_injective_algebraMap (R := U.G.OGlob)
    (by let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra; exact U.S.toUnr_injective)
  let D_Z := canonYTameUnrChart U hg c_q; let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  have hL_le : rmLevelTorsionQSubmodule (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) ≤
      yOrbUnrChartL U 𝔫 o j := fun _ hν ↦ ref.hM₀_le hν
  have hd_mem' : ∀ ν ∈ yOrbUnrChartL U 𝔫 o j,
      (ref.d_lat : ℤ) • ν ∈ rmLevelTorsionQSubmodule (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) :=
    fun ν hν ↦ by simpa [zsmul_eq_mul] using ref.hd_mem ν hν
  have _ : (sqCongUnitSubgroup (F := F) cp.C_unit).FiniteIndex :=
    CuspCharts.sqCongUnitSubgroup_finiteIndex (F := F) (C := cp.C_unit) cp.hC_unit.ne'
  have hfi : ((D_Z.U ⊓ sqCongUnitSubgroup (F := F) cp.C_unit).subgroupOf D_Z.U).FiniteIndex :=
    (show (D_Z.U ⊓ sqCongUnitSubgroup (F := F) cp.C_unit).subgroupOf D_Z.U =
      (sqCongUnitSubgroup (F := F) cp.C_unit).comap D_Z.U.subtype by ext v; simp [Subgroup.mem_subgroupOf]) ▸ inferInstance
  have _ : ((D_Z.U ⊓ sqCongUnitSubgroup (F := F) cp.C_unit).subgroupOf D_Z.U).FiniteIndex := hfi
  let ι_T : D_Z.T →+* YOrbUnrChartT U 𝔫 o j :=
    formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le inf_le_left U.S.OUnr
  have hW_ne : Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W) :=
    nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  buildCanonCuspChart_aux D_Z (ringKrullDim_stalk_le_canonYTameUnrChart U hg c_q)
    (isNormalScheme_yOrbUnr U 𝔫 o)
    (fun x ↦ isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) x)
    (yOrbUnrToTame U 𝔫 o j) (yOrbUnrToTame_base U 𝔫 o j) (D_Z.hW.preimage _)
    ref.hM₁_le ref.hM₀_le (yOrbUnrChartL U 𝔫 o j) le_rfl (yOrbUnrChartU U 𝔫 o j)
    (yOrbUnrChartU_le_totPos U 𝔫 o j) (yOrbUnrChartL_smul U 𝔫 o j) ι_T
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le ref.hM₀_le inf_le_left U.S.OUnr)
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le ref.hd_pos hd_mem' inf_le_left U.S.OUnr)
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_constHom hL_le ref.hM₀_le inf_le_left U.S.OUnr)
    (fun _ ↦ rfl) (yOrbUnrQExpO U 𝔫 o td)
    (yOrbUnrChartSectionHom_comp U hg 𝔫 o j hpr)
    (yOrbUnrChartSectionHom_comp_spec U hg 𝔫 o j hpr)
    (fun b ↦ yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j td ref.hM₁_le ref.hM₀_le b)

theorem canonCuspChart_yOrbUnr_comp_φ_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr; let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
    letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, D.W),
      algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ (D.φ a).1.1 =
        formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a)) :=
  yOrbUnrChartSectionHom_comp_spec U hg 𝔫 o j hpr

/-- Unconditional convergent `q`-series representation for EVERY `b : ComplexChartB` on `canonCuspChart_yOrbUnr_comp`. -/
theorem exists_convergent_qExp_rep_of_B_comp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FractionRing U.S.OUnr →+* ℂ)
    (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (b : ComplexChartB U 𝔫 o (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) φ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    HasConvergentQExpRep (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) φ b :=
  exists_convergent_qExp_rep_of_B U 𝔫 o (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr)
    (yOrbUnrStdTwistedQExp_comp_spec U 𝔫 o j hpr)
    (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr)
    (yOrbUnrChartRefine U 𝔫 o j).hM₁_le
    (canonCuspChart_yOrbUnr_comp_φ_spec U hg 𝔫 o j hpr)
    φ hφ b

end CanonCuspChartComp

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
