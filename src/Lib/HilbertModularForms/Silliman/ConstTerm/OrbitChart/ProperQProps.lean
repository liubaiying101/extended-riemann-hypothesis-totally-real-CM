module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteQExpChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChartLemmas
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
import Mathlib.Tactic.HaveI

/-!
# Own-Field Properties of `ofProperQAux` (`ProperQProps`)

`ofProperQAux_props`: all downstream properties of `FormalCuspChartData.ofProperQAux`, stated purely
in terms of the chart's own fields (`M_hi`, `L`, `U`, `T`, `c`, `chartToFQS D D.M_hi le_rfl`), so that
instantiating with concrete data never requires unfolding the concrete chart.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section ProperQProps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O]
  {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
  [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
  {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
  (D_Z : FormalCuspChartData (F := F) O toZBase)
  (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
  (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
  (toZ : Y ⟶ Z) [IsDominant toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
  (V : Z.Opens) [IsFinite (toZ ∣_ V)] (s : Γ(Z, D_Z.W)) (hs_le : Z.basicOpen s ≤ V)
  (hcs : D_Z.c ∈ Z.basicOpen s) (y₀ : Y) (hy₀ : toZ y₀ = D_Z.c)
  (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hM₀ : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M)
  (hL_le : D_Z.L ≤ fullLat M)
  (U' : Subgroup (𝓞 F)ˣ) (hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F))
  (hU_le : U' ≤ D_Z.U) [hfi : (U'.subgroupOf D_Z.U).FiniteIndex]
  {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ fullLat M, (d_lat : ℤ) • ν ∈ D_Z.L)
  (Q : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    Y.functionField →+* FractionRing (FormalQSeries F M O))
  (hQ_unit : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U') (z : Y.functionField), smulUnitFrac M v (hU' hv) (Q z) = Q z)
  (hQ_FF : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
    ∀ w : Z.functionField, Q ((dominantFunctionFieldMap toZ).hom w) =
      chartFracMap (chartToFQS D_Z M hM₀) (chartToFQS_injective D_Z M hM₀) (chartFuncFieldQExp D_Z w))


/-- Own-field properties of `ofProperQAux`, given `Q = formalQSeriesFracOfLe hMb ∘ R`. -/
theorem ofProperQAux_props {M₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMb : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M)
    (R : letI : IsDomain (FormalQSeries F M₀ O) := isDomain_formalQSeries
      Y.functionField →+* FractionRing (FormalQSeries F M₀ O))
    (hQR : letI : IsDomain (FormalQSeries F M₀ O) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
      ∀ z : Y.functionField, Q z = formalQSeriesFracOfLe hMb O (R z))
    {S : Subgroup (𝓞 F)ˣ} (hUS : U' ≤ S) :
    letI : IsDomain (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).T := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).M_hi O) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₀ O) := isDomain_formalQSeries
    ∃ hM' : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).M_hi,
      fullLat (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).M_hi ≤ (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).L ∧
      (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).U ≤ S ∧
      ringKrullDim (Y.presheaf.stalk (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).c) ≤ ringKrullDim (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).T ∧
      toZ (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).c = D_Z.c ∧
      ∀ z : Y.functionField,
        chartFracMap (chartToFQS (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF) (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).M_hi le_rfl)
          (chartToFQS_injective (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF) (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF).M_hi le_rfl)
          (chartFuncFieldQExp (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF) z) =
        formalQSeriesFracOfLe hM' O (R z) := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ O) := isDomain_formalQSeries
  refine ⟨hMb, fun _ hν ↦ hν, hUS,
    ringKrullDim_stalk_le_ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le
      U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF,
    ofProperQAux_c D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd
      hd_mem Q hQ_unit hQ_FF, fun z ↦ ?_⟩
  have h1 := chartFuncFieldQExp_ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀
    hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF z
  have e2 := chartFracMap_comp' (fullLatToFQS (O := O) M U' hU') (fullLatToFQS_injective M U' hU')
    (formalQSeriesOfLe (le_refl (M : FractionalIdeal (𝓞 F)⁰ F)) O) (formalQSeriesOfLe_injective' _ _)
    (chartFuncFieldQExp (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU'
        hU_le hd hd_mem Q hQ_unit hQ_FF) z)
  refine e2.symm.trans ?_
  rw [h1]
  change formalQSeriesFracOfLe (le_refl (M : FractionalIdeal (𝓞 F)⁰ F)) O (Q z) = _
  rw [hQR z, formalQSeriesFracOfLe_trans']
  rfl

end ProperQProps

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
