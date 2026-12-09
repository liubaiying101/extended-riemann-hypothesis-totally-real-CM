module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPointFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteCoverQExpK
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChartLemmas
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.HaveI

/-!
# Chart Transfer along a Finite Cover from a `q`-Expansion (`FiniteQExpChart`)

`FormalCuspChartData.ofFiniteQ`: for a finite dominant `toZ : Y ⟶ Z` and a unit-invariant
function-field `q`-expansion `Q : K(Y) →+* Frac(FormalQSeries F M O)` compatible with a chart
`D_Z` on `Z`, the transferred chart on `Y` with ring `FullLatT M U'`. Exports its function-field
`q`-expansion (`= Q`), its cusp (`↦ D_Z.c`) and its stalk-dimension bound.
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

section FormalQSeriesOfLeTrans

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Transitivity of extension by zero of formal `q`-series. -/
lemma formalQSeriesOfLe_trans' {M₁ M₂ M₃ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h₁₂ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (h₂₃ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₃)
    (R : Type*) [CommRing R] (f : FormalQSeries F M₁ R) :
    formalQSeriesOfLe h₂₃ R (formalQSeriesOfLe h₁₂ R f) = formalQSeriesOfLe (h₁₂.trans h₂₃) R f := by
  classical
  apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M₂ : FractionalIdeal (𝓞 F)⁰ F) then
      (if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h', ν.2.2⟩ else 0) else 0) =
    if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0
  by_cases h1 : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
  · simp [h1, h₁₂ h1]
  · simp [h1]

/-- Extension by zero along `M ≤ M` is the identity. -/
lemma formalQSeriesOfLe_rfl' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (R : Type*) [CommRing R]
    (f : FormalQSeries F M R) : formalQSeriesOfLe (le_refl (M : FractionalIdeal (𝓞 F)⁰ F)) R f = f := by
  classical
  apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) = f.coeff ν
  simp [ν.2.1]

/-- Transitivity of `formalQSeriesFracOfLe`. -/
lemma formalQSeriesFracOfLe_trans' {M₁ M₂ M₃ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h₁₂ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (h₂₃ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₃)
    (R : Type*) [CommRing R] [IsDomain R] :
    letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₃ R) := isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F M₁ R),
      formalQSeriesFracOfLe h₂₃ R (formalQSeriesFracOfLe h₁₂ R x) =
        formalQSeriesFracOfLe (h₁₂.trans h₂₃) R x := by
  let _ : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₃ R) := isDomain_formalQSeries
  have h : (formalQSeriesFracOfLe h₂₃ R).comp (formalQSeriesFracOfLe h₁₂ R) =
      formalQSeriesFracOfLe (h₁₂.trans h₂₃) R :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F M₁ R) fun t ↦ by
      rw [RingHom.comp_apply, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap,
        formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_trans']
  exact fun x ↦ RingHom.congr_fun h x

/-- `formalQSeriesFracOfLe` along `M ≤ M` is the identity. -/
lemma formalQSeriesFracOfLe_rfl' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (R : Type*) [CommRing R]
    [IsDomain R] :
    letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F M R),
      formalQSeriesFracOfLe (le_refl (M : FractionalIdeal (𝓞 F)⁰ F)) R x = x := by
  let _ : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
  have h : formalQSeriesFracOfLe (le_refl (M : FractionalIdeal (𝓞 F)⁰ F)) R = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F M R) fun t ↦ by
      rw [formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_rfl']; rfl
  exact fun x ↦ RingHom.congr_fun h x

end FormalQSeriesOfLeTrans

section FiniteQExpChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O]
  {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
  [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
  {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
  (D_Z : FormalCuspChartData (F := F) O toZBase)
  (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
  (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
  (toZ : Y ⟶ Z) [IsFinite toZ] [IsDominant toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
  (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W))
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

omit [CharZero O] [IsLocallyNoetherian Y] [IsNormalScheme Y] [IsFinite toZ] in
include hW_ne hQ_FF in
/-- Section-level compatibility of `Q` with `D_Z.φ`. -/
lemma finiteQ_compat :
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ b : Γ(Z, D_Z.W), Q ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom (toZ.app D_Z.W b)) =
      algebraMap (FormalQSeries F M O) _ (formalQSeriesOfLe hM₀ O (D_Z.φ b).1.1) := by
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  intro b
  have _ : Nonempty D_Z.W := ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  have _ : Nonempty (toZ ⁻¹ᵁ D_Z.W) := hW_ne
  have h1 : (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom (toZ.app D_Z.W b) =
      (dominantFunctionFieldMap toZ).hom ((Z.germToFunctionField D_Z.W).hom b) :=
    (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap toZ D_Z.W) b).symm
  rw [h1, hQ_FF, chartFuncFieldQExp_germ D_Z b]
  exact chartFracMap_algebraMap (chartToFQS D_Z M hM₀) (chartToFQS_injective D_Z M hM₀) (D_Z.φ b)

/-- The chart transferred along the finite cover `toZ` from the `q`-expansion `Q`. -/
def FormalCuspChartData.ofFiniteQ : FormalCuspChartData (F := F) O toYBase :=
  D_Z.ofFiniteCover hdim_Z inferInstance hGR_Y toZ htoZ_over hW_ne
    (formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := le_rfl)
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul M U') O)
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_constHom hL_le hM₀ hU_le O)
    (fcQExpK toZ D_Z M hM₀ U' hU' Q hQ_unit (finiteQ_compat D_Z toZ hW_ne M hM₀ Q hQ_FF))
    (fcQExpK_compat toZ D_Z M hM₀ U' hU' Q hQ_unit (finiteQ_compat D_Z toZ hW_ne M hM₀ Q hQ_FF)
      hL_le hU_le)

/-- The function-field `q`-expansion of `ofFiniteQ` recovers `Q`. -/
theorem chartFuncFieldQExp_ofFiniteQ :
    letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ z : Y.functionField,
      chartFracMap (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU')
        (chartFuncFieldQExp (FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M
          hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF) z) = Q z := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  have hc := finiteQ_compat D_Z toZ hW_ne M hM₀ Q hQ_FF
  intro z
  have h1 := chartFuncFieldQExp_ofFiniteCover D_Z hdim_Z inferInstance hGR_Y toZ htoZ_over hW_ne _
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_constHom hL_le hM₀ hU_le O) _
    (fcQExpK_compat toZ D_Z M hM₀ U' hU' Q hQ_unit hc hL_le hU_le) z
  refine (congrArg (chartFracMap (fullLatToFQS M U' hU' (O := O))
    (fullLatToFQS_injective M U' hU')) h1).trans ?_
  exact fcQExpK_spec toZ D_Z M hM₀ U' hU' Q hQ_unit hc z

/-- The cusp of `ofFiniteQ` lies over the cusp of `D_Z`. -/
theorem ofFiniteQ_c :
    toZ (FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU' hU_le
      hd hd_mem Q hQ_unit hQ_FF).c = D_Z.c := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  let D := FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU'
    hU_le hd hd_mem Q hQ_unit hQ_FF
  let ι_T := formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := le_rfl)
    (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul M U') O
  have hι_inj : Function.Injective ι_T := OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O
  let _ : IsLocalRing D_Z.T := isLocalRing_formalRingQ0Lat
  let _ : IsLocalRing (FullLatT M U' hU' O) := isLocalRing_formalRingQ0Lat
  have hloc : IsLocalHom ι_T :=
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O).isLocalHom hι_inj
  have hD := chartFuncFieldQExp_ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU'
    hU_le hd hd_mem Q hQ_unit hQ_FF
  refine map_c_eq_of_chartFuncFieldQExp D D_Z toZ D.hc_mem ι_T hι_inj hloc fun w ↦ ?_
  apply (chartFracMap (fullLatToFQS M U' hU' (O := O)) (fullLatToFQS_injective M U' hU')).injective
  refine (hD _).trans ?_
  exact (hQ_FF w).trans
    (chartFracMap_comp' ι_T hι_inj (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU') _).symm

/-- Stalk-dimension bound at the cusp of `ofFiniteQ`. -/
theorem ringKrullDim_stalk_le_ofFiniteQ :
    ringKrullDim (Y.presheaf.stalk (FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over
      hW_ne M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).c) ≤
      ringKrullDim (FullLatT M U' hU' O) := by
  let D := FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU'
    hU_le hd hd_mem Q hQ_unit hQ_FF
  have hc : toZ D.c = D_Z.c := ofFiniteQ_c D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU'
    hU_le hd hd_mem Q hQ_unit hQ_FF
  have h1 := ringKrullDim_stalk_le_of_finite toZ D_Z.hW D.hc_mem
  rw [hc] at h1
  exact h1.trans (hdim_Z.trans (ringKrullDim_le_of_isIntegral_injective _
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)))

end FiniteQExpChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
