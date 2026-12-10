module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteCoverChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperDescent
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Chart Points From Function-Field `q`-Expansions (`ChartPointFFQ`)

`map_c_eq_of_chartFuncFieldQExp`: if `π : Y ⟶ Z` (dominant) maps the cusp of `D_Y` into `D_Z.W` and
`chartFuncFieldQExp D_Y ∘ π^* = chartFracMap ι ∘ chartFuncFieldQExp D_Z` for a local injective
`ι : D_Z.T →+* D_Y.T`, then `π D_Y.c = D_Z.c`. Also `chartToFQS` (series embedding of a chart ring).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section ChartPointFFQ

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Extension by zero of formal `q`-series along `M₁ ≤ M₂` is injective. -/
lemma formalQSeriesOfLe_injective' {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] :
    Function.Injective (formalQSeriesOfLe hle R) := fun f g h ↦ by
  classical
  ext ν
  have h1 := congrArg (fun x : FormalQSeries F M₂ R ↦ x.coeff ⟨ν.1, hle ν.2.1, ν.2.2⟩) h
  change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then g.coeff ⟨ν.1, h, ν.2.2⟩ else 0) at h1
  simpa [ν.2.1] using h1

/-- Series embedding `D.T →+* FormalQSeries F M O` for `D.M_hi ≤ M`. -/
def chartToFQS {Z : Scheme.{0}} {toZBase : Z ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toZBase) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hM₀ : (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M) : D.T →+* FormalQSeries F M O :=
  (formalQSeriesOfLe hM₀ O).comp
    ((FormalRingQ0 _ _ _ O).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ O).subtype)

lemma chartToFQS_injective {Z : Scheme.{0}} {toZBase : Z ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toZBase) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hM₀ : (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M) : Function.Injective (chartToFQS D M hM₀) :=
  (formalQSeriesOfLe_injective' hM₀ O).comp (Subtype.val_injective.comp Subtype.val_injective)

/-- The cusp of a chart is determined by its function-field `q`-expansion. -/
theorem map_c_eq_of_chartFuncFieldQExp {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (D_Z : FormalCuspChartData (F := F) O toZBase)
    (π : Y ⟶ Z) [IsDominant π] (hc : π D_Y.c ∈ D_Z.W)
    (ι : D_Z.T →+* D_Y.T) (hι : Function.Injective ι) (hloc : IsLocalHom ι)
    (hFF : letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
      letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
      ∀ w : Z.functionField, chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap ι hι (chartFuncFieldQExp D_Z w)) :
    π D_Y.c = D_Z.c := by
  have := hloc
  let _ : IsDomain D_Y.T := isDomain_formalRingQ0Lat
  let _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  let _ : Nonempty D_Z.W := ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  have hc' : D_Y.c ∈ π ⁻¹ᵁ D_Z.W := hc
  have hψ (b : Γ(Z, D_Z.W)) :
      D_Y.ψ (Y.presheaf.germ (π ⁻¹ᵁ D_Z.W) D_Y.c hc' (π.app D_Z.W b)) = ι (D_Z.φ b) := by
    apply IsFractionRing.injective D_Y.T (FractionRing D_Y.T)
    rw [← chartFuncFieldQExp_stalk D_Y, TopCat.Presheaf.germ_stalkSpecializes_apply,
      ← chartFracMap_algebraMap ι hι, ← chartFuncFieldQExp_germ D_Z b, ← hFF]
    congr 1
    exact (ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap π D_Z.W) b).symm
  have hp_eq : D_Z.hW.primeIdealOf ⟨π D_Y.c, hc⟩ = D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩ := by
    rw [D_Z.primeIdeal_eq]; refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
    rw [mem_primeIdealOf_iff_not_isUnit_germ D_Z.hW hc b, Ideal.mem_comap, mem_maximalIdeal,
      mem_nonunits_iff]
    have h1 : IsUnit (Z.presheaf.germ D_Z.W (π D_Y.c) hc b) ↔
        IsUnit (Y.presheaf.germ (π ⁻¹ᵁ D_Z.W) D_Y.c hc' (π.app D_Z.W b)) := by
      rw [← Scheme.Hom.germ_stalkMap_apply π D_Z.W D_Y.c hc b]
      exact ⟨fun h ↦ h.map (π.stalkMap D_Y.c).hom,
        fun h ↦ isUnit_of_map_unit (π.stalkMap D_Y.c).hom _ h⟩
    have h2 : IsUnit (Y.presheaf.germ (π ⁻¹ᵁ D_Z.W) D_Y.c hc' (π.app D_Z.W b)) ↔
        IsUnit (ι (D_Z.φ b)) := by
      rw [← hψ b]; exact ⟨fun h ↦ h.map D_Y.ψ, fun h ↦ isUnit_of_map_unit D_Y.ψ _ h⟩
    have h3 : IsUnit (ι (D_Z.φ b)) ↔ IsUnit (D_Z.evalHom b) := by
      rw [show IsUnit (ι (D_Z.φ b)) ↔ IsUnit (D_Z.φ b) from
        ⟨fun h ↦ isUnit_of_map_unit ι _ h, fun h ↦ h.map ι⟩,
        isUnit_iff_constCoeff_formalRingQ0Lat]; rfl
    rw [h1, h2, h3]
  have hpt := congrArg D_Z.hW.fromSpec hp_eq
  rwa [D_Z.hW.fromSpec_primeIdealOf ⟨π D_Y.c, hc⟩,
    D_Z.hW.fromSpec_primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩] at hpt

end ChartPointFFQ

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
