module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ChartBasicOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.DescentHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
import Mathlib.Tactic.HaveI

/-!
# Transport of Function-Field `q`-Expansions Along Chart Constructions (`ChartFFQ`)

1. `chartFuncFieldQExp_stalk`: `chartFuncFieldQExp D` restricted to the cusp stalk is `D.ψ`.
2. `chartFracMap ι`: induced map of fraction fields for an injective `ι : D_Y.T →+* D_X.T`.
3. `chartFuncFieldQExp_comp_of_φ`: if `D_X.φ = ι ∘ D_Y.ψ ∘ germ ∘ π^*` on `Γ(X, D_X.W)`, then
   `chartFuncFieldQExp D_X = chartFracMap ι ∘ chartFuncFieldQExp D_Y ∘ π^*`.
4. Instances: `descendId`, `chartOfOpenImmersion`, `restrictBasicOpen`, `restrictToOpen`.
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

section ChartFFQ

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- `chartFuncFieldQExp D` on cusp-stalk elements is `algebraMap ∘ D.ψ`. -/
theorem chartFuncFieldQExp_stalk {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    (s : Y.presheaf.stalk D.c) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    chartFuncFieldQExp D ((Y.presheaf.stalkSpecializes (genericPoint_specializes D.c)).hom s) =
      algebraMap D.T _ (D.ψ s) := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.c) := (Y.presheaf.germ D.W D.c D.hc_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
      (Y.presheaf.stalk D.c) := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
  have h : (chartFuncFieldQExp D).comp
        (Y.presheaf.stalkSpecializes (genericPoint_specializes D.c)).hom =
      (algebraMap D.T _).comp D.ψ :=
    IsLocalization.ringHom_ext (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
      (RingHom.ext fun b ↦ by
        change chartFuncFieldQExp D ((Y.presheaf.stalkSpecializes _).hom
            (Y.presheaf.germ D.W D.c D.hc_mem b)) =
          algebraMap D.T _ (D.ψ (Y.presheaf.germ D.W D.c D.hc_mem b))
        rw [D.hψ_germ, ← chartFuncFieldQExp_germ D b]
        congr 1
        exact TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf D.hc_mem _ b)
  exact RingHom.congr_fun h s

/-- Fraction-field map induced by an injective chart-ring map. -/
def chartFracMap {T₁ T₂ : Type} [CommRing T₁] [IsDomain T₁] [CommRing T₂] [IsDomain T₂]
    (ι : T₁ →+* T₂) (hι : Function.Injective ι) : FractionRing T₁ →+* FractionRing T₂ :=
  IsFractionRing.lift (A := T₁) (g := (algebraMap T₂ _).comp ι)
    ((IsFractionRing.injective T₂ _).comp hι)

theorem chartFracMap_algebraMap {T₁ T₂ : Type} [CommRing T₁] [IsDomain T₁] [CommRing T₂]
    [IsDomain T₂] (ι : T₁ →+* T₂) (hι : Function.Injective ι) (t : T₁) :
    chartFracMap ι hι (algebraMap T₁ _ t) = algebraMap T₂ _ (ι t) :=
  IsFractionRing.lift_algebraMap _ t

theorem chartFracMap_id {T : Type} [CommRing T] [IsDomain T] (z : FractionRing T) :
    chartFracMap (RingHom.id T) Function.injective_id z = z := by
  have h : chartFracMap (RingHom.id T) Function.injective_id = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := T) fun t ↦ chartFracMap_algebraMap _ _ t
  exact RingHom.congr_fun h z

/-- Transport of `chartFuncFieldQExp` along a dominant `π : Y ⟶ X` from a section-level identity
`D_X.φ = ι ∘ D_Y.ψ ∘ germ ∘ π^*`. -/
theorem chartFuncFieldQExp_comp_of_φ {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [IsLocallyNoetherian X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_X : FormalCuspChartData (F := F) O toXBase) (D_Y : FormalCuspChartData (F := F) O toYBase)
    (π : Y ⟶ X) [IsDominant π] (hc : D_Y.c ∈ π ⁻¹ᵁ D_X.W)
    (ι : D_Y.T →+* D_X.T) (hι : Function.Injective ι)
    (hφ : ∀ b : Γ(X, D_X.W),
      D_X.φ b = ι (D_Y.ψ (Y.presheaf.germ (π ⁻¹ᵁ D_X.W) D_Y.c hc (π.app D_X.W b)))) :
    letI : IsDomain D_X.T := isDomain_formalRingQ0Lat
    letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
    ∀ z : X.functionField, chartFuncFieldQExp D_X z =
      chartFracMap ι hι (chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom z)) := by
  let _ : IsDomain D_X.T := isDomain_formalRingQ0Lat
  let _ : IsDomain D_Y.T := isDomain_formalRingQ0Lat
  let _ : Nonempty D_X.W := ⟨⟨D_X.c, D_X.hc_mem⟩⟩
  let _ : Algebra Γ(X, D_X.W) X.functionField := (X.germToFunctionField D_X.W).hom.toAlgebra
  have _ : IsFractionRing Γ(X, D_X.W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X D_X.W D_X.hW
  have hring : chartFuncFieldQExp D_X =
      ((chartFracMap ι hι).comp (chartFuncFieldQExp D_Y)).comp (dominantFunctionFieldMap π).hom :=
    IsFractionRing.ringHom_ext (A := Γ(X, D_X.W)) fun b ↦ by
      change chartFuncFieldQExp D_X ((X.germToFunctionField D_X.W).hom b) =
        chartFracMap ι hι (chartFuncFieldQExp D_Y
          ((dominantFunctionFieldMap π).hom ((X.germToFunctionField D_X.W).hom b)))
      have hg : (dominantFunctionFieldMap π).hom ((X.germToFunctionField D_X.W).hom b) =
          (Y.presheaf.stalkSpecializes (genericPoint_specializes D_Y.c)).hom
            (Y.presheaf.germ (π ⁻¹ᵁ D_X.W) D_Y.c hc (π.app D_X.W b)) := by
        rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
        exact ConcreteCategory.congr_hom
          (germToFunctionField_comp_dominantFunctionFieldMap π D_X.W) b
      rw [chartFuncFieldQExp_germ D_X b, hg, chartFuncFieldQExp_stalk D_Y, chartFracMap_algebraMap,
        hφ b]
  exact fun z ↦ RingHom.congr_fun hring z

/-- `descendId` transports `chartFuncFieldQExp` (with `ι = id`). -/
theorem chartFuncFieldQExp_descendId {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (W_X : X.Opens) (hW_X : IsAffineOpen W_X) (hcW : π D_Y.c ∈ W_X) (hfinq) (hdim_X) :
    letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
    ∀ z : X.functionField,
      chartFuncFieldQExp
          (FormalCuspChartData.descendId D_Y hnorm_X hGR_X π hπ_over W_X hW_X hcW hfinq hdim_X) z =
        chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom z) := by
  let _ : IsDomain D_Y.T := isDomain_formalRingQ0Lat
  let D_X := FormalCuspChartData.descendId D_Y hnorm_X hGR_X π hπ_over W_X hW_X hcW hfinq hdim_X
  have h := chartFuncFieldQExp_comp_of_φ D_X D_Y π hcW (RingHom.id _) Function.injective_id
    (fun b ↦ by
      rw [← D_X.hψ_germ]
      have hg := Scheme.Hom.germ_stalkMap_apply π W_X D_Y.c hcW b
      change D_Y.ψ (π.stalkMap D_Y.c (X.presheaf.germ W_X (π D_Y.c) hcW b)) =
        D_Y.ψ (Y.presheaf.germ (π ⁻¹ᵁ W_X) D_Y.c hcW (π.app W_X b))
      rw [hg])
  exact fun z ↦ (h z).trans (chartFracMap_id _)

/-- `chartOfOpenImmersion` transports `chartFuncFieldQExp` (with `ι = id`). -/
theorem chartFuncFieldQExp_chartOfOpenImmersion {Y₁ Y₂ : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y₁] [IsLocallyNoetherian Y₁]
    [AlgebraicGeometry.IsIntegral Y₂] [IsLocallyNoetherian Y₂]
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁) (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] [IsDominant ι]
    (hι_over : ι ≫ toBase₂ = toBase₁) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    ∀ z : Y₂.functionField,
      chartFuncFieldQExp (chartOfOpenImmersion D ι hι_over) z =
        chartFuncFieldQExp D ((dominantFunctionFieldMap ι).hom z) := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let D₂ := chartOfOpenImmersion D ι hι_over
  have hpre : ι ⁻¹ᵁ D₂.W = D.W := openImmersion_preimage_opensRange ι D.hW
  have hc : D.c ∈ ι ⁻¹ᵁ D₂.W := by rw [hpre]; exact D.hc_mem
  have h := chartFuncFieldQExp_comp_of_φ D₂ D ι hc (RingHom.id _) Function.injective_id
    (fun b ↦ by
      change D.φ ((ι.appLE D₂.W D.W hpre.ge) b) = D.ψ _
      rw [← D.hψ_germ]
      congr 1
      exact (Y₁.presheaf.germ_res_apply (homOfLE hpre.ge) D.c D.hc_mem (ι.app D₂.W b)))
  exact fun z ↦ (h z).trans (chartFracMap_id _)

/-- `restrictBasicOpen` does not change `chartFuncFieldQExp`. -/
theorem chartFuncFieldQExp_restrictBasicOpen {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    (s : Γ(Y, D.W)) (hcs : D.c ∈ Y.basicOpen s) :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    ∀ z : Y.functionField, chartFuncFieldQExp (D.restrictBasicOpen s hcs) z = chartFuncFieldQExp D z := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let D_s := D.restrictBasicOpen s hcs
  let _ : IsDomain D_s.T := isDomain_formalRingQ0Lat
  let _ : Nonempty D_s.W := ⟨⟨D_s.c, D_s.hc_mem⟩⟩
  let _ : Algebra Γ(Y, D_s.W) Y.functionField := (Y.germToFunctionField D_s.W).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, D_s.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y D_s.W D_s.hW
  have hring : chartFuncFieldQExp D_s = chartFuncFieldQExp D :=
    IsFractionRing.ringHom_ext (A := Γ(Y, D_s.W)) fun b ↦ by
      change chartFuncFieldQExp D_s ((Y.germToFunctionField D_s.W).hom b) =
        chartFuncFieldQExp D ((Y.germToFunctionField D_s.W).hom b)
      rw [chartFuncFieldQExp_germ D_s b, ← D_s.hψ_germ b]
      change algebraMap D.T (FractionRing D.T) (D.ψ (Y.presheaf.germ D_s.W D.c hcs b)) = _
      rw [← chartFuncFieldQExp_stalk D]
      congr 1
      exact TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hcs _ b
  exact fun z ↦ RingHom.congr_fun hring z

/-- `restrictToOpen`: `chartFuncFieldQExp D = chartFuncFieldQExp (D.restrictToOpen V hWV) ∘ V.ι^*`. -/
theorem chartFuncFieldQExp_restrictToOpen {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    (V : Y.Opens) (hWV : D.W ≤ V) [Nonempty V] [AlgebraicGeometry.IsIntegral V.toScheme]
    [IsLocallyNoetherian V.toScheme] [IsDominant V.ι] :
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    ∀ z : Y.functionField, chartFuncFieldQExp D z =
      chartFuncFieldQExp (D.restrictToOpen V hWV) ((dominantFunctionFieldMap V.ι).hom z) := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let D_V := D.restrictToOpen V hWV
  let _ : IsDomain D_V.T := isDomain_formalRingQ0Lat
  have hc : D_V.c ∈ V.ι ⁻¹ᵁ D.W := D.hc_mem
  have h := chartFuncFieldQExp_comp_of_φ D D_V V.ι hc (RingHom.id _) Function.injective_id
    (fun b ↦ by
      have hsg0 := Scheme.Hom.germ_stalkMap_apply V.ι D.W D_V.c hc b
      change D.φ b = D.ψ ((inv (V.ι.stalkMap D_V.c)).hom
        (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ D.W) D_V.c hc (V.ι.app D.W b)))
      rw [← hsg0, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply]
      exact (D.hψ_germ b).symm)
  exact fun z ↦ (h z).trans (chartFracMap_id _)

end ChartFFQ

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
