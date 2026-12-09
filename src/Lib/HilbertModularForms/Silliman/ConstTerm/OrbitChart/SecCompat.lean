module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPointFFQ
import Mathlib.Tactic.HaveI

/-!
# Chart Section Compatibility From Function-Field `q`-Expansions (`SecCompat`)

1. `section_comp_eq_of_chartFuncFieldQExp`: if `π : Y ⟶ Z` (dominant) maps `D_Y.c` into
   `D_Z.W` and `chartFuncFieldQExp D_Y ∘ π^* = chartFracMap ι ∘ chartFuncFieldQExp D_Z` for an
   injective `ι : D_Z.T →+* D_Y.T` preserving `FormalRingQ0Lat.constCoeffHom O`, then
   `D_Y.section_ ≫ π = D_Z.section_`.
2. `section_comp_eq_of_chartFuncFieldQExp_le`: specialization to `ι = formalRingQ0LatOfLeUnitLe`,
   discharging the constant-coefficient hypothesis via `constCoeffHom_formalRingQ0LatOfLeUnitLe`.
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

section SecCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- If `π : Y ⟶ Z` (dominant) sends `D_Y.c` into `D_Z.W` and intertwines `chartFuncFieldQExp`
along an injective `ι : D_Z.T →+* D_Y.T` preserving `constCoeffHom`, then
`D_Y.section_ ≫ π = D_Z.section_`. -/
theorem section_comp_eq_of_chartFuncFieldQExp {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (D_Z : FormalCuspChartData (F := F) O toZBase)
    (π : Y ⟶ Z) [IsDominant π] (hc : π D_Y.c ∈ D_Z.W)
    (ι : D_Z.T →+* D_Y.T) (hι : Function.Injective ι)
    (hconst : ∀ t, FormalRingQ0Lat.constCoeffHom O (ι t) = FormalRingQ0Lat.constCoeffHom O t)
    (hFF : letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
      letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
      ∀ w : Z.functionField, chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap ι hι (chartFuncFieldQExp D_Z w)) :
    D_Y.section_ ≫ π = D_Z.section_ := by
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
  obtain ⟨s, hs_le, hcs⟩ :=
    D_Y.hW.exists_basicOpen_le (V := π ⁻¹ᵁ D_Z.W ⊓ D_Y.W) ⟨D_Y.c, ⟨hc', D_Y.hc_mem⟩⟩ D_Y.hc_mem
  let D_s := D_Y.restrictBasicOpen s hcs
  have hs_pre : D_s.W ≤ π ⁻¹ᵁ D_Z.W := hs_le.trans inf_le_left
  have hsec_s : D_s.section_ = D_Y.section_ := by
    let res : Γ(Y, D_Y.W) →+* Γ(Y, D_s.W) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom
    have hev : D_s.evalHom.comp res = D_Y.evalHom := RingHom.ext fun a ↦ by
      change FormalRingQ0Lat.constCoeffHom O
          ((D_Y.restrictBasicOpen s hcs).φ (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op a)) = _
      rw [D_Y.restrictBasicOpen_app_res a]; rfl
    have hW := D_Y.hW.SpecMap_appLE_fromSpec (𝟙 Y) D_s.hW (Y.basicOpen_le s)
    have hW' : Spec.map (CommRingCat.ofHom res) ≫ D_Y.hW.fromSpec = D_s.hW.fromSpec := by
      unfold Scheme.Hom.appLE at hW; simp only [Category.comp_id] at hW; exact hW
    dsimp only [FormalCuspChartData.section_]
    rw [← hW', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hev]
  have hWπ : Spec.map (π.appLE D_Z.W D_s.W hs_pre) ≫ D_Z.hW.fromSpec = D_s.hW.fromSpec ≫ π :=
    D_Z.hW.SpecMap_appLE_fromSpec π D_s.hW hs_pre
  have hevπ : D_s.evalHom.comp (π.appLE D_Z.W D_s.W hs_pre).hom = D_Z.evalHom :=
    RingHom.ext fun b ↦ by
      change FormalRingQ0Lat.constCoeffHom O (D_s.φ (π.appLE D_Z.W D_s.W hs_pre b)) =
        FormalRingQ0Lat.constCoeffHom O (D_Z.φ b)
      have hgerm : Y.presheaf.germ D_s.W D_Y.c hcs (π.appLE D_Z.W D_s.W hs_pre b) =
          Y.presheaf.germ (π ⁻¹ᵁ D_Z.W) D_Y.c hc' (π.app D_Z.W b) :=
        Y.presheaf.germ_res_apply (homOfLE hs_pre) D_Y.c hcs (π.app D_Z.W b)
      have h1 : FormalRingQ0Lat.constCoeffHom O (D_s.φ (π.appLE D_Z.W D_s.W hs_pre b)) =
          FormalRingQ0Lat.constCoeffHom O
            (D_Y.ψ (Y.presheaf.germ D_s.W D_Y.c hcs (π.appLE D_Z.W D_s.W hs_pre b))) :=
        congrArg (FormalRingQ0Lat.constCoeffHom O) (D_s.hψ_germ _).symm
      rw [h1, hgerm, hψ b, hconst]
  rw [← hsec_s]
  dsimp only [FormalCuspChartData.section_]
  rw [Category.assoc, ← hWπ, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (D_s.evalHom.comp (π.appLE D_Z.W D_s.W hs_pre).hom)) ≫
      D_Z.hW.fromSpec = _
  rw [hevπ]

/-- Specialization of `section_comp_eq_of_chartFuncFieldQExp` to the canonical lattice/unit
inclusion `ι = formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le O`. -/
theorem section_comp_eq_of_chartFuncFieldQExp_le {Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (D_Z : FormalCuspChartData (F := F) O toZBase)
    (π : Y ⟶ Z) [IsDominant π] (hc : π D_Y.c ∈ D_Z.W)
    (hL_le : D_Z.L ≤ D_Y.L) (hM_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ D_Y.M_hi)
    (hU_le : D_Y.U ≤ D_Z.U)
    (hFF : letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
      letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
      ∀ w : Z.functionField, chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap
          (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
            (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
          (MultiCusp.formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
            (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
          (chartFuncFieldQExp D_Z w)) :
    D_Y.section_ ≫ π = D_Z.section_ :=
  section_comp_eq_of_chartFuncFieldQExp D_Y D_Z π hc
    (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
    (MultiCusp.formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
    (fun t ↦ MultiCusp.constCoeffHom_formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le O t)
    hFF

end SecCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
