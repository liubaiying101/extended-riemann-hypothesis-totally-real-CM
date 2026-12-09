module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableAugIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CompletionCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.SecCompat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Chart Prime Points (`ChartPrimePoint`)

1. `chartPrimePoint`: scheme point `D.hW.fromSpec ⟨Q.comap D.φ, ...⟩` cut out by a prime `Q : Ideal D.T`.
2. `chartPrimePoint_of_section`: equals `sec (genericPoint (Spec (.of O)))` when `Q` lies over
   `ker (sectionCompletedEvalHom D sec hpt)`.
3. `map_chartPrimePoint` / `map_chartPrimePoint_le`: functoriality along a dominant morphism
   `π : Y ⟶ Z` intertwining `chartFuncFieldQExp`.
4. `augIdeal_le_of_comap`: transfer of `FormalRingQ0Lat.augIdeal O ≤ Q.comap ι` up
   `ι = formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le O` via `augIdeal_le_prime_of_commensurable`.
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

section ChartPrimePoint

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- The scheme point of `Y` cut out on the affine chart `D.hW` by pulling a prime `Q : Ideal D.T`
back along `D.φ : Γ(Y, D.W) →+* D.T`. -/
def chartPrimePoint {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (Q : Ideal D.T) [Q.IsPrime] : Y :=
  D.hW.fromSpec ⟨Q.comap D.φ, Ideal.comap_isPrime D.φ Q⟩

/-- `chartPrimePoint D Q` always lies in `D.W`. -/
theorem chartPrimePoint_mem {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (Q : Ideal D.T) [Q.IsPrime] :
    chartPrimePoint D Q ∈ D.W :=
  D.hW.range_fromSpec.le ⟨⟨Q.comap D.φ, Ideal.comap_isPrime D.φ Q⟩, rfl⟩

/-- If `sec : Spec (.of O) ⟶ Y` meets `D.c` at `closedPoint O` and `Q` lies over
`ker (sectionCompletedEvalHom D sec hpt)`, then `chartPrimePoint D Q = sec (genericPoint (Spec (.of O)))`. -/
theorem chartPrimePoint_of_section {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase)
    (sec : Spec (.of O) ⟶ Y) (hpt : sec (closedPoint O) = D.c)
    (Q : Ideal D.T) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom D.ψ) =
      RingHom.ker (sectionCompletedEvalHom D sec hpt)) :
    chartPrimePoint D Q = sec (genericPoint (Spec (.of O))) := by
  dsimp only [chartPrimePoint]
  rw [← specMap_sectionOpenEvalHom D sec hpt, Scheme.Hom.comp_apply]
  congr 1
  apply PrimeSpectrum.ext
  ext a
  change D.φ a ∈ Q ↔
    sectionOpenEvalHom D sec hpt a ∈ (genericPoint (Spec (.of O))).asIdeal
  rw [congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of O))]
  change D.φ a ∈ Q ↔ sectionOpenEvalHom D sec hpt a ∈ (⊥ : Ideal O)
  rw [Ideal.mem_bot]
  let r := Y.presheaf.germ D.W D.c D.hc_mem a
  let r_hat := AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r
  have h1 : formalRingQ0LatAdicLiftHom D.ψ r_hat = D.φ a := by
    change formalRingQ0LatAdicLiftHom D.ψ (AdicCompletion.of _ _ r) = D.φ a
    rw [formalRingQ0LatAdicLiftHom_of, D.hψ_germ]
  have h2 : sectionCompletedEvalHom D sec hpt r_hat = sectionOpenEvalHom D sec hpt a := by
    change sectionCompletedEvalHom D sec hpt (AdicCompletion.of _ _ r) = sectionOpenEvalHom D sec hpt a
    rw [sectionCompletedEvalHom_of, sectionStalkEvalHom_germ]
  rw [← h1, ← h2]
  have h3 : formalRingQ0LatAdicLiftHom D.ψ r_hat ∈ Q ↔
      r_hat ∈ RingHom.ker (sectionCompletedEvalHom D sec hpt) := by
    change r_hat ∈ Q.comap (formalRingQ0LatAdicLiftHom D.ψ) ↔ _
    rw [hQ]
  exact h3.trans RingHom.mem_ker

/-- Functoriality of `chartPrimePoint` along a dominant morphism `π : Y ⟶ Z` intertwining
`chartFuncFieldQExp` along an injective `ι : D_Z.T →+* D_Y.T`. -/
theorem map_chartPrimePoint {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (D_Z : FormalCuspChartData (F := F) O toZBase)
    (π : Y ⟶ Z) [IsDominant π] (hc : π D_Y.c ∈ D_Z.W)
    (ι : D_Z.T →+* D_Y.T) (hι : Function.Injective ι)
    (hFF : letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
      letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
      ∀ w : Z.functionField, chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap ι hι (chartFuncFieldQExp D_Z w))
    (Q : Ideal D_Y.T) [Q.IsPrime] :
    π (chartPrimePoint D_Y Q) = chartPrimePoint D_Z (Q.comap ι) := by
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
  let φ_s : Γ(Y, D_s.W) →+* D_Y.T := D_s.φ
  have hs_pre : D_s.W ≤ π ⁻¹ᵁ D_Z.W := hs_le.trans inf_le_left
  let p_s : Spec Γ(Y, D_s.W) := ⟨Q.comap φ_s, Ideal.comap_isPrime φ_s Q⟩
  have hpt_s : chartPrimePoint D_Y Q = D_s.hW.fromSpec p_s := by
    let res : Γ(Y, D_Y.W) →+* Γ(Y, D_s.W) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom
    have hW := D_Y.hW.SpecMap_appLE_fromSpec (𝟙 Y) D_s.hW (Y.basicOpen_le s)
    have hW' : Spec.map (CommRingCat.ofHom res) ≫ D_Y.hW.fromSpec = D_s.hW.fromSpec := by
      unfold Scheme.Hom.appLE at hW; simp only [Category.comp_id] at hW; exact hW
    rw [← hW']
    change D_Y.hW.fromSpec ⟨Q.comap D_Y.φ, Ideal.comap_isPrime D_Y.φ Q⟩ =
      D_Y.hW.fromSpec (Spec.map (CommRingCat.ofHom res) p_s)
    congr 1; apply PrimeSpectrum.ext; ext a
    change D_Y.φ a ∈ Q ↔ φ_s (res a) ∈ Q
    have hφ_res : φ_s (res a) = D_Y.φ a := D_Y.restrictBasicOpen_app_res a
    rw [hφ_res]
  have hWπ : Spec.map (π.appLE D_Z.W D_s.W hs_pre) ≫ D_Z.hW.fromSpec = D_s.hW.fromSpec ≫ π :=
    D_Z.hW.SpecMap_appLE_fromSpec π D_s.hW hs_pre
  rw [hpt_s]
  change (D_s.hW.fromSpec ≫ π) p_s = chartPrimePoint D_Z (Q.comap ι)
  rw [← hWπ, Scheme.Hom.comp_apply]
  dsimp only [chartPrimePoint]
  congr 1; apply PrimeSpectrum.ext; ext b
  change φ_s (π.appLE D_Z.W D_s.W hs_pre b) ∈ Q ↔ ι (D_Z.φ b) ∈ Q
  have hgerm : Y.presheaf.germ D_s.W D_Y.c hcs (π.appLE D_Z.W D_s.W hs_pre b) =
      Y.presheaf.germ (π ⁻¹ᵁ D_Z.W) D_Y.c hc' (π.app D_Z.W b) :=
    Y.presheaf.germ_res_apply (homOfLE hs_pre) D_Y.c hcs (π.app D_Z.W b)
  have hD_s_ψ : φ_s (π.appLE D_Z.W D_s.W hs_pre b) =
      D_Y.ψ (Y.presheaf.germ D_s.W D_Y.c hcs (π.appLE D_Z.W D_s.W hs_pre b)) :=
    (D_s.hψ_germ _).symm
  rw [hD_s_ψ, hgerm, hψ b]

/-- Specialization of `map_chartPrimePoint` to `ι = formalRingQ0LatOfLeUnitLe`. -/
theorem map_chartPrimePoint_le {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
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
          (MultiCusp.formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le (hL₀ := D_Z.hL)
            (hL₁ := D_Y.hL) (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
          (chartFuncFieldQExp D_Z w))
    (Q : Ideal D_Y.T) [Q.IsPrime] :
    π (chartPrimePoint D_Y Q) =
      chartPrimePoint D_Z (Q.comap (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL)
        (hL₁ := D_Y.hL) (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)) :=
  map_chartPrimePoint D_Y D_Z π hc _ _ hFF Q

omit [IsAdicComplete (maximalIdeal O) O] in
/-- Transfer of `FormalRingQ0Lat.augIdeal O ≤ Q` up a commensurable lattice and finite-index unit
inclusion `formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le O` (wrapping
`CommensurableAugIdeal.augIdeal_le_prime_of_commensurable`). -/
theorem augIdeal_le_of_comap [CharZero O]
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    [(U₁.subgroupOf U₀).FiniteIndex]
    {Q : Ideal (FormalRingQ0Lat L₁ M_hi₁ hL₁ U₁ (hU_le.trans hU₀) hUL₁ O)} [Q.IsPrime]
    (hQ₀ : FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      (U := U₀) (hU := hU₀) (hUL := hUL₀) O ≤
        Q.comap (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL₁) O)) :
    FormalRingQ0Lat.augIdeal (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁)
      (U := U₁) (hU := hU_le.trans hU₀) (hUL := hUL₁) O ≤ Q :=
  augIdeal_le_prime_of_commensurable hL_le hM_le hd hd_mem hU_le hQ₀

end ChartPrimePoint

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
