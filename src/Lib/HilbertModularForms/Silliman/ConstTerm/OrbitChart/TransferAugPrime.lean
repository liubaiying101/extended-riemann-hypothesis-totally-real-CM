module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPrimePoint
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteQExpChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChart
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChartLemmas
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.HaveI

/-!
# Generic `augIdeal` and `chartPrimePoint` Transfers (`TransferAugPrime`)

Generic chart-transfer lemmas (source chart kept as a section variable so concrete charts are
never unfolded by unification):
1. `augIdeal_le_prime_ofProperQAux`: transfers `Pz (chartPrimePoint D_Z Q_Z) → augIdeal ≤ Q_Z`
   onto `FormalCuspChartData.ofProperQAux`.
2. `chartPrimePoint_descendProper`: `chartPrimePoint (descendProper D_Y ...) Q = π (chartPrimePoint D_Y Q)`.
3. `augIdeal_le_prime_ofFiniteQ`: transfers `Pz (chartPrimePoint D_Z Q_Z) → augIdeal ≤ Q_Z`
   onto `FormalCuspChartData.ofFiniteQ`.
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

section TransferHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O]

omit [CharZero O] in
private lemma fullLat_hFF_of_chartFracMap
    {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (D_Z : FormalCuspChartData (F := F) O toZBase)
    (π : Y ⟶ Z) [IsDominant π]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hM₀ : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M)
    (ι_T : D_Z.T →+* D_Y.T) (hι_inj : Function.Injective ι_T)
    (toFQS : D_Y.T →+* FormalQSeries F M O) (htoFQS : Function.Injective toFQS)
    (hcomp_fqs : toFQS.comp ι_T = chartToFQS D_Z M hM₀)
    (Q : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
      Y.functionField →+* FractionRing (FormalQSeries F M O))
    (hQ_FF : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
      letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
      ∀ w : Z.functionField, Q ((dominantFunctionFieldMap π).hom w) =
        chartFracMap (chartToFQS D_Z M hM₀) (chartToFQS_injective D_Z M hM₀) (chartFuncFieldQExp D_Z w))
    (hD_Y : letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
      letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
      ∀ z : Y.functionField,
        chartFracMap toFQS htoFQS (chartFuncFieldQExp D_Y z) = Q z) :
    letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
    letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
    ∀ w : Z.functionField,
      chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap ι_T hι_inj (chartFuncFieldQExp D_Z w) := by
  let _ : IsDomain D_Y.T := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  intro w
  apply (chartFracMap toFQS htoFQS).injective
  refine (hD_Y ((dominantFunctionFieldMap π).hom w)).trans ?_
  have hsub : chartFracMap (chartToFQS D_Z M hM₀) (chartToFQS_injective D_Z M hM₀)
        (chartFuncFieldQExp D_Z w) =
      chartFracMap toFQS htoFQS (chartFracMap ι_T hι_inj (chartFuncFieldQExp D_Z w)) := by
    rw [chartFracMap_comp']
    have hcf : chartFracMap (toFQS.comp ι_T) (htoFQS.comp hι_inj) =
        chartFracMap (chartToFQS D_Z M hM₀) (chartToFQS_injective D_Z M hM₀) :=
      IsFractionRing.ringHom_ext (A := D_Z.T) fun t ↦ by
        rw [chartFracMap_algebraMap, chartFracMap_algebraMap, hcomp_fqs]
    exact (RingHom.congr_fun hcf _).symm
  exact (hQ_FF w).trans hsub

private lemma augIdeal_le_prime_of_dominant_le
    {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (D_Z : FormalCuspChartData (F := F) O toZBase)
    (π : Y ⟶ Z) [IsDominant π] (hc : π D_Y.c ∈ D_Z.W)
    (hL_le : D_Z.L ≤ D_Y.L) (hM_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ D_Y.M_hi)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ D_Y.L, (d_lat : ℤ) • ν ∈ D_Z.L)
    (hU_le : D_Y.U ≤ D_Z.U) [(D_Y.U.subgroupOf D_Z.U).FiniteIndex]
    (hFF : letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
      letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
      ∀ w : Z.functionField, chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap
          (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
            (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
          (MultiCusp.formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le (hL₀ := D_Z.hL)
            (hL₁ := D_Y.hL) (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O)
          (chartFuncFieldQExp D_Z w))
    (Pz : Z → Prop)
    (hZ : ∀ (Q_Z : Ideal D_Z.T) [Q_Z.IsPrime],
      Pz (chartPrimePoint D_Z Q_Z) → FormalRingQ0Lat.augIdeal O ≤ Q_Z)
    (Q : Ideal D_Y.T) [Q.IsPrime] (hPz : Pz (π (chartPrimePoint D_Y Q))) :
    FormalRingQ0Lat.augIdeal O ≤ Q := by
  let ι_T := formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
    (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O
  have hmap := map_chartPrimePoint_le D_Y D_Z π hc hL_le hM_le hU_le hFF Q
  have haug_Z : FormalRingQ0Lat.augIdeal O ≤ Q.comap ι_T := hZ (Q.comap ι_T) (hmap ▸ hPz)
  exact augIdeal_le_of_comap hL_le hM_le hd hd_mem hU_le haug_Z

end TransferHelpers

section ProperAndFiniteTransfers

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

/-- **(E1):** Transfers prime-point `augIdeal` containment from `D_Z` onto
`FormalCuspChartData.ofProperQAux`. -/
theorem augIdeal_le_prime_ofProperQAux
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
    (Pz : Z → Prop)
    (hZ : ∀ (Q_Z : Ideal D_Z.T) [Q_Z.IsPrime],
      Pz (chartPrimePoint D_Z Q_Z) → FormalRingQ0Lat.augIdeal O ≤ Q_Z) :
    ∀ (Q_Y : Ideal (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs
        y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).T) [Q_Y.IsPrime],
      Pz (toZ (chartPrimePoint (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s
        hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF) Q_Y)) →
      FormalRingQ0Lat.augIdeal O ≤ Q_Y := by
  let D_Y := FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
    M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF
  have _ : (D_Y.U.subgroupOf D_Z.U).FiniteIndex := hfi
  have hc : toZ D_Y.c ∈ D_Z.W := by
    rw [ofProperQAux_c]; exact D_Z.hc_mem
  have hcomp_fqs : (fullLatToFQS M U' hU' (O := O)).comp
      (formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
        (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O) =
      chartToFQS D_Z M hM₀ :=
    RingHom.ext fun _ ↦ rfl
  have hFF := fullLat_hFF_of_chartFracMap D_Y D_Z toZ M hM₀ _
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU') hcomp_fqs Q hQ_FF
    (chartFuncFieldQExp_ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
      M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF)
  intro Q_Y hQp hPz
  exact augIdeal_le_prime_of_dominant_le D_Y D_Z toZ hc hL_le hM₀ hd hd_mem hU_le hFF Pz hZ Q_Y hPz

/-- **(E3):** Transfers prime-point `augIdeal` containment from `D_Z` onto
`FormalCuspChartData.ofFiniteQ`. -/
theorem augIdeal_le_prime_ofFiniteQ [IsFinite toZ]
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
    (Pz : Z → Prop)
    (hZ : ∀ (Q_Z : Ideal D_Z.T) [Q_Z.IsPrime],
      Pz (chartPrimePoint D_Z Q_Z) → FormalRingQ0Lat.augIdeal O ≤ Q_Z) :
    ∀ (Q_Y : Ideal (FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le
        U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).T) [Q_Y.IsPrime],
      Pz (toZ (chartPrimePoint (FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M
        hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF) Q_Y)) →
      FormalRingQ0Lat.augIdeal O ≤ Q_Y := by
  let D_Y := FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU'
    hU_le hd hd_mem Q hQ_unit hQ_FF
  have _ : (D_Y.U.subgroupOf D_Z.U).FiniteIndex := hfi
  have hc : toZ D_Y.c ∈ D_Z.W := by
    rw [ofFiniteQ_c]; exact D_Z.hc_mem
  have hcomp_fqs : (fullLatToFQS M U' hU' (O := O)).comp
      (formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := D_Y.hL)
        (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := D_Y.hUL) O) =
      chartToFQS D_Z M hM₀ :=
    RingHom.ext fun _ ↦ rfl
  have hFF := fullLat_hFF_of_chartFracMap D_Y D_Z toZ M hM₀ _
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU') hcomp_fqs Q hQ_FF
    (chartFuncFieldQExp_ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne M hM₀ hL_le U' hU' hU_le
      hd hd_mem Q hQ_unit hQ_FF)
  intro Q_Y hQp hPz
  exact augIdeal_le_prime_of_dominant_le D_Y D_Z toZ hc hL_le hM₀ hd hd_mem hU_le hFF Pz hZ Q_Y hPz

end ProperAndFiniteTransfers

section DescendProperTransfer

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- **(E2):** Functoriality of `chartPrimePoint` under `FormalCuspChartData.descendProper`. -/
theorem chartPrimePoint_descendProper {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite)
    (Q : Ideal (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin).T)
    [hQp : Q.IsPrime] :
    chartPrimePoint (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin) Q =
      π (@chartPrimePoint F _ _ _ O _ _ _ _ _ _ D_Y (Q : Ideal D_Y.T) hQp) := by
  let D_X := FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin
  let _ : IsDomain D_Y.T := isDomain_formalRingQ0Lat
  have hc : π D_Y.c ∈ D_X.W := by
    rw [← FormalCuspChartData.descendProper_c D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin]
    exact D_X.hc_mem
  have hFF : ∀ z : X.functionField,
      chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom z) =
        chartFracMap (RingHom.id D_Y.T) Function.injective_id (chartFuncFieldQExp D_X z) := by
    intro z
    have h1 := (chartFuncFieldQExp_descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin z).symm
    have hid : chartFracMap (RingHom.id D_Y.T) Function.injective_id = RingHom.id _ :=
      IsFractionRing.ringHom_ext fun _ ↦ chartFracMap_algebraMap _ _ _
    exact h1.trans (congrArg (fun f : FractionRing D_Y.T →+* FractionRing D_Y.T ↦ f _) hid).symm
  let Q_Y : Ideal D_Y.T := Q
  have _ : Q_Y.IsPrime := hQp
  exact (map_chartPrimePoint D_Y D_X π hc (RingHom.id D_Y.T) Function.injective_id hFF Q_Y).symm

end DescendProperTransfer

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
