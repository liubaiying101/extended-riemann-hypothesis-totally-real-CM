module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BaseUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPrimePoint
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0AugPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0BaseFFCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0BaseFibre
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinChart
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.SecCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StalkDimGoingDown
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.TransferAugPrime
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.HaveI

/-!
# General-Cusp Chart on the Normalized Orbit Base

`z0BaseChart U hg 𝔫 ch`: descent of `z0JoinChart U hg 𝔫 ch` along the proper dominant projection
`z0NormUnrToBaseNormUnr` (whose cusp fibre is finite by `GoodReductionCover`) on
`normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)`.
Exports `Z0BaseChartProp`: lattice/unit bounds, stalk-dimension bound, cusp image, function-field
`q`-expansion (`baseUnrQExpO'`), section compatibility, and prime-point `augIdeal` containment.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section GenericDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Stalk-dimension bound at the cusp of `descendProper`. -/
theorem ringKrullDim_stalk_le_descendProper {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite) :
    ringKrullDim (X.presheaf.stalk
      (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin).c) ≤
      ringKrullDim D_Y.T := by
  rw [FormalCuspChartData.descendProper_c]
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton π (π D_Y.c) hfin
  let V : X.Opens := wZ.choose
  have hcV : π D_Y.c ∈ V := wZ.choose_spec.1
  have : IsFinite (π ∣_ V) := wZ.choose_spec.2
  let U_Y : Y.Opens := π ⁻¹ᵁ V
  have hcU : D_Y.c ∈ U_Y := hcV
  have : Nonempty U_Y := ⟨⟨D_Y.c, hcU⟩⟩
  have : Nonempty V := ⟨⟨π D_Y.c, hcV⟩⟩
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have : IsNormalScheme X := hnorm_X
  have : IsNormalScheme V.toScheme := IsNormalScheme.of_isOpenImmersion V.ι
  have : IsDominant (π ∣_ V) := isDominant_morphismRestrict π V
  let x : U_Y.toScheme := ⟨D_Y.c, hcU⟩
  have hm : V.ι ((π ∣_ V) x) = π D_Y.c :=
    congrArg (fun f : U_Y.toScheme ⟶ X ↦ f x) (morphismRestrict_ι π V)
  have h1 := ringKrullDim_stalk_le_of_isFinite_of_isDominant (π ∣_ V) x
  have h2 := ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap ((π ∣_ V) x))).commRingCatIsoToRingEquiv
  have h3 := ringKrullDim_eq_of_ringEquiv (asIso (U_Y.ι.stalkMap x)).commRingCatIsoToRingEquiv
  rw [← hm]
  exact h2.le.trans (h1.trans (h3.symm.le.trans hdim_Y))

/-- Generic bundled properties of a chart descended via `descendProper`. -/
structure DescendedChartProp {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsIntegral X] {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (π : Y ⟶ X)
    (M₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (C_unit : ℕ)
    (R : X.functionField →+* FractionRing (FormalQSeries F M₀ O))
    (Px : X → Prop)
    (D : FormalCuspChartData (F := F) O toXBase) : Prop where
  hMb : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi
  hL : fullLat D.M_hi ≤ D.L
  hU : D.U ≤ sqCongUnitSubgroup (F := F) C_unit
  hdim : ringKrullDim (X.presheaf.stalk D.c) ≤ ringKrullDim D.T
  hc : D.c = π D_Y.c
  hFF : ∀ w : X.functionField,
    chartFracMap (chartToFQS D D.M_hi le_rfl) (chartToFQS_injective D D.M_hi le_rfl)
      (chartFuncFieldQExp D w) = formalQSeriesFracOfLe hMb O (R w)
  hsec : D_Y.section_ ≫ π = D.section_
  haug_prime : ∀ (Q : Ideal D.T) [Q.IsPrime], Px (chartPrimePoint D Q) →
    FormalRingQ0Lat.augIdeal O ≤ Q

/-- Section compatibility of `descendProper`. -/
theorem descendProper_section {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite) :
    D_Y.section_ ≫ π =
      (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin).section_ := by
  let D := FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin
  have hcW : π D_Y.c ∈ D.W :=
    (FormalCuspChartData.descendProper_c D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin) ▸ D.hc_mem
  have hFF_id : ∀ w : X.functionField,
      chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w) =
        chartFracMap (RingHom.id D_Y.T) Function.injective_id (chartFuncFieldQExp D w) := by
    intro w
    have h1 := (chartFuncFieldQExp_descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin w).symm
    have hid : chartFracMap (RingHom.id D_Y.T) Function.injective_id = RingHom.id _ :=
      IsFractionRing.ringHom_ext fun _ ↦ chartFracMap_algebraMap _ _ _
    exact h1.trans (congrArg (fun f : FractionRing D_Y.T →+* FractionRing D_Y.T ↦ f _) hid).symm
  exact section_comp_eq_of_chartFuncFieldQExp D_Y D π hcW (RingHom.id D_Y.T) Function.injective_id
    (fun _ ↦ rfl) hFF_id

/-- Function-field `q`-expansion compatibility of `descendProper`. -/
theorem descendProper_FF {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite)
    {M₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMb : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ D_Y.M_hi)
    (R : X.functionField →+* FractionRing (FormalQSeries F M₀ O))
    (hR : ∀ w : X.functionField,
      chartFracMap (chartToFQS D_Y D_Y.M_hi le_rfl) (chartToFQS_injective D_Y D_Y.M_hi le_rfl)
        (chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w)) =
      formalQSeriesFracOfLe hMb O (R w))
    (w : X.functionField) :
    chartFracMap (chartToFQS D_Y D_Y.M_hi le_rfl) (chartToFQS_injective D_Y D_Y.M_hi le_rfl)
      (chartFuncFieldQExp
        (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin) w) =
    formalQSeriesFracOfLe hMb O (R w) :=
  (congrArg (chartFracMap (chartToFQS D_Y D_Y.M_hi le_rfl) (chartToFQS_injective D_Y D_Y.M_hi le_rfl))
    (chartFuncFieldQExp_descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin w)).trans (hR w)

/-- Prime-point `augIdeal` containment transfer through `descendProper`. -/
theorem descendProper_aug {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite)
    (Px : X → Prop) (Py : Y → Prop)
    (hP_imp : ∀ y : Y, Px (π y) → Py y)
    (haug_Y : ∀ (Q : Ideal D_Y.T) [Q.IsPrime], Py (chartPrimePoint D_Y Q) →
      FormalRingQ0Lat.augIdeal O ≤ Q)
    (Q : Ideal (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin).T)
    [hQp : Q.IsPrime]
    (hPx : Px (chartPrimePoint
      (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin) Q)) :
    FormalRingQ0Lat.augIdeal O ≤ Q := by
  have hpt := chartPrimePoint_descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin Q
  exact @haug_Y (Q : Ideal D_Y.T) hQp (hP_imp _ (hpt ▸ hPx))

/-- Generic existence of a descended chart satisfying `DescendedChartProp`. -/
theorem exists_descendProper_chart {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite)
    {M₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {C_unit : ℕ}
    (hMb : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ D_Y.M_hi)
    (hL_Y : fullLat D_Y.M_hi ≤ D_Y.L)
    (hU_Y : D_Y.U ≤ sqCongUnitSubgroup (F := F) C_unit)
    (R : X.functionField →+* FractionRing (FormalQSeries F M₀ O))
    (hR : ∀ w : X.functionField,
      chartFracMap (chartToFQS D_Y D_Y.M_hi le_rfl) (chartToFQS_injective D_Y D_Y.M_hi le_rfl)
        (chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom w)) =
      formalQSeriesFracOfLe hMb O (R w))
    (Px : X → Prop) (Py : Y → Prop)
    (hP_imp : ∀ y : Y, Px (π y) → Py y)
    (haug_Y : ∀ (Q : Ideal D_Y.T) [Q.IsPrime], Py (chartPrimePoint D_Y Q) →
      FormalRingQ0Lat.augIdeal O ≤ Q) :
    ∃ D : FormalCuspChartData (F := F) O toXBase,
      DescendedChartProp D_Y π M₀ C_unit R Px D :=
  ⟨FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin,
    ⟨hMb, hL_Y, hU_Y,
      ringKrullDim_stalk_le_descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin,
      FormalCuspChartData.descendProper_c D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin,
      descendProper_FF D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin hMb R hR,
      descendProper_section D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin,
      fun Q _ hPx ↦ descendProper_aug D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin Px Py hP_imp haug_Y Q hPx⟩⟩

end GenericDescent

section BaseChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base-side cusp locus predicate on `normUnr U (orbitBaseBase U.G 𝔫 c₀)`. -/
def baseNormUnrInCuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (x : normUnr U (orbitBaseBase U.G 𝔫 c₀)) : Prop :=
  ∀ j₀ : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
    ((orbitBaseClosure U.G 𝔫 c₀).proj j₀).left
        (selfNormTo (orbitBaseScheme U.G 𝔫 c₀)
          (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀) x)) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 c₀ j₀.2))

/-- Properties of the general-cusp base chart `z0BaseChart U hg 𝔫 ch`. -/
structure Z0BaseChartProp (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q)
    (D : FormalCuspChartData (F := F) U.S.OUnr (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀))) :
    Prop where
  hMb : (ch.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi
  hL : fullLat D.M_hi ≤ D.L
  hU : D.U ≤ sqCongUnitSubgroup (F := F) ch.cp_q.C_unit
  hdim : ringKrullDim ((normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)).presheaf.stalk D.c) ≤
    ringKrullDim D.T
  hc : D.c = z0NormUnrToBaseNormUnr U 𝔫 ch (z0JoinChart U hg 𝔫 ch).c
  hFF : letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 ch.c₀ ch.td_q
    ∀ w : (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)).functionField,
      chartFracMap (chartToFQS D D.M_hi le_rfl) (chartToFQS_injective D D.M_hi le_rfl)
        (chartFuncFieldQExp D w) =
      formalQSeriesFracOfLe hMb U.S.OUnr (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q w)
  hsec : (z0JoinChart U hg 𝔫 ch).section_ ≫ z0NormUnrToBaseNormUnr U 𝔫 ch = D.section_
  haug_prime : ∀ (Q : Ideal D.T) [Q.IsPrime],
    baseNormUnrInCuspLocus U 𝔫 ch.c₀ (chartPrimePoint D Q) →
    FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q

/-- **T8:** Existence of the general-cusp base chart on `normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)`. -/
theorem exists_z0BaseChart (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    ∃ D : FormalCuspChartData (F := F) U.S.OUnr (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)),
      Z0BaseChartProp U hg 𝔫 ch D := by
  have := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 ch.c₀ ch.td_q
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have hP := z0JoinChart_props U hg 𝔫 ch
  have hM : (z0AmbLat ch : FractionalIdeal (𝓞 F)⁰ F) ≤ (z0JoinChart U hg 𝔫 ch).M_hi := hP.choose
  have hp := hP.choose_spec
  have hfin := finite_preimage_z0NormUnrToBaseNormUnr_of_c0 U hg 𝔫 ch _ hp.2.2.2.1
  have hR : ∀ w : (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)).functionField,
      chartFracMap (chartToFQS (z0JoinChart U hg 𝔫 ch) (z0JoinChart U hg 𝔫 ch).M_hi le_rfl)
          (chartToFQS_injective (z0JoinChart U hg 𝔫 ch) (z0JoinChart U hg 𝔫 ch).M_hi le_rfl)
          (chartFuncFieldQExp (z0JoinChart U hg 𝔫 ch)
            ((dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)).hom w)) =
        formalQSeriesFracOfLe ((z0_hM₁ ch).trans hM) U.S.OUnr (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q w) := by
    intro w
    rw [hp.2.2.2.2, z0UnrQExpO_comp_base U 𝔫 q ch w, formalQSeriesFracOfLe_trans']
  obtain ⟨D, hD⟩ := exists_descendProper_chart (z0JoinChart U hg 𝔫 ch) hp.2.2.1
    (isNormalScheme_normUnr U (orbitBaseBase U.G 𝔫 ch.c₀))
    (isGRing_stalk_normUnr U (orbitBaseBase U.G 𝔫 ch.c₀))
    (z0NormUnrToBaseNormUnr U 𝔫 ch) (z0NormUnrToBaseNormUnr_base U 𝔫 ch) hfin
    ((z0_hM₁ ch).trans hM) hp.1 hp.2.1 (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q) hR
    (baseNormUnrInCuspLocus U 𝔫 ch.c₀)
    (fun y ↦ selfNormTo (U.G.C0_aug ch.c_q).scheme.left
      (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom (z0NormUnrToC0NormUnr U 𝔫 ch y)) ∈
        rmAugCuspLocus (U.G.C0_aug ch.c_q))
    (fun y hy ↦ c0Cusp_of_baseCusp U 𝔫 ch (1, QuotientGroup.mk 1) y (hy (1, QuotientGroup.mk 1)))
    (z0JoinChart_augPrime U hg 𝔫 ch)
  exact ⟨D, ⟨hD.hMb, hD.hL, hD.hU, hD.hdim, hD.hc, hD.hFF, hD.hsec, hD.haug_prime⟩⟩

/-- The general-cusp base chart (kernel-opaque via `Classical.choose`). -/
def z0BaseChart (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    FormalCuspChartData (F := F) U.S.OUnr (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)) :=
  (exists_z0BaseChart U hg 𝔫 ch).choose

/-- Properties of `z0BaseChart U hg 𝔫 ch`. -/
theorem z0BaseChart_spec (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    Z0BaseChartProp U hg 𝔫 ch (z0BaseChart U hg 𝔫 ch) :=
  (exists_z0BaseChart U hg 𝔫 ch).choose_spec

end BaseChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
