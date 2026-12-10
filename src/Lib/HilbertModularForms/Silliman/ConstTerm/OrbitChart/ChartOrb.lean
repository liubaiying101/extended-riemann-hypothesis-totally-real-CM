module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BaseChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChoiceNormalize
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChartLemmas
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.SecCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.TransferAugPrime
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.HaveI

/-!
# The General-Cusp Orbit Chart (`ChartOrb`, T9)

`FiniteLiftedChartProp` / `exists_ofFiniteQ_chart`: generic finite-cover chart lift along
`FormalCuspChartData.ofFiniteQ` bundling lattice/unit/open-set equalities, function-field and
section-level `q`-expansion compatibility, cusp image, section compatibility, and prime-point
`augIdeal` containment.

`chartOrbOfChoice U hg 𝔫 ch`: kernel-opaque (`Classical.choose`) general-cusp chart on
`yOrbUnr U 𝔫 (orbIdx ch.pkg q)` parameterized on any `GeneralCuspLiftChoice U 𝔫 q`.
`chartOrb U hg 𝔫 hpr q := chartOrbOfChoice U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q)`.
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
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section GenericFiniteLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O]

/-- Generic bundled properties of a chart lifted along a finite cover via `ofFiniteQ`. -/
structure FiniteLiftedChartProp {Y Z : Scheme.{0}} [IsLocallyNoetherian Y]
    [AlgebraicGeometry.IsIntegral Y] {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase) (toZ : Y ⟶ Z)
    (M₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (C_unit : ℕ)
    (Q₀ : Y.functionField →+* FractionRing (FormalQSeries F M₀ O))
    (Pz : Z → Prop)
    (D : FormalCuspChartData (F := F) O toYBase) : Prop where
  hM : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi
  hL : D.L = fullLat D.M_hi
  hU : D.U ≤ sqCongUnitSubgroup (F := F) C_unit
  hW : D.W = toZ ⁻¹ᵁ D_Z.W
  hFF : ∀ z : Y.functionField,
    chartFracMap (chartToFQS D D.M_hi le_rfl) (chartToFQS_injective D D.M_hi le_rfl)
      (chartFuncFieldQExp D z) = formalQSeriesFracOfLe hM O (Q₀ z)
  hφ : letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    ∀ a : Γ(Y, D.W),
      algebraMap (FormalQSeries F D.M_hi O) _ (D.φ a).1.1 =
        formalQSeriesFracOfLe hM O (Q₀ ((Y.germToFunctionField D.W).hom a))
  hc : toZ D.c = D_Z.c
  hsec : D.section_ ≫ toZ = D_Z.section_
  haug_prime : ∀ (Q : Ideal D.T) [Q.IsPrime], Pz (toZ (chartPrimePoint D Q)) →
    FormalRingQ0Lat.augIdeal O ≤ Q

/-- Generic existence of a finite-cover lifted chart satisfying `FiniteLiftedChartProp`. -/
theorem exists_ofFiniteQ_chart {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] [IsDominant toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
    (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W))
    {M₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {C_unit : ℕ}
    (hMb : (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ D_Z.M_hi)
    (hL_Z : fullLat D_Z.M_hi ≤ D_Z.L)
    (hU_Z : D_Z.U ≤ sqCongUnitSubgroup (F := F) C_unit)
    (Q₀ : Y.functionField →+* FractionRing (FormalQSeries F M₀ O))
    (hQ₀_unit : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ D_Z.U) (z : Y.functionField),
      smulUnitFrac D_Z.M_hi v (D_Z.hU hv) (formalQSeriesFracOfLe hMb O (Q₀ z)) =
        formalQSeriesFracOfLe hMb O (Q₀ z))
    (hQ₀_FF : ∀ w : Z.functionField,
      formalQSeriesFracOfLe hMb O (Q₀ ((dominantFunctionFieldMap toZ).hom w)) =
        chartFracMap (chartToFQS D_Z D_Z.M_hi le_rfl) (chartToFQS_injective D_Z D_Z.M_hi le_rfl)
          (chartFuncFieldQExp D_Z w))
    (Pz : Z → Prop)
    (haug_Z : ∀ (Q_Z : Ideal D_Z.T) [Q_Z.IsPrime], Pz (chartPrimePoint D_Z Q_Z) →
      FormalRingQ0Lat.augIdeal O ≤ Q_Z) :
    ∃ D : FormalCuspChartData (F := F) O toYBase,
      FiniteLiftedChartProp D_Z toZ M₀ C_unit Q₀ Pz D := by
  have hd1 : ∀ ν ∈ fullLat D_Z.M_hi, ((1 : ℕ) : ℤ) • ν ∈ D_Z.L := fun ν hν ↦ by
    rw [Nat.cast_one, one_smul]; exact hL_Z hν
  have hfi : (D_Z.U.subgroupOf D_Z.U).FiniteIndex := by
    rw [Subgroup.subgroupOf_self]; infer_instance
  let Q := (formalQSeriesFracOfLe hMb O).comp Q₀
  let D := FormalCuspChartData.ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne D_Z.M_hi le_rfl
    D_Z.hL D_Z.U D_Z.hU le_rfl one_pos hd1 Q hQ₀_unit hQ₀_FF
  have h1 := chartFuncFieldQExp_ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne D_Z.M_hi le_rfl
    D_Z.hL D_Z.U D_Z.hU le_rfl one_pos hd1 Q hQ₀_unit hQ₀_FF
  have hFF_D : ∀ z : Y.functionField,
      chartFracMap (chartToFQS D D_Z.M_hi le_rfl) (chartToFQS_injective D D_Z.M_hi le_rfl)
        (chartFuncFieldQExp D z) = formalQSeriesFracOfLe hMb O (Q₀ z) := by
    intro z
    have e2 := chartFracMap_comp' (fullLatToFQS (O := O) D_Z.M_hi D_Z.U D_Z.hU)
      (fullLatToFQS_injective (O := O) D_Z.M_hi D_Z.U D_Z.hU)
      (formalQSeriesOfLe (le_refl (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F)) O)
      (formalQSeriesOfLe_injective' _ _) (chartFuncFieldQExp D z)
    refine e2.symm.trans ?_
    rw [h1 z]
    exact formalQSeriesFracOfLe_rfl' O (Q z)
  have hφ_D : letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      ∀ a : Γ(Y, D.W),
        algebraMap (FormalQSeries F D_Z.M_hi O) _ (D.φ a).1.1 =
          formalQSeriesFracOfLe hMb O (Q₀ ((Y.germToFunctionField D.W).hom a)) := by
    intro a
    have _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    have h := hFF_D ((Y.germToFunctionField D.W).hom a)
    rw [chartFuncFieldQExp_germ D a, chartFracMap_algebraMap] at h
    exact (congrArg _ (formalQSeriesOfLe_rfl' O _).symm).trans h
  have hsec_D : D.section_ ≫ toZ = D_Z.section_ := by
    let ι_T := formalRingQ0LatOfLeUnitLe D_Z.hL le_rfl le_rfl (hL₀ := D_Z.hL) (hL₁ := le_rfl)
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul D_Z.M_hi D_Z.U) O
    have hι_inj : Function.Injective ι_T :=
      OrbitQExp.formalRingQ0LatOfLeUnitLe_injective D_Z.hL le_rfl le_rfl O
    have hcomp_fqs : (fullLatToFQS D_Z.M_hi D_Z.U D_Z.hU (O := O)).comp ι_T =
        chartToFQS D_Z D_Z.M_hi le_rfl :=
      RingHom.ext fun _ ↦ rfl
    refine section_comp_eq_of_chartFuncFieldQExp D D_Z toZ D.hc_mem ι_T hι_inj
      (fun t ↦ MultiCusp.constCoeffHom_formalRingQ0LatOfLeUnitLe D_Z.hL le_rfl le_rfl O t)
      fun w ↦ ?_
    apply (chartFracMap (fullLatToFQS D_Z.M_hi D_Z.U D_Z.hU (O := O))
      (fullLatToFQS_injective D_Z.M_hi D_Z.U D_Z.hU)).injective
    refine (h1 _).trans ((hQ₀_FF w).trans ?_)
    have hcf : chartFracMap ((fullLatToFQS D_Z.M_hi D_Z.U D_Z.hU (O := O)).comp ι_T)
        ((fullLatToFQS_injective D_Z.M_hi D_Z.U D_Z.hU).comp hι_inj) =
        chartFracMap (chartToFQS D_Z D_Z.M_hi le_rfl) (chartToFQS_injective D_Z D_Z.M_hi le_rfl) :=
      IsFractionRing.ringHom_ext (A := D_Z.T) fun t ↦ by
        rw [chartFracMap_algebraMap, chartFracMap_algebraMap, hcomp_fqs]
    exact (RingHom.congr_fun hcf _).symm.trans
      (chartFracMap_comp' ι_T hι_inj (fullLatToFQS D_Z.M_hi D_Z.U D_Z.hU (O := O))
        (fullLatToFQS_injective D_Z.M_hi D_Z.U D_Z.hU) (chartFuncFieldQExp D_Z w)).symm
  have haug_D := augIdeal_le_prime_ofFiniteQ D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne D_Z.M_hi le_rfl
    D_Z.hL D_Z.U D_Z.hU le_rfl one_pos hd1 Q hQ₀_unit hQ₀_FF Pz haug_Z
  exact ⟨D, ⟨hMb, rfl, hU_Z, rfl, hFF_D, hφ_D,
    ofFiniteQ_c D_Z hdim_Z hGR_Y toZ htoZ_over hW_ne D_Z.M_hi le_rfl D_Z.hL D_Z.U D_Z.hU le_rfl
      one_pos hd1 Q hQ₀_unit hQ₀_FF,
    hsec_D, haug_D⟩⟩

end GenericFiniteLift

section ChartOrb

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **T9 (generic):** Existence of the lifted chart on `yOrbUnr U 𝔫 o`. -/
theorem exists_chartOrbCore (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (D_Z : FormalCuspChartData (F := F) U.S.OUnr
      (normUnrBase U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))))
    (hMb : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D_Z.M_hi)
    (hL : fullLat D_Z.M_hi ≤ D_Z.L)
    (hU : D_Z.U ≤ sqCongUnitSubgroup (F := F) cp.C_unit)
    (hdim : ringKrullDim
      ((normUnr U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))).presheaf.stalk D_Z.c) ≤
      ringKrullDim D_Z.T)
    (hFF : letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 (orbitBaseClass 𝔫 o) td
      ∀ w : (normUnr U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))).functionField,
        chartFracMap (chartToFQS D_Z D_Z.M_hi le_rfl) (chartToFQS_injective D_Z D_Z.M_hi le_rfl)
          (chartFuncFieldQExp D_Z w) =
        formalQSeriesFracOfLe hMb U.S.OUnr (baseUnrQExpO' U 𝔫 (orbitBaseClass 𝔫 o) td w))
    (haug : ∀ (Q : Ideal D_Z.T) [Q.IsPrime],
      baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 o) (chartPrimePoint D_Z Q) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q) :
    ∃ D : FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o),
      FiniteLiftedChartProp D_Z (yOrbUnrToBaseNorm U 𝔫 o) cp.M_big cp.C_unit
        (yOrbUnrQExpO U 𝔫 o td) (baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 o)) D := by
  have := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 (orbitBaseClass 𝔫 o) td
  have hW_ne : Nonempty ((yOrbUnrToBaseNorm U 𝔫 o) ⁻¹ᵁ D_Z.W) := by
    obtain ⟨y, hy⟩ := surjective_yOrbUnrToBaseNorm U 𝔫 o D_Z.c
    exact ⟨⟨y, show yOrbUnrToBaseNorm U 𝔫 o y ∈ D_Z.W from hy ▸ D_Z.hc_mem⟩⟩
  have hQ_unit : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ D_Z.U) (z : (yOrbUnr U 𝔫 o).functionField),
      smulUnitFrac D_Z.M_hi v (D_Z.hU hv)
        (formalQSeriesFracOfLe hMb U.S.OUnr (yOrbUnrQExpO U 𝔫 o td z)) =
        formalQSeriesFracOfLe hMb U.S.OUnr (yOrbUnrQExpO U 𝔫 o td z) := by
    intro v hv z
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp (hU hv)
    rw [formalQSeriesFracOfLe_comm_smulUnitFrac]
    exact congrArg _ (yOrbUnrQExpO_unit U 𝔫 o td u hu z)
  have hQ_FF : ∀ w : (normUnr U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))).functionField,
      formalQSeriesFracOfLe hMb U.S.OUnr
        (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)).hom w)) =
        chartFracMap (chartToFQS D_Z D_Z.M_hi le_rfl) (chartToFQS_injective D_Z D_Z.M_hi le_rfl)
          (chartFuncFieldQExp D_Z w) := fun w ↦ by
    rw [yOrbUnrQExpO_comp_yOrbUnrToBaseNorm U 𝔫 o td w]
    exact (hFF w).symm
  exact exists_ofFiniteQ_chart D_Z hdim (isGRing_stalk_yOrbUnr U 𝔫 o) (yOrbUnrToBaseNorm U 𝔫 o)
    (yOrbUnrToBaseNorm_base U 𝔫 o) hW_ne hMb hL hU (yOrbUnrQExpO U 𝔫 o td) hQ_unit hQ_FF
    (baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 o)) haug

/-- **T9:** Existence of the general-cusp chart on `yOrbUnr U 𝔫 (orbIdx ch.pkg q)` for `ch`. -/
theorem exists_chartOrbOfChoice (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    ∃ D : FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx ch.pkg q)),
      FiniteLiftedChartProp (z0BaseChart U hg 𝔫 ch.normalize)
        (yOrbUnrToBaseNorm U 𝔫 (orbIdx ch.pkg q)) ch.normalize.cp_q.M_big ch.normalize.cp_q.C_unit
        (yOrbUnrQExpO U 𝔫 (orbIdx ch.pkg q) ch.normalize.td_q)
        (baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))) D := by
  have h := z0BaseChart_spec U hg 𝔫 ch.normalize
  refine exists_chartOrbCore U 𝔫 (orbIdx ch.pkg q) ch.normalize.td_q
    (z0BaseChart U hg 𝔫 ch.normalize) h.hMb h.hL h.hU h.hdim ?_ h.haug_prime
  intro w
  exact (h.hFF w).trans (congrArg (formalQSeriesFracOfLe h.hMb U.S.OUnr) rfl)

/-- **T9:** Kernel-opaque general-cusp chart on `yOrbUnr U 𝔫 (orbIdx ch.pkg q)` for a choice `ch`. -/
def chartOrbOfChoice (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx ch.pkg q)) :=
  (exists_chartOrbOfChoice U hg 𝔫 ch).choose

/-- Properties of `chartOrbOfChoice U hg 𝔫 ch`. -/
theorem chartOrbOfChoice_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    FiniteLiftedChartProp (z0BaseChart U hg 𝔫 ch.normalize)
      (yOrbUnrToBaseNorm U 𝔫 (orbIdx ch.pkg q)) ch.normalize.cp_q.M_big ch.normalize.cp_q.C_unit
      (yOrbUnrQExpO U 𝔫 (orbIdx ch.pkg q) ch.normalize.td_q)
      (baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)))
      (chartOrbOfChoice U hg 𝔫 ch) :=
  (exists_chartOrbOfChoice U hg 𝔫 ch).choose_spec

/-- **T9:** The general-cusp chart `chartOrb q` for every `p`-unramified cusp orbit `q`. -/
def chartOrb (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    FormalCuspChartData (F := F) U.S.OUnr
      (yOrbUnrBase U 𝔫 (orbIdx (mkGeneralCuspLiftChoice U 𝔫 hpr q).pkg q)) :=
  chartOrbOfChoice U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q)

end ChartOrb

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
