module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.OrbitChartGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelModelBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinAssembly
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpLift

/-!
# Orbit-Chart `q`-Expansion Specifications and Helpers

Defines:
1. `fullLat M`: the full `ℤ`-lattice underlying an invertible fractional ideal `M`.
2. `OrbitChartQExpSpec U 𝔫 pkg chartOrb`: per-orbit `q`-expansion compatibility linking
   each `chartOrb q` to `yOrbUnrQExpO U 𝔫 (orbIdx pkg q) (td_q q)` and `cuspRepToGL pkg.P'`.
3. `HLinOrbCompat M 𝔫 H_lin`: compatibility between `H_lin.factorToAugOpen` and `orbToAug`, with
   definitional instance `hLinOrbCompat_trueSetup`.
4. `S7OptionCBridgeData` field helpers: `exists_totallyPositive_mem_fullLat`,
   `hL_pos_of_spec`, and `instIntUnr_of_setup`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
open Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section FullLattice

variable {F : Type} [Field F] [NumberField F]

/-- Full `ℤ`-lattice underlying an invertible fractional ideal `M`. -/
abbrev fullLat (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ F :=
  ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

/-- Every invertible fractional ideal of a totally real number field contains a positive integer,
hence a totally positive element. -/
theorem exists_totallyPositive_mem_fullLat [NumberField.IsTotallyReal F]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ ν ∈ fullLat M, NumberField.IsTotallyPositive ν := by
  obtain ⟨n, hn, hmem⟩ := exists_pos_nat_mul_mem M (1 : F)
  refine ⟨(n : F), ?_, ?_⟩
  · rw [mul_one] at hmem
    exact hmem
  · refine NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_
    change (0 : ℝ) < (w.embedding (n : F)).re
    rw [map_natCast, Complex.natCast_re]
    exact Nat.cast_pos.mpr hn

end FullLattice

section Specs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma irreducibleSpace_of_isIntegral (X : Scheme.{0})
    [AlgebraicGeometry.IsIntegral X] : IrreducibleSpace X :=
  inferInstance

/-- Section-level `q`-expansion compatibility for a single orbit chart `D` on `yOrbUnr U 𝔫 o`. -/
def ChartOrbQExpCompatProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    [IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr]
    (D : FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi) : Prop :=
  letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  letI : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @irreducibleSpace_of_isIntegral (yOrbUnr U 𝔫 o) (isIntegral_yOrbUnr U 𝔫 o)
  letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
  ∀ a : Γ(yOrbUnr U 𝔫 o, D.W),
    algebraMap (FormalQSeries F D.M_hi U.S.OUnr) _ (D.φ a).1.1 =
      formalQSeriesFracOfLe hM U.S.OUnr
        (yOrbUnrQExpO U 𝔫 o td
          (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a))

/-- Per-orbit `q`-expansion and adelic cusp compatibility specification for `chartOrb`. -/
structure OrbitChartQExpSpec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))) : Type 1 where
  g_q : Quotient (cuspDiaSetoid p 𝔫) → GL (Fin 2) F
  hg_q_gl2 : ∀ q, g_q q ∈ GL2Plus F
  cp_q : ∀ q, OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) (g_q q)
  td_q : ∀ q, OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) (cp_q q)
  hM : ∀ q, ((cp_q q).M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ (chartOrb q).M_hi
  hL : ∀ q, (chartOrb q).L = fullLat (chartOrb q).M_hi
  hU : ∀ q, (chartOrb q).U ≤ sqCongUnitSubgroup (F := F) (cp_q q).C_unit
  hφ : ∀ q,
    @ChartOrbQExpCompatProp F _ _ _ P p m_aux _ _ hpm U 𝔫 (orbIdx pkg q)
      U.S.isAdicComplete_oUnr (chartOrb q) (g_q q) (cp_q q) (td_q q) (hM q)
  hcusp_match : ∀ q,
    ∃ (t : F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      u ∈ K1 𝔫 ∧
      cuspRepToGL pkg.P' (pkg.rep q) =
        diagEmb (E12 (-t)) *
          (diagEmb (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) 1 (compQ pkg q) * g_q q)⁻¹ *
            componentRep P (pkg.rep q).cl) * u

/-- Explicit compatibility identifying `H_lin.factorToAugOpen` with `orbToAug` on each component
`(o, q)`. Needed because `TrueCoverHodgeLinInput` only constrains the composition to `C0_aug`. -/
structure HLinOrbCompat (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput M 𝔫) : Prop where
  factorToAugOpen_eq : ∀ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
    H_lin.factorToAugOpen o q j = (yTrueSubOpenIsoμ M 𝔫 ⟨o, q⟩).hom ≫ orbToAug M 𝔫 o j

/-- `trueCoverHodgeLinInput_trueSetup` satisfies `HLinOrbCompat` definitionally. -/
theorem hLinOrbCompat_trueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) :
    HLinOrbCompat (mkTrueSetup P p 𝔫).G 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) where
  factorToAugOpen_eq _ _ _ := rfl

/-- `hL_pos` field of `S7OptionCBridgeData` for `mkTrueOrbitCuspChartInput_of_orbitChartInst`. -/
theorem hL_pos_of_spec {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {pkg : PrimeToPCuspPackage F p 𝔫} {M_key : ℕ}
    (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (I : S7OrbitChartInstData U 𝔫 pkg) (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb)
    (c : CuspPUnramFin p 𝔫) :
    ∃ ν ∈ ((mkTrueOrbitCuspChartInput_of_orbitChartInst Q I).chart c).L,
      NumberField.IsTotallyPositive ν := by
  change ∃ ν ∈ (I.chartOrb ⟦c⟧).L, NumberField.IsTotallyPositive ν
  rw [spec.hL ⟦c⟧]
  exact exists_totallyPositive_mem_fullLat (I.chartOrb ⟦c⟧).M_hi

/-- `hL_pos` for an arbitrary `OC : TrueOrbitCuspChartInput` whose orbit lattices are `fullLat`. -/
theorem hL_pos_of_fullLat {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (hL : ∀ q, (OC.chartOrb q).L = fullLat (OC.chartOrb q).M_hi)
    (c : CuspPUnramFin p 𝔫) :
    ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν := by
  change ∃ ν ∈ (OC.chartOrb ⟦c⟧).L, NumberField.IsTotallyPositive ν
  rw [hL ⟦c⟧]
  exact exists_totallyPositive_mem_fullLat (OC.chartOrb ⟦c⟧).M_hi

/-- `instIntUnr` field of `S7OptionCBridgeData` for any narrow ideal class `cl`. -/
theorem instIntUnr_of_setup (U : S7CommonUnramifiedSetup P p m_aux hpm) (cl : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (unramifiedCurve U cl) :=
  isIntegral_unramifiedCurve_unconditional U cl

end Specs

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
