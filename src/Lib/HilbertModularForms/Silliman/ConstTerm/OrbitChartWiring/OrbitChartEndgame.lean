module

public import Lib.BrumerStark.Assembly.GaloisPillarUnconditional
public import Lib.BrumerStark.Assembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Main
public import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermLift
public import Lib.HilbertModularForms.Silliman.Dyadic.DyadicPowerTwoUnconditional
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.IntegralLatticeUnconditional
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.Main
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly
import Lib.PadicComparison.Descent.TestCategory

/-!
# Constant-Term Lifting and Brumer–Stark Assembly

Combines the four unconditional Silliman ingredients:
- `Rationality.Descent.integralLatticeFullProp_unconditional` (`IntegralLatticeFullProp`)
- `ThetaGeneric.routeCppHasseLift_unconditional` (`RouteCppHasseLiftProp`)
- `Dyadic.dyadicPowerTwo_unconditional` (`DyadicPowerTwoProp`)
- `DegreeOne.routeCppConstTermLift_gOne` (`[F : ℚ] = 1`)

together with `Assembly.routeCppConstTermLift_ge2_of_remainingTwo` (`2 ≤ [F : ℚ]`) and
`Lib.BrumerStark.galoisPillar_unconditional`, yielding:
- `sillimanPillar_of_s7Rem`
- `brumerStark_of_s7Rem`
- `brumerStark_full_of_s7Rem`
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField
open Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring

section EndgamePreWire

/-- **End-to-end `Lib.BrumerStark.SillimanPillar` discharge** from universal
`S7RemainingTwoPackagesInput`, wiring `S3`, `ThetaGen`, `S5`, and `GOne` (`S4`). -/
theorem sillimanPillar_of_s7Rem
    (hRem : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)) :
    Lib.BrumerStark.SillimanPillar := by
  have hLat : IntegralLatticeFullProp :=
    Rationality.Descent.integralLatticeFullProp_unconditional
  have hConst : RouteCppConstTermLiftProp := by
    intro p _ F _ _ _ P 𝔫 hsqf R _ _ _ _ _ ψ₀
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    by_cases h1 : Module.finrank ℚ F = 1
    · exact DegreeOne.routeCppConstTermLift_gOne p F h1 P 𝔫 hsqf R ψ₀
    · have hg : 2 ≤ Module.finrank ℚ F := by omega
      obtain ⟨I⟩ := hRem p P 𝔫 hg hsqf
      exact routeCppConstTermLift_ge2_of_remainingTwo hg hLat P 𝔫 hsqf I R ψ₀
  exact sillimanPillar_of_routeCpp_seams hLat ThetaGeneric.routeCppHasseLift_unconditional hConst
    Dyadic.dyadicPowerTwo_unconditional

/-- **End-to-end Brumer–Stark main theorem (`OddTarget ∧ DyadicTarget`)** from universal
`S7RemainingTwoPackagesInput`, wiring `sillimanPillar_of_s7Rem` with `galoisPillar_unconditional`. -/
theorem brumerStark_of_s7Rem
    (hRem : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)) :
    OddTarget ∧ DyadicTarget :=
  brumerStark_phase1_main (sillimanPillar_of_s7Rem hRem) galoisPillar_unconditional

/-- **End-to-end full Brumer–Stark bundle**
(`OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar`) from universal
`S7RemainingTwoPackagesInput`, wiring `sillimanPillar_of_s7Rem` with `galoisPillar_unconditional`. -/
theorem brumerStark_full_of_s7Rem
    (hRem : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)) :
    OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar :=
  brumerStark_phase1_full (sillimanPillar_of_s7Rem hRem) galoisPillar_unconditional

end EndgamePreWire

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring
