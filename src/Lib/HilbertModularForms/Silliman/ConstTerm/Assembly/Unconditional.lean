module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring.OrbitChartEndgame
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamOutput
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermLift
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicPowerTwoUnconditional
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly
import Lib.HilbertModularForms.Silliman.Rationality.Descent.IntegralLatticeUnconditional
import Lib.HilbertModularForms.Silliman.ThetaGeneric.Main
import Lib.PadicComparison.Descent.TestCategory

/-!
# Unconditional `SillimanPillar`

Combines the four unconditional Silliman ingredients
- `Rationality.Descent.integralLatticeFullProp_unconditional` (Shimura rationality),
- `ThetaGeneric.routeCppHasseLift_unconditional` (Hasse invariant lift),
- `Dyadic.dyadicPowerTwo_unconditional` (dyadic power-of-two case),
- `DegreeOne.routeCppConstTermLift_gOne` (`[F : ℚ] = 1`),

with `OrbitCocycleAssembly.routeCppConstTermLift_ge2_of_preAssembly` (`2 ≤ [F : ℚ]`) and
`S7OptionCSeamOutput.toPreAssemblyInput`:

* `sillimanPillar_of_optionCSeam`: `Lib.BrumerStark.SillimanPillar` from
  `Nonempty (S7OptionCSeamOutput P p 𝔫 hg hsqf)`.
* `sillimanPillar_unconditional`: `Lib.BrumerStark.SillimanPillar` supplied by
  `ThetaMinorComparison.nonempty_optionCSeamOutput`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField
open Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section Unconditional

/-- **`Lib.BrumerStark.SillimanPillar` from the Option-C seam output**, wiring `S3`, `ThetaGen`,
`S5`, `GOne` (`S4`), `StdQExpBridge`, and `PreAssembly` (signed evaluation data; no
`repOutBorelSign = 1` assumption). -/
theorem sillimanPillar_of_optionCSeam
    (hSeam : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7OptionCSeamOutput P p 𝔫 hg hsqf)) :
    Lib.BrumerStark.SillimanPillar := by
  have hLat : IntegralLatticeFullProp :=
    Rationality.Descent.integralLatticeFullProp_unconditional
  have hConst : RouteCppConstTermLiftProp := by
    intro p _ F _ _ _ P 𝔫 hsqf R _ _ _ _ _ ψ₀
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    by_cases h1 : Module.finrank ℚ F = 1
    · exact DegreeOne.routeCppConstTermLift_gOne p F h1 P 𝔫 hsqf R ψ₀
    · have hg : 2 ≤ Module.finrank ℚ F := by omega
      obtain ⟨S⟩ := hSeam p P 𝔫 hg hsqf
      exact routeCppConstTermLift_ge2_of_preAssembly hg hLat P 𝔫 hsqf S.toPreAssemblyInput R ψ₀
  exact sillimanPillar_of_routeCpp_seams hLat ThetaGeneric.routeCppHasseLift_unconditional hConst
    Dyadic.dyadicPowerTwo_unconditional

/-- **`Lib.BrumerStark.SillimanPillar`, unconditionally**: `sillimanPillar_of_optionCSeam` fed with
`OptionCSeam.nonempty_optionCSeamOutput`. -/
theorem sillimanPillar_unconditional : Lib.BrumerStark.SillimanPillar :=
  sillimanPillar_of_optionCSeam fun p _ _ _ _ _ P 𝔫 hg hsqf ↦
    ThetaMinorComparison.nonempty_optionCSeamOutput P p 𝔫 hg hsqf

end Unconditional

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
