module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Unconditional
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamOutput
import Lib.BrumerStark.Assembly.GaloisPillarUnconditional
import Lib.BrumerStark.Assembly.Main

/-!
# Unconditional Brumer–Stark Assembly

Combines `galoisPillar_unconditional` with `sillimanPillar_unconditional` (and
`sillimanPillar_of_optionCSeam`) via `brumerStark_phase1_main_goodBase` and
`brumerStark_phase1_full_goodBase`:

* `brumerStark_of_optionCSeam : OddTargetFor .goodBase ∧ DyadicTarget`,
* `brumerStark_full_of_optionCSeam :
    OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧
      DyadicTarget ∧ DyadicTargetCycChar`,

from universal `Nonempty (S7OptionCSeamOutput P p 𝔫 hg hsqf)`, and the unconditional theorems

* `brumerStark_unconditional : OddTargetFor .goodBase ∧ DyadicTarget`,
* `brumerStark_unconditional_full :
    OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧
      DyadicTarget ∧ DyadicTargetCycChar`,

obtained from `sillimanPillar_unconditional` (`nonempty_optionCSeamOutput`).
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
open scoped nonZeroDivisors NumberField

namespace Lib.BrumerStark

/-- **Brumer–Stark main theorem (`OddTargetFor .goodBase ∧ DyadicTarget`)** from the Option-C seam
output. -/
theorem brumerStark_of_optionCSeam
    (hSeam : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7OptionCSeamOutput P p 𝔫 hg hsqf)) :
    OddTargetFor .goodBase ∧ DyadicTarget :=
  brumerStark_phase1_main_goodBase (sillimanPillar_of_optionCSeam hSeam) galoisPillar_unconditional

/-- **Full Brumer–Stark bundle**
(`OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧ DyadicTarget ∧ DyadicTargetCycChar`)
from the Option-C seam output. -/
theorem brumerStark_full_of_optionCSeam
    (hSeam : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7OptionCSeamOutput P p 𝔫 hg hsqf)) :
    OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧
      DyadicTarget ∧ DyadicTargetCycChar :=
  brumerStark_phase1_full_goodBase (sillimanPillar_of_optionCSeam hSeam) galoisPillar_unconditional

/-- **Brumer–Stark main theorem (`OddTargetFor .goodBase ∧ DyadicTarget`), unconditionally.** -/
theorem brumerStark_unconditional : OddTargetFor .goodBase ∧ DyadicTarget :=
  brumerStark_phase1_main_goodBase sillimanPillar_unconditional galoisPillar_unconditional

/-- **Full Brumer–Stark bundle**
(`OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧ DyadicTarget ∧ DyadicTargetCycChar`),
unconditionally. -/
theorem brumerStark_unconditional_full :
    OddTargetFor .goodBase ∧ DyadicTargetOneSubConjFor .goodBase ∧
      DyadicTarget ∧ DyadicTargetCycChar :=
  brumerStark_phase1_full_goodBase sillimanPillar_unconditional galoisPillar_unconditional

end Lib.BrumerStark
