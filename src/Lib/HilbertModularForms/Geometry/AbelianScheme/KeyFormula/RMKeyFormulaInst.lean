module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AbstractKeyFormula
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaDuality
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaFiber
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs

/-!
# Real-Multiplication Key Formula: `CharZeroHodgeKeyUnitProp`

Combines `AbstractKeyFormulaStatement`, `GlobalHodgeLineBaseChangeStatement`, and
`RMKeyFormulaFiberInput` (via `KeyFormulaField` in `RMKeyFormulaDuality`) to prove
`CharZeroHodgeKeyUnitProp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Unconditional char-0 Hodge–theta key formula (`CharZeroHodgeKeyUnitProp`).** -/
theorem charZeroHodgeKeyUnitProp : CharZeroHodgeKeyUnitProp :=
  charZeroHodgeKeyUnitProp_of_abstract
    (fun {_ _ _ _} h2 A _ {_ _} M hpar hproj {_} hg hd s hcov hfree hker hF hpol ↦
      abstractKeyFormula h2 A M hpar hproj hg hd s hcov hfree hker hF hpol)
    (fun {_ _} f A g _ _ ↦ globalHodgeLine_baseChange A g f)
    (fun {F} _ _ _ hg {_ _ _ _ _ _ _ _ _ _} _ _ {_ _ _ _ _ _} hιO hT {_ _} X C_aug hA3 ↦ by
      intro _ _ h2 _ hpar hproj
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
        X.relDim
      exact rm_keyFormulaFiberInput_of_duality hg hιO hT X C_aug hA3
        (rm_fieldFiberDualityInput hg hιO hT X C_aug hA3) h2 hpar hproj)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
