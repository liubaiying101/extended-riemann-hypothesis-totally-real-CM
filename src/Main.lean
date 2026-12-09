module

public import Statements
import New.Main

/-!
# Main Theorems

The Extended Riemann Hypothesis for all totally real number fields and all CM number fields. The
proof depends only on the three standard axioms of Lean (`propext`, `Quot.sound`, and
`Classical.choice`).
-/

@[expose] public section

/-- Every zero `s ≠ 1` of the Dedekind zeta function `ζ_F(s)` of a totally real number field `F`
with `Re s > 0` lies on the critical line `Re s = 1 / 2`. -/
theorem totallyReal_dedekindZeta_zerosOnLine : TotallyRealDedekindZetaZerosOnLine :=
  New.General.totallyReal_dedekindZeta_zerosOnLine

/-- Every zero `s ≠ 1` of the Dedekind zeta function `ζ_E(s)` of a CM number field `E` with
`Re s > 0` lies on the critical line `Re s = 1 / 2`. -/
theorem cm_dedekindZeta_zerosOnLine : CMDedekindZetaZerosOnLine :=
  New.General.cm_dedekindZeta_zerosOnLine
