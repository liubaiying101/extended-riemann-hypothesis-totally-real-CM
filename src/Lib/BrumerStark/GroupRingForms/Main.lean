module

public import Lib.BrumerStark.GroupRingForms.Conductor
public import Lib.BrumerStark.GroupRingForms.DyadicCongruence
public import Lib.BrumerStark.GroupRingForms.DyadicRingProps
public import Lib.BrumerStark.GroupRingForms.DyadicRingPropsHelper
public import Lib.BrumerStark.GroupRingForms.OddCongruence
public import Lib.BrumerStark.GroupRingForms.OddCongruenceHelper
public import Lib.BrumerStark.GroupRingForms.OddHeckeHom
public import Lib.BrumerStark.GroupRingForms.OddHeckeHomHelper
public import Lib.BrumerStark.GroupRingForms.OddRingProps
public import Lib.BrumerStark.GroupRingForms.OrdProjWk
public import Lib.BrumerStark.GroupRingForms.OrdProjWkGenHelper
public import Lib.BrumerStark.GroupRingForms.OrdProjWkHelper
public import Lib.BrumerStark.GroupRingForms.OrdinaryAlgebra
public import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
public import Lib.BrumerStark.GroupRingForms.QExpPrinciple
public import Lib.BrumerStark.Interface.HilbertModularFormInterface

/-!
# Group-Ring Hilbert Modular Forms Assembly

Re-exports the group-ring Hilbert modular form congruences and Hecke algebra constructions
(Dasgupta–Kakde (2023), Cors 8.19, 8.21, Lemma 8.22, Thm 8.23, and the dyadic analogue) and
provides `Lib.BrumerStark.grfTrack : GRFTrackProp`.
-/

@[expose] public section

namespace Lib.BrumerStark

/-- **`T-GRF` main theorem** restricted to an extension-closed base-field class `C`. -/
theorem grfTrackFor (C : BaseFieldClass) : GRFTrackFor C :=
  fun h ↦ ⟨eisensteinCongruenceFor_of_silliman C h, dyadicCongruenceFor_of_silliman C h⟩

/-- **`T-GRF` main theorem** (M5b-upper): Contract `#7` (`SillimanHMFProp`) implies Contracts
`#4-odd` (`EisensteinCongruenceProp`) and `#4₂` (`DyadicCongruenceProp`). -/
theorem grfTrack : GRFTrackProp :=
  grfTrackFor_all_iff.mp (grfTrackFor .all)

end Lib.BrumerStark
