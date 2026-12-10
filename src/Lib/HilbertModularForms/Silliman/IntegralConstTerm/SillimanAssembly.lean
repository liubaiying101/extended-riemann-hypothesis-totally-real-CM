module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertModularForms.Eisenstein.Analytic.DK23Props
public import Lib.HilbertModularForms.Hecke.OrdinaryCuspidality
public import Lib.HilbertModularForms.Newforms.HilbertNewformsImpl
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.DyadicCongruence
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase2

/-!
# Assembling `SillimanPillar` from Characteristic-0 Interfaces

Proves `Lib.BrumerStark.SillimanPillar` (`SillimanHMFProp`) from `IntegralLatticeFullProp`,
`RouteCppHasseLiftProp`, `RouteCppConstTermLiftProp`, and `DyadicPowerTwoProp`, together with
`Lib.HilbertModularForms.eisensteinConstTerm`, `ordinaryCuspidality`, and `hilbertNewform`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Lib.BrumerStark Lib.HilbertModularForms

/-- **Route C++ Main Theorem:** discharges the entire `Lib.BrumerStark.SillimanPillar`
(`Contract #7`, `SillimanHMFProp`) from the minimal char-0 Route C++ seams `IntegralLatticeFullProp`,
`RouteCppHasseLiftProp`, `RouteCppConstTermLiftProp`, and `DyadicPowerTwoProp`, using the live
0-`sorry` `eisensteinConstTerm`, `ordinaryCuspidality`, and `hilbertNewform` directly. -/
theorem sillimanPillar_of_routeCpp_seams
    (hLat : IntegralLatticeFullProp)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftProp)
    (hPow : Lib.BrumerStark.DyadicPowerTwoProp) :
    Lib.BrumerStark.SillimanPillar :=
  ⟨hLat,
   eisCuspCongruenceCase1_of_routeCpp_seams eisensteinConstTerm hLat hHasse hConst ordinaryCuspidality,
   eisCuspCongruenceCase2_of_routeCpp_seams eisensteinConstTerm hLat hHasse hConst ordinaryCuspidality,
   dyadicEisCuspCongruence_of_routeCpp_seams eisensteinConstTerm hLat hHasse hConst ordinaryCuspidality hPow,
   hPow,
   hilbertNewform.ordinaryHeckeReducedOdd,
   hilbertNewform.ordinaryHeckeReducedDyadic⟩

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
