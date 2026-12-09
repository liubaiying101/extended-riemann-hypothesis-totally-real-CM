module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.BrumerStark.Galois.DyadicGaloisAssembly
public import Lib.BrumerStark.Galois.OddGaloisAssembly
public import Lib.HilbertGalois.Interface.CarayolShimura
public import Lib.HilbertGalois.Interface.RationalBaseChange
public import Lib.HilbertModularForms.Interface.HilbertNewforms

/-!
# `GaloisPillar` Assembly from Existence and Ordinarity Hypotheses

Assembles `Lib.BrumerStark.GaloisPillar` (`OddGaloisPillar ∧ DyadicGaloisPillar`) from:
* `Lib.HilbertModularForms.HilbertNewformProp`
* `Lib.HilbertGalois.HilbertGalRepExistenceProp`
* `Lib.HilbertGalois.WildOrdinarityProp`
* `Lib.HilbertGalois.RationalOrdinaryGaloisRepProp`
-/

@[expose] public section

noncomputable section

namespace Lib.BrumerStark

/-- **Track `T-IRRED` Target Theorem:** assembles `Lib.BrumerStark.GaloisPillar` from the four
frozen seams (`HilbertNewformProp`, `HilbertGalRepExistenceProp`, `WildOrdinarityProp`,
`RationalOrdinaryGaloisRepProp`). -/
theorem galoisPillar_of_seams
    (hNewf : Lib.HilbertModularForms.HilbertNewformProp)
    (hExist : Lib.HilbertGalois.HilbertGalRepExistenceProp)
    (hWild : Lib.HilbertGalois.WildOrdinarityProp)
    (hRat : Lib.HilbertGalois.RationalOrdinaryGaloisRepProp) :
    Lib.BrumerStark.GaloisPillar :=
  ⟨Galois.oddGaloisPillar_of_seams hNewf hExist hWild hRat,
   Galois.dyadicGaloisPillar_of_seams hNewf hExist hWild⟩

end Lib.BrumerStark
