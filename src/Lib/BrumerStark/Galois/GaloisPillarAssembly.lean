module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.BrumerStark.Galois.DyadicGaloisAssembly
public import Lib.BrumerStark.Galois.OddGaloisAssembly
public import Lib.HilbertGalois.Interface.CarayolShimura
public import Lib.HilbertModularForms.Interface.HilbertNewforms

/-!
# `GaloisPillarFor .goodBase` Assembly from Existence and Ordinarity Hypotheses

Assembles `Lib.BrumerStark.GaloisPillarFor .goodBase` from:
* `Lib.HilbertModularForms.HilbertNewformProp`
* `Lib.HilbertGalois.HilbertGalRepExistenceProp`
* `Lib.HilbertGalois.WildOrdinarityProp`
-/

@[expose] public section

noncomputable section

namespace Lib.BrumerStark

/-- **Track `T-IRRED` Target Theorem:** assembles `Lib.BrumerStark.GaloisPillarFor .goodBase` from
`HilbertNewformProp`, `HilbertGalRepExistenceProp`, and `WildOrdinarityProp`. -/
theorem galoisPillar_of_seams
    (hNewf : Lib.HilbertModularForms.HilbertNewformProp)
    (hExist : Lib.HilbertGalois.HilbertGalRepExistenceProp)
    (hWild : Lib.HilbertGalois.WildOrdinarityProp) :
    Lib.BrumerStark.GaloisPillarFor .goodBase :=
  ⟨Galois.oddGaloisPillar_of_seams hNewf hExist hWild,
   Galois.dyadicGaloisPillar_of_seams hNewf hExist hWild⟩

end Lib.BrumerStark
