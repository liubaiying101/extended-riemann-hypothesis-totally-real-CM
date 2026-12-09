module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.CasselmanLocal
import Lib.HilbertModularForms.Newforms.Decomposition
import Lib.HilbertModularForms.Newforms.EigenformLift
import Lib.HilbertModularForms.Newforms.HeckeBound
import Lib.HilbertModularForms.Newforms.ReducedHecke
import Lib.HilbertModularForms.Newforms.StrongMultiplicityOne
import Lib.HilbertModularForms.Newforms.UOperator
import Lib.HilbertModularForms.Petersson.Adjoint

/-!
# Assembly of `HilbertNewformProp`

Assembles all nine fields of `Lib.HilbertModularForms.HilbertNewformProp` from the Petersson inner
product and newform implementations.
-/

@[expose] public section

namespace Lib.HilbertModularForms

/-- Full discharge of frozen Wave 0 seam `S-#5` (`HilbertNewformProp`). -/
theorem hilbertNewform : HilbertNewformProp where
  petersson := exists_peterssonData
  strongMultiplicityOne := strongMultiplicityOne
  directSumDecomp := directSumDecomp
  heckeU_charpoly_on_oldSpan := heckeU_charpoly_on_oldSpan
  ordinaryHeckeReducedOdd := ordinaryHeckeReducedOdd
  ordinaryHeckeReducedDyadic := ordinaryHeckeReducedDyadic
  exists_eigenform_of_heckeAlgHom := exists_eigenform_of_heckeAlgHom
  siegel_coeff_bound := siegel_coeff_bound
  casselman_ordinary_principalSeries := casselman_ordinary_principalSeries

end Lib.HilbertModularForms
