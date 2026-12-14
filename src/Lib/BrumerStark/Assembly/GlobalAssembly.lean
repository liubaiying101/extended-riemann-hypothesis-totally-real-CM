module

public import Lib.BrumerStark.Assembly.Main
public import Lib.BrumerStark.Galois.GaloisPillarAssembly
public import Lib.HilbertGalois.BaseChange.WildOrdinarityMain
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Carayol.SplitPrimeBiquadraticDischarge
public import Lib.HilbertGalois.Quaternion.QuaternionJLImpl
public import Lib.HilbertModularForms.Newforms.HilbertNewformsImpl

/-!
# Assembly of `GaloisPillarFor .goodBase` from `CarayolSplitPrimeShimuraProp`

Proves `galoisPillar_of_carayol : CarayolSplitPrimeShimuraProp → GaloisPillarFor .goodBase` by
combining `hilbertNewform`, `quaternionJLProp_proved`,
`hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved`, `wildOrdinarity_of_seams`, and
`galoisPillar_of_seams`.
-/

@[expose] public section

noncomputable section

namespace Lib.BrumerStark

open Lib.HilbertGalois Lib.HilbertGalois.BaseChange Lib.HilbertGalois.Carayol
  Lib.HilbertModularForms

/-- **Phase II `GaloisPillar` Stitch:** discharges `GaloisPillarFor .goodBase` solely from
`CarayolSplitPrimeShimuraProp` using `hilbertNewform`, `quaternionJLProp_proved`,
`hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved`, and `wildOrdinarity_of_seams`. -/
theorem galoisPillar_of_carayol (hCar : CarayolSplitPrimeShimuraProp) :
    GaloisPillarFor .goodBase :=
  let hExist : HilbertGalRepExistenceProp :=
    hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved quaternionJLProp_proved hCar
  let hWild : WildOrdinarityProp :=
    wildOrdinarity_of_seams hilbertNewform quaternionJLProp_proved hCar
  galoisPillar_of_seams hilbertNewform hExist hWild

end Lib.BrumerStark
