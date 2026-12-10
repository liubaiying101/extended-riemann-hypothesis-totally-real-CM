module

public import Lib.BrumerStark.Assembly.Main
public import Lib.BrumerStark.Galois.GaloisPillarAssembly
public import Lib.HilbertGalois.BaseChange.WildOrdinarityMain
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Carayol.SplitPrimeBiquadraticDischarge
public import Lib.HilbertGalois.Quaternion.QuaternionJLImpl
public import Lib.HilbertGalois.Rational.HigherDegreeGlue
public import Lib.HilbertGalois.Rational.KernelLiftDischarge
public import Lib.HilbertModularForms.Newforms.HilbertNewformsImpl
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Assembly

/-!
# End-to-End Assembly of `GaloisPillar` and Brumer–Stark

Combines the Hilbert modular and Galois-representation components into unconditional and
Carayol-parameterized Brumer–Stark theorems:
- `galoisPillar_of_carayol`: proves `Lib.BrumerStark.GaloisPillar` solely from
  `Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimuraProp`, combining `hilbertNewform`,
  `quaternionJLProp_proved`, `hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved`,
  `wildOrdinarity_of_seams`, `higherDegreeOrdinaryGaloisRep_of_exist_wild`,
  `rationalOrdinaryGaloisRepProp_of_higherDegree_proved`, and `galoisPillar_of_seams`.
- `brumerStark_of_carayol_and_routeCpp`: proves `OddTarget ∧ DyadicTarget` (matching
  `brumerStark_phase1_main`) from `CarayolSplitPrimeShimuraProp` and the four modular inputs
  (`ClassicalX1Input`, `S4ConstTermLiftProp`, `S3RatModelInputProp`, `S7FrontierInputProp`).
- `brumerStark_full_of_carayol_and_routeCpp`: proves
  `OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar` (matching
  `brumerStark_phase1_full`) from the same hypotheses.
-/

@[expose] public section

noncomputable section

namespace Lib.BrumerStark

open Lib.HilbertGalois Lib.HilbertGalois.BaseChange Lib.HilbertGalois.Carayol
  Lib.HilbertGalois.Rational Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.IntegralConstTerm Lib.HilbertModularForms.Silliman.Dyadic

/-- **Phase II `GaloisPillar` Stitch:** discharges `GaloisPillar` (`OddGaloisPillar ∧ DyadicGaloisPillar`)
solely from `CarayolSplitPrimeShimuraProp` using `hilbertNewform`, `quaternionJLProp_proved`,
`hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved`, `wildOrdinarity_of_seams`, and
the `T-Q1` Saito–Shintani discharge. -/
theorem galoisPillar_of_carayol (hCar : CarayolSplitPrimeShimuraProp) : GaloisPillar :=
  let hExist : HilbertGalRepExistenceProp :=
    hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved quaternionJLProp_proved hCar
  let hWild : WildOrdinarityProp :=
    wildOrdinarity_of_seams hilbertNewform quaternionJLProp_proved hCar
  let hRat : RationalOrdinaryGaloisRepProp :=
    rationalOrdinaryGaloisRepProp_of_higherDegree_proved
      (higherDegreeOrdinaryGaloisRep_of_exist_wild hExist hWild)
  galoisPillar_of_seams hilbertNewform hExist hWild hRat

/-- **Phase II End-to-End Brumer–Stark Theorem:** proves `OddTarget ∧ DyadicTarget` (exact
conclusion of `brumerStark_phase1_main`) from `CarayolSplitPrimeShimuraProp` and the 4 remaining
Route C++ inputs (`RouteCppHasseLiftProp` is already 100% unconditional via `ThetaGen`). -/
theorem brumerStark_of_carayol_and_routeCpp
    (hCar : CarayolSplitPrimeShimuraProp)
    (hX1 : ClassicalX1Input)
    (hS4Const : S4ConstTermLiftProp)
    (hS3 : S3RatModelInputProp)
    (hS7 : S7FrontierInputProp) :
    OddTarget ∧ DyadicTarget :=
  brumerStark_phase1_main
    (sillimanPillar_of_remaining_inputs hX1 hS4Const hS3 hS7)
    (galoisPillar_of_carayol hCar)

/-- **Phase II End-to-End Full Brumer–Stark Bundle:** proves
`OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar` (exact conclusion of
`brumerStark_phase1_full`) from `CarayolSplitPrimeShimuraProp` and the 4 remaining Route C++ inputs. -/
theorem brumerStark_full_of_carayol_and_routeCpp
    (hCar : CarayolSplitPrimeShimuraProp)
    (hX1 : ClassicalX1Input)
    (hS4Const : S4ConstTermLiftProp)
    (hS3 : S3RatModelInputProp)
    (hS7 : S7FrontierInputProp) :
    OddTarget ∧ DyadicTargetOneSubConj ∧ DyadicTarget ∧ DyadicTargetCycChar :=
  brumerStark_phase1_full
    (sillimanPillar_of_remaining_inputs hX1 hS4Const hS3 hS7)
    (galoisPillar_of_carayol hCar)

end Lib.BrumerStark
