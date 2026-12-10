module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.DefiniteToIndefCongruence
public import Lib.HilbertGalois.Quaternion.ShimizuBergmanJLEven
public import Lib.HilbertGalois.Quaternion.ShimizuBergmanJLOdd
public import Lib.HilbertGalois.Quaternion.SplitQuadBaseChange

/-!
# Quaternionic Jacquet–Langlands and base-change implementation (`QuaternionJLProp`)

Constructs `QuaternionJLProp` from `ShimizuBergmanJLEven`, `ShimizuBergmanJLOdd`,
`DefiniteToIndefCongruence`, and `SplitQuadBaseChange`.
-/

@[expose] public section
noncomputable section

namespace Lib.HilbertGalois

/-- Complete proof of frozen seam `G-#2` (`QuaternionJLProp`). -/
theorem quaternionJLProp_proved : QuaternionJLProp where
  shimizu_bergman_jl_even := shimizu_bergman_jl_even_impl
  shimizu_bergman_jl_odd := shimizu_bergman_jl_odd_impl
  definite_to_indefinite_congruence := definite_to_indefinite_congruence_impl
  split_quadratic_baseChange := split_quadratic_baseChange_impl

end Lib.HilbertGalois
