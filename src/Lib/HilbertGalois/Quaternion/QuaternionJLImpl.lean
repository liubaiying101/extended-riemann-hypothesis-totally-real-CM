module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.DefiniteToIndefCongruence
public import Lib.HilbertGalois.Quaternion.ShimizuBergmanJLEven

/-!
# Quaternionic Jacquet–Langlands implementation (`QuaternionJLProp`)

Constructs `QuaternionJLProp` from `ShimizuBergmanJLEven` and `DefiniteToIndefCongruence`.
-/

@[expose] public section
noncomputable section

namespace Lib.HilbertGalois

/-- Complete proof of frozen seam `G-#2` (`QuaternionJLProp`). -/
theorem quaternionJLProp_proved : QuaternionJLProp where
  shimizu_bergman_jl_even := shimizu_bergman_jl_even_impl
  definite_to_indefinite_congruence := definite_to_indefinite_congruence_impl

end Lib.HilbertGalois
