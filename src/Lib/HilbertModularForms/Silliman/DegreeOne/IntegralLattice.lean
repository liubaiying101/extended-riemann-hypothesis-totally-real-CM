module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondClauses12

/-!
# `IntegralLatticeFullProp` for `[F : ℚ] = 1`

Wraps `finrank_one_integralLatticeFull_uncond` for every totally real number field `F` with
`Module.finrank ℚ F = 1`, every `P : PolarizationData F`, every weight `k ≥ 2`, and every
nonzero integral level `𝔫`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.DegreeOne

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

/-- Unconditional `IntegralLatticeFull` and cuspidality containment for totally real fields
`F` with `Module.finrank ℚ F = 1` (`g = 1`). -/
theorem integralLatticeFull_gOne (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF1 : Module.finrank ℚ F = 1)
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ :=
  Lib.HilbertModularForms.Geometry.Engine.finrank_one_integralLatticeFull_uncond
    F hF1 P k hk 𝔫

end Lib.HilbertModularForms.Silliman.DegreeOne
