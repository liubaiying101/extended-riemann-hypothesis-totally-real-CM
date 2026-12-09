module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.OrbitHodgeTheta
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaIsoO
import Mathlib.Tactic.HaveI

/-!
# Unconditional All-`p` (Including `p = 2`) `TrueCoverHodgeThetaPackage`

Combines `HodgeThetaIsoO`'s all-`p` integral key formula
(`exists_integral_hodge_theta_iso_unramified`) with `OrbitHodgeTheta` to prove
`IntegralHodgeThetaKeyProp` and construct `TrueCoverHodgeThetaPackage` for all primes `p`
including `p = 2`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry NumberField
open Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section AllPrimes

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Unconditional all-`p` (including `p = 2`) discharge of `IntegralHodgeThetaKeyProp U c`**
via Path A's `exists_integral_hodge_theta_iso_unramified`. -/
theorem integralHodgeThetaKeyProp_unconditional (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    IntegralHodgeThetaKeyProp U c :=
  let ⟨expM, hexpM, _, hth⟩ := exists_integral_hodge_theta_iso_unramified hg U c
  ⟨expM, hexpM, hth⟩

/-- **Unconditional all-`p` (including `p = 2`) `TrueCoverHodgeThetaPackage`** for any
`S7CommonUnramifiedSetup` with integral `unramifiedCurve U c`. -/
def mkTrueCoverHodgeThetaPackage_unconditional (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    [∀ c : NarrowClassGroup F, AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) :
    TrueCoverHodgeThetaPackage hg U 𝔫 H_lin :=
  mkTrueCoverHodgeThetaPackage_of_keyProp hg U 𝔫 H_lin
    (fun c ↦ integralHodgeThetaKeyProp_unconditional hg U c)

end AllPrimes

section TrueSetupAllPrimes

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional all-`p` (including `p = 2`) `TrueCoverHodgeThetaPackage` on
`mkTrueSetup P p 𝔫`** (discharging `IsIntegral (unramifiedCurve _ c)` automatically). -/
def mkTrueCoverHodgeThetaPackage_trueSetup (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫) :
    TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin :=
  letI : ∀ c : NarrowClassGroup F,
      AlgebraicGeometry.IsIntegral (unramifiedCurve (mkTrueSetup P p 𝔫) c) :=
    fun c ↦ isIntegral_unramifiedCurve_mk P p (mAuxTrue p 𝔫) (not_dvd_mAuxTrue p 𝔫) c
  mkTrueCoverHodgeThetaPackage_unconditional hg (mkTrueSetup P p 𝔫) 𝔫 H_lin

end TrueSetupAllPrimes

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
