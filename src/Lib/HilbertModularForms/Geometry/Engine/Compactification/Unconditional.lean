module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRange
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDischarge
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeInterface
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc

/-!
# Unconditional Toric Reduction (`I_D5_aug` and `RMBadReductionCuspAug`)

Combines the toric polarization-range index bound (`polRange_index_le` in `PolRange`) with
`rm_I_D5_aug_of_polRangeLe` and `rmBadReductionCusp_aug_of_polRangeLe` (`PolRangeDischarge`) to
prove `I_D5_aug` and `RMBadReductionCuspAug` unconditionally.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Unconditional proof of `PolRangeIndexLeProp`. -/
theorem polRangeIndexLeProp_proved : PolRangeIndexLeProp :=
  @polRange_index_le

/-- Unconditional discharge of `I_D5_aug X C_aug` over any commutative ring `O`. -/
theorem rm_I_D5_aug_unconditional
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    I_D5_aug X C_aug :=
  rm_I_D5_aug_of_polRangeLe polRangeIndexLeProp_proved X C_aug

/-- Unconditional end-to-end discharge of `RMBadReductionCuspAug X C_aug`. -/
theorem rmBadReductionCusp_aug_unconditional
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Countable O]
    [Algebra.FiniteType ℤ O]
    {ιO : O →+* ℂ} (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hX : RMGoodReductionArcProp X)
    (C_aug : RMAugLevelClosure C C0) :
    RMBadReductionCuspAug X C_aug :=
  rmBadReductionCusp_aug_of_polRangeLe polRangeIndexLeProp_proved hT X hX C_aug

end Lib.HilbertModularForms.Geometry.Engine
