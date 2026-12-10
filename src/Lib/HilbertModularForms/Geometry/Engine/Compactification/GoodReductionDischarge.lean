module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Discharge
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GenericArcAug
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc
public import Lib.NumberTheory.SemistableReduction.RMDichotomy
import Lib.AlgebraicGeometry.AbelianVariety.MulByDegree
import Lib.AlgebraicGeometry.AbelianVariety.RegularFactorial
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescent
import Lib.HilbertModularForms.Geometry.Engine.Compactification.EllDivisibleAdapter
import Lib.HilbertModularForms.Geometry.Engine.Compactification.FrobTorusAdapter
import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.HasGoodReductionOfAbelian
import Lib.HilbertModularForms.Geometry.Engine.Compactification.NeronDischarge
import Lib.HilbertModularForms.Geometry.Engine.Compactification.NeronIdCompAdapter
import Lib.HilbertModularForms.Geometry.Engine.Compactification.NeronSpreadOutAdapter

/-!
# Semistable Dichotomy and Good-Reduction Assembly

Combines the semistable reduction and good-reduction modules to prove:
- `i_dich_unconditional : I_Dich X` (no extra geometric hypotheses);
- `i_gr_aug_unconditional : I_GR_aug X C_aug` (assuming `hT`);
- `rmBadReductionCusp_aug_of_iD5 : I_D5_aug X C_aug → RMBadReductionCuspAug X C_aug`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
  Lib.HilbertModularForms.Geometry.Engine
open Lib.NumberTheory.SemistableReduction
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

/-- Unconditional discharge of the semistable/toric dichotomy `I_Dich X` for any concrete RM
family `X` over a ring `O` in which `|T|` is invertible. -/
theorem i_dich_unconditional
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)) :
    I_Dich X :=
  i_dich_of_interfaces X hT
    neronExistsSh
    (fun k _ _ G _ _ _ _ _ _ _ ↦
      Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.chevalleyLite k G)
    (fun K _ B ↦ Lib.AlgebraicGeometry.AbelianVariety.mulByDegree K B)
    (neronSpreadOutProp_rm F)
    (neronIdentityComponentProp_rm F)
    ellDivisibleTateRankProp_rm
    (frobScalarTorusProp_rm F)

/-- Unconditional discharge of the augmented good-reduction pillar `I_GR_aug X C_aug`, assuming
only invertibility of `|T|` in `O`. -/
theorem i_gr_aug_unconditional
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)) :
    I_GR_aug X C_aug :=
  iGR_aug_of_abelian X C_aug hT
    (fun _ _ _ _ _ _ ↦
      Lib.AlgebraicGeometry.AbelianVariety.uniqueFactorizationMonoid_of_isRegularLocalRing)
    (fun k _ B ↦ Lib.AlgebraicGeometry.AbelianVariety.mulByDegree k B)

/-- End-to-end Wave 3A discharge reducing `RMBadReductionCuspAug X C_aug` solely to the
remaining pillar `I_D5_aug X C_aug` (zero remaining hypotheses from `S1`, `S2`, `S3`, `S5`,
or `S6`). -/
theorem rmBadReductionCusp_aug_of_iD5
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
    (C_aug : RMAugLevelClosure C C0)
    (hD5 : I_D5_aug X C_aug) :
    RMBadReductionCuspAug X C_aug :=
  rmBadReductionCusp_aug_of_interfaces hT X hX C_aug
    (i_ga_aug_of_finiteType_int X C_aug)
    (i_dich_unconditional X hT)
    hD5
    (i_gr_aug_unconditional X C_aug hT)

end Lib.HilbertModularForms.Geometry.Engine.Compactification
