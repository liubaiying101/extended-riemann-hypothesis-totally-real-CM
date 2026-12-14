module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase

/-!
# RM Key Formula Instantiation Definitions

* `rmGenFiberToAbelian`: the classifying morphism `U_K ⟶ X.U_ab` of the RM family over the
  generic fibre `U_K = augMinCompactOpenGenFiber X C_aug`.
* `CharZeroHodgeKeyUnitProp`: `CharZeroHodgeKeyProp` with the extra hypothesis
  `IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section RM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- The classifying morphism `U_K ⟶ X.U_ab` of the RM family over the generic fibre `U_K`. -/
def rmGenFiberToAbelian (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    augMinCompactOpenGenFiber X C_aug ⟶ X.U_ab.toScheme :=
  (Limits.pullback.fst ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
    augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme) ≫
    finiteToAbelianOfRmMinCompactAug X C_aug hA3

end RM

/-- **Char-0 Hodge-theta key formula seam with invertible theta level.** Verbatim copy of
`Lib.HilbertModularForms.Silliman.Rationality.CharZeroHodgeKeyProp` with the additional
hypothesis `hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)` (available at every consumer;
it is the standing hypothesis of the RM theta-structure lemmas). -/
def CharZeroHodgeKeyUnitProp : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (_ : 2 ≤ Module.finrank ℚ F)
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [TauCeti.Ring.IsUniversallyJapanese O]
    {ιO : O →+* ℂ} (_ : Function.Injective ιO)
    (_ : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug),
    ∃ (expM : ℕ), 0 < expM ∧
      let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
        Limits.pullback.fst _ _
      Nonempty (((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)).obj ≅
        ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))).obj)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
