module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.HasGoodReductionOfAbelian
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.Moebius
import Mathlib.Tactic.Lemma

/-!
# Theta Good Reduction at an Arbitrary Base Point

`rmHasGoodReduction_of_rmArcGoodReduction` concludes theta good reduction at the base point
`X.τ₀` of a concrete RM family. Here:

1. `rmConcreteFamilyAt X τ h1 h2`: the family `X` with base point moved to `τ`, given that
   `X.ηU τ` specializes to every `X.ηU τ'` and is dense;
2. `rmHasGoodReduction_of_arcAt`: abelian good reduction along a generic arc of the moved family
   gives theta good reduction at `τ`;
3. `rmHasGoodReduction_of_arcAt_moebius`: the same at `γ • τ` transfers back to `τ` along the
   Möbius isogeny (`rmHasGoodReduction_of_moebius`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori New.Variety
open scoped NNReal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
  {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The concrete RM family `X` with its base point `τ₀` moved to `τ`. -/
def rmConcreteFamilyAt (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    (h1 : ∀ τ' : HilbertHalfSpace F,
      X.ηU τ (IsLocalRing.closedPoint ℂ) ⤳ X.ηU τ' (IsLocalRing.closedPoint ℂ))
    (h2 : IsDenseFamily (fun _ : Unit ↦ X.ηU τ)) :
    RMConcreteFamily P he hn hr hr1 i ιO C :=
  { X with τ₀ := τ, τ₀_spec := h1, τ₀_dense := h2 }

@[simp]
lemma rmConcreteFamilyAt_τ₀ (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F)
    (h1 : ∀ τ' : HilbertHalfSpace F,
      X.ηU τ (IsLocalRing.closedPoint ℂ) ⤳ X.ηU τ' (IsLocalRing.closedPoint ℂ))
    (h2 : IsDenseFamily (fun _ : Unit ↦ X.ηU τ)) :
    (rmConcreteFamilyAt X τ h1 h2).τ₀ = τ :=
  rfl

/-- Abelian good reduction along a generic arc of the family moved to `τ` gives theta good
reduction at `τ`. -/
theorem rmHasGoodReduction_of_arcAt (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F)
    (h1 : ∀ τ' : HilbertHalfSpace F,
      X.ηU τ (IsLocalRing.closedPoint ℂ) ⤳ X.ηU τ' (IsLocalRing.closedPoint ℂ))
    (h2 : IsDenseFamily (fun _ : Unit ↦ X.ηU τ))
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (hMulBy : ∀ (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k),
      MulByDegree k B)
    {z₀ : C.scheme.left} (arc : RMGenericArc (rmConcreteFamilyAt X τ h1 h2) z₀)
    (hgr : RMArcGoodReduction arc) :
    HasGoodReduction (L := rmLattice P τ)
      (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) arc.v r :=
  rmHasGoodReduction_of_rmArcGoodReduction (rmConcreteFamilyAt X τ h1 h2) hT hUFD hMulBy arc hgr

/-- Abelian good reduction along a generic arc of the family moved to `γ • τ` gives theta good
reduction at `τ`, via the Möbius transfer `rmHasGoodReduction_of_moebius`. -/
theorem rmHasGoodReduction_of_arcAt_moebius (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F)
    (h1 : ∀ τ' : HilbertHalfSpace F,
      X.ηU (γ • τ) (IsLocalRing.closedPoint ℂ) ⤳ X.ηU τ' (IsLocalRing.closedPoint ℂ))
    (h2 : IsDenseFamily (fun _ : Unit ↦ X.ηU (γ • τ)))
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (hMulBy : ∀ (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k),
      MulByDegree k B)
    {z₀ : C.scheme.left} (arc : RMGenericArc (rmConcreteFamilyAt X (γ • τ) h1 h2) z₀)
    (hgr : RMArcGoodReduction arc) :
    HasGoodReduction (L := rmLattice P τ)
      (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) arc.v r :=
  rmHasGoodReduction_of_moebius P he
    (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') hγ τ
    (rmHasGoodReduction_of_arcAt X (γ • τ) h1 h2 hT hUFD hMulBy arc hgr)

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
