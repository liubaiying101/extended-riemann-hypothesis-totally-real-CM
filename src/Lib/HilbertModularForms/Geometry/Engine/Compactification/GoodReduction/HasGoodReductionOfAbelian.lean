module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelMetric
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum

/-!
# Theta Good Reduction from Abelian-Scheme Good Reduction

Packages `hasMultiplicativeNorm_of_rmArcGoodReduction` together with `hT : IsUnit (|RMLevelIndex| : O)`
to prove `rmHasGoodReduction_of_rmArcGoodReduction`, `iGR_of_abelian`, and `iGR_aug_of_abelian`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  New New.ThetaTori
open scoped NNReal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma val_nat_eq_one_of_isUnit {v : Valuation ℂ ℝ≥0} {O : Type} [CommRing O]
    (f : CommRingCat.of O ⟶ CommRingCat.of v.valuationSubring)
    {m : ℕ} (hm : IsUnit (m : O)) :
    v m = 1 := by
  have hu : IsUnit (m : v.valuationSubring) := by
    simpa only [map_natCast] using hm.map f.hom
  refine le_antisymm hu.unit.1.2 ?_
  calc (1 : ℝ≥0) = v (((hu.unit * hu.unit⁻¹ : v.valuationSubringˣ) : v.valuationSubring) : ℂ) := by
        rw [mul_inv_cancel, Units.val_one, Subring.coe_one, map_one]
    _ = v ((hu.unit : v.valuationSubring) : ℂ) * v ((hu.unit⁻¹ : v.valuationSubringˣ) : ℂ) := by
        rw [Units.val_mul, Subring.coe_mul, map_mul]
    _ ≤ v m * 1 := mul_le_mul_of_nonneg_left (hu.unit⁻¹ : v.valuationSubringˣ).1.2 zero_le
    _ = v m := mul_one _

/-- Abelian-scheme good reduction `RMArcGoodReduction arc` on a generic RM arc implies
`New.ThetaTori.HasGoodReduction` at level `r` for `arc.v`. -/
theorem rmHasGoodReduction_of_rmArcGoodReduction
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (hMulBy : ∀ (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k),
      MulByDegree k B)
    {z₀ : C.scheme.left} (arc : RMGenericArc X z₀) (hgr : RMArcGoodReduction arc) :
    New.ThetaTori.HasGoodReduction (L := rmLattice P X.τ₀)
      (rmAutomorphyForm e (r * r * n) X.τ₀) (rmMultiplier e (r * r * n) X.τ₀) arc.v r := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have := rmLattice_discrete P X.τ₀
  have := rmLattice_isZLattice P X.τ₀
  have := rmIsAmpleType P he.1 he.2.1 hN0 X.τ₀
  obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 X.τ₀
  have hT_kill : ∀ a ∈ (rmAutomorphyForm e (r * r * n) X.τ₀).dualLattice (L := rmLattice P X.τ₀),
      Nat.card (RMLevelIndex P e (r * r * n)) • a ∈ rmLattice P X.τ₀ := by
    intro a ha
    have hq : Nat.card (rmDualTorsion P e (r * r * n) X.τ₀) •
        (QuotientAddGroup.mk ⟨a, ha⟩ : rmDualTorsion P e (r * r * n) X.τ₀) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    rwa [(Nat.card_congr eqv.toEquiv).symm]
  have hr_dvd_T : r ∣ Nat.card (RMLevelIndex P e (r * r * n)) := by
    rw [← Nat.card_congr eqv.toEquiv, card_rmDualTorsion P he hN0 X.τ₀]
    have hd_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hr_dvd_pow : r ∣ (r * r * n) ^ Module.finrank ℚ F :=
      dvd_trans (dvd_trans (dvd_mul_right r r) (dvd_mul_right (r * r) n))
        (dvd_pow_self _ hd_pos.ne')
    exact dvd_trans (hr_dvd_pow.mul_right _) (dvd_pow_self _ (by norm_num))
  obtain ⟨k, hk⟩ := hr_dvd_T
  have hr_unit : IsUnit (r : O) := by
    have hmul : IsUnit ((r : O) * (k : O)) := by
      simpa only [hk, Nat.cast_mul] using hT
    exact isUnit_of_mul_isUnit_left hmul
  let f : CommRingCat.of O ⟶ CommRingCat.of arc.v.valuationSubring :=
    Spec.preimage (arc.valArc ≫ C.scheme.hom)
  exact {
    toIsAmpleType := rmIsAmpleType P he.1 he.2.1 hN0 X.τ₀
    dual_torsion := ⟨Nat.card (RMLevelIndex P e (r * r * n)),
      val_nat_eq_one_of_isUnit f hT, hT_kill⟩
    val_eq_one := val_nat_eq_one_of_isUnit f hr_unit
    one_lt := hr1
    hasMultiplicativeNorm := hasMultiplicativeNorm_of_rmArcGoodReduction X arc hgr hUFD hMulBy }

/-- Discharges the `A3` good-reduction pillar interface `I_GR X` from `hT`, `hUFD`, and
`hMulBy`. -/
theorem iGR_of_abelian
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (hMulBy : ∀ (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k),
      MulByDegree k B) :
    I_GR X :=
  fun _ arc hgr ↦ rmHasGoodReduction_of_rmArcGoodReduction X hT hUFD hMulBy arc hgr

/-- Discharges the Fix-B1 augmented good-reduction pillar interface `I_GR_aug X C_aug` from
`hT`, `hUFD`, and `hMulBy`. -/
theorem iGR_aug_of_abelian
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (hMulBy : ∀ (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k),
      MulByDegree k B) :
    I_GR_aug X C_aug :=
  iGR_aug_of_iGR C_aug (iGR_of_abelian X hT hUFD hMulBy)

end Lib.HilbertModularForms.Geometry.Engine
