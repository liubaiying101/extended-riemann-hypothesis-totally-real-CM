module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelTorsion
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.LatticeNorm
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice

/-!
# Two-Polarization Möbius Transfer of Theta Good Reduction

Extends `GoodReductionTransfer/Moebius.lean` to two (possibly different) polarization modules
`P₁, P₂` (since the factors of an orbit cover live over different narrow classes):

1. `rmHasMultiplicativeNorm_of_moebius₂`: the multiplicative-norm property of `rmLattice P₂ (γ • τ)`
   implies that of `rmLattice P₁ τ` (`natMul_mem_polarizationLattice P₁ P₂ γ` and
   `natMul_mem_polarizationLattice P₂ P₁ γ⁻¹` give mutually finite-index Möbius images);
2. `rmHasGoodReduction_of_hasMultiplicativeNorm`: the remaining fields of `HasGoodReduction` for
   `(P, e, r * r * n)` follow from a ring map `O → 𝒪_v` under which `|RMLevelIndex P e (r * r * n)|`
   is a unit (as in `rmHasGoodReduction_of_rmArcGoodReduction`);
3. `rmHasGoodReduction_of_moebius₂`: combination of both.
-/

@[expose] public section

noncomputable section

open NumberField New New.ThetaTori
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
open scoped NNReal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Two-polarization Möbius transfer: the multiplicative-norm property of `rmLattice P₂ (γ • τ)`
implies that of `rmLattice P₁ τ`. -/
theorem rmHasMultiplicativeNorm_of_moebius₂ (P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) {v : Valuation ℂ ℝ≥0}
    (h : HasMultiplicativeNorm v (rmLattice P₂ (γ • τ))) :
    HasMultiplicativeNorm v (rmLattice P₁ τ) := by
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  obtain ⟨s₁, hs₁, hs₁_lat⟩ := natMul_mem_polarizationLattice P₁ P₂ γ
  obtain ⟨s₂, hs₂, hs₂_lat⟩ := natMul_mem_polarizationLattice P₂ P₁ γ⁻¹
  have hF1 := rmMoebiusMap_mem_rmLattice hγ τ hs₁_lat
  have hF2 : ∀ l ∈ rmLattice P₂ (γ • τ), rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) l ∈ rmLattice P₁ τ := by
    intro l hl
    have := rmMoebiusMap_mem_rmLattice hγ_inv (γ • τ) hs₂_lat l hl
    rwa [inv_smul_smul] at this
  have hs₂F : (s₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr hs₂
  let T := rmMoebiusEquiv hs₂F hγ τ
  refine hasMultiplicativeNorm_of_le
    (L' := (rmLattice P₂ (γ • τ)).map
      ((T : RMComplexSpace F →L[ℂ] RMComplexSpace F).toLinearMap.restrictScalars ℤ))
    ?_ ?_ (hasMultiplicativeNorm_map T h)
  · rintro _ ⟨l, hl, rfl⟩
    exact hF2 l hl
  · intro l hl
    refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, rmMoebiusMap (s₁ : F) γ τ l, hF1 l hl, ?_⟩
    funext w
    change rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) (rmMoebiusMap (s₁ : F) γ τ l) w = _
    rw [rmMoebiusMap_inv_comp _ _ hγ]
    simp [nsmul_eq_mul]

/-- A natural number which is a unit in `O` has valuation `1` along any ring map `O → 𝒪_v`. -/
theorem val_natCast_eq_one_of_isUnit {v : Valuation ℂ ℝ≥0} {O : Type} [CommRing O]
    (f : O →+* v.valuationSubring) {d : ℕ} (hd : IsUnit (d : O)) : v d = 1 := by
  have hu : IsUnit (d : v.valuationSubring) := by simpa only [map_natCast] using hd.map f
  refine le_antisymm hu.unit.1.2 ?_
  calc (1 : ℝ≥0) = v ((hu.unit : v.valuationSubring) : ℂ) *
        v ((hu.unit⁻¹ : v.valuationSubringˣ) : ℂ) := by
        rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Subring.coe_one, map_one]
    _ ≤ v d * 1 := mul_le_mul_of_nonneg_left (hu.unit⁻¹ : v.valuationSubringˣ).1.2 zero_le
    _ = v d := mul_one _

/-- Theta good reduction of the RM torus `(P, e, r * r * n)` at `τ` from the multiplicative-norm
property, given a ring map `O → 𝒪_v` under which `|RMLevelIndex P e (r * r * n)|` is a unit. -/
theorem rmHasGoodReduction_of_hasMultiplicativeNorm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (τ : HilbertHalfSpace F) {v : Valuation ℂ ℝ≥0} {O : Type} [CommRing O]
    (f : O →+* v.valuationSubring) (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (h : HasMultiplicativeNorm v (rmLattice P τ)) :
    HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) v r := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have := rmIsAmpleType P he.1 he.2.1 hN0 τ
  obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ
  have hT_kill : ∀ a ∈ (rmAutomorphyForm e (r * r * n) τ).dualLattice (L := rmLattice P τ),
      Nat.card (RMLevelIndex P e (r * r * n)) • a ∈ rmLattice P τ := by
    intro a ha
    have hq : Nat.card (rmDualTorsion P e (r * r * n) τ) •
        (QuotientAddGroup.mk ⟨a, ha⟩ : rmDualTorsion P e (r * r * n) τ) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    rwa [(Nat.card_congr eqv.toEquiv).symm]
  have hr_dvd_T : r ∣ Nat.card (RMLevelIndex P e (r * r * n)) := by
    rw [← Nat.card_congr eqv.toEquiv, card_rmDualTorsion P he hN0 τ]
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
  exact
    { toIsAmpleType := rmIsAmpleType P he.1 he.2.1 hN0 τ
      dual_torsion := ⟨Nat.card (RMLevelIndex P e (r * r * n)),
        val_natCast_eq_one_of_isUnit f hT, hT_kill⟩
      val_eq_one := val_natCast_eq_one_of_isUnit f hr_unit
      one_lt := hr1
      hasMultiplicativeNorm := h }

/-- Two-polarization Möbius transfer of theta good reduction: the multiplicative-norm property at
`(P₂, γ • τ)` gives theta good reduction for `(P₁, e₁, r₁ * r₁ * n₁)` at `τ`, given a ring map
`O → 𝒪_v` under which `|RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)|` is a unit. -/
theorem rmHasGoodReduction_of_moebius₂ (P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e₁ : F} (he₁ : IsOddPolChoice P₁ p0 e₁) {n₁ r₁ : ℕ} (hn₁ : Odd n₁) (hr₁ : Odd r₁)
    (hr1₁ : 1 < r₁) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F)
    {v : Valuation ℂ ℝ≥0} {O : Type} [CommRing O] (f : O →+* v.valuationSubring)
    (hT : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    (h : HasMultiplicativeNorm v (rmLattice P₂ (γ • τ))) :
    HasGoodReduction (L := rmLattice P₁ τ) (rmAutomorphyForm e₁ (r₁ * r₁ * n₁) τ)
      (rmMultiplier e₁ (r₁ * r₁ * n₁) τ) v r₁ :=
  rmHasGoodReduction_of_hasMultiplicativeNorm P₁ he₁ hn₁ hr₁ hr1₁ τ f hT
    (rmHasMultiplicativeNorm_of_moebius₂ P₁ P₂ hγ τ h)

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
