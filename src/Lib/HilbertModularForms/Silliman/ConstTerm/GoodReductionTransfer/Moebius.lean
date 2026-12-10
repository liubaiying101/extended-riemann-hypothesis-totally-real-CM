module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaTori
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.LatticeNorm
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice

/-!
# Theta Good Reduction Along Möbius Isogenies

Descent-free transfer of `New.ThetaTori.HasGoodReduction` between the RM tori at `τ` and `γ • τ`
for `γ ∈ GL₂⁺(F)`:

1. `rmHasMultiplicativeNorm_of_moebius`: `rmMoebiusMap s γ⁻¹ (γ • τ)` (a `ℂ`-linear automorphism)
   carries `rmLattice P (γ • τ)` onto a sublattice of finite index of `rmLattice P τ`; combine
   `hasMultiplicativeNorm_map` and `hasMultiplicativeNorm_of_le`;
2. `rmHasGoodReduction_of_moebius`: the remaining fields are `τ`-independent (`rmIsAmpleType`, and
   the dual-torsion group `rmDualTorsion P e N τ` is `τ`-independent up to isomorphism by
   `nonempty_rmDualTorsion_addEquiv_prod`);
3. `rmHasGoodReduction_moebius_iff` and `rmHasMultiplicativeNorm_moebius_iff`: both directions.
-/

@[expose] public section

noncomputable section

open NumberField New New.ThetaTori
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
open scoped NNReal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The multiplicative-norm property of the RM torus at `γ • τ` implies it at `τ`. -/
theorem rmHasMultiplicativeNorm_of_moebius (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) {v : Valuation ℂ ℝ≥0}
    (h : HasMultiplicativeNorm v (rmLattice P (γ • τ))) :
    HasMultiplicativeNorm v (rmLattice P τ) := by
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  obtain ⟨s₁, hs₁, hs₁_lat⟩ := natMul_mem_polarizationLattice P P γ
  obtain ⟨s₂, hs₂, hs₂_lat⟩ := natMul_mem_polarizationLattice P P γ⁻¹
  have hF1 := rmMoebiusMap_mem_rmLattice hγ τ hs₁_lat
  have hF2 : ∀ l ∈ rmLattice P (γ • τ), rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) l ∈ rmLattice P τ := by
    intro l hl
    have := rmMoebiusMap_mem_rmLattice hγ_inv (γ • τ) hs₂_lat l hl
    rwa [inv_smul_smul] at this
  have hs₂F : (s₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr hs₂
  let T := rmMoebiusEquiv hs₂F hγ τ
  refine hasMultiplicativeNorm_of_le
    (L' := (rmLattice P (γ • τ)).map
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

/-- The multiplicative-norm property holds at `τ` iff it holds at `γ • τ`. -/
theorem rmHasMultiplicativeNorm_moebius_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) {v : Valuation ℂ ℝ≥0} :
    HasMultiplicativeNorm v (rmLattice P (γ • τ)) ↔ HasMultiplicativeNorm v (rmLattice P τ) := by
  refine ⟨rmHasMultiplicativeNorm_of_moebius P hγ τ, fun h ↦ ?_⟩
  refine rmHasMultiplicativeNorm_of_moebius P ((GL2Plus F).inv_mem hγ) (γ • τ) ?_
  rwa [inv_smul_smul]

/-- Theta good reduction of the RM torus at `γ • τ` implies theta good reduction at `τ`, for the
same valuation `v` and level `r`. -/
theorem rmHasGoodReduction_of_moebius (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {N : ℕ} (hN : N ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) {v : Valuation ℂ ℝ≥0} {r : ℕ}
    (h : HasGoodReduction (L := rmLattice P (γ • τ)) (rmAutomorphyForm e N (γ • τ))
      (rmMultiplier e N (γ • τ)) v r) :
    HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e N τ) (rmMultiplier e N τ) v r := by
  obtain ⟨M, hM1, hMkill⟩ := h.dual_torsion
  obtain ⟨eqv₁⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN (γ • τ)
  obtain ⟨eqv₂⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN τ
  let φ := eqv₂.trans eqv₁.symm
  have hkill₁ : ∀ y : rmDualTorsion P e N (γ • τ), M • y = 0 := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact hMkill b b.2
  have hkill₂ : ∀ a ∈ (rmAutomorphyForm e N τ).dualLattice (L := rmLattice P τ),
      M • a ∈ rmLattice P τ := by
    intro a ha
    have hq : M • (QuotientAddGroup.mk ⟨a, ha⟩ : rmDualTorsion P e N τ) = 0 :=
      φ.injective (by rw [map_nsmul, map_zero]; exact hkill₁ _)
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    exact hq
  exact
    { toIsAmpleType := rmIsAmpleType P he.1 he.2.1 hN τ
      dual_torsion := ⟨M, hM1, hkill₂⟩
      val_eq_one := h.val_eq_one
      one_lt := h.one_lt
      hasMultiplicativeNorm := rmHasMultiplicativeNorm_of_moebius P hγ τ h.hasMultiplicativeNorm }

/-- Theta good reduction holds at `τ` iff it holds at `γ • τ`. -/
theorem rmHasGoodReduction_moebius_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {N : ℕ} (hN : N ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) {v : Valuation ℂ ℝ≥0} {r : ℕ} :
    HasGoodReduction (L := rmLattice P (γ • τ)) (rmAutomorphyForm e N (γ • τ))
        (rmMultiplier e N (γ • τ)) v r ↔
      HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e N τ) (rmMultiplier e N τ) v r := by
  refine ⟨rmHasGoodReduction_of_moebius P he hN hγ τ, fun h ↦ ?_⟩
  have h' : HasGoodReduction (L := rmLattice P (γ⁻¹ • γ • τ))
      (rmAutomorphyForm e N (γ⁻¹ • γ • τ)) (rmMultiplier e N (γ⁻¹ • γ • τ)) v r := by
    rwa [inv_smul_smul]
  exact rmHasGoodReduction_of_moebius P he hN ((GL2Plus F).inv_mem hγ) (γ • τ) h'

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
