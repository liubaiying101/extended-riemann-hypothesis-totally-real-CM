module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Geometry.Engine.RMGeometricPackageAssembler
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondClauses12

/-!
# Degree-One (`g = 1`) Rationality Integration into `IntegralLatticeFullProp`

Integrates `finrank_one_integralLatticeFull_uncond` (`[F : ℚ] = 1`) with the `g ≥ 2` case
via `integralLatticeFullProp_of_geTwo` to yield `Lib.BrumerStark.IntegralLatticeFullProp`
for all totally real number fields `F`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality

/-- Unconditional `IntegralLatticeFull` + `cuspFormsOver` for all totally real fields `F` with
`[F : ℚ] = 1`, all polarizations `P`, all weights `k ≥ 2`, and all levels `𝔫`. -/
theorem integralLatticeFull_finrank_one (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F)
    (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ :=
  finrank_one_integralLatticeFull_uncond F hF1 P k hk 𝔫

/-- Combines the unconditional `g = 1` case with a `2 ≤ [F : ℚ]` proof to discharge
`Lib.BrumerStark.IntegralLatticeFullProp` for ALL totally real number fields `F`. -/
theorem integralLatticeFullProp_of_geTwo
    (hge2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      2 ≤ Module.finrank ℚ F →
      ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ 𝔫 : (Ideal (𝓞 F))⁰,
        IntegralLatticeFull P k 𝔫 ∧
          qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ) :
    Lib.BrumerStark.IntegralLatticeFullProp := by
  intro F _ _ _ P k hk 𝔫
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  by_cases h1 : Module.finrank ℚ F = 1
  · exact integralLatticeFull_finrank_one F h1 P k hk 𝔫
  · exact hge2 F (by omega) P k hk 𝔫

/-- Unconditional `ℚ`-rationality of `diamond 𝔫 𝔞 f` for all totally real fields `F` with
`[F : ℚ] = 1`, all polarizations `P`, all weights `k ≥ 2`, and all levels `𝔫`. -/
theorem diamondRat_finrank_one (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F)
    (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    (hc : ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) :
    ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f) :=
  finrank_one_diamond_rat_uncond F hF1 P k hk 𝔫 𝔞 hf hc

/-- Combines the unconditional `g = 1` diamond rationality with a `2 ≤ [F : ℚ]` proof to discharge
`HMFDiamondRatProp F` for EVERY totally real number field `F`. -/
theorem diamondRatProp_of_geTwo (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (hge2 : 2 ≤ Module.finrank ℚ F → HMFDiamondRatProp F) :
    HMFDiamondRatProp F := by
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  by_cases h1 : Module.finrank ℚ F = 1
  · intro P k hk 𝔫 𝔞 f hf hc
    exact diamondRat_finrank_one F h1 P k hk 𝔫 𝔞 hf hc
  · exact hge2 (by omega)

end Lib.HilbertModularForms.Silliman.Rationality
