module

public import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicU2Step
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic.TypeStar

/-!
# Dyadic `U₂`-descent from `Γ₁(2^b M')` to `Γ₁(2M')`

Let `f ∈ M_k(Γ₁(2^b M'))` (`b ≥ 1`, `M'` odd) be such that every translate `f ∣ γ`,
`γ ∈ Γ₀(2^b) ∩ Γ₁(M')`, has `q`-expansion in `ιO(1 + ϖ O⟦q⟧)`, and such that `f` vanishes at the
cusp `γ_b · ∞`, `γ_b = [[1,0],[2^b,1]]`. Then there is a form `F₁ ∈ M_{k₁}(Γ₁(2M'))`, `k₁ ≥ 1`,
with `q`-expansion in `ιO(1 + ϖ O⟦q⟧)` vanishing at `γ₁ · ∞`.

Proof: norm down to `Γ₀(2^b) ∩ Γ₁(M')` (`DyadicU2.exists_norm_step`), apply `U₂` `b - 1` times
(`DyadicU2.exists_descent_to_one`), and restrict to `Γ₁(2M') ≤ Γ₀(2) ∩ Γ₁(M')`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open CongruenceSubgroup Filter ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm Topology

/-- **Dyadic descent** from `Γ₁(2^b M')` to `Γ₁(2M')`, preserving `ϖ`-goodness of the
`q`-expansion at `∞` and vanishing at the cusp `[[1,0],[2^b,1]] · ∞`. -/
theorem exists_gamma1_two_descent {O : Type*} [CommRing O] (ιO : O →+* ℂ) (ϖ : O)
    {b M' : ℕ} (hb : 1 ≤ b) (_hM'5 : 5 ≤ M') (hM'odd : Odd M') {k : ℕ} (hk : 1 ≤ k)
    (f : ModularForm (Gamma1 (2 ^ b * M')) (k : ℤ))
    (hgood : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (2 ^ b) → γ ∈ Gamma1 M' →
      ∃ q : PowerSeries O, q - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
        qExpansion 1 (⇑f ∣[(k : ℤ)] γ) = PowerSeries.map ιO q)
    (htend : Tendsto (fun τ ↦ (⇑f ∣[(k : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ)
      UpperHalfPlane.atImInfty (𝓝 0)) :
    ∃ (k₁ : ℕ) (_ : 1 ≤ k₁) (F₁ : ModularForm (Gamma1 (2 * M')) (k₁ : ℤ)),
      (∃ q : PowerSeries O, q - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
        qExpansion 1 (⇑F₁ : ℍ → ℂ) = PowerSeries.map ιO q) ∧
      Tendsto (fun τ ↦ (⇑F₁ ∣[(k₁ : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow 1)) τ)
        UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  obtain ⟨k₀, hk₀, F₀, hF₀, htF₀⟩ :=
    DyadicU2.exists_norm_step (ιO := ιO) (ϖ := ϖ) hM'odd hk f hgood htend
  obtain ⟨k₁, hk₁, F₁, hF₁, htF₁⟩ := DyadicU2.exists_descent_to_one hM'odd n k₀ hk₀ F₀ hF₀ htF₀
  exact ⟨k₁, hk₁, ModularForm.restrict (Subgroup.map_mono (DyadicU2.gamma1_two_mul_le M')) F₁,
    hF₁, htF₁⟩

end Lib.HilbertModularForms.Silliman.Dyadic
