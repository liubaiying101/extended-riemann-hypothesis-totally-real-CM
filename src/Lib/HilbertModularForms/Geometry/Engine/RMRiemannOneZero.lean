module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap

/-!
# The Pure `(1, 0)`-Tuple Riemann Relation for `rmLevelThetaCoord`

Specialises `rmLevelRiemann_relation` to the constant coefficient tuple `(1, 0)` on an index type
of cardinality `r`, with second argument `w = 0`:
`|T| θ_o(0)^r ∏_k θ_{μ k}(z) = c ∑_s (∏_k θ_{μ k - s}(0)) θ_{o + s}(z)^r` whenever `∑ μ = r • o`.
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelRiemann_oneZero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    [Fintype (RMLevelIndex P e (r * r * n))] {K : Type} [Fintype K] (hK : Fintype.card K = r)
    (o : RMLevelIndex P e (r * r * n)) (μ : K → RMLevelIndex P e (r * r * n))
    (hμ : ∑ k : K, μ k = r • o) (z : RMComplexSpace F) :
    ∃ c : ℕ, 0 < c ∧
      (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) * rmLevelThetaCoord P e n r τ o 0 ^ r *
          ∏ k : K, rmLevelThetaCoord P e n r τ (μ k) z =
        (c : ℂ) * ∑ s : RMLevelIndex P e (r * r * n),
          (∏ k : K, rmLevelThetaCoord P e n r τ (μ k - s) 0) * rmLevelThetaCoord P e n r τ (o + s) z ^ r := by
  have hp1 : ∑ _l : K, ((1 : 𝓞 F), (0 : 𝓞 F)).1 * ((1 : 𝓞 F), (0 : 𝓞 F)).1 = (r : 𝓞 F) := by
    simp [hK]
  have hp2 : ∑ _l : K, ((1 : 𝓞 F), (0 : 𝓞 F)).1 * ((1 : 𝓞 F), (0 : 𝓞 F)).2 = 0 := by simp
  have hsum : ∑ k : K, rmLevelIndexSmul P e (r * r * n) ((1 : 𝓞 F), (0 : 𝓞 F)).1 (μ k) =
      ∑ k : K, rmLevelIndexSmul P e (r * r * n) ((1 : 𝓞 F), (0 : 𝓞 F)).1 ((fun _ ↦ o) k) := by
    simp [rmLevelIndexSmul_one, hμ, hK]
  have hrel := rmLevelRiemann_relation P he hn hr τ hp1 hp2 hp1 hp2 hsum 0 z
  have h1 : ∀ u : RMComplexSpace F, rmIntAction (1 : 𝓞 F) u = u := fun u ↦ by
    ext w
    simp [rmIntAction]
  have hprod : ∀ (ν : K → RMLevelIndex P e (r * r * n)) (u : RMComplexSpace F),
      rmLevelThetaProduct P e n r τ (fun _ ↦ (1, 0)) ν 0 u =
        ∏ k : K, rmLevelThetaCoord P e n r τ (ν k) u := fun ν u ↦ by
    simp [rmLevelThetaProduct, h1]
  simpa [hprod, rmLevelIndexSmul_one, Finset.prod_const, Finset.card_univ, hK] using hrel

end Lib.HilbertModularForms.Geometry.Engine
