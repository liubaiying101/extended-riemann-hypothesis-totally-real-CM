module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1Closure

/-!
# The `K₁(𝔫)`-Fixed Torsion Line `T₁ = muLine`

`muLine P 𝔫 c ⊆ TorsIdx P 𝔫 c` is the image of `muTorsToTorsIdx`, i.e. the classes of the vectors
`u = ![0, u₁]` with `𝔫 · u₁ ⊆ (t_c 𝔡)⁻¹`, matching `MuTorsIdx` (`NormModel.MuTorsionIndex`,
`muTorsToTorsIdx`: `u₁ ↦ ![0, u₁]`).

## Stabilizer verification for `Γ_c(𝔫) = GL₂⁺(F) ∩ g_c K₁(𝔫) g_c⁻¹`

* Torsion points: `t ↦ exp(rmPeriodMap τ (torsIdxRep t))` (`rmTorsionComplexPt`,
  `RMOrbitTorsionPoints`), where `rmPeriodMap τ v = v₀ τ + v₁` (`RMThetaLattice`), on the lattice
  `Λ_c = 𝓞 ⊕ (t_c 𝔡)⁻¹` (`polarizationLattice`: `v₀ ∈ 𝓞`, `v₁ ∈ (t_c 𝔡)⁻¹`).
* Möbius transport: `rmMoebiusMap_rmPeriodMap` (`RMMoebiusIsogeny`): `z ↦ z / (cτ + d)` sends
  `rmPeriodMap τ v` to `rmPeriodMap (γ • τ) (v ᵥ* γ⁻¹)` (row vectors).
* `mem_Gamma_iff` (`PolarizationData`): `γ = [[a, b], [c, d]] ∈ Γ_c(𝔫)` iff `a, d ∈ 𝓞`,
  `b ∈ (t_c 𝔡)⁻¹`, `c ∈ t_c 𝔡 𝔫`, `d - 1 ∈ 𝔫`, `det γ = ε ∈ 𝓞ˣ` (so `a ≡ ε mod 𝔫`).
* For `v = ![0, u₁]`, `u₁ ∈ 𝔫⁻¹ (t_c 𝔡)⁻¹`: `v ᵥ* γ⁻¹ = ε⁻¹ (-u₁ c, u₁ a) ≡ v (mod Λ_c)`, so every
  point of `muLine` is fixed by `Γ_c(𝔫)`; for `v = ![u₀, 0]` one gets `ε⁻¹ (u₀ d, -u₀ b)`, which is
  not `≡ v` in general (fixed only by a `Γ¹(𝔫)`-type group).
* On the Tate object at `∞`, points of `muLine` are roots of unity (`z = u₁` real direction),
  so this is the `μ_𝔫`-line; the constant field of `K(U'_{c₀, muLine})` is not enlarged by
  `ζ_{p^e}` since the stabilizer of one vector in `GL₂(𝓞/𝔫)` has full determinant image
  (formalized via `OrbitK1ConstantsProp`).
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F]

/-- **`T₁`**: the `K₁(𝔫)`-fixed (`μ_𝔫`-type) torsion line `{![0, u₁]}` in every class. -/
def muLine (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : TorsFam P 𝔫 :=
  fun c ↦ Set.range (muTorsToTorsIdx P 𝔫 c)

theorem mem_muLine_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (t : TorsIdx P 𝔫 c) : t ∈ muLine P 𝔫 c ↔ ∃ u : MuTorsIdx P 𝔫 c, muTorsToTorsIdx P 𝔫 c u = t :=
  Iff.rfl

theorem zero_mem_muLine (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    (0 : TorsIdx P 𝔫 c) ∈ muLine P 𝔫 c :=
  ⟨0, map_zero _⟩

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
