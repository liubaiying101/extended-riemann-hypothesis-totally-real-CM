module

public import Lib.HilbertGalois.Quaternion.GL2CharProj
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Lib.HilbertGalois.Quaternion.GL2HyperbolicMixedVanishing
import Lib.HilbertGalois.Quaternion.HilbertPetersson
import Mathlib.Tactic.TypeStar

/-!
# `GL₂` Shimizu–Bergman trace formula for odd-det test functions (`g ≥ 2, k ≥ 3`)

Re-exports `GL2CharProj`, `DefiniteCharProj`, `GL2EllipticOrbit`, `HilbertPetersson`, and
`GL2HyperbolicMixedVanishing`, and combines `tendsto_truncated_bergman_trace`,
`tendsto_truncated_bergman_eq_ellipticSum`, and `finite_support_gl2EllOrbitalTerm` via
`tendsto_nhds_unique` to prove `gl2_bergman_trace_eq_ellipticSum`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Shimizu–Bergman `GL₂` trace formula for odd-det test functions**: for `[F : ℚ] ≥ 2`, `k ≥ 3`,
central-unit parity compatibility `hZ`, and any `K₁(𝔫)`-bi-invariant test function `φ` supported on
`HasOddDetOrd v₀`, `Tr(φ | S_k(K₁(𝔫)))` equals the finite sum of `gl2EllOrbitalTerm`. -/
theorem gl2_bergman_trace_eq_ellipticSum (hg : 2 ≤ Module.finrank ℚ F)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ) :
    (Set.Finite {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) |
        gl2EllOrbitalTerm k 𝔫 φ c' ≠ 0}) ∧
      LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫))
        ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)) =
      ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  exact ⟨finite_support_gl2EllOrbitalTerm k 𝔫 hφ,
    tendsto_nhds_unique (tendsto_truncated_bergman_trace P hk 𝔫 hZ v₀ hφ hodd)
      (tendsto_truncated_bergman_eq_ellipticSum P hg hk 𝔫 hZ v₀ hφ hodd)⟩

end Lib.HilbertGalois
