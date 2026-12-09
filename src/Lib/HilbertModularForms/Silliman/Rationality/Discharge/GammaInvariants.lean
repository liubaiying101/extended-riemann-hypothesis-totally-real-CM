module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GlobalSubspaceBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModSubspaceInvariance
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspLimit
import Mathlib.Tactic.HaveI

/-!
# Group-Invariant Subspaces for Integral Rationality Descent

Re-exports the invariance package aligned with `S3M3InvarianceInput.ofAutStable`:
1. `component_mem_pkg`
2. `modSubspace`, `modSubspace_aut`, `modSubspace_gal`
3. `cuspSubspace`, `cuspSubspace_le_modSubspace`, `cuspSubspace_aut`, `cuspSubspace_gal`
-/

@[expose] public section

noncomputable section

open Complex NumberField TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman.Rationality
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section M3Exports

/-- Explicit Milestone 3 summary check matching `S3M3InvarianceInput.ofAutStable` hypotheses. -/
theorem m3_autStable_check :
    (∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (_hd : 0 < d_glob) {f : AdelicFn F},
        f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫) →
        ∀ cl : NarrowClassGroup F,
          component P cl f ∈
            ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)) ∧
    (∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
          z ∈ modSubspace hF P 𝔫 hd → autTensorAction σ z ∈ modSubspace hF P 𝔫 hd) ∧
    (∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫 / ℚ)),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ m : MFull P 𝔫 d_glob,
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd →
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ modSubspace hF P 𝔫 hd) ∧
    (∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
          z ∈ cuspSubspace hF P 𝔫 hd → autTensorAction σ z ∈ cuspSubspace hF P 𝔫 hd) ∧
    (∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫 / ℚ)),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ m : MFull P 𝔫 d_glob,
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd →
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ cuspSubspace hF P 𝔫 hd) :=
  ⟨component_mem_pkg, modSubspace_aut, modSubspace_gal, cuspSubspace_aut, cuspSubspace_gal⟩

end M3Exports

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
