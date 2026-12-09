module

public import Lib.HilbertModularForms.Silliman.Rationality.Descent.GaloisDescentQExp
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceInterface
import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.TypeStar

/-!
# Constructors for `S3M3InvarianceInput`

Provides constructors for building `S3M3InvarianceInput` from:
1. `S3M3InvarianceInput.ofAutStable`: `Aut(ℂ / K_glob)`-stability of `modSubspace` and
   `cuspSubspace` (deriving `*_spanned` via `autTensorAction_span_descent`).
2. `cuspSubspace_spanned_of_cuspMap`: a `K_glob`-linear boundary evaluation map `cM` whose
   `ℂ`-base change cuts out `cuspSubspace` (deriving `cuspSubspace_spanned` via
   `exists_finset_tmul_mem_ker_of_lTensor_eq_zero`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section Constructors

/-- Construct `S3M3InvarianceInput` from `component_mem_pkg`, `Aut(ℂ / K_glob)`-stability of
`modSubspace` and `cuspSubspace`, and `Gal(K_glob/ℚ)`-stability on `K_glob`-points. -/
theorem S3M3InvarianceInput.ofAutStable
    (hMem :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (_hd : 0 < d_glob) {f : AdelicFn F},
        f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫) →
        ∀ cl : NarrowClassGroup F,
          component P cl f ∈
            ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ))
    (hMod_aut :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
          z ∈ modSubspace hF P 𝔫 hd → autTensorAction σ z ∈ modSubspace hF P 𝔫 hd)
    (hMod_gal :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫/ℚ)),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ m : MFull P 𝔫 d_glob,
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd →
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ modSubspace hF P 𝔫 hd)
    (hCusp_aut :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
          z ∈ cuspSubspace hF P 𝔫 hd → autTensorAction σ z ∈ cuspSubspace hF P 𝔫 hd)
    (hCusp_gal :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫/ℚ)),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ m : MFull P 𝔫 d_glob,
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd →
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ cuspSubspace hF P 𝔫 hd) :
    S3M3InvarianceInput where
  component_mem_pkg := hMem
  modSubspace_spanned := by
    intro F _ _ _ hF P 𝔫 d_glob hd z hz
    let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    have : Module.Finite (K_glob P 𝔫) (MFull P 𝔫 d_glob) := finite_MFull P 𝔫 d_glob
    rw [autTensorAction_span_descent (card_le_aleph0_of_numberField (K_glob P 𝔫))
      (modSubspace hF P 𝔫 hd) (hMod_aut hF P 𝔫 hd)] at hz
    exact hz
  modSubspace_gal := hMod_gal
  cuspSubspace_spanned := by
    intro F _ _ _ hF P 𝔫 d_glob hd z hz
    let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    have : Module.Finite (K_glob P 𝔫) (MFull P 𝔫 d_glob) := finite_MFull P 𝔫 d_glob
    rw [autTensorAction_span_descent (card_le_aleph0_of_numberField (K_glob P 𝔫))
      (cuspSubspace hF P 𝔫 hd) (hCusp_aut hF P 𝔫 hd)] at hz
    exact hz
  cuspSubspace_gal := hCusp_gal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Helper discharging `cuspSubspace_spanned` from a `K_glob`-linear boundary map `cM` whose
`ℂ`-base change cuts out `cuspSubspace` inside `ℂ ⊗[K_glob] MFull`. -/
theorem cuspSubspace_spanned_of_cuspMap (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) {C : Type*} [AddCommGroup C]
    [Module (K_glob P 𝔫) C] (cM : MFull P 𝔫 d_glob →ₗ[K_glob P 𝔫] C)
    (hker : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob,
        z ∈ cuspSubspace hF P 𝔫 hd ↔ LinearMap.lTensor ℂ cM z = 0) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ z ∈ cuspSubspace hF P 𝔫 hd,
      z ∈ Submodule.span ℂ
        ((fun m : MFull P 𝔫 d_glob ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
          {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd}) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z hz
  obtain ⟨n, b, m, hm_ker, rfl⟩ :=
    exists_finset_tmul_mem_ker_of_lTensor_eq_zero cM ((hker z).mp hz)
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h1 : b i ⊗ₜ[K_glob P 𝔫] m i = b i • ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1]
  refine Submodule.smul_mem _ (b i) (Submodule.subset_span ⟨m i, ?_, rfl⟩)
  exact (hker _).mpr (by rw [LinearMap.lTensor_tmul, LinearMap.mem_ker.mp (hm_ker i),
    TensorProduct.tmul_zero])

end Constructors

end Lib.HilbertModularForms.Silliman.Rationality.Descent
