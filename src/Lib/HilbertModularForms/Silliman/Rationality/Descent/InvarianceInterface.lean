module

public import Lib.HilbertModularForms.Silliman.Rationality.Descent.GlobalTensorMul
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Group-Invariant Subspace Interface for Integral Rationality Descent

1. Defines `modSubspace` and `cuspSubspace` inside `ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob`.
2. Proves `component_mem_pkg_of_neg_or_mem`: `{±1}`-up-to-sign subgroup containment
   `pkg.Γ₀ ≤ {±1} · Gamma P 𝔫 cl` implies `component P cl f ∈ ClassicalSubgroupForms pkg.Γ₀` at
   every even weight `d_glob * W_tot P 𝔫`.
3. Defines `S3M3InvarianceInput` packaging the Galois- and `Aut(ℂ)`-invariant subspaces.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain NumberField TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section M3InterfaceDef

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Preimage of `ModularForms (d_glob * W_tot) (K1 𝔫)` inside `ℂ ⊗[K_glob] MFull`. -/
def modSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  { carrier := {z | ∃ f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫),
      ∀ cl, (anFullEquiv hF P 𝔫 hd z cl).1 = component P cl f}
    zero_mem' := ⟨0, Submodule.zero_mem _, fun cl ↦ by simp⟩
    add_mem' := by
      rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
      refine ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, fun cl ↦ ?_⟩
      simp only [map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂]
    smul_mem' := by
      rintro c _ ⟨f, hf, h⟩
      refine ⟨c • f, Submodule.smul_mem _ c hf, fun cl ↦ ?_⟩
      simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, h] }

/-- Preimage of `CuspForms (d_glob * W_tot) (K1 𝔫)` inside `ℂ ⊗[K_glob] MFull`. -/
def cuspSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  { carrier := {z | ∃ f ∈ CuspForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫),
      ∀ cl, (anFullEquiv hF P 𝔫 hd z cl).1 = component P cl f}
    zero_mem' := ⟨0, Submodule.zero_mem _, fun cl ↦ by simp⟩
    add_mem' := by
      rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
      refine ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, fun cl ↦ ?_⟩
      simp only [map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂]
    smul_mem' := by
      rintro c _ ⟨f, hf, h⟩
      refine ⟨c • f, Submodule.smul_mem _ c hf, fun cl ↦ ?_⟩
      simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, h] }

lemma cuspSubspace_le_modSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) :
    cuspSubspace hF P 𝔫 hd ≤ modSubspace hF P 𝔫 hd :=
  fun _ ⟨f, hf, h⟩ ↦ ⟨f, CuspForms_le_ModularForms _ _ hf, h⟩

private lemma slash_neg_one_even {k : ℤ} (hk : Even k) (φ : HilbertHalfSpace F → ℂ) :
    slash k (-1 : GL (Fin 2) F) φ = φ := by
  have hsc : (-1 : GL (Fin 2) F) = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  have hact : ∀ z : HilbertHalfSpace F, (-1 : GL (Fin 2) F) • z = z := fun z ↦ by
    ext w
    have hdet : 0 < ((toGLReal w (-1 : GL (Fin 2) F)).det : ℝ) := by
      simp [toGLReal, Matrix.det_fin_two]
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom]
  ext z
  rw [slash, hact, hsc, automorphyFactor_scalar]
  split_ifs
  · exact one_mul _
  · obtain ⟨m, rfl⟩ := hk
    rw [show m + m = 2 * m by ring, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, one_mul]

/-- Subgroup containment up to `{±1}` implies `component P cl f ∈ ClassicalSubgroupForms pkg.Γ₀`
at every even weight `d_glob * W_tot P 𝔫`. -/
theorem component_mem_pkg_of_neg_or_mem (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (hsub : ∀ cl, ∀ γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀,
      γ ∈ Gamma P 𝔫 cl ∨ (-1 : GL (Fin 2) F) * γ ∈ Gamma P 𝔫 cl)
    {f : AdelicFn F} (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (cl : NarrowClassGroup F) :
    component P cl f ∈
      ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) := by
  have hev : Even ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) :=
    (Int.even_natCast _).mpr ((even_W_tot P 𝔫).mul_left d_glob)
  refine mem_classicalSubgroupForms_iff.mpr
    ⟨fun γ hγ ↦ ?_, component_isHolomorphic P cl hf, fun γ hγ ↦ ?_⟩
  · rcases hsub cl γ hγ with h1 | h2
    · exact component_slash_eq P hf h1
    · have hm1 : (-1 : GL (Fin 2) F) ∈ GL2Plus F := by
        rw [mem_GL2Plus_iff]
        have hd : ((-1 : GL (Fin 2) F).det : F) = 1 := by
          change ((-1 : Matrix (Fin 2) (Fin 2) F).det) = 1; simp [Matrix.det_fin_two]
        rw [hd]; exact NumberField.isTotallyPositive_one
      have hγ_pos : γ ∈ GL2Plus F := ((pkg_fn hF P 𝔫 cl).hΓ₀G hγ).1
      have hsl := component_slash_eq P hf h2
      rwa [slash_mul _ hm1 hγ_pos, slash_neg_one_even hev] at hsl
  · have hcomp : slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) γ (component P cl f) =
        fun τ ↦ f τ (diagEmb γ⁻¹ * componentRep P cl * 1) := funext fun τ ↦ by
      have h := apply_eq_slash_inv_component P hf (c := cl) (inv_mem hγ) (one_mem (K1 𝔫))
        (g := diagEmb γ⁻¹ * componentRep P cl * 1) rfl τ
      rw [inv_inv] at h; exact h.symm
    rw [hcomp]; exact hf.2 _

/-- Minimal, crystal-clear Milestone 3 input interface consumed by Milestone 4 (`DischargeM4`).
Matches the exact M2 types (`K_glob`, `O_glob`, `ιK_glob`, `W_tot`, `LFull`, `galLFull_K`,
`anFullEquiv`, `pkg_fn`). -/
structure S3M3InvarianceInput : Prop where
  component_mem_pkg :
    ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      {d_glob : ℕ} (_hd : 0 < d_glob) {f : AdelicFn F},
      f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫) →
      ∀ cl : NarrowClassGroup F,
        component P cl f ∈
          ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  modSubspace_spanned :
    ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      {d_glob : ℕ} (hd : 0 < d_glob),
      letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ z ∈ modSubspace hF P 𝔫 hd,
        z ∈ Submodule.span ℂ
          ((fun m : MFull P 𝔫 d_glob ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
            {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd})
  modSubspace_gal :
    ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫/ℚ)),
      letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ m : MFull P 𝔫 d_glob,
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd →
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ modSubspace hF P 𝔫 hd
  cuspSubspace_spanned :
    ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      {d_glob : ℕ} (hd : 0 < d_glob),
      letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ z ∈ cuspSubspace hF P 𝔫 hd,
        z ∈ Submodule.span ℂ
          ((fun m : MFull P 𝔫 d_glob ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
            {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd})
  cuspSubspace_gal :
    ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫/ℚ)),
      letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ m : MFull P 𝔫 d_glob,
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd →
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ cuspSubspace hF P 𝔫 hd

end M3InterfaceDef

end Lib.HilbertModularForms.Silliman.Rationality.Descent
