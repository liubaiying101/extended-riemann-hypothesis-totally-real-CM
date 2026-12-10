module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity

/-!
# Classical Hilbert Modular Forms for Arbitrary Subgroups

The theta coordinates of the complex model are invariant under a finite-index subgroup
`Γ_alg` of `GammaPrincipal P 𝔪 c` (whenever `U⁺ ≠ U²`), so the complex GAGA engine is
formulated for arbitrary subgroups. This file provides the subgroup variant of `ClassicalPrincipalForms`:

1. `ClassicalSubgroupForms Γ k`: holomorphic weight-`k` forms invariant under an arbitrary subgroup
   `Γ ≤ GL₂(F)`, bounded at every cusp; `ClassicalPrincipalForms P k 𝔪 c` is the special case
   `Γ = GammaPrincipal P 𝔪 c` (`classicalPrincipalForms_eq_subgroupForms`).
2. Antitonicity in `Γ`, closure under `1`, products and powers, and stability under `slash k g`
   for `g ∈ GL2Plus F` normalising `Γ`.
3. `classicalSubgroupSubmodule Γ k ⊆ HolomorphicHalfSpaceRing F` and its linear identification
   with `ClassicalSubgroupForms Γ k`.
4. `exists_eq_const_of_mem_classicalSubgroupForms_zero`: weight-`0` forms are constant as soon as
   the weight-`0` piece is finite-dimensional.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Classical holomorphic Hilbert modular forms of weight `k` for an arbitrary subgroup
`Γ ≤ GL₂(F)`: `Γ`-invariant under `slash k`, holomorphic on `ℍ^F`, and bounded at every cusp. -/
def ClassicalSubgroupForms (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ) :
    Submodule ℂ (HilbertHalfSpace F → ℂ) :=
  (⨅ γ ∈ Γ, LinearMap.ker (slashLinear k γ - LinearMap.id)) ⊓
    { carrier := {φ | IsHolomorphic φ}
      zero_mem' := isHolomorphic_zero
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂
      smul_mem' := fun a _ h ↦ h.smul a } ⊓
    { carrier := {φ | ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)}
      zero_mem' := fun γ _ ↦ by
        have h0 : slash k γ (0 : HilbertHalfSpace F → ℂ) = 0 := by ext z; simp [slash]
        rw [h0]; exact isBigO_zero _ _
      add_mem' := fun {φ₁ φ₂} h₁ h₂ γ hγ ↦ by
        have hadd : slash k γ (φ₁ + φ₂) = slash k γ φ₁ + slash k γ φ₂ :=
          (slashLinear k γ).map_add φ₁ φ₂
        rw [hadd]; exact (h₁ γ hγ).add (h₂ γ hγ)
      smul_mem' := fun a {φ} h γ hγ ↦ by
        have hsm : slash k γ (a • φ) = a • slash k γ φ := (slashLinear k γ).map_smul a φ
        rw [hsm]; exact (h γ hγ).const_smul_left a }

theorem mem_classicalSubgroupForms_iff {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {φ : HilbertHalfSpace F → ℂ} :
    φ ∈ ClassicalSubgroupForms Γ k ↔
      (∀ γ ∈ Γ, slash k γ φ = φ) ∧ IsHolomorphic φ ∧
        ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  rw [ClassicalSubgroupForms, Submodule.mem_inf, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    slashLinear_apply, sub_eq_zero]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- `ClassicalPrincipalForms P k 𝔪 c` is `ClassicalSubgroupForms` for `GammaPrincipal P 𝔪 c`. -/
theorem classicalPrincipalForms_eq_subgroupForms (P : PolarizationData F) (k : ℤ)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    ClassicalPrincipalForms P k 𝔪 c = ClassicalSubgroupForms (GammaPrincipal P 𝔪 c) k :=
  rfl

/-- More invariance means fewer forms. -/
theorem classicalSubgroupForms_anti {Γ₁ Γ₂ : Subgroup (GL (Fin 2) F)} (h : Γ₁ ≤ Γ₂) (k : ℤ) :
    ClassicalSubgroupForms Γ₂ k ≤ ClassicalSubgroupForms Γ₁ k := fun φ hφ ↦ by
  rw [mem_classicalSubgroupForms_iff] at hφ ⊢
  exact ⟨fun γ hγ ↦ hφ.1 γ (h hγ), hφ.2⟩

/-- A `Γ`-form that is moreover `G`-invariant is a `G`-form. -/
theorem mem_classicalSubgroupForms_of_invariant {Γ G : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {φ : HilbertHalfSpace F → ℂ} (hφ : φ ∈ ClassicalSubgroupForms Γ k)
    (hG : ∀ g ∈ G, slash k g φ = φ) : φ ∈ ClassicalSubgroupForms G k := by
  rw [mem_classicalSubgroupForms_iff] at hφ ⊢
  exact ⟨hG, hφ.2⟩

theorem slash_zero_one (γ : GL (Fin 2) F) :
    slash (F := F) 0 γ (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1 := by
  ext z
  simp [slash, automorphyFactor, detNormFactor]

theorem classicalSubgroupForms_one_mem (Γ : Subgroup (GL (Fin 2) F)) :
    (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) ∈ ClassicalSubgroupForms Γ 0 := by
  rw [mem_classicalSubgroupForms_iff]
  refine ⟨fun γ _ ↦ slash_zero_one γ, isHolomorphic_const 1, fun γ _ ↦ ?_⟩
  rw [slash_zero_one γ]

theorem classicalSubgroupForms_mul_mem {Γ : Subgroup (GL (Fin 2) F)} {a b : ℤ}
    {φ ψ : HilbertHalfSpace F → ℂ} (hφ : φ ∈ ClassicalSubgroupForms Γ a)
    (hψ : ψ ∈ ClassicalSubgroupForms Γ b) :
    (fun z ↦ φ z * ψ z) ∈ ClassicalSubgroupForms Γ (a + b) := by
  rw [mem_classicalSubgroupForms_iff] at hφ hψ ⊢
  refine ⟨fun γ hγ ↦ ?_, hφ.2.1.mul hψ.2.1, fun γ hγ ↦ ?_⟩
  · rw [slash_add_weight, hφ.1 γ hγ, hψ.1 γ hγ]
  · rw [slash_add_weight]
    simpa using (hφ.2.2 γ hγ).mul (hψ.2.2 γ hγ)

theorem classicalSubgroupForms_pow_mem {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {φ : HilbertHalfSpace F → ℂ} (hφ : φ ∈ ClassicalSubgroupForms Γ k) (n : ℕ) :
    (fun z ↦ φ z ^ n) ∈ ClassicalSubgroupForms Γ ((n : ℤ) * k) := by
  induction n with
  | zero => simpa using classicalSubgroupForms_one_mem Γ
  | succ n ih =>
    have h := classicalSubgroupForms_mul_mem ih hφ
    rw [show ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k by push_cast; ring]
    simpa [pow_succ] using h

/-- `slash k g` by a totally positive `g` normalising `Γ` preserves `ClassicalSubgroupForms Γ k`. -/
theorem slash_mem_classicalSubgroupForms {Γ : Subgroup (GL (Fin 2) F)} (hΓ : Γ ≤ GL2Plus F)
    {k : ℤ} {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) (hnorm : ∀ γ ∈ Γ, g * γ * g⁻¹ ∈ Γ)
    {φ : HilbertHalfSpace F → ℂ} (hφ : φ ∈ ClassicalSubgroupForms Γ k) :
    slash k g φ ∈ ClassicalSubgroupForms Γ k := by
  rw [mem_classicalSubgroupForms_iff] at hφ ⊢
  refine ⟨fun γ hγ ↦ ?_, hφ.2.1.slash k hg, fun δ hδ ↦ ?_⟩
  · have hconj := hnorm γ hγ
    rw [← slash_mul k hg (hΓ hγ), show g * γ = (g * γ * g⁻¹) * g by group,
      slash_mul k (hΓ hconj) hg, hφ.1 _ hconj]
  · rw [← slash_mul k hg hδ]
    exact hφ.2.2 _ (mul_mem hg hδ)

/-- `ClassicalSubgroupForms Γ k` embedded as a `ℂ`-submodule of `HolomorphicHalfSpaceRing F`. -/
def classicalSubgroupSubmodule (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ) :
    Submodule ℂ (HolomorphicHalfSpaceRing F) :=
  (ClassicalSubgroupForms Γ k).comap (holomorphicHalfSpaceSubalgebra F).val.toLinearMap

theorem classicalPrincipalSubmodule_eq_subgroupSubmodule (P : PolarizationData F) (k : ℤ)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    classicalPrincipalSubmodule P k 𝔪 c = classicalSubgroupSubmodule (GammaPrincipal P 𝔪 c) k :=
  rfl

theorem mem_classicalSubgroupSubmodule_iff {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {x : HolomorphicHalfSpaceRing F} :
    x ∈ classicalSubgroupSubmodule Γ k ↔ x.1 ∈ ClassicalSubgroupForms Γ k :=
  Iff.rfl

/-- Linear identification of the two incarnations of the weight-`k` piece. -/
def classicalSubgroupEquiv (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ) :
    classicalSubgroupSubmodule Γ k ≃ₗ[ℂ] ClassicalSubgroupForms Γ k where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, (mem_classicalSubgroupForms_iff.mp y.2).2.1⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_classicalSubgroupSubmodule_eq (Γ : Subgroup (GL (Fin 2) F)) (k : ℤ) :
    Module.finrank ℂ (classicalSubgroupSubmodule Γ k) =
      Module.finrank ℂ (ClassicalSubgroupForms Γ k) :=
  (classicalSubgroupEquiv Γ k).finrank_eq

theorem classicalSubgroupSubmodule_one_mem (Γ : Subgroup (GL (Fin 2) F)) :
    (1 : HolomorphicHalfSpaceRing F) ∈ classicalSubgroupSubmodule Γ 0 :=
  classicalSubgroupForms_one_mem Γ

theorem classicalSubgroupSubmodule_mul_mem {Γ : Subgroup (GL (Fin 2) F)} {a b : ℤ}
    {x y : HolomorphicHalfSpaceRing F} (hx : x ∈ classicalSubgroupSubmodule Γ a)
    (hy : y ∈ classicalSubgroupSubmodule Γ b) : x * y ∈ classicalSubgroupSubmodule Γ (a + b) :=
  classicalSubgroupForms_mul_mem hx hy

/-- **Weight-`0` forms are constant** as soon as the weight-`0` piece is finite-dimensional:
the weight-`0` piece is then a finite `ℂ`-subalgebra of the integral domain
`HolomorphicHalfSpaceRing F`, hence equal to `ℂ`. -/
theorem exists_eq_const_of_mem_classicalSubgroupForms_zero {Γ : Subgroup (GL (Fin 2) F)}
    [FiniteDimensional ℂ (ClassicalSubgroupForms Γ 0)] {φ : HilbertHalfSpace F → ℂ}
    (hφ : φ ∈ ClassicalSubgroupForms Γ 0) : ∃ c : ℂ, φ = fun _ ↦ c := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let S : Subalgebra ℂ (HolomorphicHalfSpaceRing F) :=
    { carrier := {x | x ∈ classicalSubgroupSubmodule Γ 0}
      mul_mem' := fun {a b} ha hb ↦ by
        have h := classicalSubgroupSubmodule_mul_mem ha hb
        rwa [zero_add] at h
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      algebraMap_mem' := fun c ↦ by
        have h := Submodule.smul_mem _ c (classicalSubgroupSubmodule_one_mem Γ)
        rwa [← Algebra.algebraMap_eq_smul_one] at h }
  have hS_eq : S.toSubmodule = classicalSubgroupSubmodule Γ 0 := rfl
  have hS_fg : S.toSubmodule.FG := by
    rw [hS_eq]
    have : Module.Finite ℂ (classicalSubgroupSubmodule Γ 0) :=
      Module.Finite.equiv (classicalSubgroupEquiv Γ 0).symm
    exact Module.Finite.iff_fg.mp this
  let x : HolomorphicHalfSpaceRing F := ⟨φ, (mem_classicalSubgroupForms_iff.mp hφ).2.1⟩
  have hint : IsIntegral ℂ x := IsIntegral.of_mem_of_fg S hS_fg x hφ
  have hdeg : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ x hdeg
  exact ⟨c, by rw [show φ = x.1 from rfl, ← hc]; rfl⟩

end Lib.HilbertModularForms.Silliman.Rationality
