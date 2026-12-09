module

public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.TypeStar

/-!
# Pure `σ ⊗ id` `galL` on `K₁(𝔫)`-Invariants (`μ_𝔫`-Model `Y₁(𝔫)_μ`, Spike 5 §3)

Implements Spike 5 §3's `K₁(𝔫)`-invariant Galois action rule on `O_N = CycAway m N = ℤ[1/N, ζ_m]`
with ZERO `diag(1, u_σ)` diamond twist:
1. `galL_unique_of_qO_inj`: when `qO` is injective, any `galL` satisfying `hgal_qO` is unique
   (mathematically ruling out any nontrivial `diag(1, u_σ)` twist on `K₁(𝔫)`-invariants).
2. `awayIntToCycAway` & `galAwayEquiv_awayIntToCycAway`: canonical inclusion `ℤ[1/N] →+* ℤ[1/N, ζ_m]`
   fixed pointwise by `galAwayEquiv N σ`.
3. `pureTensorGalL`: pure `σ ⊗ id` on `CycAway m N ⊗[ℤ[1/N]] L₀`, proving `hgal_smul` and `hgal_qO`.
4. `descendGalL_of_fullLevel_invariants`: descends a full-level `N3`-twisted action to a
   `K₁(𝔫)`-invariant submodule with zero additional twist.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality

section K1InvariantsPureGalL

variable {F : Type} [Field F] [NumberField F]

/-- Uniqueness of `galL`: when `qO` is injective, any additive `galL` compatible with
`QExpansion.map (galAwayEquiv N σ)` is uniquely determined (ruling out any nontrivial
`diag(1, u_σ)` twist on `K₁(𝔫)`-invariants). -/
theorem galL_unique_of_qO_inj {m N : ℕ} [NeZero m]
    {L : Type*} [AddCommGroup L] [Module (CycAway m N) L]
    (qO : L →ₗ[CycAway m N] QExpansion F (CycAway m N)) (hqO_inj : Function.Injective qO)
    (galL₁ galL₂ : Gal(CyclotomicField m ℚ/ℚ) → L →+ L)
    (h1 : ∀ σ l, qO (galL₁ σ l) = QExpansion.map (galAwayEquiv N σ).toRingHom (qO l))
    (h2 : ∀ σ l, qO (galL₂ σ l) = QExpansion.map (galAwayEquiv N σ).toRingHom (qO l)) :
    galL₁ = galL₂ := by
  ext σ l
  exact hqO_inj ((h1 σ l).trans (h2 σ l).symm)

/-- Canonical ring homomorphism `ℤ[1/N] →+* ℤ[1/N, ζ_m] = CycAway m N`. -/
def awayIntToCycAway (m N : ℕ) [NeZero m] : Localization.Away (N : ℤ) →+* CycAway m N :=
  IsLocalization.Away.lift (N : ℤ)
    (show IsUnit (algebraMap ℤ (CycAway m N) (N : ℤ)) by
      rw [eq_intCast, Int.cast_natCast]
      simpa [map_natCast] using IsLocalization.Away.algebraMap_isUnit
        (S := CycAway m N) (N : 𝓞 (CyclotomicField m ℚ)))

@[simp]
theorem awayIntToCycAway_algebraMap {m N : ℕ} [NeZero m] (a : ℤ) :
    awayIntToCycAway m N (algebraMap ℤ (Localization.Away (N : ℤ)) a) = (a : CycAway m N) := by
  simp [awayIntToCycAway]

/-- `galAwayEquiv N σ` fixes `Localization.Away (N : ℤ)` pointwise. -/
theorem galAwayEquiv_awayIntToCycAway {m N : ℕ} [NeZero m]
    (σ : Gal(CyclotomicField m ℚ/ℚ)) (z : Localization.Away (N : ℤ)) :
    galAwayEquiv N σ (awayIntToCycAway m N z) = awayIntToCycAway m N z := by
  obtain ⟨r, a, hz⟩ := IsLocalization.Away.surj (N : ℤ) z
  have hu : IsUnit ((N : CycAway m N) ^ r) := by
    simpa [map_natCast] using (IsLocalization.Away.algebraMap_isUnit
      (S := CycAway m N) (N : 𝓞 (CyclotomicField m ℚ))).pow r
  refine hu.mul_right_cancel ?_
  have h1 : awayIntToCycAway m N z * (N : CycAway m N) ^ r = (a : CycAway m N) := by
    have h0 := congrArg (awayIntToCycAway m N) hz
    simpa [map_mul, map_pow, awayIntToCycAway_algebraMap] using h0
  calc galAwayEquiv N σ (awayIntToCycAway m N z) * (N : CycAway m N) ^ r
      = galAwayEquiv N σ (awayIntToCycAway m N z * (N : CycAway m N) ^ r) := by
        simp [map_mul, map_pow, map_natCast]
    _ = galAwayEquiv N σ (a : CycAway m N) := by rw [h1]
    _ = (a : CycAway m N) := by simp [map_intCast]
    _ = awayIntToCycAway m N z * (N : CycAway m N) ^ r := h1.symm

/-- **Pure `σ ⊗ id` `galL` on `K₁(𝔫)`-invariants (`μ_𝔫`-model over `ℤ[1/N]`):**
given a `ℤ[1/N]`-module `L₀`, defines `σ ⊗ id` on `CycAway m N ⊗[ℤ[1/N]] L₀` with zero twist. -/
def pureTensorGalL {m N : ℕ} [NeZero m] {L₀ : Type*} [AddCommGroup L₀]
    [Module (Localization.Away (N : ℤ)) L₀] (σ : Gal(CyclotomicField m ℚ/ℚ)) :
    letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
    (CycAway m N ⊗[Localization.Away (N : ℤ)] L₀) →+
      (CycAway m N ⊗[Localization.Away (N : ℤ)] L₀) :=
  letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun a ↦
        { toFun := fun l₀ ↦ galAwayEquiv N σ a ⊗ₜ[Localization.Away (N : ℤ)] l₀
          map_zero' := by simp
          map_add' := fun l₁ l₂ ↦ by simp [TensorProduct.tmul_add] }
      map_zero' := by ext l₀; simp
      map_add' := fun a₁ a₂ ↦ by ext l₀; simp [map_add, TensorProduct.add_tmul] }
    fun r a l₀ ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hsm : r • a = awayIntToCycAway m N r * a := rfl
      have hsm' : r • galAwayEquiv N σ a = awayIntToCycAway m N r * galAwayEquiv N σ a := rfl
      rw [hsm, map_mul, galAwayEquiv_awayIntToCycAway, ← hsm', TensorProduct.smul_tmul]

theorem pureTensorGalL_tmul {m N : ℕ} [NeZero m] {L₀ : Type*} [AddCommGroup L₀]
    [Module (Localization.Away (N : ℤ)) L₀] (σ : Gal(CyclotomicField m ℚ/ℚ))
    (a : CycAway m N) (l₀ : L₀) :
    letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
    pureTensorGalL (m := m) (N := N) σ (a ⊗ₜ[Localization.Away (N : ℤ)] l₀) =
      galAwayEquiv N σ a ⊗ₜ[Localization.Away (N : ℤ)] l₀ := by
  let _ : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
  simp [pureTensorGalL]

/-- `pureTensorGalL` is `galAwayEquiv N σ`-semilinear over `CycAway m N`. -/
theorem pureTensorGalL_smul_cycAway {m N : ℕ} [NeZero m] {L₀ : Type*} [AddCommGroup L₀]
    [Module (Localization.Away (N : ℤ)) L₀] (σ : Gal(CyclotomicField m ℚ/ℚ))
    (c : CycAway m N)
    (x : letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
      CycAway m N ⊗[Localization.Away (N : ℤ)] L₀) :
    letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
    pureTensorGalL (m := m) (N := N) σ (c • x) =
      galAwayEquiv N σ c • pureTensorGalL (m := m) (N := N) σ x := by
  let _ : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul a l₀ =>
    rw [TensorProduct.smul_tmul', pureTensorGalL_tmul, pureTensorGalL_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x₁ x₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

/-- `pureTensorGalL` satisfies `hgal_qO` for any `qO` base-changed from `q₀` over `ℤ[1/N]`. -/
theorem pureTensorGalL_qO {m N : ℕ} [NeZero m] {L₀ : Type*} [AddCommGroup L₀]
    [Module (Localization.Away (N : ℤ)) L₀]
    (q₀ : L₀ →ₗ[Localization.Away (N : ℤ)] QExpansion F (Localization.Away (N : ℤ)))
    (qO :
      letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
      (CycAway m N ⊗[Localization.Away (N : ℤ)] L₀) →ₗ[CycAway m N] QExpansion F (CycAway m N))
    (hqO : ∀ (a : CycAway m N) (l₀ : L₀),
      letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
      qO (a ⊗ₜ[Localization.Away (N : ℤ)] l₀) =
        a • QExpansion.map (awayIntToCycAway m N) (q₀ l₀))
    (σ : Gal(CyclotomicField m ℚ/ℚ))
    (x : letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
      CycAway m N ⊗[Localization.Away (N : ℤ)] L₀) :
    letI : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
    qO (pureTensorGalL (m := m) (N := N) σ x) =
      QExpansion.map (galAwayEquiv N σ).toRingHom (qO x) := by
  let _ : Algebra (Localization.Away (N : ℤ)) (CycAway m N) := (awayIntToCycAway m N).toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul a l₀ =>
    rw [pureTensorGalL_tmul, hqO, hqO]
    ext 𝔪 <;> simp [QExpansion.map, map_mul, galAwayEquiv_awayIntToCycAway]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]
    ext 𝔪 <;> simp [QExpansion.map, map_add]

/-- Descent of a full-level `N3`-twisted Galois action to a `K₁(𝔫)`-invariant submodule `L_inv`:
no additional `diag(1, u_σ)` twist is applied, preserving `hgal_smul` and `hgal_qO`. -/
def descendGalL_of_fullLevel_invariants {m N : ℕ} [NeZero m]
    {L_full : Type*} [AddCommGroup L_full] [Module (CycAway m N) L_full]
    (galFull : Gal(CyclotomicField m ℚ/ℚ) → L_full →+ L_full)
    (L_inv : Submodule (CycAway m N) L_full)
    (hstab : ∀ σ, ∀ l ∈ L_inv, galFull σ l ∈ L_inv)
    (σ : Gal(CyclotomicField m ℚ/ℚ)) : L_inv →+ L_inv where
  toFun l := ⟨galFull σ l.1, hstab σ l.1 l.2⟩
  map_zero' := Subtype.ext (map_zero (galFull σ))
  map_add' l₁ l₂ := Subtype.ext (map_add (galFull σ) l₁.1 l₂.1)

theorem descendGalL_smul {m N : ℕ} [NeZero m]
    {L_full : Type*} [AddCommGroup L_full] [Module (CycAway m N) L_full]
    (galFull : Gal(CyclotomicField m ℚ/ℚ) → L_full →+ L_full)
    (hfull_smul : ∀ σ (a : CycAway m N) l, galFull σ (a • l) = galAwayEquiv N σ a • galFull σ l)
    (L_inv : Submodule (CycAway m N) L_full)
    (hstab : ∀ σ, ∀ l ∈ L_inv, galFull σ l ∈ L_inv)
    (σ : Gal(CyclotomicField m ℚ/ℚ)) (a : 𝓞 (CyclotomicField m ℚ)) (l : L_inv) :
    letI : Module (𝓞 (CyclotomicField m ℚ)) L_inv :=
      Module.compHom L_inv (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N))
    descendGalL_of_fullLevel_invariants galFull L_inv hstab σ (a • l) =
      ringOfIntegersAlgEquiv σ a • descendGalL_of_fullLevel_invariants galFull L_inv hstab σ l := by
  apply Subtype.ext
  change galFull σ (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a • l.1) =
    algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (ringOfIntegersAlgEquiv σ a) • galFull σ l.1
  rw [hfull_smul]
  simp [galAwayEquiv]

end K1InvariantsPureGalL

end Lib.HilbertModularForms.Silliman.Rationality
