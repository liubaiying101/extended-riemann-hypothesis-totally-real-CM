module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Carayol's division-algebra PEL datum `(B = D ⊗_F E, *, V = B, ψ)`

Implements Carayol's PEL datum for an indefinite Shimura-curve quaternion algebra `D / F`
(split at `τ₀`, ramified at all `τ ≠ τ₀`) tensored with an auxiliary CM quadratic extension
`E / F` (such as `E_d = F(√-d)` from `ImaginaryQuadSplit`):
* `B = D ⊗_F E` has `dim_ℚ B = 8g` (for `g = [F : ℚ]`),
* the associated PEL abelian variety `A` has **`dim A = 4g`** (NOT `2g`),
* the Hermitian signature is `(1, 1)` at `τ₀` and `(0, 2)` at every `τ ≠ τ₀`,
* the Shimura variety dimension is `∑_τ p_τ q_τ = 1` (a Shimura curve).
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type*} [Field F]

/-- Carayol's central simple algebra `B = D ⊗_F E`, realized as `ℍ[E, D.a, D.b]`. -/
abbrev carayolAlg (D : QuatAlg F) (E : Type*) [Field E] [Algebra F E] : Type _ :=
  D.Over (algebraMap F E)

/-- Canonical second-kind involution on `B = D ⊗_F E` induced by the standard quaternion
involution on `D` and complex conjugation `star` on the CM field `E`. -/
def carayolStar {D : QuatAlg F} {E : Type*} [Field E] [Algebra F E] [StarRing E]
    (x : carayolAlg D E) : carayolAlg D E :=
  ⟨star x.re, -star x.imI, -star x.imJ, -star x.imK⟩

/-- Twisted second-kind involution `x ↦ α⁻¹ x* α` on `B = D ⊗_F E` for a Hermitian unit `α ∈ Bˣ`. -/
def carayolInv {D : QuatAlg F} {E : Type*} [Field E] [Algebra F E] [StarRing E]
    (α : (carayolAlg D E)ˣ) (x : carayolAlg D E) : carayolAlg D E :=
  (α⁻¹ : (carayolAlg D E)ˣ).val * carayolStar x * α.val

/-- Positivity of `carayolInv α` at an infinite place `w` of `E`: for every nonzero `x ∈ B_w`,
the real part of the reduced trace `trd(x · x†)` is strictly positive. -/
def IsPositiveInvAt {D : QuatAlg F} {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [Algebra F E] (α : (carayolAlg D E)ˣ) (w : InfinitePlace E) : Prop :=
  ∀ x : carayolAlg D E, x ≠ 0 →
    0 < (w.embedding (quatTrd (x * carayolInv α x))).re

/-- Carayol's `ℚ`-valued bilinear form `ψ(x, y) = Tr_{E/ℚ}(trd_B(x · γ · y†))` on `V = B`. -/
def carayolForm {D : QuatAlg F} {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [Algebra F E] (α : (carayolAlg D E)ˣ) (γ : carayolAlg D E)
    (x y : carayolAlg D E) : ℚ :=
  Algebra.trace ℚ E (quatTrd (x * γ * carayolInv α y))

/-- Carayol Hermitian signature `(p_τ, q_τ)` at a real place `τ` of `F`: `(1, 1)` at the split
place `τ₀` and `(0, 2)` at every ramified place `τ ≠ τ₀`. -/
def carayolSig (τ₀ τ : InfinitePlace F) [Decidable (τ = τ₀)] : ℕ × ℕ :=
  if τ = τ₀ then (1, 1) else (0, 2)

/-- Dimension `4g = 4 [F : ℚ]` of the universal abelian variety in Carayol's division-algebra
PEL moduli problem (for `B = D ⊗_F E` with `dim_ℚ B = 8g`). -/
def carayolAbelianDim (F : Type*) [Field F] [NumberField F] : ℕ :=
  4 * Module.finrank ℚ F

/-- Complete Carayol PEL datum `(B = D ⊗_F E, †, V = B, ψ)` over a totally real field `F` and a
CM quadratic extension `E / F`. -/
structure CarayolPELDatum (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (E : Type) [Field E] [NumberField E] [IsCMField E]
    [Algebra F E] where
  finrank_eq_two : Module.finrank F E = 2
  star_base : ∀ x : F, star (algebraMap F E x) = algebraMap F E x
  α : (carayolAlg D E)ˣ
  α_herm : carayolStar α.val = α.val
  α_pos : ∀ w : InfinitePlace E, IsPositiveInvAt α w
  γ : (carayolAlg D E)ˣ
  γ_skew : carayolInv α γ.val = -γ.val

section AlgebraicProperties

variable {D : QuatAlg F} {E : Type*} [Field E] [Algebra F E]

lemma carayolStar_involutive [StarRing E] (x : carayolAlg D E) :
    carayolStar (carayolStar x) = x := by
  rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStar]

lemma carayolStar_mul [StarRing E]
    (ha : star (algebraMap F E D.a) = algebraMap F E D.a)
    (hb : star (algebraMap F E D.b) = algebraMap F E D.b)
    (x y : carayolAlg D E) :
    carayolStar (x * y) = carayolStar y * carayolStar x := by
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
  ext <;> simp [carayolStar, ha, hb] <;> ring

lemma carayolStar_inv [StarRing E]
    (ha : star (algebraMap F E D.a) = algebraMap F E D.a)
    (hb : star (algebraMap F E D.b) = algebraMap F E D.b)
    {α : (carayolAlg D E)ˣ} (hα : carayolStar α.val = α.val) :
    carayolStar (α⁻¹ : (carayolAlg D E)ˣ).val = (α⁻¹ : (carayolAlg D E)ˣ).val := by
  have h1 : carayolStar (1 : carayolAlg D E) = 1 := by ext <;> simp [carayolStar]
  have hmul : α.val * carayolStar (α⁻¹ : (carayolAlg D E)ˣ).val = 1 := by
    rw [← hα, ← carayolStar_mul ha hb, ← Units.val_mul, inv_mul_cancel, Units.val_one, h1]
  rw [← one_mul (carayolStar _), ← Units.val_one, ← inv_mul_cancel α, Units.val_mul,
    mul_assoc, hmul, mul_one]

lemma carayolInv_involutive [StarRing E]
    (ha : star (algebraMap F E D.a) = algebraMap F E D.a)
    (hb : star (algebraMap F E D.b) = algebraMap F E D.b)
    {α : (carayolAlg D E)ˣ} (hα : carayolStar α.val = α.val) (x : carayolAlg D E) :
    carayolInv α (carayolInv α x) = x := by
  rw [carayolInv, carayolInv, carayolStar_mul ha hb, carayolStar_mul ha hb, hα,
    carayolStar_involutive, carayolStar_inv ha hb hα]
  have hL : (α⁻¹ : (carayolAlg D E)ˣ).val * α.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [mul_assoc]
  rw [hL, mul_one, ← mul_assoc, hL, one_mul]

lemma carayolInv_mul [StarRing E]
    (ha : star (algebraMap F E D.a) = algebraMap F E D.a)
    (hb : star (algebraMap F E D.b) = algebraMap F E D.b)
    (α : (carayolAlg D E)ˣ) (x y : carayolAlg D E) :
    carayolInv α (x * y) = carayolInv α y * carayolInv α x := by
  have hR : α.val * (α⁻¹ : (carayolAlg D E)ˣ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [carayolInv, carayolStar_mul ha hb, mul_assoc]
  rw [← mul_assoc α.val (α⁻¹ : (carayolAlg D E)ˣ).val, hR, one_mul]

lemma quatTrd_mul_comm (x y : carayolAlg D E) :
    quatTrd (x * y) = quatTrd (y * x) := by
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
  simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; simp; ring

lemma quatTrd_carayolInv [StarRing E] (α : (carayolAlg D E)ˣ) (x : carayolAlg D E) :
    quatTrd (carayolInv α x) = star (quatTrd x) := by
  rw [carayolInv, quatTrd_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul]
  simp [quatTrd, carayolStar]

theorem carayolForm_alternating [NumberField E] [IsCMField E]
    (ha : star (algebraMap F E D.a) = algebraMap F E D.a)
    (hb : star (algebraMap F E D.b) = algebraMap F E D.b)
    {α : (carayolAlg D E)ˣ} (hα : carayolStar α.val = α.val)
    {γ : carayolAlg D E} (hγ : carayolInv α γ = -γ) (x : carayolAlg D E) :
    carayolForm α γ x x = 0 := by
  have hinv_neg : ∀ z : carayolAlg D E, carayolInv α (-z) = -carayolInv α z := fun z ↦ by
    have hsn : carayolStar (-z) = -carayolStar z := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStar]
    simp [carayolInv, hsn]
  have hz : carayolInv α (x * γ * carayolInv α x) = -(x * γ * carayolInv α x) := by
    rw [carayolInv_mul ha hb, carayolInv_mul ha hb, carayolInv_involutive ha hb hα, hγ, neg_mul,
      mul_neg, mul_assoc]
  have ht : star (quatTrd (x * γ * carayolInv α x)) = -quatTrd (x * γ * carayolInv α x) := by
    rw [← quatTrd_carayolInv α, hz, map_neg]
  have htr : Algebra.trace ℚ E (star (quatTrd (x * γ * carayolInv α x))) =
      Algebra.trace ℚ E (quatTrd (x * γ * carayolInv α x)) :=
    Algebra.trace_eq_of_algEquiv ((NumberField.IsCMField.complexConj E).restrictScalars ℚ) _
  rw [ht, map_neg] at htr
  change Algebra.trace ℚ E (quatTrd (x * γ * carayolInv α x)) = 0
  linarith

theorem carayolForm_adjoint [NumberField E] [IsCMField E]
    (ha : star (algebraMap F E D.a) = algebraMap F E D.a)
    (hb : star (algebraMap F E D.b) = algebraMap F E D.b)
    {α : (carayolAlg D E)ˣ} (hα : carayolStar α.val = α.val)
    (γ b x y : carayolAlg D E) :
    carayolForm α γ (b * x) y = carayolForm α γ x (carayolInv α b * y) := by
  simp only [carayolForm]
  rw [carayolInv_mul ha hb, carayolInv_involutive ha hb hα, ← mul_assoc, quatTrd_mul_comm _ b,
    mul_assoc, mul_assoc, mul_assoc]

end AlgebraicProperties

section Dimensions

variable [NumberField F]

theorem carayolAlg_finrank_over_E (D : QuatAlg F) (E : Type*) [Field E] [Algebra F E] :
    Module.finrank E (carayolAlg D E) = 4 := by
  let _ := ‹NumberField F›
  exact QuaternionAlgebra.finrank_eq_four _ _ _

theorem carayolAlg_finrank_rat (D : QuatAlg F) (E : Type*) [Field E] [NumberField E] [Algebra F E]
    (hE : Module.finrank F E = 2) :
    Module.finrank ℚ (carayolAlg D E) = 8 * Module.finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E (carayolAlg D E), carayolAlg_finrank_over_E,
    ← Module.finrank_mul_finrank ℚ F E, hE]
  ring

theorem carayolAbelianDim_eq_half_alg_dim (D : QuatAlg F) (E : Type*) [Field E] [NumberField E]
    [Algebra F E] (hE : Module.finrank F E = 2) :
    Module.finrank ℚ (carayolAlg D E) = 2 * carayolAbelianDim F := by
  rw [carayolAlg_finrank_rat D E hE, carayolAbelianDim]
  ring

open scoped Classical in
theorem carayolShimuraDim_eq_one (τ₀ : InfinitePlace F) :
    ∑ τ : InfinitePlace F, (carayolSig τ₀ τ).1 * (carayolSig τ₀ τ).2 = 1 := by
  rw [Finset.sum_eq_single τ₀]
  · simp [carayolSig]
  · intro τ _ hτ; simp [carayolSig, hτ]
  · intro h; exact absurd (Finset.mem_univ τ₀) h

open scoped Classical in
theorem carayolAbelianDim_eq_sum_sig [NumberField.IsTotallyReal F] (τ₀ : InfinitePlace F) :
    ∑ τ : InfinitePlace F, 2 * ((carayolSig τ₀ τ).1 + (carayolSig τ₀ τ).2) =
      carayolAbelianDim F := by
  have hterm : ∀ τ : InfinitePlace F, 2 * ((carayolSig τ₀ τ).1 + (carayolSig τ₀ τ).2) = 4 :=
    fun τ ↦ by by_cases h : τ = τ₀ <;> simp [carayolSig, h]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, carayolAbelianDim]
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
  rw [hcard, mul_comm]

end Dimensions

end Lib.HilbertGalois.Carayol
