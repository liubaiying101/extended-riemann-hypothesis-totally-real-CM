module

public import Lib.HilbertModularForms.Analytic.Forms
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicDiamondSlashK1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Nebentypus of the `c = 1` component under `Γ₀(N)`

Let `f ∈ M_k(𝔫, χ)` (`ModularFormsChar`), `P.t 1 = 1`, `N ∈ 𝔡_F 𝔫`, `γ ∈ Γ₀(N) ≤ SL₂(ℤ)` and
`α > 0` an integer with `α γ₁₁ ≡ 1 (mod N)`. Then
`slash k γ (component P 1 f) = χ([(α)⁻¹]) • component P 1 f`.

The proof writes `g₁ · [x] = (α⁻¹ γ⁻¹) · g₁ · u` with `x = primeToIdele 𝔫 (α)⁻¹` and
`u = (αx) · g₁⁻¹ γ g₁ ∈ K₁(𝔫)` (`DyadicDiamond.scalar_conj_mem_K1`), and combines the diamond
eigen-equation with `apply_eq_slash_inv_component`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

namespace DyadicDiamond

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  CongruenceSubgroup TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField MatrixGroups

variable {F : Type} [Field F] [NumberField F]

/-- The positive integer `α` as a unit of `F`. -/
def natUnit (α : ℕ) (hα0 : α ≠ 0) : Fˣ := Units.mk0 (α : F) (Nat.cast_ne_zero.mpr hα0)

/-- The principal fractional ideal `(α)⁻¹`, prime to `𝔫` when `α` avoids every prime of `𝔫`. -/
def invNatIdeal (𝔫 : (Ideal (𝓞 F))⁰) (α : ℕ) (hα0 : α ≠ 0)
    (hαv : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (α : 𝓞 F) ∉ v.asIdeal) :
    idealsPrimeTo (narrowRayModulus 𝔫) :=
  ⟨toPrincipalIdeal (𝓞 F) F (natUnit α hα0)⁻¹,
    TauCeti.NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mpr <|
      mem_primeToSubgroup.mpr fun v hv ↦ by
        have h1 : v.valuation F (α : F) = 1 := by
          rw [show (α : F) = algebraMap (𝓞 F) F (α : 𝓞 F) by simp,
            HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
          exact hαv v hv
        simp [natUnit, h1]⟩

lemma coe_invNatIdeal (𝔫 : (Ideal (𝓞 F))⁰) (α : ℕ) (hα0 : α ≠ 0)
    (hαv : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (α : 𝓞 F) ∉ v.asIdeal) :
    ((invNatIdeal 𝔫 α hα0 hαv : idealsPrimeTo (narrowRayModulus 𝔫)) :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) = toPrincipalIdeal (𝓞 F) F (natUnit α hα0)⁻¹ := rfl

lemma scalar_mem_GL2Plus (α : ℕ) (hα0 : α ≠ 0) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) (natUnit (F := F) α hα0) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, isTotallyPositive_iff]
  intro w hw
  have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hα0
  simp [natUnit, sq, hpos]

lemma mapGL_mem_GL2Plus (γ : SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.mapGL F γ : GL (Fin 2) F) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]
  simp

lemma decomp_aux (C E : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (z x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    C * scalarGL x = scalarGL z⁻¹ * E⁻¹ * C * (scalarGL (z * x) * C⁻¹ * E * C) := by
  rw [show scalarGL z⁻¹ * E⁻¹ * C * (scalarGL (z * x) * C⁻¹ * E * C) =
      scalarGL z⁻¹ * (E⁻¹ * C * scalarGL (z * x)) * (C⁻¹ * E * C) by group,
    ← scalarGL_mul_comm (z * x) (E⁻¹ * C),
    show scalarGL z⁻¹ * (scalarGL (z * x) * (E⁻¹ * C)) * (C⁻¹ * E * C) =
      scalarGL z⁻¹ * scalarGL (z * x) * C by group,
    ← map_mul, inv_mul_cancel_left, scalarGL_mul_comm]

variable [NumberField.IsTotallyReal F]

lemma slash_scalar_natUnit (k : ℤ) (α : ℕ) (hα0 : α ≠ 0) (φ : HilbertHalfSpace F → ℂ) :
    slash k (Matrix.GeneralLinearGroup.scalar (Fin 2) (natUnit (F := F) α hα0)) φ = φ := by
  have hnorm : 0 < Algebra.norm ℚ ((natUnit (F := F) α hα0 : Fˣ) : F) := by
    rw [show ((natUnit (F := F) α hα0 : Fˣ) : F) = algebraMap ℚ F (α : ℚ) by simp [natUnit],
      Algebra.norm_algebraMap]
    have : (0 : ℚ) < α := by exact_mod_cast Nat.pos_of_ne_zero hα0
    positivity
  ext z
  simp only [slash, automorphyFactor_scalar, hnorm, ↓reduceIte, one_mul]
  congr 1
  funext w
  change toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) (natUnit α hα0)) • z w = z w
  have hne : realEmb w ((natUnit (F := F) α hα0 : Fˣ) : F) ≠ 0 := by
    simp [natUnit, hα0]
  rw [show toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) (natUnit α hα0)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 _ hne) from
    Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [toGLReal, Matrix.scalar_apply]]
  exact UpperHalfPlane.glScalar_smul _ _

/-- **Nebentypus of the `c = 1` component under `Γ₀(N)`.** -/
theorem slash_component_eq_char (P : PolarizationData F) (hP : P.t 1 = 1) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) {N : ℕ}
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {α : ℕ}
    (hα0 : α ≠ 0) (hα : (N : ℤ) ∣ α * γ 1 1 - 1)
    (hαv : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (α : 𝓞 F) ∉ v.asIdeal) :
    slash k (Matrix.SpecialLinearGroup.mapGL F γ) (component P 1 f) =
      (χ (rayClassMk (narrowRayModulus 𝔫) (invNatIdeal 𝔫 α hα0 hαv)) : ℂ) •
        component P 1 f := by
  set αU : Fˣ := natUnit α hα0 with hαU
  set 𝔞 := invNatIdeal 𝔫 α hα0 hαv with h𝔞
  set x := primeToIdele 𝔫 𝔞 with hxdef
  have hx : toFractionalIdeal x = toPrincipalIdeal (𝓞 F) F αU⁻¹ :=
    toFractionalIdeal_primeToIdele 𝔫 𝔞
  set y : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F αU * x with hydef
  have hy : toFractionalIdeal y = 1 := by
    rw [hydef, map_mul, toFractionalIdeal_unitEmbedding, hx, map_inv, mul_inv_cancel]
  have hyα : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
      (y : 𝔸ᶠ[𝓞 F, F]) v = (algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F)) v := by
    intro v hv
    rw [hydef, Units.val_mul, FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 𝔞 hv,
      mul_one]
    rfl
  have hu := scalar_conj_mem_K1 P hP hN hγ hα hy hyα
  set C := componentRep P 1
  set D : GL (Fin 2) F := Matrix.SpecialLinearGroup.mapGL F γ with hD
  set S : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) αU with hS
  have hSmem : S ∈ GL2Plus F := scalar_mem_GL2Plus α hα0
  have hDmem : D ∈ GL2Plus F := mapGL_mem_GL2Plus γ
  have hγ'' : S⁻¹ * D⁻¹ ∈ GL2Plus F := mul_mem (inv_mem hSmem) (inv_mem hDmem)
  have hSemb : diagEmb S⁻¹ = scalarGL (unitEmbedding (𝓞 F) F αU)⁻¹ :=
    Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hS, diagEmb, scalarGL, Matrix.scalar_apply]
  have hdecomp : C * scalarGL x = diagEmb (S⁻¹ * D⁻¹) * C *
      (scalarGL y * C⁻¹ * diagEmb D * C) := by
    rw [map_mul, hSemb, map_inv, hydef]
    exact decomp_aux C (diagEmb D) (unitEmbedding (𝓞 F) F αU) x
  have key : ∀ z, f z (C * scalarGL x) = slash k (S⁻¹ * D⁻¹)⁻¹ (component P 1 f) z :=
    apply_eq_slash_inv_component P (ModularFormsChar_le k 𝔫 χ hf) hγ'' hu hdecomp
  have hdia : diamond 𝔫 𝔞 f = (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • f := by
    have h := (Submodule.mem_iInf _).mp hf.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
    simpa using h
  have hinv : (S⁻¹ * D⁻¹)⁻¹ = D * S := by group
  have hsl : ∀ φ, slash k S φ = φ := slash_scalar_natUnit k α hα0
  funext z
  have h1 := key z
  rw [hinv, slash_mul k hDmem hSmem, hsl] at h1
  rw [← h1]
  exact congrFun (congrFun hdia z) C

end DyadicDiamond

end Lib.HilbertModularForms.Silliman.Dyadic
