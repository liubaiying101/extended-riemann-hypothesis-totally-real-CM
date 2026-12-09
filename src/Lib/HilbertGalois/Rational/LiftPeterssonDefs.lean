module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
public import Lib.HilbertGalois.Rational.KernelFourierDefs
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.Lemma

/-!
# Concrete Petersson-pairing and Saito–Shintani lift definitions

Definitions:
`ratPolarization`, `ratClassical`, `gamma0FundDom`, `verticalStrip`, `gammaInftyPSL`,
`peterssonGamma0`, `kernelLiftFun`, and `kernelLiftConst`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.Rational

private lemma rat_narrowClass_eq_one (c : NarrowClassGroup ℚ) : c = 1 := by
  have hclass : Subsingleton (ClassGroup (𝓞 ℚ)) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    have hcard : Fintype.card (ClassGroup (𝓞 ℚ)) = 1 := Rat.classNumber_eq
    omega
  have hker : c ∈ MonoidHom.ker (NarrowClassGroup.toClassGroup (K := ℚ)) := by
    rw [MonoidHom.mem_ker]; exact Subsingleton.elim _ _
  rw [NarrowClassGroup.toClassGroup_ker] at hker
  obtain ⟨x, rfl⟩ := hker
  have hpos : ∀ q : ℚ, 0 < q → NumberField.IsTotallyPositive q := fun q hq ↦
    NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
      have hw : realEmb w = algebraMap ℚ ℝ := RingHom.ext fun r ↦ by simp
      simpa [hw] using hq
  rcases lt_trichotomy (x : ℚ) 0 with hneg | h0 | hx
  · rw [← NarrowClassGroup.mkPrincipal_neg]
    exact NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
      (hpos _ (by simpa using neg_pos.mpr hneg))
  · exact absurd h0 x.ne_zero
  · exact NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive (hpos _ hx)

private lemma rat_dual_one_eq_one :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
  ext x; rw [FractionalIdeal.mem_dual one_ne_zero, FractionalIdeal.mem_one_iff]
  constructor
  · intro h
    have h1 := h 1 ((FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨1, map_one _⟩)
    simp only [Algebra.traceForm_apply, mul_one, Algebra.trace_self, LinearMap.id_apply,
      RingHom.mem_range, eq_intCast] at h1
    obtain ⟨z, rfl⟩ := h1; exact ⟨(z : 𝓞 ℚ), by simp⟩
  · rintro ⟨a, rfl⟩ b hb
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp hb
    simp only [Algebra.traceForm_apply, Algebra.trace_self, LinearMap.id_apply,
      RingHom.mem_range, eq_intCast]
    exact ⟨Rat.ringOfIntegersEquiv (a * c), by rw [Rat.ringOfIntegersEquiv_apply_coe, map_mul, hc]⟩

/-- Canonical polarization data over `ℚ` with `t _ = 1` and `ϖ _ = 1`. -/
def ratPolarization : PolarizationData ℚ where
  t _ := 1
  mk_t c := by rw [map_one, rat_narrowClass_eq_one c]
  ϖ _ := 1
  toFractionalIdeal_ϖ _ := Units.ext <| by
    simp [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, rat_dual_one_eq_one]

/-- Classical upper-half-plane restriction `τ ↦ g (fun _ ↦ τ) 1` of an adelic form over `ℚ`. -/
def ratClassical (g : AdelicFn ℚ) (τ : UpperHalfPlane) : ℂ :=
  g (fun _ ↦ τ) 1

/-- Coset-tiled fundamental domain `D_N = ⋃_{q ∈ SL₂(ℤ)/Γ₀(N)·{±I}} q.out⁻¹ • 𝒟ᵒ` for `PΓ₀(N)`. -/
def gamma0FundDom (N : ℕ) : Set UpperHalfPlane :=
  ⋃ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter,
    ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set UpperHalfPlane)

/-- Standard vertical strip `{τ ∈ ℍ | 0 ≤ Re τ < 1}`, fundamental domain for `PΓ_∞`. -/
def verticalStrip : Set UpperHalfPlane :=
  { τ : UpperHalfPlane | 0 ≤ τ.re ∧ τ.re < 1 }

/-- Translation subgroup `PΓ_∞ = ⟨⟦T⟧⟩ ≤ PSL(2, ℤ)`. -/
def gammaInftyPSL : Subgroup PSL(2, ℤ) :=
  (Subgroup.zpowers ModularGroup.T).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

/-- Weight-`k` level-`N` Petersson pairing over `gamma0FundDom N` (`conj(f) · g · (Im τ)^k`). -/
def peterssonGamma0 (k N : ℕ) (f g : UpperHalfPlane → ℂ) : ℂ :=
  UpperHalfPlane.peterssonInner (k : ℤ) (gamma0FundDom N) f g

/-- Saito–Shintani theta-kernel lift `I(g)(z) := ⟨Ω^c(z; ·), g_cl⟩_{Γ₀(N)}` on `ℍ²`. -/
def kernelLiftFun (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (g : AdelicFn ℚ)
    (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  peterssonGamma0 k (Ideal.absNorm 𝔫.1) (kernelOmegaConj d k 𝔫 ψ z) (ratClassical g)

/-- Global nonzero lift constant `C₁ = C₀ · ((k - 2)! / (4π)^{k - 1})`. -/
def kernelLiftConst (d k : ℕ) [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) : ℂ :=
  kernelFourierConst d k 𝔫 ψ *
    ((Nat.factorial (k - 2) : ℂ) / ((4 * Real.pi : ℝ) : ℂ) ^ (k - 1))

end Lib.HilbertGalois.Rational
