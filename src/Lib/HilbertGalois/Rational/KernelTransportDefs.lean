module

public import Lib.HilbertGalois.Rational.BaseChangeCoeffs
public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.KernelLift
public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
public import Lib.HilbertGalois.Rational.OrdinaryGluing
public import Lib.HilbertModularForms.Analytic.Components
public import TauCeti.NumberTheory.ModularForms.Hilbert.CuspUnits
public import TauCeti.NumberTheory.ModularForms.Hilbert.Koecher
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Concrete square-class polarization and adelic lift definitions

Definitions:
`liftNebentypus`, `squareClassIdeal`, `squareClassIdele`, `squareClassPolarization`,
`squareClassMatrix`, `kernelLiftComponents`, and `kernelLiftAdelic`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  Lib.HilbertModularForms TauCeti.GlobalNumberFields TauCeti.HilbertModular
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Lifted nebentypus `χ' = (ψ ∘ (G_{𝔫 d}^+ → G_𝔫^+)) ∘ N : G_{𝔫 d 𝓞_{K_d}}^+ →* ℂˣ`. -/
def liftNebentypus (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    NarrowRayClassGroup (liftLevel d (dLevel d 𝔫)) →* ℂˣ :=
  liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ)

/-- Nonzero integral ideal `𝔟_c` coprime to `𝔫'` with `(mk0 𝔟_c)⁻¹ ^ 2 = c` (`𝔟_1 = 1`). -/
def squareClassIdeal (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) : (Ideal (𝓞 (realQuadField d)))⁰ :=
  if c = 1 then 1
  else (NarrowClassGroup.exists_mk0_eq_and_isCoprime (hsurj c).choose 𝔫').choose

/-- `squareClassIdeal` is coprime to `𝔫'`, hence lies in `integralIdealsPrimeTo`. -/
theorem squareClassIdeal_mem_primeTo (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) :
    (squareClassIdeal d 𝔫' hsurj c).1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫') := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
    narrowRayModulus_finitePart]
  refine ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (squareClassIdeal d 𝔫' hsurj c).2, ?_⟩
  unfold squareClassIdeal
  split_ifs with hc
  · simp [Ideal.one_eq_top]
  · exact Ideal.isCoprime_iff_sup_eq.mp
      (NarrowClassGroup.exists_mk0_eq_and_isCoprime (hsurj c).choose 𝔫').choose_spec.2

/-- Finite idele `x_c` representing `𝔟_c`, equal to `1` at all places dividing `𝔫'` (`x_1 = 1`). -/
def squareClassIdele (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) : 𝔸ᶠ[𝓞 (realQuadField d), realQuadField d]ˣ :=
  if c = 1 then 1
  else primeToIdele 𝔫'
    (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom (realQuadField d)
      (narrowRayModulus 𝔫').support
      ⟨(squareClassIdeal d 𝔫' hsurj c).1, squareClassIdeal_mem_primeTo d 𝔫' hsurj c⟩)

/-- `toFractionalIdeal (squareClassIdele c) = FractionalIdeal.mk0 K_d (squareClassIdeal c)`. -/
theorem toFractionalIdeal_squareClassIdele (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) :
    toFractionalIdeal (squareClassIdele d 𝔫' hsurj c) =
      FractionalIdeal.mk0 (realQuadField d) (squareClassIdeal d 𝔫' hsurj c) := by
  unfold squareClassIdele
  split_ifs with hc
  · apply Units.ext; simp [squareClassIdeal, hc]
  · rw [toFractionalIdeal_primeToIdele]
    apply Units.ext
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]

/-- Square-class polarization data `P'` on `K_d`: `t c = 𝔟_c⁻²` (`t 1 = 1`) and
`ϖ c = ϖ_1 · x_c²`. -/
def squareClassPolarization (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c) :
    PolarizationData (realQuadField d) where
  t c := (FractionalIdeal.mk0 (realQuadField d) (squareClassIdeal d 𝔫' hsurj c))⁻¹ ^ 2
  mk_t c := by
    rw [map_pow, map_inv, NarrowClassGroup.mk_mk0]
    unfold squareClassIdeal
    split_ifs with hc
    · simp [hc]
    · rw [(NarrowClassGroup.exists_mk0_eq_and_isCoprime (hsurj c).choose 𝔫').choose_spec.1]
      exact (hsurj c).choose_spec
  ϖ c := idealIdele (polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ)) *
    (squareClassIdele d 𝔫' hsurj c) ^ 2
  toFractionalIdeal_ϖ c := by
    rw [map_mul, map_pow, toFractionalIdeal_idealIdele, toFractionalIdeal_squareClassIdele]
    apply Units.ext
    simp [coe_polarizationCoordinateIdeal, mul_comm]

/-- Strong-approximation matrix `γ_c ∈ SL₂(K_d)` (`γ_1 = 1`) with
`g_c = diagEmb γ_c * g_1 * scalarGL x_c * u_c` for some `u_c ∈ principalLevel 𝔫'`. -/
def squareClassMatrix (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) : GL (Fin 2) (realQuadField d) :=
  if c = 1 then 1
  else Classical.epsilon fun γ : GL (Fin 2) (realQuadField d) ↦
    γ.det = 1 ∧ ∃ u ∈ principalLevel (realQuadField d) (Fin 2) 𝔫'.1,
      componentRep (squareClassPolarization d 𝔫' hsurj) c =
        diagEmb γ * componentRep (squareClassPolarization d 𝔫' hsurj) 1 *
          scalarGL (squareClassIdele d 𝔫' hsurj c) * u

/-- Classical components `f_c = χ'([𝔟_c]) • (I(g) ∣_k γ_c⁻¹)` on all narrow ideal classes `c`. -/
def kernelLiftComponents (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (g : AdelicFn ℚ) (c : NarrowClassGroup (realQuadField d)) :
    HilbertHalfSpace (realQuadField d) → ℂ :=
  let 𝔫' := liftLevel d (dLevel d 𝔫)
  charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d 𝔫' hsurj c).1 •
    slash (k : ℤ) (squareClassMatrix d 𝔫' hsurj c)⁻¹ (kernelLiftFun d k 𝔫 ψ g)

/-- Adelic Saito–Shintani lift `F : AdelicFn (realQuadField d)` reconstructed from
`kernelLiftComponents`. -/
def kernelLiftAdelic (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (g : AdelicFn ℚ) : AdelicFn (realQuadField d) :=
  let 𝔫' := liftLevel d (dLevel d 𝔫)
  ofComponents (squareClassPolarization d 𝔫' hsurj) (k : ℤ) 𝔫'
    (kernelLiftComponents d k 𝔫 ψ hsurj g)

end Lib.HilbertGalois.Rational
