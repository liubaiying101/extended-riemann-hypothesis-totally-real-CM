module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNExactCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Exact `K₁` Orbit Input for `MuNExactCoverGlobal.OrbitExactK1Data`

Constructs `MuNExactCoverGlobal.OrbitExactK1Data` from `RMOrbitQExpDescent.exactK1IntermediateField`,
`exactK1Action`, and `isAlgClosedIn_exactK1` via `q`-expansion descent (eliminating spurious
constant-field extensions `ζ_{p^e}` when `p ∣ 𝔫`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section OrbitExactK1

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Minimal `q`-expansion descent input wrapping `RMOrbitQExpDescent.exactK1IntermediateField`
and `exactK1Action` into `OrbitExactK1Data` for a single orbit `c₀` (eliminating `ζ_{p^e}`). -/
structure OrbitExactK1Input {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {P : PolarizationData F} (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) : Type 2 where
  K_big : Type
  [instFieldKBig : Field K_big]
  ιK₀ :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    SchemeFixedField (orbitBaseAct M 𝔫 c₀) →+* K_big
  M_frac : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  qL :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    (orbitGaloisFieldData M 𝔫 c₀).L →+* FractionRing (FormalQSeries F M_frac K_big)
  K_full :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    IntermediateField (SchemeFixedField (orbitBaseAct M 𝔫 c₀)) (orbitGaloisFieldData M 𝔫 c₀).L
  ρ_full :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    diamondStab 𝔫 →* (K_full ≃ₐ[SchemeFixedField (orbitBaseAct M 𝔫 c₀)] K_full)
  hρ_q :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    ∀ g (y : K_full),
      qL (y : (orbitGaloisFieldData M 𝔫 c₀).L) ∈
        Set.range (mapFracFormalQSeries M_frac ιK₀.injective) →
      qL ((ρ_full g y : K_full) : (orbitGaloisFieldData M 𝔫 c₀).L) ∈
        Set.range (mapFracFormalQSeries M_frac ιK₀.injective)
  hjK₀ :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    ∀ c : SchemeFixedField (orbitBaseAct M 𝔫 c₀),
      qL (algebraMap (SchemeFixedField (orbitBaseAct M 𝔫 c₀))
          (orbitGaloisFieldData M 𝔫 c₀).L c) =
        algebraMap (FormalQSeries F M_frac K_big) _ (FormalQSeries.constHom (ιK₀ c))

attribute [instance] OrbitExactK1Input.instFieldKBig

namespace OrbitExactK1Input

lemma hKinv {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {P : PolarizationData F} {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} (I : OrbitExactK1Input M 𝔫 c₀) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    ∀ x : SchemeFixedField (orbitBaseAct M 𝔫 c₀),
      I.qL (algebraMap _ (orbitGaloisFieldData M 𝔫 c₀).L x) ∈
        Set.range (mapFracFormalQSeries I.M_frac I.ιK₀.injective) := fun x ↦ by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : IsDomain (FormalQSeries F I.M_frac (SchemeFixedField (orbitBaseAct M 𝔫 c₀))) :=
    isDomain_formalQSeries
  exact ⟨algebraMap (FormalQSeries F I.M_frac (SchemeFixedField (orbitBaseAct M 𝔫 c₀))) _
      (FormalQSeries.constHom x),
    (mapFracFormalQSeries_constHom I.M_frac I.ιK₀.injective x).trans (I.hjK₀ x).symm⟩

/-- Constructs `OrbitExactK1Data` via `exactK1IntermediateField` and `exactK1Action`. -/
def toOrbitExactK1Data {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {P : PolarizationData F} {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} (I : OrbitExactK1Input M 𝔫 c₀) :
    OrbitExactK1Data M 𝔫 c₀ where
  K₁ :=
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    exactK1IntermediateField I.M_frac I.ιK₀ I.qL I.K_full I.hKinv
  ρK₁ :=
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    exactK1Action I.M_frac I.ιK₀ I.qL I.K_full I.hKinv I.ρ_full I.hρ_q

/-- Algebraic closedness of `K₀` inside `K₁` (no cyclotomic extension `ζ_{p^e}`). -/
theorem isAlgClosed {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {P : PolarizationData F} {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} (I : OrbitExactK1Input M 𝔫 c₀)
    (y : I.toOrbitExactK1Data.K₁) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    IsIntegral (SchemeFixedField (orbitBaseAct M 𝔫 c₀)) y →
      y ∈ Set.range (algebraMap (SchemeFixedField (orbitBaseAct M 𝔫 c₀)) I.toOrbitExactK1Data.K₁) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  isAlgClosedIn_exactK1 I.M_frac I.ιK₀ I.qL I.K_full I.hKinv
    (algebraMap (SchemeFixedField (orbitBaseAct M 𝔫 c₀)) I.toOrbitExactK1Data.K₁)
    (fun c ↦ I.hjK₀ c) y

end OrbitExactK1Input

end OrbitExactK1

end Lib.HilbertModularForms.Silliman.ConstTerm
