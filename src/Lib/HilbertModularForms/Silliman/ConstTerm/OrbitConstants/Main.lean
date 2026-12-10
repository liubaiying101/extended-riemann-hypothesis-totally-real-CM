module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AlgReduction
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitSigmaMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.SigmaBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedField
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.ConstEval
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Unconditional `OrbitK1ConstantsPropμ` (`Constants/Main`)

Proves `orbitK1ConstantsPropμ` unconditionally for all primes `p`, totally real number fields `F`,
polarization data `P`, auxiliary levels `m_aux` (`¬ p ∣ m_aux`), global models `M`, ideals `𝔫`, and
narrow classes `c₀`: `M.KGlob` is integrally (algebraically) closed in `OrbitTwistedField M 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section Main

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `M.KGlob` is algebraically closed in the function field of `U'_{c₀, muLine}`. -/
theorem isAlgClosedIn_orbitK1_muLine (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    ∀ y : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      IsAlgebraic M.KGlob y →
      y ∈ Set.range (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  intro y hy
  by_contra hy_not
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)
  have hτ₀ : ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left specCPt =
      genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) := by
    have hcl : closure {((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left specCPt} = Set.univ := by
      have hr : Set.range (fun _ : Unit ↦
          ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left specCPt) =
          {((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left specCPt} := by
        ext x; simp
      rw [← hr]; exact hdense.closure_range
    exact IsGenericPoint.eq hcl (genericPoint_spec _)
  let j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 := (1, 1)
  obtain ⟨K_base, σ, hK_base, hx, hσ_ne⟩ :=
    exists_sigma_fixing_orbit_base_ne M 𝔫 c₀ (muLine P 𝔫) j₀ hτ₀ y hy hy_not
  have hσ_K (k : M.KGlob) : σ.toRingEquiv (orbitKGlobToComplex M k) = orbitKGlobToComplex M k :=
    σ.commutes ⟨orbitKGlobToComplex M k, hK_base k⟩
  obtain ⟨δ, -, hσ_pt⟩ := exists_delta_sigma_point_eq M 𝔫 c₀ j₀ τ₀ σ.toRingEquiv hσ_K hx
  exact hσ_ne (sigma_fix_of_point_eq M 𝔫 c₀ (muLine P 𝔫) y hy hτ₀ σ.toRingEquiv hσ_pt)

/-- Unconditional `OrbitK1ConstantsPropμ M 𝔫 c₀` for all primes `p`, totally real `F`,
polarization data `P`, auxiliary levels `m_aux` (`¬ p ∣ m_aux`), global models `M`, ideals `𝔫`,
and narrow classes `c₀`. -/
theorem orbitK1ConstantsPropμ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    OrbitK1ConstantsPropμ M 𝔫 c₀ :=
  orbitK1ConstantsPropμ_of_algClosed_orbitK1 M 𝔫 c₀ (isAlgClosedIn_orbitK1_muLine M 𝔫 c₀)

end Main

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
