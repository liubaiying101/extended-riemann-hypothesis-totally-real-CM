module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.BergmanTwistedSpectral
public import Lib.HilbertGalois.Quaternion.QuadTwistedAction
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.GL2CharProjTwist

/-!
# Spectral side of the `σ`-twisted Bergman trace formula on `F₀ = F(√d)`

`quad_twisted_trace_eq_integral`: the twisted trace `Tr(σ ∘ T_{φ₀} | S_k(𝔫₀, χ₀))` — the left-hand
side of `gl2_twisted_bergman_trace_eq_ellipticSum` — equals the sum over narrow classes `c` of
`F₀` of the integrals over `PΓ_c \ ℍ^{F₀}` of the twisted diagonal Bergman kernel
`bergmanTwistedDiag` of `e_{χ₀} ⋆ φ₀`, for `τ = quadSigmaHalfSpace F d` and
`θ = quadSigmaGL2Adele F d`.

The central-unit parity hypothesis `hZ₀` is stated on `F₀`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Spectral side of the twisted Bergman trace formula on `F₀ = quadExtField F d`.** -/
theorem quad_twisted_trace_eq_integral {d k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    (P₀ : PolarizationData (quadExtField F d))
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀) :
    LinearMap.trace ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ))
      (((quadSigmaAction F d).restrict
        (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)) *
       ((gl2ConvLin (K1 (quadExtLevel F d 𝔫)) hφ₀).restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ₀ hf))) =
    ∑' c : NarrowClassGroup (quadExtField F d), ∫ z,
      bergmanTwistedDiag P₀ k (quadExtLevel F d 𝔫)
          (gl2Conv (K1 (quadExtLevel F d 𝔫))
            (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀)
          (quadSigmaHalfSpace F d) (quadSigmaGL2Adele F d) c z * ((prodIm z) ^ k : ℂ)
        ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) := by
  have hconv : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) (gl2Conv (K1 (quadExtLevel F d 𝔫))
      (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀) :=
    isGL2TestFn_gl2Conv
      (isGL2TestFn_charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) hφ₀
  rw [trace_twist_cuspFormsChar_eq_trace_cuspForms_charProj (quadExtChar F d 𝔫 χ) rep₀ hrep₀ hφ₀
    hconv (quadSigmaAction F d)
    (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)]
  exact trace_twist_comp_gl2ConvLin P₀ hk3 (quadExtLevel F d 𝔫) hZ₀ hconv
    (quadSigmaHalfSpace F d) (quadSigmaGL2Adele F d) (quadSigmaAction F d) (fun _ _ _ ↦ rfl) _

end Lib.HilbertGalois
