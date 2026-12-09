module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.BergmanKernelTranslate
public import Lib.HilbertGalois.Quaternion.BergmanTwistedSpectral
public import Lib.HilbertGalois.Quaternion.QuadTwistedAction
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.QuadCentralUnitParity
import Lib.HilbertGalois.Quaternion.QuadTwistedSpectral
import Mathlib.Tactic.TypeStar

/-!
# Choice-free twisted kernel and the spectral side with hypotheses on `F`

* `bergmanTwistedDiag_eq_tsum`: the twisted diagonal kernel of `BergmanTwistedSpectral` equals
  `∑_γ φ(θ(g_c)⁻¹ γ g_c) · K_k(τ z, γ z) · conj j_k(γ, z)`, independently of the decomposition of
  `θ(g_c)` used to define it.
* `quad_twisted_trace_eq_integral_tsum`: the left-hand side of
  `gl2_twisted_bergman_trace_eq_ellipticSum` equals
  `∑_c ∫ (∑_γ (e_{χ₀} ⋆ φ₀)(σ(g_c)⁻¹ γ g_c) · K_k(σ z, γ z) · conj j_k(γ, z)) · (∏ Im z)^k`,
  under the central-unit parity hypothesis `hZ` on `F` (transferred to `F₀` by
  `quadExt_centralUnit_parity`).
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- The twisted diagonal kernel as a sum over `GL₂⁺(F) / Z_{K₁(𝔫)}`. -/
theorem bergmanTwistedDiag_eq_tsum {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (τ : HilbertHalfSpace F → HilbertHalfSpace F)
    (θ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    bergmanTwistedDiag P k 𝔫 φ τ θ c z =
      ∑' γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F),
        bergmanTranslateTerm P k φ (θ (componentRep P c)) c (τ z) z γ.out.1 := by
  obtain ⟨hγ, u, hu, hg⟩ := twistGamma_spec P 𝔫 (θ (componentRep P c))
  exact bergmanPoincareKernel_translate P 𝔫 hZ hφ c _ hγ hu hg (τ z) z

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Spectral side of the twisted Bergman trace formula, choice-free, hypotheses on `F`.** -/
theorem quad_twisted_trace_eq_integral_tsum {d k : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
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
      (∑' γ : GL2Plus (quadExtField F d) ⧸
          (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)),
        bergmanTranslateTerm P₀ k
          (gl2Conv (K1 (quadExtLevel F d 𝔫))
            (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀)
          (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z γ.out.1) *
        ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) := by
  have hZ₀ := fun ε hε ↦ quadExt_centralUnit_parity F (d := d) (k := k) h2 hσ 𝔫 hZ ε hε
  have hconv : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) (gl2Conv (K1 (quadExtLevel F d 𝔫))
      (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀) :=
    isGL2TestFn_gl2Conv
      (isGL2TestFn_charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) hφ₀
  rw [quad_twisted_trace_eq_integral F hd h2 hσ hk3 𝔫 hZ₀ χ rep₀ hrep₀ P₀ hφ₀]
  simp_rw [bergmanTwistedDiag_eq_tsum P₀ (quadExtLevel F d 𝔫) hZ₀ hconv]

end Lib.HilbertGalois
