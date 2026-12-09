module

public import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedOrbitUnfold
import Lib.HilbertGalois.Quaternion.QuadTwistedStabFinite

/-!
# The twisted elliptic orbit integral

For a twisted elliptic class `y ∈ GL₂⁺(F₀)/Z` with representative `γ`, the integral over
`Γ_c(𝔫₀) \ ℍ^{F₀}` of the twisted diagonal summands over the twisted `Γ_c(𝔫₀)`-orbit of `y` is

`|Stab(y)|⁻¹ · φ(σ(g_c)⁻¹ γ g_c) · ∏_τ ellOrbital1D k (± θ_τ)`

(`integral_quadTwisted_elliptic_orbit`), the product running over the real places `τ` of `F`,
with sign and angle those of the twisted norm `σ(γ) γ` at the chosen place of `F₀` above `τ`.
Unconditional for every `k ≥ 3`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

/-- The twisted summand is the finite-adelic test value times the archimedean factor. -/
theorem quadTwistedTerm_eq_mul_arch (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d))
    (γ : GL (Fin 2) (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedTerm F P₀ k φ c γ z =
      φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) *
        quadTwistedArch F k γ z := by
  simp only [quadTwistedTerm, bergmanTranslateTerm, quadTwistedArch]
  ring

variable [NumberField.IsTotallyReal F]

/-- For a twisted elliptic `γ`, the norm `σ(γ) γ` is totally imaginary elliptic over `F₀`. -/
theorem IsQuadTwistedElliptic.sigma_mul_elliptic
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {γ : GL (Fin 2) (quadExtField F d)} (h : IsQuadTwistedElliptic F d γ) :
    IsTotallyImaginaryElliptic (quadSigmaGL2 F d γ * γ) := by
  obtain ⟨t, D, hd, hell⟩ := h
  have h' : IsQuadTwistedElliptic F d (quadSigmaGL2 F d γ) :=
    ⟨t, D, isQuadTwistedNormData_sigma F hσ hd, hell⟩
  have h'' := IsQuadTwistedElliptic.norm_elliptic F h'
  rwa [quadTwistedNormGL2, quadSigmaGL2_involutive F hσ] at h''

/-- **Twisted elliptic orbit integral**, unconditional for every `k ≥ 3`. -/
theorem integral_quadTwisted_elliptic_orbit
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    (y : QuadTwistedQuot F d 𝔫)
    (hy : IsQuadTwistedElliptic F d (QuadTwistedQuot.out F y).1) :
    Integrable (fun z ↦ ∑' w : MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
        quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F w.1).1 z)
        (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) ∧
      ∫ z, (∑' w : MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
        quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F w.1).1 z)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) =
        (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y) : ℂ)⁻¹ *
          (φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
              diagEmb (QuadTwistedQuot.out F y).1 * componentRep P₀ c) *
            ∏ τ : InfinitePlace F, ellOrbital1D k
              (ellOrientSign (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1 *
                  (QuadTwistedQuot.out F y).1) (quadPlaceSection F d τ) *
                ellAngle (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1 *
                  (QuadTwistedQuot.out F y).1) (quadPlaceSection F d τ))) := by
  have hfin := finite_stabilizer_quadTwistedQuot F hσ P₀ 𝔫 c y hy
  obtain ⟨hI, hV⟩ := integral_quadTwistedArch F h2 hσ hk (QuadTwistedQuot.out F y).2
    (IsQuadTwistedElliptic.sigma_mul_elliptic F hσ hy)
  have hint : Integrable (quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1) volume :=
    (hI.const_mul _).congr (Filter.Eventually.of_forall fun z ↦
      (quadTwistedTerm_eq_mul_arch F P₀ k φ c _ z).symm)
  have hval : ∫ z, quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z =
      φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          diagEmb (QuadTwistedQuot.out F y).1 * componentRep P₀ c) *
        ∏ τ : InfinitePlace F, ellOrbital1D k
          (ellOrientSign (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1 *
              (QuadTwistedQuot.out F y).1) (quadPlaceSection F d τ) *
            ellAngle (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1 *
              (QuadTwistedQuot.out F y).1) (quadPlaceSection F d τ)) := by
    simp_rw [quadTwistedTerm_eq_mul_arch]
    rw [integral_const_mul, hV]
  obtain ⟨h1, h3⟩ := integral_quadTwisted_orbit F hσ P₀ 𝔫 hZ₀ hφ c y hint
  exact ⟨h1, by rw [h3, hval]⟩

end Lib.HilbertGalois
