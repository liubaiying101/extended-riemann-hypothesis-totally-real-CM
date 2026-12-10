module

public import Lib.HilbertGalois.Quaternion.QuadTwistedKernelSplit
public import Lib.HilbertGalois.Quaternion.SiegelTrunc
import Lib.HilbertGalois.Quaternion.QuadTwistedEllGlobal
import Lib.HilbertGalois.Quaternion.QuadTwistedEllOrientations
import Lib.HilbertGalois.Quaternion.QuadTwistedEllSupport
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Unconditional twisted elliptic unfolding and truncated convergence (`k ≥ 3`)

Composes `QuadTwistedEllGlobal`, `QuadTwistedEllSupport`, and `QuadTwistedEllOrientations`:

* `integrable_quadTwisted_elliptic`: the elliptic part of the `σ`-twisted Bergman kernel is
  globally integrable on `Γ_c(𝔫₀) \ ℍ^{F₀}` for every component `c`.
* `quadTwisted_elliptic_integral_eq_orbitalSum`: the sum over components of these integrals equals
  `∑' c', quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`.
* `tendsto_truncated_quadTwisted_elliptic`: the truncated twisted elliptic integrals over
  `siegelTruncSet P₀ c T` converge as `T → ∞` to `∑' c', quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
variable [NumberField.IsTotallyReal F]

/-- The twisted elliptic part of the diagonal kernel is globally integrable at every component. -/
theorem integrable_quadTwisted_elliptic
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d)) :
    Integrable (fun z ↦ bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
        (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ))
      (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) :=
  (integral_quadTwisted_elliptic_global F h2 hσ P₀ hk 𝔫 hZ₀ hφ c
    (finite_quadTwisted_elliptic_orbits_support F hσ P₀ 𝔫 hφ c)).1

/-- **Unconditional twisted elliptic unfolding**: summing the global twisted elliptic integrals
over all components `c : NarrowClassGroup F₀` yields `∑' c', quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`. -/
theorem quadTwisted_elliptic_integral_eq_orbitalSum
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) :
    ∑' c : NarrowClassGroup (quadExtField F d),
      ∫ z, bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
          (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
          (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) =
      ∑' c' : Quotient (quadTwistedConjSetoid F d 𝔫), quadTwistedEllOrbitalTerm F d k 𝔫 φ c' :=
  quadTwisted_elliptic_part_eq_orbitalSum F h2 hσ P₀ hk 𝔫 hZ₀ hφ
    (fun c ↦ finite_quadTwisted_elliptic_orbits_support F hσ P₀ 𝔫 hφ c)
    (fun c' hc' ↦ sum_quadTwisted_elliptic_orbits_eq_orbitalTerm F h2 hσ P₀ hk 𝔫 hZ₀ hφ
      (fun c ↦ finite_quadTwisted_elliptic_orbits_support F hσ P₀ 𝔫 hφ c) c' hc')

/-- **Truncated convergence of the twisted elliptic contribution (`k ≥ 3`)**: the integrals over
`siegelTruncSet P₀ c T` converge as `T → ∞` to `∑' c', quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`. -/
theorem tendsto_truncated_quadTwisted_elliptic
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup (quadExtField F d),
        ∫ z in siegelTruncSet P₀ c T,
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
      atTop
      (nhds (∑' c' : Quotient (quadTwistedConjSetoid F d 𝔫),
        quadTwistedEllOrbitalTerm F d k 𝔫 φ c')) := by
  let _ : Fintype (NarrowClassGroup (quadExtField F d)) := Fintype.ofFinite _
  rw [← quadTwisted_elliptic_integral_eq_orbitalSum F h2 hσ P₀ hk 𝔫 hZ₀ hφ, tsum_fintype]
  simp_rw [tsum_fintype]
  let g_c (c : NarrowClassGroup (quadExtField F d)) :
      HilbertHalfSpace (quadExtField F d) → ℂ := fun z ↦
    bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
      (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
      (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
  have hsum_tendsto (s : Finset (NarrowClassGroup (quadExtField F d)))
      (f : NarrowClassGroup (quadExtField F d) → ℝ → ℂ)
      (a : NarrowClassGroup (quadExtField F d) → ℂ)
      (h : ∀ c ∈ s, Tendsto (f c) atTop (nhds (a c))) :
      Tendsto (fun T ↦ ∑ c ∈ s, f c T) atTop (nhds (∑ c ∈ s, a c)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons c s hc ih =>
      simp_rw [Finset.sum_cons]
      exact (h c (Finset.mem_cons_self c s)).add
        (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))
  refine hsum_tendsto Finset.univ
    (fun c T ↦ ∫ z in siegelTruncSet P₀ c T, g_c c z
      ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
    (fun c ↦ ∫ z, g_c c z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
    fun c _ ↦ ?_
  have hg_int : Integrable (g_c c) (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) :=
    integrable_quadTwisted_elliptic F h2 hσ P₀ hk 𝔫 hZ₀ hφ c
  rw [show (fun T : ℝ ↦ ∫ z in siegelTruncSet P₀ c T, g_c c z
        ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) =
      fun T : ℝ ↦ ∫ z, (siegelTruncSet P₀ c T).indicator (g_c c) z
        ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) from
    funext fun T ↦ (integral_indicator (measurableSet_siegelTruncSet P₀ c T)).symm]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g_c c z‖)
    (Eventually.of_forall fun T ↦
      hg_int.aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P₀ c T))
    (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _)
    hg_int.norm (ae_of_all _ fun z ↦ ?_)
  obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P₀ c z
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop T₀).mono fun T hT ↦
    (Set.indicator_of_mem (hT₀ T hT) (g_c c)).symm)

end Lib.HilbertGalois
