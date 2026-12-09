module

public import Lib.HilbertGalois.Quaternion.GL2EllipticArch
public import Lib.HilbertGalois.Quaternion.QuadPairCollapse1D
public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
import Lib.HilbertGalois.Quaternion.QuadPairElliptic
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The archimedean twisted elliptic orbital integral on `ℍ^{F₀}` (`k ≥ 3`)

`quadTwistedArch k γ z = K_k(σ z, γ z) · conj j_k(γ, z) · (Im z)^k` is the archimedean factor of
the twisted diagonal summand. Pairing the real places of `F₀ = F(√d)` above each real place of `F`
(`quadPairMeasurableEquiv`), the integrand becomes a product over the real places `τ` of `F` of
twisted pair integrands on `ℍ × ℍ`, and

`∫_{ℍ^{F₀}} quadTwistedArch k γ = ∏_τ ellOrbital1D k (± θ_τ)`,

where the sign and angle are those of the twisted norm `σ(γ) γ` at the chosen place of `F₀`
above `τ` (`integral_quadTwistedArch`). Unconditional for every `k ≥ 3`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
open scoped ComplexConjugate Matrix NumberField

namespace Lib.HilbertGalois

/-- Single-place factor `c · K(v, g u) · conj J(g, u) · (Im u)^k` of the twisted integrand. -/
def quadArchFactor1D (k : ℕ) (g : GL (Fin 2) ℝ) (u v : UpperHalfPlane) : ℂ :=
  ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) * bergmanFactor1D k v (g • u) *
    conj ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g u) ^ (-(k : ℤ))) *
    ((u.im : ℝ) ^ k : ℂ)

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

/-- Archimedean factor `K_k(σ z, γ z) · conj j_k(γ, z) · (Im z)^k` of the twisted summand. -/
def quadTwistedArch (k : ℕ) (γ : GL (Fin 2) (quadExtField F d))
    (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
  bergmanKernel (quadExtField F d) k (quadSigmaHalfSpace F d z) (γ • z) *
    conj (automorphyFactor (k : ℤ) γ z) * ((prodIm z) ^ k : ℂ)

/-- Factorisation of the twisted archimedean integrand over the real places of `F₀`. -/
theorem quadTwistedArch_eq_prod {k : ℕ} {γ : GL (Fin 2) (quadExtField F d)}
    (hγ : γ ∈ GL2Plus (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedArch F k γ z = ∏ w : InfinitePlace (quadExtField F d),
      quadArchFactor1D k (toGLReal w γ) (z w) (z (quadSigmaInfPlace F d w)) := by
  have hdet_pos : ∀ w, 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ
  have hdet_eq : ∀ w : InfinitePlace (quadExtField F d),
      ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : quadExtField F d) := fun w ↦ by
    simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : quadExtField F d) : ℝ) := by
    rw [← prod_realEmb_eq_norm]
    exact Finset.prod_pos fun w _ ↦ hdet_eq w ▸ hdet_pos w
  have hdet_prod : detNormFactor (k : ℤ) γ = ∏ w : InfinitePlace (quadExtField F d),
      ((((toGLReal w γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [detNormFactor, Int.cast_natCast, abs_of_pos hnorm_pos, ← prod_realEmb_eq_norm]
    simp_rw [← hdet_eq]
    rw [prod_rpow_eq _ _ (fun w _ ↦ (hdet_pos w).le) _, Complex.ofReal_prod]
  simp only [quadTwistedArch, bergmanKernel, automorphyFactor, prodIm, hdet_prod,
    HilbertModularForms.smul_apply, quadSigmaHalfSpace, map_mul, map_prod, Complex.ofReal_prod,
    Finset.prod_mul_distrib, Finset.prod_pow, quadArchFactor1D]
  rw [show ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) ^
      Fintype.card (InfinitePlace (quadExtField F d)) =
      ∏ _w : InfinitePlace (quadExtField F d), ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) by
    rw [Finset.prod_const, Finset.card_univ]; congr 1; push_cast; rfl]

variable [NumberField.IsTotallyReal F]

/-- In the paired coordinates, the twisted archimedean integrand is a product over the real places
of `F` of twisted pair integrands. -/
theorem quadTwistedArch_pairCoord (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) {k : ℕ}
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : γ ∈ GL2Plus (quadExtField F d))
    (x : InfinitePlace F → UpperHalfPlane × UpperHalfPlane) :
    quadTwistedArch F k γ (quadPairMeasurableEquiv F h2 hσ x) =
      ∏ τ : InfinitePlace F, ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) ^ 2 *
        bergmanPairDiag1D k
          (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) γ)
          (toGLReal (quadPlaceSection F d τ) γ) (x τ).1 (x τ).2 := by
  rw [quadTwistedArch_eq_prod F hγ, ← (quadPlacePairEquiv F h2 hσ).prod_comp,
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [quadPlacePairEquiv_inl, quadPlacePairEquiv_inr, quadSigmaInfPlace_involutive F hσ,
    quadPairMeasurableEquiv_section, quadPairMeasurableEquiv_sigma_section]
  simp only [quadArchFactor1D, bergmanPairDiag1D]
  ring

/-- **Archimedean twisted elliptic orbital integral**, unconditional for every `k ≥ 3`. -/
theorem integral_quadTwistedArch (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) {k : ℕ} (hk : 3 ≤ k)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : γ ∈ GL2Plus (quadExtField F d))
    (hN : IsTotallyImaginaryElliptic (quadSigmaGL2 F d γ * γ)) :
    Integrable (quadTwistedArch F k γ) volume ∧
      ∫ z : HilbertHalfSpace (quadExtField F d), quadTwistedArch F k γ z =
        ∏ τ : InfinitePlace F, ellOrbital1D k
          (ellOrientSign (quadSigmaGL2 F d γ * γ) (quadPlaceSection F d τ) *
            ellAngle (quadSigmaGL2 F d γ * γ) (quadPlaceSection F d τ)) := by
  have hmp := measurePreserving_quadPairMeasurableEquiv F h2 hσ
  let P : InfinitePlace F → UpperHalfPlane × UpperHalfPlane → ℂ := fun τ q ↦
    ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) ^ 2 *
      bergmanPairDiag1D k (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) γ)
        (toGLReal (quadPlaceSection F d τ) γ) q.1 q.2
  have hP : ∀ τ : InfinitePlace F, Integrable (P τ) volume ∧
      ∫ q : UpperHalfPlane × UpperHalfPlane, P τ q =
        ellOrbital1D k (ellOrientSign (quadSigmaGL2 F d γ * γ) (quadPlaceSection F d τ) *
          ellAngle (quadSigmaGL2 F d γ * γ) (quadPlaceSection F d τ)) := by
    intro τ
    obtain ⟨hi, hv⟩ := bergmanPairDiag1D_elliptic hk hN (quadPlaceSection F d τ)
      (toGLReal_det_pos hγ (quadSigmaInfPlace F d (quadPlaceSection F d τ)))
      (toGLReal_det_pos hγ (quadPlaceSection F d τ))
      (by rw [toGLReal_quadSigmaInfPlace F, ← map_mul])
    refine ⟨hi.const_mul _, ?_⟩
    change ∫ q : UpperHalfPlane × UpperHalfPlane,
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) ^ 2 *
        bergmanPairDiag1D k (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) γ)
          (toGLReal (quadPlaceSection F d τ) γ) q.1 q.2 ∂(volume.prod volume) = _
    rw [integral_const_mul]
    exact hv
  have hfun : (fun x : InfinitePlace F → UpperHalfPlane × UpperHalfPlane ↦
      quadTwistedArch F k γ (quadPairMeasurableEquiv F h2 hσ x)) =
      fun x ↦ ∏ τ : InfinitePlace F, P τ (x τ) :=
    funext fun x ↦ quadTwistedArch_pairCoord F h2 hσ hγ x
  have hprod_int : Integrable (fun x : InfinitePlace F → UpperHalfPlane × UpperHalfPlane ↦
      ∏ τ : InfinitePlace F, P τ (x τ)) volume :=
    Integrable.fintype_prod fun τ ↦ (hP τ).1
  constructor
  · have hcomp : Integrable (quadTwistedArch F k γ ∘ quadPairMeasurableEquiv F h2 hσ) volume := by
      change Integrable (fun x : InfinitePlace F → UpperHalfPlane × UpperHalfPlane ↦
        quadTwistedArch F k γ (quadPairMeasurableEquiv F h2 hσ x)) volume
      rw [hfun]; exact hprod_int
    exact (hmp.integrable_comp_emb (quadPairMeasurableEquiv F h2 hσ).measurableEmbedding).mp hcomp
  · rw [← hmp.integral_comp' (quadTwistedArch F k γ), hfun,
      integral_fintype_prod_volume_eq_prod (f := P)]
    exact Finset.prod_congr rfl fun τ _ ↦ (hP τ).2

end Lib.HilbertGalois
