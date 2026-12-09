module

public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedStabFinite

/-!
# Orbit unfolding of the twisted diagonal kernel

* `continuous_quadTwistedTerm`: the twisted summand is continuous in `z`.
* `integral_quadTwisted_orbit`: for a twisted class `y` with finite stabilizer in
  `projGamma P₀ 𝔫₀ c`, the integral over `Γ_c(𝔫₀) \ ℍ^{F₀}` of the sum of the twisted summands
  over the twisted `Γ_c(𝔫₀)`-orbit of `y` is `|Stab(y)|⁻¹ ∫_{ℍ^{F₀}}` of the summand of `y`.
* `finite_stabilizer_quadTwistedQuot`: twisted elliptic classes have finite stabilizer.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

/-- The twisted summand is continuous in `z`. -/
theorem continuous_quadTwistedTerm (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d))
    (γ : GL (Fin 2) (quadExtField F d)) : Continuous (quadTwistedTerm F P₀ k φ c γ) := by
  have hcoe : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ (z τ : ℂ) :=
    fun τ ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply τ)
  have hσz : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      (quadSigmaHalfSpace F d z τ : ℂ) := fun τ ↦ hcoe (quadSigmaInfPlace F d τ)
  have hsmul : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      ((γ • z) τ : ℂ) := fun τ ↦ by
    have : (fun z : HilbertHalfSpace (quadExtField F d) ↦ ((γ • z) τ : ℂ)) =
        fun z ↦ ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) :=
      funext fun z ↦ by rw [HilbertModularForms.smul_apply]
    rw [this]
    exact UpperHalfPlane.continuous_coe.comp
      ((continuous_const_smul _).comp (continuous_apply τ))
  have hbf : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      bergmanFactor1D k (quadSigmaHalfSpace F d z τ) ((γ • z) τ) :=
    fun τ ↦ Continuous.zpow₀
      (((hσz τ).sub (Complex.continuous_conj.comp (hsmul τ))).div_const _) _
      fun z ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero _ _)
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hden : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) :=
    fun τ ↦ Continuous.zpow₀ ((continuous_const.mul (hcoe τ)).add continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have him : Continuous (prodIm (F := quadExtField F d)) := by unfold prodIm; fun_prop
  have hbk : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      bergmanKernel (quadExtField F d) k (quadSigmaHalfSpace F d z) (γ • z) := by
    unfold bergmanKernel
    exact continuous_const.mul (continuous_finsetProd _ fun τ _ ↦ hbf τ)
  have haut : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      automorphyFactor (k : ℤ) γ z := by
    unfold automorphyFactor
    exact continuous_const.mul (continuous_finsetProd _ fun τ _ ↦ hden τ)
  unfold quadTwistedTerm bergmanTranslateTerm
  exact ((continuous_const.mul hbk).mul (Complex.continuous_conj.comp haut)).mul
    ((Complex.continuous_ofReal.comp him).pow k)

/-- **Orbit unfolding of the twisted kernel** for a class with finite stabilizer. -/
theorem integral_quadTwisted_orbit
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    (y : QuadTwistedQuot F d 𝔫)
    [Finite (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y)]
    (hint : Integrable (quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1) volume) :
    Integrable (fun z ↦ ∑' w : MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
        quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F w.1).1 z)
        (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) ∧
      ∫ z, (∑' w : MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
        quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F w.1).1 z)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) =
        (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y) : ℂ)⁻¹ *
          ∫ z, quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z := by
  let f : QuadTwistedQuot F d 𝔫 → HilbertHalfSpace (quadExtField F d) → ℂ :=
    fun y z ↦ quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
  have hf : ∀ y, Measurable (f y) := fun y ↦ (continuous_quadTwistedTerm F P₀ k φ c _).measurable
  have hf_inv : ∀ (δ : projGamma P₀ (quadExtLevel F d 𝔫) c) y z, f (δ • y) (δ • z) = f y z :=
    fun δ y z ↦ quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c δ y z
  have hinvS : ∀ s : MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
      ∀ z, f y (s • z) = f y z := fun s z ↦ by
    have h := hf_inv s.1 y z
    rwa [MulAction.mem_stabilizer_iff.mp s.2] at h
  obtain ⟨hiff, hval⟩ := integral_quotMeasureSubgroup_of_finite P₀ (quadExtLevel F d 𝔫) c
    (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y) (hf y) hinvS
  obtain ⟨-, hI, -, heq⟩ := integral_projGamma_orbit_eq_stabilizer P₀ (quadExtLevel F d 𝔫) c
    hf hf_inv y (Or.inr (hiff.mpr hint))
  exact ⟨hI, heq.trans hval⟩

variable [NumberField.IsTotallyReal F]

/-- Twisted elliptic classes have finite stabilizer in `projGamma P₀ 𝔫₀ c`. -/
theorem finite_stabilizer_quadTwistedQuot
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d)) (y : QuadTwistedQuot F d 𝔫)
    (hy : IsQuadTwistedElliptic F d (QuadTwistedQuot.out F y).1) :
    Finite (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y) := by
  have hy' : IsQuadTwistedElliptic F d (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1) := by
    obtain ⟨t, D, hd, hell⟩ := hy
    exact ⟨t, D, isQuadTwistedNormData_sigma F hσ hd, hell⟩
  have hfin := finite_quadTwistedEllStab F hσ 𝔫 hy' (componentRep P₀ c)
  have hmem : ∀ q : MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y,
      q.1.out.1 ∈ quadTwistedProjCentralizer F d 𝔫
          (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1) ⊓
        ((K1 (quadExtLevel F d 𝔫)).map
          (MulAut.conj (componentRep P₀ c)).toMonoidHom).comap diagEmb := by
    intro q
    refine ⟨?_, q.1.out.2.2⟩
    have hq : (QuotientGroup.mk q.1.out : projGamma P₀ (quadExtLevel F d 𝔫) c) •
        QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) =
        QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) := by
      rw [QuotientGroup.out_eq', QuadTwistedQuot.mk_out]
      exact MulAction.mem_stabilizer_iff.mp q.2
    rw [quadTwisted_mk_smul] at hq
    have hz : (quadSigmaGL2 F d q.1.out.1 * (QuadTwistedQuot.out F y).1 * q.1.out.1⁻¹)⁻¹ *
        (QuadTwistedQuot.out F y).1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
    have hσz := quadSigmaGL2_mem_gl2CenterUnitsIn F 𝔫 hz
    simp only [map_mul, map_inv, quadSigmaGL2_involutive F hσ] at hσz
    change q.1.out.1 * quadSigmaGL2 F d (QuadTwistedQuot.out F y).1 *
      (quadSigmaGL2 F d q.1.out.1)⁻¹ * (quadSigmaGL2 F d (QuadTwistedQuot.out F y).1)⁻¹ ∈
        gl2CenterUnitsIn (quadExtLevel F d 𝔫)
    rw [← QuotientGroup.eq_one_iff] at hσz ⊢
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one] at hσz ⊢
    rw [hσz, mul_inv_cancel]
  refine Finite.of_injective (fun q ↦ (QuotientGroup.mk ⟨q.1.out.1, hmem q⟩ : _ ⧸
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf _)) fun q₁ q₂ h ↦ ?_
  have h' : q₁.1.out.1⁻¹ * q₂.1.out.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)
  apply Subtype.ext
  rw [← QuotientGroup.out_eq' q₁.1, ← QuotientGroup.out_eq' q₂.1]
  exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr h')

end Lib.HilbertGalois
