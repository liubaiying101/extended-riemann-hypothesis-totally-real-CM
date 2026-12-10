module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertGalois.Quaternion.SiegelTrunc
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.GL2EllipticUnfolding
import Lib.HilbertGalois.Quaternion.GL2HyperbolicVanishing
import Lib.HilbertGalois.Quaternion.GL2MixedVanishing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Assembly of the truncated Bergman trace orbital limit

Round-6 thin assembly skeleton wired to `BergmanPoincareConv`:
* Partitions `bergmanPoincareKernel` pointwise via `gl2Plus_trichotomy` +
  `summable_bergmanPoincareKernel_norm`, kills `IsCentralOrParabolic` via
  `OddDetVanishing.eq_zero_of_isCentralOrParabolic`, splits the integral on `siegelTruncSet P c T`
  via `integrableOn_bergmanPoincareKernelOn_siegelTruncSet`, and adds the 3 limits.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] in
private lemma not_isTotallyImaginaryElliptic_of_isHyperbolicAtPlace {γ : GL (Fin 2) F}
    (h : ∃ τ : InfinitePlace F, IsHyperbolicAtPlace γ τ) :
    ¬ IsTotallyImaginaryElliptic γ := by
  obtain ⟨τ, hτ⟩ := h
  intro hell
  exact absurd (hell τ) (not_lt.mpr hτ.le)

private lemma isHyperbolicAtPlace_of_isHyperbolicGL2 {γ : GL (Fin 2) F}
    (h : IsHyperbolicGL2 γ) (τ : InfinitePlace F) :
    IsHyperbolicAtPlace γ τ := by
  obtain ⟨_, μ₁, μ₂, hne, hcp⟩ := h
  set A : Matrix (Fin 2) (Fin 2) F := (γ : Matrix (Fin 2) (Fin 2) F)
  have hpoly : (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) =
      Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
    simp only [map_add, map_mul]; ring
  rw [Matrix.charpoly_fin_two, hpoly] at hcp
  have htr : Matrix.trace A = μ₁ + μ₂ := by
    have h1 := congrArg (fun p : Polynomial F ↦ p.coeff 1) hcp
    simp at h1
    linear_combination -h1
  have hdet : (γ.det : F) = μ₁ * μ₂ := by
    have h0 := congrArg (Polynomial.eval 0) hcp
    change A.det = _
    simpa [A] using h0
  have hsq : (realEmb τ (Matrix.trace A)) ^ 2 - 4 * realEmb τ (γ.det : F) =
      (realEmb τ (μ₁ - μ₂)) ^ 2 := by
    rw [htr, hdet, map_add, map_mul, map_sub]; ring
  have hpos : 0 < (realEmb τ (μ₁ - μ₂)) ^ 2 :=
    sq_pos_of_ne_zero ((map_ne_zero (realEmb τ)).mpr (sub_ne_zero.mpr hne))
  change 4 * realEmb τ (γ.det : F) < (realEmb τ (Matrix.trace A)) ^ 2
  linarith

private lemma bergmanPoincareKernel_eq_sum_three (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (v₀ : HeightOneSpectrum (𝓞 F))
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ)
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    bergmanPoincareKernel P k 𝔫 φ c c z z =
      bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z +
        bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z +
        bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z := by
  let term : GL2PlusQuot 𝔫 → ℂ := fun γ ↦
    φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
      bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z)
  have hnorm : Summable (fun γ : GL2PlusQuot 𝔫 ↦ ‖term γ‖) :=
    summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z
  have hsum_on (pred : GL (Fin 2) F → Prop) :
      Summable (fun γ : GL2PlusQuot 𝔫 ↦ if pred γ.out.1 then term γ else 0) :=
    Summable.of_norm_bounded hnorm fun γ ↦ by split_ifs <;> simp
  have hpt (γ : GL2PlusQuot 𝔫) :
      term γ =
        (if IsHyperbolicGL2 γ.out.1 then term γ else 0) +
          (if IsMixedOrIrredHyp γ.out.1 then term γ else 0) +
          (if IsTotallyImaginaryElliptic γ.out.1 then term γ else 0) := by
    rcases gl2Plus_trichotomy γ.out.2 with hcp | hhyp | hell
    · have hzero : φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) = 0 := by
        simpa [scalarGL] using
          eq_zero_of_isCentralOrParabolic v₀ hodd hcp 1 (componentRep P c)
      have hterm0 : term γ = 0 := by simp [term, hzero]
      simp [hterm0]
    · have hnot_ell : ¬ IsTotallyImaginaryElliptic γ.out.1 :=
        not_isTotallyImaginaryElliptic_of_isHyperbolicAtPlace hhyp
      by_cases hgl2 : IsHyperbolicGL2 γ.out.1
      · have hnot_mix : ¬ IsMixedOrIrredHyp γ.out.1 := fun hm ↦ hm.2 hgl2
        simp [hgl2, hnot_mix, hnot_ell]
      · have hmix : IsMixedOrIrredHyp γ.out.1 := ⟨hhyp, hgl2⟩
        simp [hgl2, hmix, hnot_ell]
    · obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have hnot_hyp : ¬ ∃ τ : InfinitePlace F, IsHyperbolicAtPlace γ.out.1 τ :=
        fun h ↦ not_isTotallyImaginaryElliptic_of_isHyperbolicAtPlace h hell
      have hnot_gl2 : ¬ IsHyperbolicGL2 γ.out.1 :=
        fun h ↦ hnot_hyp ⟨τ₀, isHyperbolicAtPlace_of_isHyperbolicGL2 h τ₀⟩
      have hnot_mix : ¬ IsMixedOrIrredHyp γ.out.1 := fun hm ↦ hnot_hyp hm.1
      simp [hnot_gl2, hnot_mix, hell]
  change (∑' γ : GL2PlusQuot 𝔫, term γ) =
    (∑' γ : GL2PlusQuot 𝔫, if IsHyperbolicGL2 γ.out.1 then term γ else 0) +
      (∑' γ : GL2PlusQuot 𝔫, if IsMixedOrIrredHyp γ.out.1 then term γ else 0) +
      (∑' γ : GL2PlusQuot 𝔫, if IsTotallyImaginaryElliptic γ.out.1 then term γ else 0)
  rw [tsum_congr hpt,
    ((hsum_on IsHyperbolicGL2).add (hsum_on IsMixedOrIrredHyp)).tsum_add
      (hsum_on IsTotallyImaginaryElliptic),
    (hsum_on IsHyperbolicGL2).tsum_add (hsum_on IsMixedOrIrredHyp)]

/-- For `[F : ℚ] ≥ 2`, `k ≥ 3`, and an odd-`v₀(det)` test function `φ`, the truncated diagonal
Bergman kernel integral over `siegelTruncSet P c T` converges as `T → ∞` to the finite elliptic
orbital sum `∑' c', gl2EllOrbitalTerm k 𝔫 φ c'`. -/
theorem tendsto_truncated_bergman_eq_ellipticSum (P : PolarizationData F)
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
      atTop
      (nhds (∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫),
        gl2EllOrbitalTerm k 𝔫 φ c')) := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hfun :
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c)) =
      fun T : ℝ ↦
        (∑' c : NarrowClassGroup F,
          ∫ z in siegelTruncSet P c T,
            bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ)
              ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∑' c : NarrowClassGroup F,
          ∫ z in siegelTruncSet P c T,
            bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)
              ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∑' c : NarrowClassGroup F,
          ∫ z in siegelTruncSet P c T,
            bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
              ∂(hilbertQuotMeasure P 𝔫 c)) := by
    ext T
    have hint_c (c : NarrowClassGroup F) :
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c) =
        (∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c)) := by
      have h1 := integrableOn_bergmanPoincareKernelOn_siegelTruncSet P hk 𝔫 hφ IsHyperbolicGL2 c T
      have h2 := integrableOn_bergmanPoincareKernelOn_siegelTruncSet P hk 𝔫 hφ IsMixedOrIrredHyp c T
      have h3 := integrableOn_bergmanPoincareKernelOn_siegelTruncSet
        P hk 𝔫 hφ IsTotallyImaginaryElliptic c T
      have h_eq : ∀ z : HilbertHalfSpace F,
          bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) =
          (bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) +
            bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)) +
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z *
            ((prodIm z) ^ k : ℂ) := fun z ↦ by
        rw [bergmanPoincareKernel_eq_sum_three P hk 𝔫 v₀ hφ hodd c z]
        ring
      simp_rw [h_eq]
      have h12 : IntegrableOn
          (fun z ↦ bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) +
            bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ))
          (siegelTruncSet P c T) (hilbertQuotMeasure P 𝔫 c) := h1.add h2
      rw [integral_add h12 h3, integral_add h1 h2]
    simp_rw [hint_c]
    rw [Summable.tsum_add (Summable.of_finite.add Summable.of_finite) Summable.of_finite,
      Summable.tsum_add Summable.of_finite Summable.of_finite]
  rw [hfun]
  simpa using
    ((tendsto_truncated_bergman_hyperbolic_zero P hg hk 𝔫 hZ hφ).add
      (tendsto_truncated_bergman_mixed_zero P hk 𝔫 hZ hφ)).add
      (tendsto_truncated_bergman_elliptic P hk 𝔫 hZ hφ)

end Lib.HilbertGalois
