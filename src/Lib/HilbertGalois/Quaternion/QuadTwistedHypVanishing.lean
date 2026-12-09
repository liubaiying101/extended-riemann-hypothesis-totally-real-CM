module

public import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiagAux
public import Lib.HilbertGalois.Quaternion.QuadTwistedKernelSplit
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.GL2HyperbolicSetup
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspHoroballInt
import Lib.HilbertGalois.Quaternion.QuadTwistedHypOrbit
import Lib.HilbertGalois.Quaternion.QuadTwistedOrbitUnfold
import Lib.HilbertGalois.Quaternion.QuadTwistedTruncBounds
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Vanishing of twisted split-hyperbolic orbits in the truncated Bergman trace

For `[F : ℚ] ≥ 2`, `k ≥ 3`, and `[F₀ : F] = 2`, the `F`-split twisted hyperbolic contribution
to the truncated diagonal Bergman integral over `siegelTruncSet P₀ c T` vanishes as `T → ∞`
(`tendsto_truncated_quadTwisted_splitHyp_zero`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

private def quadHypIntegrand (P₀ : PolarizationData (quadExtField F d)) (k : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d))
    (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
  if IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y).1 then quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z else 0

private lemma quadHypIntegrand_smul (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ, scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (δ : projGamma P₀ (quadExtLevel F d 𝔫) c)
    (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace (quadExtField F d)) :
    quadHypIntegrand F P₀ k φ c (δ • y) (δ • z) = quadHypIntegrand F P₀ k φ c y z := by
  dsimp only [quadHypIntegrand]
  by_cases hy : IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y).1
  · simp only [hy, (isQuadTwistedSplitHyp_out_smul_iff F h2 hσ P₀ 𝔫 c δ y).mpr hy, ↓reduceIte]
    exact quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c δ y z
  · simp only [hy, mt (isQuadTwistedSplitHyp_out_smul_iff F h2 hσ P₀ 𝔫 c δ y).mp hy, ↓reduceIte]

private def quadTwistedCuspOffDiag (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ)
    (c : NarrowClassGroup (quadExtField F d)) (T : ℝ)
    (κ : P1Cusp (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) : ℝ≥0∞ :=
  (cuspHoroball P₀ c κ T).indicator
    (fun z ↦ ∑' y : {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ},
      ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ) z

omit [NumberField.IsTotallyReal F] in
private lemma quadTwistedCuspOffDiag_smul
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (T : ℝ) (δ : projGamma P₀ (quadExtLevel F d 𝔫) c)
    (κ : P1Cusp (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T (δ • κ) (δ • z) = quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ z := by
  have hδ_z : δ • z = δ.out.1 • z := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
  have hδ_κ : δ • κ = δ.out.1 • κ := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
  have hhoro : δ • z ∈ cuspHoroball P₀ c (δ • κ) T ↔ z ∈ cuspHoroball P₀ c κ T := by
    rw [hδ_z, hδ_κ]; simp only [cuspHoroball, Set.mem_ofPred_eq, siegelHeightCusp_smul P₀ (quadExtLevel F d 𝔫) c δ.out.2 z κ]
  have hact (y : QuadTwistedQuot F d 𝔫) :
      (QuadTwistedQuot.out F (δ • y)).1 • (δ • κ) ≠ quadSigmaCusp F d (δ • κ) ↔
        (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ := by
    have hδy : (QuotientGroup.mk δ.out : projGamma P₀ (quadExtLevel F d 𝔫) c) • y = δ • y := by rw [QuotientGroup.out_eq']
    obtain ⟨a, ⟨⟨α, hα⟩, _⟩, hdy⟩ := pGamma_quadTwisted_smul_out F P₀ 𝔫 c δ.out y
    rw [hδy] at hdy
    rw [hdy, hδ_κ, mul_smul, ← hα, quadTwisted_scalar_smul_cusp, mul_smul, mul_smul, inv_smul_smul, quadSigmaCusp_smul]
    exact not_congr ⟨fun h ↦ by simpa [← mul_smul] using congrArg ((quadSigmaGL2 F d δ.out.1)⁻¹ • ·) h, fun h ↦ by rw [h]⟩
  let e_sub : {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ≃
      {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • (δ • κ) ≠ quadSigmaCusp F d (δ • κ)} :=
    ⟨fun y ↦ ⟨δ • y.1, (hact y.1).mpr y.2⟩, fun y ↦ ⟨δ⁻¹ • y.1, (hact (δ⁻¹ • y.1)).mp (by simpa using y.2)⟩,
     fun y ↦ Subtype.ext (inv_smul_smul δ y.1), fun y ↦ Subtype.ext (smul_inv_smul δ y.1)⟩
  dsimp only [quadTwistedCuspOffDiag]
  by_cases hz : z ∈ cuspHoroball P₀ c κ T
  · rw [Set.indicator_of_mem (hhoro.mpr hz), Set.indicator_of_mem hz, ← e_sub.tsum_eq]
    exact tsum_congr fun y ↦ pGamma_quadTwisted_smul_eNorm F hσ P₀ k 𝔫 hφ c δ y.1 z
  · rw [Set.indicator_of_notMem (mt hhoro.mp hz), Set.indicator_of_notMem hz]

private lemma lintegral_quadTwisted_hypDiff_le_cusps
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (T : ℝ)
    (σ_of : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c) (P1Cusp (quadExtField F d)) →
      GL (Fin 2) (quadExtField F d))
    (hσ_cusp : ∀ ω, cuspOfBottomRow (σ_of ω) = ω.out)
    [Fintype (MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c) (P1Cusp (quadExtField F d)))] :
    ∑' y : QuadTwistedQuot F d 𝔫, ∫⁻ z,
      ‖(quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T \ siegelTruncSet P₀ c T).indicator
        (quadHypIntegrand F P₀ k φ c y) z‖ₑ ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) ≤
      ∑ ω : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c) (P1Cusp (quadExtField F d)),
        ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow (σ_of ω)) T,
          (∑' y : QuadTwistedOffDiag F d 𝔫 (σ_of ω), ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
          ∂(quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c
              (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow (σ_of ω)))) := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  have : Countable (P1Cusp F₀) := countable_p1Cusp
  have hmeas_term (γ : GL (Fin 2) F₀) : Measurable (quadTwistedTerm F P₀ k φ c γ) :=
    (continuous_quadTwistedTerm F P₀ k φ c γ).measurable
  have hmeas_horo (κ : P1Cusp F₀) : MeasurableSet (cuspHoroball P₀ c κ T) := measurableSet_cuspHoroball P₀ c κ T
  have hmeas_goff (κ : P1Cusp F₀) : Measurable (quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ) := by
    unfold quadTwistedCuspOffDiag
    exact (Measurable.tsum fun y : {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ↦
      (hmeas_term (QuadTwistedQuot.out F y.1).1).eNorm).indicator (hmeas_horo κ)
  have h_pt_le (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace F₀) :
      ‖(quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T \ siegelTruncSet P₀ c T).indicator
          (quadHypIntegrand F P₀ k φ c y) z‖ₑ ≤
        ∑' κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ},
          (cuspHoroball P₀ c κ.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) z := by
    by_cases hz : z ∈ quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T \ siegelTruncSet P₀ c T
    · rw [Set.indicator_of_mem hz]
      have hz_not : z ∉ siegelTruncSet P₀ c T := hz.2
      change ¬ ∀ x y' : F₀, x ≠ 0 ∨ y' ≠ 0 → siegelHeightAt P₀ c z x y' ≤ T at hz_not; push Not at hz_not
      obtain ⟨x, y', hxy, hlt⟩ := hz_not
      let κ₀ : P1Cusp F₀ := Quotient.mk (p1CuspSetoid F₀) ⟨(x, y'), hxy⟩
      have hκ₀ : z ∈ cuspHoroball P₀ c κ₀ T := by
        change T < siegelHeightCusp P₀ c z κ₀; dsimp only [κ₀]; rw [siegelHeightCusp_mk]; exact hlt
      refine le_trans ?_ (le_tsum
        (fun κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ↦
          (cuspHoroball P₀ c κ.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) z)
        ⟨κ₀, fun hfix ↦ (not_le_of_gt hκ₀) (hz.1 κ₀ hfix)⟩)
      rw [Set.indicator_of_mem hκ₀]; dsimp only [quadHypIntegrand]; split_ifs <;> simp
    · simp [hz]
  let e_pair : (Σ y : QuadTwistedQuot F d 𝔫, {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ}) ≃
      (Σ κ : P1Cusp F₀, {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ}) :=
    ⟨fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_swap (z : HilbertHalfSpace F₀) :
      (∑' y : QuadTwistedQuot F d 𝔫, ∑' κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ},
        (cuspHoroball P₀ c κ.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) z) =
        ∑' κ : P1Cusp F₀, quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ z := by
    have hsw := e_pair.tsum_eq (fun p : Σ κ : P1Cusp F₀,
        {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ↦
      (cuspHoroball P₀ c p.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F p.2.1).1 z‖ₑ) z)
    dsimp only [e_pair, Equiv.coe_fn_mk] at hsw
    rw [← tsum_sigma' (f := fun p : Σ y : QuadTwistedQuot F d 𝔫,
          {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ↦
        (cuspHoroball P₀ c p.2.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F p.1).1 z‖ₑ) z),
      hsw, tsum_sigma' (f := fun p : Σ κ : P1Cusp F₀,
          {y : QuadTwistedQuot F d 𝔫 // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ↦
        (cuspHoroball P₀ c p.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F p.2.1).1 z‖ₑ) z)]
    refine tsum_congr fun κ ↦ ?_; dsimp only [quadTwistedCuspOffDiag]
    by_cases hz : z ∈ cuspHoroball P₀ c κ T
    · rw [Set.indicator_of_mem hz]; exact tsum_congr fun y ↦ Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]; simp only [Set.indicator_of_notMem hz, tsum_zero]
  have h1a : ∑' y : QuadTwistedQuot F d 𝔫, ∫⁻ z,
        ‖(quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T \ siegelTruncSet P₀ c T).indicator
          (quadHypIntegrand F P₀ k φ c y) z‖ₑ ∂(hilbertQuotMeasure P₀ 𝔫₀ c) ≤
      ∑' y : QuadTwistedQuot F d 𝔫, ∫⁻ z,
        (∑' κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ},
          (cuspHoroball P₀ c κ.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) z)
          ∂(hilbertQuotMeasure P₀ 𝔫₀ c) := tsum_le_tsum fun y ↦ lintegral_mono (h_pt_le y)
  have h1b : ∫⁻ z, ∑' y : QuadTwistedQuot F d 𝔫,
        ∑' κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ},
          (cuspHoroball P₀ c κ.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) z
          ∂(hilbertQuotMeasure P₀ 𝔫₀ c) =
      ∑' y : QuadTwistedQuot F d 𝔫, ∫⁻ z,
        ∑' κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ},
          (cuspHoroball P₀ c κ.1 T).indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) z
          ∂(hilbertQuotMeasure P₀ 𝔫₀ c) :=
    lintegral_tsum fun y ↦ (Measurable.tsum fun κ : {κ : P1Cusp F₀ // (QuadTwistedQuot.out F y).1 • κ ≠ quadSigmaCusp F d κ} ↦
      (hmeas_term (QuadTwistedQuot.out F y).1).eNorm.indicator (hmeas_horo κ.1)).aemeasurable
  refine (h1a.trans_eq (h1b.symm.trans (lintegral_congr h_swap))).trans_eq ?_
  have h_eq_orb (z : HilbertHalfSpace F₀) : (∑' κ : P1Cusp F₀, quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ z) =
      ∑' ω : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀),
        ∑' κ' : MulAction.orbit (projGamma P₀ 𝔫₀ c) ω.out, quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ'.1 z := by
    rw [← (orbitSigmaEquiv (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)).tsum_eq, tsum_sigma']; rfl
  have h2_tsum : ∫⁻ z, ∑' ω : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀),
        ∑' κ' : MulAction.orbit (projGamma P₀ 𝔫₀ c) ω.out, quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ'.1 z
        ∂(hilbertQuotMeasure P₀ 𝔫₀ c) =
      ∑' ω : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀),
        ∫⁻ z, ∑' κ' : MulAction.orbit (projGamma P₀ 𝔫₀ c) ω.out, quadTwistedCuspOffDiag F P₀ k 𝔫 φ c T κ'.1 z
        ∂(hilbertQuotMeasure P₀ 𝔫₀ c) :=
    lintegral_tsum fun ω ↦ (Measurable.tsum fun κ' : MulAction.orbit (projGamma P₀ 𝔫₀ c) ω.out ↦ hmeas_goff κ'.1).aemeasurable
  rw [lintegral_congr h_eq_orb, h2_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [lintegral_projGamma_orbit_eq_stabilizer P₀ 𝔫₀ c hmeas_goff (quadTwistedCuspOffDiag_smul F hσ P₀ 𝔫 hφ c T) ω.out,
    show ω.out = cuspOfBottomRow (σ_of ω) from (hσ_cusp ω).symm, ← lintegral_indicator (hmeas_horo _)]
  refine lintegral_congr fun z ↦ ?_
  let e_fix : {y : QuadTwistedQuot F d 𝔫 //
        (QuadTwistedQuot.out F y).1 • cuspOfBottomRow (σ_of ω) ≠ quadSigmaCusp F d (cuspOfBottomRow (σ_of ω))} ≃
      QuadTwistedOffDiag F d 𝔫 (σ_of ω) :=
    ⟨fun y ↦ ⟨y.1, mt (quadTwisted_cuspOfBottomRow_fixed_iff F (σ_of ω) (QuadTwistedQuot.out F y.1).1).mpr y.2⟩,
     fun y ↦ ⟨y.1, mt (quadTwisted_cuspOfBottomRow_fixed_iff F (σ_of ω) (QuadTwistedQuot.out F y.1).1).mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  dsimp only [quadTwistedCuspOffDiag]
  by_cases hz : z ∈ cuspHoroball P₀ c (cuspOfBottomRow (σ_of ω)) T
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact e_fix.tsum_eq (fun y : QuadTwistedOffDiag F d 𝔫 (σ_of ω) ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

private lemma tendsto_truncated_quadTwisted_splitHyp_zero_at
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ, scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) :
    Tendsto (fun T : ℝ ↦ ∫ z in siegelTruncSet P₀ c T, bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z (IsQuadTwistedSplitHyp F d) *
        ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
      atTop (nhds 0) := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫; let μ : Measure (HilbertHalfSpace F₀) := hilbertQuotMeasure P₀ 𝔫₀ c
  have : IsFiniteMeasure μ := isFiniteMeasure_quotMeasureAt
    (isOpen_level1 F₀ (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₀.2)) (isCompact_level1 F₀ 𝔫₀.1) (componentRep P₀ c)
  have : Finite (MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)) := finite_cuspOrbits P₀ 𝔫₀ c
  have : Fintype (MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)) := Fintype.ofFinite _
  let σ_of (ω : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)) : GL (Fin 2) F₀ := (exists_gl2Plus_cuspOfBottomRow ω.out).choose
  have hσ_plus (ω) : σ_of ω ∈ GL2Plus F₀ := (exists_gl2Plus_cuspOfBottomRow ω.out).choose_spec.1
  have hσ_cusp (ω) : cuspOfBottomRow (σ_of ω) = ω.out := (exists_gl2Plus_cuspOfBottomRow ω.out).choose_spec.2
  let tailBound (T : ℝ) (ω : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)) : ℝ≥0∞ :=
    ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow (σ_of ω)) T,
      (∑' y : QuadTwistedOffDiag F d 𝔫 (σ_of ω), ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
      ∂(quotMeasureSubgroup P₀ 𝔫₀ c (MulAction.stabilizer (projGamma P₀ 𝔫₀ c) (cuspOfBottomRow (σ_of ω))))
  have h_tail_real : Tendsto (fun T : ℝ ↦ (∑ ω, tailBound T ω).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ ∑ ω, tailBound T ω) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∑ _ω : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀), 0 by simp]
      exact tendsto_sum_univ fun ω ↦ tendsto_lintegral_quadTwisted_cuspHoroball_offDiag_zero F h2 hσ P₀ hk 𝔫 hφ c (hσ_plus ω)
    simpa [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (FractionalIdeal.absNorm (periodIdeal P₀ c : FractionalIdeal (𝓞 F₀)⁰ F₀) : ℝ)).mono fun T hT ↦ ?_) h_tail_real)
  have h_sum_tail_lt : ∑ ω, tailBound T ω < ⊤ :=
    ENNReal.sum_lt_top.mpr fun ω _ ↦ lintegral_quadTwisted_cuspHoroball_offDiag_lt_top F h2 hσ P₀ hk 𝔫 hφ c (hσ_plus ω) hT
  have hmeas_term (γ : GL (Fin 2) F₀) : Measurable (quadTwistedTerm F P₀ k φ c γ) := (continuous_quadTwistedTerm F P₀ k φ c γ).measurable
  have hmeas_hyp (y : QuadTwistedQuot F d 𝔫) : Measurable (quadHypIntegrand F P₀ k φ c y) := by
    by_cases hy : IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y).1
    · have : quadHypIntegrand F P₀ k φ c y = quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 := funext fun z ↦ by simp [quadHypIntegrand, hy]
      rw [this]; exact hmeas_term (QuadTwistedQuot.out F y).1
    · have : quadHypIntegrand F P₀ k φ c y = fun _ ↦ 0 := funext fun z ↦ by simp [quadHypIntegrand, hy]
      rw [this]; exact measurable_const
  let f_S (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace F₀) : ℂ := (siegelTruncSet P₀ c T).indicator (quadHypIntegrand F P₀ k φ c y) z
  let f_H (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace F₀) : ℂ :=
    (quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T).indicator (quadHypIntegrand F P₀ k φ c y) z
  let f_D (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace F₀) : ℂ :=
    (quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T \ siegelTruncSet P₀ c T).indicator (quadHypIntegrand F P₀ k φ c y) z
  have hmeas_S (y) : Measurable (f_S y) := (hmeas_hyp y).indicator (measurableSet_siegelTruncSet P₀ c T)
  have hmeas_H (y) : Measurable (f_H y) := (hmeas_hyp y).indicator (measurableSet_quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T)
  have hmeas_D (y) : Measurable (f_D y) :=
    (hmeas_hyp y).indicator ((measurableSet_quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T).diff (measurableSet_siegelTruncSet P₀ c T))
  have h_pt_eq (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace F₀) : f_S y z = f_H y z - f_D y z := by
    by_cases hzB : z ∈ siegelTruncSet P₀ c T
    · simp [f_S, f_H, f_D, siegelTruncSet_subset_quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T hzB, hzB]
    · by_cases hzA : z ∈ quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T <;> simp [f_S, f_H, f_D, hzA, hzB]
  have h_sum_fD_le : ∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ ≤ ∑ ω, tailBound T ω := lintegral_quadTwisted_hypDiff_le_cusps F hσ P₀ 𝔫 hφ c T σ_of hσ_cusp
  have h_sum_fD_lt : ∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ < ⊤ := h_sum_fD_le.trans_lt h_sum_tail_lt
  have h_sum_fS_lt : ∑' y, ∫⁻ z, ‖f_S y z‖ₑ ∂μ < ⊤ := by
    have h_le_y (y : QuadTwistedQuot F d 𝔫) :
        ∫⁻ z, ‖f_S y z‖ₑ ∂μ ≤ ∫⁻ z in siegelTruncSet P₀ c T, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ ∂μ := by
      rw [← lintegral_indicator (measurableSet_siegelTruncSet P₀ c T)]; refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ siegelTruncSet P₀ c T
      · simp only [f_S, Set.indicator_of_mem hz, quadHypIntegrand]; split_ifs <;> simp
      · simp [f_S, hz]
    exact (tsum_le_tsum h_le_y).trans_lt (tsum_lintegral_quadTwistedTerm_siegelTruncSet_lt_top F hσ P₀ hk 𝔫 hZ₀ hφ c T)
  have h_sum_fH_lt : ∑' y, ∫⁻ z, ‖f_H y z‖ₑ ∂μ < ⊤ := by
    have h_le_y (y : QuadTwistedQuot F d 𝔫) : ∫⁻ z, ‖f_H y z‖ₑ ∂μ ≤ ∫⁻ z, ‖f_S y z‖ₑ ∂μ + ∫⁻ z, ‖f_D y z‖ₑ ∂μ := by
      rw [← lintegral_add_left (hmeas_S y).eNorm]
      exact lintegral_mono fun z ↦ by rw [show f_H y z = f_S y z + f_D y z by rw [h_pt_eq]; ring]; exact eNorm_add_le _ _
    calc ∑' y, ∫⁻ z, ‖f_H y z‖ₑ ∂μ ≤ ∑' y, (∫⁻ z, ‖f_S y z‖ₑ ∂μ + ∫⁻ z, ‖f_D y z‖ₑ ∂μ) := tsum_le_tsum h_le_y
      _ = (∑' y, ∫⁻ z, ‖f_S y z‖ₑ ∂μ) + (∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ) := CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h_sum_fS_lt, h_sum_fD_lt⟩
  let e_orb := orbitSigmaEquiv (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫)
  have h_orb_H (o : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫)) :
      ∫ z, (∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, f_H w.1 z) ∂μ = 0 := by
    have hlt_w := lintegral_tsum (μ := μ) fun w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out ↦ (hmeas_H w.1).eNorm.aemeasurable
    have h_orb_lt : ∫⁻ z, (∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, ‖f_H w.1 z‖ₑ) ∂μ < ⊤ :=
      hlt_w ▸ (tsum_comp_le_tsum_of_injective Subtype.coe_injective (fun y ↦ ∫⁻ z, ‖f_H y z‖ₑ ∂μ)).trans_lt h_sum_fH_lt
    have hfH_inv : ∀ (δ : projGamma P₀ 𝔫₀ c) (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace F₀), f_H (δ • y) (δ • z) = f_H y z := fun δ y z ↦ by
      dsimp only [f_H]; by_cases hz : z ∈ quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T
      · rw [Set.indicator_of_mem ((quadTwistedHypTruncDomain_smul_iff F P₀ 𝔫 c δ y T z).mpr hz),
          Set.indicator_of_mem hz, quadHypIntegrand_smul F h2 hσ P₀ 𝔫 hZ₀ hφ c δ y z]
      · rw [Set.indicator_of_notMem (mt (quadTwistedHypTruncDomain_smul_iff F P₀ 𝔫 c δ y T z).mp hz), Set.indicator_of_notMem hz]
    rw [(integral_projGamma_orbit_eq_stabilizer P₀ 𝔫₀ c hmeas_H hfH_inv o.out (Or.inl h_orb_lt)).2.2.2]
    by_cases hy : IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F o.out).1
    · have h_eq_ind : f_H o.out = (quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F o.out).1 T).indicator
          (quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out).1) :=
        funext fun z ↦ by by_cases hz : z ∈ quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F o.out).1 T <;>
          simp [f_H, quadHypIntegrand, hy, hz]
      rw [h_eq_ind, integral_indicator (measurableSet_quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F o.out).1 T)]
      exact integral_quadTwistedHypTruncDomain_eq_zero F hg hk h2 hσ P₀ 𝔫 hZ₀ hφ c o.out hy hT
    · rw [show f_H o.out = 0 from funext fun z ↦ by simp [f_H, quadHypIntegrand, hy]]; simp
  have hsumm_int_S : Summable fun y ↦ ∫ z, f_S y z ∂μ :=
    Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_S y)).trans_lt h_sum_fS_lt).ne
  have hsumm_int_D : Summable fun y ↦ ∫ z, f_D y z ∂μ :=
    Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_D y)).trans_lt h_sum_fD_lt).ne
  have hsumm_int_H : Summable fun y ↦ ∫ z, f_H y z ∂μ :=
    Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_H y)).trans_lt h_sum_fH_lt).ne
  have h_orb_rel (o : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫)) :
      ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, ∫ z, f_S w.1 z ∂μ =
        - ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, ∫ z, f_D w.1 z ∂μ := by
    have hinj : Function.Injective (fun w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out ↦ w.1) := Subtype.coe_injective
    have hfinH_lt : (∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, ∫⁻ z, ‖f_H w.1 z‖ₑ ∂μ) < ⊤ :=
      (tsum_comp_le_tsum_of_injective hinj (fun y ↦ ∫⁻ z, ‖f_H y z‖ₑ ∂μ)).trans_lt h_sum_fH_lt
    have hintH := integral_tsum (μ := μ) (fun w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out ↦ (hmeas_H w.1).aestronglyMeasurable) hfinH_lt.ne
    have h_eq_w (w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out) : ∫ z, f_S w.1 z ∂μ = (∫ z, f_H w.1 z ∂μ) - ∫ z, f_D w.1 z ∂μ := by
      have hH_w : Integrable (f_H w.1) μ := ⟨(hmeas_H w.1).aestronglyMeasurable, (le_tsum (fun y ↦ ∫⁻ z, ‖f_H y z‖ₑ ∂μ) w.1).trans_lt h_sum_fH_lt⟩
      have hD_w : Integrable (f_D w.1) μ := ⟨(hmeas_D w.1).aestronglyMeasurable, (le_tsum (fun y ↦ ∫⁻ z, ‖f_D y z‖ₑ ∂μ) w.1).trans_lt h_sum_fD_lt⟩
      simp_rw [h_pt_eq w.1]; exact integral_sub hH_w hD_w
    simp_rw [h_eq_w]
    have hsub := (hsumm_int_H.comp_injective hinj).tsum_sub (hsumm_int_D.comp_injective hinj)
    dsimp only [Function.comp_apply] at hsub
    rw [hsub, ← hintH, h_orb_H o, zero_sub]
  obtain ⟨hγ₀, _, hu, hh⟩ := twistGamma_spec P₀ 𝔫₀ (quadSigmaGL2Adele F d (componentRep P₀ c))
  have h_ker_eq (z : HilbertHalfSpace F₀) :
      (siegelTruncSet P₀ c T).indicator (fun z ↦ bergmanTranslateKernelOn P₀ k 𝔫₀ φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z (IsQuadTwistedSplitHyp F d) *
        ((prodIm z) ^ k : ℂ)) z = ∑' y : QuadTwistedQuot F d 𝔫, f_S y z := by
    by_cases hz : z ∈ siegelTruncSet P₀ c T
    · rw [Set.indicator_of_mem hz]
      have hsumm_raw : Summable fun γ : GL2Plus F₀ ⧸ (gl2CenterUnitsIn 𝔫₀).subgroupOf (GL2Plus F₀) ↦
          if IsQuadTwistedSplitHyp F d γ.out.1 then
            bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z γ.out.1
          else 0 :=
        (summable_bergmanTranslateTerm_norm P₀ hk 𝔫₀ hZ₀ hφ c _ hγ₀ hu hh (quadSigmaHalfSpace F d z) z).of_norm_bounded fun γ ↦ by
          split_ifs; exacts [le_rfl, by rw [norm_zero]; exact norm_nonneg _]
      dsimp only [bergmanTranslateKernelOn]; rw [← hsumm_raw.tsum_mul_right]
      change (∑' y : QuadTwistedQuot F d 𝔫,
          (if IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y).1 then
            bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F y).1
          else 0) * ((prodIm z) ^ k : ℂ)) = _
      refine tsum_congr fun y ↦ ?_
      dsimp only [f_S]; rw [Set.indicator_of_mem hz]; dsimp only [quadHypIntegrand, quadTwistedTerm]; split_ifs <;> ring
    · rw [Set.indicator_of_notMem hz]; simp only [f_S, Set.indicator_of_notMem hz, tsum_zero]
  have h_I_eq : ∫ z in siegelTruncSet P₀ c T, bergmanTranslateKernelOn P₀ k 𝔫₀ φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z (IsQuadTwistedSplitHyp F d) *
        ((prodIm z) ^ k : ℂ) ∂μ = - ∑' y, ∫ z, f_D y z ∂μ := by
    have hintS_all := integral_tsum (μ := μ) (fun y : QuadTwistedQuot F d 𝔫 ↦ (hmeas_S y).aestronglyMeasurable) h_sum_fS_lt.ne
    rw [← integral_indicator (measurableSet_siegelTruncSet P₀ c T), integral_congr_ae (ae_of_all _ h_ker_eq)]
    have hS_sig := (hsumm_int_S.comp_injective e_orb.injective).tsum_sigma'
      (fun _ ↦ (hsumm_int_S.comp_injective e_orb.injective).comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    have hD_sig := (hsumm_int_D.comp_injective e_orb.injective).tsum_sigma'
      (fun _ ↦ (hsumm_int_D.comp_injective e_orb.injective).comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    dsimp only [Function.comp_apply] at hS_sig hD_sig
    have he_orb (o : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫))
        (w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out) : e_orb ⟨o, w⟩ = w.1 := rfl
    rw [hintS_all, ← e_orb.tsum_eq, hS_sig]; simp_rw [he_orb, h_orb_rel]; rw [tsum_neg]; congr 1
    calc (∑' o : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫),
            ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, ∫ z, f_D w.1 z ∂μ)
        = ∑' o, ∑' w, ∫ z, f_D (e_orb ⟨o, w⟩) z ∂μ := rfl
      _ = ∑' p, ∫ z, f_D (e_orb p) z ∂μ := hD_sig.symm
      _ = ∑' y, ∫ z, f_D y z ∂μ := e_orb.tsum_eq (fun y ↦ ∫ z, f_D y z ∂μ)
  have h_enorm_le : ‖∫ z in siegelTruncSet P₀ c T, bergmanTranslateKernelOn P₀ k 𝔫₀ φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z (IsQuadTwistedSplitHyp F d) *
        ((prodIm z) ^ k : ℂ) ∂μ‖ₑ ≤ ∑ ω, tailBound T ω := by
    rw [h_I_eq, eNorm_neg]
    calc ‖∑' y, ∫ z, f_D y z ∂μ‖ₑ ≤ ∑' y, ‖∫ z, f_D y z ∂μ‖ₑ := eNorm_tsum_le_tsum_eNorm
      _ ≤ ∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ := tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_D y)
      _ ≤ ∑ ω, tailBound T ω := h_sum_fD_le
  simpa [ofReal_norm] using ENNReal.toReal_mono h_sum_tail_lt.ne h_enorm_le

/-- For `[F : ℚ] ≥ 2`, `k ≥ 3`, and `[F₀ : F] = 2`, the `F`-split twisted hyperbolic
contribution to the truncated diagonal Bergman integral over `siegelTruncSet P₀ c T` vanishes
as `T → ∞`. -/
theorem tendsto_truncated_quadTwisted_splitHyp_zero
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup (quadExtField F d),
        ∫ z in siegelTruncSet P₀ c T,
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedSplitHyp F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
      atTop (nhds 0) := by
  have : Fintype (NarrowClassGroup (quadExtField F d)) := Fintype.ofFinite _
  simp_rw [tsum_fintype]
  rw [show (0 : ℂ) = ∑ _c : NarrowClassGroup (quadExtField F d), (0 : ℂ) by simp]
  exact tendsto_sum_univ fun c ↦ tendsto_truncated_quadTwisted_splitHyp_zero_at F hg hk h2 hσ P₀ 𝔫 hZ₀ hφ c

end Lib.HilbertGalois
