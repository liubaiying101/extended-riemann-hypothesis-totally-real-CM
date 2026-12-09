module

public import Lib.HilbertGalois.Quaternion.GL2HyperbolicSetup
public import Lib.HilbertGalois.Quaternion.GL2Trichotomy
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballInt
import Lib.HilbertGalois.Quaternion.GL2HyperbolicOrbit
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma lintegral_hypDiff_le_cusps (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F) (T : ℝ)
    (σ_of : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F) → GL (Fin 2) F)
    (hσ_cusp : ∀ ω, cuspOfBottomRow (σ_of ω) = ω.out)
    [Fintype (MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F))] :
    ∑' y : GL2PlusQuot 𝔫, ∫⁻ z,
      ‖(hypTruncDomain P c y.out.1 T \ siegelTruncSet P c T).indicator (hypIntegrand P k 𝔫 φ c y) z‖ₑ
        ∂(hilbertQuotMeasure P 𝔫 c) ≤
      ∑ ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F),
        ∫⁻ z in cuspHoroball P c (cuspOfBottomRow (σ_of ω)) T,
          (∑' y : {y : GL2PlusQuot 𝔫 // (σ_of ω * y.out.1 * (σ_of ω)⁻¹).1 1 0 ≠ 0}, ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
          ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow (σ_of ω)))) := by
  have : Countable (GL2PlusQuot 𝔫) := countable_gl2PlusQuot 𝔫; have : Countable (P1Cusp F) := countable_p1Cusp
  have hmeas_diag (γ : GL (Fin 2) F) : Measurable (bergmanDiag P k φ c γ) :=
    (continuous_const.mul (continuous_bergmanDiagArch k γ)).measurable
  have hmeas_horo (κ : P1Cusp F) : MeasurableSet (cuspHoroball P c κ T) := by
    have heq : cuspHoroball P c κ T = {z | T < siegelHeightAt P c z κ.out.1.1 κ.out.1.2} := by
      ext z; simp only [cuspHoroball, Set.mem_ofPred_eq]
      conv_lhs => rw [← Quotient.out_eq κ]
      rw [siegelHeightCusp_mk]
    rw [heq]; exact (isOpen_lt continuous_const (continuous_siegelHeightAt P c κ.out.2)).measurableSet
  have hmeas_goff (κ : P1Cusp F) : Measurable (cuspOffDiag P k 𝔫 φ c T κ) := by
    unfold cuspOffDiag
    exact (Measurable.tsum fun y : {y : GL2PlusQuot 𝔫 // y.out.1 • κ ≠ κ} ↦
      (hmeas_diag y.1.out.1).eNorm).indicator (hmeas_horo κ)
  have h_pt_le (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
      ‖(hypTruncDomain P c y.out.1 T \ siegelTruncSet P c T).indicator (hypIntegrand P k 𝔫 φ c y) z‖ₑ ≤
        ∑' κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ},
          (cuspHoroball P c κ.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) z := by
    by_cases hz : z ∈ hypTruncDomain P c y.out.1 T \ siegelTruncSet P c T
    · rw [Set.indicator_of_mem hz]
      have hz_not : z ∉ siegelTruncSet P c T := hz.2; simp only [siegelTruncSet, Set.mem_ofPred_eq, not_forall, not_le] at hz_not
      obtain ⟨x, y', hxy, hlt⟩ := hz_not; let κ₀ : P1Cusp F := Quotient.mk (p1CuspSetoid F) ⟨(x, y'), hxy⟩
      have hκ₀ : z ∈ cuspHoroball P c κ₀ T := by
        simp only [cuspHoroball, Set.mem_ofPred_eq]; dsimp only [κ₀]; rw [siegelHeightCusp_mk]; exact hlt
      refine le_trans ?_ (le_tsum (fun κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ} ↦
        (cuspHoroball P c κ.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) z)
        ⟨κ₀, fun hfix ↦ (not_le_of_gt hκ₀) (hz.1 κ₀ hfix)⟩)
      rw [Set.indicator_of_mem hκ₀]; dsimp only [hypIntegrand]; split_ifs <;> simp
    · simp [hz]
  let e_pair : (Σ y : GL2PlusQuot 𝔫, {κ : P1Cusp F // y.out.1 • κ ≠ κ}) ≃
      (Σ κ : P1Cusp F, {y : GL2PlusQuot 𝔫 // y.out.1 • κ ≠ κ}) :=
    ⟨fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_swap (z : HilbertHalfSpace F) :
      (∑' y : GL2PlusQuot 𝔫, ∑' κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ},
        (cuspHoroball P c κ.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) z) =
        ∑' κ : P1Cusp F, cuspOffDiag P k 𝔫 φ c T κ z := by
    have hsw := e_pair.tsum_eq (fun p : Σ κ : P1Cusp F, {y : GL2PlusQuot 𝔫 // y.out.1 • κ ≠ κ} ↦
        (cuspHoroball P c p.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c p.2.1.out.1 z‖ₑ) z)
    dsimp only [e_pair, Equiv.coe_fn_mk] at hsw
    rw [← tsum_sigma' (f := fun p : Σ y : GL2PlusQuot 𝔫, {κ : P1Cusp F // y.out.1 • κ ≠ κ} ↦
        (cuspHoroball P c p.2.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c p.1.out.1 z‖ₑ) z),
      hsw,
      tsum_sigma' (f := fun p : Σ κ : P1Cusp F, {y : GL2PlusQuot 𝔫 // y.out.1 • κ ≠ κ} ↦
        (cuspHoroball P c p.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c p.2.1.out.1 z‖ₑ) z)]
    refine tsum_congr fun κ ↦ ?_; dsimp only [cuspOffDiag]
    by_cases hz : z ∈ cuspHoroball P c κ T
    · rw [Set.indicator_of_mem hz]; exact tsum_congr fun y ↦ Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]; simp only [Set.indicator_of_notMem hz, tsum_zero]
  have h1a : ∑' y : GL2PlusQuot 𝔫, ∫⁻ z, ‖(hypTruncDomain P c y.out.1 T \ siegelTruncSet P c T).indicator
        (hypIntegrand P k 𝔫 φ c y) z‖ₑ ∂(hilbertQuotMeasure P 𝔫 c) ≤
      ∑' y : GL2PlusQuot 𝔫, ∫⁻ z, (∑' κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ},
        (cuspHoroball P c κ.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) z)
        ∂(hilbertQuotMeasure P 𝔫 c) := tsum_le_tsum fun y ↦ lintegral_mono (h_pt_le y)
  have h1b : ∫⁻ z, ∑' y : GL2PlusQuot 𝔫, ∑' κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ},
        (cuspHoroball P c κ.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) z
        ∂(hilbertQuotMeasure P 𝔫 c) =
      ∑' y : GL2PlusQuot 𝔫, ∫⁻ z, ∑' κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ},
        (cuspHoroball P c κ.1 T).indicator (fun z ↦ ‖bergmanDiag P k φ c y.out.1 z‖ₑ) z
        ∂(hilbertQuotMeasure P 𝔫 c) :=
    lintegral_tsum fun y ↦ (Measurable.tsum fun κ : {κ : P1Cusp F // y.out.1 • κ ≠ κ} ↦
      (hmeas_diag y.out.1).eNorm.indicator (hmeas_horo κ.1)).aemeasurable
  refine (h1a.trans_eq (h1b.symm.trans (lintegral_congr h_swap))).trans_eq ?_
  have h_eq_orb (z : HilbertHalfSpace F) : (∑' κ : P1Cusp F, cuspOffDiag P k 𝔫 φ c T κ z) =
      ∑' ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F),
        ∑' κ' : MulAction.orbit (projGamma P 𝔫 c) ω.out, cuspOffDiag P k 𝔫 φ c T κ'.1 z := by
    rw [← (orbitSigmaEquiv (projGamma P 𝔫 c) (P1Cusp F)).tsum_eq, tsum_sigma']; rfl
  have h2_tsum : ∫⁻ z, ∑' ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F),
        ∑' κ' : MulAction.orbit (projGamma P 𝔫 c) ω.out, cuspOffDiag P k 𝔫 φ c T κ'.1 z
        ∂(hilbertQuotMeasure P 𝔫 c) =
      ∑' ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F),
        ∫⁻ z, ∑' κ' : MulAction.orbit (projGamma P 𝔫 c) ω.out, cuspOffDiag P k 𝔫 φ c T κ'.1 z
        ∂(hilbertQuotMeasure P 𝔫 c) :=
    lintegral_tsum fun ω ↦ (Measurable.tsum fun κ' : MulAction.orbit (projGamma P 𝔫 c) ω.out ↦
      hmeas_goff κ'.1).aemeasurable
  rw [lintegral_congr h_eq_orb, h2_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [lintegral_projGamma_orbit_eq_stabilizer P 𝔫 c hmeas_goff (cuspOffDiag_smul P 𝔫 hZ hφ c T) ω.out,
    show ω.out = cuspOfBottomRow (σ_of ω) from (hσ_cusp ω).symm, ← lintegral_indicator (hmeas_horo _)]
  refine lintegral_congr fun z ↦ ?_
  let e_fix : {y : GL2PlusQuot 𝔫 // y.out.1 • cuspOfBottomRow (σ_of ω) ≠ cuspOfBottomRow (σ_of ω)} ≃
      {y : GL2PlusQuot 𝔫 // (σ_of ω * y.out.1 * (σ_of ω)⁻¹).1 1 0 ≠ 0} :=
    ⟨fun y ↦ ⟨y.1, mt (cuspOfBottomRow_fixed_iff (σ_of ω) y.1.out.1).mpr y.2⟩,
     fun y ↦ ⟨y.1, mt (cuspOfBottomRow_fixed_iff (σ_of ω) y.1.out.1).mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  dsimp only [cuspOffDiag]
  by_cases hz : z ∈ cuspHoroball P c (cuspOfBottomRow (σ_of ω)) T
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact e_fix.tsum_eq (fun y : {y : GL2PlusQuot 𝔫 // (σ_of ω * y.out.1 * (σ_of ω)⁻¹).1 1 0 ≠ 0} ↦
      ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

private lemma tendsto_truncated_bergman_hyperbolic_zero_at (P : PolarizationData F)
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F) :
    Tendsto (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T,
      bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c))
      atTop (nhds 0) := by
  have : Countable (GL2PlusQuot 𝔫) := countable_gl2PlusQuot 𝔫
  let μ : Measure (HilbertHalfSpace F) := hilbertQuotMeasure P 𝔫 c
  have : IsFiniteMeasure μ := isFiniteMeasure_quotMeasureAt
    (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
    (isCompact_level1 F 𝔫.1) (componentRep P c)
  have : Finite (MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F)) := finite_cuspOrbits P 𝔫 c
  have : Fintype (MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F)) := Fintype.ofFinite _
  let σ_of (ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F)) : GL (Fin 2) F :=
    (exists_gl2Plus_cuspOfBottomRow ω.out).choose
  have hσ_plus (ω) : σ_of ω ∈ GL2Plus F := (exists_gl2Plus_cuspOfBottomRow ω.out).choose_spec.1
  have hσ_cusp (ω) : cuspOfBottomRow (σ_of ω) = ω.out := (exists_gl2Plus_cuspOfBottomRow ω.out).choose_spec.2
  let tailBound (T : ℝ) (ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F)) : ℝ≥0∞ :=
    ∫⁻ z in cuspHoroball P c (cuspOfBottomRow (σ_of ω)) T,
      (∑' y : {y : GL2PlusQuot 𝔫 // (σ_of ω * y.out.1 * (σ_of ω)⁻¹).1 1 0 ≠ 0}, ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
      ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow (σ_of ω))))
  have h_tail_real : Tendsto (fun T : ℝ ↦ (∑ ω, tailBound T ω).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ ∑ ω, tailBound T ω) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∑ _ω : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F), 0 by simp]
      exact tendsto_sum_univ fun ω ↦ tendsto_lintegral_cuspHoroball_offDiag_zero P hk 𝔫 hφ c (hσ_plus ω)
    simpa [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ)).mono fun T hT ↦ ?_)
    h_tail_real)
  have h_sum_tail_lt : ∑ ω, tailBound T ω < ⊤ :=
    ENNReal.sum_lt_top.mpr fun ω _ ↦ lintegral_cuspHoroball_offDiag_lt_top P hk 𝔫 hφ c (hσ_plus ω) hT
  have hmeas_diag (γ : GL (Fin 2) F) : Measurable (bergmanDiag P k φ c γ) :=
    (continuous_const.mul (continuous_bergmanDiagArch k γ)).measurable
  have hmeas_hyp (y : GL2PlusQuot 𝔫) : Measurable (hypIntegrand P k 𝔫 φ c y) := by
    by_cases hy : IsHyperbolicGL2 y.out.1
    · have : hypIntegrand P k 𝔫 φ c y = bergmanDiag P k φ c y.out.1 := funext fun z ↦ by simp [hypIntegrand, hy]
      rw [this]; exact hmeas_diag y.out.1
    · have : hypIntegrand P k 𝔫 φ c y = fun _ ↦ 0 := funext fun z ↦ by simp [hypIntegrand, hy]
      rw [this]; exact measurable_const
  have hsumm_norm (z : HilbertHalfSpace F) : Summable fun y : GL2PlusQuot 𝔫 ↦ ‖bergmanDiag P k φ c y.out.1 z‖ :=
    ((summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z).mul_right ‖((prodIm z) ^ k : ℂ)‖).congr
      fun y ↦ by simp only [bergmanDiag, bergmanDiagArch, norm_mul]; ring
  let f_S (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : ℂ := (siegelTruncSet P c T).indicator (hypIntegrand P k 𝔫 φ c y) z
  let f_H (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : ℂ := (hypTruncDomain P c y.out.1 T).indicator (hypIntegrand P k 𝔫 φ c y) z
  let f_D (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : ℂ :=
    (hypTruncDomain P c y.out.1 T \ siegelTruncSet P c T).indicator (hypIntegrand P k 𝔫 φ c y) z
  have hmeas_S (y) : Measurable (f_S y) := (hmeas_hyp y).indicator (measurableSet_siegelTruncSet P c T)
  have hmeas_H (y) : Measurable (f_H y) := (hmeas_hyp y).indicator (measurableSet_hypTruncDomain P c y.out.1 T)
  have hmeas_D (y) : Measurable (f_D y) :=
    (hmeas_hyp y).indicator ((measurableSet_hypTruncDomain P c y.out.1 T).diff (measurableSet_siegelTruncSet P c T))
  have h_pt_eq (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : f_S y z = f_H y z - f_D y z := by
    by_cases hzB : z ∈ siegelTruncSet P c T
    · have hzA : z ∈ hypTruncDomain P c y.out.1 T := fun κ _ ↦ hzB κ.out.1.1 κ.out.1.2 κ.out.2
      simp [f_S, f_H, f_D, hzA, hzB]
    · by_cases hzA : z ∈ hypTruncDomain P c y.out.1 T <;> simp [f_S, f_H, f_D, hzA, hzB]
  have h_sum_fD_le : ∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ ≤ ∑ ω, tailBound T ω :=
    lintegral_hypDiff_le_cusps P 𝔫 hZ hφ c T σ_of hσ_cusp
  have h_sum_fD_lt : ∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ < ⊤ := h_sum_fD_le.trans_lt h_sum_tail_lt
  obtain ⟨M, -, hM⟩ := bergmanDiag_norm_bound_siegelTruncSet P hk 𝔫 hφ c T
  have h_sum_fS_lt : ∑' y, ∫⁻ z, ‖f_S y z‖ₑ ∂μ < ⊤ := by
    have h_pt_S (z : HilbertHalfSpace F) :
        (∑' y : GL2PlusQuot 𝔫, ‖f_S y z‖ₑ) ≤ (siegelTruncSet P c T).indicator (fun _ ↦ ENNReal.ofReal M) z := by
      by_cases hz : z ∈ siegelTruncSet P c T
      · rw [Set.indicator_of_mem hz]
        calc ∑' y, ‖f_S y z‖ₑ ≤ ∑' y : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c y.out.1 z‖ₑ := tsum_le_tsum fun y ↦ by
              dsimp only [f_S]; rw [Set.indicator_of_mem hz]; dsimp only [hypIntegrand]
              by_cases hy : IsHyperbolicGL2 y.out.1 <;> simp [hy]
          _ = ENNReal.ofReal (∑' y : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c y.out.1 z‖) := by
              simp_rw [← ofReal_norm]; exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hsumm_norm z)).symm
          _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hM z hz)
      · simp only [f_S, Set.indicator_of_notMem hz, eNorm_zero, tsum_zero, zero_le]
    rw [← lintegral_tsum fun y ↦ (hmeas_S y).eNorm.aemeasurable]
    calc ∫⁻ z, ∑' y, ‖f_S y z‖ₑ ∂μ ≤ ∫⁻ z, (siegelTruncSet P c T).indicator (fun _ ↦ ENNReal.ofReal M) z ∂μ := lintegral_mono h_pt_S
      _ = ENNReal.ofReal M * μ (siegelTruncSet P c T) := by rw [lintegral_indicator (measurableSet_siegelTruncSet P c T), setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have h_sum_fH_lt : ∑' y, ∫⁻ z, ‖f_H y z‖ₑ ∂μ < ⊤ := by
    have h_le_y (y : GL2PlusQuot 𝔫) : ∫⁻ z, ‖f_H y z‖ₑ ∂μ ≤ ∫⁻ z, ‖f_S y z‖ₑ ∂μ + ∫⁻ z, ‖f_D y z‖ₑ ∂μ := by
      rw [← lintegral_add_left (hmeas_S y).eNorm]
      exact lintegral_mono fun z ↦ by
        have : f_H y z = f_S y z + f_D y z := by rw [h_pt_eq]; ring
        rw [this]; exact eNorm_add_le _ _
    calc ∑' y, ∫⁻ z, ‖f_H y z‖ₑ ∂μ ≤ ∑' y, (∫⁻ z, ‖f_S y z‖ₑ ∂μ + ∫⁻ z, ‖f_D y z‖ₑ ∂μ) := tsum_le_tsum h_le_y
      _ = (∑' y, ∫⁻ z, ‖f_S y z‖ₑ ∂μ) + (∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ) := CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h_sum_fS_lt, h_sum_fD_lt⟩
  let e_orb := orbitSigmaEquiv (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)
  have h_orb_H (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) :
      ∫ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, f_H w.1 z) ∂μ = 0 := by
    have hlt_w := lintegral_tsum (μ := μ) fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ (hmeas_H w.1).eNorm.aemeasurable
    have h_orb_lt : ∫⁻ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ‖f_H w.1 z‖ₑ) ∂μ < ⊤ :=
      hlt_w ▸ (tsum_comp_le_tsum_of_injective Subtype.coe_injective (fun y ↦ ∫⁻ z, ‖f_H y z‖ₑ ∂μ)).trans_lt h_sum_fH_lt
    have hfH_inv : ∀ (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F), f_H (δ • y) (δ • z) = f_H y z :=
      fun δ y z ↦ by
        dsimp only [f_H]; by_cases hz : z ∈ hypTruncDomain P c y.out.1 T
        · rw [Set.indicator_of_mem ((hypTruncDomain_smul_iff P 𝔫 c δ y T z).mpr hz), Set.indicator_of_mem hz, hypIntegrand_smul P 𝔫 hZ hφ c δ y z]
        · rw [Set.indicator_of_notMem (mt (hypTruncDomain_smul_iff P 𝔫 c δ y T z).mp hz), Set.indicator_of_notMem hz]
    rw [(integral_projGamma_orbit_eq_stabilizer P 𝔫 c hmeas_H hfH_inv o.out (Or.inl h_orb_lt)).2.2.2]
    by_cases hy : IsHyperbolicGL2 o.out.out.1
    · have h_eq_ind : f_H o.out = (hypTruncDomain P c o.out.out.1 T).indicator (bergmanDiag P k φ c o.out.out.1) :=
        funext fun z ↦ by by_cases hz : z ∈ hypTruncDomain P c o.out.out.1 T <;> simp [f_H, hypIntegrand, hy, hz]
      rw [h_eq_ind, integral_indicator (measurableSet_hypTruncDomain P c o.out.out.1 T)]
      exact integral_hypTruncDomain_eq_zero P hg hk 𝔫 hZ hφ c o.out hy hT
    · rw [show f_H o.out = 0 from funext fun z ↦ by simp [f_H, hypIntegrand, hy]]; simp
  have hsumm_int_S : Summable fun y ↦ ∫ z, f_S y z ∂μ :=
    Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_S y)).trans_lt h_sum_fS_lt).ne
  have hsumm_int_D : Summable fun y ↦ ∫ z, f_D y z ∂μ :=
    Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_D y)).trans_lt h_sum_fD_lt).ne
  have hsumm_int_H : Summable fun y ↦ ∫ z, f_H y z ∂μ :=
    Summable.of_eNorm ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_H y)).trans_lt h_sum_fH_lt).ne
  have h_orb_rel (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) :
      ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ∫ z, f_S w.1 z ∂μ =
        - ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ∫ z, f_D w.1 z ∂μ := by
    have hinj : Function.Injective (fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ w.1) := Subtype.coe_injective
    have hfinH_lt : (∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ∫⁻ z, ‖f_H w.1 z‖ₑ ∂μ) < ⊤ :=
      (tsum_comp_le_tsum_of_injective hinj (fun y ↦ ∫⁻ z, ‖f_H y z‖ₑ ∂μ)).trans_lt h_sum_fH_lt
    have hintH := integral_tsum (μ := μ)
      (fun w : MulAction.orbit (projGamma P 𝔫 c) o.out ↦ (hmeas_H w.1).aestronglyMeasurable) hfinH_lt.ne
    have h_eq_w (w : MulAction.orbit (projGamma P 𝔫 c) o.out) :
        ∫ z, f_S w.1 z ∂μ = (∫ z, f_H w.1 z ∂μ) - ∫ z, f_D w.1 z ∂μ := by
      have hH_w : Integrable (f_H w.1) μ :=
        ⟨(hmeas_H w.1).aestronglyMeasurable,
          (le_tsum (fun y ↦ ∫⁻ z, ‖f_H y z‖ₑ ∂μ) w.1).trans_lt h_sum_fH_lt⟩
      have hD_w : Integrable (f_D w.1) μ :=
        ⟨(hmeas_D w.1).aestronglyMeasurable,
          (le_tsum (fun y ↦ ∫⁻ z, ‖f_D y z‖ₑ ∂μ) w.1).trans_lt h_sum_fD_lt⟩
      simp_rw [h_pt_eq w.1]; exact integral_sub hH_w hD_w
    simp_rw [h_eq_w]
    have hsub := (hsumm_int_H.comp_injective hinj).tsum_sub (hsumm_int_D.comp_injective hinj)
    dsimp only [Function.comp_apply] at hsub
    rw [hsub, ← hintH, h_orb_H o, zero_sub]
  have h_ker_eq (z : HilbertHalfSpace F) :
      (siegelTruncSet P c T).indicator (fun z ↦ bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ)) z =
        ∑' y : GL2PlusQuot 𝔫, f_S y z := by
    by_cases hz : z ∈ siegelTruncSet P c T
    · rw [Set.indicator_of_mem hz]
      have hsumm_raw : Summable fun γ : GL2PlusQuot 𝔫 ↦ if IsHyperbolicGL2 γ.out.1 then
          φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
            bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z) else 0 :=
        (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z).of_norm_bounded fun γ ↦ by
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
      dsimp only [bergmanPoincareKernelOn]; rw [← hsumm_raw.tsum_mul_right]
      refine tsum_congr fun y ↦ ?_
      dsimp only [f_S]; rw [Set.indicator_of_mem hz]; dsimp only [hypIntegrand, bergmanDiag, bergmanDiagArch]
      split_ifs <;> ring
    · rw [Set.indicator_of_notMem hz]; simp only [f_S, Set.indicator_of_notMem hz, tsum_zero]
  have h_I_eq : ∫ z in siegelTruncSet P c T, bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) ∂μ =
      - ∑' y, ∫ z, f_D y z ∂μ := by
    have hintS_all := integral_tsum (μ := μ) (fun y : GL2PlusQuot 𝔫 ↦ (hmeas_S y).aestronglyMeasurable) h_sum_fS_lt.ne
    rw [← integral_indicator (measurableSet_siegelTruncSet P c T)]; simp_rw [h_ker_eq]
    have hS_sig := (hsumm_int_S.comp_injective e_orb.injective).tsum_sigma'
      (fun _ ↦ (hsumm_int_S.comp_injective e_orb.injective).comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    have hD_sig := (hsumm_int_D.comp_injective e_orb.injective).tsum_sigma'
      (fun _ ↦ (hsumm_int_D.comp_injective e_orb.injective).comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    dsimp only [Function.comp_apply] at hS_sig hD_sig
    have he_orb (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫))
        (w : MulAction.orbit (projGamma P 𝔫 c) o.out) : e_orb ⟨o, w⟩ = w.1 := rfl
    rw [hintS_all, ← e_orb.tsum_eq, hS_sig]
    simp_rw [he_orb, h_orb_rel]
    rw [tsum_neg]
    congr 1
    calc (∑' o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫),
            ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ∫ z, f_D w.1 z ∂μ)
        = ∑' o, ∑' w, ∫ z, f_D (e_orb ⟨o, w⟩) z ∂μ := by simp_rw [he_orb]
      _ = ∑' p, ∫ z, f_D (e_orb p) z ∂μ := hD_sig.symm
      _ = ∑' y, ∫ z, f_D y z ∂μ := e_orb.tsum_eq (fun y ↦ ∫ z, f_D y z ∂μ)
  have h_enorm_le : ‖∫ z in siegelTruncSet P c T, bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) ∂μ‖ₑ ≤
      ∑ ω, tailBound T ω := by
    rw [h_I_eq, eNorm_neg]
    calc ‖∑' y, ∫ z, f_D y z ∂μ‖ₑ ≤ ∑' y, ‖∫ z, f_D y z ∂μ‖ₑ := eNorm_tsum_le_tsum_eNorm
      _ ≤ ∑' y, ∫⁻ z, ‖f_D y z‖ₑ ∂μ := tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (f_D y)
      _ ≤ ∑ ω, tailBound T ω := h_sum_fD_le
  simpa [ofReal_norm] using ENNReal.toReal_mono h_sum_tail_lt.ne h_enorm_le

/-- For `[F : ℚ] ≥ 2` and `k ≥ 3`, the `F`-split hyperbolic contribution to the truncated diagonal
Bergman integral over `siegelTruncSet P c T` vanishes as `T → ∞`. -/
theorem tendsto_truncated_bergman_hyperbolic_zero (P : PolarizationData F)
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
      atTop (nhds 0) := by
  have : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  simp_rw [tsum_fintype]
  rw [show (0 : ℂ) = ∑ _c : NarrowClassGroup F, (0 : ℂ) by simp]
  exact tendsto_sum_univ fun c ↦ tendsto_truncated_bergman_hyperbolic_zero_at P hg hk 𝔫 hZ hφ c

end Lib.HilbertGalois
