module

public import Lib.HilbertGalois.Quaternion.IndefQuotMeasure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def indefQuotMeasure (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic)
    (q : IndefDoubleCoset D τ₀ K) : Measure UpperHalfPlane :=
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  let _ : MeasurableSpace (indefProjGamma D τ₀ K q.out) := ⊤
  (Measure.count : Measure (indefProjGamma D τ₀ K q.out)).cutoffMeasure volume

lemma hasOrbitCutoff_indefProjGamma (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) :
    let _ := indefProjGammaAction D τ₀ hsplit K q.out
    let _ : MeasurableSpace (indefProjGamma D τ₀ K q.out) := ⊤
    HasOrbitCutoff (Measure.count : Measure (indefProjGamma D τ₀ K q.out)) UpperHalfPlane := by
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  let _ : TopologicalSpace (indefProjGamma D τ₀ K q.out) := ⊥
  have : DiscreteTopology (indefProjGamma D τ₀ K q.out) := ⟨rfl⟩
  let _ : MeasurableSpace (indefProjGamma D τ₀ K q.out) := ⊤
  have : Countable (indefProjGamma D τ₀ K q.out) := countable_indefProjGamma D τ₀ K q.out
  have : MeasurableSMul₂ (indefProjGamma D τ₀ K q.out) UpperHalfPlane :=
    ⟨measurable_from_prod_countable_right fun δ ↦ by
      have hact : (fun z : UpperHalfPlane ↦ δ • z) = fun z ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z :=
        funext fun z ↦ (indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1
      change Measurable fun z : UpperHalfPlane ↦ δ • z
      rw [hact]; exact (continuous_const_smul _).measurable⟩
  have : ProperSMul (indefProjGamma D τ₀ K q.out) UpperHalfPlane :=
    properSMul_indefProjGamma D τ₀ hsplit hcurve hg K hopen hcpt q
  exact MeasureTheory.hasOrbitCutoff_of_properSMul

lemma orbitMeasure_unfold_uhp (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) {G : UpperHalfPlane → ℂ} (hG : Integrable G volume) :
    Integrable (fun z : UpperHalfPlane ↦
        ∑' δ : indefProjGamma D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z))
      (indefQuotMeasure D τ₀ hsplit K q) ∧
      (∀ᵐ z ∂(indefQuotMeasure D τ₀ hsplit K q),
        Summable fun δ : indefProjGamma D τ₀ K q.out ↦ G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∧
      ∫ z : UpperHalfPlane,
          (∑' δ : indefProjGamma D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z))
        ∂(indefQuotMeasure D τ₀ hsplit K q) =
      ∫ z : UpperHalfPlane, G z ∂volume := by
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  let _ : MeasurableSpace (indefProjGamma D τ₀ K q.out) := ⊤
  have : Countable (indefProjGamma D τ₀ K q.out) := countable_indefProjGamma D τ₀ K q.out
  have : MeasurableSMul₂ (indefProjGamma D τ₀ K q.out) UpperHalfPlane :=
    ⟨measurable_from_prod_countable_right fun δ ↦ by
      have hact : (fun z : UpperHalfPlane ↦ δ • z) = fun z ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z :=
        funext fun z ↦ (indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1
      change Measurable fun z : UpperHalfPlane ↦ δ • z
      rw [hact]; exact (continuous_const_smul _).measurable⟩
  have : SMulInvariantMeasure (indefProjGamma D τ₀ K q.out) UpperHalfPlane volume :=
    ⟨fun δ s hs ↦ by
      have hpre : (fun z : UpperHalfPlane ↦ δ • z) ⁻¹' s =
          (fun z : UpperHalfPlane ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z) ⁻¹' s := by
        ext z; simp [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]
      rw [hpre]
      exact (measurePreserving_smul (D.toGL2Real τ₀ hsplit δ.out.1.1) volume).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (Measure.count : Measure (indefProjGamma D τ₀ K q.out)) UpperHalfPlane :=
    hasOrbitCutoff_indefProjGamma D τ₀ hsplit hcurve hg K hopen hcpt q
  have : SFinite (indefQuotMeasure D τ₀ hsplit K q) :=
    inferInstanceAs (SFinite (Measure.cutoffMeasure _ _))
  have hmp : MeasurePreserving (fun p : UpperHalfPlane × indefProjGamma D τ₀ K q.out ↦ p.2 • p.1)
      ((indefQuotMeasure D τ₀ hsplit K q).prod Measure.count) volume :=
    measurePreserving_cutoffMeasure
  have h_prod : Integrable (fun p : UpperHalfPlane × indefProjGamma D τ₀ K q.out ↦ G (p.2 • p.1))
      ((indefQuotMeasure D τ₀ hsplit K q).prod Measure.count) := hmp.integrable_comp_of_integrable hG
  have htsum_eq (z : UpperHalfPlane) :
      (∑' δ : indefProjGamma D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) =
        ∑' δ : indefProjGamma D τ₀ K q.out, G (δ • z) :=
    tsum_congr fun δ ↦ by rw [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]
  simp_rw [htsum_eq]
  refine ⟨integrable_tsum_of_integrable_prod_count h_prod, ?_, ?_⟩
  · filter_upwards [((integrable_prod_iff h_prod.aestronglyMeasurable).mp h_prod).1] with z hz
    exact ((hasSum_integral_count hz).summable).congr fun δ ↦ by
      rw [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]
  · rw [← integral_prod_count_eq_integral_tsum h_prod, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hG.aestronglyMeasurable)]

lemma isFiniteMeasure_indefQuotMeasure (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) :
    IsFiniteMeasure (indefQuotMeasure D τ₀ hsplit K q) := by
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  let _ : MeasurableSpace (indefProjGamma D τ₀ K q.out) := ⊤
  have : Countable (indefProjGamma D τ₀ K q.out) := countable_indefProjGamma D τ₀ K q.out
  have : MeasurableSMul₂ (indefProjGamma D τ₀ K q.out) UpperHalfPlane :=
    ⟨measurable_from_prod_countable_right fun δ ↦ by
      have hact : (fun z : UpperHalfPlane ↦ δ • z) = fun z ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z :=
        funext fun z ↦ (indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1
      change Measurable fun z : UpperHalfPlane ↦ δ • z
      rw [hact]; exact (continuous_const_smul _).measurable⟩
  have : SMulInvariantMeasure (indefProjGamma D τ₀ K q.out) UpperHalfPlane volume :=
    ⟨fun δ s hs ↦ by
      have hpre : (fun z : UpperHalfPlane ↦ δ • z) ⁻¹' s =
          (fun z : UpperHalfPlane ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z) ⁻¹' s := by
        ext z; simp [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]
      rw [hpre]
      exact (measurePreserving_smul (D.toGL2Real τ₀ hsplit δ.out.1.1) volume).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (Measure.count : Measure (indefProjGamma D τ₀ K q.out)) UpperHalfPlane :=
    hasOrbitCutoff_indefProjGamma D τ₀ hsplit hcurve hg K hopen hcpt q
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt q.out
  let E : Set (UpperHalfPlane × indefProjGamma D τ₀ K q.out) := (fun p ↦ p.2 • p.1) ⁻¹' C
  have h_one_le (z : UpperHalfPlane) : 1 ≤ Measure.count (Prod.mk z ⁻¹' E) := by
    obtain ⟨γ, hγ, hzC⟩ := hC_cov z
    let δ : indefProjGamma D τ₀ K q.out := QuotientGroup.mk ⟨γ, hγ⟩
    have hδz : δ • z ∈ C := by change (D.toGL2Real τ₀ hsplit γ.1) • z ∈ C; exact hzC
    exact (Measure.count_singleton δ).symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hδz))
  refine ⟨?_⟩
  calc indefQuotMeasure D τ₀ hsplit K q Set.univ
      = ∫⁻ _, 1 ∂(indefQuotMeasure D τ₀ hsplit K q) := lintegral_one.symm
    _ ≤ ∫⁻ z, Measure.count (Prod.mk z ⁻¹' E) ∂(indefQuotMeasure D τ₀ hsplit K q) := lintegral_mono h_one_le
    _ = ((indefQuotMeasure D τ₀ hsplit K q).prod Measure.count) E :=
        (Measure.prod_apply (hC_cpt.measurableSet.preimage (by fun_prop))).symm
    _ ≤ volume C := (measurePreserving_cutoffMeasure
        (ν := (Measure.count : Measure (indefProjGamma D τ₀ K q.out))) (μ := volume)).measure_preimage_le C
    _ < ⊤ := hC_cpt.measure_lt_top

lemma indefQuotMeasure_pos_of_isOpen (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) {s : Set UpperHalfPlane} (hs : IsOpen s) (hne : s.Nonempty)
    (hinv : ∀ γ ∈ D.indefCosetStab τ₀ K q.out, ∀ z ∈ s, (D.toGL2Real τ₀ hsplit γ.1) • z ∈ s) :
    0 < indefQuotMeasure D τ₀ hsplit K q s := by
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  let _ : MeasurableSpace (indefProjGamma D τ₀ K q.out) := ⊤
  have : Countable (indefProjGamma D τ₀ K q.out) := countable_indefProjGamma D τ₀ K q.out
  have : MeasurableSMul₂ (indefProjGamma D τ₀ K q.out) UpperHalfPlane :=
    ⟨measurable_from_prod_countable_right fun δ ↦ by
      have hact : (fun z : UpperHalfPlane ↦ δ • z) = fun z ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z :=
        funext fun z ↦ (indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1
      change Measurable fun z : UpperHalfPlane ↦ δ • z
      rw [hact]; exact (continuous_const_smul _).measurable⟩
  have : SMulInvariantMeasure (indefProjGamma D τ₀ K q.out) UpperHalfPlane volume :=
    ⟨fun δ s hs ↦ by
      have hpre : (fun z : UpperHalfPlane ↦ δ • z) ⁻¹' s =
          (fun z : UpperHalfPlane ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z) ⁻¹' s := by
        ext z; simp [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]
      rw [hpre]
      exact (measurePreserving_smul (D.toGL2Real τ₀ hsplit δ.out.1.1) volume).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (Measure.count : Measure (indefProjGamma D τ₀ K q.out)) UpperHalfPlane :=
    hasOrbitCutoff_indefProjGamma D τ₀ hsplit hcurve hg K hopen hcpt q
  have hvol_pos : 0 < volume s := by
    rw [UpperHalfPlane.volume_eq_lintegral]
    have himg_open : IsOpen (((↑) : UpperHalfPlane → ℂ) '' s) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap s hs
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hae := (lintegral_eq_zero_iff (by fun_prop)).mp h0
    have hpos_ae : ∀ᵐ z ∂(volume.restrict (((↑) : UpperHalfPlane → ℂ) '' s)),
        (0 : ENNReal) < (((1 / ‖z.im‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) := by
      filter_upwards [ae_restrict_mem himg_open.measurableSet] with z hz
      obtain ⟨τ, _, rfl⟩ := hz
      exact ENNReal.coe_pos.mpr (pow_pos (div_pos one_pos (nnNorm_pos.mpr τ.im_ne_zero)) 2)
    have hempty : volume (((↑) : UpperHalfPlane → ℂ) '' s) = 0 := by
      have hfalse : ∀ᵐ z ∂(volume.restrict (((↑) : UpperHalfPlane → ℂ) '' s)), False := by
        filter_upwards [hae, hpos_ae] with z hz0 hzp; exact hzp.ne' hz0
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact himg_open.measure_ne_zero volume (hne.image _) hempty
  have hinv' (δ : indefProjGamma D τ₀ K q.out) (z : UpperHalfPlane) (hz : z ∈ s) : δ • z ∈ s := by
    rw [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]; exact hinv δ.out.1 δ.out.2 z hz
  have hpre : (fun p : UpperHalfPlane × indefProjGamma D τ₀ K q.out ↦ p.2 • p.1) ⁻¹' s = s ×ˢ Set.univ := by
    ext ⟨z, δ⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    exact ⟨fun h ↦ by simpa using hinv' δ⁻¹ (δ • z) h, fun h ↦ hinv' δ z h⟩
  have hmp := measurePreserving_cutoffMeasure
    (ν := (Measure.count : Measure (indefProjGamma D τ₀ K q.out))) (μ := (volume : Measure UpperHalfPlane))
  have hvol_eq : volume s = indefQuotMeasure D τ₀ hsplit K q s * Measure.count (Set.univ : Set (indefProjGamma D τ₀ K q.out)) := by
    rw [← hmp.measure_preimage hs.nullMeasurableSet, hpre, Measure.prod_prod]; rfl
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; rw [h0, zero_mul] at hvol_eq
  exact hvol_pos.ne' hvol_eq

end Lib.HilbertGalois
