module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
import Lib.HilbertModularForms.Petersson.ProperAction
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Orbit unfolding on `HilbertHalfSpace F` modulo subgroups of `projGamma P 𝔫 c`

Round-6 shared helper skeleton:
* `quotMeasureSubgroup P 𝔫 c S`: cutoff measure of `S ≤ projGamma P 𝔫 c` on `HilbertHalfSpace F`.
* `lintegral_projGamma_orbit_eq_stabilizer` and `integral_projGamma_orbit_eq_stabilizer`:
  orbit-stabilizer unfolding on `HilbertHalfSpace F` (direct analogue of `OrbitSum.lean`).
* `lintegral_quotMeasureSubgroup_eq_setLIntegral` / `integral_quotMeasureSubgroup_eq_setIntegral`:
  fundamental-domain evaluation (with multiplicity `m ≠ 0`), specializing to finite stabilizers
  (`integral_quotMeasureSubgroup_of_finite`) and product-factor vanishing
  (`integral_quotMeasureSubgroup_eq_zero_of_prod_factor`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Quotient cutoff measure for a subgroup `S ≤ projGamma P 𝔫 c` acting on `HilbertHalfSpace F`. -/
def quotMeasureSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) :
    Measure (HilbertHalfSpace F) :=
  letI : MeasurableSpace S := ⊤
  (Measure.count : Measure S).cutoffMeasure volume

omit [NumberField.IsTotallyReal F] in
private theorem countable_subgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) : Countable S :=
  have : Countable (PGammaAt (K1 𝔫) (componentRep P c)) :=
    countable_PGammaAt (K1 𝔫) (componentRep P c)
  Function.Injective.countable ((projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective)

private theorem measurableSMul₂_subgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) :
    letI : MeasurableSpace S := ⊤
    MeasurableSMul₂ S (HilbertHalfSpace F) := by
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup P 𝔫 c S
  refine ⟨measurable_from_prod_countable_right fun s ↦ measurable_pi_iff.mpr fun w ↦ ?_⟩
  have hact : (fun z : HilbertHalfSpace F ↦ (s • z) w) =
      fun z ↦ toGLReal w (s.1.out.1) • z w := funext fun z ↦ by
    change (s.1 • z) w = _
    conv_lhs => rw [← QuotientGroup.out_eq' s.1]
    rfl
  change Measurable fun z : HilbertHalfSpace F ↦ (s • z) w
  rw [hact]
  exact (continuous_const_smul (toGLReal w s.1.out.1)).measurable.comp (measurable_pi_apply w)

private theorem smulInvariantMeasure_subgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) :
    SMulInvariantMeasure S (HilbertHalfSpace F) volume :=
  ⟨fun s t ht ↦ by
    have hpre : (s • ·) ⁻¹' t =
        ((projGammaEquivPGammaAt P 𝔫 c s.1).1 • ·) ⁻¹' t := by
      ext z
      change (s.1 • z ∈ t) ↔ ((projGammaEquivPGammaAt P 𝔫 c s.1).1 • z ∈ t)
      rw [← projGammaEquivPGammaAt_smul P 𝔫 c s.1 z]; rfl
    rw [hpre]
    exact (measurePreserving_smul_PGL2
      (projGammaEquivPGammaAt P 𝔫 c s.1).1).measure_preimage ht.nullMeasurableSet⟩

theorem hasOrbitCutoff_quotMeasureSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) :
    letI : MeasurableSpace S := ⊤
    HasOrbitCutoff (Measure.count : Measure S) (HilbertHalfSpace F) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup P 𝔫 c S
  have : MeasurableSMul₂ S (HilbertHalfSpace F) := measurableSMul₂_subgroup P 𝔫 c S
  let _ : TopologicalSpace (PGammaAt (K1 𝔫) (componentRep P c)) := ⊥
  have : DiscreteTopology (PGammaAt (K1 𝔫) (componentRep P c)) := ⟨rfl⟩
  have : ProperSMul (PGammaAt (K1 𝔫) (componentRep P c)) (HilbertHalfSpace F) :=
    properSMul_PGammaAt_of_isCompact (isCompact_level1 F 𝔫.1) (componentRep P c)
  let φ : S → PGammaAt (K1 𝔫) (componentRep P c) := fun s ↦ projGammaEquivPGammaAt P 𝔫 c s.1
  have hφ_inj : Function.Injective φ :=
    (projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective
  have : ContinuousSMul S (HilbertHalfSpace F) :=
    ⟨continuous_prod_of_discrete_left.mpr fun s ↦ by
      have hact : (fun z : HilbertHalfSpace F ↦ s • z) = fun z ↦ φ s • z :=
        funext fun z ↦ (projGammaEquivPGammaAt_smul P 𝔫 c s.1 z).symm
      rw [hact]
      exact continuous_const_smul (φ s)⟩
  have : ProperSMul S (HilbertHalfSpace F) :=
    properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr ⟨inferInstance, fun 𝒰 x₁ x₂ h ↦ by
      have h' : Tendsto (fun p : PGammaAt (K1 𝔫) (componentRep P c) × HilbertHalfSpace F ↦
          (p.1 • p.2, p.2)) (𝒰.map (Prod.map φ id)) (nhds (x₁, x₂)) := by
        rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
        exact h.congr fun ⟨s, z⟩ ↦ by
          change (s • z, z) = (φ s • z, z)
          simp only [φ, projGammaEquivPGammaAt_smul]; rfl
      obtain ⟨q, hq⟩ :=
        (properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mp ‹_›).2
          (𝒰.map (Prod.map φ id)) x₁ x₂ h'
      rw [nhds_discrete] at hq
      have hq1 : Prod.fst ⁻¹' ({q} : Set (PGammaAt (K1 𝔫) (componentRep P c))) ∈
          (𝒰.map (Prod.map φ id) : Ultrafilter _) := hq (Filter.mem_pure.mpr rfl)
      have hmem : {p : S × HilbertHalfSpace F | φ p.1 = q} ∈ 𝒰 := hq1
      obtain ⟨⟨s₀, _⟩, hs₀⟩ := 𝒰.nonempty_of_mem hmem
      refine ⟨s₀, ?_⟩
      rw [nhds_discrete]
      intro t ht
      rw [Filter.mem_pure] at ht
      rw [Filter.mem_map]
      exact Filter.mem_of_superset hmem fun p hp ↦ Set.mem_preimage.mpr (hφ_inj (hp.trans hs₀.symm) ▸ ht)⟩
  exact MeasureTheory.hasOrbitCutoff_of_properSMul

private theorem tsum_ite_smul_eq {Γ : Type*} [Group Γ] {Y : Type*} [MulAction Γ Y]
    {X : Type*} [MulAction Γ X] {β : X → ℝ≥0∞} (y : Y)
    (hβ : ∀ x : X, ∑' s : MulAction.stabilizer Γ y, β (s • x) = 1) (w : Y) (z : X) :
    ∑' δ : Γ, (if δ • w = y then β (δ • z) else 0) =
      if w ∈ MulAction.orbit Γ y then 1 else 0 := by
  classical
  split_ifs with hw
  · obtain ⟨γ', rfl⟩ := MulAction.mem_orbit_iff.mp hw
    let S := MulAction.stabilizer Γ y
    let b : Γ → ℝ≥0∞ := (S : Set Γ).indicator fun g ↦ β (g • (γ'⁻¹ • z))
    calc ∑' δ : Γ, (if δ • (γ' • y) = y then β (δ • z) else 0)
        = ∑' δ : Γ, (if (δ * γ') • y = y then β ((δ * γ') • (γ'⁻¹ • z)) else 0) := by
          refine tsum_congr fun δ ↦ ?_
          rw [mul_smul, mul_smul, smul_inv_smul]
      _ = ∑' δ : Γ, (if δ • y = y then β (δ • (γ'⁻¹ • z)) else 0) :=
          (Equiv.mulRight γ').tsum_eq (fun δ ↦ if δ • y = y then β (δ • (γ'⁻¹ • z)) else 0)
      _ = ∑' δ : Γ, b δ := by
          refine tsum_congr fun δ ↦ ?_
          have hmem : δ ∈ (S : Set Γ) ↔ δ • y = y := MulAction.mem_stabilizer_iff
          simp [b, Set.indicator, hmem]
      _ = ∑' s : S, β (s • (γ'⁻¹ • z)) := (tsum_subtype (S : Set Γ) _).symm
      _ = 1 := hβ _
  · have hzero (δ : Γ) : (if δ • w = y then β (δ • z) else 0) = 0 := by
      split_ifs with h
      · exact absurd (MulAction.mem_orbit_iff.mpr ⟨δ⁻¹, by rw [← h, inv_smul_smul]⟩) hw
      · rfl
    simp [hzero]

/-- Nonnegative orbit unfolding on `HilbertHalfSpace F` along `projGamma P 𝔫 c`. -/
theorem lintegral_projGamma_orbit_eq_stabilizer (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {Y : Type*} [Countable Y] [MulAction (projGamma P 𝔫 c) Y]
    {g : Y → HilbertHalfSpace F → ℝ≥0∞} (hg : ∀ y, Measurable (g y))
    (hg_inv : ∀ (δ : projGamma P 𝔫 c) y z, g (δ • y) (δ • z) = g y z) (y : Y) :
    ∫⁻ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) y, g w.1 z) ∂(hilbertQuotMeasure P 𝔫 c) =
      ∫⁻ z, g y z ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y)) := by
  classical
  let Γ := projGamma P 𝔫 c
  let S := MulAction.stabilizer Γ y
  let _ : MeasurableSpace S := ⊤
  have : HasOrbitCutoff (Measure.count : Measure S) (HilbertHalfSpace F) :=
    hasOrbitCutoff_quotMeasureSubgroup P 𝔫 c S
  let β : HilbertHalfSpace F → ℝ≥0∞ := (Measure.count : Measure S).orbitCutoff
  have hβ_cut : IsOrbitCutoff (Measure.count : Measure S) β :=
    Measure.isOrbitCutoff_orbitCutoff (Measure.count : Measure S)
  have hβ := isOrbitCutoff_count_iff.1 hβ_cut
  have h_sum (z : HilbertHalfSpace F) :
      ∑' δ : Γ, β (δ • z) * g y (δ • z) = ∑' w : MulAction.orbit Γ y, g w.1 z := by
    have h_term (δ : Γ) :
        β (δ • z) * g y (δ • z) = ∑' w : Y, (if δ • w = y then β (δ • z) else 0) * g w z := by
      rw [tsum_eq_single (δ⁻¹ • y)]
      · simp [smul_inv_smul, ← hg_inv δ (δ⁻¹ • y) z]
      · intro w hw
        have hne : δ • w ≠ y := fun h ↦ hw (by rw [← h, inv_smul_smul])
        simp [hne]
    simp_rw [h_term]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, tsum_ite_smul_eq y hβ.2 _ z]
    rw [tsum_subtype (MulAction.orbit Γ y) (fun w ↦ g w z)]
    refine tsum_congr fun w ↦ by by_cases hw : w ∈ MulAction.orbit Γ y <;> simp [hw, Set.indicator]
  let Γ' := PGammaAt (K1 𝔫) (componentRep P c)
  let _ : MeasurableSpace Γ' := ⊤
  have : Countable Γ' := countable_PGammaAt (K1 𝔫) (componentRep P c)
  have : MeasurableSMul₂ Γ' (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨γ, _, hγ⟩ := q.2; refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w γ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hγ, pgl2Mk_smul, HilbertModularForms.smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w γ)).measurable.comp (measurable_pi_apply w)⟩
  have : SMulInvariantMeasure Γ' (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (Measure.count : Measure Γ') (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact (isCompact_level1 F 𝔫.1) (componentRep P c)
  let e := projGammaEquivPGammaAt P 𝔫 c
  calc ∫⁻ z, (∑' w : MulAction.orbit Γ y, g w.1 z) ∂(hilbertQuotMeasure P 𝔫 c)
      = ∫⁻ z, ∫⁻ q : Γ', (fun x ↦ β x * g y x) (q • z) ∂Measure.count
          ∂((Measure.count : Measure Γ').cutoffMeasure volume) := by
          refine lintegral_congr fun z ↦ ?_
          rw [lintegral_count, ← h_sum z, ← e.toEquiv.tsum_eq (fun q : Γ' ↦ β (q • z) * g y (q • z))]
          exact tsum_congr fun δ ↦ by
            change β (δ • z) * g y (δ • z) = β (e δ • z) * g y (e δ • z)
            rw [projGammaEquivPGammaAt_smul]
    _ = ∫⁻ x, β x * g y x ∂volume :=
          lintegral_cutoffMeasure_lintegral (hβ.1.mul (hg y))
    _ = ∫⁻ x, g y x ∂(quotMeasureSubgroup P 𝔫 c S) := by
          rw [quotMeasureSubgroup, Measure.cutoffMeasure_def,
            lintegral_withDensity_eq_lintegral_mul _ hβ.1 (hg y)]
          rfl

/-- Bochner orbit unfolding on `HilbertHalfSpace F` along `projGamma P 𝔫 c`. -/
theorem integral_projGamma_orbit_eq_stabilizer (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {Y : Type*} [Countable Y] [MulAction (projGamma P 𝔫 c) Y]
    {f : Y → HilbertHalfSpace F → ℂ} (hf : ∀ y, Measurable (f y))
    (hf_inv : ∀ (δ : projGamma P 𝔫 c) y z, f (δ • y) (δ • z) = f y z) (y : Y)
    (h_fin : ∫⁻ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) y, ‖f w.1 z‖ₑ)
        ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ ∨
      Integrable (f y) (quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y))) :
    (∫⁻ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) y, ‖f w.1 z‖ₑ)
        ∂(hilbertQuotMeasure P 𝔫 c) < ⊤) ∧
      Integrable (fun z ↦ ∑' w : MulAction.orbit (projGamma P 𝔫 c) y, f w.1 z)
        (hilbertQuotMeasure P 𝔫 c) ∧
      Integrable (f y) (quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y)) ∧
      ∫ z, (∑' w : MulAction.orbit (projGamma P 𝔫 c) y, f w.1 z) ∂(hilbertQuotMeasure P 𝔫 c) =
        ∫ z, f y z ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y)) := by
  let Γ := projGamma P 𝔫 c
  let S := MulAction.stabilizer Γ y
  have h_unfold (φ : ℂ → ℝ≥0∞) (hφ : Measurable φ) :
      ∫⁻ z, (∑' w : MulAction.orbit Γ y, φ (f w.1 z)) ∂(hilbertQuotMeasure P 𝔫 c) =
        ∫⁻ z, φ (f y z) ∂(quotMeasureSubgroup P 𝔫 c S) :=
    lintegral_projGamma_orbit_eq_stabilizer P 𝔫 c (fun w ↦ hφ.comp (hf w))
      (fun δ w z ↦ by simp [hf_inv]) y
  have h_norm := h_unfold (‖·‖ₑ) measurable_eNorm
  have h_orbit_fin : ∫⁻ z, (∑' w : MulAction.orbit Γ y, ‖f w.1 z‖ₑ) ∂(hilbertQuotMeasure P 𝔫 c) < ⊤ := by
    rcases h_fin with h | h
    · exact h
    · rw [h_norm]; exact h.hasFiniteIntegral
  have h_int_y : Integrable (f y) (quotMeasureSubgroup P 𝔫 c S) :=
    ⟨(hf y).aestronglyMeasurable, by rw [HasFiniteIntegral, ← h_norm]; exact h_orbit_fin⟩
  let _ : MeasurableSpace (MulAction.orbit Γ y) := ⊤
  have h_meas : Measurable fun p : HilbertHalfSpace F × MulAction.orbit Γ y ↦ f p.2.1 p.1 :=
    measurable_from_prod_countable_left fun w ↦ hf w.1
  have : SFinite (hilbertQuotMeasure P 𝔫 c) := by
    let _ : MeasurableSpace (PGammaAt (K1 𝔫) (componentRep P c)) := ⊤
    unfold hilbertQuotMeasure quotMeasureAt
    infer_instance
  have h_dist : ProbabilityTheory.IdentDistrib
      (fun p : HilbertHalfSpace F × MulAction.orbit Γ y ↦ f p.2.1 p.1) (f y)
      ((hilbertQuotMeasure P 𝔫 c).prod Measure.count) (quotMeasureSubgroup P 𝔫 c S) := by
    refine ⟨h_meas.aemeasurable, (hf y).aemeasurable, Measure.ext_of_lintegral _ fun φ hφ ↦ ?_⟩
    rw [lintegral_map hφ h_meas, lintegral_map hφ (hf y),
      lintegral_prod (fun p : HilbertHalfSpace F × MulAction.orbit Γ y ↦ φ (f p.2.1 p.1))
        (hφ.comp h_meas).aemeasurable]
    simpa only [lintegral_count] using h_unfold φ hφ
  have h_prod_int : Integrable (fun p : HilbertHalfSpace F × MulAction.orbit Γ y ↦ f p.2.1 p.1)
      ((hilbertQuotMeasure P 𝔫 c).prod Measure.count) :=
    h_dist.integrable_iff.2 h_int_y
  refine ⟨h_orbit_fin, integrable_tsum_of_integrable_prod_count h_prod_int, h_int_y, ?_⟩
  rw [← integral_prod_count_eq_integral_tsum h_prod_int, h_dist.integral_eq]

/-- Evaluating `lintegral` against `quotMeasureSubgroup` using a measurable `m`-to-1 cover `D`. -/
theorem lintegral_quotMeasureSubgroup_eq_setLIntegral (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c))
    {D : Set (HilbertHalfSpace F)} (hD : MeasurableSet D) {m : ℕ} (hm : m ≠ 0)
    (hcov : ∀ z : HilbertHalfSpace F,
      ∑' s : S, D.indicator (1 : HilbertHalfSpace F → ℝ≥0∞) (s • z) = (m : ℝ≥0∞))
    {g : HilbertHalfSpace F → ℝ≥0∞} (hg : Measurable g)
    (hinv : ∀ s : S, ∀ z, g (s • z) = g z) :
    ∫⁻ z, g z ∂(quotMeasureSubgroup P 𝔫 c S) = (m : ℝ≥0∞)⁻¹ * ∫⁻ z in D, g z ∂volume := by
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup P 𝔫 c S
  have : MeasurableInv S := ⟨measurable_from_top⟩
  have : MeasurableSMul₂ S (HilbertHalfSpace F) := measurableSMul₂_subgroup P 𝔫 c S
  have : SMulInvariantMeasure S (HilbertHalfSpace F) volume := smulInvariantMeasure_subgroup P 𝔫 c S
  let β : HilbertHalfSpace F → ℝ≥0∞ := fun z ↦ (m : ℝ≥0∞)⁻¹ * D.indicator 1 z
  have hβ : IsOrbitCutoff (Measure.count : Measure S) β := by
    refine isOrbitCutoff_count_iff.2 ⟨measurable_const.mul (measurable_one.indicator hD), fun z ↦ ?_⟩
    simp_rw [β, ENNReal.tsum_mul_left, hcov z]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)
  rw [quotMeasureSubgroup, hβ.lintegral_cutoffMeasure hg hinv]
  calc ∫⁻ z, (m : ℝ≥0∞)⁻¹ * D.indicator 1 z * g z ∂volume
      = ∫⁻ z, (m : ℝ≥0∞)⁻¹ * D.indicator g z ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ D <;> simp [hz]
    _ = (m : ℝ≥0∞)⁻¹ * ∫⁻ z in D, g z ∂volume := by
        rw [lintegral_const_mul _ (hg.indicator hD), lintegral_indicator hD]

/-- Evaluating Bochner `integral` against `quotMeasureSubgroup` using a measurable `m`-to-1 cover. -/
theorem integral_quotMeasureSubgroup_eq_setIntegral (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c))
    {D : Set (HilbertHalfSpace F)} (hD : MeasurableSet D) {m : ℕ} (hm : m ≠ 0)
    (hcov : ∀ z : HilbertHalfSpace F,
      ∑' s : S, D.indicator (1 : HilbertHalfSpace F → ℝ≥0∞) (s • z) = (m : ℝ≥0∞))
    {f : HilbertHalfSpace F → ℂ} (hf : Measurable f)
    (hinv : ∀ s : S, ∀ z, f (s • z) = f z) :
    (Integrable f (quotMeasureSubgroup P 𝔫 c S) ↔ IntegrableOn f D volume) ∧
      ∫ z, f z ∂(quotMeasureSubgroup P 𝔫 c S) = (m : ℂ)⁻¹ * ∫ z in D, f z ∂volume := by
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup P 𝔫 c S
  have : MeasurableInv S := ⟨measurable_from_top⟩
  have : MeasurableSMul₂ S (HilbertHalfSpace F) := measurableSMul₂_subgroup P 𝔫 c S
  have : SMulInvariantMeasure S (HilbertHalfSpace F) volume := smulInvariantMeasure_subgroup P 𝔫 c S
  let β : HilbertHalfSpace F → ℝ≥0∞ := fun z ↦ (m : ℝ≥0∞)⁻¹ * D.indicator 1 z
  have hβ : IsOrbitCutoff (Measure.count : Measure S) β := by
    refine isOrbitCutoff_count_iff.2 ⟨measurable_const.mul (measurable_one.indicator hD), fun z ↦ ?_⟩
    simp_rw [β, ENNReal.tsum_mul_left, hcov z]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)
  have h_fun : (fun z ↦ (β z).toReal • f z) = fun z ↦ (m : ℂ)⁻¹ * D.indicator f z := by
    ext z
    by_cases hz : z ∈ D
    · simp [β, hz, Complex.real_smul]
    · simp [β, hz]
  have hm_ne : (m : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm)
  refine ⟨?_, ?_⟩
  · rw [quotMeasureSubgroup, hβ.integrable_cutoffMeasure_iff hf hinv, h_fun,
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hm_ne), integrable_indicator_iff hD]
  · rw [quotMeasureSubgroup, hβ.integral_cutoffMeasure hf hinv, h_fun,
      integral_const_mul, integral_indicator hD]

/-- Finite-stabilizer evaluation of `quotMeasureSubgroup`. -/
theorem integral_quotMeasureSubgroup_of_finite (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) [Finite S]
    {f : HilbertHalfSpace F → ℂ} (hf : Measurable f)
    (hinv : ∀ s : S, ∀ z, f (s • z) = f z) :
    (Integrable f (quotMeasureSubgroup P 𝔫 c S) ↔ Integrable f volume) ∧
      ∫ z, f z ∂(quotMeasureSubgroup P 𝔫 c S) = (Nat.card S : ℂ)⁻¹ * ∫ z, f z ∂volume := by
  have : Fintype S := Fintype.ofFinite S
  have hcov : ∀ z : HilbertHalfSpace F,
      ∑' s : S, (Set.univ : Set (HilbertHalfSpace F)).indicator (1 : HilbertHalfSpace F → ℝ≥0∞)
        (s • z) = (Nat.card S : ℝ≥0∞) := fun z ↦ by
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  simpa [integrableOn_univ, setIntegral_univ] using
    integral_quotMeasureSubgroup_eq_setIntegral P 𝔫 c S MeasurableSet.univ Nat.card_pos.ne' hcov hf hinv

/-- Product-factor vanishing: if `S` fixes the first coordinate `u : ℝ` of a measure-preserving
equiv `ℝ × W ≃ᵐ ℍ^F` and `f (e (u, w)) = f₁ u * f₂ w` with `∫ u, f₁ u = 0`, then the
`quotMeasureSubgroup` integral vanishes. -/
theorem integral_quotMeasureSubgroup_eq_zero_of_prod_factor (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c))
    {W : Type*} [MeasurableSpace W] {ν : Measure W} [SFinite ν] [MulAction S W]
    (e : ℝ × W ≃ᵐ HilbertHalfSpace F) (hmp : MeasurePreserving e (volume.prod ν) volume)
    (heq : ∀ (s : S) (u : ℝ) (w : W), s • e (u, w) = e (u, s • w))
    {f : HilbertHalfSpace F → ℂ} (hf : Measurable f) (hf_int : Integrable f (quotMeasureSubgroup P 𝔫 c S))
    (hinv : ∀ s : S, ∀ z, f (s • z) = f z)
    {f₁ : ℝ → ℂ} {f₂ : W → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hfac : ∀ u w, f (e (u, w)) = f₁ u * f₂ w) (hzero : ∫ u : ℝ, f₁ u = 0) :
    ∫ z, f z ∂(quotMeasureSubgroup P 𝔫 c S) = 0 := by
  have _ := hf₁
  have _ := hf₂
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup P 𝔫 c S
  have : MeasurableInv S := ⟨measurable_from_top⟩
  have : MeasurableSMul₂ S (HilbertHalfSpace F) := measurableSMul₂_subgroup P 𝔫 c S
  have : SMulInvariantMeasure S (HilbertHalfSpace F) volume := smulInvariantMeasure_subgroup P 𝔫 c S
  have : HasOrbitCutoff (Measure.count : Measure S) (HilbertHalfSpace F) :=
    hasOrbitCutoff_quotMeasureSubgroup P 𝔫 c S
  let β_S : HilbertHalfSpace F → ℝ≥0∞ := (Measure.count : Measure S).orbitCutoff
  have hβ_S : IsOrbitCutoff (Measure.count : Measure S) β_S :=
    Measure.isOrbitCutoff_orbitCutoff (Measure.count : Measure S)
  let β₀ (w : W) : ℝ≥0∞ := β_S (e (0, w))
  let β (z : HilbertHalfSpace F) : ℝ≥0∞ := β₀ (e.symm z).2
  have hβ₀_meas : Measurable β₀ :=
    hβ_S.measurable.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
  have hβ_meas : Measurable β := hβ₀_meas.comp (measurable_snd.comp e.symm.measurable)
  have hβ : IsOrbitCutoff (Measure.count : Measure S) β := by
    refine isOrbitCutoff_count_iff.2 ⟨hβ_meas, fun z ↦ ?_⟩
    rcases h_uw : e.symm z with ⟨u, w⟩
    have hz : z = e (u, w) := by rw [← h_uw, e.apply_symm_apply]
    have h_eq (s : S) : β (s • z) = β_S (s • e (0, w)) := by
      rw [hz, heq s u w, heq s 0 w]
      simp [β, β₀]
    simp_rw [h_eq]
    exact (isOrbitCutoff_count_iff.1 hβ_S).2 (e (0, w))
  have h_int_vol : Integrable (fun z ↦ (β z).toReal • f z) volume :=
    (hβ.integrable_cutoffMeasure_iff hf hinv).1 hf_int
  have h_int_prod : Integrable (fun p : ℝ × W ↦ (β (e p)).toReal • f (e p)) (volume.prod ν) :=
    hmp.integrable_comp_of_integrable h_int_vol
  have h_prod_eq : (fun p : ℝ × W ↦ (β (e p)).toReal • f (e p)) =
      fun p : ℝ × W ↦ f₁ p.1 * (((β₀ p.2).toReal : ℂ) * f₂ p.2) := by
    ext ⟨u, w⟩
    simp [β, β₀, hfac u w, Complex.real_smul, mul_left_comm]
  rw [quotMeasureSubgroup, hβ.integral_cutoffMeasure hf hinv,
    ← hmp.integral_comp' (g := fun z ↦ (β z).toReal • f z)]
  rw [h_prod_eq] at h_int_prod ⊢
  rw [integral_prod_symm _ h_int_prod]
  simp [integral_mul_const, hzero]

end Lib.HilbertGalois
