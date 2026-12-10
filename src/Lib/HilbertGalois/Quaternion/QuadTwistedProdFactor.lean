module

public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Generic `X × W` product-factor vanishing for `quotMeasureSubgroup`

Generalizes `GL2OrbitUnfold.integral_quotMeasureSubgroup_eq_zero_of_prod_factor` from `ℝ × W` to
an arbitrary sigma-finite measure space `X × W`, without requiring a `MulAction S W` instance.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
open scoped Classical ENNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma countable_subgroup_pf (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) : Countable S :=
  have : Countable (PGammaAt (K1 𝔫) (componentRep P c)) :=
    countable_PGammaAt (K1 𝔫) (componentRep P c)
  Function.Injective.countable ((projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective)

private lemma measurableSMul₂_subgroup_pf (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (S : Subgroup (projGamma P 𝔫 c)) :
    letI : MeasurableSpace S := ⊤
    MeasurableSMul₂ S (HilbertHalfSpace F) := by
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup_pf P 𝔫 c S
  refine ⟨measurable_from_prod_countable_right fun s ↦ measurable_pi_iff.mpr fun w ↦ ?_⟩
  have hact : (fun z : HilbertHalfSpace F ↦ (s • z) w) =
      fun z ↦ toGLReal w (s.1.out.1) • z w := funext fun z ↦ by
    change (s.1 • z) w = _
    conv_lhs => rw [← QuotientGroup.out_eq' s.1]
    rfl
  change Measurable fun z : HilbertHalfSpace F ↦ (s • z) w
  rw [hact]
  exact (continuous_const_smul (toGLReal w s.1.out.1)).measurable.comp (measurable_pi_apply w)

private lemma smulInvariantMeasure_subgroup_pf (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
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

/-- Generic product-factor vanishing: if `S` preserves the `X`-coordinate of a measure-preserving
equiv `X × W ≃ᵐ ℍ^F` and its `W`-action is independent of `X`, and `f (e (x, w)) = f₁ x * f₂ w`
is `S`-invariant with `∫ x, f₁ x = 0`, then its `quotMeasureSubgroup` integral vanishes. -/
theorem integral_quotMeasureSubgroup_eq_zero_of_prod_factor_gen
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (S : Subgroup (projGamma P 𝔫 c))
    {X W : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    [MeasureSpace W] [SigmaFinite (volume : Measure W)]
    (e : X × W ≃ᵐ HilbertHalfSpace F)
    (he_mp : MeasurePreserving e (volume.prod volume) volume)
    (he_s : ∀ (s : S) (x : X) (w : W), (e.symm (s • e (x, w))).1 = x)
    (he_s_indep : ∀ (s : S) (x₁ x₂ : X) (w : W),
      (e.symm (s • e (x₁, w))).2 = (e.symm (s • e (x₂, w))).2)
    {f : HilbertHalfSpace F → ℂ} {f₁ : X → ℂ} {f₂ : W → ℂ}
    (hf_meas : Measurable f)
    (hinv : ∀ (s : S) (z : HilbertHalfSpace F), f (s • z) = f z)
    (hf_eq : ∀ x w, f (e (x, w)) = f₁ x * f₂ w)
    (hf_int : Integrable f (quotMeasureSubgroup P 𝔫 c S))
    (hf₁_int : Integrable f₁ volume)
    (hf₁_zero : ∫ x, f₁ x = 0) :
    ∫ z, f z ∂(quotMeasureSubgroup P 𝔫 c S) = 0 := by
  have _ := hf₁_int
  let _ : MeasurableSpace S := ⊤
  have : Countable S := countable_subgroup_pf P 𝔫 c S
  have : MeasurableInv S := ⟨measurable_from_top⟩
  have : MeasurableSMul₂ S (HilbertHalfSpace F) := measurableSMul₂_subgroup_pf P 𝔫 c S
  have : SMulInvariantMeasure S (HilbertHalfSpace F) volume :=
    smulInvariantMeasure_subgroup_pf P 𝔫 c S
  have : HasOrbitCutoff (Measure.count : Measure S) (HilbertHalfSpace F) :=
    hasOrbitCutoff_quotMeasureSubgroup P 𝔫 c S
  let β_S : HilbertHalfSpace F → ℝ≥0∞ := (Measure.count : Measure S).orbitCutoff
  have hβ_S : IsOrbitCutoff (Measure.count : Measure S) β_S :=
    Measure.isOrbitCutoff_orbitCutoff (Measure.count : Measure S)
  let x₀ : X := (e.symm fun _ ↦ ⟨Complex.I, zero_lt_one⟩).1
  let β₀ (w : W) : ℝ≥0∞ := β_S (e (x₀, w))
  let β (z : HilbertHalfSpace F) : ℝ≥0∞ := β₀ (e.symm z).2
  have hβ₀_meas : Measurable β₀ :=
    hβ_S.measurable.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
  have hβ_meas : Measurable β := hβ₀_meas.comp (measurable_snd.comp e.symm.measurable)
  have hβ : IsOrbitCutoff (Measure.count : Measure S) β := by
    refine isOrbitCutoff_count_iff.2 ⟨hβ_meas, fun z ↦ ?_⟩
    rcases h_xw : e.symm z with ⟨x, w⟩
    have hz : z = e (x, w) := by rw [← h_xw, e.apply_symm_apply]
    have h_eq (s : S) : β (s • z) = β_S (s • e (x₀, w)) := by
      have hp : (x₀, (e.symm (s • e (x₀, w))).2) = e.symm (s • e (x₀, w)) :=
        Prod.ext (he_s s x₀ w).symm rfl
      rw [hz]
      change β₀ (e.symm (s • e (x, w))).2 = β_S (s • e (x₀, w))
      rw [he_s_indep s x x₀ w]
      dsimp only [β₀]
      rw [hp, e.apply_symm_apply]
    simp_rw [h_eq]
    exact (isOrbitCutoff_count_iff.1 hβ_S).2 (e (x₀, w))
  have h_int_vol : Integrable (fun z ↦ (β z).toReal • f z) volume :=
    (hβ.integrable_cutoffMeasure_iff hf_meas hinv).1 hf_int
  have h_int_prod : Integrable (fun p : X × W ↦ (β (e p)).toReal • f (e p)) (volume.prod volume) :=
    he_mp.integrable_comp_of_integrable h_int_vol
  have h_prod_eq : (fun p : X × W ↦ (β (e p)).toReal • f (e p)) =
      fun p : X × W ↦ f₁ p.1 * (((β₀ p.2).toReal : ℂ) * f₂ p.2) := by
    ext ⟨x, w⟩
    simp [β, β₀, hf_eq x w, Complex.real_smul, mul_left_comm]
  rw [quotMeasureSubgroup, hβ.integral_cutoffMeasure hf_meas hinv,
    ← he_mp.integral_comp' (g := fun z ↦ (β z).toReal • f z)]
  rw [h_prod_eq] at h_int_prod ⊢
  rw [integral_prod_symm _ h_int_prod]
  simp [integral_mul_const, hf₁_zero]

end Lib.HilbertGalois
