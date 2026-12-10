module

public import Lib.HilbertGalois.Quaternion.QuadTwistedCuspUnfold
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspDiag
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Twisted cusp stabilizer orbits and horoball unfolding
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Twisted horoball `U_σ¹` box reduction and `S₂`-orbit unfolding**. -/
theorem lintegral_quadTwisted_horoball_unfold_le {d : ℕ}
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) {σ_κ : GL (Fin 2) (quadExtField F d)}
    (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) (T : ℝ) {N₁ N₂ : ℕ} (Mρ : ℝ)
    (hstab : ∀ (u : (𝓞 (quadExtField F d))ˣ) (x : 𝓞 (quadExtField F d)),
      (u : 𝓞 (quadExtField F d)) - 1 ∈ Ideal.span {(N₂ : 𝓞 (quadExtField F d))} →
      let M : Matrix (Fin 2) (Fin 2) (quadExtField F d) :=
        !![((u : 𝓞 (quadExtField F d)) : quadExtField F d),
           ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * (N₁ : quadExtField F d) * (x : 𝓞 (quadExtField F d));
           0, (((u : 𝓞 (quadExtField F d)) : quadExtField F d))⁻¹]
      ∃ (g : GL (Fin 2) (quadExtField F d)), (g : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = M ∧
        σ_κ⁻¹ * g * σ_κ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c ∧ (σ_κ⁻¹ * g * σ_κ) • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ)
    (hfund : ∀ r : InfinitePlace F → ℝ, ∃ u ∈ RelNormOneUnits F d N₂, ∀ τ : InfinitePlace F,
      r τ + 2 * Real.log (realEmb (quadPlaceSection F d τ) ((u : 𝓞 (quadExtField F d)) : quadExtField F d)) ∈ Set.Icc (-Mρ) Mρ) :
    let 𝔫₀ := quadExtLevel F d 𝔫; let S := MulAction.stabilizer (projGamma P₀ 𝔫₀ c) (cuspOfBottomRow σ_κ)
    let S₂ := quadCuspStabF F P₀ 𝔫 c σ_κ N₁ N₂; let Y := QuadTwistedOffDiag F d 𝔫 σ_κ
    letI : MulAction S₂ Y :=
      { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (quadCuspStabF_le_stabilizer F P₀ 𝔫 c σ_κ N₁ N₂ s.2) y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1), mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
    let Cσ : ℝ := (Algebra.norm ℚ (σ_κ.det : quadExtField F d) : ℝ) / ((FractionalIdeal.absNorm (rowIdeal P₀ c (σ_κ.1 1 0) (σ_κ.1 1 1)) : ℝ) ^ 2)
    let H := cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T
    let E := (fun w : HilbertHalfSpace (quadExtField F d) ↦ σ_κ⁻¹ • w) '' quadHoroballBox F d Cσ T Mρ
    ∫⁻ z in H, (∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ) ∂(quotMeasureSubgroup P₀ 𝔫₀ c S) ≤
    ∑' o : MulAction.orbitRel.Quotient S₂ Y,
      ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out.1).1 z‖ₑ) z ∂volume := by
  intro 𝔫₀ S S₂ Y Cσ H E
  let _ : MulAction S₂ Y :=
    { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (quadCuspStabF_le_stabilizer F P₀ 𝔫 c σ_κ N₁ N₂ s.2) y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1), mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
  let U₁ := quadCuspStabRelNormOne F d P₀ 𝔫 c σ_κ N₂
  have hS₂_le := quadCuspStabF_le_stabilizer F P₀ 𝔫 c σ_κ N₁ N₂
  have hU₁_le := quadCuspStabRelNormOne_le_stabilizer F P₀ 𝔫 c σ_κ N₂
  have : Countable (PGammaAt (K1 𝔫₀) (componentRep P₀ c)) := countable_PGammaAt (K1 𝔫₀) (componentRep P₀ c)
  have : Countable S := Function.Injective.countable ((projGammaEquivPGammaAt P₀ 𝔫₀ c).injective.comp Subtype.coe_injective)
  have : Countable S₂ := Function.Injective.countable ((projGammaEquivPGammaAt P₀ 𝔫₀ c).injective.comp Subtype.coe_injective)
  have : Countable U₁ := Function.Injective.countable ((projGammaEquivPGammaAt P₀ 𝔫₀ c).injective.comp Subtype.coe_injective)
  let _ : MeasurableSpace S := ⊤
  have : HasOrbitCutoff (Measure.count : Measure S) (HilbertHalfSpace (quadExtField F d)) := hasOrbitCutoff_quotMeasureSubgroup P₀ 𝔫₀ c S
  let β_S : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞ := (Measure.count : Measure S).orbitCutoff
  have hβ_S : IsOrbitCutoff (Measure.count : Measure S) β_S := Measure.isOrbitCutoff_orbitCutoff (Measure.count : Measure S)
  have hβ_S_sum : ∀ w, ∑' s : S, β_S (s • w) = 1 := (isOrbitCutoff_count_iff.1 hβ_S).2
  have hH_meas : MeasurableSet H := measurableSet_cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T
  have hE_meas : MeasurableSet E := measurableSet_gl2_inv_image_QTCU σ_κ (measurableSet_quadHoroballBox F Cσ T Mρ)
  have hterm_meas (y : Y) := quadTwistedTerm_measurable_QTCU F P₀ k φ c (QuadTwistedQuot.out F y.1).1
  have hsum_meas : Measurable fun z ↦ ∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ := Measurable.tsum hterm_meas
  have hH_smul (q : projGamma P₀ 𝔫₀ c) (hq : q ∈ S) (z : HilbertHalfSpace (quadExtField F d)) : q • z ∈ H ↔ z ∈ H := by
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_surjective q
    have hδ_fix : δ.1 • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ := by have hq' : q • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ := hq; rwa [← hδ] at hq'
    change T < siegelHeightCusp P₀ c (q • z) (cuspOfBottomRow σ_κ) ↔ T < siegelHeightCusp P₀ c z (cuspOfBottomRow σ_κ)
    rw [← hδ]; change T < siegelHeightCusp P₀ c (δ.1 • z) (cuspOfBottomRow σ_κ) ↔ _
    rw [(congrArg (siegelHeightCusp P₀ c (δ.1 • z)) hδ_fix.symm).trans (siegelHeightCusp_smul P₀ 𝔫₀ c δ.2 z (cuspOfBottomRow σ_κ))]
  have hsum_inv (q : projGamma P₀ 𝔫₀ c) (hq : q ∈ S) (z : HilbertHalfSpace (quadExtField F d)) :
      (∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 (q • z)‖ₑ) =
      ∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ := by
    let eY : Y ≃ Y := ⟨fun y ↦ ⟨q • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c hq y.2⟩,
      fun y ↦ ⟨q⁻¹ • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (S.inv_mem hq) y.2⟩,
      fun y ↦ Subtype.ext (inv_smul_smul q y.1), fun y ↦ Subtype.ext (smul_inv_smul q y.1)⟩
    rw [← eY.tsum_eq]; exact tsum_congr fun y ↦ pGamma_quadTwisted_smul_eNorm F hσ P₀ k 𝔫 hφ c q y.1 z
  have hmp_q (q : projGamma P₀ 𝔫₀ c) : MeasurePreserving (fun z : HilbertHalfSpace (quadExtField F d) ↦ q • z) volume volume := by
    rw [show (fun z : HilbertHalfSpace (quadExtField F d) ↦ q • z) = fun z ↦ (projGammaEquivPGammaAt P₀ 𝔫₀ c q).1 • z from
      funext fun z ↦ (projGammaEquivPGammaAt_smul P₀ 𝔫₀ c q z).symm]
    exact measurePreserving_smul_PGL2 (projGammaEquivPGammaAt P₀ 𝔫₀ c q).1
  let g_sum : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞ := H.indicator fun z ↦ ∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ
  let g_E : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞ := E.indicator fun z ↦ ∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ
  have hg_sum_inv (q : projGamma P₀ 𝔫₀ c) (hq : q ∈ S) (z : HilbertHalfSpace (quadExtField F d)) : g_sum (q • z) = g_sum z := by
    dsimp [g_sum]; by_cases hz : z ∈ H
    · rw [Set.indicator_of_mem ((hH_smul q hq z).mpr hz), Set.indicator_of_mem hz, hsum_inv q hq z]
    · rw [Set.indicator_of_notMem (mt (hH_smul q hq z).mp hz), Set.indicator_of_notMem hz]
  have h_pt (z : HilbertHalfSpace (quadExtField F d)) : β_S z * g_sum z ≤ ∑' v : U₁, E.indicator 1 (v.1 • z) * β_S z * g_sum z := by
    by_cases hz : z ∈ H
    · obtain ⟨v, hv⟩ := exists_relNormOne_smul_mem_box F P₀ 𝔫 c hσ_κ hstab hfund hz
      have h1 : (1 : ℝ≥0∞) ≤ ∑' v' : U₁, E.indicator 1 (v'.1 • z) :=
        (Set.indicator_of_mem hv _).symm.trans_le (le_tsum (f := fun v' : U₁ ↦ E.indicator 1 (v'.1 • z)) v)
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      exact (by rw [one_mul] : β_S z * g_sum z = 1 * β_S z * g_sum z) ▸
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 bot_le) bot_le
    · simp [g_sum, hz]
  let β_tilde : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞ := fun w ↦ ∑' v : U₁, β_S (v.1⁻¹ • w)
  have hβ_tilde_meas : Measurable β_tilde := Measurable.tsum fun v ↦ hβ_S.measurable.comp (hmp_q v.1⁻¹).measurable
  have hβ_tilde_sum (w : HilbertHalfSpace (quadExtField F d)) : ∑' s₂ : S₂, β_tilde (s₂.1 • w) ≤ 1 := by
    let ι : S₂ × U₁ → S := fun p ↦ ⟨p.2.1⁻¹ * p.1.1, S.mul_mem (S.inv_mem (hU₁_le p.2.2)) (hS₂_le p.1.2)⟩
    have hι_inj : Function.Injective ι := fun ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ h ↦ by
      have hmul : (v₁.1 : projGamma P₀ 𝔫₀ c)⁻¹ * s₁.1 = (v₂.1 : projGamma P₀ 𝔫₀ c)⁻¹ * s₂.1 := congrArg Subtype.val h
      have h_eq : (v₂.1 : projGamma P₀ 𝔫₀ c) * v₁.1⁻¹ = s₂.1 * s₁.1⁻¹ := by
        calc (v₂.1 : projGamma P₀ 𝔫₀ c) * v₁.1⁻¹ = v₂.1 * (v₁.1⁻¹ * s₁.1) * s₁.1⁻¹ := by group
          _ = v₂.1 * (v₂.1⁻¹ * s₂.1) * s₁.1⁻¹ := by rw [hmul]
          _ = s₂.1 * s₁.1⁻¹ := by group
      have h_in : (s₂.1 : projGamma P₀ 𝔫₀ c) * s₁.1⁻¹ ∈ S₂ ⊓ U₁ := ⟨S₂.mul_mem s₂.2 (S₂.inv_mem s₁.2), h_eq ▸ U₁.mul_mem v₂.2 (U₁.inv_mem v₁.2)⟩
      rw [quadCuspStabF_inter_relNormOne F P₀ 𝔫 c σ_κ N₁ N₂, Subgroup.mem_bot] at h_in
      rw [Subtype.ext (eq_of_mul_inv_eq_one h_in).symm, Subtype.ext (eq_of_mul_inv_eq_one (h_eq.trans h_in)).symm]
    calc ∑' s₂ : S₂, β_tilde (s₂.1 • w) = ∑' p : S₂ × U₁, β_S (ι p • w) := by rw [tsum_prod']; exact tsum_congr fun s₂ ↦ tsum_congr fun v ↦ by simp [ι, mul_smul]
      _ ≤ ∑' s : S, β_S (s • w) := tsum_comp_le_tsum_of_injective hι_inj (fun s : S ↦ β_S (s • w))
      _ = 1 := hβ_S_sum w
  have hg_E_meas : Measurable g_E := hsum_meas.indicator hE_meas
  have hg_E_inv (s₂ : S₂) (z : HilbertHalfSpace (quadExtField F d)) : g_E (s₂ • z) = g_E z := by
    change g_E (s₂.1 • z) = g_E z; dsimp [g_E]; by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem ((quadCuspStabF_smul_box F P₀ 𝔫 c σ_κ s₂ z).mpr hz), Set.indicator_of_mem hz, hsum_inv s₂.1 (hS₂_le s₂.2) z]
    · rw [Set.indicator_of_notMem (mt (quadCuspStabF_smul_box F P₀ 𝔫 c σ_κ s₂ z).mp hz), Set.indicator_of_notMem hz]
  have hs₂_ind (s₂ : S₂) (y : Y) (z : HilbertHalfSpace (quadExtField F d)) :
      E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F (s₂.1 • y.1)).1 z‖ₑ) (s₂.1 • z) =
      E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ) z := by
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem ((quadCuspStabF_smul_box F P₀ 𝔫 c σ_κ s₂ z).mpr hz), Set.indicator_of_mem hz]
      exact pGamma_quadTwisted_smul_eNorm F hσ P₀ k 𝔫 hφ c s₂.1 y.1 z
    · rw [Set.indicator_of_notMem (mt (quadCuspStabF_smul_box F P₀ 𝔫 c σ_κ s₂ z).mp hz), Set.indicator_of_notMem hz]
  calc ∫⁻ z in H, (∑' y : Y, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ) ∂(quotMeasureSubgroup P₀ 𝔫₀ c S)
      = ∫⁻ z, β_S z * g_sum z ∂volume := by
        rw [← lintegral_indicator hH_meas, quotMeasureSubgroup, Measure.cutoffMeasure_def,
          lintegral_withDensity_eq_lintegral_mul _ hβ_S.measurable (hsum_meas.indicator hH_meas)]; rfl
    _ ≤ ∫⁻ z, ∑' v : U₁, E.indicator 1 (v.1 • z) * β_S z * g_sum z ∂volume := lintegral_mono h_pt
    _ = ∑' v : U₁, ∫⁻ z, E.indicator 1 (v.1 • z) * β_S z * g_sum (v.1 • z) ∂volume :=
        (lintegral_congr fun z ↦ tsum_congr fun v ↦ by rw [hg_sum_inv v.1 (hU₁_le v.2) z]).trans
          (lintegral_tsum fun v ↦ (((measurable_const.indicator hE_meas).comp (hmp_q v.1).measurable).mul
            hβ_S.measurable |>.mul ((hsum_meas.indicator hH_meas).comp (hmp_q v.1).measurable)).aemeasurable)
    _ = ∑' v : U₁, ∫⁻ w, E.indicator 1 w * β_S (v.1⁻¹ • w) * g_sum w ∂volume := tsum_congr fun v ↦ by
        conv_rhs => rw [← (hmp_q v.1).lintegral_comp (f := fun w ↦ E.indicator 1 w * β_S (v.1⁻¹ • w) * g_sum w)
          (((measurable_const.indicator hE_meas).mul (hβ_S.measurable.comp (hmp_q v.1⁻¹).measurable)).mul (hsum_meas.indicator hH_meas))]
        exact lintegral_congr fun z ↦ by simp only [inv_smul_smul]
    _ = ∫⁻ w, β_tilde w * (E.indicator 1 w * g_sum w) ∂volume :=
        (lintegral_tsum fun v : U₁ ↦ ((measurable_const.indicator hE_meas).mul (hβ_S.measurable.comp (hmp_q v.1⁻¹).measurable) |>.mul
            (hsum_meas.indicator hH_meas)).aemeasurable).symm.trans
          (lintegral_congr fun w ↦ by dsimp [β_tilde]; rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun v ↦ (by
            change E.indicator (1 : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞) w * β_S (v.1⁻¹ • w) * g_sum w =
              β_S (v.1⁻¹ • w) * (E.indicator (1 : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞) w * g_sum w); ring))
    _ ≤ ∫⁻ w, β_tilde w * g_E w ∂volume := lintegral_mono fun w ↦ mul_le_mul_of_nonneg_left
        (by by_cases hw : w ∈ E <;> [simpa [hw, g_E, g_sum] using Set.indicator_le_self H _ w; simp [hw, g_E]]) bot_le
    _ ≤ ∫⁻ w, g_E w ∂(quotMeasureSubgroup P₀ 𝔫₀ c S₂) := lintegral_mul_le_quotMeasureSubgroup_QTCU P₀ 𝔫₀ c S₂ hβ_tilde_meas hg_E_meas hβ_tilde_sum hg_E_inv
    _ = ∫⁻ w, ∑' y : Y, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ) w
          ∂(quotMeasureSubgroup P₀ 𝔫₀ c S₂) := lintegral_congr fun w ↦ by by_cases hw : w ∈ E <;> simp [g_E, hw]
    _ ≤ ∑' o : MulAction.orbitRel.Quotient S₂ Y,
          ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out.1).1 z‖ₑ) z ∂volume := by
        refine lintegral_quotMeasureSubgroup_tsum_le P₀ 𝔫₀ c (le_refl S₂) (fun y ↦ (hterm_meas y).indicator hE_meas)
          (fun s₂ y z ↦ hs₂_ind s₂ y z) (fun s₂ z ↦ ?_)
        let eY : Y ≃ Y := ⟨fun y ↦ ⟨s₂.1 • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (hS₂_le s₂.2) y.2⟩,
          fun y ↦ ⟨s₂.1⁻¹ • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (S.inv_mem (hS₂_le s₂.2)) y.2⟩,
          fun y ↦ Subtype.ext (inv_smul_smul s₂.1 y.1), fun y ↦ Subtype.ext (smul_inv_smul s₂.1 y.1)⟩
        change (∑' y : Y, E.indicator _ (s₂.1 • z)) = ∑' y : Y, E.indicator _ z
        rw [← eY.tsum_eq]; exact tsum_congr fun y ↦ hs₂_ind s₂ y z

/-- Canonical `S₂`-orbit representatives in `O_nz`, indexed by `(D, c_bal_F, PairSet D cv, m)`
with `d`-entry reduced modulo `c' N₁'` via `n(x) ∈ S₂` and `c`-entry balanced by `U_F(N₂)`. -/
theorem exists_quadTwisted_orbit_shimizu_rep {d : ℕ}
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) {σ_κ : GL (Fin 2) (quadExtField F d)}
    (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) {T Cσ Mφ c_bal_F Mρ : ℝ} {N₀ N₁ N₂ : ℕ} (hN₀ : N₀ ≠ 0)
    (F_D : Finset {D : quadExtField F d // NumberField.IsTotallyPositive D})
    (hstab : ∀ (u : (𝓞 (quadExtField F d))ˣ) (x : 𝓞 (quadExtField F d)),
      (u : 𝓞 (quadExtField F d)) - 1 ∈ Ideal.span {(N₂ : 𝓞 (quadExtField F d))} →
      let M : Matrix (Fin 2) (Fin 2) (quadExtField F d) :=
        !![((u : 𝓞 (quadExtField F d)) : quadExtField F d),
           ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * (N₁ : quadExtField F d) * (x : 𝓞 (quadExtField F d));
           0, (((u : 𝓞 (quadExtField F d)) : quadExtField F d))⁻¹]
      ∃ (g : GL (Fin 2) (quadExtField F d)), (g : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = M ∧
        σ_κ⁻¹ * g * σ_κ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c ∧ (σ_κ⁻¹ * g * σ_κ) • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ)
    (hfin : ∀ γ : GL (Fin 2) (quadExtField F d), γ ∈ GL2Plus (quadExtField F d) →
      φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) ≠ 0 →
      let M := quadSigmaGL2 F d σ_κ * γ * σ_κ⁻¹
      ∃ a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫),
        ∃ hpos : NumberField.IsTotallyPositive ((M * a).det : quadExtField F d),
          ⟨((M * a).det : quadExtField F d), hpos⟩ ∈ F_D ∧
          (∀ i j : Fin 2, IsIntegral ℤ ((N₀ : quadExtField F d) * (M * a).1 i j)) ∧
          IsIntegral ℤ ((N₀ : quadExtField F d) ^ 2 * ((M * a).det : quadExtField F d)))
    (hbal : ∀ x : quadExtField F d, x ≠ 0 →
      ∃ u : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((u : 𝓞 F) : F)) ∧ ((u : 𝓞 F) - 1 ∈ Ideal.span {(N₂ : 𝓞 F)}) ∧
        ∀ τ : InfinitePlace F,
          |realEmb (quadPlaceSection F d τ) ((algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ ^ 2 * x) *
            realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) ((algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ ^ 2 * x)| ≤
            c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)))
    (hMφ_le : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), ‖φ g‖ₑ ≤ ENNReal.ofReal Mφ) :
    let F₀ := quadExtField F d
    let S₂ := quadCuspStabF F P₀ 𝔫 c σ_κ N₁ N₂; let Y := QuadTwistedOffDiag F d 𝔫 σ_κ
    letI : MulAction S₂ Y :=
      { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (quadCuspStabF_le_stabilizer F P₀ 𝔫 c σ_κ N₁ N₂ s.2) y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1), mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
    let H_box := quadHoroballBox F d Cσ T Mρ
    let E := (fun w : HilbertHalfSpace F₀ ↦ σ_κ⁻¹ • w) '' H_box
    let O_nz := {o : MulAction.orbitRel.Quotient S₂ Y //
      φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb o.out.1.out.1 * componentRep P₀ c) ≠ 0}
    let F_D_int := {D : {D : F₀ // NumberField.IsTotallyPositive D} // D ∈ F_D ∧ IsIntegral ℤ ((N₀ : F₀) ^ 2 * D.1)}
    let BalancedCF := {x : F₀ // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F₀) * x) ∧ ∀ τ : InfinitePlace F,
      |realEmb (quadPlaceSection F d τ) x * realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) x| ≤
        c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))}
    let N₁' : 𝓞 F₀ := (N₁ : 𝓞 F₀)
    let PairSet (D : F_D_int) (cv : BalancedCF) :=
      let c' : 𝓞 F₀ := ⟨(N₀ : F₀) * cv.1, cv.2.2.1⟩; let D' : 𝓞 F₀ := ⟨(N₀ : F₀) ^ 2 * D.1.1, D.2.2⟩
      let I := Ideal.span ({c' * N₁'} : Set (𝓞 F₀)); let J := Ideal.span ({c'} : Set (𝓞 F₀))
      let π : (𝓞 F₀ ⧸ I) →+* (𝓞 F₀ ⧸ J) := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
      {p : (𝓞 F₀ ⧸ I) × (𝓞 F₀ ⧸ I) // π p.1 * π p.2 = Ideal.Quotient.mk J D'}
    let Idx := Σ (D : F_D_int) (cv : BalancedCF) (_p : PairSet D cv), 𝓞 F₀
    let matOf (idx : Idx) : Matrix (Fin 2) (Fin 2) F₀ :=
      let a := ((idx.2.2.1.1.1.out : 𝓞 F₀) : F₀) / (N₀ : F₀) + idx.2.1.1 * ((N₁ : F₀) * (idx.2.2.2 : F₀))
      let cv := idx.2.1.1; let dd := ((idx.2.2.1.1.2.out : 𝓞 F₀) : F₀) / (N₀ : F₀)
      !![a, (a * dd - idx.1.1.1) / cv; cv, dd]
    let M₂Of (idx : Idx) : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.mk'' (matOf idx) (IsUnit.mk0 _ (by
      have hdet : (matOf idx).det = idx.1.1.1 := by
        simp only [matOf, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [idx.2.1.2.1]; ring
      rw [hdet]; intro h0; have := NumberField.isTotallyPositive_iff.mp idx.1.1.2 (Classical.arbitrary _) (NumberField.IsTotallyReal.isReal _)
      rw [h0, map_zero] at this; exact lt_irrefl 0 this))
    ∀ o : O_nz, ∃ (idx : Idx) (γ₂ : GL2Plus F₀) (h10 : (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹).1 1 0 ≠ 0),
      (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹ : Matrix (Fin 2) (Fin 2) F₀) = matOf idx ∧
      o.1 = Quotient.mk'' ⟨QuadTwistedQuot.mk F 𝔫 γ₂, quadTwistedQuot_mk_out_offDiag_QTCU F 𝔫 σ_κ γ₂ h10⟩ ∧
      ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume ≤
        ENNReal.ofReal Mφ * ∫⁻ w : HilbertHalfSpace F₀, H_box.indicator (fun w ↦ ‖quadTwistedArch F k (M₂Of idx) w‖ₑ) w ∂volume := by
  intro F₀ S₂ Y H_box E O_nz F_D_int BalancedCF N₁' PairSet Idx matOf M₂Of o; let 𝔫₀ := quadExtLevel F d 𝔫
  let _ : MulAction S₂ Y :=
    { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c (quadCuspStabF_le_stabilizer F P₀ 𝔫 c σ_κ N₁ N₂ s.2) y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1), mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
  have hH_box_meas : MeasurableSet H_box := measurableSet_quadHoroballBox F Cσ T Mρ
  have hE_meas : MeasurableSet E := measurableSet_gl2_inv_image_QTCU σ_κ hH_box_meas
  obtain ⟨a_c, ha_c_mem, hD_pos, hD_mem, hM₀_int, hD_int⟩ := hfin o.1.out.1.out.1 o.1.out.1.out.2 o.2
  have ha_c_mem' := ha_c_mem; obtain ⟨⟨α_c, hα_c⟩, _⟩ := ha_c_mem'
  have ha_c_pos : a_c ∈ GL2Plus F₀ := by rw [← hα_c, mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]; exact NumberField.isTotallyPositive_sq α_c.ne_zero
  let γ₀ : GL2Plus F₀ := ⟨o.1.out.1.out.1 * a_c, mul_mem o.1.out.1.out.2 ha_c_pos⟩
  have hγ₀_eq : QuadTwistedQuot.mk F 𝔫 γ₀ = o.1.out.1 := by
    rw [← QuadTwistedQuot.mk_out F o.1.out.1]; apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]
    show γ₀.1⁻¹ * o.1.out.1.out.1 ∈ gl2CenterUnitsIn 𝔫₀
    rw [show γ₀.1⁻¹ * o.1.out.1.out.1 = a_c⁻¹ by simp [γ₀, mul_assoc]]; exact (gl2CenterUnitsIn 𝔫₀).inv_mem ha_c_mem
  let M₀ := quadSigmaGL2 F d σ_κ * γ₀.1 * σ_κ⁻¹
  have hM₀_eq : M₀ = (quadSigmaGL2 F d σ_κ * o.1.out.1.out.1 * σ_κ⁻¹) * a_c := by
    have hcomm : a_c * σ_κ⁻¹ = σ_κ⁻¹ * a_c := by rw [← hα_c]; exact (gl2_scalar_comm_QTCU σ_κ⁻¹ α_c).symm
    simp only [M₀, γ₀, mul_assoc, hcomm]
  have hM₀_10 : M₀.1 1 0 ≠ 0 := by
    rw [hM₀_eq, Matrix.GeneralLinearGroup.coe_mul, ← hα_c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide), mul_zero, add_zero]
    exact mul_ne_zero o.1.out.2 α_c.ne_zero
  obtain ⟨u, hu_tp, hu_cong, hu_bal⟩ := hbal (M₀.1 1 0) hM₀_10
  let u₀ : (𝓞 F₀)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 F₀)).toMonoidHom u
  have hu₀_val : ((u₀ : 𝓞 F₀) : F₀) = algebraMap F F₀ ((u : 𝓞 F) : F) := by
    change algebraMap (𝓞 F₀) F₀ (algebraMap (𝓞 F) (𝓞 F₀) (u : 𝓞 F)) = _
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F₀) F₀, IsScalarTower.algebraMap_apply (𝓞 F) F F₀]
  obtain ⟨g_V, hg_V_mat, hg_V_γ, _⟩ := hstab u₀ 0 (algebraMap_sub_one_mem_QTCU F u N₂ hu_cong)
  let uF : F₀ := algebraMap F F₀ ((u : 𝓞 F) : F); have huF_ne : uF ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast u.ne_zero)
  have hg_V_0 : g_V.1 = !![uF, 0; 0, uF⁻¹] := by
    rw [hg_V_mat]; simp only [RingOfIntegers.coe_eq_algebraMap, map_zero, mul_zero]; rw [← RingOfIntegers.coe_eq_algebraMap, hu₀_val]
  let s_V : S₂ := ⟨QuotientGroup.mk ⟨σ_κ⁻¹ * g_V * σ_κ, hg_V_γ⟩, ⟨u, 0, g_V, hu_tp, hu_cong, by simpa using hg_V_0, hg_V_γ, rfl⟩⟩
  have huσ : quadExtGalAut F d uF = uF := (quadExtGalAut F d).commutes _
  have hσ_gV : quadSigmaGL2 F d g_V = g_V := Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2, hg_V_0, huσ])
  have hg_V_inv : (g_V⁻¹ : GL (Fin 2) F₀).1 = !![uF⁻¹, 0; 0, uF] := by rw [upperTri_inv_eq_QTCU huF_ne hg_V_0, neg_zero]
  let γ₁ : GL2Plus F₀ := quadTwistedConjPlus F ⟨σ_κ⁻¹ * g_V * σ_κ, hg_V_γ.1⟩ γ₀; let M₁ := quadSigmaGL2 F d σ_κ * γ₁.1 * σ_κ⁻¹
  have hM₁_eq : M₁ = g_V * M₀ * g_V⁻¹ := by
    calc M₁ = quadSigmaGL2 F d (σ_κ * (σ_κ⁻¹ * g_V * σ_κ)) * γ₀.1 * (σ_κ * (σ_κ⁻¹ * g_V * σ_κ))⁻¹ := by
          simp only [M₁, γ₁, quadTwistedConjPlus, map_mul, mul_inv_rev]; group
      _ = quadSigmaGL2 F d g_V * M₀ * g_V⁻¹ := by rw [show σ_κ * (σ_κ⁻¹ * g_V * σ_κ) = g_V * σ_κ by group, map_mul, mul_inv_rev]; simp [M₀]; group
      _ = g_V * M₀ * g_V⁻¹ := by rw [hσ_gV]
  have hM₁_mat : M₁.1 = !![uF * M₀.1 0 0 * uF⁻¹, uF ^ 2 * M₀.1 0 1; uF⁻¹ ^ 2 * M₀.1 1 0, M₀.1 1 1] := by
    rw [hM₁_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hg_V_0, hg_V_inv]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp [huF_ne]
  have hM₁_10 : M₁.1 1 0 = uF⁻¹ ^ 2 * M₀.1 1 0 := by simp [hM₁_mat]
  have h1u : (((u₀⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) = uF⁻¹ := by dsimp only [uF]; rw [← hu₀_val]; exact unit_coe_inv_eq_QTCU u₀
  have hM₀_int' : ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F₀) * M₀.1 i j) := fun i j ↦ by simpa [hM₀_eq] using hM₀_int i j
  have hM₁_int : ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F₀) * M₁.1 i j) := by
    have huF_int : IsIntegral ℤ uF := by dsimp only [uF]; rw [← hu₀_val]; exact (u₀ : 𝓞 F₀).2
    have huFinv_int : IsIntegral ℤ (uF⁻¹) := by rw [← h1u]; exact ((u₀⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀).2
    intro i j; fin_cases i <;> fin_cases j <;> simp only [hM₁_mat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [show (N₀ : F₀) * (uF * M₀.1 0 0 * uF⁻¹) = (N₀ : F₀) * M₀.1 0 0 by rw [mul_comm uF, mul_inv_cancel_right₀ huF_ne]]; exact hM₀_int' 0 0
    · rw [show (N₀ : F₀) * (uF ^ 2 * M₀.1 0 1) = uF ^ 2 * ((N₀ : F₀) * M₀.1 0 1) by ring]; exact (huF_int.pow 2).mul (hM₀_int' 0 1)
    · rw [show (N₀ : F₀) * (uF⁻¹ ^ 2 * M₀.1 1 0) = uF⁻¹ ^ 2 * ((N₀ : F₀) * M₀.1 1 0) by ring]; exact (huFinv_int.pow 2).mul (hM₀_int' 1 0)
    · exact hM₀_int' 1 1
  have hcv_ne : M₁.1 1 0 ≠ 0 := by rw [hM₁_10]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero huF_ne)) hM₀_10
  have hcv_norm : |(Algebra.norm ℚ (M₁.1 1 0) : ℝ)| = |(Algebra.norm ℚ (M₀.1 1 0) : ℝ)| := by
    have h2 : |Algebra.norm ℤ ((u₀⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀)| = 1 := by
      rcases Int.isUnit_iff.mp ((u₀⁻¹).isUnit.map (Algebra.norm ℤ)) with h | h <;> (rw [h]; norm_num)
    rw [hM₁_10, map_mul, Rat.cast_mul, abs_mul, show |(Algebra.norm ℚ (uF⁻¹ ^ 2) : ℝ)| = 1 by
      rw [map_pow, Rat.cast_pow, abs_pow, ← h1u, ← Algebra.coe_norm_int ((u₀⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀), Rat.cast_intCast, ← Int.cast_abs, h2]; norm_num, one_mul]
  let cv : BalancedCF := ⟨M₁.1 1 0, hcv_ne, hM₁_int 1 0, fun τ ↦ by rw [hcv_norm, hM₁_10]; exact hu_bal τ⟩
  let D_o : F_D_int := ⟨⟨(M₀.det : F₀), by simpa [hM₀_eq] using hD_pos⟩, by simpa [hM₀_eq] using hD_mem, by simpa [hM₀_eq] using hD_int⟩
  let c' : 𝓞 F₀ := ⟨(N₀ : F₀) * cv.1, cv.2.2.1⟩; let D' : 𝓞 F₀ := ⟨(N₀ : F₀) ^ 2 * D_o.1.1, D_o.2.2⟩
  let I := Ideal.span ({c' * N₁'} : Set (𝓞 F₀)); let J := Ideal.span ({c'} : Set (𝓞 F₀))
  let π : (𝓞 F₀ ⧸ I) →+* (𝓞 F₀ ⧸ J) := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
  let d₁' : 𝓞 F₀ := ⟨(N₀ : F₀) * M₁.1 1 1, hM₁_int 1 1⟩; let q_d : 𝓞 F₀ ⧸ I := Ideal.Quotient.mk I d₁'; let d₀' : 𝓞 F₀ := q_d.out
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (by simp [d₀', q_d]) : d₁' - d₀' ∈ I)
  obtain ⟨g_T, hg_T_mat, hg_T_γ, _⟩ := hstab 1 x (by simp)
  have hg_T_1 : g_T.1 = !![1, (N₁ : F₀) * (x : F₀); 0, 1] := by simpa using hg_T_mat
  let s_T : S₂ := ⟨QuotientGroup.mk ⟨σ_κ⁻¹ * g_T * σ_κ, hg_T_γ⟩, ⟨1, x, g_T, fun _ ↦ by simp, by simp, by simpa using hg_T_1, hg_T_γ, rfl⟩⟩
  have hg_T_inv : (g_T⁻¹ : GL (Fin 2) F₀).1 = !![1, -((N₁ : F₀) * (x : F₀)); 0, 1] := by rw [upperTri_inv_eq_QTCU one_ne_zero (by simpa using hg_T_1), inv_one]
  let γ₂ : GL2Plus F₀ := quadTwistedConjPlus F ⟨σ_κ⁻¹ * g_T * σ_κ, hg_T_γ.1⟩ γ₁; let M₂ := quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹
  have hM₂_eq : M₂ = quadSigmaGL2 F d g_T * M₁ * g_T⁻¹ := by
    calc M₂ = quadSigmaGL2 F d (σ_κ * (σ_κ⁻¹ * g_T * σ_κ)) * γ₁.1 * (σ_κ * (σ_κ⁻¹ * g_T * σ_κ))⁻¹ := by simp only [M₂, γ₂, quadTwistedConjPlus, map_mul, mul_inv_rev]; group
      _ = quadSigmaGL2 F d g_T * M₁ * g_T⁻¹ := by rw [show σ_κ * (σ_κ⁻¹ * g_T * σ_κ) = g_T * σ_κ by group, map_mul, mul_inv_rev]; simp [M₁]; group
  have hσ_gT : (quadSigmaGL2 F d g_T).1 = !![1, (N₁ : F₀) * quadExtGalAut F d (x : F₀); 0, 1] :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2, hg_T_1]
  have hM₂_10 : M₂.1 1 0 = cv.1 := by
    rw [hM₂_eq]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hσ_gT, hg_T_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cv]; ring
  have hM₂_11 : M₂.1 1 1 = (d₀' : F₀) / (N₀ : F₀) := by
    have hx' : (N₀ : F₀) * M₁.1 1 1 - (d₀' : F₀) = ((N₀ : F₀) * cv.1 * (N₁ : F₀)) * (x : F₀) := by
      have h := congrArg (fun z : 𝓞 F₀ ↦ (z : F₀)) hx; simp only [map_sub, map_mul, N₁', map_natCast] at h; exact h
    rw [hM₂_eq]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hσ_gT, hg_T_inv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, mul_neg]
    dsimp [cv] at hx'; rw [eq_div_iff (Nat.cast_ne_zero.mpr hN₀)]; linear_combination hx'
  have hM₂_int : ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F₀) * M₂.1 i j) := by
    have hx_int : IsIntegral ℤ ((N₁ : F₀) * (x : F₀)) := (show (N₁ : F₀) * (x : F₀) = ((N₁' * x : 𝓞 F₀) : F₀) by simp [N₁']) ▸ RingOfIntegers.isIntegral_coe _
    have hσx_int : IsIntegral ℤ ((N₁ : F₀) * quadExtGalAut F d (x : F₀)) := (isIntegral_natCast N₁).mul (x.2.map (quadExtGalAut F d).toRingHom.toIntAlgHom)
    intro i j; fin_cases i <;> fin_cases j <;> simp only [hM₂_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hσ_gT, hg_T_inv]
    · rw [show (N₀ : F₀) * _ = (N₀ : F₀) * M₁.1 0 0 + ((N₁ : F₀) * quadExtGalAut F d (x : F₀)) * ((N₀ : F₀) * M₁.1 1 0) by simp; ring]
      exact (hM₁_int 0 0).add (hσx_int.mul (hM₁_int 1 0))
    · rw [show (N₀ : F₀) * _ = -((N₁ : F₀) * (x : F₀)) * ((N₀ : F₀) * M₁.1 0 0) - ((N₁ : F₀) * quadExtGalAut F d (x : F₀)) * ((N₁ : F₀) * (x : F₀)) * ((N₀ : F₀) * M₁.1 1 0) +
          (N₀ : F₀) * M₁.1 0 1 + ((N₁ : F₀) * quadExtGalAut F d (x : F₀)) * ((N₀ : F₀) * M₁.1 1 1) by simp; ring]
      exact (((hx_int.neg.mul (hM₁_int 0 0)).sub ((hσx_int.mul hx_int).mul (hM₁_int 1 0))).add (hM₁_int 0 1)).add (hσx_int.mul (hM₁_int 1 1))
    · simpa using hM₁_int 1 0
    · rw [show (N₀ : F₀) * _ = -((N₁ : F₀) * (x : F₀)) * ((N₀ : F₀) * M₁.1 1 0) + (N₀ : F₀) * M₁.1 1 1 by simp; ring]
      exact (hx_int.neg.mul (hM₁_int 1 0)).add (hM₁_int 1 1)
  let a₂' : 𝓞 F₀ := ⟨(N₀ : F₀) * M₂.1 0 0, hM₂_int 0 0⟩; let b₂' : 𝓞 F₀ := ⟨(N₀ : F₀) * M₂.1 0 1, hM₂_int 0 1⟩
  let q_a : 𝓞 F₀ ⧸ I := Ideal.Quotient.mk I a₂'; let a₀' : 𝓞 F₀ := q_a.out
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (by simp [a₀', q_a]) : a₂' - a₀' ∈ I)
  have hM₂_00 : M₂.1 0 0 = (a₀' : F₀) / (N₀ : F₀) + cv.1 * ((N₁ : F₀) * (m : F₀)) := by
    have hm' : (N₀ : F₀) * M₂.1 0 0 - (a₀' : F₀) = ((N₀ : F₀) * cv.1 * (N₁ : F₀)) * (m : F₀) := by
      have h := congrArg (fun z : 𝓞 F₀ ↦ (z : F₀)) hm; simp only [map_sub, map_mul, N₁', map_natCast] at h; exact h
    field_simp [Nat.cast_ne_zero.mpr hN₀]; linear_combination hm'
  have hM₂_det : (M₂.1).det = D_o.1.1 := by
    have hσT : (quadSigmaGL2 F d g_T).det = 1 := Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, hσ_gT])
    have hT : g_T.det = 1 := Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, hg_T_1])
    have hV : g_V.det = 1 := Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, hg_V_0, huF_ne])
    rw [← Matrix.GeneralLinearGroup.val_det_apply M₂, hM₂_eq, hM₁_eq]; simp [hσT, hT, hV]; rfl
  have hdet_int : M₂.1 0 0 * M₂.1 1 1 - M₂.1 0 1 * cv.1 = D_o.1.1 := by rw [← hM₂_det, Matrix.det_fin_two, hM₂_10]
  have hM₂_01 : M₂.1 0 1 = (M₂.1 0 0 * M₂.1 1 1 - D_o.1.1) / cv.1 := by rw [eq_div_iff hcv_ne]; linear_combination -hdet_int
  have hp_eq : π q_a * π q_d = Ideal.Quotient.mk J D' := by
    rw [show π q_a = Ideal.Quotient.mk J a₂' by simp [q_a, π, Ideal.Quotient.factor_mk], show π q_d = Ideal.Quotient.mk J d₀' by rw [← Quotient.out_eq q_d]; rfl,
      ← map_mul, Ideal.Quotient.eq]; refine Ideal.mem_span_singleton.mpr ⟨b₂', Subtype.ext ?_⟩
    change (a₂' : F₀) * (d₀' : F₀) - (D' : F₀) = (c' : F₀) * (b₂' : F₀)
    calc (a₂' : F₀) * (d₀' : F₀) - (D' : F₀) = ((N₀ : F₀) * M₂.1 0 0) * ((N₀ : F₀) * M₂.1 1 1) - (N₀ : F₀) ^ 2 * D_o.1.1 := by
          change ((N₀ : F₀) * M₂.1 0 0) * (d₀' : F₀) - (N₀ : F₀) ^ 2 * D_o.1.1 = _; rw [hM₂_11, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN₀)]
      _ = (N₀ : F₀) ^ 2 * (M₂.1 0 1 * cv.1) := by linear_combination (N₀ : F₀) ^ 2 * hdet_int
      _ = ((N₀ : F₀) * cv.1) * ((N₀ : F₀) * M₂.1 0 1) := by ring
  let idx : Idx := ⟨D_o, cv, ⟨(q_a, q_d), hp_eq⟩, m⟩
  have hmat : (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹ : Matrix (Fin 2) (Fin 2) F₀) = matOf idx := by
    change M₂.1 = matOf idx; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> dsimp <;> simp only [matOf, idx]
    · exact hM₂_00
    · rw [hM₂_01, hM₂_00, hM₂_11]; rfl
    · exact hM₂_10
    · exact hM₂_11
  have h10 : (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹).1 1 0 ≠ 0 := by change M₂.1 1 0 ≠ 0; rw [hM₂_10]; exact hcv_ne
  have ho_eq_mk : (s_T * s_V) • o.1.out = ⟨QuadTwistedQuot.mk F 𝔫 γ₂, quadTwistedQuot_mk_out_offDiag_QTCU F 𝔫 σ_κ γ₂ h10⟩ := by
    apply Subtype.ext; rw [mul_smul]; change s_T.1 • (s_V.1 • o.1.out.1) = QuadTwistedQuot.mk F 𝔫 γ₂; rw [← hγ₀_eq]; rfl
  have ho_eq : o.1 = Quotient.mk'' ((s_T * s_V) • o.1.out) :=
    (Quotient.out_eq o.1).symm.trans (Quotient.sound ⟨(s_T * s_V)⁻¹, by change (s_T * s_V)⁻¹ • (s_T * s_V) • o.1.out = o.1.out; rw [← mul_smul, inv_mul_cancel, one_smul]⟩)
  refine ⟨idx, γ₂, h10, hmat, by rw [ho_eq, ho_eq_mk], ?_⟩
  have hint_eq : ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume =
      ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c γ₂.1 z‖ₑ) z ∂volume := by
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_surjective (s_T * s_V).1
    have hmp_s : MeasurePreserving (fun z : HilbertHalfSpace F₀ ↦ (s_T * s_V).1 • z) volume volume := by
      rw [show (fun z : HilbertHalfSpace F₀ ↦ ((s_T * s_V).1 : projGamma P₀ 𝔫₀ c) • z) = fun z ↦ δ.1 • z from funext fun z ↦ by rw [← hδ]; rfl]
      exact measurePreserving_gl2_hilbertHalfSpace δ.1
    have hF_meas := (quadTwistedTerm_measurable_QTCU F P₀ k φ c (QuadTwistedQuot.out F ((s_T * s_V) • o.1.out).1).1).indicator hE_meas
    have h_inv_pt (z : HilbertHalfSpace F₀) : E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z =
        E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F ((s_T * s_V) • o.1.out).1).1 z‖ₑ) ((s_T * s_V).1 • z) := by
      have hEs : (s_T * s_V).1 • z ∈ E ↔ z ∈ E := quadCuspStabF_smul_box F P₀ 𝔫 c σ_κ (s_T * s_V) z
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hEs.mpr hz)]
        change _ = ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F ((s_T * s_V).1 • o.1.out.1)).1 ((s_T * s_V).1 • z)‖ₑ
        exact (pGamma_quadTwisted_smul_eNorm F hσ P₀ k 𝔫 hφ c (s_T * s_V).1 o.1.out.1 z).symm
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hEs.mp hz)]
    calc ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume
        = ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F ((s_T * s_V) • o.1.out).1).1 z‖ₑ) ((s_T * s_V).1 • z) ∂volume := lintegral_congr h_inv_pt
      _ = ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F ((s_T * s_V) • o.1.out).1).1 z‖ₑ) z ∂volume := hmp_s.lintegral_comp hF_meas
      _ = ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c γ₂.1 z‖ₑ) z ∂volume := by
          rw [lintegral_indicator hE_meas, lintegral_indicator hE_meas]; refine setLIntegral_congr_fun hE_meas fun z _ ↦ ?_
          rw [ho_eq_mk]; obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫₀).subgroupOf (GL2Plus F₀)) γ₂
          rw [show (QuadTwistedQuot.out F (QuadTwistedQuot.mk F 𝔫 γ₂)).1 = γ₂.1 * a.1.1 from congrArg Subtype.val ha]
          exact quadTwistedTerm_mul_center_eNorm F P₀ 𝔫 hφ c γ₂.2 (Subgroup.mem_subgroupOf.mp a.2) z
  rw [hint_eq]; exact (quadTwisted_eNorm_box_le_QTCU F hσ P₀ k φ c hσ_κ hMφ_le hH_box_meas).trans_eq
    (by rw [show quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹ = M₂Of idx from Units.ext hmat])

end Lib.HilbertGalois
