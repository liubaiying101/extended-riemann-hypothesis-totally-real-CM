module

public import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiagAux
public import Lib.HilbertGalois.Quaternion.QuadTwistedKernelSplit
import Lib.HilbertGalois.Quaternion.BergmanTwistedSpectral
import Lib.HilbertGalois.Quaternion.GL2HyperbolicSetup
import Lib.HilbertGalois.Quaternion.QuadTwistedMixedInt
import Lib.HilbertGalois.Quaternion.QuadTwistedMixedOrbit
import Lib.HilbertGalois.Quaternion.QuadTwistedOrbitUnfold
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Vanishing of twisted mixed hyperbolic orbits in the truncated twisted Bergman trace (`k ≥ 3`)

* `tendsto_truncated_quadTwisted_mixed_zero`: passes `T → ∞` via dominated convergence using
  `lintegral_quadTwisted_mixed_quotMeasure_lt_top` + `exists_mem_siegelTruncSet`, unfolds over
  `projGamma P₀ (quadExtLevel F d 𝔫) c`-orbits via `integral_projGamma_orbit_eq_stabilizer`, and
  kills each orbit via `integral_quadTwistedTerm_mixed_orbit_eq_zero`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

private def mixedTwistedIntegrand (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    {𝔫 : (Ideal (𝓞 F))⁰} (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ)
    (c : NarrowClassGroup (quadExtField F d)) (y : QuadTwistedQuot F d 𝔫)
    (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
  if IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1 then
    quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
  else 0

private lemma mixedTwistedIntegrand_smul
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d))
    (δ : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫)
    (z : HilbertHalfSpace (quadExtField F d)) :
    mixedTwistedIntegrand F P₀ k φ c (δ • y) (δ • z) = mixedTwistedIntegrand F P₀ k φ c y z := by
  dsimp only [mixedTwistedIntegrand]
  by_cases hy : IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1
  · simp only [hy, (isQuadTwistedMixed_out_smul_iff F h2 hσ P₀ 𝔫 c δ y).mpr hy, ↓reduceIte]
    exact quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c δ y z
  · simp only [hy, mt (isQuadTwistedMixed_out_smul_iff F h2 hσ P₀ 𝔫 c δ y).mp hy, ↓reduceIte]

/-- For `k ≥ 3`, the twisted mixed hyperbolic contribution to the truncated twisted diagonal
Bergman integral over `siegelTruncSet P₀ c T` vanishes as `T → ∞`. -/
theorem tendsto_truncated_quadTwisted_mixed_zero
    {k : ℕ} (hk : 3 ≤ k)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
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
            (IsQuadTwistedMixed F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
      atTop (nhds 0) := by
  let F₀ := quadExtField F d
  let 𝔫₀ := quadExtLevel F d 𝔫
  let _ : Fintype (NarrowClassGroup F₀) := Fintype.ofFinite _
  have h_tendsto_c (c : NarrowClassGroup F₀) :
      Tendsto (fun T : ℝ ↦
        ∫ z in siegelTruncSet P₀ c T,
          bergmanTranslateKernelOn P₀ k 𝔫₀ φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedMixed F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ 𝔫₀ c))
        atTop (nhds 0) := by
    let μ := hilbertQuotMeasure P₀ 𝔫₀ c
    let g_c : HilbertHalfSpace F₀ → ℂ := fun z ↦
      bergmanTranslateKernelOn P₀ k 𝔫₀ φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
        (IsQuadTwistedMixed F d) * ((prodIm z) ^ k : ℂ)
    have h_eq (z : HilbertHalfSpace F₀) :
        g_c z = ∑' y : QuadTwistedQuot F d 𝔫, mixedTwistedIntegrand F P₀ k φ c y z := by
      obtain ⟨hγ₀, _, hu, hh⟩ :=
        twistGamma_spec P₀ 𝔫₀ (quadSigmaGL2Adele F d (componentRep P₀ c))
      have hsumm_raw : Summable fun γ : QuadTwistedQuot F d 𝔫 ↦
          if IsQuadTwistedMixed F d (QuadTwistedQuot.out F γ).1 then
            bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
              (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F γ).1
          else 0 :=
        (summable_bergmanTranslateTerm_norm P₀ hk 𝔫₀ hZ₀ hφ c _ hγ₀ hu hh
          (quadSigmaHalfSpace F d z) z).of_norm_bounded fun γ ↦ by
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
      dsimp only [g_c, bergmanTranslateKernelOn]
      change (∑' γ : QuadTwistedQuot F d 𝔫,
        if IsQuadTwistedMixed F d (QuadTwistedQuot.out F γ).1 then
          bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
            (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F γ).1
        else 0) * ((prodIm z) ^ k : ℂ) = _
      rw [← hsumm_raw.tsum_mul_right]
      refine tsum_congr fun y ↦ ?_
      dsimp only [mixedTwistedIntegrand, quadTwistedTerm]
      split_ifs <;> ring
    have hmeas_y (y : QuadTwistedQuot F d 𝔫) : Measurable (mixedTwistedIntegrand F P₀ k φ c y) := by
      by_cases hy : IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1
      · have hfn : mixedTwistedIntegrand F P₀ k φ c y =
            quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 :=
          funext fun z ↦ by dsimp only [mixedTwistedIntegrand]; simp only [hy, ↓reduceIte]
        rw [hfn]; exact (continuous_quadTwistedTerm F P₀ k φ c _).measurable
      · have hfn : mixedTwistedIntegrand F P₀ k φ c y = fun _ ↦ 0 :=
          funext fun z ↦ by dsimp only [mixedTwistedIntegrand]; simp only [hy, ↓reduceIte]
        rw [hfn]; exact measurable_const
    have hg_meas : Measurable g_c := by
      rw [show g_c = fun z ↦ ∑' y : QuadTwistedQuot F d 𝔫, mixedTwistedIntegrand F P₀ k φ c y z
        from funext h_eq]
      exact Measurable.tsum hmeas_y
    have h_enorm_eq (z : HilbertHalfSpace F₀) :
        ∑' y : QuadTwistedQuot F d 𝔫, ‖mixedTwistedIntegrand F P₀ k φ c y z‖ₑ =
          ∑' y : {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1},
            ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ := by
      have hsub : ∑' y : {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1},
            ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ =
          ∑' y : QuadTwistedQuot F d 𝔫,
            ({y : QuadTwistedQuot F d 𝔫 | IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1}).indicator
              (fun y ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) y :=
        tsum_subtype
          {y : QuadTwistedQuot F d 𝔫 | IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1}
          fun y ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ
      rw [hsub]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1 <;>
        simp [mixedTwistedIntegrand, Set.indicator, hy]
    have h_lintegral_all :
        ∫⁻ z, (∑' y : QuadTwistedQuot F d 𝔫, ‖mixedTwistedIntegrand F P₀ k φ c y z‖ₑ) ∂μ < ⊤ := by
      simp_rw [h_enorm_eq]
      exact lintegral_quadTwisted_mixed_quotMeasure_lt_top F h2 hσ P₀ hk 𝔫 hZ₀ hφ c
    have hg_int : Integrable g_c μ := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖g_c z‖ₑ ∂μ < ⊤
      refine (lintegral_mono fun z ↦ ?_).trans_lt h_lintegral_all
      rw [h_eq]
      exact eNorm_tsum_le_tsum_eNorm
    have h_sum_lt :
        (∑' y : QuadTwistedQuot F d 𝔫, ∫⁻ z, ‖mixedTwistedIntegrand F P₀ k φ c y z‖ₑ ∂μ) < ⊤ := by
      rw [← lintegral_tsum fun y ↦ (hmeas_y y).eNorm.aemeasurable]
      exact h_lintegral_all
    have h_global_zero : ∫ z, g_c z ∂μ = 0 := by
      let e_orb := orbitSigmaEquiv (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫)
      have hsumm_int : Summable fun y : QuadTwistedQuot F d 𝔫 ↦
          ∫ z, mixedTwistedIntegrand F P₀ k φ c y z ∂μ :=
        Summable.of_eNorm
          ((tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm _).trans_lt h_sum_lt).ne
      have hint_all := integral_tsum (μ := μ)
        (fun y : QuadTwistedQuot F d 𝔫 ↦ (hmeas_y y).aestronglyMeasurable) h_sum_lt.ne
      have h_sig := (hsumm_int.comp_injective e_orb.injective).tsum_sigma'
        (fun _ ↦ (hsumm_int.comp_injective e_orb.injective).comp_injective
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
      dsimp only [Function.comp_apply] at h_sig
      have he_orb
          (o : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫))
          (w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out) : e_orb ⟨o, w⟩ = w.1 := rfl
      rw [show g_c = fun z ↦ ∑' y : QuadTwistedQuot F d 𝔫, mixedTwistedIntegrand F P₀ k φ c y z
          from funext h_eq,
        hint_all, ← e_orb.tsum_eq, h_sig]
      simp_rw [he_orb]
      have h_orb_zero
          (o : MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫)) :
          ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out,
            ∫ z, mixedTwistedIntegrand F P₀ k φ c w.1 z ∂μ = 0 := by
        have hinj :
            Function.Injective (fun w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out ↦ w.1) :=
          Subtype.coe_injective
        have hfin_o : (∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out,
            ∫⁻ z, ‖mixedTwistedIntegrand F P₀ k φ c w.1 z‖ₑ ∂μ) < ⊤ :=
          (tsum_comp_le_tsum_of_injective hinj
            (fun y ↦ ∫⁻ z, ‖mixedTwistedIntegrand F P₀ k φ c y z‖ₑ ∂μ)).trans_lt h_sum_lt
        have hlt_w := lintegral_tsum (μ := μ)
          fun w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out ↦ (hmeas_y w.1).eNorm.aemeasurable
        have h_orb_lt : ∫⁻ z, (∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out,
            ‖mixedTwistedIntegrand F P₀ k φ c w.1 z‖ₑ) ∂μ < ⊤ := hlt_w ▸ hfin_o
        have hint_o := integral_tsum (μ := μ)
          (fun w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out ↦
            (hmeas_y w.1).aestronglyMeasurable) hfin_o.ne
        rw [← hint_o,
          (integral_projGamma_orbit_eq_stabilizer P₀ 𝔫₀ c hmeas_y
            (mixedTwistedIntegrand_smul F h2 hσ P₀ 𝔫 hZ₀ hφ c) o.out (Or.inl h_orb_lt)).2.2.2]
        have hstab_int := (integral_projGamma_orbit_eq_stabilizer P₀ 𝔫₀ c hmeas_y
          (mixedTwistedIntegrand_smul F h2 hσ P₀ 𝔫 hZ₀ hφ c) o.out (Or.inl h_orb_lt)).2.2.1
        by_cases hy : IsQuadTwistedMixed F d (QuadTwistedQuot.out F o.out).1
        · have hfn : mixedTwistedIntegrand F P₀ k φ c o.out =
              quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out).1 :=
            funext fun z ↦ by dsimp only [mixedTwistedIntegrand]; simp only [hy, ↓reduceIte]
          rw [hfn] at hstab_int ⊢
          exact integral_quadTwistedTerm_mixed_orbit_eq_zero F h2 hσ P₀ hk 𝔫 hZ₀ hφ c o.out hy.1
            hstab_int
        · simp_rw [show ∀ z, mixedTwistedIntegrand F P₀ k φ c o.out z = 0 from
            fun z ↦ by dsimp only [mixedTwistedIntegrand]; simp only [hy, ↓reduceIte]]
          simp
      simp_rw [h_orb_zero, tsum_zero]
    rw [← h_global_zero]
    rw [show (fun T : ℝ ↦ ∫ z in siegelTruncSet P₀ c T, g_c z ∂μ) =
        fun T : ℝ ↦ ∫ z, (siegelTruncSet P₀ c T).indicator g_c z ∂μ from
      funext fun T ↦ (integral_indicator (measurableSet_siegelTruncSet P₀ c T)).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g_c z‖)
      (Eventually.of_forall fun T ↦
        hg_int.aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P₀ c T))
      (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _)
      hg_int.norm (ae_of_all _ fun z ↦ ?_)
    obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P₀ c z
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop T₀).mono fun T hT ↦
      (Set.indicator_of_mem (hT₀ T hT) g_c).symm)
  simp_rw [tsum_fintype]
  simpa using tendsto_finsetSum Finset.univ fun c _ ↦ h_tendsto_c c

end Lib.HilbertGalois
