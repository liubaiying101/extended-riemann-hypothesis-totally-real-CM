module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.QuadTwistedAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.QuadCentralUnitParity
import Lib.HilbertGalois.Quaternion.QuadTwistedEllUnfolding
import Lib.HilbertGalois.Quaternion.QuadTwistedHypVanishing
import Lib.HilbertGalois.Quaternion.QuadTwistedMixedVanishing
import Lib.HilbertGalois.Quaternion.QuadTwistedOrbitUnfold
import Lib.HilbertGalois.Quaternion.QuadTwistedTruncBounds
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Twisted Bergman trace formula on `F₀ = F(√d)` (`gl2_twisted_bergman_trace_eq_ellipticSum`)

Assembles the spectral side (`QuadTwistedSpectral` / `QuadTwistedTruncBounds`), kernel splitting
(`QuadTwistedKernelSplit`), twisted elliptic unfolding (`QuadTwistedEllUnfolding`), and twisted
split-hyperbolic and mixed vanishing (`QuadTwistedHypVanishing`, `QuadTwistedMixedVanishing`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
private lemma integrableOn_quadTwisted_kernelOn_siegelTruncSet {d k : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (pred : GL (Fin 2) (quadExtField F d) → Prop)
    (c : NarrowClassGroup (quadExtField F d)) (T : ℝ) :
    IntegrableOn
      (fun z ↦ bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z pred *
        ((prodIm z) ^ k : ℂ))
      (siegelTruncSet P₀ c T) (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) := by
  have : Countable (QuadTwistedQuot F d 𝔫) := instCountableQuadTwistedQuot F 𝔫
  have : IsFiniteMeasure (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) :=
    isFiniteMeasure_quotMeasureAt
      (isOpen_level1 (quadExtField F d)
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (quadExtLevel F d 𝔫).2))
      (isCompact_level1 (quadExtField F d) (quadExtLevel F d 𝔫).1) (componentRep P₀ c)
  obtain ⟨hγ₀, u, hu, hh⟩ := twistGamma_spec P₀ (quadExtLevel F d 𝔫)
    (quadSigmaGL2Adele F d (componentRep P₀ c))
  have hfun_eq : (fun z ↦ bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z pred *
        ((prodIm z) ^ k : ℂ)) =
      fun z ↦ ∑' y : QuadTwistedQuot F d 𝔫,
        if pred (QuadTwistedQuot.out F y).1 then
          quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
        else 0 := by
    ext z
    have hsum : Summable fun y : QuadTwistedQuot F d 𝔫 ↦
        if pred (QuadTwistedQuot.out F y).1 then
          bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
            (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F y).1
        else 0 :=
      (summable_bergmanTranslateTerm_norm P₀ hk3 (quadExtLevel F d 𝔫) hZ₀ hφ c _ hγ₀ hu hh
        (quadSigmaHalfSpace F d z) z).of_norm_bounded fun y ↦ by
        split_ifs
        · exact le_rfl
        · simp [norm_nonneg]
    change (∑' y : QuadTwistedQuot F d 𝔫,
        if pred (QuadTwistedQuot.out F y).1 then
          bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
            (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F y).1
        else 0) * ((prodIm z) ^ k : ℂ) = _
    rw [← hsum.tsum_mul_right]
    refine tsum_congr fun y ↦ ?_
    split_ifs <;> simp [quadTwistedTerm]
  have hterm_meas (y : QuadTwistedQuot F d 𝔫) :
      Measurable fun z ↦ if pred (QuadTwistedQuot.out F y).1 then
        quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z else 0 := by
    by_cases hp : pred (QuadTwistedQuot.out F y).1
    · simpa [hp] using (continuous_quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1).measurable
    · simp [hp]
  have hmeas : Measurable fun z ↦ bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
      (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z pred *
      ((prodIm z) ^ k : ℂ) := by
    rw [hfun_eq]
    exact Measurable.tsum hterm_meas
  obtain ⟨C, -, hC⟩ := quadTwistedTerm_norm_bound_siegelTruncSet F hσ P₀ hk3 𝔫 hZ₀ hφ c T
  refine (integrableOn_const (C := C) (hs := measure_ne_top _ _)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_siegelTruncSet P₀ c T)] with z hz
  have hsumm_q : Summable fun y : QuadTwistedQuot F d 𝔫 ↦
      ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ :=
    ((summable_bergmanTranslateTerm_norm P₀ hk3 (quadExtLevel F d 𝔫) hZ₀ hφ c _ hγ₀ hu hh
      (quadSigmaHalfSpace F d z) z).mul_right ((prodIm z) ^ k)).congr fun y ↦ by
      change ‖bergmanTranslateTerm _ _ _ _ _ _ _ (Quotient.out y).1‖ * (prodIm z) ^ k =
        ‖bergmanTranslateTerm _ _ _ _ _ _ _ (Quotient.out y).1 * ((prodIm z : ℝ) : ℂ) ^ k‖
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < prodIm z from prod_im_pos z)]
  have hsumm_p : Summable fun y : QuadTwistedQuot F d 𝔫 ↦
      if pred (QuadTwistedQuot.out F y).1 then
        quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
      else 0 :=
    hsumm_q.of_norm_bounded fun y ↦ by
      split_ifs
      · exact le_rfl
      · simp [norm_nonneg]
  rw [congrFun hfun_eq z]
  calc ‖∑' y : QuadTwistedQuot F d 𝔫,
        if pred (QuadTwistedQuot.out F y).1 then
          quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
        else 0‖
      ≤ ∑' y : QuadTwistedQuot F d 𝔫,
          ‖if pred (QuadTwistedQuot.out F y).1 then
            quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
          else 0‖ := norm_tsum_le_tsum_norm hsumm_p.norm
    _ ≤ ∑' y : QuadTwistedQuot F d 𝔫,
          ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ :=
        hsumm_p.norm.tsum_le_tsum (fun y ↦ by split_ifs <;> simp [norm_nonneg]) hsumm_q
    _ ≤ C := hC z hz

/-- **Twisted Bergman trace formula on `F₀ = quadExtField F d`** (`[F : ℚ] ≥ 2`, odd `k ≥ 3`):
expresses `Tr(σ ∘ φ₀ | CuspFormsChar k 𝔫₀ χ₀)` as the explicit twisted elliptic orbital sum of
`gl2Conv (K1 𝔫₀) (charProjTestFn 𝔫₀ χ₀ rep₀) φ₀`. -/
theorem gl2_twisted_bergman_trace_eq_ellipticSum
    (hg : 2 ≤ Module.finrank ℚ F) (d k : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    (w₁ w₂ : New.FinPlace (quadExtField F d)) (hw_ne : w₁ ≠ w₂)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀)
    (htr₀ : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), φ₀ g ≠ 0 →
      2 ≤ detOrdAt w₁ g + detOrdAt w₂ g ∧
      Valued.v (((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
      ((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁) = 1) :
    LinearMap.trace ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ))
      (((quadSigmaAction F d).restrict
        (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)) *
       ((gl2ConvLin (K1 (quadExtLevel F d 𝔫)) hφ₀).restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ₀ hf))) =
    ∑' c : Quotient (quadTwistedConjSetoid F d 𝔫),
      quadTwistedEllOrbitalTerm F d k 𝔫
        (gl2Conv (K1 (quadExtLevel F d 𝔫))
          (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀) c := by
  let _ := hd8; let _ := hk_odd; let _ := hw_ne
  let P₀ : PolarizationData (quadExtField F d) := Classical.arbitrary _
  let ψ := quadExtChar F d 𝔫 χ
  let φ := gl2Conv (K1 (quadExtLevel F d 𝔫)) (charProjTestFn (quadExtLevel F d 𝔫) ψ rep₀) φ₀
  have hconv : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ :=
    isGL2TestFn_gl2Conv (isGL2TestFn_charProjTestFn (quadExtLevel F d 𝔫) ψ rep₀) hφ₀
  have hZ₀ := fun ε hε ↦ quadExt_centralUnit_parity F (d := d) (k := k) h2 hσ 𝔫 hZ ε hε
  have hspec := tendsto_truncated_quadTwisted_spectral F hd h2 hσ hk3 𝔫 hZ χ rep₀ hrep₀ P₀ hφ₀
  have hgeo_lim :
      Tendsto
        (fun T : ℝ ↦
          (∑' c : NarrowClassGroup (quadExtField F d),
            ∫ z in siegelTruncSet P₀ c T,
              bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
                (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
                (IsQuadTwistedSplitHyp F d) * ((prodIm z) ^ k : ℂ)
                ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) +
          (∑' c : NarrowClassGroup (quadExtField F d),
            ∫ z in siegelTruncSet P₀ c T,
              bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
                (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
                (IsQuadTwistedMixed F d) * ((prodIm z) ^ k : ℂ)
                ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) +
          (∑' c : NarrowClassGroup (quadExtField F d),
            ∫ z in siegelTruncSet P₀ c T,
              bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
                (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
                (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
                ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)))
        atTop (nhds (∑' c : Quotient (quadTwistedConjSetoid F d 𝔫),
          quadTwistedEllOrbitalTerm F d k 𝔫 φ c)) := by
    have h1 := tendsto_truncated_quadTwisted_splitHyp_zero F hg hk3 h2 hσ P₀ 𝔫 hZ₀ hconv
    have h2' := tendsto_truncated_quadTwisted_mixed_zero F hk3 h2 hσ P₀ 𝔫 hZ₀ hconv
    have h3 := tendsto_truncated_quadTwisted_elliptic F h2 hσ P₀ hk3 𝔫 hZ₀ hconv
    simpa only [zero_add] using (h1.add h2').add h3
  have hfn_eq :
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup (quadExtField F d),
        ∫ z in siegelTruncSet P₀ c T,
          (∑' γ : GL2Plus (quadExtField F d) ⧸
              (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)),
            bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
              (quadSigmaHalfSpace F d z) z γ.out.1) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) =
      fun T : ℝ ↦
        (∑' c : NarrowClassGroup (quadExtField F d),
          ∫ z in siegelTruncSet P₀ c T,
            bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
              (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
              (IsQuadTwistedSplitHyp F d) * ((prodIm z) ^ k : ℂ)
              ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) +
        (∑' c : NarrowClassGroup (quadExtField F d),
          ∫ z in siegelTruncSet P₀ c T,
            bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
              (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
              (IsQuadTwistedMixed F d) * ((prodIm z) ^ k : ℂ)
              ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) +
        (∑' c : NarrowClassGroup (quadExtField F d),
          ∫ z in siegelTruncSet P₀ c T,
            bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
              (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
              (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
              ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) := by
    ext T
    let _ : Fintype (NarrowClassGroup (quadExtField F d)) := Fintype.ofFinite _
    have hsplit_c (c : NarrowClassGroup (quadExtField F d))
        (z : HilbertHalfSpace (quadExtField F d)) :
        (∑' γ : GL2Plus (quadExtField F d) ⧸
            (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)),
          bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
            (quadSigmaHalfSpace F d z) z γ.out.1) =
        bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedSplitHyp F d) +
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedMixed F d) +
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedElliptic F d) := by
      rw [quadTwistedKernel_split F h2 hσ hk3 𝔫 hZ₀ ψ rep₀ P₀ hwσ hφ₀ htr₀ c z]
      obtain ⟨hγ₀, u, hu, hh⟩ := twistGamma_spec P₀ (quadExtLevel F d 𝔫)
        (quadSigmaGL2Adele F d (componentRep P₀ c))
      have hsumm := summable_bergmanTranslateTerm_norm P₀ hk3 (quadExtLevel F d 𝔫) hZ₀ hconv
        c _ hγ₀ hu hh (quadSigmaHalfSpace F d z) z
      have hhyp_split :
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedHypAt F d) =
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
              (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
              (IsQuadTwistedSplitHyp F d) +
            bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
              (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
              (IsQuadTwistedMixed F d) := by
        have hs (p : GL (Fin 2) (quadExtField F d) → Prop) :
            Summable fun γ : GL2Plus (quadExtField F d) ⧸
                (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)) ↦
              if p γ.out.1 then
                bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
                  (quadSigmaHalfSpace F d z) z γ.out.1
              else 0 :=
          hsumm.of_norm_bounded fun γ ↦ by
            split_ifs
            · exact le_rfl
            · simp [norm_nonneg]
        rw [bergmanTranslateKernelOn, bergmanTranslateKernelOn, bergmanTranslateKernelOn,
          ← (hs (IsQuadTwistedSplitHyp F d)).tsum_add (hs (IsQuadTwistedMixed F d))]
        refine tsum_congr fun γ ↦ ?_
        by_cases hh' : IsQuadTwistedHypAt F d γ.out.1
        · by_cases hsp : IsQuadTwistedSplitHyp F d γ.out.1
          · have hnm : ¬ IsQuadTwistedMixed F d γ.out.1 := fun hm ↦ hm.2 hsp
            simp [hh', hsp, hnm]
          · have hm : IsQuadTwistedMixed F d γ.out.1 := ⟨hh', hsp⟩
            simp [hh', hsp, hm]
        · have hnsp : ¬ IsQuadTwistedSplitHyp F d γ.out.1 := fun hsp ↦ hh' hsp.1
          have hnm : ¬ IsQuadTwistedMixed F d γ.out.1 := fun hm ↦ hh' hm.1
          simp [hh', hnsp, hnm]
      rw [hhyp_split]
    have hint_c (c : NarrowClassGroup (quadExtField F d)) :
        ∫ z in siegelTruncSet P₀ c T,
          (∑' γ : GL2Plus (quadExtField F d) ⧸
              (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)),
            bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
              (quadSigmaHalfSpace F d z) z γ.out.1) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) =
        (∫ z in siegelTruncSet P₀ c T,
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedSplitHyp F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) +
        (∫ z in siegelTruncSet P₀ c T,
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedMixed F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) +
        (∫ z in siegelTruncSet P₀ c T,
          bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
            (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
            (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)) := by
      have h1 := integrableOn_quadTwisted_kernelOn_siegelTruncSet F hσ P₀ hk3 𝔫 hZ₀ hconv
        (IsQuadTwistedSplitHyp F d) c T
      have h2'' := integrableOn_quadTwisted_kernelOn_siegelTruncSet F hσ P₀ hk3 𝔫 hZ₀ hconv
        (IsQuadTwistedMixed F d) c T
      have h3 := integrableOn_quadTwisted_kernelOn_siegelTruncSet F hσ P₀ hk3 𝔫 hZ₀ hconv
        (IsQuadTwistedElliptic F d) c T
      simp_rw [hsplit_c c, add_mul]
      exact (integral_add (h1.add h2'') h3).trans (congrArg (· + _) (integral_add h1 h2''))
    simp_rw [hint_c]
    rw [Summable.tsum_add (Summable.of_finite.add Summable.of_finite) Summable.of_finite,
      Summable.tsum_add Summable.of_finite Summable.of_finite]
  rw [hfn_eq] at hspec
  exact tendsto_nhds_unique hspec hgeo_lim

end Lib.HilbertGalois
