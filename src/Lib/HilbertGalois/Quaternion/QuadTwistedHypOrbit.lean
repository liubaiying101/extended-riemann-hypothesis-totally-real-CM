module

public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
public import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiagAux
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.QuadPairHypTrunc
import Lib.HilbertGalois.Quaternion.QuadPairJointL1
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiag
import Lib.HilbertGalois.Quaternion.QuadTwistedHypStab
import Lib.HilbertGalois.Quaternion.QuadTwistedOrbitUnfold
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Twisted split-hyperbolic single-orbit vanishing on two-cusp truncation domains

For `[F : ℚ] ≥ 2`, `k ≥ 3`, any split-hyperbolic `y ∈ QuadTwistedQuot F d 𝔫`, and EVERY
`T > N(periodIdeal P₀ c)`, the twisted orbital integral of `quadTwistedTerm` over
`quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T` modulo
`stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y` vanishes identically
(`integral_quadTwistedHypTruncDomain_eq_zero`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField ENNReal

namespace Lib.HilbertGalois

private lemma diag_smul_uhpUTEquiv_qtho {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    (h01 : M.1 0 1 = 0) (h10 : M.1 1 0 = 0) (u t : ℝ) :
    M • uhpUTEquiv (u, t) = uhpUTEquiv (u, t + Real.log (M.1 0 0 / M.1 1 1)) := by
  have hprod : M.1 0 0 * M.1 1 1 = (M.det : ℝ) := by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h01, h10]; ring
  have h11_ne : M.1 1 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; linarith
  have hr_pos : 0 < M.1 0 0 / M.1 1 1 := by
    rw [div_eq_mul_inv, show M.1 0 0 * (M.1 1 1)⁻¹ = (M.1 0 0 * M.1 1 1) * ((M.1 1 1) ^ 2)⁻¹ by field_simp [h11_ne], hprod]
    exact mul_pos hM (inv_pos.mpr (sq_pos_of_ne_zero h11_ne))
  apply UpperHalfPlane.ext
  have hcoe : ((M • uhpUTEquiv (u, t) : UpperHalfPlane) : ℂ) = ((M.1 0 0 / M.1 1 1 : ℝ) : ℂ) * ((uhpUTEquiv (u, t) : UpperHalfPlane) : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hM]; simp only [UpperHalfPlane.num, UpperHalfPlane.denom, h01, h10, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr h11_ne]
  change _ = ((uhpUTEquiv (u, t + Real.log (M.1 0 0 / M.1 1 1)) : UpperHalfPlane) : ℂ); rw [hcoe]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, uhpUTEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, UpperHalfPlane.coe_mk, Real.exp_add, Real.exp_log hr_pos] <;> ring

private lemma measurePreserving_eShear_qtho {W : Type*} [MeasurableSpace W] {ν : Measure W} [SigmaFinite ν]
    (sumFn : W → ℝ) (hsum : Measurable sumFn) :
    let e : ℝ × W ≃ᵐ ℝ × W :=
      { toFun := fun p ↦ (p.1 + sumFn p.2, p.2), invFun := fun p ↦ (p.1 - sumFn p.2, p.2)
        left_inv := fun p ↦ Prod.ext (by simp) rfl, right_inv := fun p ↦ Prod.ext (by simp) rfl
        measurable_toFun := (measurable_fst.add (hsum.comp measurable_snd)).prodMk measurable_snd
        measurable_invFun := (measurable_fst.sub (hsum.comp measurable_snd)).prodMk measurable_snd }
    MeasurePreserving e (volume.prod ν) (volume.prod ν) := by
  intro e; refine ⟨e.measurable, ?_⟩; ext A hA
  rw [Measure.map_apply e.measurable hA, ← lintegral_indicator_one (e.measurable hA), lintegral_prod_symm _ (measurable_one.indicator (e.measurable hA)).aemeasurable]
  symm; rw [← lintegral_indicator_one hA, lintegral_prod_symm _ (measurable_one.indicator hA).aemeasurable]
  exact lintegral_congr fun w ↦ by simpa [e, Set.indicator_apply] using (lintegral_add_right_eq_self (fun t : ℝ ↦ A.indicator (1 : ℝ × W → ℝ≥0∞) (t, w)) (sumFn w)).symm

private def eRaw_qtho : (ℝ × ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun p := ((p.1.1, p.2), (p.1.2.1, p.2 + p.1.2.2))
  invFun q := ((q.1.1, q.2.1, q.2.2 - q.1.2), q.1.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd).prodMk (measurable_fst.snd.fst.prodMk (measurable_snd.add measurable_fst.snd.snd))
  measurable_invFun := (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.sub measurable_fst.snd))).prodMk measurable_fst.snd

private lemma measurePreserving_eRaw_qtho : MeasurePreserving eRaw_qtho (volume.prod volume) (volume.prod volume) := by
  refine ⟨eRaw_qtho.measurable, ?_⟩; ext A hA
  rw [Measure.map_apply eRaw_qtho.measurable hA, ← lintegral_indicator_one (eRaw_qtho.measurable hA), ← lintegral_indicator_one hA]
  have hmA : Measurable (A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)) := measurable_one.indicator hA
  have hmL : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ A.indicator 1 (eRaw_qtho p) := hmA.comp eRaw_qtho.measurable
  change ∫⁻ p : (ℝ × ℝ × ℝ) × ℝ, A.indicator 1 (eRaw_qtho p) ∂(volume.prod volume) = _
  rw [lintegral_prod_symm _ hmL.aemeasurable]
  have hL_in (t₁ : ℝ) : ∫⁻ p₁ : ℝ × ℝ × ℝ, A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (eRaw_qtho (p₁, t₁)) ∂volume =
      ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ∫⁻ t₂ : ℝ, A.indicator 1 ((u₁, t₁), (u₂, t₂)) ∂volume ∂volume ∂volume := by
    rw [Measure.volume_eq_prod, lintegral_prod (fun p₁ : ℝ × ℝ × ℝ ↦ A.indicator 1 (eRaw_qtho (p₁, t₁)))
      (hmL.comp (measurable_id.prodMk (measurable_const (a := t₁)))).aemeasurable]
    refine lintegral_congr fun u₁ ↦ ?_
    rw [Measure.volume_eq_prod, lintegral_prod (fun p₂ : ℝ × ℝ ↦ A.indicator 1 (eRaw_qtho ((u₁, p₂), t₁)))
      (hmL.comp ((measurable_const.prodMk measurable_id).prodMk (measurable_const (a := t₁)))).aemeasurable]
    exact lintegral_congr fun u₂ ↦ by simpa [eRaw_qtho] using lintegral_add_left_eq_self (fun t₂ : ℝ ↦ A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) ((u₁, t₁), (u₂, t₂))) t₁
  have hq_eq (q₁ : ℝ × ℝ) : ∫⁻ q₂ : ℝ × ℝ, A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (q₁, q₂) ∂volume =
      ∫⁻ u₂ : ℝ, ∫⁻ t₂ : ℝ, A.indicator 1 (q₁, (u₂, t₂)) ∂volume ∂volume := by
    rw [Measure.volume_eq_prod, lintegral_prod (fun q₂ : ℝ × ℝ ↦ A.indicator 1 (q₁, q₂)) (hmA.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp_rw [hL_in, ← hq_eq]
  rw [← lintegral_prod_symm (fun q₁ : ℝ × ℝ ↦ ∫⁻ q₂ : ℝ × ℝ, A.indicator 1 (q₁, q₂) ∂volume) hmA.lintegral_prod_right'.aemeasurable,
    ← Measure.volume_eq_prod, lintegral_prod _ hmA.aemeasurable]

private def e1D_qtho : (ℝ × ℝ × ℝ) × ℝ ≃ᵐ UpperHalfPlane × UpperHalfPlane := eRaw_qtho.trans (uhpUTEquiv.prodCongr uhpUTEquiv)
private lemma measurePreserving_e1D_qtho : MeasurePreserving e1D_qtho (volume.prod volume) volume := by
  rw [Measure.volume_eq_prod]; exact (measurePreserving_uhpUTEquiv.prod measurePreserving_uhpUTEquiv).comp measurePreserving_eRaw_qtho

private lemma measurable_hypPairKernel1D_qtho (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2 := by
  have hmap : Measurable (fun p : ℝ × ℝ × ℝ ↦ (uhpUTEquiv (p.1, 0), uhpUTEquiv p.2)) :=
    (uhpUTEquiv.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk (uhpUTEquiv.measurable.comp measurable_snd)
  have hm0 := (continuous_bergmanPairDiag1D k (TauCeti.diagGL ![Units.mk0 r₁ hr₁, 1]) (TauCeti.diagGL ![Units.mk0 r₂ hr₂, 1])).measurable.comp hmap
  dsimp only [Function.comp_def] at hm0; simpa only [hypPairKernel1D, hr₁, hr₂, ne_eq, not_false_eq_true, and_self, ↓reduceDIte] using hm0

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

omit [NumberField.IsTotallyReal F] in
private lemma quadTwistedArch_conj_smul_qtho (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (k : ℕ)
    {δ γ : GL (Fin 2) (quadExtField F d)} (hδ : δ ∈ GL2Plus (quadExtField F d)) (hγ : γ ∈ GL2Plus (quadExtField F d))
    (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedArch F k (quadSigmaGL2 F d δ * γ * δ⁻¹) (δ • z) = quadTwistedArch F k γ z := by
  have hσδ : quadSigmaGL2 F d δ ∈ GL2Plus (quadExtField F d) := quadSigmaGL2_mem_GL2Plus F hδ
  have hsmul : (quadSigmaGL2 F d δ * γ * δ⁻¹) • (δ • z) = quadSigmaGL2 F d δ • (γ • z) := by rw [← mul_smul, show quadSigmaGL2 F d δ * γ * δ⁻¹ * δ = quadSigmaGL2 F d δ * γ by group, mul_smul]
  have hB := bergmanKernel_smul k hσδ (quadSigmaHalfSpace F d z) (γ • z); rw [automorphyFactor_quadSigma F hσ] at hB
  have hinv : conj (automorphyFactor (k : ℤ) δ⁻¹ (δ • z)) * conj (automorphyFactor (k : ℤ) δ z) = 1 := by rw [← map_mul, automorphyFactor_inv_smul_mul (k : ℤ) hδ, map_one]
  simp only [quadTwistedArch]; rw [hsmul, quadSigmaHalfSpace_smul F, automorphyFactor_mul_of_mem (k : ℤ) (mul_mem hσδ hγ) (inv_mem hδ) (δ • z),
    inv_smul_smul, automorphyFactor_mul_of_mem (k : ℤ) hσδ hγ z, map_mul, map_mul, prodIm_smul_eq k hδ z]
  linear_combination (conj (automorphyFactor (k : ℤ) δ⁻¹ (δ • z)) * conj (automorphyFactor (k : ℤ) δ z) * ((prodIm z) ^ k : ℂ) * conj (automorphyFactor (k : ℤ) γ z)) * hB +
    (bergmanKernel (quadExtField F d) k (quadSigmaHalfSpace F d z) (γ • z) * conj (automorphyFactor (k : ℤ) γ z) * ((prodIm z) ^ k : ℂ)) * hinv

omit [NumberField.IsTotallyReal F] in
private lemma projGamma_smul_out_qtho (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d)) (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (z : HilbertHalfSpace (quadExtField F d)) :
    q • z = q.out.1 • z := by
  funext w; rw [HilbertModularForms.smul_apply]
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

/-- **Twisted split-hyperbolic single-orbit vanishing**: for `[F : ℚ] ≥ 2`, `k ≥ 3`,
any split-hyperbolic `y ∈ QuadTwistedQuot F d 𝔫`, and EVERY `T > N(periodIdeal P₀ c)`, the
twisted orbital integral over `quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T`
modulo `stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y` vanishes identically. -/
theorem integral_quadTwistedHypTruncDomain_eq_zero
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d)) (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (y : QuadTwistedQuot F d 𝔫) (hy : IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y).1)
    {T : ℝ} (hT : (FractionalIdeal.absNorm (periodIdeal P₀ c : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) : ℝ) < T) :
    ∫ z in quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T, quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
      ∂(quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y)) = 0 := by
  classical
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫; let γ := (QuadTwistedQuot.out F y).1
  have hγ_pos : γ ∈ GL2Plus F₀ := (QuadTwistedQuot.out F y).2
  obtain ⟨σ_d, a₁, a₂, μ₁, μ₂, hσd_det, hdiag, ha₁, ha₂, hμ_ne, ha_pos, -⟩ := exists_sl2_twistedDiag_of_isQuadTwistedSplitHyp F h2 hσ hγ_pos hy
  have hσd_pos : σ_d ∈ GL2Plus F₀ := by rw [mem_GL2Plus_iff, hσd_det, NumberField.isTotallyPositive_iff]; intro _ _; simp only [map_one]; exact zero_lt_one
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let S := MulAction.stabilizer (projGamma P₀ 𝔫₀ c) y; let V' := {τ : InfinitePlace F // τ ≠ τ₀} → ℝ
  obtain ⟨D', hD'_meas, -, hD'_vol, hD'_cov⟩ := exists_quadStab_fundDomain F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ τ₀
  let eSplit : (InfinitePlace F → ℝ) ≃ᵐ ℝ × V' := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (fun τ ↦ τ = τ₀)).trans
    ((MeasurableEquiv.funUnique _ ℝ).prodCongr (MeasurableEquiv.refl V'))
  have hmp_eSplit : MeasurePreserving eSplit volume (volume.prod volume) := ((volume_preserving_funUnique {τ : InfinitePlace F // τ = τ₀} ℝ).prod
    (MeasurePreserving.id volume)).comp (by rw [← Measure.volume_eq_prod]; convert volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (fun τ ↦ τ = τ₀))
  let sumFn : V' → ℝ := fun t' ↦ ∑ τ' : {τ // τ ≠ τ₀}, t' τ'
  let eShear : ℝ × V' ≃ᵐ ℝ × V' :=
    { toFun := fun p ↦ (p.1 + sumFn p.2, p.2), invFun := fun p ↦ (p.1 - sumFn p.2, p.2), left_inv := fun p ↦ Prod.ext (by simp) rfl, right_inv := fun p ↦ Prod.ext (by simp) rfl
      measurable_toFun := (measurable_fst.add ((Finset.measurable_sum _ fun τ' _ ↦ measurable_pi_apply τ').comp measurable_snd)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub ((Finset.measurable_sum _ fun τ' _ ↦ measurable_pi_apply τ').comp measurable_snd)).prodMk measurable_snd }
  let eT : ℝ × V' ≃ᵐ (InfinitePlace F → ℝ) := eShear.symm.trans eSplit.symm
  have hmp_eT : MeasurePreserving eT (volume.prod volume) volume :=
    hmp_eSplit.symm.comp (measurePreserving_eShear_qtho (ν := (volume : Measure V')) sumFn (Finset.measurable_sum _ fun τ' _ ↦ measurable_pi_apply τ')).symm
  let ePair : (InfinitePlace F → ℝ × ℝ × ℝ) × (ℝ × V') ≃ᵐ (InfinitePlace F → UpperHalfPlane × UpperHalfPlane) :=
    ((MeasurableEquiv.refl _).prodCongr eT).trans ((MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ × ℝ) ℝ (InfinitePlace F)).symm.trans (MeasurableEquiv.piCongrRight fun _ ↦ e1D_qtho))
  let eSmul : HilbertHalfSpace F₀ ≃ᵐ HilbertHalfSpace F₀ :=
    { toEquiv := MulAction.toPerm (σ_d⁻¹ : GL (Fin 2) F₀)
      measurable_toFun := measurable_pi_iff.mpr fun w ↦ (continuous_const_smul (toGLReal w σ_d⁻¹)).measurable.comp (measurable_pi_apply w)
      measurable_invFun := measurable_pi_iff.mpr fun w ↦ (continuous_const_smul (toGLReal w σ_d)).measurable.comp (measurable_pi_apply w) }
  let eCoord : (InfinitePlace F → ℝ × ℝ × ℝ) × (ℝ × V') ≃ᵐ HilbertHalfSpace F₀ := (ePair.trans (quadPairMeasurableEquiv F h2 hσ)).trans eSmul
  have hmp_eCoord : MeasurePreserving eCoord (volume.prod (volume.prod volume)) volume :=
    (measurePreserving_gl2_hilbertHalfSpace σ_d⁻¹).comp ((measurePreserving_quadPairMeasurableEquiv F h2 hσ).comp ((volume_preserving_pi fun _ ↦ measurePreserving_e1D_qtho).comp
      ((volume_measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ × ℝ) ℝ (InfinitePlace F)).symm.comp ((MeasurePreserving.id volume).prod hmp_eT))))
  have hesp0 (s_sum : ℝ) (v : V') : eT (s_sum, v) τ₀ = s_sum - sumFn v := by simp [eT, eSplit, eShear, MeasurableEquiv.prodCongr]
  have hesp1 (s_sum : ℝ) (v : V') (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : eT (s_sum, v) τ = v ⟨τ, hτ⟩ := by simp [eT, eSplit, eShear, MeasurableEquiv.prodCongr, hτ]; rfl
  have hsum_t (s_sum : ℝ) (t' : V') : ∑ τ : InfinitePlace F, eT (s_sum, t') τ = s_sum := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀, hesp0, Finset.sum_congr rfl fun τ' _ ↦ hesp1 s_sum t' τ'.1 τ'.2]; ring
  let D_H : Set (HilbertHalfSpace F₀) := {z | (eCoord.symm z).2.2 ∈ D'}; have hD_H_meas : MeasurableSet D_H := (measurable_snd.comp (measurable_snd.comp eCoord.symm.measurable)) hD'_meas
  have hcov_H : ∀ z : HilbertHalfSpace F₀, ∑' s : S, D_H.indicator (1 : HilbertHalfSpace F₀ → ℝ≥0∞) (s • z) = ((1 : ℕ) : ℝ≥0∞) := fun z ↦ by
    obtain ⟨⟨p, t_half, t'⟩, hz⟩ : ∃ q, eCoord q = z := ⟨eCoord.symm z, eCoord.apply_symm_apply z⟩; subst hz
    let l : S → V' := fun s τ' ↦ Real.log (realEmb (quadPlaceSection F d τ'.1) ((σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1))
    have hact (s : S) : eCoord.symm (s • eCoord (p, (t_half, t'))) = (p, (t_half, t' + l s)) := by
      rw [eCoord.symm_apply_eq]; apply eSmul.symm.injective
      rw [show eSmul.symm (eCoord (p, (t_half, t' + l s))) = quadPairMeasurableEquiv F h2 hσ (ePair (p, (t_half, t' + l s))) from eSmul.left_inv _]
      obtain ⟨-, hD01, hD10, ε, hε⟩ := quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s
      let D := σ_d * s.1.out.1 * σ_d⁻¹; have hD_pos : D ∈ GL2Plus F₀ := mul_mem (mul_mem hσd_pos s.1.out.2.1) (inv_mem hσd_pos)
      have hsmul_D : eSmul.symm (s • eCoord (p, (t_half, t'))) = D • quadPairMeasurableEquiv F h2 hσ (ePair (p, (t_half, t'))) := by
        change σ_d • ((s.1 : projGamma P₀ 𝔫₀ c) • (σ_d⁻¹ • quadPairMeasurableEquiv F h2 hσ (ePair (p, (t_half, t'))))) = _
        rw [projGamma_smul_out_qtho F P₀ 𝔫 c s.1, ← mul_smul, ← mul_smul]
      rw [hsmul_D]; funext w; rw [← (quadPlacePairEquiv F h2 hσ).apply_symm_apply w]
      have hD_ut (w' : InfinitePlace F₀) (u t : ℝ) : toGLReal w' D • uhpUTEquiv (u, t) = uhpUTEquiv (u, t + Real.log (realEmb (w'.comap (algebraMap F F₀)) ((ε.1 : 𝓞 F) : F))) := by
        have h01' : (toGLReal w' D).1 0 1 = 0 := by simp [toGLReal]; exact hD01
        have h10' : (toGLReal w' D).1 1 0 = 0 := by simp [toGLReal]; exact hD10
        have hr_eq : (toGLReal w' D).1 0 0 / (toGLReal w' D).1 1 1 = realEmb (w'.comap (algebraMap F F₀)) ((ε.1 : 𝓞 F) : F) := by
          rw [← realEmb_algebraMap_comap_qths F w']; change realEmb w' ((σ_d * s.1.out.1 * σ_d⁻¹).1 0 0) / realEmb w' ((σ_d * s.1.out.1 * σ_d⁻¹).1 1 1) = _; rw [← map_div₀, ← hε]
        rw [← hr_eq]; exact diag_smul_uhpUTEquiv_qtho (toGLReal_det_pos hD_pos w') h01' h10' u t
      have hε_step (τ : InfinitePlace F) : eT (t_half, t') τ + Real.log (realEmb τ ((ε.1 : 𝓞 F) : F)) = eT (t_half, t' + l s) τ := by
        by_cases hτ : τ = τ₀
        · rw [hτ, hesp0, hesp0]; have hs0 := sum_log_tpUnit_qths F ε; rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀] at hs0
          have hl_eq (τ' : {τ // τ ≠ τ₀}) : l s τ' = Real.log (realEmb τ'.1 ((ε.1 : 𝓞 F) : F)) := by dsimp only [l]; rw [← hε, realEmb_algebraMap_comap_qths, comap_quadPlaceSection]
          have hsum_add : sumFn (t' + l s) = sumFn t' + ∑ τ' : {τ // τ ≠ τ₀}, l s τ' := Finset.sum_add_distrib
          simp_rw [hl_eq] at hsum_add; linarith
        · rw [hesp1 _ _ _ hτ, hesp1 _ _ _ hτ]; change t' ⟨τ, hτ⟩ + _ = t' ⟨τ, hτ⟩ + l s ⟨τ, hτ⟩
          dsimp only [l]; rw [← hε, realEmb_algebraMap_comap_qths, comap_quadPlaceSection]
      rcases (quadPlacePairEquiv F h2 hσ).symm w with τ | τ
      · rw [quadPlacePairEquiv_inl, HilbertModularForms.smul_apply, quadPairMeasurableEquiv_section, quadPairMeasurableEquiv_section]
        change toGLReal (quadPlaceSection F d τ) D • uhpUTEquiv ((p τ).1, eT (t_half, t') τ) = uhpUTEquiv ((p τ).1, eT (t_half, t' + l s) τ)
        rw [hD_ut, comap_quadPlaceSection, hε_step τ]
      · rw [quadPlacePairEquiv_inr, HilbertModularForms.smul_apply, quadPairMeasurableEquiv_sigma_section, quadPairMeasurableEquiv_sigma_section]
        change toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) D • uhpUTEquiv ((p τ).2.1, eT (t_half, t') τ + (p τ).2.2) =
          uhpUTEquiv ((p τ).2.1, eT (t_half, t' + l s) τ + (p τ).2.2)
        rw [hD_ut, comap_quadSigmaInfPlace, comap_quadPlaceSection]; congr 1; ext; rfl; linarith [hε_step τ]
    have hind (s : S) : D_H.indicator (1 : HilbertHalfSpace F₀ → ℝ≥0∞) (s • eCoord (p, (t_half, t'))) = D'.indicator (1 : V' → ℝ≥0∞) (t' + l s) := by
      simp only [Set.indicator, Pi.one_apply, D_H, Set.mem_ofPred_eq, hact]
    simp_rw [hind]; exact (hD'_cov t').trans Nat.cast_one.symm
  let a₁_σ (τ : InfinitePlace F) := realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) (a₁ : F₀)
  let b₁_σ (τ : InfinitePlace F) := realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) (a₂ : F₀)
  let a₁_s (τ : InfinitePlace F) := realEmb (quadPlaceSection F d τ) (a₁ : F₀)
  let b₁_s (τ : InfinitePlace F) := realEmb (quadPlaceSection F d τ) (a₂ : F₀)
  let r₁ (τ : InfinitePlace F) := a₁_σ τ / b₁_σ τ; let r₂ (τ : InfinitePlace F) := a₁_s τ / b₁_s τ
  have hab_σ (τ : InfinitePlace F) : 0 < a₁_σ τ * b₁_σ τ := ha_pos (quadSigmaInfPlace F d (quadPlaceSection F d τ))
  have hab_s (τ : InfinitePlace F) : 0 < a₁_s τ * b₁_s τ := ha_pos (quadPlaceSection F d τ)
  have hr₁_pos (τ : InfinitePlace F) : 0 < r₁ τ := by
    have hb0 := right_ne_zero_of_mul (hab_σ τ).ne'; rw [show r₁ τ = (a₁_σ τ * b₁_σ τ) / (b₁_σ τ) ^ 2 by dsimp [r₁]; field_simp [hb0]]
    exact div_pos (hab_σ τ) (sq_pos_of_ne_zero hb0)
  have hr₂_pos (τ : InfinitePlace F) : 0 < r₂ τ := by
    have hb0 := right_ne_zero_of_mul (hab_s τ).ne'; rw [show r₂ τ = (a₁_s τ * b₁_s τ) / (b₁_s τ) ^ 2 by dsimp [r₂]; field_simp [hb0]]
    exact div_pos (hab_s τ) (sq_pos_of_ne_zero hb0)
  have hr_ne (τ : InfinitePlace F) : r₁ τ * r₂ τ ≠ 1 := by
    have hrprod : r₁ τ * r₂ τ = realEmb τ (μ₁ : F) / realEmb τ (μ₂ : F) := by
      dsimp only [r₁, r₂, a₁_σ, b₁_σ, a₁_s, b₁_s]; rw [realEmb_quadSigmaInfPlace, RingHom.comp_apply, RingHom.comp_apply, div_mul_div_comm, ← map_mul, ← map_mul]
      change realEmb (quadPlaceSection F d τ) (quadExtGalAut F d a₁ * a₁) / realEmb (quadPlaceSection F d τ) (quadExtGalAut F d a₂ * a₂) = _
      rw [← ha₁, ← ha₂, realEmb_algebraMap_comap_qths, realEmb_algebraMap_comap_qths, comap_quadPlaceSection]
    rw [hrprod]; exact fun h ↦ hμ_ne (Units.ext ((realEmb τ).injective ((div_eq_one_iff_eq ((map_ne_zero (realEmb τ)).mpr μ₂.ne_zero)).mp h)))
  obtain ⟨-, hcusps, hbot, htop, hC_prod⟩ := quadTwistedHypTruncDomain_eq_two_cusps F hσ P₀ c hσd_det hμ_ne hdiag ha₁ ha₂ T
  let C₁ : ℝ := FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 1 0) (σ_d.1 1 1)); let C₀ : ℝ := FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 0 0) (σ_d.1 0 1))
  have hrow_pos (i : Fin 2) : (0 : ℝ) < FractionalIdeal.absNorm (rowIdeal P₀ c (σ_d.1 i 0) (σ_d.1 i 1)) := by
    have hne : σ_d.1 i 0 ≠ 0 ∨ σ_d.1 i 1 ≠ 0 := by by_contra h0; push Not at h0; apply σ_d.det.ne_zero; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; fin_cases i <;> simp_all
    have hrid : rowIdeal P₀ c (σ_d.1 i 0) (σ_d.1 i 1) ≠ 0 := fun h0 ↦ by
      dsimp [rowIdeal] at h0; rcases hne with hx | hy'
      · exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (periodIdeal P₀ c).ne_zero (le_antisymm (h0 ▸ show _ ≤ _ + _ from le_sup_left) bot_le)
      · exact (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy') (le_antisymm (h0 ▸ show _ ≤ _ + _ from le_sup_right) bot_le)
    exact Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hrid)))
  have hC₁_pos : 0 < C₁ := hrow_pos 1; have hC₀_pos : 0 < C₀ := hrow_pos 0; have hT_gt : C₁ * C₀ < T := hC_prod.trans_lt hT; have hT_pos : 0 < T := lt_trans (mul_pos hC₁_pos hC₀_pos) hT_gt
  let a₁₂ (p : InfinitePlace F → ℝ × ℝ × ℝ) : ℝ := (Real.log (C₀ ^ 2 / T) - ∑ τ : InfinitePlace F, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) - ∑ τ : InfinitePlace F, (p τ).2.2) / 2
  let b₁₂ (p : InfinitePlace F → ℝ × ℝ × ℝ) : ℝ := (Real.log (T / C₁ ^ 2) - ∑ τ : InfinitePlace F, (p τ).2.2) / 2
  have hba (p : InfinitePlace F → ℝ × ℝ × ℝ) : b₁₂ p - a₁₂ p = (1 / 2) * (2 * Real.log (T / (C₁ * C₀)) + ∑ τ : InfinitePlace F, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2))) := by
    dsimp [a₁₂, b₁₂]; have hlog : Real.log (T / C₁ ^ 2) - Real.log (C₀ ^ 2 / T) = 2 * Real.log (T / (C₁ * C₀)) := by
      rw [← Real.log_div (by positivity) (by positivity), show (T / C₁ ^ 2) / (C₀ ^ 2 / T) = (T / (C₁ * C₀)) ^ 2 by field_simp, Real.log_pow]; push_cast; ring
    linarith
  have hab_lt (p : InfinitePlace F → ℝ × ℝ × ℝ) : a₁₂ p < b₁₂ p := by
    have h2' : 0 ≤ ∑ τ : InfinitePlace F, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) :=
      Finset.sum_nonneg fun τ _ ↦ add_nonneg (Real.log_nonneg (by linarith [sq_nonneg (p τ).1])) (Real.log_nonneg (by linarith [sq_nonneg (p τ).2.1]))
    rw [← sub_pos, hba]; linarith [Real.log_pos ((one_lt_div (mul_pos hC₁_pos hC₀_pos)).mpr hT_gt), h2']
  have hdom_iff (p : InfinitePlace F → ℝ × ℝ × ℝ) (t_half : ℝ) (t' : V') :
      eCoord (p, (t_half, t')) ∈ quadTwistedHypTruncDomain F P₀ c γ T ↔ a₁₂ p ≤ t_half ∧ t_half ≤ b₁₂ p := by
    let w := quadPairMeasurableEquiv F h2 hσ (ePair (p, (t_half, t')))
    have hprod_im : prodIm w = Real.exp (2 * t_half + ∑ τ : InfinitePlace F, (p τ).2.2) := by
      rw [prodIm, ← (quadPlacePairEquiv F h2 hσ).prod_comp, Fintype.prod_sum_type]; simp_rw [quadPlacePairEquiv_inl, quadPlacePairEquiv_inr]
      change (∏ τ : InfinitePlace F, (w (quadPlaceSection F d τ)).im) * (∏ τ : InfinitePlace F, (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im) = _
      have h1 (τ : InfinitePlace F) : (w (quadPlaceSection F d τ)).im = Real.exp (eT (t_half, t') τ) := by dsimp only [w]; rw [quadPairMeasurableEquiv_section]; rfl
      have h2' (τ : InfinitePlace F) : (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im = Real.exp (eT (t_half, t') τ + (p τ).2.2) := by dsimp only [w]; rw [quadPairMeasurableEquiv_sigma_section]; rfl
      simp_rw [h1, h2', ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib, ← add_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← two_mul, hsum_t]
    have hprod_u : (∏ v : InfinitePlace F₀, (1 + ((w v).re / (w v).im) ^ 2)) = ∏ τ : InfinitePlace F, ((1 + (p τ).1 ^ 2) * (1 + (p τ).2.1 ^ 2)) := by
      rw [← (quadPlacePairEquiv F h2 hσ).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]; simp_rw [quadPlacePairEquiv_inl, quadPlacePairEquiv_inr]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      have hu1 : (w (quadPlaceSection F d τ)).re / (w (quadPlaceSection F d τ)).im = (p τ).1 := by
        dsimp only [w]; rw [quadPairMeasurableEquiv_section]; change (uhpUTEquiv ((p τ).1, eT (t_half, t') τ)).re / (uhpUTEquiv ((p τ).1, eT (t_half, t') τ)).im = _; simp [uhpUTEquiv]
      have hu2 : (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).re / (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im = (p τ).2.1 := by
        dsimp only [w]; rw [quadPairMeasurableEquiv_sigma_section]; change (uhpUTEquiv ((p τ).2.1, eT (t_half, t') τ + (p τ).2.2)).re / (uhpUTEquiv ((p τ).2.1, eT (t_half, t') τ + (p τ).2.2)).im = _; simp [uhpUTEquiv]
      rw [hu1, hu2]
    change σ_d⁻¹ • w ∈ quadTwistedHypTruncDomain F P₀ c γ T ↔ _
    simp only [quadTwistedHypTruncDomain, Set.mem_ofPred_eq, hcusps, or_imp, forall_and, forall_eq, hbot, htop]
    rw [hprod_im, hprod_u, and_comm]
    have h_low : C₀ ^ 2 / (Real.exp (2 * t_half + ∑ τ, (p τ).2.2) * ∏ τ : InfinitePlace F, ((1 + (p τ).1 ^ 2) * (1 + (p τ).2.1 ^ 2))) ≤ T ↔ a₁₂ p ≤ t_half := by
      have hpos_p : 0 < ∏ τ : InfinitePlace F, ((1 + (p τ).1 ^ 2) * (1 + (p τ).2.1 ^ 2)) := Finset.prod_pos fun _ _ ↦ mul_pos (by positivity) (by positivity)
      rw [div_le_iff₀ (mul_pos (Real.exp_pos _) hpos_p), mul_left_comm T (Real.exp _) _, ← div_le_iff₀ (mul_pos hT_pos hpos_p),
        ← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_div (by positivity) (mul_pos hT_pos hpos_p).ne',
        Real.log_mul hT_pos.ne' hpos_p.ne', Real.log_prod fun _ _ ↦ mul_ne_zero (by positivity) (by positivity)]
      simp_rw [Real.log_mul (by positivity : (1 + (p _).1 ^ 2) ≠ 0) (by positivity : (1 + (p _).2.1 ^ 2) ≠ 0)]
      dsimp only [a₁₂]; rw [Real.log_div (by positivity) hT_pos.ne']; constructor <;> intro h <;> linarith
    have h_hi : Real.exp (2 * t_half + ∑ τ, (p τ).2.2) * C₁ ^ 2 ≤ T ↔ t_half ≤ b₁₂ p := by
      rw [← le_div_iff₀ (sq_pos_of_pos hC₁_pos), ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]; dsimp only [b₁₂]; constructor <;> intro h <;> linarith
    exact and_congr h_low h_hi
  let K_const : ℂ := φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) *
    ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) ^ (2 * Fintype.card (InfinitePlace F)) *
    ∏ τ : InfinitePlace F, ((if 0 < b₁_σ τ then (1 : ℂ) else (-1 : ℂ) ^ k) * (if 0 < b₁_s τ then (1 : ℂ) else (-1 : ℂ) ^ k))
  have hdiag_val (p : InfinitePlace F → ℝ × ℝ × ℝ) (t_half : ℝ) (t' : V') :
      quadTwistedTerm F P₀ k φ c γ (eCoord (p, (t_half, t'))) = K_const * ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 := by
    let w := quadPairMeasurableEquiv F h2 hσ (ePair (p, (t_half, t')))
    change quadTwistedTerm F P₀ k φ c γ (σ_d⁻¹ • w) = _
    have hsplit : quadTwistedTerm F P₀ k φ c γ (σ_d⁻¹ • w) =
        φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) * quadTwistedArch F k γ (σ_d⁻¹ • w) := by
      unfold quadTwistedTerm bergmanTranslateTerm quadTwistedArch; ring
    have hconj_arch : quadTwistedArch F k γ (σ_d⁻¹ • w) = quadTwistedArch F k (TauCeti.diagGL ![a₁, a₂]) w := by
      rw [← quadTwistedArch_conj_smul_qtho F hσ k hσd_pos hγ_pos (σ_d⁻¹ • w), smul_inv_smul, hdiag]
    have hdiag_pos : TauCeti.diagGL ![a₁, a₂] ∈ GL2Plus F₀ := hdiag ▸ mul_mem (mul_mem (quadSigmaGL2_mem_GL2Plus F hσd_pos) hγ_pos) (inv_mem hσd_pos)
    rw [hsplit, hconj_arch]; dsimp only [w]; rw [quadTwistedArch_pairCoord F h2 hσ hdiag_pos]
    have hterm (τ : InfinitePlace F) :
        bergmanPairDiag1D k (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) (TauCeti.diagGL ![a₁, a₂]))
          (toGLReal (quadPlaceSection F d τ) (TauCeti.diagGL ![a₁, a₂])) (ePair (p, (t_half, t')) τ).1 (ePair (p, (t_half, t')) τ).2 =
          ((if 0 < b₁_σ τ then (1 : ℂ) else (-1 : ℂ) ^ k) * (if 0 < b₁_s τ then (1 : ℂ) else (-1 : ℂ) ^ k)) *
            hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 := by
      have hg₁ : toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) (TauCeti.diagGL ![a₁, a₂]) =
          TauCeti.diagGL ![Units.mk0 (a₁_σ τ) (left_ne_zero_of_mul (hab_σ τ).ne'), Units.mk0 (b₁_σ τ) (right_ne_zero_of_mul (hab_σ τ).ne')] := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, a₁_σ, b₁_σ]
      have hg₂ : toGLReal (quadPlaceSection F d τ) (TauCeti.diagGL ![a₁, a₂]) =
          TauCeti.diagGL ![Units.mk0 (a₁_s τ) (left_ne_zero_of_mul (hab_s τ).ne'), Units.mk0 (b₁_s τ) (right_ne_zero_of_mul (hab_s τ).ne')] := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, a₁_s, b₁_s]
      rw [hg₁, hg₂]; change bergmanPairDiag1D k _ _ (uhpUTEquiv ((p τ).1, eT (t_half, t') τ)) (uhpUTEquiv ((p τ).2.1, eT (t_half, t') τ + (p τ).2.2)) = _
      rw [bergmanPairDiag1D_diag_eq_hypPairKernel1D (hab_σ τ) (hab_s τ), add_sub_cancel_left]
    simp_rw [hterm, ← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
    simp only [K_const, Finset.prod_mul_distrib]; ring
  let f : HilbertHalfSpace F₀ → ℂ := (quadTwistedHypTruncDomain F P₀ c γ T).indicator (quadTwistedTerm F P₀ k φ c γ)
  have hf_meas : Measurable f := (continuous_quadTwistedTerm F P₀ k φ c γ).measurable.indicator (measurableSet_quadTwistedHypTruncDomain F P₀ c γ T)
  have hf_inv (s : S) (z : HilbertHalfSpace F₀) : f (s • z) = f z := by
    have hs_y : s.1 • y = y := MulAction.mem_stabilizer_iff.mp s.2
    have hterm_inv : quadTwistedTerm F P₀ k φ c γ (s • z) = quadTwistedTerm F P₀ k φ c γ z := by have h := quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c s.1 y z; rwa [hs_y] at h
    have hdom_inv : s • z ∈ quadTwistedHypTruncDomain F P₀ c γ T ↔ z ∈ quadTwistedHypTruncDomain F P₀ c γ T := by have h := quadTwistedHypTruncDomain_smul_iff F P₀ 𝔫 c s.1 y T z; rwa [hs_y] at h
    dsimp [f]; by_cases hz : z ∈ quadTwistedHypTruncDomain F P₀ c γ T
    · rw [Set.indicator_of_mem (hdom_inv.mpr hz), Set.indicator_of_mem hz, hterm_inv]
    · rw [Set.indicator_of_notMem (mt hdom_inv.mp hz), Set.indicator_of_notMem hz]
  rw [← integral_indicator (measurableSet_quadTwistedHypTruncDomain F P₀ c γ T)]; change ∫ z, f z ∂quotMeasureSubgroup P₀ 𝔫₀ c S = 0
  rw [(integral_quotMeasureSubgroup_eq_setIntegral P₀ 𝔫₀ c S hD_H_meas one_ne_zero hcov_H hf_meas hf_inv).2, Nat.cast_one, inv_one, one_mul, ← integral_indicator hD_H_meas, ← hmp_eCoord.integral_comp']
  let g₁ (p : InfinitePlace F → ℝ × ℝ × ℝ) (t_half : ℝ) : ℂ :=
    (Set.Icc (a₁₂ p) (b₁₂ p)).indicator (fun _ ↦ K_const * ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2) t_half
  let g₂ (t' : V') : ℂ := D'.indicator (fun _ ↦ (1 : ℂ)) t'; let F_int : (InfinitePlace F → ℝ × ℝ × ℝ) × (ℝ × V') → ℂ := fun q ↦ g₁ q.1 q.2.1 * g₂ q.2.2
  have hF_eq : (fun q ↦ D_H.indicator f (eCoord q)) = F_int := by
    ext ⟨p, t_half, t'⟩; dsimp only [D_H, F_int, g₁, g₂, f]
    rw [Set.indicator_apply, Set.indicator_apply]; simp only [Set.mem_ofPred_eq, eCoord.symm_apply_apply, hdom_iff, hdiag_val]
    by_cases ht : t' ∈ D' <;> by_cases hs : a₁₂ p ≤ t_half ∧ t_half ≤ b₁₂ p <;>
      simp only [ht, hs, and_self, ↓reduceIte, Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_Icc, not_false_eq_true, mul_one, mul_zero]
  have hm_a : Measurable a₁₂ :=
    ((measurable_const.sub (Finset.measurable_sum _ fun τ _ ↦
      (Real.measurable_log.comp (measurable_const.add ((measurable_fst.comp (measurable_pi_apply τ)).pow_const 2))).add
      (Real.measurable_log.comp (measurable_const.add ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply τ))).pow_const 2))))).sub
      (Finset.measurable_sum _ fun τ _ ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply τ)))).div_const 2
  have hm_ker : Measurable fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦ ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 :=
    Finset.measurable_prod _ fun τ _ ↦ (measurable_hypPairKernel1D_qtho k (hr₁_pos τ).ne' (hr₂_pos τ).ne').comp (measurable_pi_apply τ)
  have hF_meas : Measurable F_int := by rw [← hF_eq]; exact (hf_meas.indicator hD_H_meas).comp eCoord.measurable
  have hF_int : Integrable F_int (volume.prod (volume.prod volume)) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    have hinner (p : InfinitePlace F → ℝ × ℝ × ℝ) :
        ∫⁻ p₂ : ℝ × V', ‖F_int (p, p₂)‖ₑ ∂(volume.prod volume) =
          volume D' * (ENNReal.ofReal (b₁₂ p - a₁₂ p) * (‖K_const‖ₑ * ‖∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ)) := by
      rw [lintegral_prod (fun p₂ : ℝ × V' ↦ ‖F_int (p, p₂)‖ₑ) (hF_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable]
      have h_in (t_half : ℝ) : ∫⁻ t' : V', ‖F_int (p, (t_half, t'))‖ₑ ∂volume =
          volume D' * (Set.Icc (a₁₂ p) (b₁₂ p)).indicator (fun _ ↦ ‖K_const‖ₑ * ‖∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ) t_half := by
        have h_pt (t' : V') : ‖F_int (p, (t_half, t'))‖ₑ =
            D'.indicator (fun _ ↦ (Set.Icc (a₁₂ p) (b₁₂ p)).indicator (fun _ ↦ ‖K_const‖ₑ * ‖∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ) t_half) t' := by
          by_cases ht : t' ∈ D' <;> by_cases hs : t_half ∈ Set.Icc (a₁₂ p) (b₁₂ p) <;> simp [F_int, g₁, g₂, ht, hs, eNorm_mul]
        simp_rw [h_pt]; rw [lintegral_indicator hD'_meas, setLIntegral_const, mul_comm _ (volume D')]
      simp_rw [h_in]; rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc), lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm (ENNReal.ofReal (b₁₂ p - a₁₂ p))]
    simp_rw [hinner]
    have hm_b : Measurable b₁₂ := (measurable_const.sub (Finset.measurable_sum _ fun τ _ ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply τ)))).div_const 2
    rw [lintegral_const_mul _ (show Measurable fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (b₁₂ p - a₁₂ p) * (‖K_const‖ₑ * ‖∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ) from (hm_b.sub hm_a).ennreal_ofReal.mul (measurable_const.mul hm_ker.eNorm))]
    have h_hyp_int := (integrable_quadHypTruncatedIntegrand hk r₁ r₂ hr₁_pos hr₂_pos hr_ne (T / (C₁ * C₀))).hasFiniteIntegral
    have h_eq_norm :
        (∫⁻ p, ENNReal.ofReal (b₁₂ p - a₁₂ p) * (‖K_const‖ₑ * ‖∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ)) =
          (ENNReal.ofReal (1 / 2) * ‖K_const‖ₑ) * ∫⁻ (p : InfinitePlace F → ℝ × ℝ × ℝ),
            ‖((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) *
              ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ := by
      have hm_lin : Measurable fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
          2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) :=
        measurable_const.add (Finset.measurable_sum _ fun τ _ ↦
          (Real.measurable_log.comp (measurable_const.add ((measurable_fst.comp (measurable_pi_apply τ)).pow_const 2))).add
          (Real.measurable_log.comp (measurable_const.add ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply τ))).pow_const 2))))
      rw [← lintegral_const_mul _ (show Measurable fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
        ‖((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) *
          ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ from ((Complex.continuous_ofReal.measurable.comp hm_lin).mul hm_ker).eNorm)]
      refine lintegral_congr fun p ↦ ?_
      have h_lin_nonneg : 0 ≤ 2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) := by
        have hba' := hba p; have hpos' : 0 < b₁₂ p - a₁₂ p := sub_pos.mpr (hab_lt p); linarith
      have hnorm_p : ‖((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) *
          ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ =
          ENNReal.ofReal (2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2))) *
            ‖∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2‖ₑ := by rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h_lin_nonneg]
      rw [hba p, ENNReal.ofReal_mul (by norm_num), hnorm_p, mul_assoc, mul_assoc, mul_left_comm (ENNReal.ofReal (2 * Real.log (T / (C₁ * C₀)) + _))]
    rw [h_eq_norm]; exact ENNReal.mul_lt_top hD'_vol (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) h_hyp_int)
  rw [hF_eq, integral_prod _ hF_int]
  have hinner_val (p : InfinitePlace F → ℝ × ℝ × ℝ) :
      ∫ p₂ : ℝ × V', F_int (p, p₂) ∂(volume.prod volume) = (volume.real D' : ℂ) * ((1 / 2 : ℝ) : ℂ) * K_const *
        (((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) * ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2) := by
    change ∫ p₂ : ℝ × V', g₁ p p₂.1 * g₂ p₂.2 ∂(volume.prod volume) = _; rw [integral_prod_mul (g₁ p) g₂]
    have hg1 : ∫ t_half : ℝ, g₁ p t_half = ((b₁₂ p - a₁₂ p : ℝ) : ℂ) * (K_const * ∏ τ, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2) := by
      dsimp [g₁]; rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, Complex.real_smul, max_eq_left (sub_nonneg.mpr (hab_lt p).le)]
    have hg2 : ∫ t' : V', g₂ t' = (volume.real D' : ℂ) := by dsimp [g₂]; rw [integral_indicator hD'_meas, setIntegral_const, Complex.real_smul, mul_one]
    rw [hg1, hg2, hba p, Complex.ofReal_mul]; ring
  simp_rw [hinner_val, integral_const_mul]
  change (volume.real D' : ℂ) * ((1 / 2 : ℝ) : ℂ) * K_const * quadHypTruncatedOrbitalIntegral k r₁ r₂ (T / (C₁ * C₀)) = 0
  rw [quadHypTruncatedOrbitalIntegral_eq_zero hg hk r₁ r₂ hr₁_pos hr₂_pos hr_ne (T / (C₁ * C₀)), mul_zero]

end Lib.HilbertGalois
