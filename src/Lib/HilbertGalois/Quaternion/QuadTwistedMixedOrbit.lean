module

public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.QuadPairHyp1D
import Lib.HilbertGalois.Quaternion.QuadPairJointL1
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedProdFactor
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Single-orbit vanishing for twisted classes hyperbolic at some real place

* `integral_quadTwistedTerm_mixed_orbit_eq_zero`: kills the orbital integral of any integrable
  `quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1` with `IsQuadTwistedHypAt F d y.out.1`,
  using `integral_quotMeasureSubgroup_eq_zero_of_prod_factor_gen` and `integral_hypPairKernel1D_eq_zero`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private def smulUhpEquiv_w3c (h : GL (Fin 2) ℝ) : UpperHalfPlane ≃ᵐ UpperHalfPlane where
  toFun z := h • z
  invFun z := h⁻¹ • z
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_const_smul h
  measurable_invFun := measurable_const_smul h⁻¹

private def prepEquiv_w3c : (ℝ × ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun p := ((p.1.1, p.2), (p.1.2.1, p.2 + p.1.2.2))
  invFun q := ((q.1.1, q.2.1, q.2.2 - q.1.2), q.1.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd).prodMk
    (measurable_fst.snd.fst.prodMk (measurable_snd.add measurable_fst.snd.snd))
  measurable_invFun := (measurable_fst.fst.prodMk
    (measurable_snd.fst.prodMk (measurable_snd.snd.sub measurable_fst.snd))).prodMk measurable_fst.snd

private lemma measurePreserving_prepEquiv_w3c : MeasurePreserving prepEquiv_w3c volume volume := by
  refine ⟨prepEquiv_w3c.measurable, ?_⟩; ext s hs
  rw [prepEquiv_w3c.map_apply, ← lintegral_indicator_one (prepEquiv_w3c.measurable hs), ← lintegral_indicator_one hs]
  have hm : Measurable (s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)) := measurable_const.indicator hs
  have hm_comp : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (prepEquiv_w3c p) := hm.comp prepEquiv_w3c.measurable
  rw [show (prepEquiv_w3c ⁻¹' s).indicator (1 : (ℝ × ℝ × ℝ) × ℝ → ℝ≥0∞) = fun p ↦ s.indicator 1 (prepEquiv_w3c p) from rfl]
  calc ∫⁻ p : (ℝ × ℝ × ℝ) × ℝ, s.indicator 1 (prepEquiv_w3c p)
      = ∫⁻ t₁ : ℝ, ∫⁻ x : ℝ × ℝ × ℝ, s.indicator 1 (prepEquiv_w3c (x, t₁)) := by
          rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm_comp.aemeasurable]
    _ = ∫⁻ t₁ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ∫⁻ d : ℝ, s.indicator 1 ((u₁, t₁), (u₂, t₁ + d)) := by
          refine lintegral_congr fun t₁ ↦ ?_
          have h1 : Measurable fun x : ℝ × ℝ × ℝ ↦
              s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (prepEquiv_w3c (x, t₁)) :=
            hm_comp.comp (measurable_id.prodMk measurable_const)
          rw [Measure.volume_eq_prod, lintegral_prod _ h1.aemeasurable]; refine lintegral_congr fun u₁ ↦ ?_
          have h2 : Measurable fun q : ℝ × ℝ ↦ s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) ((u₁, t₁), (q.1, t₁ + q.2)) :=
            hm.comp ((measurable_const.prodMk measurable_const).prodMk (measurable_fst.prodMk (measurable_const.add measurable_snd)))
          change ∫⁻ y : ℝ × ℝ, s.indicator 1 ((u₁, t₁), (y.1, t₁ + y.2)) = _
          rw [Measure.volume_eq_prod, lintegral_prod _ h2.aemeasurable]
    _ = ∫⁻ t₁ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ∫⁻ d : ℝ, s.indicator 1 ((u₁, t₁), (u₂, d)) :=
          lintegral_congr fun t₁ ↦ lintegral_congr fun u₁ ↦ lintegral_congr fun u₂ ↦
            lintegral_add_left_eq_self (fun d ↦ s.indicator 1 ((u₁, t₁), (u₂, d))) t₁
    _ = ∫⁻ t₁ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ q₂ : ℝ × ℝ, s.indicator 1 ((u₁, t₁), q₂) ∂volume ∂volume ∂volume := by
          refine lintegral_congr fun t₁ ↦ lintegral_congr fun u₁ ↦ ?_; symm; rw [Measure.volume_eq_prod ℝ ℝ]
          exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ q₁ : ℝ × ℝ, ∫⁻ q₂ : ℝ × ℝ, s.indicator 1 (q₁, q₂) ∂volume ∂volume := by
          symm; rw [Measure.volume_eq_prod ℝ ℝ]; exact lintegral_prod_symm _ hm.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ), s.indicator 1 q := by
          symm; rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ)]; exact lintegral_prod _ hm.aemeasurable

private def mixedPairEquiv_w3c {F : Type*} [Field F] [NumberField F] (τ₀ : InfinitePlace F) (h h' : GL (Fin 2) ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane × UpperHalfPlane)) ≃ᵐ
      (InfinitePlace F → UpperHalfPlane × UpperHalfPlane) :=
  letI : Unique {τ : InfinitePlace F // τ = τ₀} := ⟨⟨⟨τ₀, rfl⟩⟩, fun ⟨_, hτ⟩ ↦ Subtype.ext hτ⟩
  MeasurableEquiv.prodAssoc.symm.trans
    (((prepEquiv_w3c.trans ((uhpUTEquiv.prodCongr uhpUTEquiv).trans
        ((smulUhpEquiv_w3c h⁻¹).prodCongr (smulUhpEquiv_w3c h'⁻¹)))).prodCongr (MeasurableEquiv.refl _)).trans
      (((MeasurableEquiv.piUnique (fun _ : {τ : InfinitePlace F // τ = τ₀} ↦ UpperHalfPlane × UpperHalfPlane)).symm.prodCongr
          (MeasurableEquiv.refl _)).trans
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ UpperHalfPlane × UpperHalfPlane) (· = τ₀)).symm))

private lemma measurePreserving_mixedPairEquiv_w3c {F : Type*} [Field F] [NumberField F]
    (τ₀ : InfinitePlace F) (h h' : GL (Fin 2) ℝ) :
    MeasurePreserving (mixedPairEquiv_w3c (F := F) τ₀ h h') (volume.prod volume) volume := by
  let _ : Unique {τ : InfinitePlace F // τ = τ₀} := ⟨⟨⟨τ₀, rfl⟩⟩, fun ⟨_, hτ⟩ ↦ Subtype.ext hτ⟩
  have h1 := (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ × ℝ × ℝ) (β₁ := ℝ)
    (γ₁ := {τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane × UpperHalfPlane)).symm
  have h2a : MeasurePreserving (prepEquiv_w3c.trans ((uhpUTEquiv.prodCongr uhpUTEquiv).trans
      ((smulUhpEquiv_w3c h⁻¹).prodCongr (smulUhpEquiv_w3c h'⁻¹)))) (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod (ℝ × ℝ × ℝ) ℝ, Measure.volume_eq_prod UpperHalfPlane UpperHalfPlane]
    exact ((MeasureTheory.measurePreserving_smul h⁻¹ volume).prod (MeasureTheory.measurePreserving_smul h'⁻¹ volume)).comp
      ((measurePreserving_uhpUTEquiv.prod measurePreserving_uhpUTEquiv).comp measurePreserving_prepEquiv_w3c)
  have h2 := h2a.prod (MeasurePreserving.id (volume : Measure ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane × UpperHalfPlane)))
  have h3 := (MeasureTheory.measurePreserving_piUnique (fun _ : {τ : InfinitePlace F // τ = τ₀} ↦
    (volume : Measure (UpperHalfPlane × UpperHalfPlane)))).symm.prod (MeasurePreserving.id
      (volume : Measure ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane × UpperHalfPlane)))
  have h4 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : InfinitePlace F ↦ UpperHalfPlane × UpperHalfPlane) (· = τ₀)).symm
      ((Measure.pi fun _ ↦ (volume : Measure (UpperHalfPlane × UpperHalfPlane))).prod
        (Measure.pi fun _ ↦ (volume : Measure (UpperHalfPlane × UpperHalfPlane))))
      (Measure.pi fun _ ↦ (volume : Measure (UpperHalfPlane × UpperHalfPlane))) := by
    convert (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : InfinitePlace F ↦ (volume : Measure (UpperHalfPlane × UpperHalfPlane))) (· = τ₀)).symm
  change MeasurePreserving (mixedPairEquiv_w3c (F := F) τ₀ h h') _ (Measure.pi fun _ ↦ volume)
  exact h4.comp (h3.comp (h2.comp h1))

private lemma mixedPairEquiv_w3c_apply {F : Type*} [Field F] [NumberField F]
    (τ₀ : InfinitePlace F) (h h' : GL (Fin 2) ℝ) (u₁ u₂ d_coord t₁ : ℝ)
    (rest : {τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane × UpperHalfPlane) (τ : InfinitePlace F) :
    mixedPairEquiv_w3c τ₀ h h' ((u₁, u₂, d_coord), (t₁, rest)) τ =
      if hτ : τ = τ₀ then (h⁻¹ • uhpUTEquiv (u₁, t₁), h'⁻¹ • uhpUTEquiv (u₂, t₁ + d_coord)) else rest ⟨τ, hτ⟩ := by
  let _ : Unique {τ : InfinitePlace F // τ = τ₀} := ⟨⟨⟨τ₀, rfl⟩⟩, fun ⟨_, hτ⟩ ↦ Subtype.ext hτ⟩
  simp [mixedPairEquiv_w3c, prepEquiv_w3c, smulUhpEquiv_w3c]; split_ifs <;> rfl

private lemma diag_uhpUTEquiv_smul_w3c {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ))
    (hg01 : g.1 0 1 = 0) (hg10 : g.1 1 0 = 0) (u t : ℝ) :
    g • uhpUTEquiv (u, t) = uhpUTEquiv (u, Real.log (g.1 0 0 / g.1 1 1) + t) := by
  have hdet_prod : g.1 0 0 * g.1 1 1 = (g.det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hg01, hg10]; ring
  have hg00_ne : g.1 0 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hdet_prod; linarith
  have hg11_ne : g.1 1 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdet_prod; linarith
  have hratio_pos : 0 < g.1 0 0 / g.1 1 1 := by
    rw [div_eq_mul_inv, show g.1 0 0 * (g.1 1 1)⁻¹ = (g.1 0 0 * g.1 1 1) * ((g.1 1 1) ^ 2)⁻¹ by field_simp [hg11_ne], hdet_prod]
    exact mul_pos hg (inv_pos.mpr (sq_pos_of_ne_zero hg11_ne))
  have hcoe : ((g • uhpUTEquiv (u, t) : UpperHalfPlane) : ℂ) =
      ((g.1 0 0 / g.1 1 1 : ℝ) : ℂ) * ((uhpUTEquiv (u, t) : UpperHalfPlane) : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hg01, hg10, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hg11_ne]
  have hre : (g • uhpUTEquiv (u, t)).re = (g.1 0 0 / g.1 1 1) * (u * Real.exp t) := by simpa [uhpUTEquiv] using congrArg Complex.re hcoe
  have him : (g • uhpUTEquiv (u, t)).im = (g.1 0 0 / g.1 1 1) * Real.exp t := by simpa [uhpUTEquiv] using congrArg Complex.im hcoe
  apply uhpUTEquiv.symm.injective; rw [uhpUTEquiv.symm_apply_apply]; ext
  · change (g • uhpUTEquiv (u, t)).re / (g • uhpUTEquiv (u, t)).im = u
    rw [hre, him]; field_simp [hg00_ne, hratio_pos.ne', (Real.exp_pos t).ne']
  · change Real.log (g • uhpUTEquiv (u, t)).im = Real.log (g.1 0 0 / g.1 1 1) + t
    rw [him, Real.log_mul hratio_pos.ne' (Real.exp_pos t).ne', Real.log_exp]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

omit [NumberField F] in
private lemma realEmb_algebraMap_comap_w3c (w : InfinitePlace (quadExtField F d)) (x : F) :
    realEmb w (algebraMap F (quadExtField F d) x) = realEmb (w.comap (algebraMap F (quadExtField F d))) x := by
  apply Complex.ofReal_injective
  rw [realEmb, realEmb, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
  have hc : w.comap (algebraMap F (quadExtField F d)) = InfinitePlace.mk (w.embedding.comp (algebraMap F (quadExtField F d))) := by
    conv_lhs => rw [← InfinitePlace.mk_embedding w]; rw [InfinitePlace.comap_mk]
  rw [hc, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]; rfl

private lemma diag_offDiag_zero_of_comm_w3c {D_mat d_mat : GL (Fin 2) ℝ} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab_ne : a ≠ b) (hD : D_mat = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb])
    (hcomm : d_mat * D_mat * d_mat⁻¹ = D_mat) : d_mat.1 0 1 = 0 ∧ d_mat.1 1 0 = 0 := by
  have hc : d_mat.1 * D_mat.1 = D_mat.1 * d_mat.1 := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hcomm)
  have h01 := congrFun (congrFun hc 0) 1; have h10 := congrFun (congrFun hc 1) 0
  simp only [hD, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Units.val_mk0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add] at h01 h10
  exact ⟨(mul_eq_zero.mp (by linarith : (a - b) * d_mat.1 0 1 = 0)).resolve_left (sub_ne_zero.mpr hab_ne),
    (mul_eq_zero.mp (by linarith : (a - b) * d_mat.1 1 0 = 0)).resolve_left (sub_ne_zero.mpr hab_ne)⟩

/-- Any `y : QuadTwistedQuot F d 𝔫` that is twisted-hyperbolic at some real place `τ₀` of `F`
and integrable modulo its `projGamma P₀ (quadExtLevel F d 𝔫) c`-stabilizer has identically zero
orbital integral. -/
theorem integral_quadTwistedTerm_mixed_orbit_eq_zero
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d)) (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈
        K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (y : QuadTwistedQuot F d 𝔫)
    (hy : IsQuadTwistedHypAt F d (QuadTwistedQuot.out F y).1)
    (hint : Integrable (quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1)
      (quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y))) :
    ∫ z, quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z
      ∂(quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c
          (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y)) = 0 := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫; let γ : GL (Fin 2) F₀ := (QuadTwistedQuot.out F y).1
  let hγ_pos : γ ∈ GL2Plus F₀ := (QuadTwistedQuot.out F y).2; let S := MulAction.stabilizer (projGamma P₀ 𝔫₀ c) y
  obtain ⟨t, D, hdata, τ₀, hτ₀⟩ := hy; let s₀ : InfinitePlace F₀ := quadPlaceSection F d τ₀
  let M₁ : GL (Fin 2) ℝ := toGLReal (quadSigmaInfPlace F d s₀) γ; let M₂ : GL (Fin 2) ℝ := toGLReal s₀ γ
  have hM₁_det : 0 < (M₁.det : ℝ) := toGLReal_det_pos hγ_pos (quadSigmaInfPlace F d s₀)
  have hM₂_det : 0 < (M₂.det : ℝ) := toGLReal_det_pos hγ_pos s₀
  have hM_det : 0 < ((M₁ * M₂).det : ℝ) := by simpa using mul_pos hM₁_det hM₂_det
  let N' : GL (Fin 2) F₀ := quadSigmaGL2 F d γ * γ
  have hM_eq : M₁ * M₂ = toGLReal s₀ N' := by simp [M₁, M₂, N', toGLReal_quadSigmaInfPlace, map_mul]
  have hN'_tr : Matrix.trace (N' : Matrix (Fin 2) (Fin 2) F₀) = algebraMap F F₀ t := by
    change Matrix.trace ((quadSigmaGL2 F d γ).1 * γ.1) = _; rw [Matrix.trace_mul_comm]; exact hdata.1.symm
  have hN'_det : (N'.det : F₀) = algebraMap F F₀ D := by rw [hdata.2, quadTwistedNormGL2]; simp [N', γ, mul_comm]
  have hM_det_eq : ((M₁ * M₂).det : ℝ) = realEmb τ₀ D := by
    rw [hM_eq, show ((toGLReal s₀ N').det : ℝ) = realEmb s₀ (N'.det : F₀) from by simp [toGLReal, RingHom.map_det],
      hN'_det, realEmb_algebraMap_comap_w3c, comap_quadPlaceSection]
  have hM_tr_eq : Matrix.trace ((M₁ * M₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = realEmb τ₀ t := by
    rw [hM_eq, show Matrix.trace ((toGLReal s₀ N' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      realEmb s₀ (Matrix.trace (N' : Matrix (Fin 2) (Fin 2) F₀)) from by simp [toGLReal, Matrix.trace],
      hN'_tr, realEmb_algebraMap_comap_w3c, comap_quadPlaceSection]
  have hM_hyp : 4 * ((M₁ * M₂).det : ℝ) < (Matrix.trace ((M₁ * M₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 := by
    rw [hM_det_eq, hM_tr_eq]; exact hτ₀
  obtain ⟨h, a, b, ha, hb, hh_det, hab_pos, hab_ne, hconj⟩ := exists_gl2Pos_conj_diag hM_det hM_hyp
  let h' : GL (Fin 2) ℝ := h * M₁
  have hh'_det : 0 < (h'.det : ℝ) := by simpa [h'] using mul_pos hh_det hM₁_det
  let I₀ := {τ : InfinitePlace F // τ ≠ τ₀}; let e_pair := mixedPairEquiv_w3c (F := F) τ₀ h h'
  let e : (ℝ × ℝ × ℝ) × (ℝ × (I₀ → UpperHalfPlane × UpperHalfPlane)) ≃ᵐ HilbertHalfSpace F₀ :=
    e_pair.trans (quadPairMeasurableEquiv F h2 hσ)
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_quadPairMeasurableEquiv F h2 hσ).comp (measurePreserving_mixedPairEquiv_w3c τ₀ h h')
  have hs_e_eq : ∀ (s : S) (u₁ u₂ d_coord t₁ : ℝ) (rest : I₀ → UpperHalfPlane × UpperHalfPlane),
      s • e ((u₁, u₂, d_coord), (t₁, rest)) = e ((u₁, u₂, d_coord),
        (Real.log ((h * toGLReal s₀ s.1.out.1 * h⁻¹).1 0 0 / (h * toGLReal s₀ s.1.out.1 * h⁻¹).1 1 1) + t₁,
          fun τ ↦ (toGLReal (quadPlaceSection F d τ.1) s.1.out.1 • (rest τ).1,
            toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ.1)) s.1.out.1 • (rest τ).2))) := by
    intro s u₁ u₂ d_coord t₁ rest; let δ := s.1.out.1
    have hs_eq : (QuotientGroup.mk s.1.out : projGamma P₀ 𝔫₀ c) •
        QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) = QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) := by
      rw [QuotientGroup.out_eq', QuadTwistedQuot.mk_out]; exact MulAction.mem_stabilizer_iff.mp s.2
    rw [quadTwisted_mk_smul] at hs_eq
    obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hs_eq.symm)
    have hα_eq : quadSigmaGL2 F d δ * γ * δ⁻¹ = γ * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
      have h1 : γ⁻¹ * (quadSigmaGL2 F d δ * γ * δ⁻¹) = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
      rw [← h1, mul_inv_cancel_left]
    let β : F₀ˣ := Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α * α
    have hδN : δ * N' * δ⁻¹ = N' * Matrix.GeneralLinearGroup.scalar (Fin 2) β := by
      have h1 : δ * quadSigmaGL2 F d γ * (quadSigmaGL2 F d δ)⁻¹ = quadSigmaGL2 F d (quadSigmaGL2 F d δ * γ * δ⁻¹) := by
        rw [map_mul, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
      have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α) * γ =
          γ * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α) := by
        apply Units.ext; apply Matrix.ext; intro i j; simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
      rw [show δ * N' * δ⁻¹ = (δ * quadSigmaGL2 F d γ * (quadSigmaGL2 F d δ)⁻¹) * (quadSigmaGL2 F d δ * γ * δ⁻¹) from by
          dsimp [N']; group, h1, hα_eq, map_mul, quadSigmaGL2_scalar, mul_assoc (quadSigmaGL2 F d γ), ← mul_assoc _ γ,
        hcomm, mul_assoc γ]; simp only [N', β, map_mul]; group
    have htr_conj (g : GL (Fin 2) F₀) : Matrix.trace (g * N' * g⁻¹).1 = Matrix.trace N'.1 := by
      change Matrix.trace (g.1 * N'.1 * g⁻¹.1) = Matrix.trace N'.1
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
    have htrN_ne : Matrix.trace N'.1 ≠ 0 := fun h0 ↦ by
      have ht0 : realEmb τ₀ t = 0 := by
        rw [← hM_tr_eq, hM_eq, show Matrix.trace ((toGLReal s₀ N' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          realEmb s₀ (Matrix.trace (N' : Matrix (Fin 2) (Fin 2) F₀)) from by simp [toGLReal, Matrix.trace], h0, map_zero]
      rw [ht0] at hτ₀; linarith [hM_det, hM_det_eq]
    have hβ_eq : (β : F₀) = 1 := by
      have htr := congrArg (fun g : GL (Fin 2) F₀ ↦ Matrix.trace g.1) hδN
      have htrR : Matrix.trace (N' * Matrix.GeneralLinearGroup.scalar (Fin 2) β).1 = (β : F₀) * Matrix.trace N'.1 := by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two,
          Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [htr_conj δ, htrR] at htr; exact mul_left_cancel₀ htrN_ne (by rw [mul_one, mul_comm]; exact htr.symm)
    have hδ_comm : δ * N' * δ⁻¹ = N' := by
      rw [hδN, show Matrix.GeneralLinearGroup.scalar (Fin 2) β = 1 from by
        apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hβ_eq], mul_one]
    let d₂ : GL (Fin 2) ℝ := h * toGLReal s₀ δ * h⁻¹
    have hd₂_det : 0 < (d₂.det : ℝ) := by simpa [d₂, mul_inv_cancel_comm] using toGLReal_det_pos s.1.out.2.1 s₀
    have hd₂_comm : d₂ * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * d₂⁻¹ =
        TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] := by
      rw [← hconj]
      calc d₂ * (h * (M₁ * M₂) * h⁻¹) * d₂⁻¹ = h * (toGLReal s₀ δ * toGLReal s₀ N' * (toGLReal s₀ δ)⁻¹) * h⁻¹ := by
            dsimp [d₂]; rw [hM_eq]; group
        _ = h * toGLReal s₀ (δ * N' * δ⁻¹) * h⁻¹ := by simp only [map_mul, map_inv]
        _ = h * (M₁ * M₂) * h⁻¹ := by rw [hδ_comm, hM_eq]
    obtain ⟨hd₂01, hd₂10⟩ := diag_offDiag_zero_of_comm_w3c ha hb hab_ne rfl hd₂_comm
    let sc := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α)
    have hconj_sig : quadSigmaGL2 F d γ * quadSigmaGL2 F d δ * (quadSigmaGL2 F d γ)⁻¹ = δ * sc⁻¹ := by
      have h1 : δ * quadSigmaGL2 F d γ * (quadSigmaGL2 F d δ)⁻¹ = quadSigmaGL2 F d γ * sc := by
        simpa [sc, map_mul, map_inv, quadSigmaGL2_involutive F hσ, quadSigmaGL2_scalar] using congrArg (quadSigmaGL2 F d) hα_eq
      have hcomm_sc (x : GL (Fin 2) F₀) : sc * x = x * sc := by
        apply Units.ext; apply Matrix.ext; intro i j; simp [sc, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
      rw [eq_mul_inv_iff_mul_eq]
      calc quadSigmaGL2 F d γ * quadSigmaGL2 F d δ * (quadSigmaGL2 F d γ)⁻¹ * sc
          = quadSigmaGL2 F d γ * quadSigmaGL2 F d δ * (sc * (quadSigmaGL2 F d γ)⁻¹) := by
              rw [mul_assoc (quadSigmaGL2 F d γ * quadSigmaGL2 F d δ), ← hcomm_sc]
        _ = (quadSigmaGL2 F d γ * sc) * quadSigmaGL2 F d δ * (quadSigmaGL2 F d γ)⁻¹ := by
              rw [← mul_assoc (quadSigmaGL2 F d γ * quadSigmaGL2 F d δ),
                mul_assoc (quadSigmaGL2 F d γ) (quadSigmaGL2 F d δ) sc,
                ← hcomm_sc (quadSigmaGL2 F d δ), ← mul_assoc]
        _ = δ := by rw [← h1]; group
    let σ_α_inv : F₀ˣ := (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α)⁻¹
    let r : ℝ := realEmb s₀ (σ_α_inv : F₀); have hr_ne : r ≠ 0 := (map_ne_zero (realEmb s₀)).mpr σ_α_inv.ne_zero
    let r_u : ℝˣ := Units.mk0 r hr_ne; let d₁ : GL (Fin 2) ℝ := h' * toGLReal (quadSigmaInfPlace F d s₀) δ * h'⁻¹
    have hd₁_eq : d₁ = d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by
      have hsc_inv : sc⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) σ_α_inv := by
        apply Units.ext; ext i j; simp [sc, σ_α_inv, Matrix.GeneralLinearGroup.coe_scalar, ← map_inv]
      have hsc : toGLReal s₀ (Matrix.GeneralLinearGroup.scalar (Fin 2) σ_α_inv) = Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, r, r_u, Matrix.GeneralLinearGroup.coe_scalar]
      have hcomm_r : h * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u * h⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by
        have hc : h * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u = Matrix.GeneralLinearGroup.scalar (Fin 2) r_u * h := by
          apply Units.ext; ext i j; simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
        rw [hc, mul_inv_cancel_right]
      calc d₁ = h * toGLReal s₀ (quadSigmaGL2 F d γ * quadSigmaGL2 F d δ * (quadSigmaGL2 F d γ)⁻¹) * h⁻¹ := by
            simp only [d₁, h', M₁, toGLReal_quadSigmaInfPlace, map_mul, map_inv]; group
        _ = h * toGLReal s₀ (δ * Matrix.GeneralLinearGroup.scalar (Fin 2) σ_α_inv) * h⁻¹ := by rw [hconj_sig, hsc_inv]
        _ = d₂ * (h * toGLReal s₀ (Matrix.GeneralLinearGroup.scalar (Fin 2) σ_α_inv) * h⁻¹) := by
            simp only [d₂, map_mul]; group
        _ = d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) r_u := by rw [hsc, hcomm_r]
    have hd₁_det : 0 < (d₁.det : ℝ) := by simpa [d₁, mul_inv_cancel_comm] using toGLReal_det_pos s.1.out.2.1 (quadSigmaInfPlace F d s₀)
    have hd₁01 : d₁.1 0 1 = 0 := by simp [hd₁_eq, Matrix.GeneralLinearGroup.coe_scalar, hd₂01]
    have hd₁10 : d₁.1 1 0 = 0 := by simp [hd₁_eq, Matrix.GeneralLinearGroup.coe_scalar, hd₂10]
    have hd₁_ratio : d₁.1 0 0 / d₁.1 1 1 = d₂.1 0 0 / d₂.1 1 1 := by
      simp [hd₁_eq, Matrix.GeneralLinearGroup.coe_scalar]; exact mul_div_mul_right _ _ hr_ne
    have hsmul_s₀ : toGLReal s₀ δ • (h⁻¹ • uhpUTEquiv (u₁, t₁)) = h⁻¹ • uhpUTEquiv (u₁, Real.log (d₂.1 0 0 / d₂.1 1 1) + t₁) := by
      rw [show toGLReal s₀ δ • (h⁻¹ • uhpUTEquiv (u₁, t₁)) = h⁻¹ • (d₂ • uhpUTEquiv (u₁, t₁)) from by simp only [d₂, ← mul_smul]; group,
        diag_uhpUTEquiv_smul_w3c hd₂_det hd₂01 hd₂10]
    have hsmul_σs₀ : toGLReal (quadSigmaInfPlace F d s₀) δ • (h'⁻¹ • uhpUTEquiv (u₂, t₁ + d_coord)) =
        h'⁻¹ • uhpUTEquiv (u₂, Real.log (d₂.1 0 0 / d₂.1 1 1) + t₁ + d_coord) := by
      rw [show toGLReal (quadSigmaInfPlace F d s₀) δ • (h'⁻¹ • uhpUTEquiv (u₂, t₁ + d_coord)) =
          h'⁻¹ • (d₁ • uhpUTEquiv (u₂, t₁ + d_coord)) from by simp only [d₁, ← mul_smul]; group,
        diag_uhpUTEquiv_smul_w3c hd₁_det hd₁01 hd₁10, hd₁_ratio, add_assoc]
    have hs_act (z : HilbertHalfSpace F₀) (w_pl : InfinitePlace F₀) : (s • z) w_pl = toGLReal w_pl δ • z w_pl := by
      change (s.1 • z) w_pl = _; conv_lhs => rw [← QuotientGroup.out_eq' s.1]
      exact HilbertModularForms.smul_apply δ z w_pl
    funext w_pl; obtain ⟨τ | τ, rfl⟩ := (quadPlacePairEquiv F h2 hσ).surjective w_pl
    · rw [quadPlacePairEquiv_inl, hs_act]
      change toGLReal (quadPlaceSection F d τ) δ • quadPairMeasurableEquiv F h2 hσ
          (e_pair ((u₁, u₂, d_coord), (t₁, rest))) (quadPlaceSection F d τ) =
        quadPairMeasurableEquiv F h2 hσ (e_pair _) (quadPlaceSection F d τ)
      rw [quadPairMeasurableEquiv_section, quadPairMeasurableEquiv_section]; dsimp only [e_pair]
      rw [mixedPairEquiv_w3c_apply, mixedPairEquiv_w3c_apply]
      by_cases hτ : τ = τ₀
      · subst hτ; rw [dite_eq_left rfl, dite_eq_left rfl]; exact hsmul_s₀
      · rw [dite_eq_right hτ, dite_eq_right hτ]
    · rw [quadPlacePairEquiv_inr, hs_act]
      change toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) δ • quadPairMeasurableEquiv F h2 hσ
          (e_pair ((u₁, u₂, d_coord), (t₁, rest))) (quadSigmaInfPlace F d (quadPlaceSection F d τ)) =
        quadPairMeasurableEquiv F h2 hσ (e_pair _) (quadSigmaInfPlace F d (quadPlaceSection F d τ))
      rw [quadPairMeasurableEquiv_sigma_section, quadPairMeasurableEquiv_sigma_section]; dsimp only [e_pair]
      rw [mixedPairEquiv_w3c_apply, mixedPairEquiv_w3c_apply]
      by_cases hτ : τ = τ₀
      · subst hτ; rw [dite_eq_left rfl, dite_eq_left rfl]; exact hsmul_σs₀
      · rw [dite_eq_right hτ, dite_eq_right hτ]
  have he_s : ∀ (s : S) (x : ℝ × ℝ × ℝ) (w : ℝ × (I₀ → UpperHalfPlane × UpperHalfPlane)), (e.symm (s • e (x, w))).1 = x :=
    fun s ⟨u₁, u₂, d_coord⟩ ⟨t₁, rest⟩ ↦ by rw [hs_e_eq s u₁ u₂ d_coord t₁ rest, e.symm_apply_apply]
  have he_s_indep : ∀ (s : S) (x₁ x₂ : ℝ × ℝ × ℝ) (w : ℝ × (I₀ → UpperHalfPlane × UpperHalfPlane)),
      (e.symm (s • e (x₁, w))).2 = (e.symm (s • e (x₂, w))).2 := fun s ⟨u₁, u₂, d₁⟩ ⟨u₁', u₂', d₂⟩ ⟨t₁, rest⟩ ↦ by
    rw [hs_e_eq s u₁ u₂ d₁ t₁ rest, hs_e_eq s u₁' u₂' d₂ t₁ rest, e.symm_apply_apply, e.symm_apply_apply]
  let f : HilbertHalfSpace F₀ → ℂ := quadTwistedTerm F P₀ k φ c γ
  let C_φ : ℂ := φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c)
  let c_k : ℂ := ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) ^ 2; let C_sgn : ℂ := if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k
  have hf_pair : ∀ x' : InfinitePlace F → UpperHalfPlane × UpperHalfPlane,
      f (quadPairMeasurableEquiv F h2 hσ x') = C_φ * ∏ τ : InfinitePlace F, c_k * bergmanPairDiag1D k
        (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) γ) (toGLReal (quadPlaceSection F d τ) γ) (x' τ).1 (x' τ).2 := by
    intro x'; have hterm : f (quadPairMeasurableEquiv F h2 hσ x') = C_φ * quadTwistedArch F k γ (quadPairMeasurableEquiv F h2 hσ x') := by
      simp only [f, quadTwistedTerm, bergmanTranslateTerm, quadTwistedArch, C_φ]; ring
    rw [hterm, quadTwistedArch_pairCoord F h2 hσ hγ_pos x']
  have hf_meas : Measurable f := by
    have hcomp : Measurable (f ∘ quadPairMeasurableEquiv F h2 hσ) := by
      rw [show f ∘ quadPairMeasurableEquiv F h2 hσ = fun x' ↦ C_φ * ∏ τ : InfinitePlace F, c_k * bergmanPairDiag1D k
          (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) γ) (toGLReal (quadPlaceSection F d τ) γ) (x' τ).1 (x' τ).2 from
        funext hf_pair]
      exact measurable_const.mul (Finset.measurable_prod Finset.univ fun τ _ ↦
        measurable_const.mul ((continuous_bergmanPairDiag1D k _ _).measurable.comp (measurable_pi_apply τ)))
    simpa [Function.comp_def] using hcomp.comp (quadPairMeasurableEquiv F h2 hσ).symm.measurable
  have hinv : ∀ (s : S) (z : HilbertHalfSpace F₀), f (s • z) = f z := fun s z ↦ by
    have h1 := quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c s.1 y z
    change quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F (s.1 • y)).1 (s.1 • z) = quadTwistedTerm F P₀ k φ c γ z at h1
    rwa [show s.1 • y = y from s.2] at h1
  let f₁ : ℝ × ℝ × ℝ → ℂ := fun p ↦ hypPairKernel1D k 1 (a / b) p.1 p.2.1 p.2.2
  let f₂ : ℝ × (I₀ → UpperHalfPlane × UpperHalfPlane) → ℂ := fun w ↦ (C_φ * c_k * C_sgn) * ∏ τ : I₀, c_k * bergmanPairDiag1D k
    (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ.1)) γ) (toGLReal (quadPlaceSection F d τ.1) γ) (w.2 τ).1 (w.2 τ).2
  have hf_eq : ∀ x w, f (e (x, w)) = f₁ x * f₂ w := fun ⟨u₁, u₂, d_coord⟩ ⟨t₁, rest⟩ ↦ by
    change f (quadPairMeasurableEquiv F h2 hσ (e_pair ((u₁, u₂, d_coord), (t₁, rest)))) = _; rw [hf_pair]
    have hprod_split : (∏ τ : InfinitePlace F, c_k * bergmanPairDiag1D k
          (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ)) γ) (toGLReal (quadPlaceSection F d τ) γ)
          (e_pair ((u₁, u₂, d_coord), (t₁, rest)) τ).1 (e_pair ((u₁, u₂, d_coord), (t₁, rest)) τ).2) =
        (c_k * bergmanPairDiag1D k M₁ M₂ (h⁻¹ • uhpUTEquiv (u₁, t₁)) (h'⁻¹ • uhpUTEquiv (u₂, t₁ + d_coord))) *
          ∏ τ : I₀, c_k * bergmanPairDiag1D k (toGLReal (quadSigmaInfPlace F d (quadPlaceSection F d τ.1)) γ)
            (toGLReal (quadPlaceSection F d τ.1) γ) (rest τ).1 (rest τ).2 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]; congr 1
      · simp only [e_pair, mixedPairEquiv_w3c_apply]; rfl
      · refine Finset.prod_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun τ _ ↦ ⟨τ.1, Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩, rfl⟩)
          fun τ hτ ↦ ?_; simp only [e_pair, mixedPairEquiv_w3c_apply, dite_eq_right (Finset.mem_erase.mp hτ).1]
    have hτ₀_eq : bergmanPairDiag1D k M₁ M₂ (h⁻¹ • uhpUTEquiv (u₁, t₁)) (h'⁻¹ • uhpUTEquiv (u₂, t₁ + d_coord)) =
        C_sgn * f₁ (u₁, u₂, d_coord) := by
      rw [bergmanPairDiag1D_conj_smul hM₁_det hM₂_det hh'_det hh_det,
        show h * M₁ * h'⁻¹ = TauCeti.diagGL ![Units.mk0 (1 : ℝ) one_ne_zero, Units.mk0 (1 : ℝ) one_ne_zero] from by
          have h1 : h * M₁ * h'⁻¹ = 1 := by dsimp [h']; group
          rw [h1]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp,
        show h' * M₂ * h⁻¹ = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] from by rw [← hconj]; dsimp [h']; group,
        bergmanPairDiag1D_diag_eq_hypPairKernel1D (by norm_num : (0 : ℝ) < 1 * 1) hab_pos]
      simp [C_sgn, f₁]
    rw [hprod_split, hτ₀_eq]; dsimp [f₂]; ring
  have hab_div_pos : 0 < a / b :=
    (mul_pos_iff.mp hab_pos).elim (fun ⟨ha_p, hb_p⟩ ↦ div_pos ha_p hb_p) (fun ⟨ha_n, hb_n⟩ ↦ div_pos_of_neg_of_neg ha_n hb_n)
  have hab_div_ne : 1 * (a / b) ≠ 1 := by rw [one_mul]; exact fun h1 ↦ hab_ne (eq_of_div_eq_one h1)
  exact integral_quotMeasureSubgroup_eq_zero_of_prod_factor_gen P₀ 𝔫₀ c S e he_mp he_s
    he_s_indep hf_meas hinv hf_eq hint (integrable_hypPairKernel1D hk one_pos hab_div_pos hab_div_ne)
    (integral_hypPairKernel1D_eq_zero hk one_pos hab_div_pos hab_div_ne)

end Lib.HilbertGalois
