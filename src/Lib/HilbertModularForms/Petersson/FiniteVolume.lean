module

public import Lib.HilbertModularForms.Petersson.PGL2Action
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Lib.HilbertModularForms.FiniteDim.Sturm
import Lib.HilbertModularForms.Petersson.ProperAction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Finite volume and strict positivity of `quotMeasureAt`

Proves finite volume of `quotMeasureAt U g` via a finite Siegel cover (`isFiniteMeasure_quotMeasureAt`)
and strict positivity on nonempty `PGammaAt U g`-invariant open sets (`quotMeasureAt_pos_of_isOpen`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField
open UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_siegel_cover_of_isOpen {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) :
    ∃ (y₀ : ℝ) (H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])), 0 < y₀ ∧
      ∀ (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
        ∃ γ ∈ GL2Plus F, ∃ h ∈ H, ∃ u ∈ U,
          diagEmb γ * g = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im := by
  classical
  obtain ⟨M, hM, hMU⟩ := (hasBasis_nhds_one_principalLevel F (Fin 2)).mem_iff.mp
    (hopen.mem_nhds (one_mem U))
  obtain ⟨V, hV⟩ := exists_finset_integralGL_cover (F := F) M hM
  let P : PolarizationData F := Classical.arbitrary _
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover P 1
  refine ⟨y₀, H.biUnion fun h ↦ V.image fun u₀ ↦ h * integralGL F (Fin 2) u₀, hy₀, fun z g ↦ ?_⟩
  obtain ⟨γ, hγ, h, hh, u, hu, hgu, hy⟩ := hcov z g
  have hu' : u ∈ (integralGL F (Fin 2)).range := by
    simpa [K1, Ideal.one_eq_top, level1_top] using hu
  obtain ⟨u', rfl⟩ := hu'
  obtain ⟨u₀, hu₀, hk⟩ := hV u'
  refine ⟨γ, hγ, h * integralGL F (Fin 2) u₀, Finset.mem_biUnion.mpr
    ⟨h, hh, Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩⟩, integralGL F (Fin 2) (u₀⁻¹ * u'), hMU hk, ?_, hy⟩
  rw [hgu, mul_assoc, ← map_mul, mul_inv_cancel_left]

private theorem volume_siegelBox_lt_top {y₀ R : ℝ} (hy₀ : 0 < y₀) (_hR : 0 ≤ R) :
    volume {z : HilbertHalfSpace F | (∀ w, y₀ ≤ (z w).im) ∧ ∀ w, |(z w).re| ≤ R} < ⊤ := by
  let _ := ‹NumberField.IsTotallyReal F›
  let S1 : Set UpperHalfPlane := {τ : UpperHalfPlane | y₀ ≤ τ.im ∧ |τ.re| ≤ R}
  have hS1_eq : {z : HilbertHalfSpace F | (∀ w, y₀ ≤ (z w).im) ∧ ∀ w, |(z w).re| ≤ R} =
      Set.univ.pi fun _ ↦ S1 := by ext z; simp [S1, forall_and]
  rw [hS1_eq, volume_pi_pi]
  refine ENNReal.prod_lt_top fun _ _ ↦ ?_
  rw [UpperHalfPlane.volume_eq_lintegral]
  have himg : ((↑) : UpperHalfPlane → ℂ) '' S1 = {z : ℂ | y₀ ≤ z.im ∧ |z.re| ≤ R} := by
    ext z; exact ⟨fun ⟨_, h, hr⟩ ↦ hr ▸ h, fun h ↦ ⟨⟨z, hy₀.trans_le h.1⟩, h, rfl⟩⟩
  rw [himg]
  let e := Complex.measurableEquivRealProd
  have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have hpre : e ⁻¹' (Set.Icc (-R) R ×ˢ Set.Ici y₀) = {z : ℂ | y₀ ≤ z.im ∧ |z.re| ≤ R} := by
    ext z; simp [e, abs_le, and_comm]
  have hlint : ∫⁻ z in e ⁻¹' (Set.Icc (-R) R ×ˢ Set.Ici y₀),
      (((1 / ‖z.im‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) ∂volume =
      ∫⁻ p in Set.Icc (-R) R ×ˢ Set.Ici y₀, (((1 / ‖p.2‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) ∂volume :=
    hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ (((1 / ‖p.2‖₊ : NNReal) ^ 2 : NNReal) : ENNReal)) (Set.Icc (-R) R ×ˢ Set.Ici y₀)
  rw [← hpre, hlint, Measure.volume_eq_prod, setLIntegral_prod]
  · dsimp only; rw [setLIntegral_const]
    have h1 : volume (Set.Icc (-R) R) < ⊤ := by simp
    have h2 : ∫⁻ y in Set.Ici y₀, (((1 / ‖y‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) < ⊤ := by
      have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi (y₀ / 2)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (half_pos hy₀)
      have hlt := (hint.mono_set (Set.Ici_subset_Ioi.mpr (half_lt_self hy₀))).2
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun y hy ↦ ?_) hlt
      have hypos : 0 < y := hy₀.trans_le hy
      have hrw : (((1 / ‖y‖₊ : NNReal) ^ 2 : NNReal) : ℝ) = y ^ (-2 : ℝ) := by
        rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, coe_nnNorm,
          Real.norm_of_nonneg hypos.le, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast, zpow_neg, one_div, inv_pow]; rfl
      have h_eq : (((1 / ‖y‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) = ‖y ^ (-2 : ℝ)‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hypos.le _),
          ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hypos.le _)]
        exact congrArg ((↑) : NNReal → ENNReal) (NNReal.coe_injective hrw)
      exact h_eq.le
    exact ENNReal.mul_lt_top h2 h1
  · fun_prop

theorem isFiniteMeasure_quotMeasureAt {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsFiniteMeasure (quotMeasureAt U g) := by
  classical
  let U' : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := U.map (MulAut.conj g).toMonoidHom
  have hU'_open : IsOpen (U' : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [Subgroup.coe_map]
    convert (Homeomorph.mulRight g⁻¹).isOpenMap _ ((Homeomorph.mulLeft g).isOpenMap _ hopen) using 1
    ext x; simp only [Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨g * y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_siegel_cover_of_isOpen hU'_open
  obtain ⟨N, hN, hNU'⟩ := (hasBasis_nhds_one_principalLevel F (Fin 2)).mem_iff.mp
    (hU'_open.mem_nhds (one_mem U'))
  obtain ⟨M₀, hM₀, hM₀_conj⟩ := exists_forall_map_conj_principalLevel_le F
    (fun h : H ↦ h.1) (fun _ ↦ hN)
  have hm0 : Ideal.absNorm M₀ ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hM₀
  let m : ℝ := Ideal.absNorm M₀
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hempty : ∀ w : {w : InfinitePlace F // w.IsComplex}, False :=
    fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)
  let eR : (InfinitePlace F → ℝ) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
    { toFun := fun f ↦ (fun w ↦ f w.1, 0), invFun := fun x w ↦ x.1 ⟨w, IsTotallyReal.isReal w⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      continuous_toFun := (continuous_pi fun w ↦ continuous_apply w.1).prodMk continuous_const
      continuous_invFun := continuous_pi fun w ↦ (continuous_apply _).comp continuous_fst }
  let bF := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm.toLinearEquiv
  obtain ⟨R₀, hR₀⟩ := (ZSpan.fundamentalDomain_isBounded bF).subset_closedBall 0
  let R : ℝ := m * max 0 R₀
  let Box : Set (HilbertHalfSpace F) := {z | (∀ w, y₀ ≤ (z w).im) ∧ ∀ w, |(z w).re| ≤ R}
  have hBox_meas : MeasurableSet Box := by
    have hBox_eq : Box = (⋂ w, {z : HilbertHalfSpace F | y₀ ≤ (z w).im}) ∩
        (⋂ w, {z : HilbertHalfSpace F | |(z w).re| ≤ R}) := by ext z; simp [Box]
    rw [hBox_eq]
    exact (MeasurableSet.iInter fun w ↦ measurableSet_le measurable_const
      (UpperHalfPlane.continuous_im.comp (continuous_apply w)).measurable).inter
      (MeasurableSet.iInter fun w ↦ measurableSet_le
        (continuous_abs.comp (Complex.continuous_re.comp
          (UpperHalfPlane.continuous_coe.comp (continuous_apply w)))).measurable measurable_const)
  have hBox_vol : volume Box < ⊤ := volume_siegelBox_lt_top hy₀ (mul_nonneg hm_pos.le (le_max_left 0 R₀))
  let H_hit := H.filter fun h ↦ ∃ γ ∈ GL2Plus F, ∃ u ∈ U', diagEmb γ = h * u
  let γ_h (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : GL (Fin 2) F :=
    Classical.epsilon fun γ : GL (Fin 2) F ↦ γ ∈ GL2Plus F ∧ ∃ u ∈ U', diagEmb γ = h * u
  let F_set : Set (HilbertHalfSpace F) :=
    ⋃ h ∈ H_hit, (fun z : HilbertHalfSpace F ↦ (γ_h h)⁻¹ • z) '' Box
  have himg (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      ((fun z : HilbertHalfSpace F ↦ (γ_h h)⁻¹ • z) '' Box) =
      ((fun z : HilbertHalfSpace F ↦ pgl2Mk (γ_h h) • z) ⁻¹' Box) := by
    ext z; exact ⟨fun ⟨w, hw, h⟩ ↦ by simpa [← h, pgl2Mk_smul, ← mul_smul] using hw,
      fun hz ↦ ⟨pgl2Mk (γ_h h) • z, hz, by simp [pgl2Mk_smul, ← mul_smul]⟩⟩
  have hF_meas : MeasurableSet F_set := Finset.measurableSet_biUnion H_hit fun h _ ↦ by
    rw [himg h]; exact hBox_meas.preimage (measurePreserving_smul_PGL2 (pgl2Mk (γ_h h))).measurable
  have hF_vol : volume F_set < ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun h _ ↦ by
      rw [himg h, (measurePreserving_smul_PGL2 (pgl2Mk (γ_h h))).measure_preimage hBox_meas.nullMeasurableSet]
      exact hBox_vol)
  have hcov_F : ∀ z : HilbertHalfSpace F, ∃ q : PGammaAt U g, q • z ∈ F_set := fun z ↦ by
    obtain ⟨γ₀, hγ₀, h, hh, u, hu, hgu, hy⟩ := hcov z 1; rw [mul_one] at hgu
    let x : InfinitePlace F → ℝ := fun w ↦ ((γ₀ • z) w).re / m
    obtain ⟨⟨v, hvL⟩, hv⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bF x
    have hv_span : ∃ a : 𝓞 F, (fun w ↦ realEmb w (a : F)) = v := by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hvL
      have hc' := congrArg eR hc
      simp only [_root_.map_sum, _root_.map_zsmul, bF, Module.Basis.map_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply] at hc'
      obtain ⟨a, ha⟩ := (NumberField.mixedEmbedding.mem_span_latticeBasis F).mp
        ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, hc'⟩)
      have ha' := congrArg eR.symm ha; rw [eR.symm_apply_apply] at ha'
      exact ⟨a, funext fun w ↦ by
        have hwa : (NumberField.mixedEmbedding F (a : F)).1 ⟨w, IsTotallyReal.isReal w⟩ = v w := congrFun ha' w
        rwa [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal] at hwa⟩
    obtain ⟨a, ha⟩ := hv_span
    let r : 𝓞 F := (Ideal.absNorm M₀ : 𝓞 F) * a
    have hrM₀ : r ∈ M₀ := Ideal.mul_mem_right _ M₀ (Ideal.absNorm_mem M₀)
    let γ_u : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F r)
    have hγ_u_pos : γ_u ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (γ_u.det : F) = 1 by
        simp [γ_u, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
      exact NumberField.isTotallyPositive_one
    have hγ_u_mem : diagEmb γ_u ∈ principalLevel F (Fin 2) M₀ := by
      have heq : diagEmb γ_u = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [γ_u, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      rw [heq]; exact (upperRightHom_algebraMap_mem_principalLevel_iff hM₀).mpr hrM₀
    have hu_conj : h⁻¹ * diagEmb γ_u * h ∈ U' := hNU' (hM₀_conj ⟨h, hh⟩ ⟨diagEmb γ_u, hγ_u_mem, rfl⟩)
    have hh_hit : h ∈ H_hit := Finset.mem_filter.mpr ⟨hh, γ₀, hγ₀, u, hu, hgu⟩
    obtain ⟨hγh_pos, u_h, hu_h, hγh_eq⟩ := Classical.epsilon_spec
      (p := fun γ : GL (Fin 2) F ↦ γ ∈ GL2Plus F ∧ ∃ u ∈ U', diagEmb γ = h * u) ⟨γ₀, hγ₀, u, hu, hgu⟩
    let γ : GL (Fin 2) F := (γ_h h)⁻¹ * (γ_u * γ₀)
    have hγ_mem : γ ∈ GammaAt U g := by
      refine ⟨show γ ∈ GL2Plus F from mul_mem (inv_mem hγh_pos) (mul_mem hγ_u_pos hγ₀), ?_⟩
      change diagEmb γ ∈ U'
      have hγh_eq' : diagEmb (γ_h h) = h * u_h := hγh_eq
      rw [show diagEmb γ = u_h⁻¹ * (h⁻¹ * diagEmb γ_u * h * u) by simp only [γ, map_mul, map_inv, hγh_eq', hgu]; group]
      exact mul_mem (inv_mem hu_h) (mul_mem hu_conj hu)
    have hgu_act : γ_u • (γ₀ • z) = addReal (algebraMap (𝓞 F) F r) (γ₀ • z) := upperRightHom_smul _ _
    refine ⟨⟨pgl2Mk γ, γ, hγ_mem, rfl⟩, Set.mem_iUnion₂.mpr ⟨h, hh_hit, γ_u • (γ₀ • z), ?_, ?_⟩⟩
    · refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
      · change y₀ ≤ ((γ_u • (γ₀ • z)) w : ℂ).im
        rw [hgu_act, addReal, UpperHalfPlane.coe_vadd, Complex.add_im, Complex.ofReal_im, zero_add]; exact hy w
      · have hv' : v + x ∈ ZSpan.fundamentalDomain bF := hv.1
        have hnorm : ‖v + x‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hv'
        have hcomp : |v w + x w| ≤ R₀ :=
          (norm_le_pi_norm (v + x) w).trans hnorm
        have hre : ((γ_u • (γ₀ • z)) w : ℂ).re = m * (v w + x w) := by
          have h1 : realEmb w ((r : 𝓞 F) : F) = m * v w := by simp [r, m, congrFun ha w]
          rw [hgu_act, addReal, UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re, h1]
          dsimp [x]; field_simp [hm_pos.ne']
        change |((γ_u • (γ₀ • z)) w : ℂ).re| ≤ R
        rw [hre, abs_mul, abs_of_pos hm_pos]
        exact mul_le_mul_of_nonneg_left (hcomp.trans (le_max_right 0 R₀)) hm_pos.le
    · change (γ_h h)⁻¹ • (γ_u • (γ₀ • z)) = (pgl2Mk γ) • z; simp only [pgl2Mk_smul, γ, mul_smul]
  let _ : TopologicalSpace (PGammaAt U g) := ⊥; let _ : MeasurableSpace (PGammaAt U g) := ⊤
  have : Countable (PGammaAt U g) := countable_PGammaAt U g
  have : MeasurableSMul₂ (PGammaAt U g) (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨γ, _, hγ⟩ := q.2; refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w γ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hγ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w γ)).measurable.comp (measurable_pi_apply w)⟩
  have : SMulInvariantMeasure (PGammaAt U g) (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (count : Measure (PGammaAt U g)) (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact hcpt g
  let E : Set (HilbertHalfSpace F × PGammaAt U g) := (fun p ↦ p.2 • p.1) ⁻¹' F_set
  have h_one_le (z : HilbertHalfSpace F) : 1 ≤ count (Prod.mk z ⁻¹' E) := by
    obtain ⟨q, hq⟩ := hcov_F z; exact (le_tsum (fun _ ↦ 1) (⟨q, hq⟩ : Prod.mk z ⁻¹' E)).trans le_count_apply
  refine ⟨?_⟩
  calc quotMeasureAt U g Set.univ
      = ∫⁻ _, 1 ∂quotMeasureAt U g := lintegral_one.symm
    _ ≤ ∫⁻ z, count (Prod.mk z ⁻¹' E) ∂quotMeasureAt U g := lintegral_mono h_one_le
    _ = (quotMeasureAt U g).prod count E := (Measure.prod_apply (hF_meas.preimage (by fun_prop))).symm
    _ ≤ volume F_set := (measurePreserving_cutoffMeasure (ν := (count : Measure (PGammaAt U g)))
          (μ := volume)).measure_preimage_le F_set
    _ < ⊤ := hF_vol

/-- Strict positivity of `quotMeasureAt U g` on nonempty `PGammaAt U g`-invariant open sets. -/
theorem quotMeasureAt_pos_of_isOpen {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (_hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {s : Set (HilbertHalfSpace F)} (hs : IsOpen s) (hne : s.Nonempty)
    (hinv : ∀ q : PGammaAt U g, ∀ z ∈ s, q • z ∈ s) :
    0 < quotMeasureAt U g s := by
  let _ : MeasurableSpace (PGammaAt U g) := ⊤
  have : Countable (PGammaAt U g) := countable_PGammaAt U g
  have : MeasurableSMul₂ (PGammaAt U g) (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨γ, _, hγ⟩ := q.2; refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w γ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hγ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w γ)).measurable.comp (measurable_pi_apply w)⟩
  have : SMulInvariantMeasure (PGammaAt U g) (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (count : Measure (PGammaAt U g)) (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact hcpt g
  have hvol_pos : 0 < volume s := by
    have hopenpos : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
      refine ⟨fun U hU hUne hU0 ↦ ?_⟩
      rw [UpperHalfPlane.volume_eq_lintegral] at hU0
      have himg_open : IsOpen (((↑) : ℍ → ℂ) '' U) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
      have h0 := (lintegral_eq_zero_iff (by fun_prop)).mp hU0
      have hpos_ae : ∀ᵐ z ∂(volume.restrict (((↑) : ℍ → ℂ) '' U)),
          (0 : ENNReal) < (((1 / ‖z.im‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) := by
        filter_upwards [ae_restrict_mem himg_open.measurableSet] with z hz
        obtain ⟨τ, _, rfl⟩ := hz
        exact ENNReal.coe_pos.mpr (pow_pos (div_pos one_pos (nnNorm_pos.mpr τ.im_ne_zero)) 2)
      have hempty : volume (((↑) : ℍ → ℂ) '' U) = 0 := by
        have hfalse : ∀ᵐ z ∂(volume.restrict (((↑) : ℍ → ℂ) '' U)), False := by
          filter_upwards [h0, hpos_ae] with z hz0 hzp; exact hzp.ne' hz0
        rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact himg_open.measure_ne_zero volume (hUne.image _) hempty
    exact hs.measure_pos volume hne
  have hpre : (fun p : HilbertHalfSpace F × PGammaAt U g ↦ p.2 • p.1) ⁻¹' s = s ×ˢ Set.univ := by
    ext ⟨z, q⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    exact ⟨fun h ↦ by simpa using hinv q⁻¹ (q • z) h, fun h ↦ hinv q z h⟩
  have hmp := measurePreserving_cutoffMeasure (ν := (count : Measure (PGammaAt U g))) (μ := (volume : Measure (HilbertHalfSpace F)))
  have hvol_eq : volume s = quotMeasureAt U g s * count (Set.univ : Set (PGammaAt U g)) := by
    rw [← hmp.measure_preimage hs.nullMeasurableSet, hpre, Measure.prod_prod]; rfl
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_mul] at hvol_eq
  exact hvol_pos.ne' hvol_eq

end Lib.HilbertModularForms
