module

public import Lib.HilbertGalois.Carayol.CarayolOrbitalUnfold
import Lib.HilbertGalois.Carayol.CarayolHyperbolicTile
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux
import Lib.HilbertGalois.Carayol.CarayolOrbitalTile
import Lib.Speed

/-!
# Hyperbolic Orbital Integral Vanishing in the Cocompact Trace Formula

1. `hyperbolic_diag_orbital_integral_Ico_eq_zero`: 1D diagonal hyperbolic integral vanishes
   on `1 ≤ ‖w‖ < lam` for any `1 < lam`.
2. `hyperbolic_orbital_integral_eq_zero_carayol`: every hyperbolic `ConjOrbit` contributes `0`
   to the cocompact Bergman trace formula.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section HyperbolicEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma hyp_polar_im_pos_iff {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < (Complex.polarCoord.symm (r, θ)).im ↔ θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im,
      Complex.I_re]; ring
  rw [him, mul_pos_iff_of_pos_left hr]
  refine ⟨fun hsin ↦ ⟨?_, hθ.2⟩, fun h ↦ Real.sin_pos_of_pos_of_lt_pi h.1 h.2⟩
  by_contra hle; push Not at hle
  have hneg : Real.sin θ ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [hθ.1])
    rwa [Real.sin_neg, neg_nonneg] at this
  linarith

private lemma hyp_div_exp_sub_inv_ne_zero {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hda : d < a)
    (θ : ℝ) :
    ((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ) ≠ 0 := by
  intro h; have heq := congrArg (‖·‖) (sub_eq_zero.mp h)
  rw [norm_mul, Complex.norm_of_nonneg (div_pos ha hd).le, Complex.norm_exp_I_mul_ofReal,
    show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one] at heq
  have := (one_lt_div hd).mpr hda; linarith

theorem hyperbolic_diag_orbital_integral_Ico_eq_zero {k : ℕ} (hk : 3 ≤ k) {a d lam : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hda : d < a) (_hlam : 1 < lam) :
    ∫ z in {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < lam},
      orbitalIntegrand k (diagGL a d ha.ne' hd.ne') z = 0 := by
  let S : Set UpperHalfPlane := {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < lam}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const (UpperHalfPlane.continuous_coe.norm.measurable)).inter
      (measurableSet_lt (UpperHalfPlane.continuous_coe.norm.measurable) measurable_const)
  rw [← integral_indicator hSm, integral_uhp_eq_setIntegral,
    show ∫ z in {z : ℂ | 0 < z.im},
        (z.im⁻¹ ^ 2 : ℝ) • S.indicator (orbitalIntegrand k (diagGL a d ha.ne' hd.ne'))
          (UpperHalfPlane.ofComplex z) =
      ∫ z : ℂ, Set.indicator ({z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < lam})
        (fun z ↦ (z.im⁻¹ ^ 2 : ℝ) •
          orbitalIntegrand k (diagGL a d ha.ne' hd.ne') (UpperHalfPlane.ofComplex z)) z from by
      rw [← integral_indicator (measurableSet_lt measurable_const Complex.continuous_im.measurable)]
      congr 1; ext z; by_cases hz : 0 < z.im <;>
        simp [Set.indicator, hz, S, UpperHalfPlane.ofComplex_apply_of_im_pos],
    ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in Complex.polarCoord.target, _ = 0
  rw [Complex.polarCoord_target]
  let c : ℂ := ((k : ℂ) - 1) / (4 * (Real.pi : ℂ)) * (2 * Complex.I * Real.sqrt (a / d)) ^ k
  have hpol (r θ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
      r • (((Complex.polarCoord.symm (r, θ)).im⁻¹ ^ 2 : ℝ) •
          orbitalIntegrand k (diagGL a d ha.ne' hd.ne')
            (UpperHalfPlane.ofComplex (Complex.polarCoord.symm (r, θ)))) =
        c * ((r : ℂ)⁻¹ * (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) -
          Complex.exp (-Complex.I * θ)) ^ (-(k : ℤ)) * (Real.sin θ : ℂ) ^ (k - 2)) := by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have him_polar : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
      rw [Complex.polarCoord_symm_apply]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im,
        Complex.I_re]; ring
    have hz_im : 0 < (Complex.polarCoord.symm (r, θ)).im := him_polar ▸ mul_pos hr hsin_pos
    set z : UpperHalfPlane := ⟨Complex.polarCoord.symm (r, θ), hz_im⟩
    have hz_exp : (z : ℂ) = (r : ℂ) * Complex.exp (Complex.I * θ) := by
      change (Complex.polarCoord.symm (r, θ) : ℂ) = _
      rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hconj_val : starRingEnd ℂ (z : ℂ) = (r : ℂ) * Complex.exp (-Complex.I * θ) := by
      rw [hz_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
    have hlam_eq : ((diagGL a d ha.ne' hd.ne' • z : UpperHalfPlane) : ℂ) - starRingEnd ℂ (z : ℂ) =
        (r : ℂ) * (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) := by
      rw [diagGL_smul a d ha hd z, hconj_val, hz_exp]; ring
    have hsqrt : (Real.sqrt (diagGL a d ha.ne' hd.ne').det.val : ℂ) =
        (Real.sqrt (a / d) : ℂ) * (d : ℂ) := by
      rw [diagGL_det, Real.sqrt_mul ha.le, Real.sqrt_div ha.le, ← Complex.ofReal_mul]
      congr 1; field_simp [Real.sqrt_ne_zero'.mpr hd]; rw [Real.sq_sqrt hd.le]
    have hne_neg : ((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ)) ≠ 0 := by
      simpa [neg_mul] using hyp_div_exp_sub_inv_ne_zero ha hd hda θ
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz_im, him_polar, Complex.real_smul,
      Complex.real_smul, orbitalIntegrand, carayolBergman1D, hlam_eq,
      show UpperHalfPlane.denom (diagGL a d ha.ne' hd.ne') z = (d : ℂ) by
        simp [diagGL, mkGL2, UpperHalfPlane.denom],
      show (z.im : ℂ) = (r : ℂ) * (Real.sin θ : ℂ) by
        change ((Complex.polarCoord.symm (r, θ)).im : ℂ) = _; rw [him_polar]; push_cast; rfl,
      hsqrt]
    simp only [div_pow, mul_pow, inv_eq_one_div, zpow_neg, zpow_natCast, neg_mul]
    rw [show (r : ℂ) ^ k = (r : ℂ) ^ (k - 2) * (r : ℂ) ^ 2 by rw [← pow_add, show k - 2 + 2 = k by omega],
      show (Real.sin θ : ℂ) ^ k = (Real.sin θ : ℂ) ^ (k - 2) * (Real.sin θ : ℂ) ^ 2 by
        rw [← pow_add, show k - 2 + 2 = k by omega],
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_pow, Complex.ofReal_one]
    dsimp only [c]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr hsin_pos.ne',
      Complex.ofReal_ne_zero.mpr hd.ne', hyp_div_exp_sub_inv_ne_zero ha hd hda θ, hne_neg]
    have hsin1 : (Real.sin θ : ℂ) * (Real.sin θ : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
    linear_combination ((Real.sin θ : ℂ) ^ (k - 2) * ((k : ℂ) - 1) *
      (2 * Complex.I * (Real.sqrt (a / d) : ℂ)) ^ k) * hsin1
  have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • Set.indicator ({z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < lam})
          (fun z ↦ (z.im⁻¹ ^ 2 : ℝ) •
            orbitalIntegrand k (diagGL a d ha.ne' hd.ne') (UpperHalfPlane.ofComplex z))
          (Complex.polarCoord.symm p) =
      ∫ p in Set.Ico (1 : ℝ) lam ×ˢ Set.Ioo (0 : ℝ) Real.pi,
        c * ((p.1 : ℂ)⁻¹ * (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * p.2) -
          Complex.exp (-Complex.I * p.2)) ^ (-(k : ℤ)) * (Real.sin p.2 : ℂ) ^ (k - 2)) := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, θ⟩
    by_cases hp : r ∈ Set.Ioi (0 : ℝ) ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
    · have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by simp [abs_of_pos hp.1]
      have him_iff := hyp_polar_im_pos_iff hp.1 hp.2
      by_cases hmem : r ∈ Set.Ico (1 : ℝ) lam ∧ θ ∈ Set.Ioo (0 : ℝ) Real.pi
      · have hz_mem : Complex.polarCoord.symm (r, θ) ∈
            {z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < lam} :=
          ⟨him_iff.mpr hmem.2, by rw [hnorm]; exact hmem.1.1, by rw [hnorm]; exact hmem.1.2⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hz_mem, Set.indicator_of_mem hmem]
        exact hpol r θ hp.1 hmem.2
      · have hz_not : Complex.polarCoord.symm (r, θ) ∉
            {z : ℂ | 0 < z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ < lam} := fun ⟨h1, h2, h3⟩ ↦
          hmem ⟨⟨hnorm ▸ h2, hnorm ▸ h3⟩, him_iff.mp h1⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hz_not, smul_zero,
          Set.indicator_of_notMem hmem]
    · have hp_not : ¬ (r ∈ Set.Ico (1 : ℝ) lam ∧ θ ∈ Set.Ioo (0 : ℝ) Real.pi) :=
        fun ⟨hr1, hθ1⟩ ↦ hp ⟨lt_of_lt_of_le zero_lt_one hr1.1, ⟨by linarith [Real.pi_pos, hθ1.1], hθ1.2⟩⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp_not]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)⁻¹ *
        (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * p.2) - Complex.exp (-Complex.I * p.2)) ^
          (-(k : ℤ)) * (Real.sin p.2 : ℂ) ^ (k - 2))
      (Set.Ico (1 : ℝ) lam ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
    ((((ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ Complex.ofReal_ne_zero.mpr (by linarith [hp.1.1])).mul
      (ContinuousOn.zpow₀ (by fun_prop) (-(k : ℤ)) fun p _ ↦
        Or.inl (hyp_div_exp_sub_inv_ne_zero ha hd hda p.2))).mul (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [hprod, integral_const_mul, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  dsimp only
  have hinner : ∀ r ∈ Set.Ico (1 : ℝ) lam,
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, (r : ℂ)⁻¹ *
        (((a / d : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^
          (-(k : ℤ)) * (Real.sin θ : ℂ) ^ (k - 2) = 0 := fun r _ ↦ by
    simp_rw [mul_assoc, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_hyperbolic_polar_angle_eq_zero hk ((one_lt_div hd).mpr hda), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ico hinner, integral_zero, mul_zero]

theorem hyperbolic_orbital_integral_eq_zero_carayol (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (c : QuatCurveComponents D τ₀ K) (q : PlusBar D τ₀ K)
    (hhyp : (D.toGL2Real τ₀ hsplit q.out.1).IsHyperbolic)
    (hsum : Summable fun r : GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) q ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q (barSmul D τ₀ hsplit K c.out r.out⁻¹ z)‖) :
    ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
        (MulAction.stabilizer (GammaBar D τ₀ K c.out) q),
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z = 0 := by
  let δ := q.out
  let M := D.toGL2Real τ₀ hsplit δ.1
  let H := MulAction.stabilizer (GammaBar D τ₀ K c.out) q
  let H₀ := hyperbolicCentralizerSubgroup D τ₀ hsplit K c.out q
  have hH₀_le : H₀ ≤ H := fun _ hr ↦ hr.1
  let _ := finite_hyperbolic_stab_quot_centralizer D τ₀ hsplit K c.out q
  let G := fun z : UpperHalfPlane ↦
    heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
      orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z
  have hG_cont : Continuous G :=
    continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q)
  have hG_inv (γ : H) (z : UpperHalfPlane) : G (barSmul D τ₀ hsplit K c.out γ.1 z) = G z := by
    dsimp only [G]; congr 1
    have hq_stab : plusConj D τ₀ K γ.1.out.1 q = q := by
      have := γ.2; rw [MulAction.mem_stabilizer_iff] at this
      rw [← QuotientGroup.out_eq' γ.1] at this
      exact this
    have hsm : barSmul D τ₀ hsplit K c.out γ.1 z = D.toGL2Real τ₀ hsplit γ.1.out.1.1 • z := by
      conv_lhs => rw [← QuotientGroup.out_eq' γ.1]
      rfl
    rw [hsm]; conv_lhs => rw [← hq_stab]
    exact orbitalWeightTerm_conj D τ₀ hsplit hw_ge hw_par K hZ γ.1.out.1 q z
  obtain ⟨hsum₀, hmul⟩ := conjOrbitFundDomain_subgroup_index_mul D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
    hH₀_le hG_cont hG_inv hsum
  obtain ⟨hInt₀, _⟩ := conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK c.out H₀
    hG_cont hsum₀
  obtain ⟨g, a₀, d₀, lam₀, ha₀, hd₀, hg, hda, hlam, hconj, hS_meas, hS_disj, hS_cov⟩ :=
    hyperbolic_centralizer_cyclic_tiling D τ₀ hF hindef hsplit 𝒪 hKo hK c.out q hhyp
  let S₀ : Set UpperHalfPlane := {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < lam₀}
  let S_hyp : Set UpperHalfPlane := (fun w : UpperHalfPlane ↦ g • w) '' S₀
  have htile := integral_conjOrbitFundDomain_eq_tile D τ₀ hF hindef hsplit 𝒪 hKo hK c.out H₀ hG_cont
    (fun γ z ↦ hG_inv ⟨γ.1, hH₀_le γ.2⟩ z) hInt₀ hS_meas hS_disj hS_cov
  have hS_zero : ∫ z in S_hyp, G z = 0 := by
    let C_q : ℂ := heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
      ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹))
    have hG_eq (z : UpperHalfPlane) : G z = C_q * orbitalIntegrand (w.k τ₀) M z := by
      dsimp only [G, C_q]
      conv_lhs => rw [← QuotientGroup.out_eq' q, orbitalWeightTerm_mk]
      ring
    simp_rw [hG_eq, integral_const_mul]
    let e : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
      ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩,
        (continuous_const_smul g).measurable, (continuous_const_smul g⁻¹).measurable⟩
    have hpre : e ⁻¹' S_hyp = S₀ := e.preimage_image S₀
    have himg : ∫ z in S_hyp, orbitalIntegrand (w.k τ₀) M z =
        ∫ u in S₀, orbitalIntegrand (w.k τ₀) M (g • u) := by
      have hmp := (MeasureTheory.measurePreserving_smul g volume).setIntegral_preimage_emb
        e.measurableEmbedding (orbitalIntegrand (w.k τ₀) M) S_hyp
      rw [show (fun x ↦ g • x) ⁻¹' S_hyp = S₀ from hpre] at hmp
      exact hmp.symm
    rw [himg]
    have hdiag_det : 0 < (diagGL a₀ d₀ ha₀.ne' hd₀.ne').det.val := by
      rw [diagGL_det]; exact mul_pos ha₀ hd₀
    by_cases ht : 0 < M.val.trace
    · have hM_eq : M = g * diagGL a₀ d₀ ha₀.ne' hd₀.ne' * g⁻¹ := by
        have hc : g⁻¹ * M * g = diagGL a₀ d₀ ha₀.ne' hd₀.ne' := by
          have h' := hconj
          change g⁻¹ * (if 0 < M.val.trace then M else -M) * g = _ at h'
          simpa only [ht, ite_true] using h'
        rw [← hc]; group
      have hint_eq : ∀ u : UpperHalfPlane,
          orbitalIntegrand (w.k τ₀) M (g • u) =
            orbitalIntegrand (w.k τ₀) (diagGL a₀ d₀ ha₀.ne' hd₀.ne') u := fun u ↦ by
        rw [hM_eq]; exact orbitalIntegrand_conj hg hdiag_det (w.k τ₀) u
      simp_rw [hint_eq]
      rw [hyperbolic_diag_orbital_integral_Ico_eq_zero hk₀ ha₀ hd₀ hda hlam, mul_zero]
    · have hM_eq : M = -(g * diagGL a₀ d₀ ha₀.ne' hd₀.ne' * g⁻¹) := by
        have hc : g⁻¹ * (-M) * g = diagGL a₀ d₀ ha₀.ne' hd₀.ne' := by
          have h' := hconj
          change g⁻¹ * (if 0 < M.val.trace then M else -M) * g = _ at h'
          simpa only [ht, ite_false] using h'
        have h1 : -M = g * diagGL a₀ d₀ ha₀.ne' hd₀.ne' * g⁻¹ := by rw [← hc]; group
        rw [← h1, neg_neg]
      have hint_eq : ∀ u : UpperHalfPlane,
          orbitalIntegrand (w.k τ₀) M (g • u) =
            (-1 : ℂ) ^ (w.k τ₀) *
              orbitalIntegrand (w.k τ₀) (diagGL a₀ d₀ ha₀.ne' hd₀.ne') u := fun u ↦ by
        rw [hM_eq, orbitalIntegrand_neg, orbitalIntegrand_conj hg hdiag_det (w.k τ₀) u]
      simp_rw [hint_eq, integral_const_mul]
      rw [hyperbolic_diag_orbital_integral_Ico_eq_zero hk₀ ha₀ hd₀ hda hlam, mul_zero, mul_zero]
  rw [htile, hS_zero] at hmul
  have hcard0 : (Nat.card (H ⧸ H₀.subgroupOf H) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact (mul_eq_zero.mp hmul.symm).resolve_left hcard0

end HyperbolicEval

end Lib.HilbertGalois.Carayol
