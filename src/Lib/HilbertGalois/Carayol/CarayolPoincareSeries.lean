module

public import Lib.HilbertGalois.Carayol.CarayolPoincareConv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Poincaré–Bergman Series Modularity, Holomorphicity, and Petersson Reproducing Identity

Completes the Poincaré–Bergman series `P_{z, c, v₀}` from `CarayolPoincareConv`:
1. `poincareSeries_eq_tsum_gammaBar`, `poincareSeries_summable`, and locally uniform convergence
   giving `poincareSeries_holomorphic`.
2. `poincareSeries_mem_indefQuatForms`: `P_{z, c, v₀} ∈ IndefQuatForms D τ₀ hsplit w K`.
3. `peterssonInner_poincareSeries`: `peterssonInner ⟨P_{z, c, v₀}, _⟩ f = ⟪e v₀, e (f.1 z c.out)⟫_ℂ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section PoincareMem

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma poincareTermBar_differentiableOn (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (q : PlusBar D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    DifferentiableOn ℂ
      (fun u : ℂ ↦ poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z (UpperHalfPlane.ofComplex u) v₀ j)
      {u : ℂ | 0 < u.im} := by
  induction q using QuotientGroup.induction_on with | _ δ =>
  simp_rw [poincareTermBar_mk, poincareSlashRep, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, Pi.smul_apply, smul_eq_mul]
  let M := D.toGL2Real τ₀ hsplit δ.1
  have hM_pos : 0 < M.det.val := toGL2Real_det_pos_of_plus D τ₀ hsplit δ.2
  have hden_diff : DifferentiableOn ℂ (fun u : ℂ ↦ (M 1 0 : ℂ) * u + (M 1 1 : ℂ)) {u : ℂ | 0 < u.im} :=
    ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _)).differentiableOn
  have hnum_diff : DifferentiableOn ℂ (fun u : ℂ ↦ (M 0 0 : ℂ) * u + (M 0 1 : ℂ)) {u : ℂ | 0 < u.im} :=
    ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _)).differentiableOn
  have hden_nz : ∀ u ∈ {u : ℂ | 0 < u.im}, (M 1 0 : ℂ) * u + (M 1 1 : ℂ) ≠ 0 := fun u hu ↦ by
    have hof := UpperHalfPlane.ofComplex_apply_of_im_pos hu
    simpa [UpperHalfPlane.denom, hof] using UpperHalfPlane.denom_ne_zero M ⟨u, hu⟩
  have hact_diff : DifferentiableOn ℂ
      (fun u : ℂ ↦ ((M • UpperHalfPlane.ofComplex u : UpperHalfPlane) : ℂ)) {u : ℂ | 0 < u.im} := by
    refine (hnum_diff.div hden_diff hden_nz).congr fun u hu ↦ ?_
    have hof := UpperHalfPlane.ofComplex_apply_of_im_pos hu
    rw [UpperHalfPlane.coe_smul_of_det_pos hM_pos]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, hof]
  have hberg_diff : DifferentiableOn ℂ
      (fun u : ℂ ↦ carayolBergman1D (w.k τ₀) (M • UpperHalfPlane.ofComplex u) z) {u : ℂ | 0 < u.im} := by
    refine DifferentiableOn.const_mul (DifferentiableOn.pow (DifferentiableOn.div
      (differentiableOn_const _) (hact_diff.sub (differentiableOn_const _)) fun u _ ↦
        sub_conj_ne_zero _ z) _) _
  have hdz_diff : DifferentiableOn ℂ
      (fun u : ℂ ↦ (UpperHalfPlane.denom M (UpperHalfPlane.ofComplex u)) ^ (-(w.k τ₀ : ℤ)))
      {u : ℂ | 0 < u.im} := by
    refine (((hden_diff.pow (w.k τ₀)).inv fun u hu ↦ pow_ne_zero _ (hden_nz u hu)).congr fun u hu ↦ ?_)
    simp [UpperHalfPlane.denom, UpperHalfPlane.ofComplex_apply_of_im_pos hu, zpow_neg, zpow_natCast]
  exact (((hberg_diff.mul (differentiableOn_const _)).mul hdz_diff).mul (differentiableOn_const _))

def gammaBarCosetLift (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (c_rep : D.QuatAdelic) (δ₀ : D.plusGroup τ₀)
    (p : GammaBar D τ₀ K c_rep) : PlusBar D τ₀ K :=
  Quotient.liftOn' p (fun γ ↦ ((γ.1 * δ₀ : D.plusGroup τ₀) : PlusBar D τ₀ K)) fun γ₁ γ₂ h ↦ by
    rcases (QuotientGroup.leftRel_apply).mp h with ⟨u, hu, hu_eq⟩
    apply QuotientGroup.eq.mpr; refine ⟨u, hu, ?_⟩
    have hγ : γ₁.1⁻¹ * γ₂.1 = ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ := Subtype.ext hu_eq
    have hcomm : (δ₀⁻¹ * (γ₁.1⁻¹ * γ₂.1) * δ₀).1 = centralUnit D u := by
      rw [hγ]; apply Units.ext
      change δ₀.1⁻¹.val * algebraMap F D.Carrier u.val * δ₀.1.val = algebraMap F D.Carrier u.val
      rw [← Algebra.commutes u.val δ₀.1⁻¹.val, mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]
    simpa [mul_assoc] using hcomm

/-- On each double-coset component `g` equivalent to `c.out`, `poincareSeries` reduces to a `tsum`
over `GammaBar D τ₀ K c.out`. -/
lemma poincareSeries_eq_tsum_gammaBar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {g : D.QuatAdelic} {δ₀ : D.plusGroup τ₀} (hδ₀ : c.out⁻¹ * D.diagEmb δ₀.1 * g ∈ K) :
    poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y g =
      ∑' p : GammaBar D τ₀ K c.out,
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ
          (gammaBarCosetLift D τ₀ K c.out δ₀ p) z y v₀ := by
  classical
  let S : Set (PlusBar D τ₀ K) := {q | c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K}
  obtain ⟨hφ_inj, hφ_mem⟩ := plusBar_coset_equiv_gammaBar D τ₀ K hδ₀
  let φ := gammaBarCosetLift D τ₀ K c.out δ₀
  have htsum_sub : poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y g =
      ∑' q : S, poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q.1 z y v₀ := by
    rw [poincareSeries]
    refine (tsum_congr fun q ↦ ?_).trans
      (tsum_subtype S fun q ↦ poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀).symm
    change (if q ∈ S then poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀ else 0) =
      S.indicator (fun q ↦ poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀) q
    simp [Set.indicator]
  rw [htsum_sub]
  let e_inj := Equiv.ofInjective φ hφ_inj
  let eS : GammaBar D τ₀ K c.out ≃ S :=
    { toFun := fun p ↦ ⟨φ p, (hφ_mem (φ p)).mpr ⟨p, rfl⟩⟩
      invFun := fun q ↦ e_inj.symm ⟨q.1, (hφ_mem q.1).mp q.2⟩
      left_inv := fun p ↦ e_inj.left_inv p
      right_inv := fun q ↦ Subtype.ext (show φ (e_inj.symm ⟨q.1, (hφ_mem q.1).mp q.2⟩) = q.1 from
        congrArg Subtype.val (e_inj.apply_symm_apply ⟨q.1, (hφ_mem q.1).mp q.2⟩)) }
  exact (eS.tsum_eq fun q : S ↦ poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q.1 z y v₀).symm

private lemma poincareSeries_locallyUniform_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {g : D.QuatAdelic} {δ₀ : D.plusGroup τ₀} (_ : c.out⁻¹ * D.diagEmb δ₀.1 * g ∈ K)
    (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1))
    {u₀ : ℂ} (hu₀ : 0 < u₀.im) :
    ∃ (ub : GammaBar D τ₀ K c.out → ℝ), Summable ub ∧
      ∀ (p : GammaBar D τ₀ K c.out) (u : ℂ), u ∈ Metric.ball u₀ (u₀.im / 4) →
        ‖poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ
          (gammaBarCosetLift D τ₀ K c.out δ₀ p) z (UpperHalfPlane.ofComplex u) v₀ j‖ ≤ ub p := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let esym := e.symm.toContinuousLinearMap
  let r : ℝ := u₀.im / 4
  have hr_pos : 0 < r := by positivity
  let K₀_c : Set ℂ := Metric.closedBall u₀ (2 * r)
  have hK₀_sub : K₀_c ⊆ {u : ℂ | 0 < u.im} := fun u hu ↦ by
    have him : |u.im - u₀.im| ≤ dist u u₀ :=
      (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
    change 0 < u.im
    have : 2 * r = u₀.im / 2 := by dsimp [r]; ring
    linarith [neg_abs_le (u.im - u₀.im), Metric.mem_closedBall.mp hu]
  let K₀ : Set UpperHalfPlane := UpperHalfPlane.coe ⁻¹' K₀_c
  have hK₀_cpt : IsCompact K₀ := by
    have himg : UpperHalfPlane.coe '' K₀ = K₀_c := by
      ext u; simp only [Set.mem_image, Set.mem_preimage, K₀]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hu; exact ⟨⟨u, hK₀_sub hu⟩, hu, rfl⟩
    exact UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (himg ▸ isCompact_closedBall _ _)
  let M₀ := D.toGL2Real τ₀ hsplit δ₀.1
  let K₁ : Set UpperHalfPlane := (M₀ • ·) '' K₀
  have hK₁_cpt : IsCompact K₁ := hK₀_cpt.image (continuous_const_smul M₀)
  have hsum_K₁ := summable_compact_bergman_barSmul D τ₀ hF hindef hsplit 𝒪 hKo hK c.out hk₀ z hK₁_cpt
  let P_δ₀ : ℝ := (realEmb τ₀ (D.nrd δ₀.1.val)) ^ (2 - c_w) *
    ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd δ₀.1.val)) ^ (2 - c_w)
  let C_im : ℝ := (u₀.im + 2 * r) ^ 2 * r ^ (-((w.k τ₀ : ℝ) / 2))
  let C_tot : ℝ := (Real.pi * r ^ 2)⁻¹ * (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im)
  refine ⟨fun p ↦ C_tot * ∫ y in K₁, ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K c.out p y) z‖ *
    (barSmul D τ₀ hsplit K c.out p y).im ^ ((w.k τ₀ : ℝ) / 2), hsum_K₁.mul_left C_tot, fun p u hu ↦ ?_⟩
  induction p using QuotientGroup.induction_on with | _ η =>
  have hu_pos : 0 < u.im := by
    have him : |u.im - u₀.im| ≤ dist u u₀ :=
      (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
    linarith [neg_abs_le (u.im - u₀.im), Metric.mem_ball.mp hu]
  let uH : UpperHalfPlane := ⟨u, hu_pos⟩
  have hru : r < uH.im := by
    have him : |u.im - u₀.im| ≤ dist u u₀ :=
      (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
    change r < u.im; dsimp [r] at *; linarith [neg_abs_le (u.im - u₀.im), Metric.mem_ball.mp hu]
  have hmv := holomorphic_uhp_ball_norm_mean_value
    (poincareTermBar_differentiableOn D τ₀ hsplit hw_ge hw_par K hZ ((η.1 * δ₀ : D.plusGroup τ₀) : PlusBar D τ₀ K) z v₀ j)
    uH hr_pos hru
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hu_pos]
  let B_u : Set UpperHalfPlane := {y : UpperHalfPlane | dist (y : ℂ) u < r}
  have hBu_sub : B_u ⊆ K₀ := fun y hy ↦ by
    change dist (y : ℂ) u₀ ≤ 2 * r
    calc dist (y : ℂ) u₀ ≤ dist (y : ℂ) u + dist u u₀ := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (le_of_lt hy) (le_of_lt hu)
      _ = 2 * r := by ring
  let G : UpperHalfPlane → ℝ := fun y ↦
    ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out) (M₀ • y)) z‖ *
      (barSmul D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out) (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2)
  have hpt (y : UpperHalfPlane) (hy : y ∈ K₀) :
      ‖poincareSlashRep D τ₀ hsplit w (η.1 * δ₀) z y v₀ j‖ * y.im ^ 2 ≤
        (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im) * G y := by
    let v := poincareSlashRep D τ₀ hsplit w (η.1 * δ₀) z y v₀
    have hj : ‖v j‖ ≤ ‖esym‖ * ‖e v‖ :=
      (norm_le_pi_norm v j).trans (by
        have hle := esym.le_opNorm (e v)
        simpa [esym, e.symm_apply_apply] using hle)
    have hnorm := norm_indefWeightUnitaryEquiv_poincareSlashRep D τ₀ hindef hsplit hw_ge hw_par hK c δ₀ η z y v₀
    have hy_lo : r ≤ y.im := by
      have him : |y.im - u₀.im| ≤ dist (y : ℂ) u₀ := by
        simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
          (Complex.abs_im_le_norm ((y : ℂ) - u₀)).trans_eq (dist_eq_norm _ _).symm
      have : 2 * r = u₀.im / 2 := by dsimp [r]; ring
      change r ≤ y.im; linarith [neg_abs_le (y.im - u₀.im), show dist (y : ℂ) u₀ ≤ 2 * r from hy]
    have hy_hi : y.im ≤ u₀.im + 2 * r := by
      have him : |y.im - u₀.im| ≤ dist (y : ℂ) u₀ := by
        simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
          (Complex.abs_im_le_norm ((y : ℂ) - u₀)).trans_eq (dist_eq_norm _ _).symm
      linarith [le_abs_self (y.im - u₀.im), show dist (y : ℂ) u₀ ≤ 2 * r from hy]
    have hy_im_bd : y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ 2 ≤ C_im := by
      rw [show C_im = r ^ (-((w.k τ₀ : ℝ) / 2)) * (u₀.im + 2 * r) ^ 2 from mul_comm _ _]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr_pos hy_lo (neg_nonpos.mpr (by positivity)))
        (pow_le_pow_left₀ y.im_pos.le hy_hi 2) (sq_nonneg _) (Real.rpow_nonneg hr_pos.le _)
    calc ‖v j‖ * y.im ^ 2 ≤ (‖esym‖ * ‖e v‖) * y.im ^ 2 := mul_le_mul_of_nonneg_right hj (sq_nonneg _)
      _ = ‖esym‖ * (Real.sqrt P_δ₀ * ‖e v₀‖ * (y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ 2) *
            (‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)) z‖ *
              (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2))) := by
          dsimp [v]; rw [hnorm]; ring
      _ ≤ (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im) * G y := by
          dsimp [G]
          calc ‖esym‖ * (Real.sqrt P_δ₀ * ‖e v₀‖ * (y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ 2) *
                (‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)) z‖ *
                  (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2)))
              = (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖) * (y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ 2) *
                  (‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)) z‖ *
                    (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2)) := by ring
            _ ≤ (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖) * C_im *
                  (‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)) z‖ *
                    (D.toGL2Real τ₀ hsplit η.1.1 • (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hy_im_bd (by positivity)) (by positivity)
            _ = _ := by ring
  have hint_G : IntegrableOn G K₀ := by
    have hcont : Continuous G := by
      have hc1 : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀) u z :=
        continuous_const.mul (Continuous.pow (continuous_const.div
          (UpperHalfPlane.continuous_coe.sub continuous_const) (fun u ↦ sub_conj_ne_zero u z)) _)
      exact (hc1.norm.mul (UpperHalfPlane.continuous_im.rpow_const fun u ↦ Or.inl u.im_ne_zero)).comp
        ((barSmulHomeo D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out)).continuous.comp
          (continuous_const_smul M₀))
    exact hcont.continuousOn.integrableOn_compact hK₀_cpt
  have hint_L : IntegrableOn (fun y : UpperHalfPlane ↦
        ‖poincareSlashRep D τ₀ hsplit w (η.1 * δ₀) z (UpperHalfPlane.ofComplex (y : ℂ)) v₀ j‖ * y.im ^ 2)
      B_u := by
    let Mδ := D.toGL2Real τ₀ hsplit (η.1 * δ₀).1
    have hc1 : Continuous fun y : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀) (Mδ • y) z :=
      (continuous_const.mul (Continuous.pow (continuous_const.div
        (UpperHalfPlane.continuous_coe.sub continuous_const) (fun u ↦ sub_conj_ne_zero u z)) _)).comp
        (continuous_const_smul Mδ)
    have hc2 : Continuous fun y : UpperHalfPlane ↦ (UpperHalfPlane.denom Mδ y) ^ (-(w.k τ₀ : ℤ)) := by
      simp_rw [zpow_neg, zpow_natCast]
      exact (((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).pow _).inv₀
        fun y ↦ pow_ne_zero _ (UpperHalfPlane.denom_ne_zero Mδ y)
    have hcont : Continuous fun y : UpperHalfPlane ↦
        ‖poincareSlashRep D τ₀ hsplit w (η.1 * δ₀) z y v₀ j‖ * y.im ^ 2 := by
      simp only [poincareSlashRep, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, Pi.smul_apply, smul_eq_mul]
      exact (((hc1.mul continuous_const).mul hc2).mul continuous_const).norm.mul
        (UpperHalfPlane.continuous_im.pow 2)
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos] using
      (hcont.continuousOn.integrableOn_compact hK₀_cpt).mono_set hBu_sub
  have hK₀_eq_K₁ : ∫ y in K₀, G y =
      ∫ y in K₁, ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out) y) z‖ *
        (barSmul D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out) y).im ^ ((w.k τ₀ : ℝ) / 2) := by
    let he := (Homeomorph.smul M₀ : UpperHalfPlane ≃ₜ UpperHalfPlane).toMeasurableEquiv.measurableEmbedding
    have hpre : (M₀ • ·) ⁻¹' K₁ = K₀ := (Homeomorph.smul M₀).injective.preimage_image K₀
    have hmp := (MeasureTheory.measurePreserving_smul M₀ (volume : Measure UpperHalfPlane)).setIntegral_preimage_emb
      he (fun y ↦ ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out) y) z‖ *
        (barSmul D τ₀ hsplit K c.out (η : GammaBar D τ₀ K c.out) y).im ^ ((w.k τ₀ : ℝ) / 2)) K₁
    simpa [hpre, G] using hmp
  have hhof (y : UpperHalfPlane) : UpperHalfPlane.ofComplex (y : ℂ) = y := UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos
  simp_rw [hhof] at hmv hint_L
  calc ‖poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ _ z uH v₀ j‖
      ≤ (Real.pi * r ^ 2)⁻¹ * ∫ y in B_u,
          ‖poincareSlashRep D τ₀ hsplit w (η.1 * δ₀) z y v₀ j‖ * y.im ^ 2 := hmv
    _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ y in B_u, (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im) * G y := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict hint_L
            ((hint_G.mono_set hBu_sub).const_mul _) ((ae_restrict_mem (isOpen_lt (continuous_dist.comp
              (UpperHalfPlane.continuous_coe.prodMk continuous_const)) continuous_const).measurableSet).mono
              fun y hy ↦ hpt y (hBu_sub hy))) (by positivity)
    _ = C_tot * ∫ y in B_u, G y := by rw [integral_const_mul]; dsimp [C_tot]; ring
    _ ≤ C_tot * ∫ y in K₀, G y :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_G
            (ae_of_all _ fun _ ↦ by positivity) (ae_of_all _ fun _ h ↦ hBu_sub h)) (by positivity)
    _ = _ := by rw [hK₀_eq_K₁]

lemma poincareSeries_summable_gammaBar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {g : D.QuatAdelic} {δ₀ : D.plusGroup τ₀} (hδ₀ : c.out⁻¹ * D.diagEmb δ₀.1 * g ∈ K) :
    Summable fun p : GammaBar D τ₀ K c.out ↦
      poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ
        (gammaBarCosetLift D τ₀ K c.out δ₀ p) z y v₀ := by
  refine Pi.summable.mpr fun j ↦ ?_
  obtain ⟨ub, hub_sum, hub_le⟩ := poincareSeries_locallyUniform_bound D τ₀ hF hindef hsplit hk₀
    hw_ge hw_par 𝒪 hKo hK hZ c z v₀ hδ₀ j y.im_pos
  exact hub_sum.of_norm_bounded fun p ↦ by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos] using
      hub_le p (y : ℂ) (Metric.mem_ball_self (div_pos y.im_pos (by norm_num)))

open Classical in
lemma poincareSeries_summable (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (g : D.QuatAdelic) :
    Summable fun q : PlusBar D τ₀ K ↦
      if c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K then
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀
      else 0 := by
  by_cases hwit : ∃ δ₀ : D.plusGroup τ₀, c.out⁻¹ * D.diagEmb δ₀.1 * g ∈ K
  · rcases hwit with ⟨δ₀, hδ₀⟩
    let S : Set (PlusBar D τ₀ K) := {q | c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K}
    obtain ⟨hφ_inj, hφ_mem⟩ := plusBar_coset_equiv_gammaBar D τ₀ K hδ₀
    let φ := gammaBarCosetLift D τ₀ K c.out δ₀
    let e_inj := Equiv.ofInjective φ hφ_inj
    let eS : GammaBar D τ₀ K c.out ≃ S :=
      { toFun := fun p ↦ ⟨φ p, (hφ_mem (φ p)).mpr ⟨p, rfl⟩⟩
        invFun := fun q ↦ e_inj.symm ⟨q.1, (hφ_mem q.1).mp q.2⟩
        left_inv := fun p ↦ e_inj.left_inv p
        right_inv := fun q ↦ Subtype.ext (show φ (e_inj.symm ⟨q.1, (hφ_mem q.1).mp q.2⟩) = q.1 from
          congrArg Subtype.val (e_inj.apply_symm_apply ⟨q.1, (hφ_mem q.1).mp q.2⟩)) }
    have hsub : Summable fun q : S ↦
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q.1 z y v₀ :=
      (eS.summable_iff (f := fun q : S ↦
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q.1 z y v₀)).mp
        (poincareSeries_summable_gammaBar D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z y v₀ hδ₀)
    have hind : Summable (S.indicator fun q : PlusBar D τ₀ K ↦
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀) :=
      (summable_subtype_iff_indicator).mp hsub
    exact hind.congr fun q ↦ by simp [Set.indicator, S]
  · refine summable_zero.congr fun q ↦ ?_
    simp [show ¬ (c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K) from fun h ↦ hwit ⟨q.out, h⟩]

theorem poincareSeries_holomorphic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (g : D.QuatAdelic)
    (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    DifferentiableOn ℂ (fun u : ℂ ↦
      poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ (UpperHalfPlane.ofComplex u) g j)
      {u : ℂ | 0 < u.im} := by
  by_cases hwit : ∃ δ₀ : D.plusGroup τ₀, c.out⁻¹ * D.diagEmb δ₀.1 * g ∈ K
  · rcases hwit with ⟨δ₀, hδ₀⟩
    intro u₀ hu₀
    have hu₀_im : 0 < u₀.im := hu₀
    let U : Set ℂ := Metric.ball u₀ (u₀.im / 4)
    have hU_sub : U ⊆ {u : ℂ | 0 < u.im} := fun u hu ↦ by
      have him : |u.im - u₀.im| ≤ dist u u₀ :=
        (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
      change 0 < u.im; linarith [neg_abs_le (u.im - u₀.im), Metric.mem_ball.mp hu]
    obtain ⟨ub, hub_sum, hub_bd⟩ := poincareSeries_locallyUniform_bound D τ₀ hF hindef hsplit hk₀
      hw_ge hw_par 𝒪 hKo hK hZ c z v₀ hδ₀ j hu₀_im
    have htsum_diff : DifferentiableOn ℂ (fun u : ℂ ↦ ∑' p : GammaBar D τ₀ K c.out,
        poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ
          (gammaBarCosetLift D τ₀ K c.out δ₀ p) z (UpperHalfPlane.ofComplex u) v₀ j) U :=
      Complex.differentiableOn_tsum_of_summable_norm hub_sum
        (fun p ↦ (poincareTermBar_differentiableOn D τ₀ hsplit hw_ge hw_par K hZ _ z v₀ j).mono hU_sub)
        Metric.isOpen_ball hub_bd
    have hcongr : Set.EqOn
        (fun u : ℂ ↦ poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ (UpperHalfPlane.ofComplex u) g j)
        (fun u : ℂ ↦ ∑' p : GammaBar D τ₀ K c.out,
          poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ
            (gammaBarCosetLift D τ₀ K c.out δ₀ p) z (UpperHalfPlane.ofComplex u) v₀ j)
        U := fun u _ ↦ by
      have heq := poincareSeries_eq_tsum_gammaBar D τ₀ hsplit hw_ge hw_par K hZ c z
        (UpperHalfPlane.ofComplex u) v₀ hδ₀
      have hsum_u := poincareSeries_summable_gammaBar D τ₀ hF hindef hsplit hk₀
        hw_ge hw_par 𝒪 hKo hK hZ c z (UpperHalfPlane.ofComplex u) v₀ hδ₀
      exact (congrFun heq j).trans ((Pi.hasSum.mp hsum_u.hasSum j).tsum_eq.symm)
    have hdiff_at : DifferentiableAt ℂ
        (fun u : ℂ ↦ poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ (UpperHalfPlane.ofComplex u) g j)
        u₀ :=
      (htsum_diff.congr hcongr).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (div_pos hu₀_im (by norm_num))))
    exact hdiff_at.differentiableWithinAt
  · refine (differentiableOn_const (0 : ℂ)).congr fun u _ ↦ ?_
    have h0 : poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ (UpperHalfPlane.ofComplex u) g = 0 := by
      rw [poincareSeries]
      refine (tsum_congr fun q ↦ ?_).trans tsum_zero
      simp [show ¬ (c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K) from fun h ↦ hwit ⟨q.out, h⟩]
    simp [h0]

end PoincareMem

end Lib.HilbertGalois.Carayol
