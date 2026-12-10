module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP01
import Lib.HilbertGalois.Quaternion.BergmanKernel1D
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP02
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP03
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma sum_bergmanFactor1D_pGamma_bound_uniform (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) {k : ℕ} (hk : 3 ≤ k)
    {C : Set UpperHalfPlane} (hC_cpt : IsCompact C) (hC_ne : C.Nonempty) :
    let _ := indefProjGammaAction' D τ₀ hsplit K q.out
    ∃ M_C : ℝ, 0 < M_C ∧ ∀ z ∈ C, ∀ w₀ : UpperHalfPlane,
      Summable (fun δ : indefProjGamma' D τ₀ K q.out ↦
        ‖bergmanFactor1D k w₀ (δ • z)‖ * w₀.im ^ ((k : ℝ) / 2) * (δ • z).im ^ ((k : ℝ) / 2)) ∧
      (∑' δ : indefProjGamma' D τ₀ K q.out,
        ‖bergmanFactor1D k w₀ (δ • z)‖ * w₀.im ^ ((k : ℝ) / 2) * (δ • z).im ^ ((k : ℝ) / 2)) ≤ M_C := by
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := bergmanFactor1D_norm_le_of_hypDistSq1D k one_pos
  obtain ⟨V, hV_pos, hV_eq⟩ := hypBall1D_volume_const'
  obtain ⟨z_min, hz_min_in, hz_min⟩ := hC_cpt.exists_isMinOn hC_ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := hC_cpt.exists_isMaxOn hC_ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z_re, _, hz_re⟩ := hC_cpt.exists_isMaxOn hC_ne (continuous_abs.comp UpperHalfPlane.continuous_re).continuousOn
  let y_min := z_min.im; let y_max := z_max.im; let A_C := |z_re.re|
  let K' : Set UpperHalfPlane :=
    {x : UpperHalfPlane | y_min / 6 ≤ x.im ∧ x.im ≤ 6 * y_max ∧ |x.re| ≤ A_C + 5 * y_max}
  have hK'_cpt : IsCompact K' := isCompact_box1D' (by have := z_min.im_pos; positivity)
  have hball_sub {y₀ x : UpperHalfPlane} (hy₀ : y₀ ∈ C) (hx : hypDistSq1D y₀ x < 1) : x ∈ K' := by
    have hny : ‖(x : ℂ) - (y₀ : ℂ)‖ ^ 2 < 4 * y₀.im * x.im := by
      rw [hypDistSq1D, norm_sub_rev] at hx
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * y₀.im * x.im)).mp hx]
    have hxy_sq : (x.re - y₀.re) ^ 2 + (x.im - y₀.im) ^ 2 < 4 * y₀.im * x.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hny; simpa [← sq] using hny
    have hlo : y_min ≤ y₀.im := hz_min hy₀
    have hhi : y₀.im ≤ y_max := hz_max hy₀
    have hre : |y₀.re| ≤ A_C := hz_re hy₀
    refine ⟨?_, ?_, ?_⟩
    · have : y₀.im ^ 2 < 6 * y₀.im * x.im := by nlinarith [sq_nonneg (x.re - y₀.re), sq_nonneg x.im]
      have : y₀.im < 6 * x.im := by nlinarith [y₀.im_pos]
      linarith
    · have : x.im ^ 2 < 6 * y₀.im * x.im := by nlinarith [sq_nonneg (x.re - y₀.re), sq_nonneg y₀.im]
      have : x.im < 6 * y₀.im := by nlinarith [x.im_pos]
      linarith
    · have : (x.re - y₀.re) ^ 2 < 24 * y₀.im ^ 2 := by nlinarith [sq_nonneg (x.im - y₀.im), y₀.im_pos]
      have hdiff' : |x.re - y₀.re| ≤ 5 * y₀.im := by rw [abs_le]; constructor <;> nlinarith [y₀.im_pos]
      calc |x.re| = |(x.re - y₀.re) + y₀.re| := by ring_nf
        _ ≤ |x.re - y₀.re| + |y₀.re| := abs_add_le _ _
        _ ≤ 5 * y₀.im + A_C := add_le_add hdiff' hre
        _ ≤ A_C + 5 * y_max := by linarith
  have hS_fin := finite_indefProjGamma_inter_compact' D τ₀ hsplit hcurve hg K hopen hcpt q hK'_cpt hK'_cpt
  let N : ℕ := hS_fin.toFinset.card
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
  let M_C : ℝ := (C₁ * (N : ℝ) / V) * ((8 * Real.pi) / ((k : ℝ) - 2)) + 1
  refine ⟨M_C, by positivity, fun y₀ hy₀ w₀ ↦ ?_⟩
  let g_w : UpperHalfPlane → ℝ := fun x' ↦ ‖bergmanFactor1D k w₀ x'‖ * x'.im ^ ((k : ℝ) / 2)
  have hg_w_int : Integrable g_w volume := integrable_bergmanFactor1D_norm k hk w₀
  have hball_eq (δ : indefProjGamma' D τ₀ K q.out) (x' : UpperHalfPlane) :
      hypDistSq1D (δ • y₀) x' < 1 ↔ hypDistSq1D y₀ (δ⁻¹ • x') < 1 := by
    rw [indefProjGamma_smul_out' D τ₀ hsplit K q.out δ y₀,
      indefProjGamma_smul_out' D τ₀ hsplit K q.out δ⁻¹ x']
    have hinv_act : (D.toGL2Real τ₀ hsplit δ⁻¹.out.1.1) • x' =
        (D.toGL2Real τ₀ hsplit δ.out.1.1)⁻¹ • x' := by
      have h1 : (D.toGL2Real τ₀ hsplit δ.out.1.1) • ((D.toGL2Real τ₀ hsplit δ⁻¹.out.1.1) • x') = x' := by
        rw [← indefProjGamma_smul_out' D τ₀ hsplit K q.out δ,
          ← indefProjGamma_smul_out' D τ₀ hsplit K q.out δ⁻¹, smul_inv_smul]
      conv_rhs => rw [← h1]
      rw [inv_smul_smul]
    rw [hinv_act, ← hypDistSq1D_smul (by rw [toGL2Real_det_eq D τ₀ hsplit]; exact δ.out.1.2) y₀
      ((D.toGL2Real τ₀ hsplit δ.out.1.1)⁻¹ • x'), smul_inv_smul]
  have hB_meas (u : UpperHalfPlane) : MeasurableSet {x : UpperHalfPlane | hypDistSq1D u x < 1} :=
    measurableSet_lt (((continuous_const.sub UpperHalfPlane.continuous_coe).norm.pow 2).div
      (continuous_const.mul UpperHalfPlane.continuous_im) fun x ↦
        mul_ne_zero (mul_ne_zero (by norm_num) u.im_ne_zero) x.im_ne_zero).measurable measurable_const
  have hbound_fin (s : Finset (indefProjGamma' D τ₀ K q.out)) :
      ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * w₀.im ^ ((k : ℝ) / 2) * (δ • y₀).im ^ ((k : ℝ) / 2) ≤
        M_C := by
    have hoverlap (x' : UpperHalfPlane) :
        (s.filter fun δ : indefProjGamma' D τ₀ K q.out ↦ hypDistSq1D (δ • y₀) x' < 1).card ≤ N := by
      by_cases hne : (s.filter fun δ : indefProjGamma' D τ₀ K q.out ↦ hypDistSq1D (δ • y₀) x' < 1).Nonempty
      · obtain ⟨δ₀, hδ₀⟩ := hne
        have hδ₀_in : δ₀⁻¹ • x' ∈ K' := hball_sub hy₀ ((hball_eq δ₀ x').mp (Finset.mem_filter.mp hδ₀).2)
        refine (Finset.card_le_card_of_injOn (fun δ ↦ δ⁻¹ * δ₀) (fun δ hδ ↦ ?_)
          fun _ _ _ _ h ↦ inv_injective (mul_right_cancel h)).trans (le_refl N)
        have hδ_in : δ⁻¹ • x' ∈ K' := hball_sub hy₀ ((hball_eq δ x').mp (Finset.mem_filter.mp hδ).2)
        exact hS_fin.mem_toFinset.mpr ⟨δ₀⁻¹ • x', hδ₀_in, by rw [mul_smul, smul_inv_smul]; exact hδ_in⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hsum_step : V * ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) ≤
        C₁ * (N : ℝ) * ∫ x', g_w x' ∂volume := by
      rw [Finset.mul_sum]
      calc ∑ δ ∈ s, V * (‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2))
          ≤ ∑ δ ∈ s, C₁ * ∫ x', {x : UpperHalfPlane | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' ∂volume :=
            Finset.sum_le_sum fun δ _ ↦ by
              calc V * (‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2))
                  = ∫ _ in {x | hypDistSq1D (δ • y₀) x < 1},
                      ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) ∂volume := by
                    rw [setIntegral_const, Measure.real_def, hV_eq (δ • y₀),
                      ENNReal.toReal_ofReal hV_pos.le, smul_eq_mul]
                _ ≤ ∫ x' in {x | hypDistSq1D (δ • y₀) x < 1}, C₁ * g_w x' ∂volume :=
                    setIntegral_mono_on (integrableOn_const (hs := by rw [hV_eq]; exact ENNReal.ofReal_ne_top))
                      (hg_w_int.const_mul C₁).integrableOn (hB_meas (δ • y₀)) fun x' hx' ↦ by
                        simpa [g_w, mul_assoc] using hC₁ w₀ (δ • y₀) x' hx'
                _ = C₁ * ∫ x', {x | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' ∂volume := by
                    rw [integral_const_mul, integral_indicator (hB_meas (δ • y₀))]
        _ = C₁ * ∫ x', ∑ δ ∈ s, {x | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' ∂volume := by
            rw [← Finset.mul_sum, ← integral_finsetSum _ fun δ _ ↦ hg_w_int.indicator (hB_meas (δ • y₀))]
        _ ≤ C₁ * ∫ x', (N : ℝ) * g_w x' ∂volume :=
            mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun δ _ ↦ hg_w_int.indicator (hB_meas (δ • y₀)))
              (hg_w_int.const_mul (N : ℝ)) fun x' ↦ by
              have hind : ∑ δ ∈ s, {x | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' =
                  ∑ δ ∈ s, (if hypDistSq1D (δ • y₀) x' < 1 then (1 : ℝ) else 0) * g_w x' :=
                Finset.sum_congr rfl fun δ _ ↦ by
                  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
                  split_ifs <;> simp
              rw [hind, ← Finset.sum_mul, Finset.sum_boole]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hoverlap x'))
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))) hC₁_pos.le
        _ = C₁ * (N : ℝ) * ∫ x', g_w x' ∂volume := by rw [integral_const_mul]; ring
    have hstep2 : ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) ≤
        (C₁ * (N : ℝ) / V) * ∫ x', g_w x' ∂volume := by
      calc ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2)
          = (V * ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2)) / V := by
            field_simp [hV_pos.ne']
        _ ≤ (C₁ * (N : ℝ) * ∫ x', g_w x' ∂volume) / V := div_le_div_of_nonneg_right hsum_step hV_pos.le
        _ = (C₁ * (N : ℝ) / V) * ∫ x', g_w x' ∂volume := by ring
    have hrew : ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * w₀.im ^ ((k : ℝ) / 2) * (δ • y₀).im ^ ((k : ℝ) / 2) =
        w₀.im ^ ((k : ℝ) / 2) * ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ _ ↦ by ring
    rw [hrew]
    calc w₀.im ^ ((k : ℝ) / 2) * ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2)
        ≤ w₀.im ^ ((k : ℝ) / 2) * ((C₁ * (N : ℝ) / V) * ∫ x', g_w x' ∂volume) :=
          mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg w₀.im_pos.le _)
      _ = (C₁ * (N : ℝ) / V) * (w₀.im ^ ((k : ℝ) / 2) * ∫ x', g_w x' ∂volume) := by ring
      _ = (C₁ * (N : ℝ) / V) * ((8 * Real.pi) / ((k : ℝ) - 2)) := by
          rw [integral_bergmanFactor1D_norm k hk w₀]
      _ ≤ M_C := by dsimp [M_C]; linarith
  have hsumm : Summable fun δ : indefProjGamma' D τ₀ K q.out ↦
      ‖bergmanFactor1D k w₀ (δ • y₀)‖ * w₀.im ^ ((k : ℝ) / 2) * (δ • y₀).im ^ ((k : ℝ) / 2) :=
    summable_of_sum_le (fun _ ↦ by positivity) hbound_fin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound_fin⟩

@[instance_reducible]
def indefProjGammaConjAction (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    MulAction (indefProjGamma' D τ₀ K q) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) where
  smul δ γ := Quotient.liftOn' δ (fun d ↦ Quotient.liftOn' γ
      (fun x ↦ QuotientGroup.mk (d.1 * x * d.1⁻¹)) fun x₁ x₂ h ↦ QuotientGroup.eq.mpr (by
        have hx : x₁⁻¹ * x₂ ∈ D.indefCenterUnitsIn τ₀ K := QuotientGroup.leftRel_apply.mp h
        have hconj : (d.1 * x₁ * d.1⁻¹)⁻¹ * (d.1 * x₂ * d.1⁻¹) = d.1 * (x₁⁻¹ * x₂) * d.1⁻¹ := by group
        rw [hconj]; exact (D.instNormal_indefCenterUnitsIn τ₀ K).conj_mem _ hx d.1))
    fun d₁ d₂ h ↦ by
      induction γ using QuotientGroup.induction_on with | _ x =>
      have hd : (d₁⁻¹ * d₂).1 ∈ D.indefCenterUnitsIn τ₀ K :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
      obtain ⟨a, ha⟩ := hd.1
      have hd₂ : d₂.1.1 = d₁.1.1 * D.centerUnitsHom a := by
        have h1 : (d₁⁻¹ * d₂).1.1 = D.centerUnitsHom a := ha.symm
        rw [← h1]
        change d₂.1.1 = d₁.1.1 * (d₁.1⁻¹ * d₂.1).1
        simp
      apply congrArg QuotientGroup.mk (Subtype.ext ?_)
      change d₁.1.1 * x.1 * d₁.1.1⁻¹ = d₂.1.1 * x.1 * d₂.1.1⁻¹
      have hcomm : x.1 * D.centerUnitsHom a = D.centerUnitsHom a * x.1 := by
        apply Units.ext; change x.1.val * algebraMap F D.Carrier a.val = algebraMap F D.Carrier a.val * x.1.val
        exact (Algebra.commutes a.val x.1.val).symm
      rw [hd₂, mul_inv_rev]
      calc d₁.1.1 * x.1 * d₁.1.1⁻¹
          = d₁.1.1 * (x.1 * D.centerUnitsHom a * (D.centerUnitsHom a)⁻¹) * d₁.1.1⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = d₁.1.1 * D.centerUnitsHom a * x.1 * ((D.centerUnitsHom a)⁻¹ * d₁.1.1⁻¹) := by
            rw [hcomm]; group
  one_smul γ := QuotientGroup.induction_on γ fun x ↦ by
    change QuotientGroup.mk ((1 : D.plusGroup τ₀) * x * 1⁻¹) = QuotientGroup.mk x; simp
  mul_smul δ₁ δ₂ γ := QuotientGroup.induction_on δ₁ fun d₁ ↦
    QuotientGroup.induction_on δ₂ fun d₂ ↦ QuotientGroup.induction_on γ fun x ↦ by
      change QuotientGroup.mk ((d₁.1 * d₂.1) * x * (d₁.1 * d₂.1)⁻¹) =
        QuotientGroup.mk (d₁.1 * (d₂.1 * x * d₂.1⁻¹) * d₁.1⁻¹)
      congr 1; group

lemma indefBergmanDiagTerm_pGamma_smul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q : D.QuatAdelic) (δ : indefProjGamma' D τ₀ K q)
    (γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) (z : UpperHalfPlane) :
    let _ := indefProjGammaAction' D τ₀ hsplit K q
    let _ := indefProjGammaConjAction D τ₀ K q
    indefBergmanDiagTerm D τ₀ hsplit w φ q (δ • γ).out (δ • z) =
      indefBergmanDiagTerm D τ₀ hsplit w φ q γ.out z := by
  let _ := indefProjGammaAction' D τ₀ hsplit K q
  let _ := indefProjGammaConjAction D τ₀ K q
  dsimp only
  have hmk_smul : δ • γ = QuotientGroup.mk (δ.out.1 * γ.out * δ.out.1⁻¹) := by
    conv_lhs => arg 1; rw [← QuotientGroup.out_eq' δ]
    conv_lhs => arg 2; rw [← QuotientGroup.out_eq' γ]
    rfl
  rw [hmk_smul]
  obtain ⟨z_c, hz_c⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K)
    (δ.out.1 * γ.out * δ.out.1⁻¹)
  rw [hz_c, indefBergmanDiagTerm_mul_center D τ₀ hsplit w K hZ hφ q _ z_c (δ • z),
    indefProjGamma_smul_out' D τ₀ hsplit K q δ z,
    indefBergmanDiagTerm_conj_smul D τ₀ hsplit w K hφ q δ.out.2 γ.out z]

def indefProjGammaCosetFun (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic)
    (p : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q) × indefProjGamma' D τ₀ K q) :
    D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K :=
  Quotient.liftOn' p.2 (fun d ↦ QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K) (p.1.out * d.1))
    fun d₁ d₂ h ↦ by
      have hmem : ((d₁⁻¹ * d₂).1 : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
      apply QuotientGroup.eq.mpr
      have heq : (p.1.out * d₁.1)⁻¹ * (p.1.out * d₂.1) = (d₁⁻¹ * d₂).1 := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rfl
      rwa [heq]

def indefProjGammaCosetEquiv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q) × indefProjGamma' D τ₀ K q ≃
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) where
  toFun := indefProjGammaCosetFun D τ₀ K q
  invFun g :=
    let c := QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) g.out
    let d : D.indefCosetStab τ₀ K q :=
      ⟨c.out⁻¹ * g.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩
    (c, QuotientGroup.mk d)
  left_inv p := by
    rcases p with ⟨c, δ⟩
    induction δ using QuotientGroup.induction_on with | _ d =>
    let γ₀ : D.plusGroup τ₀ := c.out * d.1
    let g : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K := QuotientGroup.mk γ₀
    have hg_eq : indefProjGammaCosetFun D τ₀ K q (c, QuotientGroup.mk d) = g := rfl
    rw [hg_eq]
    have h1 : g.out⁻¹ * γ₀ ∈ D.indefCenterUnitsIn τ₀ K :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' g)
    have hz_stab : ∀ z ∈ D.indefCenterUnitsIn τ₀ K, z ∈ D.indefCosetStab τ₀ K q := fun z hz ↦ by
      obtain ⟨a, ha⟩ := hz.1
      refine ⟨D.diagEmb z.1, hz.2, Units.ext ?_⟩
      change (q * D.diagEmb ((D.plusGroup τ₀).subtype z) * q⁻¹ : D.QuatAdelic).val =
        (D.diagEmb z.1 : D.QuatAdelic).val
      rw [← ha, diagEmb_centerUnitsHom_comm, mul_assoc, mul_inv_cancel, mul_one, ha]; rfl
    have hc_out : QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) g.out = c := by
      have h2 : γ₀⁻¹ * g.out ∈ D.indefCosetStab τ₀ K q := by
        have h3 := (D.indefCenterUnitsIn τ₀ K).inv_mem h1
        have h4 : (g.out⁻¹ * γ₀)⁻¹ = γ₀⁻¹ * g.out := by group
        rw [h4] at h3
        exact hz_stab _ h3
      have hc' : QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) g.out =
          QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) γ₀ := (QuotientGroup.eq.mpr h2).symm
      rw [hc', ← QuotientGroup.out_eq' c]
      apply QuotientGroup.eq.mpr
      show (c.out * d.1)⁻¹ * c.out ∈ D.indefCosetStab τ₀ K q
      have hinv_eq : (c.out * d.1)⁻¹ * c.out = d.1⁻¹ := by group
      rw [hinv_eq]
      exact (D.indefCosetStab τ₀ K q).inv_mem d.2
    ext
    · exact hc_out
    · apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      change (((QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) g.out).out⁻¹ * g.out)⁻¹ * d.1) ∈
        D.indefCenterUnitsIn τ₀ K
      rw [hc_out]
      have hinv : (c.out⁻¹ * g.out)⁻¹ * d.1 = g.out⁻¹ * (c.out * d.1) := by group
      rw [hinv]
      exact h1
  right_inv g := by
    dsimp only [indefProjGammaCosetFun]
    change QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K)
      ((QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) g.out).out *
        ((QuotientGroup.mk (s := D.indefCosetStab τ₀ K q) g.out).out⁻¹ * g.out)) = g
    rw [mul_inv_cancel_left, QuotientGroup.out_eq']

end Lib.HilbertGalois.ITF
