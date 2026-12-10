module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP08
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP07
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP09
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma gl2_hyperbolic_conj_mat_bound {a b A_bd y_min y_max u_n : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy_min : 0 < y_min) {h g δ : GL (Fin 2) ℝ} (hh_det : 0 < (h.det : ℝ))
    (hδ_det : 0 < (δ.det : ℝ)) (hconj : h * g * h⁻¹ = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb])
    {w : UpperHalfPlane} (hw_eq : δ • (h⁻¹ • uhpUTEquiv (0, u_n)) = w)
    (hw_lo : y_min ≤ w.im) (hw_hi : w.im ≤ y_max) (hw_re : |w.re| ≤ A_bd)
    (r c : Fin 2) :
    |(δ * g * δ⁻¹).1 r c| ≤ 2 * max |a| |b| * ((A_bd ^ 2 + y_max ^ 2 + 1) / y_min) := by
  let a_n : GL (Fin 2) ℝ :=
    TauCeti.diagGL ![Units.mk0 (Real.exp (u_n / 2)) (Real.exp_pos _).ne',
      Units.mk0 (Real.exp (-(u_n / 2))) (Real.exp_pos _).ne']
  have ha_n_det : (a_n.det : ℝ) = 1 := by
    simp [a_n, TauCeti.det_diagGL, Fin.prod_univ_two, ← Real.exp_add]
  have ha_n_smul : a_n • UpperHalfPlane.I = uhpUTEquiv (0, u_n) := by
    have hI : UpperHalfPlane.I = uhpUTEquiv (0, 0) := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · change (0 : ℝ) = 0 * Real.exp 0; rw [zero_mul]
      · change (1 : ℝ) = Real.exp 0; rw [Real.exp_zero]
    rw [hI, diagGL_smul_uhpUTEquiv (Real.exp_pos _).ne' (Real.exp_pos _).ne' (by positivity)]
    congr 1; exact Prod.ext rfl (by rw [zero_add, ← Real.exp_sub, Real.log_exp]; ring)
  let B_n : GL (Fin 2) ℝ := δ * h⁻¹ * a_n
  have hB_det : 0 < (B_n.det : ℝ) := by
    simp [B_n, map_mul, ha_n_det]
    exact mul_pos hδ_det (inv_pos.mpr hh_det)
  have hB_smul : B_n • UpperHalfPlane.I = w := by
    change (δ * h⁻¹ * a_n) • UpperHalfPlane.I = w
    rw [mul_smul, mul_smul, ha_n_smul]; exact hw_eq
  let lam : ℝ := (Real.sqrt (B_n.det : ℝ))⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr (Real.sqrt_pos.mpr hB_det)
  let M_n : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam_pos.ne') * B_n
  have hM_det : (M_n.det : ℝ) = 1 := by
    simp only [M_n, map_mul, Matrix.GeneralLinearGroup.det_scalar, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_mk0, Fintype.card_fin]
    rw [show lam ^ 2 * (B_n.det : ℝ) = ((Real.sqrt (B_n.det : ℝ)) ^ 2)⁻¹ * (B_n.det : ℝ) by
      simp [lam, inv_pow], Real.sq_sqrt hB_det.le, inv_mul_cancel₀ hB_det.ne']
  have hM_smul : M_n • UpperHalfPlane.I = w := by
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam_pos.ne') * B_n) • UpperHalfPlane.I = w
    rw [mul_smul, UpperHalfPlane.glScalar_smul, hB_smul]
  have hM_conj : δ * g * δ⁻¹ = M_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * M_n⁻¹ := by
    have ha_comm : a_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * a_n⁻¹ =
        TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a_n, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hsc_comm : M_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * M_n⁻¹ =
        B_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * B_n⁻¹ := by
      have hsc_c (X : GL (Fin 2) ℝ) :
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam_pos.ne') : GL (Fin 2) ℝ) * X =
            X * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam_pos.ne') := by
        apply Units.ext; ext i' j'
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      have h2 : M_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * M_n⁻¹ =
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam_pos.ne') : GL (Fin 2) ℝ) *
          (B_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * B_n⁻¹) *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam_pos.ne'))⁻¹ := by
        dsimp only [M_n]; rw [mul_inv_rev]; group
      rw [h2, hsc_c, mul_assoc, mul_inv_cancel, mul_one]
    have hB_conj : B_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * B_n⁻¹ =
        (δ * h⁻¹) * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * (δ * h⁻¹)⁻¹ := by
      calc B_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * B_n⁻¹
          = δ * h⁻¹ * (a_n * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * a_n⁻¹) * h * δ⁻¹ := by
            simp only [B_n, mul_inv_rev, inv_inv, mul_assoc]
        _ = (δ * h⁻¹) * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * (δ * h⁻¹)⁻¹ := by
            rw [ha_comm, mul_inv_rev, inv_inv]; group
    rw [hsc_comm, hB_conj, ← hconj]; group
  rw [hM_conj]
  exact gl2_conj_diag_mat_bound ha hb hy_min hM_det hM_smul hw_lo hw_hi hw_re r c

lemma hyperbolic_psi_nontriv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) (γ₀ : D.plusGroup τ₀)
    (data : HypS0Data D τ₀ hsplit K q γ₀) :
    ∃ s : data.S₀, data.ψ s ≠ 0 := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  let Γ_q := indefProjGamma' D τ₀ K q.out
  let G_q := D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K
  let H : Subgroup Γ_q := MulAction.stabilizer Γ_q (QuotientGroup.mk γ₀ : G_q)
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt q.out
  have hC_ne : C.Nonempty := by
    obtain ⟨δ, _, hδC⟩ := hC_cov (data.h⁻¹ • uhpUTEquiv (0, 0))
    exact ⟨_, hδC⟩
  obtain ⟨R_C, hR_C_nn, hdist_C⟩ :
      ∃ R_C : ℝ, 0 ≤ R_C ∧ ∀ z w : UpperHalfPlane, z ∈ C → w ∈ C → hypDistSq1D z w ≤ R_C := by
    have hcont_dist : Continuous (fun p : UpperHalfPlane × UpperHalfPlane ↦ hypDistSq1D p.1 p.2) := by
      unfold hypDistSq1D
      refine ((UpperHalfPlane.continuous_coe.comp continuous_fst).sub
        (UpperHalfPlane.continuous_coe.comp continuous_snd)).norm.pow 2 |>.div
        ((continuous_const.mul (UpperHalfPlane.continuous_im.comp continuous_fst)).mul
          (UpperHalfPlane.continuous_im.comp continuous_snd)) fun p ↦ ?_
      exact mul_ne_zero (mul_ne_zero (by norm_num) p.1.im_ne_zero) p.2.im_ne_zero
    obtain ⟨p_max, _, hp_max⟩ := (hC_cpt.prod hC_cpt).exists_isMaxOn (hC_ne.prod hC_ne) hcont_dist.continuousOn
    exact ⟨max 0 (hypDistSq1D p_max.1 p_max.2), le_max_left _ _, fun z w hz hw ↦
      (hp_max (Set.mk_mem_prod hz hw)).trans (le_max_right _ _)⟩
  let L_C : ℝ := Real.log (4 * R_C + 2)
  obtain ⟨step, hstep_pos, hstep_ge⟩ : ∃ step : ℝ, 0 < step ∧ L_C + 1 ≤ step :=
    ⟨max 1 (L_C + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_right _ _⟩
  let z_seq : ℕ → UpperHalfPlane := fun n ↦ data.h⁻¹ • uhpUTEquiv (0, (n : ℝ) * step)
  obtain ⟨δ_seq, hw_C⟩ : ∃ δ_seq : ℕ → D.indefCosetStab τ₀ K q.out,
      ∀ n : ℕ, (D.toGL2Real τ₀ hsplit (δ_seq n).1.1) • z_seq n ∈ C :=
    ⟨fun n ↦ ⟨(hC_cov (z_seq n)).choose, (hC_cov (z_seq n)).choose_spec.1⟩,
      fun n ↦ (hC_cov (z_seq n)).choose_spec.2⟩
  let γ_seq (n : ℕ) : D.Carrierˣ := (δ_seq n).1.1 * γ₀.1 * (δ_seq n).1.1⁻¹
  obtain ⟨C_ad, hC_ad_cpt, hγ_ad⟩ : ∃ C_ad : Set D.QuatAdelic,
      IsCompact C_ad ∧ ∀ n : ℕ, D.diagEmb (γ_seq n) ∈ C_ad := by
    let K_q : Subgroup D.QuatAdelic := K.map (MulAut.conj q.out).toMonoidHom
    have hcpt_Kq : IsCompact (K_q : Set D.QuatAdelic) := by
      let _ := isTopologicalRing_adelicRing D
      have heq : (K_q : Set D.QuatAdelic) = (fun x ↦ q.out * x * q.out⁻¹) '' (K : Set D.QuatAdelic) := by
        ext x; simp [K_q, MulAut.conj_apply]
      rw [heq]
      exact hcpt.image ((continuous_mul_const (q.out⁻¹ : D.QuatAdelic)).comp (continuous_const_mul q.out))
    let C_ad : Set D.QuatAdelic :=
      (fun p : D.QuatAdelic × D.QuatAdelic ↦ p.1 * D.diagEmb γ₀.1 * p.2⁻¹) '' ((K_q : Set D.QuatAdelic) ×ˢ K_q)
    have hC_ad_cpt : IsCompact C_ad := by
      let _ := isTopologicalRing_adelicRing D
      exact (hcpt_Kq.prod hcpt_Kq).image
        (((continuous_fst.mul continuous_const).mul (continuous_inv.comp continuous_snd)))
    refine ⟨C_ad, hC_ad_cpt, fun n ↦ ?_⟩
    obtain ⟨k, hk, hkeq⟩ := (δ_seq n).2
    have hmem : D.diagEmb (δ_seq n).1.1 ∈ K_q := ⟨k, hk, hkeq⟩
    refine ⟨(D.diagEmb (δ_seq n).1.1, D.diagEmb (δ_seq n).1.1), ⟨hmem, hmem⟩, ?_⟩
    simp [γ_seq, map_mul, map_inv]
  obtain ⟨M_mat, hM_nn, hγ_mat⟩ : ∃ M_mat : ℝ, 0 ≤ M_mat ∧
      ∀ (n : ℕ) (r c : Fin 2), |(D.toGL2Real τ₀ hsplit (γ_seq n)).val r c| ≤ M_mat := by
    obtain ⟨z_min, _, hz_min⟩ := hC_cpt.exists_isMinOn hC_ne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨z_max, _, hz_max⟩ := hC_cpt.exists_isMaxOn hC_ne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨z_re, _, hz_re⟩ := hC_cpt.exists_isMaxOn hC_ne (continuous_abs.comp UpperHalfPlane.continuous_re).continuousOn
    let y_min := z_min.im; let y_max := z_max.im; let A_bd := |z_re.re|
    have hy_min_pos : 0 < y_min := z_min.im_pos
    let M_mat : ℝ := 2 * max |data.a| |data.b| * ((A_bd ^ 2 + y_max ^ 2 + 1) / y_min)
    refine ⟨M_mat, by positivity, fun n r c ↦ ?_⟩
    have hδ_det : 0 < ((D.toGL2Real τ₀ hsplit (δ_seq n).1.1).det : ℝ) := by
      rw [toGL2Real_det_eq]; exact (δ_seq n).1.2
    have hmeq : D.toGL2Real τ₀ hsplit (γ_seq n) =
        D.toGL2Real τ₀ hsplit (δ_seq n).1.1 * D.toGL2Real τ₀ hsplit γ₀.1 *
          (D.toGL2Real τ₀ hsplit (δ_seq n).1.1)⁻¹ := by
      simp only [γ_seq, map_mul, map_inv]
    rw [hmeq]
    exact gl2_hyperbolic_conj_mat_bound data.ha data.hb hy_min_pos data.hh_det hδ_det data.hconj rfl
      (hz_min (hw_C n)) (hz_max (hw_C n)) (hz_re (hw_C n)) r c
  obtain ⟨c_max, hc_max_pos, hc_max⟩ : ∃ c_max : ℝ, 0 < c_max ∧
      ∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ₀.1.val) ∧ realEmb τ (D.nrd γ₀.1.val) ≤ c_max := by
    let c_max := max 1 (Finset.univ.sup' Finset.univ_nonempty fun τ : InfinitePlace F ↦ realEmb τ (D.nrd γ₀.1.val))
    refine ⟨c_max, by positivity, fun τ ↦ ⟨?_, ?_⟩⟩
    · by_cases hτ : τ = τ₀
      · subst hτ; exact γ₀.2
      · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ₀.1.ne_zero
    · exact (Finset.le_sup' (fun τ : InfinitePlace F ↦ realEmb τ (D.nrd γ₀.1.val)) (Finset.mem_univ τ)).trans
        (le_max_right _ _)
  have hfin_γ := finite_of_diagEmb_mem_compact_and_mat_bound D τ₀ hsplit hcurve hg
    hC_ad_cpt hc_max_pos hM_nn
  have hrange_sub : Set.range γ_seq ⊆ {γ : D.Carrierˣ | D.diagEmb γ ∈ C_ad ∧
      (∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.val) ∧ realEmb τ (D.nrd γ.val) ≤ c_max) ∧
      (∀ r c : Fin 2, |(D.toGL2Real τ₀ hsplit γ).val r c| ≤ M_mat)} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨hγ_ad n, fun τ ↦ ?_, hγ_mat n⟩
    rw [show D.nrd (γ_seq n).val = D.nrd γ₀.1.val from nrd_conj_eq D (δ_seq n).1.1 γ₀.1]
    exact hc_max τ
  have hnot_inj : ¬ Function.Injective γ_seq := fun hinj ↦
    Set.infinite_univ.not_finite
      ((by simpa using hfin_γ.subset hrange_sub : (γ_seq '' Set.univ).Finite).of_finite_image hinj.injOn)
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨n₁, m₁, hγ_eq₁, hne_nm⟩ := hnot_inj
  have hpair (n₀ m₀ : ℕ) (hlt : n₀ < m₀) (hγ_eq : γ_seq n₀ = γ_seq m₀) : ∃ s : data.S₀, data.ψ s ≠ 0 := by
    let δ₀_mem : D.indefCosetStab τ₀ K q.out :=
      ⟨(δ_seq m₀).1⁻¹ * (δ_seq n₀).1,
        (D.indefCosetStab τ₀ K q.out).mul_mem ((D.indefCosetStab τ₀ K q.out).inv_mem (δ_seq m₀).2) (δ_seq n₀).2⟩
    let δ₀ : Γ_q := QuotientGroup.mk δ₀_mem
    have hδ₀_comm : ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * γ₀ * ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1)⁻¹ = γ₀ := by
      apply Subtype.ext
      have h1 : (δ_seq n₀).1.1 * γ₀.1 * (δ_seq n₀).1.1⁻¹ = (δ_seq m₀).1.1 * γ₀.1 * (δ_seq m₀).1.1⁻¹ := hγ_eq
      change ((δ_seq m₀).1.1⁻¹ * (δ_seq n₀).1.1) * γ₀.1 * ((δ_seq m₀).1.1⁻¹ * (δ_seq n₀).1.1)⁻¹ = γ₀.1
      calc ((δ_seq m₀).1.1⁻¹ * (δ_seq n₀).1.1) * γ₀.1 * ((δ_seq m₀).1.1⁻¹ * (δ_seq n₀).1.1)⁻¹
          = (δ_seq m₀).1.1⁻¹ * ((δ_seq n₀).1.1 * γ₀.1 * (δ_seq n₀).1.1⁻¹) * (δ_seq m₀).1.1 := by group
        _ = (δ_seq m₀).1.1⁻¹ * ((δ_seq m₀).1.1 * γ₀.1 * (δ_seq m₀).1.1⁻¹) * (δ_seq m₀).1.1 := by rw [h1]
        _ = γ₀.1 := by group
    obtain ⟨z_δ, hz_δ⟩ := QuotientGroup.mk_out_eq_mul
      ((D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q.out)) δ₀_mem
    have hδ₀_eq : δ₀.out.1 = ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * z_δ.1.1 :=
      congrArg Subtype.val hz_δ
    have hδ₀_out_comm : δ₀.out.1 * γ₀ * δ₀.out.1⁻¹ = γ₀ := by
      have hz_comm : ∀ x : D.plusGroup τ₀, x * z_δ.1.1 = z_δ.1.1 * x := fun x ↦ by
        obtain ⟨az, haz⟩ := (Subgroup.mem_subgroupOf.mp z_δ.2).1
        apply Subtype.ext; apply Units.ext
        change x.1.val * z_δ.1.1.val = z_δ.1.1.val * x.1.val
        have haz' : (D.centerUnitsHom az).val = z_δ.1.1.val := congrArg Units.val haz
        rw [← haz']; exact (Algebra.commutes az.val x.1.val).symm
      have hdz : z_δ.1.1 * γ₀ * z_δ.1.1⁻¹ = γ₀ := by
        rw [← hz_comm γ₀, mul_assoc, mul_inv_cancel, mul_one]
      calc δ₀.out.1 * γ₀ * δ₀.out.1⁻¹
          = (((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * z_δ.1.1) * γ₀ *
              (((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * z_δ.1.1)⁻¹ := by rw [hδ₀_eq]
        _ = ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * (z_δ.1.1 * γ₀ * z_δ.1.1⁻¹) *
              ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1)⁻¹ := by group
        _ = ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * γ₀ * ((δ_seq m₀).1⁻¹ * (δ_seq n₀).1)⁻¹ := by rw [hdz]
        _ = γ₀ := hδ₀_comm
    have hδ₀_stab : δ₀ ∈ H := by
      rw [MulAction.mem_stabilizer_iff]
      conv_lhs => arg 1; rw [← QuotientGroup.out_eq' δ₀]
      change QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K) (δ₀.out.1 * γ₀ * δ₀.out.1⁻¹) =
        QuotientGroup.mk γ₀
      rw [hδ₀_out_comm]
    let s₀ : data.S₀ := ⟨δ₀, data.hS₀_comm ⟨δ₀, hδ₀_stab⟩ hδ₀_out_comm⟩
    have hs₀_smul : δ₀ • z_seq n₀ = (D.toGL2Real τ₀ hsplit (δ_seq m₀).1.1)⁻¹ •
        ((D.toGL2Real τ₀ hsplit (δ_seq n₀).1.1) • z_seq n₀) := by
      rw [indefProjGamma_smul_out' D τ₀ hsplit K q.out δ₀ (z_seq n₀)]
      obtain ⟨az, haz⟩ := (Subgroup.mem_subgroupOf.mp z_δ.2).1
      have haz' : D.centerUnitsHom az = z_δ.1.1.1 := haz
      rw [hδ₀_eq, show ((((δ_seq m₀).1⁻¹ * (δ_seq n₀).1) * z_δ.1.1 : D.plusGroup τ₀).1) =
          (δ_seq m₀).1.1⁻¹ * (δ_seq n₀).1.1 * z_δ.1.1.1 from rfl,
        map_mul, map_mul, ← haz', toGL2Real_centerUnits', mul_smul, UpperHalfPlane.glScalar_smul,
        map_inv, mul_smul]
    have hzm_eq : z_seq m₀ = (D.toGL2Real τ₀ hsplit (δ_seq m₀).1.1)⁻¹ •
        ((D.toGL2Real τ₀ hsplit (δ_seq m₀).1.1) • z_seq m₀) := by
      rw [inv_smul_smul]
    have hdist_eq : hypDistSq1D (uhpUTEquiv (0, (n₀ : ℝ) * step + data.ψ s₀))
        (uhpUTEquiv (0, (m₀ : ℝ) * step)) ≤ R_C := by
      have h1 : hypDistSq1D (data.h⁻¹ • uhpUTEquiv (0, (n₀ : ℝ) * step + data.ψ s₀))
          (data.h⁻¹ • uhpUTEquiv (0, (m₀ : ℝ) * step)) =
          hypDistSq1D (uhpUTEquiv (0, (n₀ : ℝ) * step + data.ψ s₀)) (uhpUTEquiv (0, (m₀ : ℝ) * step)) :=
        hypDistSq1D_smul (by simpa using data.hh_det) _ _
      rw [← h1, ← data.hψ_smul s₀ 0 ((n₀ : ℝ) * step)]
      have hlhs_eq : s₀.1 • (data.h⁻¹ • uhpUTEquiv (0, (n₀ : ℝ) * step)) = δ₀ • z_seq n₀ := rfl
      have hrhs_eq : data.h⁻¹ • uhpUTEquiv (0, (m₀ : ℝ) * step) = z_seq m₀ := rfl
      rw [hlhs_eq, hrhs_eq, hs₀_smul, hzm_eq, hypDistSq1D_smul (by
        simp only [map_inv, Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply]
        rw [← Matrix.GeneralLinearGroup.val_det_apply, toGL2Real_det_eq]
        exact inv_pos.mpr (δ_seq m₀).1.2)]
      exact hdist_C _ _ (hw_C n₀) (hw_C m₀)
    have hdiff_le := hypDistSq1D_uhpUT_zero_le hR_C_nn hdist_eq
    have hstep_gap : L_C + 1 ≤ ((m₀ : ℝ) - n₀) * step := by
      have hm_n : (1 : ℝ) ≤ (m₀ : ℝ) - n₀ := by
        have : ((n₀ + 1 : ℕ) : ℝ) ≤ m₀ := Nat.cast_le.mpr hlt
        push_cast at this; linarith only [this]
      calc L_C + 1 ≤ step := hstep_ge
        _ = 1 * step := (one_mul _).symm
        _ ≤ ((m₀ : ℝ) - n₀) * step := mul_le_mul_of_nonneg_right hm_n hstep_pos.le
    refine ⟨s₀, fun h0 ↦ ?_⟩
    rw [h0, add_zero] at hdiff_le
    have h_abs : |((n₀ : ℝ) * step - (m₀ : ℝ) * step)| = ((m₀ : ℝ) - n₀) * step := by
      rw [show (n₀ : ℝ) * step - (m₀ : ℝ) * step = -(((m₀ : ℝ) - n₀) * step) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith only [show (n₀ : ℝ) ≤ m₀ from Nat.cast_le.mpr hlt.le]) hstep_pos.le)]
    rw [h_abs] at hdiff_le
    linarith only [hdiff_le, hstep_ge, hstep_gap]
  rcases lt_trichotomy n₁ m₁ with hlt | rfl | hgt
  · exact hpair n₁ m₁ hlt hγ_eq₁
  · exact absurd rfl hne_nm
  · exact hpair m₁ n₁ hgt hγ_eq₁.symm

structure HypGenData (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic)
    (q : IndefDoubleCoset D τ₀ K) (γ₀ : D.plusGroup τ₀) where
  h : GL (Fin 2) ℝ
  a : ℝ
  b : ℝ
  ha : a ≠ 0
  hb : b ≠ 0
  S₀ : Subgroup (indefProjGamma' D τ₀ K q.out)
  s_min : S₀
  L_min : ℝ
  hh_det : 0 < (h.det : ℝ)
  hab_pos : 0 < a * b
  hab_ne : a ≠ b
  hconj : h * D.toGL2Real τ₀ hsplit γ₀.1 * h⁻¹ = TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb]
  hS₀_le : let _ := indefProjGammaConjAction D τ₀ K q.out
    S₀ ≤ MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
  hfin_idx : let _ := indefProjGammaConjAction D τ₀ K q.out
    Finite (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ⧸
      S₀.subgroupOf (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)))
  hL_min_pos : 0 < L_min
  hgen : ∀ s : S₀, ∃ n : ℤ, s = s_min ^ n
  hsmul_n : let _ := indefProjGammaAction' D τ₀ hsplit K q.out
    ∀ (n : ℤ) (u t : ℝ), (s_min ^ n).1 • (h⁻¹ • uhpUTEquiv (u, t)) = h⁻¹ • uhpUTEquiv (u, t + n * L_min)

lemma exists_hyperbolic_stab_generator (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) (γ₀ : D.plusGroup τ₀)
    (hγ₀_nc : γ₀.1 ∉ D.centerUnits) (hγ₀_nh : ¬ IsIndefElliptic D τ₀ γ₀.1) :
    Nonempty (HypGenData D τ₀ hsplit K q γ₀) := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  obtain ⟨data⟩ := exists_hyperbolic_S0_and_psi D τ₀ hsplit hcurve hg K hopen hcpt q γ₀ hγ₀_nc hγ₀_nh
  obtain ⟨s₁₀, hs₁₀⟩ := hyperbolic_psi_nontriv D τ₀ hsplit hcurve hg K hopen hcpt q γ₀ data
  have hex_pos : ∃ s₁ : data.S₀, 0 < data.ψ s₁ := by
    rcases lt_or_gt_of_ne hs₁₀ with hneg | hpos
    · exact ⟨s₁₀⁻¹, by rw [data.hψ_inv]; linarith only [hneg]⟩
    · exact ⟨s₁₀, hpos⟩
  obtain ⟨s₁, hs₁_pos⟩ := hex_pos
  have hT_fin : {s : data.S₀ | 0 < data.ψ s ∧ data.ψ s ≤ data.ψ s₁}.Finite :=
    (data.hψ_disc (data.ψ s₁)).subset fun s hs ↦ by
      have habs : |data.ψ s| = data.ψ s := abs_of_pos hs.1
      show |data.ψ s| ≤ data.ψ s₁
      rw [habs]; exact hs.2
  have hT_ne : hT_fin.toFinset.Nonempty := ⟨s₁, hT_fin.mem_toFinset.mpr ⟨hs₁_pos, le_rfl⟩⟩
  obtain ⟨s_min, hs_min_in, hs_min_le⟩ := Finset.exists_min_image hT_fin.toFinset data.ψ hT_ne
  let L_min : ℝ := data.ψ s_min
  have hL_min_pos : 0 < L_min := (hT_fin.mem_toFinset.mp hs_min_in).1
  have hgen : ∀ s : data.S₀, ∃ n : ℤ, s = s_min ^ n := fun s ↦ by
    let n : ℤ := ⌊data.ψ s / L_min⌋
    let r : data.S₀ := s * (s_min ^ n)⁻¹
    have hψ_r : data.ψ r = data.ψ s - (n : ℝ) * L_min := by
      rw [data.hψ_mul, data.hψ_inv, data.hψ_zpow]; ring
    have hr_ge : 0 ≤ data.ψ r := by
      have h1 : (n : ℝ) ≤ data.ψ s / L_min := Int.floor_le _
      have h2 := (le_div_iff₀ hL_min_pos).mp h1
      linarith only [hψ_r, h2]
    have hr_lt : data.ψ r < L_min := by
      have h1 : data.ψ s / L_min < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hL_min_pos).mp h1
      linarith only [hψ_r, h2]
    have hr0 : data.ψ r = 0 := by
      by_contra hne
      have hr_pos : 0 < data.ψ r := lt_of_le_of_ne hr_ge (Ne.symm hne)
      have hr_le : data.ψ r ≤ data.ψ s₁ := hr_lt.le.trans (hT_fin.mem_toFinset.mp hs_min_in).2
      have hmin := hs_min_le r (hT_fin.mem_toFinset.mpr ⟨hr_pos, hr_le⟩)
      linarith only [hr_lt, hmin]
    have hr1 : r = 1 := data.hψ_inj r hr0
    exact ⟨n, (eq_mul_of_mul_inv_eq hr1).trans (one_mul _)⟩
  refine ⟨⟨data.h, data.a, data.b, data.ha, data.hb, data.S₀, s_min, L_min, data.hh_det,
    data.hab_pos, data.hab_ne, data.hconj, data.hS₀_le, data.hfin_idx, hL_min_pos, hgen,
    fun n u t ↦ ?_⟩⟩
  rw [data.hψ_smul (s_min ^ n) u t, data.hψ_zpow]

end Lib.HilbertGalois.ITF
