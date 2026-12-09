module

public import Lib.HilbertGalois.Carayol.CarayolHyperbolicCyclic
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolHyperbolicStab
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Cyclic Generator and Fundamental Tiling for Hyperbolic Centralizer `H₀`

Proves `hyperbolic_centralizer_cyclic_tiling`: for any hyperbolic `q : PlusBar D τ₀ K`,
the index-≤2 centralizer subgroup `H₀ = hyperbolicCentralizerSubgroup D τ₀ hsplit K c_rep q`
has a tiling `S_hyp = g • {w : ℍ | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < lam₀}` of `ℍ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section HyperbolicTile

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma hyperbolic_centralizer_cyclic_tiling (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪)
    (c_rep : D.QuatAdelic) (q : PlusBar D τ₀ K)
    (hhyp : (D.toGL2Real τ₀ hsplit q.out.1).IsHyperbolic) :
    let M := D.toGL2Real τ₀ hsplit q.out.1
    let M' := if 0 < M.val.trace then M else -M
    ∃ (g : GL (Fin 2) ℝ) (a d lam₀ : ℝ) (ha : 0 < a) (hd : 0 < d) (_hg : 0 < g.det.val)
      (_hda : d < a) (_hlam : 1 < lam₀) (_hconj : g⁻¹ * M' * g = diagGL a d ha.ne' hd.ne'),
      let H₀ := hyperbolicCentralizerSubgroup D τ₀ hsplit K c_rep q
      let S_hyp : Set UpperHalfPlane :=
        (fun w : UpperHalfPlane ↦ g • w) '' {w : UpperHalfPlane | 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < lam₀}
      MeasurableSet S_hyp ∧
        Pairwise (Function.onFun Disjoint fun h : H₀ ↦ barSmul D τ₀ hsplit K c_rep h.1 '' S_hyp) ∧
        (⋃ h : H₀, barSmul D τ₀ hsplit K c_rep h.1 '' S_hyp) = Set.univ := by
  intro M M'
  have hM_det : 0 < M.det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit q.out.1).2]; exact q.out.2
  have htr_ne : M.val.trace ≠ 0 := by
    intro h0; have hd0 : 0 < M.val.discr := hhyp
    have hdiscr : M.val.discr = -4 * M.det.val := by
      change M.val.discr = -4 * M.val.det
      rw [Matrix.discr_fin_two, h0, zero_pow two_ne_zero, zero_sub]; ring
    linarith [hM_det]
  have hM'_det : 0 < M'.det.val := by
    have hneg : (-M).det.val = M.det.val := by
      change (-M.val).det = M.val.det
      rw [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul]
    by_cases ht : 0 < M.val.trace
    · simp only [M', ht, ite_true, hM_det]
    · simp only [M', ht, ite_false, hneg, hM_det]
  have hM'_hyp : M'.IsHyperbolic := by
    by_cases ht : 0 < M.val.trace
    · simp only [M', ht, ite_true]; exact hhyp
    · simp only [M', ht, ite_false]; exact hhyp.neg
  have hM'_tr : 0 < M'.val.trace := by
    by_cases ht : 0 < M.val.trace
    · simp [M', ht]
    · simpa [M', ht, Units.val_neg, Matrix.trace_neg] using
        lt_of_le_of_ne (not_lt.mp ht) htr_ne
  obtain ⟨g, a, d, ha, hd, hg, hda, hconj⟩ :=
    exists_conj_diag_of_isHyperbolic hM'_det hM'_hyp hM'_tr
  let H₀ := hyperbolicCentralizerSubgroup D τ₀ hsplit K c_rep q
  let B (r : GammaBar D τ₀ K c_rep) : GL (Fin 2) ℝ :=
    g⁻¹ * D.toGL2Real τ₀ hsplit r.out.1.1 * g
  have hB_det (r : GammaBar D τ₀ K c_rep) : 0 < (B r).det.val := by
    simp only [B, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have hdet : 0 < (D.toGL2Real τ₀ hsplit r.out.1.1).det.val := by
      rw [(toGL2Real_trace_and_det D τ₀ hsplit r.out.1.1).2]; exact r.out.1.2
    have hgn : g.det.val ≠ 0 := hg.ne'
    have hinv : g.det.val⁻¹ * (D.toGL2Real τ₀ hsplit r.out.1.1).det.val * g.det.val =
        (D.toGL2Real τ₀ hsplit r.out.1.1).det.val := by field_simp [hgn]
    rw [hinv]; exact hdet
  have hB_comm (r : H₀) : Commute (B r.1) (diagGL a d ha.ne' hd.ne') := by
    have hcm : Commute (D.toGL2Real τ₀ hsplit r.1.out.1.1) M' := by
      by_cases ht : 0 < M.val.trace
      · simpa [M', ht] using r.2.2
      · simp only [M', ht, ite_false]; exact r.2.2.neg_right
    rw [← hconj]
    calc B r.1 * (g⁻¹ * M' * g)
        = g⁻¹ * (D.toGL2Real τ₀ hsplit r.1.out.1.1 * M') * g := by simp only [B]; group
      _ = g⁻¹ * (M' * D.toGL2Real τ₀ hsplit r.1.out.1.1) * g := by rw [hcm.eq]
      _ = (g⁻¹ * M' * g) * B r.1 := by simp only [B]; group
  have hB_ent (r : H₀) := diagGL_comm_entries hda ha hd (hB_det r.1) (hB_comm r)
  let lam (r : H₀) : ℝ := (B r.1) 0 0 / (B r.1) 1 1
  have hlam_pos (r : H₀) : 0 < lam r := (hB_ent r).2.2.2.2
  have hlam_mul (r₁ r₂ : H₀) : lam (r₁ * r₂) = lam r₁ * lam r₂ := by
    obtain ⟨u, hu⟩ := gammaStab_mk_eq_mul_central D τ₀ K c_rep
      (show (((r₁.1.out * r₂.1.out : gammaStab D τ₀ K c_rep) : GammaBar D τ₀ K c_rep)) =
        ((r₁.1 * r₂.1).out : GammaBar D τ₀ K c_rep) by
        rw [QuotientGroup.out_eq' (r₁.1 * r₂.1)]
        conv_rhs => rw [← QuotientGroup.out_eq' r₁.1, ← QuotientGroup.out_eq' r₂.1]
        rfl)
    have hB_eq : B (r₁ * r₂).1 = B r₁.1 * B r₂.1 *
        (g⁻¹ * D.toGL2Real τ₀ hsplit (centralUnit D u) * g) := by
      simp only [B, Subgroup.coe_mul, hu, map_mul]; group
    have hcu : g⁻¹ * D.toGL2Real τ₀ hsplit (centralUnit D u) * g =
        D.toGL2Real τ₀ hsplit (centralUnit D u) := by
      rw [mul_assoc, toGL2Real_centralUnit_comm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hcu] at hB_eq
    have he1 := (hB_ent r₁); have he2 := (hB_ent r₂)
    have hM_mul : (B (r₁ * r₂).1).val = (B r₁.1).val * (B r₂.1).val *
        Matrix.scalar (Fin 2) (realEmb τ₀ u.val) := by
      rw [hB_eq]; simp only [Units.val_mul, toGL2Real_centralUnit_val]
    have h00 : (B (r₁ * r₂).1) 0 0 = (B r₁.1 0 0 * B r₂.1 0 0) * realEmb τ₀ u.val := by
      have := congrFun (congrFun hM_mul 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, he1.1, he1.2.1, he2.1, he2.2.1,
        Matrix.scalar_apply] using this
    have h11 : (B (r₁ * r₂).1) 1 1 = (B r₁.1 1 1 * B r₂.1 1 1) * realEmb τ₀ u.val := by
      have := congrFun (congrFun hM_mul 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, he1.1, he1.2.1, he2.1, he2.2.1,
        Matrix.scalar_apply] using this
    have hu0 : realEmb τ₀ u.val ≠ 0 := (map_ne_zero (realEmb τ₀)).mpr u.ne_zero
    dsimp only [lam]; rw [h00, h11]; field_simp [hu0, he1.2.2.2.1, he2.2.2.2.1]
  have hlam_one : lam 1 = 1 := by
    have h := hlam_mul 1 1; rw [one_mul] at h
    exact (mul_eq_left₀ (hlam_pos 1).ne').mp h.symm
  have hlam_inv (r : H₀) : lam r⁻¹ = (lam r)⁻¹ := by
    have h := hlam_mul r r⁻¹; rw [mul_inv_cancel, hlam_one] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hlam_zpow (r : H₀) (n : ℤ) : lam (r ^ n) = (lam r) ^ n := by
    let φ : H₀ →* ℝˣ :=
      { toFun := fun x ↦ Units.mk0 (lam x) (hlam_pos x).ne'
        map_one' := Units.ext hlam_one
        map_mul' := fun x y ↦ Units.ext (hlam_mul x y) }
    exact (congrArg Units.val (φ.map_zpow r n)).trans ((Units.coeHom ℝ).map_zpow (φ r) n)
  have hlam_inj (r : H₀) (h1 : lam r = 1) : r = 1 := by
    have he := hB_ent r
    have h0011 : (B r.1) 0 0 = (B r.1) 1 1 := (div_eq_one_iff_eq he.2.2.2.1).mp h1
    have hB_scal : (B r.1).val = Matrix.scalar (Fin 2) ((B r.1) 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, he.1, he.2.1, h0011]
    have hMr : Matrix.scalar (Fin 2) ((B r.1) 0 0) =
        (D.toGL2Real τ₀ hsplit r.1.out.1.1).val := by
      let c : ℝ := (B r.1) 0 0
      have hsc : g.val * Matrix.scalar (Fin 2) c = c • g.val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
      calc Matrix.scalar (Fin 2) c
          = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
        _ = c • (g.val * g⁻¹.val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = (c • g.val) * g⁻¹.val := (smul_mul_assoc c g.val g⁻¹.val).symm
        _ = (g.val * (B r.1).val) * g⁻¹.val := by rw [hB_scal, hsc]
        _ = (g * B r.1 * g⁻¹).val := by simp only [Units.val_mul]
        _ = (D.toGL2Real τ₀ hsplit r.1.out.1.1).val := by congr 1; simp only [B]; group
    have hcent : r.1.out ∈ gammaCenterStab D τ₀ K c_rep :=
      (toGL2Real_mem_center_iff D τ₀ hsplit K c_rep r.1.out).mp
        (Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ⟨(B r.1) 0 0, hMr⟩)
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' r.1]
    exact QuotientGroup.eq.mpr (by simpa using hcent)
  have hbar_smul (r : H₀) (w : UpperHalfPlane) :
      ((barSmul D τ₀ hsplit K c_rep r.1 (g • w) : UpperHalfPlane) : ℂ) =
        ((g • (diagGL (lam r) 1 (hlam_pos r).ne' one_ne_zero • w) : UpperHalfPlane) : ℂ) := by
    have hsm : barSmul D τ₀ hsplit K c_rep r.1 (g • w) =
        D.toGL2Real τ₀ hsplit r.1.out.1.1 • (g • w) := by
      conv_lhs => rw [← QuotientGroup.out_eq' r.1]
      rfl
    have hB_act : (B r.1 • w : UpperHalfPlane) =
        diagGL (lam r) 1 (hlam_pos r).ne' one_ne_zero • w := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos (hB_det r.1) w,
        diagGL_smul (lam r) 1 (hlam_pos r) zero_lt_one w, div_one]
      have he := hB_ent r
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, he.1, he.2.1, lam, div_eq_mul_inv]
      field_simp [he.2.2.2.1]
    rw [hsm, ← mul_smul, show D.toGL2Real τ₀ hsplit r.1.out.1.1 = g * B r.1 * g⁻¹ by
        simp only [B]; group,
      mul_assoc, mul_smul, ← hB_act]; simp [mul_smul]
  obtain ⟨η, hη_comm, hη_hyp⟩ :=
    exists_hyperbolic_mem_centralizer_gammaStab hF hindef hsplit hKo c_rep (δ := q.out) hhyp
  have hη_comm_gl : Commute (D.toGL2Real τ₀ hsplit η.1.1) M := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul,
      show η.1.1 * q.out.1 = q.out.1 * η.1.1 from congrArg Subtype.val hη_comm]
  have hη_stab : (η : GammaBar D τ₀ K c_rep) ∈ H₀ := by
    refine ⟨?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff]
      change plusConj D τ₀ K η.1 q = q
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [plusConj_mk]; congr 1; apply Subtype.ext; rw [hη_comm]; group
    · exact (commute_toGL2Real_iff_mk D τ₀ hsplit K c_rep M
        (QuotientGroup.out_eq' (η : GammaBar D τ₀ K c_rep))).mpr hη_comm_gl
  let η₀ : H₀ := ⟨(η : GammaBar D τ₀ K c_rep), hη_stab⟩
  have hη₀_ne : η₀ ≠ 1 := fun h1 ↦ by
    have hq1 : (η : GammaBar D τ₀ K c_rep) = 1 := congrArg Subtype.val h1
    have hη_cent : η ∈ gammaCenterStab D τ₀ K c_rep := by
      simpa using QuotientGroup.eq.mp
        (show ((1 : gammaStab D τ₀ K c_rep) : GammaBar D τ₀ K c_rep) = ↑η from hq1.symm)
    obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      ((toGL2Real_mem_center_iff D τ₀ hsplit K c_rep η).mpr hη_cent)
    have h0 : (D.toGL2Real τ₀ hsplit η.1.1).val.discr = 0 := by
      rw [← hs, Matrix.discr_fin_two, Matrix.det_fin_two]
      simp [Matrix.scalar_apply, Matrix.trace]; ring
    linarith [show 0 < (D.toGL2Real τ₀ hsplit η.1.1).val.discr from hη_hyp]
  have hlam_η₀_ne : lam η₀ ≠ 1 := fun h1 ↦ hη₀_ne (hlam_inj η₀ h1)
  let η₁ : H₀ := if 1 < lam η₀ then η₀ else η₀⁻¹
  have hlam_η₁ : 1 < lam η₁ := by
    rcases lt_or_gt_of_ne hlam_η₀_ne with hlt | hgt
    · simp only [η₁, hlt.not_gt, ite_false, hlam_inv]; exact one_lt_inv₀ (hlam_pos η₀) |>.mpr hlt
    · simp [η₁, hgt]
  let Λ : ℝ := lam η₁
  let γ_curve (t : Set.Icc (1 : ℝ) Λ) : UpperHalfPlane :=
    g • ⟨t.1 * Complex.I, by simp [Complex.mul_im]; linarith [t.2.1]⟩
  have hC_cpt : IsCompact (Set.range γ_curve) := by
    have : CompactSpace (Set.Icc (1 : ℝ) Λ) := isCompact_iff_compactSpace.mp isCompact_Icc
    refine isCompact_range ((continuous_const_smul g).comp ?_)
    exact continuous_induced_rng.mpr
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)
  have hfin_gam := finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKo hK c_rep
    (isCompact_singleton (x := g • UpperHalfPlane.I)) hC_cpt
  let S_cand : Set H₀ := {r : H₀ | 1 < lam r ∧ lam r ≤ Λ}
  have hS_fin : S_cand.Finite := by
    have : Finite {r' : GammaBar D τ₀ K c_rep | ∃ w ∈ ({g • UpperHalfPlane.I} : Set UpperHalfPlane),
        barSmul D τ₀ hsplit K c_rep r' w ∈ Set.range γ_curve} := hfin_gam.to_subtype
    refine Finite.of_injective (fun r : S_cand ↦
      (⟨r.1.1, g • UpperHalfPlane.I, rfl, ?_⟩ :
        {r' : GammaBar D τ₀ K c_rep | ∃ w ∈ ({g • UpperHalfPlane.I} : Set UpperHalfPlane),
          barSmul D τ₀ hsplit K c_rep r' w ∈ Set.range γ_curve}))
      (fun r₁ r₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1) h)))
    refine ⟨⟨lam r.1, r.2.1.le, r.2.2⟩, UpperHalfPlane.ext ?_⟩
    rw [hbar_smul r.1 UpperHalfPlane.I]
    dsimp only [γ_curve]
    apply congrArg (fun x : UpperHalfPlane ↦ ((g • x : UpperHalfPlane) : ℂ))
    apply UpperHalfPlane.ext
    rw [diagGL_smul (lam r.1) 1 (hlam_pos r.1) zero_lt_one UpperHalfPlane.I, div_one]; rfl
  have hS_ne : S_cand.Nonempty := ⟨η₁, hlam_η₁, le_rfl⟩
  let _ := hS_fin.fintype
  obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hS_fin.toFinset.exists_min_image lam (by simpa [S_cand] using hS_ne)
  have hs₁_gt : 1 < lam s₁ := (hS_fin.mem_toFinset.mp hs₁_mem).1
  have hs₁_le : lam s₁ ≤ Λ := (hS_fin.mem_toFinset.mp hs₁_mem).2
  let lam₀ : ℝ := lam s₁
  have hlog_pos : 0 < Real.log lam₀ := Real.log_pos hs₁_gt
  have hcyc (r : H₀) : ∃ n : ℤ, r = s₁ ^ n := by
    let n : ℤ := Int.floor (Real.log (lam r) / Real.log lam₀)
    have hn1 : (n : ℝ) * Real.log lam₀ ≤ Real.log (lam r) :=
      (le_div_iff₀ hlog_pos).mp (Int.floor_le _)
    have hn2 : Real.log (lam r) < ((n : ℝ) + 1) * Real.log lam₀ :=
      (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one _)
    have hpow1 : lam₀ ^ n ≤ lam r := by
      rw [← Real.exp_log (hlam_pos r), ← Real.rpow_intCast lam₀ n, Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hn1)
    have hpow2 : lam r < lam₀ ^ (n + 1) := by
      rw [← Real.exp_log (hlam_pos r), ← Real.rpow_intCast lam₀ (n + 1), Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_lt_exp.mpr (by push_cast; rw [mul_comm]; exact hn2)
    have hlam_rem : 1 ≤ lam (r * s₁ ^ (-n)) ∧ lam (r * s₁ ^ (-n)) < lam₀ := by
      rw [hlam_mul, hlam_zpow, zpow_neg, ← div_eq_mul_inv]
      refine ⟨(one_le_div (zpow_pos (by linarith) n)).mpr hpow1, ?_⟩
      rw [div_lt_iff₀ (zpow_pos (by linarith) n), zpow_add_one₀ (by linarith) n, mul_comm lam₀] at *
      exact hpow2
    have h1 : lam (r * s₁ ^ (-n)) = 1 := by
      by_contra hne
      have hgt : 1 < lam (r * s₁ ^ (-n)) := lt_of_le_of_ne hlam_rem.1 (Ne.symm hne)
      have hmin := hs₁_min (r * s₁ ^ (-n)) (hS_fin.mem_toFinset.mpr ⟨hgt, hlam_rem.2.le.trans hs₁_le⟩)
      linarith [hlam_rem.2]
    refine ⟨n, ?_⟩
    have := hlam_inj (r * s₁ ^ (-n)) h1
    rw [zpow_neg] at this; exact eq_of_mul_inv_eq_one this
  refine ⟨g, a, d, lam₀, ha, hd, hg, hda, hs₁_gt, hconj, ?_⟩
  intro H₀' S_hyp
  have hS_meas : MeasurableSet S_hyp := by
    let e_g : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
      ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩,
        (continuous_const_smul g).measurable, (continuous_const_smul g⁻¹).measurable⟩
    refine e_g.measurableEmbedding.measurableSet_image.mpr ?_
    exact (measurableSet_le measurable_const UpperHalfPlane.continuous_coe.norm.measurable).inter
      (measurableSet_lt UpperHalfPlane.continuous_coe.norm.measurable measurable_const)
  have hpow_smul (n : ℤ) (w : UpperHalfPlane) :
      ((barSmul D τ₀ hsplit K c_rep (s₁ ^ n).1 (g • w) : UpperHalfPlane) : ℂ) =
        ((g • (diagGL (lam₀ ^ n) 1 (zpow_pos (by linarith) n).ne' one_ne_zero • w) : UpperHalfPlane) : ℂ) := by
    have := hbar_smul (s₁ ^ n) w
    simp_rw [hlam_zpow] at this; exact this
  have hpow_norm (n : ℤ) (w : UpperHalfPlane) :
      ‖((g⁻¹ • barSmul D τ₀ hsplit K c_rep (s₁ ^ n).1 (g • w) : UpperHalfPlane) : ℂ)‖ =
        lam₀ ^ n * ‖(w : ℂ)‖ := by
    have heq : g⁻¹ • barSmul D τ₀ hsplit K c_rep (s₁ ^ n).1 (g • w) =
        diagGL (lam₀ ^ n) 1 (zpow_pos (by linarith) n).ne' one_ne_zero • w := by
      apply UpperHalfPlane.ext
      have h1 : barSmul D τ₀ hsplit K c_rep (s₁ ^ n).1 (g • w) =
          g • (diagGL (lam₀ ^ n) 1 (zpow_pos (by linarith) n).ne' one_ne_zero • w) :=
        UpperHalfPlane.ext (hpow_smul n w)
      rw [h1, inv_smul_smul]
    rw [heq, diagGL_smul (lam₀ ^ n) 1 (zpow_pos (by linarith) n) zero_lt_one w, div_one,
      norm_mul, Complex.norm_of_nonneg (zpow_pos (by linarith) n).le]
  refine ⟨hS_meas, ?_, ?_⟩
  · intro r₁ r₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro z ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩ ⟨_, ⟨w₂, hw₂, rfl⟩, hz2⟩
    obtain ⟨n₁, rfl⟩ := hcyc r₁; obtain ⟨n₂, rfl⟩ := hcyc r₂
    have hn_eq : ‖((g⁻¹ • barSmul D τ₀ hsplit K c_rep (s₁ ^ n₁).1 (g • w₁) : UpperHalfPlane) : ℂ)‖ =
        ‖((g⁻¹ • barSmul D τ₀ hsplit K c_rep (s₁ ^ n₂).1 (g • w₂) : UpperHalfPlane) : ℂ)‖ := by
      rw [hz2]
    rw [hpow_norm n₁ w₁, hpow_norm n₂ w₂] at hn_eq
    have hn12 : n₁ = n₂ := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have : lam₀ ^ n₁ * ‖(w₁ : ℂ)‖ < lam₀ ^ n₂ * ‖(w₂ : ℂ)‖ := by
          have h1 : lam₀ ^ n₁ * ‖(w₁ : ℂ)‖ < lam₀ ^ (n₁ + 1) := by
            rw [zpow_add_one₀ (by linarith) n₁]
            exact mul_lt_mul_of_pos_left hw₁.2 (zpow_pos (by linarith) n₁)
          have h2 : lam₀ ^ (n₁ + 1) ≤ lam₀ ^ n₂ :=
            zpow_le_zpow_right₀ (by linarith) (Int.add_one_le_iff.mpr hlt)
          have h3 : lam₀ ^ n₂ ≤ lam₀ ^ n₂ * ‖(w₂ : ℂ)‖ :=
            le_mul_of_one_le_right (zpow_pos (by linarith) n₂).le hw₂.1
          linarith
        linarith
      · have : lam₀ ^ n₂ * ‖(w₂ : ℂ)‖ < lam₀ ^ n₁ * ‖(w₁ : ℂ)‖ := by
          have h1 : lam₀ ^ n₂ * ‖(w₂ : ℂ)‖ < lam₀ ^ (n₂ + 1) := by
            rw [zpow_add_one₀ (by linarith) n₂]
            exact mul_lt_mul_of_pos_left hw₂.2 (zpow_pos (by linarith) n₂)
          have h2 : lam₀ ^ (n₂ + 1) ≤ lam₀ ^ n₁ :=
            zpow_le_zpow_right₀ (by linarith) (Int.add_one_le_iff.mpr hgt)
          have h3 : lam₀ ^ n₁ ≤ lam₀ ^ n₁ * ‖(w₁ : ℂ)‖ :=
            le_mul_of_one_le_right (zpow_pos (by linarith) n₁).le hw₁.1
          linarith
        linarith
    exact hne (congrArg (s₁ ^ ·) hn12)
  · ext z; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    let w₀ : UpperHalfPlane := g⁻¹ • z
    have hw₀_norm : 0 < ‖(w₀ : ℂ)‖ := norm_pos_iff.mpr (fun h0 ↦ by
      have := w₀.im_pos; rw [← UpperHalfPlane.coe_im, h0, Complex.zero_im] at this
      exact lt_irrefl 0 this)
    let n : ℤ := Int.floor (Real.log ‖(w₀ : ℂ)‖ / Real.log lam₀)
    have hn1 : lam₀ ^ n ≤ ‖(w₀ : ℂ)‖ := by
      have := (le_div_iff₀ hlog_pos).mp (Int.floor_le (Real.log ‖(w₀ : ℂ)‖ / Real.log lam₀))
      rw [← Real.exp_log hw₀_norm, ← Real.rpow_intCast lam₀ n, Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact this)
    have hn2 : ‖(w₀ : ℂ)‖ < lam₀ ^ (n + 1) := by
      have := (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one (Real.log ‖(w₀ : ℂ)‖ / Real.log lam₀))
      rw [← Real.exp_log hw₀_norm, ← Real.rpow_intCast lam₀ (n + 1), Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_lt_exp.mpr (by push_cast; rw [mul_comm]; exact this)
    let w : UpperHalfPlane := diagGL (lam₀ ^ (-n)) 1 (zpow_pos (by linarith) (-n)).ne' one_ne_zero • w₀
    have hw_mem : 1 ≤ ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < lam₀ := by
      rw [diagGL_smul (lam₀ ^ (-n)) 1 (zpow_pos (by linarith) (-n)) zero_lt_one w₀, div_one,
        norm_mul, Complex.norm_of_nonneg (zpow_pos (by linarith) (-n)).le, zpow_neg,
        ← div_eq_inv_mul]
      refine ⟨(one_le_div (zpow_pos (by linarith) n)).mpr hn1, ?_⟩
      rw [div_lt_iff₀ (zpow_pos (by linarith) n), zpow_add_one₀ (by linarith) n, mul_comm lam₀] at *
      exact hn2
    refine ⟨s₁ ^ n, g • w, ⟨w, hw_mem, rfl⟩, ?_⟩
    have hsm_n : barSmul D τ₀ hsplit K c_rep (s₁ ^ n).1 (g • w) =
        g • (diagGL (lam₀ ^ n) 1 (zpow_pos (by linarith) n).ne' one_ne_zero • w) :=
      UpperHalfPlane.ext (hpow_smul n w)
    rw [hsm_n]
    have hdm : diagGL (lam₀ ^ n) 1 (zpow_pos (by linarith) n).ne' one_ne_zero •
        (diagGL (lam₀ ^ (-n)) 1 (zpow_pos (by linarith) (-n)).ne' one_ne_zero • w₀) = w₀ := by
      apply UpperHalfPlane.ext
      rw [diagGL_smul (lam₀ ^ n) 1 (zpow_pos (by linarith) n) zero_lt_one,
        diagGL_smul (lam₀ ^ (-n)) 1 (zpow_pos (by linarith) (-n)) zero_lt_one w₀,
        div_one, div_one, ← mul_assoc, ← Complex.ofReal_mul,
        zpow_neg, mul_inv_cancel₀ (zpow_pos (by linarith) n).ne', Complex.ofReal_one, one_mul]
    dsimp only [w]
    rw [hdm]; simp [w₀]

end HyperbolicTile

end Lib.HilbertGalois.Carayol
