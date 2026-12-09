module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Lib.HilbertGalois.Quaternion.IndefSlashBound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

/-!
# Finite-dimensionality of `IndefQuatForms` on compact Shimura curves
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  UpperHalfPlane
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Finite-dimensionality of `IndefQuatForms D τ₀ hsplit w K` on a compact Shimura curve
(`D.IsIndefiniteCurveQuat τ₀`, `[F : ℚ] ≥ 2`, compact open `K`). -/
theorem finiteDimensional_indefQuatForms (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic)) :
    FiniteDimensional ℂ (IndefQuatForms D τ₀ hsplit w K) := by
  classical
  have : Finite (IndefDoubleCoset D τ₀ K) := finite_indefDoubleCoset D τ₀ hcurve hg K hopen
  let _ : Fintype (IndefDoubleCoset D τ₀ K) := Fintype.ofFinite _
  let _ := isTopologicalRing_adelicRing D
  have hcover (q : IndefDoubleCoset D τ₀ K) :=
    exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt q.out
  let C : Set UpperHalfPlane := ⋃ q : IndefDoubleCoset D τ₀ K, (hcover q).choose
  have hC_cpt : IsCompact C := isCompact_iUnion fun q ↦ (hcover q).choose_spec.1
  have hC_cov (q : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) :
      ∃ γ ∈ D.indefCosetStab τ₀ K q.out, (D.toGL2Real τ₀ hsplit γ.1) • z ∈ C := by
    obtain ⟨γ, hγ, hz⟩ := (hcover q).choose_spec.2 z
    exact ⟨γ, hγ, Set.mem_iUnion.mpr ⟨q, hz⟩⟩
  have hC_ne : C.Nonempty := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (IndefDoubleCoset D τ₀ K))
    obtain ⟨γ, _, hz⟩ := hC_cov q UpperHalfPlane.I; exact ⟨_, hz⟩
  obtain ⟨Z₀, hZ₀_cov⟩ := (hC_cpt.image UpperHalfPlane.continuous_coe).elim_finite_subcover
    (fun z₀ : UpperHalfPlane ↦ Metric.ball (z₀ : ℂ) (z₀.im / 6))
    (fun _ ↦ Metric.isOpen_ball) fun w hw ↦ by
      obtain ⟨z₀, _, rfl⟩ := hw
      exact Set.mem_iUnion.mpr ⟨z₀, Metric.mem_ball_self (by linarith [z₀.im_pos])⟩
  let B_ℂ : Set ℂ := ⋃ z₀ ∈ Z₀, Metric.closedBall (z₀ : ℂ) (z₀.im / 2)
  have hB_im (w : ℂ) (hw : w ∈ B_ℂ) : 0 < w.im := by
    obtain ⟨z₀, _, hw'⟩ := Set.mem_iUnion₂.mp hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw'
    have him : |w.im - z₀.im| ≤ z₀.im / 2 := (Complex.abs_im_le_norm (w - z₀)).trans hw'
    linarith [(abs_le.mp him).1, z₀.im_pos]
  let B : Set UpperHalfPlane := ((↑) : UpperHalfPlane → ℂ) ⁻¹' B_ℂ
  have hB_cpt : IsCompact B := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have himg : ((↑) : UpperHalfPlane → ℂ) '' B = B_ℂ := by
      ext w; exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ hz, fun hw ↦ ⟨⟨w, hB_im w hw⟩, hw, rfl⟩⟩
    rw [himg]; exact Z₀.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hB_ne : B.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hC_ne; obtain ⟨z₀, hz₀, hwb⟩ := Set.mem_iUnion₂.mp (hZ₀_cov ⟨w₀, hw₀, rfl⟩)
    exact ⟨w₀, Set.mem_iUnion₂.mpr ⟨z₀, hz₀, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [z₀.im_pos]) hwb)⟩⟩
  let i_ad : (New.𝔸f F)ˣ →* D.QuatAdelic := Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom
  have hi_cont : Continuous i_ad := Continuous.units_map _ (continuous_iff_quat.mpr
    ⟨continuous_id, continuous_const, continuous_const, continuous_const⟩)
  let U_off := New.idelesUnitOff (∅ : Set (New.FinPlace F))
  have : CompactSpace U_off := isCompact_iff_compactSpace.mp New.isCompact_idelesUnitOff_empty
  have hfin_off : Finite (U_off ⧸ (K.comap i_ad).subgroupOf U_off) :=
    Subgroup.quotient_finite_of_isOpen _ ((hopen.preimage hi_cont).preimage continuous_subtypeVal)
  let _ : Fintype (U_off ⧸ (K.comap i_ad).subgroupOf U_off) := Fintype.ofFinite _
  let m : ℕ := Fintype.card (U_off ⧸ (K.comap i_ad).subgroupOf U_off)
  have hm_pos : 0 < m := Fintype.card_pos
  have hpow_mem (a : (𝓞 F)ˣ) : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) ∈ K := by
    have ha_off : New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a) ∈ U_off := by
      rw [New.mem_idelesUnitOff]; intro v _
      have hle1 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) ≤ 1 := by
        rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô a.val) v
      have hle2 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a⁻¹)).val v) ≤ 1 := by
        rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô (a⁻¹).val) v
      rw [map_inv, map_inv, coe_units_inv_apply, map_inv₀] at hle2
      have hv_pos : 0 ≤ Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) := zero_le
      exact le_antisymm hle1 (by simpa [mul_inv_cancel₀ (valued_coe_units_apply_ne_zero _ v)] using
        mul_le_mul_of_nonneg_left hle2 hv_pos)
    have hpow := pow_card_eq_one (x := (QuotientGroup.mk ⟨_, ha_off⟩ : U_off ⧸ (K.comap i_ad).subgroupOf U_off))
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    have hmem : i_ad ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) ^ m) ∈ K := hpow
    have heq1 : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) =
        i_ad (New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) := by
      apply Units.ext; apply QuaternionAlgebra.ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap, i_ad]
    have heq : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) =
        i_ad ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) ^ m) := by
      simp only [map_pow, heq1]
    rwa [heq]
  obtain ⟨c_dir, hc_dir, hbal⟩ := exists_totallyPositiveUnit_balance F
  let c_max : ℝ := (c_dir ^ (2 * m)) ^ (-((Fintype.card (InfinitePlace F) : ℤ) - 1))
  have hc_max_pos : 0 < c_max := by positivity
  let S_fin (q : IndefDoubleCoset D τ₀ K) := indefFinSet D τ₀ hsplit K B C c_max q
  have hS_fin (q : IndefDoubleCoset D τ₀ K) : (S_fin q).Finite :=
    finite_indefFinSet D τ₀ hsplit hcurve hg K hcpt hB_cpt hB_ne hC_cpt hC_ne hc_max_pos q
  have hS_cov (q : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (hz : z ∈ B) :
      ∃ γ ∈ D.indefCosetStab τ₀ K q.out, γ.1 ∈ S_fin q ∧ (D.toGL2Real τ₀ hsplit γ.1) • z ∈ C :=
    exists_mem_indefFinSet D τ₀ hsplit hcurve K hcpt hC_cov hm_pos hpow_mem hc_dir hbal q z hz
  obtain ⟨M_glob, hM_glob_pos, hM_glob_bd⟩ := exists_global_slash_bound D τ₀ hsplit w K hB_cpt hB_ne S_fin hS_fin
  obtain ⟨N, hN_lt⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one (by linarith : 0 < 2 * M_glob)) (by norm_num : (1 / 3 : ℝ) < 1)
  have hN_mul : 2 * M_glob * (1 / 3 : ℝ) ^ N < 1 := by rwa [lt_div_iff₀' (by linarith : 0 < 2 * M_glob)] at hN_lt
  have hisOpen_im : IsOpen {z : ℂ | 0 < z.im} := isOpen_Ioi.preimage Complex.continuous_im
  let ev : IndefQuatForms D τ₀ hsplit w K →ₗ[ℂ] (IndefDoubleCoset D τ₀ K → Z₀ → Fin N → IndefWeightSpace F τ₀ w) :=
    { toFun f q z₀ n i := iteratedDeriv n.1 (fun z : ℂ ↦ f.1 (UpperHalfPlane.ofComplex z) q.out i) (z₀.1 : ℂ)
      map_add' f₁ f₂ := by
        ext q z₀ n i
        have hc1 : ContDiffAt ℂ n.1 (fun z : ℂ ↦ f₁.1 (UpperHalfPlane.ofComplex z) q.out i) (z₀.1 : ℂ) :=
          (((f₁.2.2.2 q.out i).contDiffOn hisOpen_im).contDiffAt (hisOpen_im.mem_nhds z₀.1.im_pos)).of_le le_top
        have hc2 : ContDiffAt ℂ n.1 (fun z : ℂ ↦ f₂.1 (UpperHalfPlane.ofComplex z) q.out i) (z₀.1 : ℂ) :=
          (((f₂.2.2.2 q.out i).contDiffOn hisOpen_im).contDiffAt (hisOpen_im.mem_nhds z₀.1.im_pos)).of_le le_top
        change iteratedDeriv n.1 ((fun z : ℂ ↦ f₁.1 (UpperHalfPlane.ofComplex z) q.out i) +
          (fun z : ℂ ↦ f₂.1 (UpperHalfPlane.ofComplex z) q.out i)) (z₀.1 : ℂ) = _
        exact iteratedDeriv_add hc1 hc2
      map_smul' c f := by
        ext q z₀ n i
        simp [Pi.smul_apply] }
  refine FiniteDimensional.of_injective ev (LinearMap.ker_eq_bot.mp ?_)
  rw [eq_bot_iff]; intro f hf_mem
  have hf_ev : ev f = 0 := LinearMap.mem_ker.mp hf_mem
  have hf_cont (q : IndefDoubleCoset D τ₀ K) : Continuous (fun z : UpperHalfPlane ↦ ‖f.1 z q.out‖) := by
    refine Continuous.norm (continuous_pi_iff.mpr fun i ↦ ?_)
    have hc : ContinuousOn (fun z : ℂ ↦ f.1 (UpperHalfPlane.ofComplex z) q.out i) {z : ℂ | 0 < z.im} :=
      (f.2.2.2 q.out i).continuousOn
    have hfun : (fun z : UpperHalfPlane ↦ f.1 z q.out i) =
        fun z : UpperHalfPlane ↦ f.1 (UpperHalfPlane.ofComplex (z : ℂ)) q.out i := by
      ext z; rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
    rw [hfun]
    exact continuous_iff_continuousAt.mpr fun z ↦
      (hc.continuousAt (hisOpen_im.mem_nhds z.im_pos)).comp UpperHalfPlane.continuous_coe.continuousAt
  have hS_q_ex (q : IndefDoubleCoset D τ₀ K) := hC_cpt.exists_isMaxOn hC_ne (hf_cont q).continuousOn
  let S_q (q : IndefDoubleCoset D τ₀ K) : UpperHalfPlane := (hS_q_ex q).choose
  have hS_q (q : IndefDoubleCoset D τ₀ K) : ∀ w' ∈ C, ‖f.1 w' q.out‖ ≤ ‖f.1 (S_q q) q.out‖ :=
    fun w' hw' ↦ (hS_q_ex q).choose_spec.2 hw'
  let S_C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun q : IndefDoubleCoset D τ₀ K ↦ ‖f.1 (S_q q) q.out‖
  have hS_C_nn : 0 ≤ S_C := (norm_nonneg _).trans (Finset.le_sup' (fun q ↦ ‖f.1 (S_q q) q.out‖)
    (Finset.mem_univ (Classical.arbitrary _)))
  have hC_bd (q : IndefDoubleCoset D τ₀ K) (w' : UpperHalfPlane) (hw' : w' ∈ C) : ‖f.1 w' q.out‖ ≤ S_C :=
    (hS_q q w' hw').trans (Finset.le_sup' (fun q' ↦ ‖f.1 (S_q q') q'.out‖) (Finset.mem_univ q))
  have hB_bd (q : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (hz : z ∈ B) : ‖f.1 z q.out‖ ≤ M_glob * S_C := by
    obtain ⟨γ, hγ_stab, hγ_S, hzC⟩ := hS_cov q z hz
    have hgu : (fun u ↦ f.1 u q.out) = fun u ↦ f.1 u (D.diagEmb γ.1 * q.out) := by
      ext u; have hmul : q.out * (q.out⁻¹ * D.diagEmb γ.1 * q.out) = D.diagEmb γ.1 * q.out := by simp [mul_assoc]
      have hmem : q.out⁻¹ * D.diagEmb γ.1 * q.out ∈ K := by
        obtain ⟨k, hk, hkeq⟩ := hγ_stab
        change MulAut.conj q.out k = D.diagEmb γ.1 at hkeq
        rw [← hkeq, MulAut.conj_apply]
        simpa [mul_assoc] using hk
      rw [← hmul, f.2.2.1 _ hmem u q.out]
    have hslash := f.2.1 γ.1 γ.2 q.out z
    rw [← hgu] at hslash
    have hfz : f.1 z q.out =
        cSlash D τ₀ hsplit w γ.1 z • D.indefWeightRep τ₀ w γ.1⁻¹ (f.1 ((D.toGL2Real τ₀ hsplit γ.1) • z) q.out) := by
      have h1 := congrArg (D.indefWeightRep τ₀ w γ.1⁻¹) hslash
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
      have hslash_eq : indefSlash D τ₀ hsplit w γ.1 (fun u ↦ f.1 u q.out) z =
          cSlash D τ₀ hsplit w γ.1 z • f.1 ((D.toGL2Real τ₀ hsplit γ.1) • z) q.out := rfl
      rw [hslash_eq, map_smul] at h1
      exact h1.symm
    rw [hfz, norm_smul]
    calc ‖cSlash D τ₀ hsplit w γ.1 z‖ * ‖D.indefWeightRep τ₀ w γ.1⁻¹ (f.1 ((D.toGL2Real τ₀ hsplit γ.1) • z) q.out)‖
        ≤ ‖cSlash D τ₀ hsplit w γ.1 z‖ * (repNorm D τ₀ w γ.1 * ‖f.1 ((D.toGL2Real τ₀ hsplit γ.1) • z) q.out‖) :=
          mul_le_mul_of_nonneg_left (norm_indefWeightRep_inv_le D τ₀ w γ.1 _) (norm_nonneg _)
      _ ≤ (‖cSlash D τ₀ hsplit w γ.1 z‖ * repNorm D τ₀ w γ.1) * S_C := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC_bd q _ hzC) (repNorm_nonneg D τ₀ w _)) (norm_nonneg _)
      _ ≤ M_glob * S_C := mul_le_mul_of_nonneg_right (hM_glob_bd q γ.1 hγ_S z hz) hS_C_nn
  have hC_shrink (q : IndefDoubleCoset D τ₀ K) (w' : UpperHalfPlane) (hw' : w' ∈ C) :
      ‖f.1 w' q.out‖ ≤ (2 * M_glob * (1 / 3 : ℝ) ^ N) * S_C := by
    obtain ⟨z₀, hz₀, hwb⟩ := Set.mem_iUnion₂.mp (hZ₀_cov ⟨w', hw', rfl⟩)
    refine pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hS_C_nn) |>.mpr fun i ↦ ?_
    have hcl_sub : Metric.closedBall (z₀ : ℂ) (z₀.im / 2) ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦
      hB_im z (Set.mem_iUnion₂.mpr ⟨z₀, hz₀, hz⟩)
    have hbd_ball : ∀ z ∈ Metric.closedBall (z₀ : ℂ) (z₀.im / 2),
        ‖f.1 (UpperHalfPlane.ofComplex z) q.out i‖ ≤ M_glob * S_C := fun z hz ↦ by
      have hzB : UpperHalfPlane.ofComplex z ∈ B := Set.mem_iUnion₂.mpr ⟨z₀, hz₀, by
        simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (hcl_sub hz)] using hz⟩
      exact (norm_le_pi_norm (f.1 (UpperHalfPlane.ofComplex z) q.out) i).trans (hB_bd q _ hzB)
    have hder : ∀ n < N, iteratedDeriv n (fun z : ℂ ↦ f.1 (UpperHalfPlane.ofComplex z) q.out i) (z₀ : ℂ) = 0 :=
      fun n hn ↦ by simpa [ev] using congrFun (congrFun (congrFun (congrFun hf_ev q) ⟨z₀, hz₀⟩) ⟨n, hn⟩) i
    have hle := norm_le_of_iteratedDeriv_zero (by linarith [z₀.im_pos]) (mul_nonneg hM_glob_pos.le hS_C_nn)
      ((f.2.2.2 q.out i).mono hcl_sub) hbd_ball hder (Metric.ball_subset_closedBall (by
        simpa [show (z₀.im / 2) / 3 = z₀.im / 6 by ring] using hwb))
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos w'.im_pos] at hle
    exact hle.trans_eq (by ring)
  have hS_C_zero : S_C = 0 := by
    by_contra hne
    have hpos : 0 < S_C := lt_of_le_of_ne hS_C_nn (Ne.symm hne)
    have hle : S_C ≤ (2 * M_glob * (1 / 3 : ℝ) ^ N) * S_C := by
      obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun q ↦ ‖f.1 (S_q q) q.out‖
      change S_C = ‖f.1 (S_q q₀) q₀.out‖ at hq₀
      conv_lhs => rw [hq₀]
      exact hC_shrink q₀ (S_q q₀) (hS_q_ex q₀).choose_spec.1
    nlinarith
  have hf_C (q : IndefDoubleCoset D τ₀ K) (w' : UpperHalfPlane) (hw' : w' ∈ C) : f.1 w' q.out = 0 := by
    rw [← norm_eq_zero]; exact le_antisymm ((hC_bd q w' hw').trans (by rw [hS_C_zero])) (norm_nonneg _)
  have hf_q (q : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) : f.1 z q.out = 0 := by
    obtain ⟨γ, hγ_stab, hzC⟩ := hC_cov q z
    have hgu : (fun u ↦ f.1 u q.out) = fun u ↦ f.1 u (D.diagEmb γ.1 * q.out) := by
      ext u; have hmul : q.out * (q.out⁻¹ * D.diagEmb γ.1 * q.out) = D.diagEmb γ.1 * q.out := by simp [mul_assoc]
      have hmem : q.out⁻¹ * D.diagEmb γ.1 * q.out ∈ K := by
        obtain ⟨k, hk, hkeq⟩ := hγ_stab
        change MulAut.conj q.out k = D.diagEmb γ.1 at hkeq
        rw [← hkeq, MulAut.conj_apply]
        simpa [mul_assoc] using hk
      rw [← hmul, f.2.2.1 _ hmem u q.out]
    have hslash := f.2.1 γ.1 γ.2 q.out z
    rw [← hgu] at hslash
    have h0 : indefSlash D τ₀ hsplit w γ.1 (fun u ↦ f.1 u q.out) z = 0 := by
      simp [indefSlash, hf_C q _ hzC]
    rw [h0] at hslash
    have h1 := congrArg (D.indefWeightRep τ₀ w γ.1⁻¹) hslash.symm
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at h1
  rw [Submodule.mem_bot]; apply Subtype.ext; ext z g i
  let q : IndefDoubleCoset D τ₀ K := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
  obtain ⟨γ, u, hg_eq⟩ := Quotient.exact (Quotient.out_eq q)
  have hslash := f.2.1 γ.1 γ.2 q.out ((D.toGL2Real τ₀ hsplit γ.1)⁻¹ • z)
  rw [hf_q q _, map_zero] at hslash
  dsimp only [indefSlash] at hslash
  have hnz1 : (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (1 - w.detPow τ₀) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt γ.2))
  have hnz2 : (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1)
      (((D.toGL2Real τ₀ hsplit γ.1)⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)
  have hfz : f.1 z (D.diagEmb γ.1 * q.out) = 0 := by
    have h := (smul_eq_zero.mp hslash).resolve_left (mul_ne_zero hnz1 hnz2)
    simpa [← mul_smul] using h
  have hg_val : f.1 z g = 0 := by rw [hg_eq, f.2.2.1 u.1 u.2 z (D.diagEmb γ.1 * q.out), hfz]
  simp [hg_val]

end Lib.HilbertGalois
