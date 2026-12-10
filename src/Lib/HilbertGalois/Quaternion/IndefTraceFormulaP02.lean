module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP01
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Lib.HilbertGalois.Quaternion.IndefFinSet
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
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

lemma finite_indefProjGamma_inter_compact' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) {K₁ K₂ : Set UpperHalfPlane}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    let _ := indefProjGammaAction' D τ₀ hsplit K q.out
    {δ : indefProjGamma' D τ₀ K q.out | ∃ z ∈ K₂, δ • z ∈ K₁}.Finite := by
  classical
  let _ := isTopologicalRing_adelicRing D
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  rcases K₁.eq_empty_or_nonempty with rfl | hK₁ne
  · simp
  rcases K₂.eq_empty_or_nonempty with rfl | hK₂ne
  · simp
  let _ := isTopologicalRing_adelicRing D
  let i_ad : (New.𝔸f F)ˣ →* D.QuatAdelic := Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom
  have hi_cont : Continuous i_ad := Continuous.units_map _ (continuous_iff_quat.mpr
    ⟨continuous_id, continuous_const, continuous_const, continuous_const⟩)
  let U_off := New.idelesUnitOff (∅ : Set (New.FinPlace F))
  have : CompactSpace U_off := isCompact_iff_compactSpace.mp New.isCompact_idelesUnitOff_empty
  have : Finite (U_off ⧸ (K.comap i_ad).subgroupOf U_off) :=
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
    have heq1 : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) =
        i_ad (New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) := by
      apply Units.ext; apply QuaternionAlgebra.ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap, i_ad]
    have heq : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) =
        i_ad ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) ^ m) := by
      simp only [map_pow, heq1]
    rw [heq]; exact hpow
  obtain ⟨c_dir, hc_dir, hbal⟩ := Lib.HilbertModularForms.exists_totallyPositiveUnit_balance F
  let n_inf : ℕ := Fintype.card (InfinitePlace F)
  let c_max : ℝ := (c_dir ^ (2 * m)) ^ (-((n_inf : ℤ) - 1))
  have hc_max_pos : 0 < c_max := by positivity
  let S_fin := indefFinSet D τ₀ hsplit K K₂ K₁ c_max q
  have hS_fin : S_fin.Finite := finite_indefFinSet D τ₀ hsplit hcurve hg K hcpt hK₂ hK₂ne hK₁ hK₁ne hc_max_pos q
  let φ : D.Carrierˣ → indefProjGamma' D τ₀ K q.out := fun γ ↦
    if h : ∃ h1 : 0 < realEmb τ₀ (D.nrd γ.val), ⟨γ, h1⟩ ∈ D.indefCosetStab τ₀ K q.out then
      QuotientGroup.mk ⟨⟨γ, h.1⟩, h.2⟩ else 1
  refine (hS_fin.image φ).subset fun δ ⟨z, hz, hδz⟩ ↦ ?_
  let γ := δ.out.1
  have hγ_stab : γ ∈ D.indefCosetStab τ₀ K q.out := δ.out.2
  have hnrd_pos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd γ.1.val) := by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ γ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ.1.ne_zero
  have hnrd_prod1 := indefCosetStab_nrd_prod_eq_one' D τ₀ hcurve K hcpt hγ_stab
  obtain ⟨ε, -, hε_bal⟩ := hbal (fun τ ↦ (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))))
    fun τ ↦ Real.rpow_pos_of_pos (hnrd_pos τ) _
  let z_ε : D.Carrierˣ := D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (ε ^ m))
  have hn_z : D.nrd z_ε.val = ((ε : 𝓞 F) : F) ^ (2 * m) := by
    simp [z_ε, QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq, pow_mul, Units.val_pow_eq_pow_val, map_pow]
  have hz_pos : z_ε ∈ D.plusGroup τ₀ := by
    change 0 < realEmb τ₀ (D.nrd z_ε.val)
    rw [hn_z, map_pow, mul_comm 2 m, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero m ((map_ne_zero (realEmb τ₀)).mpr
      ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (Units.ne_zero ε))))
  have hz_in : (⟨z_ε, hz_pos⟩ : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K := ⟨⟨_, rfl⟩, hpow_mem ε⟩
  have hz_stab : (⟨z_ε, hz_pos⟩ : D.plusGroup τ₀) ∈ D.indefCosetStab τ₀ K q.out := by
    refine ⟨D.diagEmb z_ε, hpow_mem ε, Units.ext ?_⟩
    change (q.out * D.diagEmb z_ε * q.out⁻¹ : D.QuatAdelic).val = (D.diagEmb z_ε : D.QuatAdelic).val
    rw [diagEmb_centerUnitsHom_comm, mul_assoc, mul_inv_cancel, mul_one]
  let γ' : D.plusGroup τ₀ := γ * ⟨z_ε, hz_pos⟩
  have hγ'_stab : γ' ∈ D.indefCosetStab τ₀ K q.out := Subgroup.mul_mem _ hγ_stab hz_stab
  have hnrd_γ' (τ : InfinitePlace F) : realEmb τ (D.nrd γ'.1.val) =
      (realEmb τ ((ε : 𝓞 F) : F)) ^ (2 * m) * realEmb τ (D.nrd γ.1.val) := by
    change realEmb τ (D.nrd (γ.1.val * z_ε.val)) = _; rw [map_mul, map_mul, hn_z, map_pow, mul_comm]
  have hprod_y : ∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))) = 1 := by
    rw [← prod_rpow_eq Finset.univ (fun τ ↦ realEmb τ (D.nrd γ.1.val)) (fun τ _ ↦ (hnrd_pos τ).le),
      hnrd_prod1, Real.one_rpow]
  have hε_lb (τ : InfinitePlace F) : c_dir ^ (2 * m) ≤ realEmb τ (D.nrd γ'.1.val) := by
    have h1 := hε_bal τ; rw [hprod_y, Real.one_rpow, mul_one] at h1
    have h2 := pow_le_pow_left₀ hc_dir.le h1 (2 * m)
    rw [mul_pow, ← Real.rpow_natCast ((realEmb τ (D.nrd γ.1.val)) ^ _), ← Real.rpow_mul (hnrd_pos τ).le,
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne'],
      Real.rpow_one] at h2
    exact h2.trans_eq (hnrd_γ' τ).symm
  have hprod_γ' : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ'.1.val) = 1 := by
    simp_rw [hnrd_γ', Finset.prod_mul_distrib, hnrd_prod1, mul_one, Finset.prod_pow, prod_realEmb_eq_norm']
    have h1 : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) = ((Algebra.norm ℤ (ε : 𝓞 F) : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int (K := F) (ε : 𝓞 F)).symm
    rcases Int.isUnit_iff.mp ((Units.isUnit ε).map (Algebra.norm ℤ)) with h2 | h2
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp [pow_mul]
  have hγ'_le (τ : InfinitePlace F) : realEmb τ (D.nrd γ'.1.val) ≤ c_max := by
    have hsplit_p := Finset.mul_prod_erase Finset.univ (fun v ↦ realEmb v (D.nrd γ'.1.val)) (Finset.mem_univ τ)
    rw [hprod_γ'] at hsplit_p
    have hprod_other : (c_dir ^ (2 * m)) ^ (n_inf - 1) ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val) := by
      calc (c_dir ^ (2 * m)) ^ (n_inf - 1) = ∏ _v ∈ Finset.univ.erase τ, c_dir ^ (2 * m) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
        _ ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ hε_lb v
    calc realEmb τ (D.nrd γ'.1.val) = (∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val))⁻¹ :=
        eq_inv_of_mul_eq_one_left hsplit_p
      _ ≤ ((c_dir ^ (2 * m)) ^ (n_inf - 1))⁻¹ := inv_anti₀ (by positivity) hprod_other
      _ = c_max := by
        dsimp [c_max]; rw [← zpow_natCast, ← zpow_neg]; congr 1
        have h1 : 1 ≤ n_inf := Fintype.card_pos; omega
  have hact_eq : (D.toGL2Real τ₀ hsplit γ'.1) • z = δ • z := by
    rw [indefProjGamma_smul_out' D τ₀ hsplit K q.out δ z]
    change (D.toGL2Real τ₀ hsplit (γ.1 * z_ε)) • z = _
    rw [map_mul, mul_smul, toGL2Real_centerUnits', UpperHalfPlane.glScalar_smul]
  refine ⟨γ'.1, ⟨hγ'_stab, fun τ ↦ ⟨(pow_pos hc_dir (2 * m)).trans_le (hε_lb τ), hγ'_le τ⟩, z, hz, hact_eq.symm ▸ hδz⟩, ?_⟩
  dsimp only [φ]
  split_ifs with hif
  · rw [← QuotientGroup.out_eq' δ]; apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    change ((⟨γ'.1, hif.1⟩ : D.plusGroup τ₀)⁻¹ * γ) ∈ D.indefCenterUnitsIn τ₀ K
    rw [show (⟨γ'.1, hif.1⟩ : D.plusGroup τ₀)⁻¹ * γ = ⟨z_ε, hz_pos⟩⁻¹ from
      Subtype.ext (show γ'.1⁻¹ * γ.1 = z_ε⁻¹ by simp [γ', mul_assoc])]
    exact (D.indefCenterUnitsIn τ₀ K).inv_mem hz_in
  · exact absurd ⟨γ'.2, hγ'_stab⟩ hif

lemma isFiniteMeasure_of_unfold (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) (μ : Measure UpperHalfPlane)
    (hunfold : ∀ G : UpperHalfPlane → ℂ, Integrable G volume →
      ∫ z : UpperHalfPlane,
        (∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ =
        ∫ z : UpperHalfPlane, G z ∂volume) :
    IsFiniteMeasure μ := by
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt q.out
  let B : Set UpperHalfPlane := {z | 1 ≤ z.im ∧ z.im ≤ 2 ∧ |z.re| ≤ 1}
  have hB_cpt : IsCompact B := by
    let R : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc (-1) 1 ×ˢ Set.Icc 1 2)
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have himg : ((↑) : UpperHalfPlane → ℂ) '' B = R := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, B, R, Set.mem_preimage, Set.mem_prod,
        Set.mem_Icc, ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, abs_le]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨⟨hw.2.2.1, hw.2.2.2⟩, hw.1, hw.2.1⟩,
        fun hz ↦ ⟨⟨z, by linarith [hz.2.1]⟩, ⟨hz.2.1, hz.2.2, hz.1.1, hz.1.2⟩, rfl⟩⟩
    exact himg ▸ Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  let C' : Set UpperHalfPlane := C ∪ B
  have hC'_cpt : IsCompact C' := hC_cpt.union hB_cpt
  have hC'_pos : 0 < volume C' := by
    let U : Set UpperHalfPlane := {z | 1 < z.im ∧ z.im < 2 ∧ |z.re| < 1}
    have hU_open : IsOpen U :=
      (isOpen_Ioi.preimage UpperHalfPlane.continuous_im).inter
        ((isOpen_Iio.preimage UpperHalfPlane.continuous_im).inter
          (isOpen_Iio.preimage (continuous_abs.comp UpperHalfPlane.continuous_re)))
    have hU_ne : U.Nonempty := ⟨⟨⟨0, 3 / 2⟩, by norm_num⟩, by norm_num [U]⟩
    have hU_pos : 0 < volume U := by
      rw [UpperHalfPlane.volume_eq_lintegral]
      have himg_open : IsOpen (((↑) : UpperHalfPlane → ℂ) '' U) :=
        UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU_open
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      have hae := (lintegral_eq_zero_iff (by fun_prop)).mp h0
      have hempty : volume (((↑) : UpperHalfPlane → ℂ) '' U) = 0 := by
        have hfalse : ∀ᵐ z ∂(volume.restrict (((↑) : UpperHalfPlane → ℂ) '' U)), False := by
          filter_upwards [hae, ae_restrict_mem himg_open.measurableSet] with z hz0 ⟨w, _, hwz⟩
          subst hwz
          exact (ENNReal.coe_pos.mpr (pow_pos (div_pos one_pos (nnNorm_pos.mpr w.im_ne_zero)) 2)).ne' hz0
        rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact himg_open.measure_ne_zero volume (hU_ne.image _) hempty
    exact hU_pos.trans_le (measure_mono fun z hz ↦ Or.inr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
  let G : UpperHalfPlane → ℂ := C'.indicator fun _ ↦ (1 : ℂ)
  have hG_int : Integrable G volume :=
    (integrable_indicator_iff hC'_cpt.measurableSet).mpr
      (integrableOn_const (C := (1 : ℂ)) hC'_cpt.measure_lt_top.ne)
  have hG_vol : ∫ z : UpperHalfPlane, G z ∂volume = (volume.real C' : ℂ) := by
    simp [G, integral_indicator hC'_cpt.measurableSet, Complex.real_smul, Set.univ_inter]
  have hne0 : ∫ z : UpperHalfPlane,
      (∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ ≠ 0 := by
    rw [hunfold G hG_int, hG_vol, Complex.ofReal_ne_zero, Measure.real_def]
    exact (ENNReal.toReal_pos hC'_pos.ne' hC'_cpt.measure_lt_top.ne).ne'
  have hint_sum : Integrable (fun z : UpperHalfPlane ↦
      ∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) μ := by
    by_contra hnot
    exact hne0 (integral_undef hnot)
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  have hge1 (z : UpperHalfPlane) : (1 : ℝ) ≤ ‖∑' δ : indefProjGamma' D τ₀ K q.out,
      G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)‖ := by
    obtain ⟨γ, hγ, hzC⟩ := hC_cov z
    let δ₀ : indefProjGamma' D τ₀ K q.out := QuotientGroup.mk ⟨γ, hγ⟩
    have hsmul_δ : ∀ δ : indefProjGamma' D τ₀ K q.out,
        (D.toGL2Real τ₀ hsplit δ.out.1.1) • z = δ • z := fun δ ↦
      (indefProjGamma_smul_out' D τ₀ hsplit K q.out δ z).symm
    have hF_fin : {δ : indefProjGamma' D τ₀ K q.out |
        (D.toGL2Real τ₀ hsplit δ.out.1.1) • z ∈ C'}.Finite := by
      have hsub : {δ : indefProjGamma' D τ₀ K q.out |
          (D.toGL2Real τ₀ hsplit δ.out.1.1) • z ∈ C'} ⊆
          {δ : indefProjGamma' D τ₀ K q.out | ∃ w ∈ ({z} : Set UpperHalfPlane), δ • w ∈ C'} :=
        fun δ hδ ↦ ⟨z, Set.mem_singleton z, hsmul_δ δ ▸ hδ⟩
      exact (finite_indefProjGamma_inter_compact' D τ₀ hsplit hcurve hg K hopen hcpt q
        hC'_cpt isCompact_singleton).subset hsub
    have htsum : ∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z) =
        ∑ δ ∈ hF_fin.toFinset, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z) :=
      tsum_eq_sum fun δ hδ ↦ by
        simp only [G, Set.indicator_apply, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hδ ⊢
        simp [hδ]
    have hre : (∑ δ ∈ hF_fin.toFinset, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)).re =
        (hF_fin.toFinset.card : ℝ) := by
      rw [Complex.re_sum]
      trans ∑ _ ∈ hF_fin.toFinset, (1 : ℝ)
      · refine Finset.sum_congr rfl fun δ hδ ↦ ?_
        have hmem : (D.toGL2Real τ₀ hsplit δ.out.1.1) • z ∈ C' := hF_fin.mem_toFinset.mp hδ
        simp [G, hmem]
      · simp
    have hδ₀_in : δ₀ ∈ hF_fin.toFinset := by
      rw [hF_fin.mem_toFinset]
      change (D.toGL2Real τ₀ hsplit δ₀.out.1.1) • z ∈ C'
      rw [hsmul_δ δ₀]
      have : δ₀ • z = (D.toGL2Real τ₀ hsplit γ.1) • z := rfl
      rw [this]; exact Or.inl hzC
    have hcard_pos : (1 : ℝ) ≤ (hF_fin.toFinset.card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨δ₀, hδ₀_in⟩)
    rw [htsum]
    exact hcard_pos.trans (hre ▸ Complex.re_le_norm _)
  have hint_one : Integrable (fun _ : UpperHalfPlane ↦ (1 : ℝ)) μ :=
    hint_sum.norm.mono (by fun_prop) (Filter.Eventually.of_forall fun z ↦ by
      simpa using hge1 z)
  rw [integrable_const_iff] at hint_one
  exact hint_one.resolve_left one_ne_zero

omit [IsTotallyReal F] in
lemma indefWeightRep_trace_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (γ : D.Carrierˣ) :
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        ((D.toGL2Complex τ.1 γ).det.val) ^ w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          Matrix.trace (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val) := by
  let I := {τ : InfinitePlace F // τ ≠ τ₀}
  let ι := ∀ τ : I, Fin (w.k τ.1 - 2 + 1)
  let c : ℂ := ∏ τ : I, ((D.toGL2Complex τ.1 γ).det.val) ^ w.detPow τ.1
  let M : Matrix ι ι ℂ := fun idx idx' ↦
    c * ∏ τ : I, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)
  have hrep : D.indefWeightRep τ₀ w γ = Matrix.mulVecLin M :=
    LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  rw [hrep, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  have hdiag (idx : ι) : (Matrix.mulVecLin M) ((Pi.basisFun ℂ ι) idx) idx = M idx idx := by
    simp [Pi.basisFun_apply, Matrix.mulVec_single]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, hdiag, M,
    ← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum fun (τ : I) (i : Fin (w.k τ.1 - 2 + 1)) ↦
    symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i i).symm

omit [NumberField F] [IsTotallyReal F] in
lemma symMatrix_smul_trace' (n : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (symMatrix n (c • A)) = c ^ n * Matrix.trace (symMatrix n A) := by
  have h1 : symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ n • 1 := by
    ext i j
    have hmon : MvPolynomial.monomial (symExp n j) (1 : ℂ) =
        MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    dsimp [symMatrix]
    rw [hmon, map_mul, map_pow, map_pow,
      show symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom],
      mul_pow, mul_pow,
      show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
          (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1 + j.1)) *
          (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
        rw [pow_add, map_mul, map_pow, map_pow]; ring,
      Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt), ← hmon, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp [Matrix.one_apply, show (symExp n j = symExp n i) ↔ i = j from
      ⟨fun h ↦ Fin.ext (by simpa [symExp] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h).symm),
       fun h ↦ by subst h; rfl⟩]
  rw [show c • A = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A by simp, symMatrix_mul, h1,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

omit [NumberField F] [IsTotallyReal F] in
lemma trace_symMatrix_diag' (n : ℕ) (a b : ℂ) :
    Matrix.trace (symMatrix n !![a, 0; 0, b]) = ∑ i : Fin (n + 1), a ^ (n - i.1) * b ^ i.1 := by
  simp only [Matrix.trace, Matrix.diag, symMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmon : MvPolynomial.monomial (symExp n i) (1 : ℂ) =
      MvPolynomial.X (0 : Fin 2) ^ (n - i.1) * MvPolynomial.X 1 ^ i.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  rw [hmon, map_mul, map_pow, map_pow,
    show symLinHom !![a, 0; 0, b] (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C a * MvPolynomial.X 0 by
      simp [symLinHom],
    show symLinHom !![a, 0; 0, b] (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C b * MvPolynomial.X 1 by
      simp [symLinHom],
    mul_pow, mul_pow,
    show (MvPolynomial.C a ^ (n - i.1) * MvPolynomial.X (0 : Fin 2) ^ (n - i.1)) *
        (MvPolynomial.C b ^ i.1 * MvPolynomial.X 1 ^ i.1) =
      MvPolynomial.C (a ^ (n - i.1) * b ^ i.1) *
        (MvPolynomial.X (0 : Fin 2) ^ (n - i.1) * MvPolynomial.X 1 ^ i.1) by
      simp only [map_mul, map_pow]; ring,
    ← hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]; simp

omit [NumberField F] [IsTotallyReal F] in
lemma exists_conj_diag_fin_two' (M : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ)
    (hne : l₁ ≠ l₂) (htr : Matrix.trace M = l₁ + l₂) (hdet : M.det = l₁ * l₂) :
    ∃ P : GL (Fin 2) ℂ, P.val * M * P.inv = !![l₁, 0; 0, l₂] := by
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have htr' : a + d = l₁ + l₂ := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : a * d - b * c = l₁ * l₂ := by simpa [Matrix.det_fin_two] using hdet
  have mkConj (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.det ≠ 0) (hMQ : M * Q = Q * !![l₁, 0; 0, l₂]) :
      ∃ P : GL (Fin 2) ℂ, P.val * M * P.inv = !![l₁, 0; 0, l₂] := by
    let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mk'' Q (isUnit_iff_ne_zero.mpr hQ)
    exact ⟨g⁻¹, by
      rw [show (g⁻¹ : GL (Fin 2) ℂ).val = g.inv from rfl,
        show (g⁻¹ : GL (Fin 2) ℂ).inv = g.val from rfl, mul_assoc,
        show M * g.val = Q * !![l₁, 0; 0, l₂] from hMQ, ← mul_assoc,
        show g.inv * Q = 1 from g.inv_val, Matrix.one_mul]⟩
  by_cases hb : b ≠ 0
  · refine mkConj !![b, b; l₁ - a, l₂ - a] (by
        rw [Matrix.det_fin_two]; simp
        rw [show b * (l₂ - a) - b * (l₁ - a) = b * (l₂ - l₁) by ring]
        exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      [(dsimp [a, b]; ring); (dsimp [a, b]; ring);
       (dsimp [a, b, c, d]; linear_combination -hdet' + l₁ * htr');
       (dsimp [a, b, c, d]; linear_combination -hdet' + l₂ * htr')]
  · push Not at hb
    rcases mul_eq_zero.mp (by rw [hb, zero_mul, sub_zero] at hdet'; linear_combination a * htr' - hdet' :
        (a - l₁) * (a - l₂) = 0) with ha1 | ha2
    · have ha_eq : a = l₁ := sub_eq_zero.mp ha1; have hd_eq : d = l₂ := by linear_combination htr' - ha_eq
      refine mkConj !![1, 0; c / (l₁ - l₂), 1] (by simp [Matrix.det_fin_two]) (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, ha_eq, hd_eq]
        field_simp [sub_ne_zero.mpr hne]; ring)
    · have ha_eq : a = l₂ := sub_eq_zero.mp ha2; have hd_eq : d = l₁ := by linear_combination htr' - ha_eq
      refine mkConj !![0, 1; 1, c / (l₂ - l₁)] (by simp [Matrix.det_fin_two]) (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, ha_eq, hd_eq]
        field_simp [sub_ne_zero.mpr hne.symm]; ring)

omit [IsTotallyReal F] in
lemma toGL2Complex_tr_det (D : QuatAlg F) (τ : InfinitePlace F) (γ : D.Carrierˣ) :
    Matrix.trace (D.toGL2Complex τ γ).val = τ.embedding (D.trd γ.val) ∧
      (D.toGL2Complex τ γ).val.det = τ.embedding (D.nrd γ.val) := by
  let s : ℂ := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose
  have hs2 : s ^ 2 = τ.embedding D.a := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec
  have hM_eq : (D.toGL2Complex τ γ).val =
      !![τ.embedding γ.val.re + s * τ.embedding γ.val.imI,
         τ.embedding D.b * (τ.embedding γ.val.imJ + s * τ.embedding γ.val.imK);
         τ.embedding γ.val.imJ - s * τ.embedding γ.val.imK,
         τ.embedding γ.val.re - s * τ.embedding γ.val.imI] := rfl
  refine ⟨?_, ?_⟩
  · rw [hM_eq, Matrix.trace_fin_two]
    simp [QuatAlg.trd, quatTrd, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_ofNat]; ring
  · rw [hM_eq, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      QuatAlg.nrd, quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, map_add, map_sub, map_mul, map_neg, map_zero]
    ring_nf; rw [hs2]; ring

end Lib.HilbertGalois.ITF
