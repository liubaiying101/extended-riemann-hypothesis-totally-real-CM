module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP04
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Lib.HilbertGalois.Quaternion.IndefOrbitalMatch
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP07
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP11
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP12
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP13
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma finite_indef_elliptic_orbits_support (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K) :
    let _ := indefProjGammaConjAction D τ₀ K q.out
    Set.Finite {o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) |
      IsIndefElliptic D τ₀ o.out.out.1 ∧ φ (q.out⁻¹ * D.diagEmb o.out.out.1 * q.out) ≠ 0} := by
  classical
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := isTopologicalRing_adelicRing D
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt q.out
  obtain ⟨z_ex⟩ := (inferInstance : Nonempty UpperHalfPlane)
  have hC_ne : C.Nonempty := by obtain ⟨δ, _, hz⟩ := hC_cov z_ex; exact ⟨_, hz⟩
  obtain ⟨z_min, _, hz_min⟩ := hC_cpt.exists_isMinOn hC_ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := hC_cpt.exists_isMaxOn hC_ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z_re, _, hz_re⟩ := hC_cpt.exists_isMaxOn hC_ne (continuous_abs.comp UpperHalfPlane.continuous_re).continuousOn
  let y_min := z_min.im; let y_max := z_max.im; let A_bd := |z_re.re|
  have hy_min : 0 < y_min := z_min.im_pos
  let C_supp : Set D.QuatAdelic :=
    ⋃ q₀ ∈ hφ.2.2.toFinset, (fun k : D.QuatAdelic ↦ q₀.out * k) '' (K : Set D.QuatAdelic)
  obtain ⟨hC_supp_cpt, hsupp_mem⟩ := isCompact_quatTestFn_supp D K hcpt hφ
  let C_ad : Set D.QuatAdelic := (fun x : D.QuatAdelic ↦ q.out * x * q.out⁻¹) '' C_supp
  have hC_ad_cpt : IsCompact C_ad :=
    hC_supp_cpt.image ((continuous_mul_const (q.out⁻¹ : D.QuatAdelic)).comp (continuous_const_mul q.out))
  obtain ⟨_, _, _, N_max, _, _, _, hN_pos, hN_bd⟩ := adelic_norm_le_of_mem_compact D hC_supp_cpt
  obtain ⟨c_bal, hc_bal, hbal⟩ := exists_balanced_rep_quat D τ₀ hcurve K hopen
  let c_max : ℝ := c_bal * N_max ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)
  have hc_max : 0 < c_max := mul_pos hc_bal (Real.rpow_pos_of_pos hN_pos _)
  let M_mat : ℝ := 4 * (1 + A_bd + y_max) * ((y_max + 1 + A_bd) / y_min) * Real.sqrt c_max
  have hM_nn : 0 ≤ M_mat := by positivity
  have hfin_γ := finite_of_diagEmb_mem_compact_and_mat_bound D τ₀ hsplit hcurve hg hC_ad_cpt hc_max hM_nn
  let mkOrb : D.Carrierˣ →
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) := fun γ ↦
    if h : 0 < realEmb τ₀ (D.nrd γ.val) then
      Quotient.mk _ (QuotientGroup.mk ⟨γ, h⟩) else Quotient.mk _ 1
  refine (hfin_γ.image mkOrb).subset fun o ⟨ho_ell, ho_φ⟩ ↦ ?_
  let γ := o.out.out
  have hγ_det : 0 < ((D.toGL2Real τ₀ hsplit γ.1).det : ℝ) := by
    rw [toGL2Real_det_eq]; exact γ.2
  have hγ_tr : (Matrix.trace (D.toGL2Real τ₀ hsplit γ.1).val) ^ 2 < 4 * ((D.toGL2Real τ₀ hsplit γ.1).det : ℝ) := by
    rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact ho_ell
  let z₀ := realEllFixedPoint hγ_det hγ_tr
  obtain ⟨δ, hδ_stab, hδ_C⟩ := hC_cov z₀
  let γ₁ : D.plusGroup τ₀ := δ * γ * δ⁻¹
  obtain ⟨z, hz_in, hz_bal⟩ := hbal γ₁
  let γ₂ : D.plusGroup τ₀ := γ₁ * z
  have hx₂ : q.out⁻¹ * D.diagEmb γ₂.1 * q.out ∈ C_supp := by
    have hδK : q.out⁻¹ * D.diagEmb δ.1 * q.out ∈ K := by
      obtain ⟨k, hk, hkeq⟩ := hδ_stab
      have h1 : q.out * k * q.out⁻¹ = D.diagEmb δ.1 := hkeq
      rw [← h1]; simp only [mul_assoc]; group; exact hk
    have hφ₁ : φ (q.out⁻¹ * D.diagEmb γ₁.1 * q.out) = φ (q.out⁻¹ * D.diagEmb γ.1 * q.out) := by
      have heq : q.out⁻¹ * D.diagEmb γ₁.1 * q.out =
          (q.out⁻¹ * D.diagEmb δ.1 * q.out) * (q.out⁻¹ * D.diagEmb γ.1 * q.out) *
            (q.out⁻¹ * D.diagEmb δ.1 * q.out)⁻¹ := by
        change q.out⁻¹ * D.diagEmb (δ.1 * γ.1 * δ.1⁻¹) * q.out = _
        simp only [map_mul, map_inv]; group
      rw [heq, hφ.2.1 _ (K.inv_mem hδK), hφ.1 _ hδK]
    obtain ⟨q₀, hq₀, k₀, hk₀, hkq⟩ := Set.mem_iUnion₂.mp (hsupp_mem _ (hφ₁ ▸ ho_φ))
    dsimp only at hkq
    obtain ⟨az, haz⟩ := hz_in.1
    have haz' : z.1 = D.centerUnitsHom az := haz.symm
    refine Set.mem_iUnion₂.mpr ⟨q₀, hq₀, k₀ * D.diagEmb z.1, K.mul_mem hk₀ hz_in.2, ?_⟩
    change q₀.out * (k₀ * D.diagEmb z.1) = q.out⁻¹ * D.diagEmb (γ₁.1 * z.1) * q.out
    calc q₀.out * (k₀ * D.diagEmb z.1)
        = (q₀.out * k₀) * D.diagEmb z.1 := (mul_assoc _ _ _).symm
      _ = (q.out⁻¹ * D.diagEmb γ₁.1 * q.out) * D.diagEmb (D.centerUnitsHom az) := by rw [hkq, haz']
      _ = (q.out⁻¹ * D.diagEmb γ₁.1) * (q.out * D.diagEmb (D.centerUnitsHom az)) := mul_assoc _ _ _
      _ = q.out⁻¹ * D.diagEmb (γ₁.1 * z.1) * q.out := by
          rw [diagEmb_centerUnitsHom_comm, map_mul, haz']; group
  have hγ₂_C : D.diagEmb γ₂.1 ∈ C_ad := ⟨_, hx₂, by group⟩
  have hγ₂_norm : |(Algebra.norm ℚ (D.nrd γ₂.1.val) : ℝ)| ≤ N_max :=
    (hN_bd _ γ₂.1 q.out hx₂ rfl).2.2
  have hγ₂_nrd_bd : ∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ₂.1.val) ∧ realEmb τ (D.nrd γ₂.1.val) ≤ c_max :=
    fun τ ↦ ⟨(hz_bal τ).1, (hz_bal τ).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hγ₂_norm (by positivity)) hc_bal.le)⟩
  have hγ₂_mat : ∀ r c : Fin 2, |(D.toGL2Real τ₀ hsplit γ₂.1).val r c| ≤ M_mat := by
    let w_z : UpperHalfPlane := (D.toGL2Real τ₀ hsplit δ.1) • z₀
    have hfix : (D.toGL2Real τ₀ hsplit γ₂.1) • w_z = w_z := by
      obtain ⟨az, haz⟩ := hz_in.1
      have haz' : z.1 = D.centerUnitsHom az := haz.symm
      have hsc : D.toGL2Real τ₀ hsplit γ₂.1 =
          D.toGL2Real τ₀ hsplit δ.1 * D.toGL2Real τ₀ hsplit γ.1 * (D.toGL2Real τ₀ hsplit δ.1)⁻¹ *
            D.toGL2Real τ₀ hsplit (D.centerUnitsHom az) := by
        change D.toGL2Real τ₀ hsplit (δ.1 * γ.1 * δ.1⁻¹ * z.1) = _
        simp only [map_mul, map_inv, haz']
      rw [hsc, mul_smul, toGL2Real_centerUnits', UpperHalfPlane.glScalar_smul,
        mul_smul, mul_smul, inv_smul_smul, realEllFixedPoint_smul hγ_det hγ_tr]
    have hγ₂_det : 0 < ((D.toGL2Real τ₀ hsplit γ₂.1).det : ℝ) := by
      rw [toGL2Real_det_eq]; exact γ₂.2
    have hy_max : 0 ≤ y_max := z_max.im_pos.le
    have hA_nn : 0 ≤ A_bd := abs_nonneg _
    have hc_bd : 0 ≤ 4 * (1 + A_bd + y_max) * ((y_max + 1 + A_bd) / y_min) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hA_nn, hy_max]))
        (div_nonneg (by linarith only [hy_max, hA_nn]) hy_min.le)
    intro r c
    refine (gl2_elliptic_fixed_mat_bound hy_min hγ₂_det hfix (hz_min hδ_C) (hz_max hδ_C) (hz_re hδ_C) r c).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc_bd
    rw [toGL2Real_det_eq]; exact (hγ₂_nrd_bd τ₀).2
  refine ⟨γ₂.1, ⟨hγ₂_C, hγ₂_nrd_bd, hγ₂_mat⟩, ?_⟩
  rw [show mkOrb γ₂.1 = Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) (QuotientGroup.mk ⟨γ₂.1, γ₂.2⟩) from by
    dsimp only [mkOrb]
    split_ifs with h_pos
    · rfl
    · exact absurd γ₂.2 h_pos]
  have hmk_eq : (QuotientGroup.mk ⟨γ₂.1, γ₂.2⟩ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) =
      QuotientGroup.mk γ₁ := by
    apply QuotientGroup.eq.mpr
    change (⟨γ₂.1, γ₂.2⟩⁻¹ * γ₁ : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K
    rw [show (⟨γ₂.1, γ₂.2⟩⁻¹ * γ₁ : D.plusGroup τ₀) = ⟨z.1, z.2⟩⁻¹ from
      Subtype.ext (show γ₂.1⁻¹ * γ₁.1 = z.1⁻¹ by simp [γ₂, mul_assoc])]
    exact (D.indefCenterUnitsIn τ₀ K).inv_mem hz_in
  rw [hmk_eq]
  have horb : (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) (QuotientGroup.mk γ₁)) = o := by
    conv_rhs => rw [← Quotient.out_eq o, ← QuotientGroup.out_eq' o.out]
    apply Quotient.sound
    refine ⟨QuotientGroup.mk ⟨δ, hδ_stab⟩, rfl⟩
  exact horb

lemma finite_indefOrbitalTerm_support (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    Set.Finite {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) |
      indefOrbitalTerm D τ₀ w K φ c ≠ 0} := by
  classical
  let C_supp : Set D.QuatAdelic :=
    ⋃ q₀ ∈ hφ.2.2.toFinset, (fun k : D.QuatAdelic ↦ q₀.out * k) '' (K : Set D.QuatAdelic)
  obtain ⟨hC_supp_cpt, hsupp_mem⟩ := isCompact_quatTestFn_supp D K hcpt hφ
  obtain ⟨N₁, _, d, N_max, hN₁, _, hd0, hN_pos, hN_bd⟩ := adelic_norm_le_of_mem_compact D hC_supp_cpt
  obtain ⟨c_bal, hc_bal, hbal⟩ := exists_balanced_rep_quat D τ₀ hcurve K hopen
  let c_max : ℝ := c_bal * N_max ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)
  have hc_max : 0 < c_max := mul_pos hc_bal (Real.rpow_pos_of_pos hN_pos _)
  let A_tr : Set F := {y : F | IsIntegral ℤ y ∧ ∀ σ : F →+* ℂ, ‖σ y‖ ≤
    Finset.univ.sup' Finset.univ_nonempty (fun _ : InfinitePlace F ↦ (N₁ : ℝ) * (2 * Real.sqrt c_max))}
  let A_nrd : Set F := {y : F | IsIntegral ℤ y ∧ ∀ σ : F →+* ℂ, ‖σ y‖ ≤
    Finset.univ.sup' Finset.univ_nonempty (fun τ : InfinitePlace F ↦ |realEmb τ ((d : F) ^ 2 * (N₁ : F) ^ 2)| * c_max)}
  have hA_tr_fin : A_tr.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ _
  have hA_nrd_fin : A_nrd.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ _
  let pickConj : F × F → ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) := fun p ↦
    if h : ∃ δ₀ : D.Carrierˣ, IsIndefElliptic D τ₀ δ₀ ∧
        (N₁ : F) * D.trd δ₀.val = p.1 ∧ (d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ₀.val = p.2 then
      ConjClasses.mk (QuotientGroup.mk h.choose)
    else ConjClasses.mk 1
  refine ((hA_tr_fin.prod hA_nrd_fin).image pickConj).subset fun c hc_ne ↦ ?_
  let δ : D.Carrierˣ := c.out.out
  have hδ_ell : IsIndefElliptic D τ₀ δ := by
    by_contra hnell
    exact hc_ne (by simp [indefOrbitalTerm, δ, hnell])
  have hδ_pos : 0 < realEmb τ₀ (D.nrd δ.val) := by
    have h1 : (realEmb τ₀ (D.trd δ.val)) ^ 2 < 4 * realEmb τ₀ (D.nrd δ.val) := hδ_ell
    linarith [sq_nonneg (realEmb τ₀ (D.trd δ.val))]
  have hsum_ne : (∑' q_dc : Quotient (quatEllDoubleCosetSetoid D K δ),
      ((quatEllStabCard D K δ q_dc.out : ℂ)⁻¹) * φ (q_dc.out⁻¹ * D.diagEmb δ * q_dc.out)) ≠ 0 := by
    intro h0; exact hc_ne (by simp [indefOrbitalTerm, δ, h0])
  have hq_ex : ∃ q_dc : Quotient (quatEllDoubleCosetSetoid D K δ),
      φ (q_dc.out⁻¹ * D.diagEmb δ * q_dc.out) ≠ 0 := by
    by_contra h0; push Not at h0
    have hzero : ∀ q_dc : Quotient (quatEllDoubleCosetSetoid D K δ),
        ((quatEllStabCard D K δ q_dc.out : ℂ)⁻¹) * φ (q_dc.out⁻¹ * D.diagEmb δ * q_dc.out) = 0 :=
      fun q_dc ↦ by simp [h0 q_dc]
    exact hsum_ne (by simp [hzero])
  obtain ⟨q_dc, hq_ne⟩ := hq_ex
  obtain ⟨z, hz_in, hz_bal⟩ := hbal ⟨δ, hδ_pos⟩
  let δ' : D.Carrierˣ := (⟨δ, hδ_pos⟩ * z).1
  have hx₂ : q_dc.out⁻¹ * D.diagEmb δ' * q_dc.out ∈ C_supp := by
    obtain ⟨q₀, hq₀, k₀, hk₀, hkq⟩ := Set.mem_iUnion₂.mp (hsupp_mem _ hq_ne)
    dsimp only at hkq
    obtain ⟨az, haz⟩ := hz_in.1
    have haz' : z.1 = D.centerUnitsHom az := haz.symm
    refine Set.mem_iUnion₂.mpr ⟨q₀, hq₀, k₀ * D.diagEmb z.1, K.mul_mem hk₀ hz_in.2, ?_⟩
    change q₀.out * (k₀ * D.diagEmb z.1) = q_dc.out⁻¹ * D.diagEmb δ' * q_dc.out
    calc q₀.out * (k₀ * D.diagEmb z.1)
        = (q₀.out * k₀) * D.diagEmb z.1 := (mul_assoc _ _ _).symm
      _ = (q_dc.out⁻¹ * D.diagEmb δ * q_dc.out) * D.diagEmb (D.centerUnitsHom az) := by rw [hkq, haz']
      _ = (q_dc.out⁻¹ * D.diagEmb δ) * (q_dc.out * D.diagEmb (D.centerUnitsHom az)) := mul_assoc _ _ _
      _ = q_dc.out⁻¹ * D.diagEmb δ' * q_dc.out := by
          rw [diagEmb_centerUnitsHom_comm]; change _ = q_dc.out⁻¹ * D.diagEmb (δ * z.1) * q_dc.out
          rw [map_mul, haz']; group
  obtain ⟨htr_int, hnrd_int, hnorm_le⟩ := hN_bd _ δ' q_dc.out hx₂ rfl
  have hnrd_le (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd δ'.val) ∧ realEmb τ (D.nrd δ'.val) ≤ c_max :=
    ⟨(hz_bal τ).1, (hz_bal τ).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hnorm_le (by positivity)) hc_bal.le)⟩
  have hδ'_ell : IsIndefElliptic D τ₀ δ' :=
    (isIndefElliptic_mul_center D τ₀ ⟨_, hz_in.1.choose_spec⟩).mpr hδ_ell
  have htr_sq (τ : InfinitePlace F) : (realEmb τ (D.trd δ'.val)) ^ 2 ≤ 4 * realEmb τ (D.nrd δ'.val) := by
    by_cases hτ : τ = τ₀
    · rw [hτ]; exact hδ'_ell.le
    · have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by
        simpa [D.isSplitAtInfPlace_iff τ] using hcurve.2 τ hτ
      have ha' : 0 ≤ -realEmb τ D.a := neg_nonneg.mpr hle.1
      have hb' : 0 ≤ -realEmb τ D.b := neg_nonneg.mpr hle.2
      have hab' : 0 ≤ realEmb τ D.a * realEmb τ D.b := mul_nonneg_of_nonpos_of_nonpos hle.1 hle.2
      have hdiff : 4 * realEmb τ (D.nrd δ'.val) - (realEmb τ (D.trd δ'.val)) ^ 2 =
          4 * (-realEmb τ D.a) * (realEmb τ δ'.val.imI) ^ 2 +
          4 * (-realEmb τ D.b) * (realEmb τ δ'.val.imJ) ^ 2 +
          4 * (realEmb τ D.a * realEmb τ D.b) * (realEmb τ δ'.val.imK) ^ 2 := by
        simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_add, map_mul, map_ofNat]
        ring
      have ht1 : 0 ≤ 4 * (-realEmb τ D.a) * (realEmb τ δ'.val.imI) ^ 2 := by positivity
      have ht2 : 0 ≤ 4 * (-realEmb τ D.b) * (realEmb τ δ'.val.imJ) ^ 2 := by positivity
      have ht3 : 0 ≤ 4 * (realEmb τ D.a * realEmb τ D.b) * (realEmb τ δ'.val.imK) ^ 2 := by positivity
      linarith only [hdiff, ht1, ht2, ht3]
  have htr_abs (τ : InfinitePlace F) : |realEmb τ (D.trd δ'.val)| ≤ 2 * Real.sqrt c_max := by
    have hsq : (realEmb τ (D.trd δ'.val)) ^ 2 ≤ (2 * Real.sqrt c_max) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_max.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact (htr_sq τ).trans (mul_le_mul_of_nonneg_left (hnrd_le τ).2 (by norm_num))
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  have htr_bd (σ : F →+* ℂ) : ‖σ ((N₁ : F) * D.trd δ'.val)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun _ : InfinitePlace F ↦ (N₁ : ℝ) * (2 * Real.sqrt c_max)) := by
    let τ := InfinitePlace.mk σ
    have hn : ‖σ ((N₁ : F) * D.trd δ'.val)‖ = (N₁ : ℝ) * |realEmb τ (D.trd δ'.val)| := by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      congr 1; rw [show ‖σ (D.trd δ'.val)‖ = τ (D.trd δ'.val) from rfl,
        ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ), Real.norm_eq_abs]; rfl
    rw [hn]
    exact (mul_le_mul_of_nonneg_left (htr_abs τ) (Nat.cast_nonneg _)).trans
      (Finset.le_sup' (fun _ : InfinitePlace F ↦ (N₁ : ℝ) * (2 * Real.sqrt c_max)) (Finset.mem_univ τ))
  have hnrd_bd (σ : F →+* ℂ) : ‖σ ((d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ'.val)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun τ : InfinitePlace F ↦ |realEmb τ ((d : F) ^ 2 * (N₁ : F) ^ 2)| * c_max) := by
    let τ := InfinitePlace.mk σ
    have hn : ‖σ ((d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ'.val)‖ =
        |realEmb τ ((d : F) ^ 2 * (N₁ : F) ^ 2)| * realEmb τ (D.nrd δ'.val) := by
      rw [map_mul, norm_mul]
      have h1 : ‖σ ((d : F) ^ 2 * (N₁ : F) ^ 2)‖ = |realEmb τ ((d : F) ^ 2 * (N₁ : F) ^ 2)| := by
        rw [show ‖σ ((d : F) ^ 2 * (N₁ : F) ^ 2)‖ = τ ((d : F) ^ 2 * (N₁ : F) ^ 2) from rfl,
          ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ), Real.norm_eq_abs]; rfl
      have h2_0 : ‖σ (D.nrd δ'.val)‖ = |realEmb τ (D.nrd δ'.val)| := by
        rw [show ‖σ (D.nrd δ'.val)‖ = τ (D.nrd δ'.val) from rfl,
          ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ), Real.norm_eq_abs]; rfl
      rw [h1, h2_0, abs_of_pos (hnrd_le τ).1]
    rw [hn]
    exact (mul_le_mul_of_nonneg_left (hnrd_le τ).2 (abs_nonneg _)).trans
      (Finset.le_sup' (fun τ : InfinitePlace F ↦ |realEmb τ ((d : F) ^ 2 * (N₁ : F) ^ 2)| * c_max)
        (Finset.mem_univ τ))
  refine ⟨((N₁ : F) * D.trd δ'.val, (d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ'.val),
    ⟨⟨htr_int, htr_bd⟩, ⟨hnrd_int, hnrd_bd⟩⟩, ?_⟩
  have hex : ∃ δ₀ : D.Carrierˣ, IsIndefElliptic D τ₀ δ₀ ∧
      (N₁ : F) * D.trd δ₀.val = (N₁ : F) * D.trd δ'.val ∧
      (d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ₀.val = (d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ'.val :=
    ⟨δ', hδ'_ell, rfl, rfl⟩
  dsimp only [pickConj]
  rw [show (if h : ∃ δ₀ : D.Carrierˣ, IsIndefElliptic D τ₀ δ₀ ∧
        (N₁ : F) * D.trd δ₀.val = (N₁ : F) * D.trd δ'.val ∧
        (d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ₀.val = (d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd δ'.val
      then ConjClasses.mk (QuotientGroup.mk h.choose) else ConjClasses.mk 1) =
      ConjClasses.mk (QuotientGroup.mk hex.choose) from by split_ifs; rfl]
  have htr_eq : D.trd hex.choose.val = D.trd δ'.val :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₁.ne') hex.choose_spec.2.1
  have hnrd_eq : D.nrd hex.choose.val = D.nrd δ'.val :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne hd0))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN₁.ne'))) hex.choose_spec.2.2
  obtain ⟨g, hg_conj⟩ := (indef_conj_iff_trd_nrd_eq D τ₀ hcurve hg
    (not_center_of_isIndefElliptic' D τ₀ hex.choose_spec.1)).mpr ⟨htr_eq, hnrd_eq⟩
  have hc_eq' : ConjClasses.mk (QuotientGroup.mk hex.choose : D.Carrierˣ ⧸ D.centerUnitsIn K) =
      ConjClasses.mk (QuotientGroup.mk δ') :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨QuotientGroup.mk g, by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hg_conj]⟩)
  have hmk_δ' : (QuotientGroup.mk δ' : D.Carrierˣ ⧸ D.centerUnitsIn K) = QuotientGroup.mk δ :=
    QuotientGroup.eq.mpr (by
      change δ'⁻¹ * δ ∈ D.centerUnitsIn K
      rw [show δ'⁻¹ * δ = z.1⁻¹ from by simp [δ', mul_assoc]]
      exact (D.centerUnitsIn K).inv_mem hz_in)
  dsimp only [δ] at hmk_δ' ⊢
  rw [hc_eq', hmk_δ', QuotientGroup.out_eq']
  exact Quotient.out_eq c

/-! === SPLIT MODULE BOUNDARY: `IndefTraceFormulaBijection.lean` === -/

def detSignD (D : QuatAlg F) (τ₀ : InfinitePlace F) : D.Carrierˣ →* ℤˣ where
  toFun g := if 0 < realEmb τ₀ (D.nrd g.val) then 1 else -1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h1 : realEmb τ₀ (D.nrd g₁.val) ≠ 0 := (map_ne_zero (realEmb τ₀)).mpr (unit_nrd_ne_zero D g₁)
    have h2 : realEmb τ₀ (D.nrd g₂.val) ≠ 0 := (map_ne_zero (realEmb τ₀)).mpr (unit_nrd_ne_zero D g₂)
    change (if 0 < realEmb τ₀ (D.nrd (g₁.val * g₂.val)) then (1 : ℤˣ) else -1) = _
    rw [map_mul, map_mul]
    by_cases p1 : 0 < realEmb τ₀ (D.nrd g₁.val) <;> by_cases p2 : 0 < realEmb τ₀ (D.nrd g₂.val)
    · simp [p1, p2, mul_pos p1 p2]
    · have n2 := lt_of_le_of_ne (not_lt.mp p2) h2
      simp [p1, p2, (mul_neg_of_pos_of_neg p1 n2).not_gt]
    · have n1 := lt_of_le_of_ne (not_lt.mp p1) h1
      simp [p1, p2, (mul_neg_of_neg_of_pos n1 p2).not_gt]
    · have n1 := lt_of_le_of_ne (not_lt.mp p1) h1
      have n2 := lt_of_le_of_ne (not_lt.mp p2) h2
      simp [p1, p2, mul_pos_of_neg_of_neg n1 n2]

omit [NumberField F] in
lemma detSignD_centerUnits (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {z : D.Carrierˣ} (hz : z ∈ D.centerUnits) : detSignD D τ₀ z = 1 := by
  obtain ⟨a, rfl⟩ := hz
  have hn : realEmb τ₀ (D.nrd (D.centerUnitsHom a).val) = (realEmb τ₀ (a : F)) ^ 2 := by
    simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
  have hp : 0 < realEmb τ₀ (D.nrd (D.centerUnitsHom a).val) := by
    rw [hn]; exact sq_pos_of_ne_zero ((map_ne_zero (realEmb τ₀)).mpr a.ne_zero)
  change (if 0 < realEmb τ₀ (D.nrd (D.centerUnitsHom a).val) then (1 : ℤˣ) else -1) = 1
  simp [hp]

lemma detSignD_surjective (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) :
    Function.Surjective (detSignD D τ₀) := by
  obtain ⟨τ₁, _, hram⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
  have hsp : 0 < realEmb τ₀ D.a ∨ 0 < realEmb τ₀ D.b := by
    simpa [D.isSplitAtInfPlace_iff τ₀] using hsplit
  have hex_neg : ∃ g₀ : D.Carrierˣ, realEmb τ₀ (D.nrd g₀.val) < 0 := by
    rcases hsp with ha | hb
    · let u := unitOfRamInfPlace D τ₁ hram (x := ⟨0, 1, 0, 0⟩) (by
        intro h; have := congrArg QuaternionAlgebra.imI h; simp at this)
      refine ⟨u, ?_⟩
      have hn : D.nrd u.val = -D.a := by simp [u, unitOfRamInfPlace, QuatAlg.nrd, quatNrd]
      rw [hn, map_neg]; exact neg_lt_zero.mpr ha
    · let u := unitOfRamInfPlace D τ₁ hram (x := ⟨0, 0, 1, 0⟩) (by
        intro h; have := congrArg QuaternionAlgebra.imJ h; simp at this)
      refine ⟨u, ?_⟩
      have hn : D.nrd u.val = -D.b := by simp [u, unitOfRamInfPlace, QuatAlg.nrd, quatNrd]
      rw [hn, map_neg]; exact neg_lt_zero.mpr hb
  obtain ⟨g₀, hg₀⟩ := hex_neg
  intro ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨g₀, ?_⟩
    change (if 0 < realEmb τ₀ (D.nrd g₀.val) then (1 : ℤˣ) else -1) = -1
    simp [hg₀.not_gt]

end Lib.HilbertGalois.ITF
