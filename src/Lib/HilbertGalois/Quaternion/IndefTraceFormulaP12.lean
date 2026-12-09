module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP04
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP02
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP07
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP11
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Order.CompletePartialOrder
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

lemma finite_indefProjGamma_elliptic_stabilizer (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) (γ₀ : D.plusGroup τ₀) (hγ₀_ell : IsIndefElliptic D τ₀ γ₀.1)
    (instConj : MulAction (indefProjGamma' D τ₀ K q.out) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (hinstConj : instConj = indefProjGammaConjAction D τ₀ K q.out) :
    let _ := instConj
    Finite (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) := by
  subst hinstConj
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  have hM_det : 0 < ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ) := by
    rw [toGL2Real_det_eq]; exact γ₀.2
  have hM_tr : (Matrix.trace (D.toGL2Real τ₀ hsplit γ₀.1).val) ^ 2 <
      4 * ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ) := by
    rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact hγ₀_ell
  let z₀ : UpperHalfPlane := realEllFixedPoint hM_det hM_tr
  have hfix : ∀ s ∈ MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K), s • z₀ = z₀ := by
    intro s hs
    have hsm := (MulAction.mem_stabilizer_iff).mp hs
    conv_lhs at hsm => arg 1; rw [← QuotientGroup.out_eq' s]
    have hz_mem : γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹) ∈ D.indefCenterUnitsIn τ₀ K :=
      QuotientGroup.eq.mp hsm.symm
    obtain ⟨a, ha⟩ := hz_mem.1
    have ha' : s.out.1.1 * γ₀.1 * s.out.1.1⁻¹ = γ₀.1 * D.centerUnitsHom a := by
      have h1 : γ₀.1⁻¹ * (s.out.1.1 * γ₀.1 * s.out.1.1⁻¹) = D.centerUnitsHom a := ha.symm
      rw [← h1, mul_inv_cancel_left]
    have hs_smul : D.toGL2Real τ₀ hsplit s.out.1.1 • z₀ = s • z₀ :=
      (indefProjGamma_smul_out' D τ₀ hsplit K q.out s z₀).symm
    rw [← hs_smul]
    refine realEllFixedPoint_unique hM_det hM_tr ?_
    calc D.toGL2Real τ₀ hsplit γ₀.1 • (D.toGL2Real τ₀ hsplit s.out.1.1 • z₀)
        = (D.toGL2Real τ₀ hsplit γ₀.1 * D.toGL2Real τ₀ hsplit (D.centerUnitsHom a)) •
            (D.toGL2Real τ₀ hsplit s.out.1.1 • z₀) := by
          rw [mul_smul, toGL2Real_centerUnits', UpperHalfPlane.glScalar_smul]
      _ = D.toGL2Real τ₀ hsplit (γ₀.1 * D.centerUnitsHom a) •
            (D.toGL2Real τ₀ hsplit s.out.1.1 • z₀) := by rw [← map_mul]
      _ = D.toGL2Real τ₀ hsplit (s.out.1.1 * γ₀.1 * s.out.1.1⁻¹) •
            (D.toGL2Real τ₀ hsplit s.out.1.1 • z₀) := by rw [ha']
      _ = D.toGL2Real τ₀ hsplit s.out.1.1 • (D.toGL2Real τ₀ hsplit γ₀.1 • z₀) := by
          simp only [map_mul, map_inv, ← mul_smul]; group
      _ = D.toGL2Real τ₀ hsplit s.out.1.1 • z₀ := by rw [realEllFixedPoint_smul hM_det hM_tr]
  have hfin := finite_indefProjGamma_inter_compact' D τ₀ hsplit hcurve hg K hopen hcpt q
    (isCompact_singleton (x := z₀)) (isCompact_singleton (x := z₀))
  let _ := hfin.to_subtype
  exact Finite.of_injective
    (fun s : MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ↦
      (⟨s.1, z₀, Set.mem_singleton z₀, hfix s.1 s.2⟩ :
        {δ : indefProjGamma' D τ₀ K q.out //
          ∃ z ∈ ({z₀} : Set UpperHalfPlane), δ • z ∈ ({z₀} : Set UpperHalfPlane)}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

lemma orbit_integral_eq_elliptic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K)
    (μ : Measure UpperHalfPlane)
    (hunfold : ∀ G : UpperHalfPlane → ℂ, Integrable G volume →
      ∫ z : UpperHalfPlane,
        (∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ =
        ∫ z : UpperHalfPlane, G z ∂volume)
    (γ₀ : D.plusGroup τ₀) (hγ₀_ell : IsIndefElliptic D τ₀ γ₀.1)
    (instConj : MulAction (indefProjGamma' D τ₀ K q.out) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (hinst_eq : instConj = indefProjGammaConjAction D τ₀ K q.out) :
    let _ := instConj
    let H := MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
    let s₀ : ℝ := if 0 < (D.toGL2Real τ₀ hsplit γ₀.1).1 1 0 then 1 else -1
    ∫ z : UpperHalfPlane,
        (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
              Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
                (QuotientGroup.mk γ₀)},
          indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ =
      (Nat.card H : ℂ)⁻¹ *
        (φ (q.out⁻¹ * D.diagEmb γ₀.1 * q.out) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀.1) *
          (((realEmb τ₀ (D.nrd γ₀.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
          ellOrbital1D (w.k τ₀) (s₀ * indefEllAngle D τ₀ γ₀.1)) := by
  subst hinst_eq
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  let Γ_q := indefProjGamma' D τ₀ K q.out
  let H := MulAction.stabilizer Γ_q (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
  have hfin_H : Finite H :=
    finite_indefProjGamma_elliptic_stabilizer D τ₀ hsplit hcurve hg K hopen hcpt q γ₀ hγ₀_ell
      (indefProjGammaConjAction D τ₀ K q.out) rfl
  have hM_det : 0 < ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ) := by
    rw [toGL2Real_det_eq]; exact γ₀.2
  have hM_tr : (Matrix.trace (D.toGL2Real τ₀ hsplit γ₀.1).val) ^ 2 <
      4 * ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ) := by
    rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact hγ₀_ell
  obtain ⟨hB_int, hB_eq⟩ := bergmanDiag1D_elliptic_integral hw₀ hM_det hM_tr
  let C_ell : ℂ :=
    φ (q.out⁻¹ * D.diagEmb γ₀.1 * q.out) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀.1) *
      (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
      (((realEmb τ₀ (D.nrd γ₀.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)
  let f₀ : UpperHalfPlane → ℂ := fun z ↦ indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z
  have hf₀_eq : f₀ = fun z ↦ C_ell * bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ₀.1) z :=
    funext fun z ↦ indefBergmanDiagTerm_eq_bergmanDiag1D D τ₀ hsplit w φ q.out γ₀ z
  have hf₀_int : Integrable f₀ volume := hf₀_eq ▸ hB_int.const_mul C_ell
  have hF_sum (z : UpperHalfPlane) :
      Summable (fun s : (⊥ : Subgroup Γ_q) ↦ ‖f₀ ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ∧
      (∑' s : (⊥ : Subgroup Γ_q), ‖f₀ ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ≤ ‖f₀ z‖ ∧
      (∑' s : (⊥ : Subgroup Γ_q), f₀ ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)) = f₀ z := by
    have hsmul1 (s : (⊥ : Subgroup Γ_q)) : (D.toGL2Real τ₀ hsplit s.1.out.1.1) • z = z := by
      have hs1 : s.1 = 1 := s.2
      rw [← indefProjGamma_smul_out' D τ₀ hsplit K q.out s.1 z, hs1, one_smul]
    simp_rw [hsmul1]
    exact ⟨(hasSum_fintype _).summable, by simp [tsum_fintype], by simp [tsum_fintype]⟩
  have hsub_bot : (⊥ : Subgroup Γ_q).subgroupOf H = ⊥ := by ext; simp
  have hfin_bot : Finite (H ⧸ (⊥ : Subgroup Γ_q).subgroupOf H) := by
    rw [hsub_bot]; exact Finite.of_equiv H QuotientGroup.quotientBot.symm.toEquiv
  have hcard_bot : Nat.card (H ⧸ (⊥ : Subgroup Γ_q).subgroupOf H) = Nat.card H := by
    rw [hsub_bot]; exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
  dsimp only
  rw [indef_orbit_unfold_integral D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q μ
    hunfold γ₀ (indefProjGammaConjAction D τ₀ K q.out) rfl (⊥ : Subgroup Γ_q) bot_le hfin_bot
    f₀ hf₀_int hF_sum, hcard_bot, hf₀_eq, integral_const_mul]
  have hθ_eq : Real.arccos (Matrix.trace (D.toGL2Real τ₀ hsplit γ₀.1).val /
      (2 * Real.sqrt ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ))) = indefEllAngle D τ₀ γ₀.1 := by
    simp only [indefEllAngle, toGL2Real_tr_eq, toGL2Real_det_eq]
  rw [hθ_eq] at hB_eq
  dsimp only [C_ell]
  calc (Nat.card H : ℂ)⁻¹ * ((φ (q.out⁻¹ * D.diagEmb γ₀.1 * q.out) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀.1) *
          (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
          (((realEmb τ₀ (D.nrd γ₀.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)) *
          ∫ z, bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ₀.1) z ∂volume)
      = (Nat.card H : ℂ)⁻¹ * (φ (q.out⁻¹ * D.diagEmb γ₀.1 * q.out) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀.1) *
          (((realEmb τ₀ (D.nrd γ₀.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
          (((((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
            ∫ z, bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ₀.1) z ∂volume)) := by
        push_cast; ring
    _ = _ := by rw [hB_eq]

/-! === SPLIT MODULE BOUNDARY: `IndefTraceFormulaSupport.lean` === -/

omit [NumberField F] [IsTotallyReal F] in
lemma unit_nrd_ne_zero (D : QuatAlg F) (g : D.Carrierˣ) : D.nrd g.val ≠ 0 := by
  intro h0
  have h1 : D.nrd g.val * D.nrd g.inv = D.nrd (1 : D.Carrier) := by
    rw [← map_mul, g.val_inv]
  rw [h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

omit [IsTotallyReal F] in
lemma exists_centerUnitsIn_pow (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : (𝓞 F)ˣ,
      D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m)) ∈ D.centerUnitsIn K := by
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
  refine ⟨m, Fintype.card_pos, fun a ↦ ⟨⟨_, rfl⟩, ?_⟩⟩
  have ha_off : New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a) ∈ U_off := by
    rw [New.mem_idelesUnitOff]; intro v _
    have hle1 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) ≤ 1 := by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô a.val) v
    have hle2 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a⁻¹)).val v) ≤ 1 := by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô (a⁻¹).val) v
    rw [map_inv, map_inv, coe_units_inv_apply, map_inv₀] at hle2
    have hv_pos : 0 ≤ Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) :=
      zero_le
    exact le_antisymm hle1 (by simpa [mul_inv_cancel₀ (valued_coe_units_apply_ne_zero _ v)] using
      mul_le_mul_of_nonneg_left hle2 hv_pos)
  have hpow := pow_card_eq_one (x := (QuotientGroup.mk ⟨_, ha_off⟩ : U_off ⧸ (K.comap i_ad).subgroupOf U_off))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
  have heq1 : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) =
      i_ad (New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) := by
    apply Units.ext; apply QuaternionAlgebra.ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap, i_ad]
  change D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) ∈ K
  rw [map_pow, map_pow, map_pow, heq1, ← map_pow]; exact hpow

lemma exists_balanced_rep_quat (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) :
    ∃ c_bal : ℝ, 0 < c_bal ∧ ∀ δ : D.plusGroup τ₀, ∃ z ∈ D.indefCenterUnitsIn τ₀ K,
      (∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd (δ * z).1.val) ∧
        realEmb τ (D.nrd (δ * z).1.val) ≤
          c_bal * (|(Algebra.norm ℚ (D.nrd (δ * z).1.val) : ℝ)|) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)) := by
  obtain ⟨m, hm_pos, hpow_mem⟩ := exists_centerUnitsIn_pow D K hopen
  obtain ⟨c_dir, hc_dir, hbal⟩ := Lib.HilbertModularForms.exists_totallyPositiveUnit_balance F
  let n_inf : ℕ := Fintype.card (InfinitePlace F)
  have hn_pos : 0 < n_inf := Fintype.card_pos
  let c_bal : ℝ := (c_dir ^ (2 * m)) ^ (-((n_inf : ℤ) - 1))
  refine ⟨c_bal, by positivity, fun δ ↦ ?_⟩
  have hnrd_pos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd δ.1.val) := by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ δ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) δ.1.ne_zero
  let N_δ : ℝ := ∏ τ : InfinitePlace F, realEmb τ (D.nrd δ.1.val)
  have hN_pos : 0 < N_δ := Finset.prod_pos fun τ _ ↦ hnrd_pos τ
  obtain ⟨ε, -, hε_bal⟩ := hbal (fun τ ↦ (realEmb τ (D.nrd δ.1.val)) ^ (1 / (2 * (m : ℝ))))
    fun τ ↦ Real.rpow_pos_of_pos (hnrd_pos τ) _
  let z_ε : D.Carrierˣ := D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (ε ^ m))
  have hn_z : D.nrd z_ε.val = ((ε : 𝓞 F) : F) ^ (2 * m) := by
    simp [z_ε, QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq, pow_mul, Units.val_pow_eq_pow_val, map_pow]
  have hz_pos : z_ε ∈ D.plusGroup τ₀ := by
    change 0 < realEmb τ₀ (D.nrd z_ε.val)
    rw [hn_z, map_pow, mul_comm 2 m, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero m ((map_ne_zero (realEmb τ₀)).mpr
      ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (Units.ne_zero ε))))
  have hz_in : (⟨z_ε, hz_pos⟩ : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K := hpow_mem ε
  have hnrd_δz (v : InfinitePlace F) : realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) =
      (realEmb v ((ε : 𝓞 F) : F)) ^ (2 * m) * realEmb v (D.nrd δ.1.val) := by
    change realEmb v (D.nrd (δ.1.val * z_ε.val)) = _
    rw [map_mul, map_mul, hn_z, map_pow, mul_comm]
  have hpos_δz (v : InfinitePlace F) : 0 < realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) := by
    rw [hnrd_δz]
    have hne : realEmb v ((ε : 𝓞 F) : F) ≠ 0 :=
      (map_ne_zero (realEmb v)).mpr ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (Units.ne_zero ε))
    exact mul_pos (pow_pos (sq_pos_of_ne_zero hne) m |>.trans_eq (by rw [← pow_mul, mul_comm]))
      (hnrd_pos v)
  refine ⟨⟨z_ε, hz_pos⟩, hz_in, fun τ ↦ ⟨hpos_δz τ, ?_⟩⟩
  have hprod_y : (∏ v : InfinitePlace F, (realEmb v (D.nrd δ.1.val)) ^ (1 / (2 * (m : ℝ)))) ^
      (1 / (n_inf : ℝ)) = N_δ ^ ((n_inf : ℝ)⁻¹ / (2 * (m : ℝ))) := by
    rw [← prod_rpow_eq Finset.univ (fun v ↦ realEmb v (D.nrd δ.1.val)) (fun v _ ↦ (hnrd_pos v).le),
      ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hlb (v : InfinitePlace F) :
      c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹) ≤ realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) := by
    have h1 := hε_bal v
    rw [hprod_y] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 (2 * m)
    have hlhs : (c_dir * N_δ ^ ((n_inf : ℝ)⁻¹ / (2 * (m : ℝ)))) ^ (2 * m) =
        c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹) := by
      rw [mul_pow, ← Real.rpow_natCast (N_δ ^ _), ← Real.rpow_mul hN_pos.le,
        show ((n_inf : ℝ)⁻¹ / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = (n_inf : ℝ)⁻¹ by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']]
    have hrhs : (realEmb v ((ε : 𝓞 F) : F) *
          (realEmb v (D.nrd δ.1.val)) ^ (1 / (2 * (m : ℝ)))) ^ (2 * m) =
        realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) := by
      rw [mul_pow, ← Real.rpow_natCast ((realEmb v (D.nrd δ.1.val)) ^ _),
        ← Real.rpow_mul (hnrd_pos v).le,
        show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne'],
        Real.rpow_one, hnrd_δz v]
    rw [hlhs, hrhs] at h2
    exact h2
  have hprod_δz : ∏ v : InfinitePlace F, realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) = N_δ := by
    simp_rw [hnrd_δz, Finset.prod_mul_distrib, Finset.prod_pow]
    have heps : ∏ v : InfinitePlace F, realEmb v ((ε : 𝓞 F) : F) =
        (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) := prod_realEmb_eq_norm' _
    have h1 : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) = ((Algebra.norm ℤ (ε : 𝓞 F) : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int (K := F) (ε : 𝓞 F)).symm
    rw [heps, h1]
    rcases Int.isUnit_iff.mp ((Units.isUnit ε).map (Algebra.norm ℤ)) with h2 | h2
    · rw [h2]; simp [N_δ]
    · rw [h2]; simp [pow_mul, N_δ]
  have hsplit_p := Finset.mul_prod_erase Finset.univ
    (fun v ↦ realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val)) (Finset.mem_univ τ)
  rw [hprod_δz] at hsplit_p
  have hprod_other : (c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹)) ^ (n_inf - 1) ≤
      ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) := by
    calc (c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹)) ^ (n_inf - 1)
        = ∏ _v ∈ Finset.univ.erase τ, c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
      _ ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ hlb v
  have hpos_other : 0 < (c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹)) ^ (n_inf - 1) := by positivity
  calc realEmb τ (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val)
      = N_δ / ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) :=
        eq_div_of_mul_eq (Finset.prod_pos fun v _ ↦ hpos_δz v).ne' hsplit_p
    _ ≤ N_δ / (c_dir ^ (2 * m) * N_δ ^ ((n_inf : ℝ)⁻¹)) ^ (n_inf - 1) :=
        div_le_div_of_nonneg_left hN_pos.le hpos_other hprod_other
    _ = ((c_dir ^ (2 * m)) ^ (n_inf - 1))⁻¹ * (N_δ / (N_δ ^ ((n_inf : ℝ)⁻¹)) ^ (n_inf - 1)) := by
        rw [mul_pow]; ring
    _ = c_bal * N_δ ^ ((n_inf : ℝ)⁻¹) := by
        congr 1
        · dsimp [c_bal]; rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
        · rw [← Real.rpow_natCast (N_δ ^ _), ← Real.rpow_mul hN_pos.le]
          conv_lhs => arg 1; rw [← Real.rpow_one N_δ]
          rw [← Real.rpow_sub hN_pos]
          congr 1
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
          field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']; ring
    _ = c_bal * (|(Algebra.norm ℚ (D.nrd (δ * ⟨z_ε, hz_pos⟩).1.val) : ℝ)|) ^ ((n_inf : ℝ)⁻¹) := by
        congr 1; rw [← prod_realEmb_eq_norm', hprod_δz, abs_of_pos hN_pos]

end Lib.HilbertGalois.ITF
