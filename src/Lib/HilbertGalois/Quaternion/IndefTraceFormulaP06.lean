module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP04
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP03
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP05
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma integral_indefBergmanDiagTerm_eq_tsum_orbits (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K)
    (μ : Measure UpperHalfPlane) [IsFiniteMeasure μ]
    (instMA : MulAction (indefProjGamma' D τ₀ K q.out) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) :
    let _ := instMA
    ∫ z : UpperHalfPlane,
        (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
          indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z) ∂μ =
      ∑' o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K),
        ∫ z : UpperHalfPlane,
          (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
              Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ = o},
            indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ := by
  have := countable_plusGroup_quot D τ₀ K
  obtain ⟨M_q, _, hM_q⟩ :=
    indefBergmanDiagTerm_norm_summable_bound D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q
  have hf_m (γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :
      Measurable (fun z : UpperHalfPlane ↦ indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z) := by
    have heq : (fun z : UpperHalfPlane ↦ indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z) =
        fun z ↦ (φ (q.out⁻¹ * D.diagEmb γ.out.1 * q.out) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.out.1) *
          (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
          (((realEmb τ₀ (D.nrd γ.out.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)) *
          bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.out.1) z :=
      funext fun z ↦ indefBergmanDiagTerm_eq_bergmanDiag1D D τ₀ hsplit w φ q.out γ.out z
    rw [heq]
    exact (continuous_const.mul (continuous_bergmanDiag1D (w.k τ₀) _)).measurable
  exact @integral_tsum_eq_tsum_orbits (indefProjGamma' D τ₀ K q.out)
    (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) _ instMA _ μ _
    (fun γ z ↦ indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z) hf_m M_q hM_q

omit [NumberField F] in
lemma toGL2Real_tr_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) :
    Matrix.trace (D.toGL2Real τ₀ hsplit γ).val = realEmb τ₀ (D.trd γ.val) := by
  let φ₀ := Classical.choice hsplit
  let x : D.atInfPlace τ₀ := quatMap (realEmb τ₀) γ.val
  have hx : φ₀ x = (D.toGL2Real τ₀ hsplit γ).val := rfl
  have h1 := algEquiv_det_eq_quatNrd' φ₀ (x + 1)
  have h0 := algEquiv_det_eq_quatNrd' φ₀ x
  have hdet_mat : (φ₀ (x + 1)).det = (φ₀ x).det + Matrix.trace (φ₀ x) + 1 := by
    rw [map_add, map_one, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
    ring
  have hdet_quat : quatNrd (x + 1) = quatNrd x + quatTrd x + 1 := by
    rcases x with ⟨r, i, j, k⟩
    simp [quatNrd, quatTrd]; ring
  rw [hdet_mat, hdet_quat, h0] at h1
  have htr_eq : Matrix.trace (φ₀ x) = quatTrd x := by linarith
  rw [← hx, htr_eq]
  simp [x, QuatAlg.trd, quatTrd, quatMap, map_ofNat]

lemma indefBergmanDiagTerm_stab_smul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q : D.QuatAdelic) (γ₀ : D.plusGroup τ₀)
    {s : indefProjGamma' D τ₀ K q}
    (hs : QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K) (s.out.1 * γ₀ * s.out.1⁻¹) =
      QuotientGroup.mk γ₀)
    (z : UpperHalfPlane) :
    indefBergmanDiagTerm D τ₀ hsplit w φ q γ₀ ((D.toGL2Real τ₀ hsplit s.out.1.1) • z) =
      indefBergmanDiagTerm D τ₀ hsplit w φ q γ₀ z := by
  have hz_mem : γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹) ∈ D.indefCenterUnitsIn τ₀ K :=
    QuotientGroup.eq.mp hs.symm
  obtain ⟨a, ha⟩ := hz_mem.1
  have hz_comm : ∀ u : D.plusGroup τ₀, u * (γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹)) =
      (γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹)) * u := fun u ↦ by
    apply Subtype.ext; apply Units.ext
    change u.1.val * (γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹)).1.val =
      (γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹)).1.val * u.1.val
    have ha' : (D.centerUnitsHom a).val = (γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹)).1.val :=
      congrArg Units.val ha
    rw [← ha']
    exact (Algebra.commutes a.val u.1.val).symm
  have hs_conj : s.out.1⁻¹ * γ₀ * s.out.1 = γ₀ * (γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹))⁻¹ := by
    let z_c := γ₀⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹)
    have hmul : s.out.1 * γ₀ * s.out.1⁻¹ = γ₀ * z_c := by simp [z_c]
    have hconj := congrArg (fun x ↦ s.out.1⁻¹ * x * s.out.1) hmul
    have hlhs : s.out.1⁻¹ * (s.out.1 * γ₀ * s.out.1⁻¹) * s.out.1 = γ₀ := by group
    have hrhs : s.out.1⁻¹ * (γ₀ * z_c) * s.out.1 = (s.out.1⁻¹ * γ₀ * s.out.1) * z_c := by
      calc s.out.1⁻¹ * (γ₀ * z_c) * s.out.1
          = (s.out.1⁻¹ * γ₀) * (z_c * s.out.1) := by group
        _ = (s.out.1⁻¹ * γ₀) * (s.out.1 * z_c) := by rw [← hz_comm s.out.1]
        _ = (s.out.1⁻¹ * γ₀ * s.out.1) * z_c := by group
    rw [hlhs, hrhs] at hconj
    exact eq_mul_inv_of_mul_eq hconj.symm
  have h1 := indefBergmanDiagTerm_conj_smul D τ₀ hsplit w K hφ q s.out.2
    (s.out.1⁻¹ * γ₀ * s.out.1) z
  have heq_γ : s.out.1 * (s.out.1⁻¹ * γ₀ * s.out.1) * s.out.1⁻¹ = γ₀ := by group
  rw [heq_γ] at h1
  rw [h1, hs_conj, indefBergmanDiagTerm_mul_center D τ₀ hsplit w K hZ hφ q γ₀
    ⟨_, (D.indefCenterUnitsIn τ₀ K).inv_mem hz_mem⟩ z]

def indefOrbitOrbEquiv {G X : Type*} [Group G] [MulAction G X] (x₀ : X) :
    (G ⧸ MulAction.stabilizer G x₀) ≃
      {x : X // Quotient.mk (MulAction.orbitRel G X) x = Quotient.mk (MulAction.orbitRel G X) x₀} :=
  Equiv.ofBijective
    (fun c ↦ ⟨c.out • x₀, Quotient.sound ⟨c.out, rfl⟩⟩)
    ⟨fun c₁ c₂ h ↦ by
        have h1 : c₁.out • x₀ = c₂.out • x₀ := congrArg Subtype.val h
        rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, eq_comm]
        apply QuotientGroup.eq.mpr
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        exact h1,
      fun ⟨γ, hγ⟩ ↦ by
        obtain ⟨δ, hδ⟩ := Quotient.exact hγ
        let c : G ⧸ MulAction.stabilizer G x₀ := QuotientGroup.mk δ
        have hs' : δ⁻¹ * c.out ∈ MulAction.stabilizer G x₀ :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
        refine ⟨c, Subtype.ext ?_⟩
        change c.out • x₀ = γ
        rw [show c.out = δ * (δ⁻¹ * c.out) by group, mul_smul,
          (MulAction.mem_stabilizer_iff).mp hs']
        exact hδ⟩

def indefSubgroupCosetEquiv {G : Type*} [Group G] (S₀ H : Subgroup G) (hS₀_le : S₀ ≤ H) :
    (G ⧸ S₀) ≃ (G ⧸ H) × (H ⧸ S₀.subgroupOf H) :=
  let π : G ⧸ S₀ → G ⧸ H := Quotient.map' id fun _ _ h ↦
    QuotientGroup.leftRel_apply.mpr (hS₀_le (QuotientGroup.leftRel_apply.mp h))
  { toFun c :=
      let qH := π c
      let h : H := ⟨qH.out⁻¹ * c.out, by
        have hq_eq : QuotientGroup.mk (s := H) qH.out = QuotientGroup.mk (s := H) c.out := by
          induction c using QuotientGroup.induction_on with | _ g =>
          change QuotientGroup.mk (s := H) (QuotientGroup.mk (s := H) g).out =
            QuotientGroup.mk (s := H) (QuotientGroup.mk (s := S₀) g).out
          rw [QuotientGroup.out_eq']
          exact QuotientGroup.eq.mpr (hS₀_le (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm))
        exact QuotientGroup.eq.mp hq_eq⟩
      (qH, QuotientGroup.mk h)
    invFun p := Quotient.liftOn' p.2 (fun h ↦ QuotientGroup.mk (p.1.out * h.1)) fun h₁ h₂ hh ↦ by
      apply QuotientGroup.eq.mpr
      have hm : h₁⁻¹ * h₂ ∈ S₀.subgroupOf H := QuotientGroup.leftRel_apply.mp hh
      change (p.1.out * h₁.1)⁻¹ * (p.1.out * h₂.1) ∈ S₀
      simpa [mul_assoc] using Subgroup.mem_subgroupOf.mp hm
    left_inv c := by
      induction hc : c using QuotientGroup.induction_on with | _ g =>
      dsimp only
      let qH := π (QuotientGroup.mk g)
      change QuotientGroup.mk (s := S₀) (qH.out * (qH.out⁻¹ * (QuotientGroup.mk (s := S₀) g).out)) =
        QuotientGroup.mk g
      rw [mul_inv_cancel_left, QuotientGroup.out_eq']
    right_inv p := by
      rcases p with ⟨qH, k⟩
      induction hk : k using QuotientGroup.induction_on with | _ h =>
      dsimp only
      let c' : G ⧸ S₀ := QuotientGroup.mk (qH.out * h.1)
      have hπ : π c' = qH := by
        change QuotientGroup.mk (s := H) (qH.out * h.1) = qH
        conv_rhs => rw [← QuotientGroup.out_eq' qH]
        apply QuotientGroup.eq.mpr
        have heq : (qH.out * h.1)⁻¹ * qH.out = h.1⁻¹ := by group
        rw [heq]; exact H.inv_mem h.2
      have hq_out : (π c').out = qH.out := congrArg Quotient.out hπ
      ext
      · exact hπ
      · apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf]
        change ((π c').out⁻¹ * c'.out)⁻¹ * h.1 ∈ S₀
        rw [hq_out]
        have hmem : c'.out⁻¹ * (qH.out * h.1) ∈ S₀ :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' c')
        simpa [mul_assoc] using hmem }

def indefSubgroupSplitEquiv {G : Type*} [Group G] (S₀ : Subgroup G) :
    (G ⧸ S₀) × S₀ ≃ G where
  toFun p := (p.1.out * p.2.1)⁻¹
  invFun δ :=
    let c : G ⧸ S₀ := QuotientGroup.mk δ⁻¹
    (c, ⟨c.out⁻¹ * δ⁻¹, QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩)
  left_inv p := by
    rcases p with ⟨c, s⟩
    dsimp only
    have hc_out : QuotientGroup.mk (s := S₀) ((c.out * s.1)⁻¹)⁻¹ = c := by
      rw [inv_inv]
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      apply QuotientGroup.eq.mpr
      have heq : (c.out * s.1)⁻¹ * c.out = s.1⁻¹ := by group
      rw [heq]; exact S₀.inv_mem s.2
    refine Prod.ext hc_out (Subtype.ext ?_)
    dsimp only
    rw [hc_out, inv_inv, inv_mul_cancel_left]
  right_inv δ := by dsimp only; rw [mul_inv_cancel_left, inv_inv]

lemma indef_orbit_tsum_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K)
    (γ₀ : D.plusGroup τ₀)
    (instConj : MulAction (indefProjGamma' D τ₀ K q.out) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (hinst_eq : instConj = indefProjGammaConjAction D τ₀ K q.out)
    (S₀ : Subgroup (indefProjGamma' D τ₀ K q.out))
    (hS₀_le : S₀ ≤ @MulAction.stabilizer _ _ _ instConj (QuotientGroup.mk γ₀))
    (hfin_idx : Finite (@MulAction.stabilizer _ _ _ instConj (QuotientGroup.mk γ₀) ⧸ S₀.subgroupOf _))
    (F_dom : UpperHalfPlane → ℂ)
    (hF_sum : ∀ z : UpperHalfPlane,
      Summable (fun s : S₀ ↦ ‖F_dom ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ∧
      (∑' s : S₀, ‖F_dom ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ≤
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z‖ ∧
      (∑' s : S₀, F_dom ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)) =
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z)
    (z : UpperHalfPlane) :
    let _ := instConj
    let H := MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
    (∑' δ : indefProjGamma' D τ₀ K q.out,
        ((Nat.card (H ⧸ S₀.subgroupOf H) : ℂ)⁻¹ *
          F_dom ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z))) =
      ∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
          Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
              (QuotientGroup.mk γ₀)},
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z := by
  subst hinst_eq
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  let Γ_q := indefProjGamma' D τ₀ K q.out
  let G_q := D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K
  let x₀ : G_q := QuotientGroup.mk γ₀
  let o : MulAction.orbitRel.Quotient Γ_q G_q := Quotient.mk (MulAction.orbitRel Γ_q G_q) x₀
  let H : Subgroup Γ_q := MulAction.stabilizer Γ_q x₀
  let d : ℕ := Nat.card (H ⧸ S₀.subgroupOf H)
  have _ : Finite (H ⧸ S₀.subgroupOf H) := hfin_idx
  let _ : Fintype (H ⧸ S₀.subgroupOf H) := Fintype.ofFinite _
  have hd_pos : 0 < d := Nat.card_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let G : UpperHalfPlane → ℂ := fun w' ↦ (d : ℂ)⁻¹ * F_dom w'
  have hF_sum' (w' : UpperHalfPlane) :
      Summable (fun s : S₀ ↦ ‖F_dom (s.1 • w')‖) ∧
      (∑' s : S₀, ‖F_dom (s.1 • w')‖) ≤ ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ w'‖ ∧
      (∑' s : S₀, F_dom (s.1 • w')) = indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ w' := by
    simpa [indefProjGamma_smul_out'] using hF_sum w'
  obtain ⟨M_q, _, hM_q⟩ :=
    indefBergmanDiagTerm_norm_summable_bound D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q
  have hsmul_eq (δ : Γ_q) : (D.toGL2Real τ₀ hsplit δ.out.1.1) • z = δ • z :=
    (indefProjGamma_smul_out' D τ₀ hsplit K q.out δ z).symm
  change (∑' δ : Γ_q, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) = _
  simp_rw [hsmul_eq]
  let f₀ : UpperHalfPlane → ℂ := fun z' ↦ indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z'
  have hterm_orb (δ : Γ_q) (z' : UpperHalfPlane) :
      indefBergmanDiagTerm D τ₀ hsplit w φ q.out (δ • x₀).out (δ • z') = f₀ z' := by
    rw [indefBergmanDiagTerm_pGamma_smul D τ₀ hsplit w K hZ hφ q.out δ x₀ z']
    obtain ⟨z_c, hz_c⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K) γ₀
    exact hz_c ▸ indefBergmanDiagTerm_mul_center D τ₀ hsplit w K hZ hφ q.out γ₀ z_c z'
  have hterm_inv (δ : Γ_q) :
      indefBergmanDiagTerm D τ₀ hsplit w φ q.out (δ • x₀).out z = f₀ (δ⁻¹ • z) := by
    have hz' : δ • (δ⁻¹ • z) = z := smul_inv_smul δ z
    conv_lhs => rw [← hz']
    exact hterm_orb δ (δ⁻¹ • z)
  let e_orb_H := indefOrbitOrbEquiv (G := Γ_q) x₀
  have hsumm_orb_norm : Summable fun c : Γ_q ⧸ H ↦ ‖f₀ (c.out⁻¹ • z)‖ := by
    have hs1 := (hM_q z).1.subtype (fun γ : G_q ↦ Quotient.mk (MulAction.orbitRel Γ_q G_q) γ = o)
    have hs2 := e_orb_H.summable_iff.mpr hs1
    refine hs2.congr fun c ↦ ?_
    change ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (c.out • x₀).out z‖ = ‖f₀ (c.out⁻¹ • z)‖
    rw [hterm_inv c.out]
  have hinv_H (c : Γ_q) (h : H) (z' : UpperHalfPlane) : f₀ ((c * h.1)⁻¹ • z') = f₀ (c⁻¹ • z') := by
    rw [mul_inv_rev, mul_smul, indefProjGamma_smul_out']
    have hconj_eq : QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K)
        ((h.1⁻¹).out.1 * γ₀ * (h.1⁻¹).out.1⁻¹) = QuotientGroup.mk γ₀ := by
      have hmem := (MulAction.mem_stabilizer_iff).mp (H.inv_mem h.2)
      conv_lhs at hmem => arg 1; rw [← QuotientGroup.out_eq' h.1⁻¹]
      exact hmem
    exact indefBergmanDiagTerm_stab_smul D τ₀ hsplit w K hZ hφ q.out γ₀ hconj_eq (c⁻¹ • z')
  let e_cos := indefSubgroupCosetEquiv S₀ H hS₀_le
  have hf₀_cos (p : (Γ_q ⧸ H) × (H ⧸ S₀.subgroupOf H)) :
      f₀ ((e_cos.symm p).out⁻¹ • z) = f₀ (p.1.out⁻¹ • z) := by
    rcases p with ⟨qH, k⟩
    induction hk : k using QuotientGroup.induction_on with | _ h =>
    let c' : Γ_q ⧸ S₀ := QuotientGroup.mk (qH.out * h.1)
    have he_eq : e_cos.symm (qH, QuotientGroup.mk h) = c' := rfl
    have h_in_S₀ : c'.out⁻¹ * (qH.out * h.1) ∈ S₀ :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' c')
    have h1 : c'.out = qH.out * (h.1 * (c'.out⁻¹ * (qH.out * h.1))⁻¹) := by group
    rw [he_eq, h1]
    exact hinv_H qH.out ⟨_, H.mul_mem h.2 (hS₀_le (S₀.inv_mem h_in_S₀))⟩ z
  have hsumm_S₀_norm : Summable fun c : Γ_q ⧸ S₀ ↦ ‖f₀ (c.out⁻¹ • z)‖ := by
    rw [← e_cos.symm.summable_iff]
    have hprod : Summable fun p : (Γ_q ⧸ H) × (H ⧸ S₀.subgroupOf H) ↦ ‖f₀ (p.1.out⁻¹ • z)‖ := by
      refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      refine (hsumm_orb_norm.mul_right (Fintype.card (H ⧸ S₀.subgroupOf H) : ℝ)).congr fun qH ↦ ?_
      dsimp only; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact hprod.congr fun p ↦ by dsimp only [Function.comp_def]; rw [hf₀_cos p]
  let e_split := indefSubgroupSplitEquiv S₀
  have he_split_apply (c : Γ_q ⧸ S₀) (s : S₀) : e_split (c, s) = (c.out * s.1)⁻¹ := rfl
  have hrow_norm (c : Γ_q ⧸ S₀) :
      Summable (fun s : S₀ ↦ ‖G ((e_split (c, s)) • z)‖) ∧
      (∑' s : S₀, ‖G ((e_split (c, s)) • z)‖) ≤ (d : ℝ)⁻¹ * ‖f₀ (c.out⁻¹ • z)‖ := by
    have heq_smul (s : S₀) : (e_split (c, s)) • z = s.1⁻¹ • (c.out⁻¹ • z) := by
      rw [he_split_apply, mul_inv_rev, mul_smul]
    have hss := (hF_sum' (c.out⁻¹ • z)).1.comp_injective (inv_injective : Function.Injective (Inv.inv : S₀ → S₀))
    refine ⟨(hss.mul_left ‖(d : ℂ)⁻¹‖).congr fun s ↦ by
      simp [G, heq_smul], ?_⟩
    calc ∑' s : S₀, ‖G ((e_split (c, s)) • z)‖
        = ‖(d : ℂ)⁻¹‖ * ∑' s : S₀, ‖F_dom (s.1⁻¹ • (c.out⁻¹ • z))‖ := by
          simp_rw [G, heq_smul, norm_mul]; exact tsum_mul_left
      _ = (d : ℝ)⁻¹ * ∑' s : S₀, ‖F_dom (s.1 • (c.out⁻¹ • z))‖ := by
          rw [norm_inv, Complex.norm_natCast]
          congr 1; exact (Equiv.inv S₀).tsum_eq (fun s ↦ ‖F_dom (s.1 • (c.out⁻¹ • z))‖)
      _ ≤ (d : ℝ)⁻¹ * ‖f₀ (c.out⁻¹ • z)‖ :=
          mul_le_mul_of_nonneg_left (hF_sum' (c.out⁻¹ • z)).2.1 (by positivity)
  have hsumm_prod_norm : Summable fun p : (Γ_q ⧸ S₀) × S₀ ↦ ‖G ((e_split p) • z)‖ :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun c ↦ (hrow_norm c).1, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun c ↦ (hrow_norm c).2) (hsumm_S₀_norm.mul_left _)⟩
  have hsumm_prod : Summable fun p : (Γ_q ⧸ S₀) × S₀ ↦ G ((e_split p) • z) :=
    hsumm_prod_norm.of_norm
  rw [← e_split.tsum_eq (fun δ ↦ G (δ • z)), hsumm_prod.tsum_prod' (fun c ↦ (hrow_norm c).1.of_norm)]
  have hinner (c : Γ_q ⧸ S₀) :
      (∑' s : S₀, G ((e_split (c, s)) • z)) = (d : ℂ)⁻¹ * f₀ (c.out⁻¹ • z) := by
    have heq_smul (s : S₀) : (e_split (c, s)) • z = s.1⁻¹ • (c.out⁻¹ • z) := by
      rw [he_split_apply, mul_inv_rev, mul_smul]
    simp_rw [G, heq_smul]
    have hinv_tsum : (∑' s : S₀, F_dom (s.1⁻¹ • (c.out⁻¹ • z))) =
        ∑' s : S₀, F_dom (s.1 • (c.out⁻¹ • z)) :=
      (Equiv.inv S₀).tsum_eq (fun s ↦ F_dom (s.1 • (c.out⁻¹ • z)))
    rw [tsum_mul_left, hinv_tsum, (hF_sum' (c.out⁻¹ • z)).2.2]
  simp_rw [hinner, tsum_mul_left]
  rw [← e_cos.symm.tsum_eq (fun c ↦ f₀ (c.out⁻¹ • z))]
  have hsumm_cos : Summable fun p : (Γ_q ⧸ H) × (H ⧸ S₀.subgroupOf H) ↦
      f₀ ((e_cos.symm p).out⁻¹ • z) :=
    (e_cos.symm.summable_iff.mpr hsumm_S₀_norm).of_norm
  rw [hsumm_cos.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  have hfib_sum (qH : Γ_q ⧸ H) :
      (∑' k : H ⧸ S₀.subgroupOf H, f₀ ((e_cos.symm (qH, k)).out⁻¹ • z)) =
        (d : ℂ) * f₀ (qH.out⁻¹ • z) := by
    have heq_k (k : H ⧸ S₀.subgroupOf H) :
        f₀ ((e_cos.symm (qH, k)).out⁻¹ • z) = f₀ (qH.out⁻¹ • z) := hf₀_cos (qH, k)
    simp_rw [heq_k, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]; rfl
  simp_rw [hfib_sum, tsum_mul_left]
  rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul, ← e_orb_H.tsum_eq]
  refine tsum_congr fun qH ↦ ?_
  change f₀ (qH.out⁻¹ • z) = indefBergmanDiagTerm D τ₀ hsplit w φ q.out (qH.out • x₀).out z
  exact (hterm_inv qH.out).symm

end Lib.HilbertGalois.ITF
