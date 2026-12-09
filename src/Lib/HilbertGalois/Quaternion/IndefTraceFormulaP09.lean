module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP08
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP02
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP07
import Lib.Speed

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exists_hyperbolic_S0_and_psi (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) (γ₀ : D.plusGroup τ₀)
    (hγ₀_nc : γ₀.1 ∉ D.centerUnits) (hγ₀_nh : ¬ IsIndefElliptic D τ₀ γ₀.1) :
    Nonempty (HypS0Data D τ₀ hsplit K q γ₀) := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  let Γ_q := indefProjGamma' D τ₀ K q.out
  let G_q := D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K
  let H : Subgroup Γ_q := MulAction.stabilizer Γ_q (QuotientGroup.mk γ₀ : G_q)
  have htrich := indef_trichotomy D τ₀ hcurve hg γ₀
  have hhyp : 4 * realEmb τ₀ (D.nrd γ₀.1.val) < (realEmb τ₀ (D.trd γ₀.1.val)) ^ 2 := by
    rcases htrich with h1 | h2 | h3
    · exact absurd h1 hγ₀_nc
    · exact absurd h2 hγ₀_nh
    · exact h3
  have hg₀_det : 0 < ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ) := by
    rw [toGL2Real_det_eq]; exact γ₀.2
  have hg₀_hyp : 4 * ((D.toGL2Real τ₀ hsplit γ₀.1).det : ℝ) <
      (Matrix.trace (D.toGL2Real τ₀ hsplit γ₀.1).val) ^ 2 := by
    rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact hhyp
  obtain ⟨h, a, b, ha, hb, hh_det, hab_pos, hab_ne, hconj⟩ :=
    exists_gl2Pos_conj_diag hg₀_det hg₀_hyp
  have hcenter_pos (u : Fˣ) : 0 < realEmb τ₀ (D.nrd (D.centerUnitsHom u).val) := by
    change 0 < realEmb τ₀ (D.nrd (algebraMap F D.Carrier u.val))
    rw [show D.nrd (algebraMap F D.Carrier u.val) = (u : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq],
      map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero _).mpr u.ne_zero)
  have hconj_mk (s : H) : ∃ u : Fˣ, u ^ 2 = 1 ∧
      s.1.out.1 * γ₀ * s.1.out.1⁻¹ = ⟨D.centerUnitsHom u, hcenter_pos u⟩ * γ₀ := by
    have hs' : QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K)
        (s.1.out.1 * γ₀ * s.1.out.1⁻¹) = QuotientGroup.mk γ₀ := by
      have h1 := s.2
      rw [MulAction.mem_stabilizer_iff] at h1
      conv_lhs at h1 => arg 1; rw [← QuotientGroup.out_eq' s.1]
      exact h1
    have hmem : γ₀⁻¹ * (s.1.out.1 * γ₀ * s.1.out.1⁻¹) ∈ D.indefCenterUnitsIn τ₀ K :=
      QuotientGroup.eq.mp hs'.symm
    obtain ⟨u, hu⟩ := hmem.1
    have hmul : s.1.out.1 * γ₀ * s.1.out.1⁻¹ = ⟨D.centerUnitsHom u, hcenter_pos u⟩ * γ₀ := by
      apply Subtype.ext; apply Units.ext
      have hcomm : (D.centerUnitsHom u).val * γ₀.1.val = γ₀.1.val * (D.centerUnitsHom u).val :=
        Algebra.commutes u.val γ₀.1.val
      have hu' : (D.centerUnitsHom u).val = (γ₀⁻¹ * (s.1.out.1 * γ₀ * s.1.out.1⁻¹)).1.val :=
        congrArg Units.val hu
      change (s.1.out.1.1 * γ₀.1 * s.1.out.1.1⁻¹).val = (D.centerUnitsHom u).val * γ₀.1.val
      rw [hcomm, hu']
      have h1 : γ₀ * (γ₀⁻¹ * (s.1.out.1 * γ₀ * s.1.out.1⁻¹)) = s.1.out.1 * γ₀ * s.1.out.1⁻¹ :=
        mul_inv_cancel_left _ _
      exact congrArg (fun x : D.plusGroup τ₀ ↦ x.1.val) h1.symm
    have hnrd_eq : D.nrd (s.1.out.1 * γ₀ * s.1.out.1⁻¹).1.val = D.nrd γ₀.1.val :=
      nrd_conj_eq D s.1.out.1.1 γ₀.1
    have hnrd_rhs : D.nrd (D.centerUnitsHom u * γ₀.1).val = (u : F) ^ 2 * D.nrd γ₀.1.val := by
      change D.nrd (algebraMap F D.Carrier u.val * γ₀.1.val) = _
      rw [map_mul, show D.nrd (algebraMap F D.Carrier u.val) = (u : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
    have hnrd0 : D.nrd γ₀.1.val ≠ 0 := (map_ne_zero (realEmb τ₀)).mp γ₀.2.ne'
    have hmul' : (s.1.out.1 * γ₀ * s.1.out.1⁻¹).1 = D.centerUnitsHom u * γ₀.1 :=
      congrArg Subtype.val hmul
    rw [hmul', hnrd_rhs] at hnrd_eq
    have hu2 : (u : F) ^ 2 = 1 := mul_right_cancel₀ hnrd0 (by rw [hnrd_eq, one_mul])
    exact ⟨u, Units.ext hu2, hmul⟩
  let χ : H →* ℤˣ :=
    { toFun s := if (hconj_mk s).choose = 1 then 1 else -1
      map_one' := by
        have h1 : (1 : H).1.out.1 ∈ D.indefCenterUnitsIn τ₀ K := by
          have h0 := QuotientGroup.eq.mp (QuotientGroup.out_eq' (1 : Γ_q)).symm
          rw [inv_one, one_mul] at h0
          exact Subgroup.mem_subgroupOf.mp h0
        obtain ⟨a₁, ha₁⟩ := h1.1
        have hcomm : (1 : H).1.out.1 * γ₀ * (1 : H).1.out.1⁻¹ = γ₀ := by
          apply Subtype.ext; apply Units.ext
          have hc : (D.centerUnitsHom a₁).val * γ₀.1.val = γ₀.1.val * (D.centerUnitsHom a₁).val :=
            Algebra.commutes a₁.val γ₀.1.val
          have ha₁' : (D.centerUnitsHom a₁).val = ((1 : H).1.out.1.1).val := congrArg Units.val ha₁
          have hc' : ((1 : H).1.out.1.1).val * γ₀.1.val = γ₀.1.val * ((1 : H).1.out.1.1).val := by
            rw [← ha₁']; exact hc
          change ((1 : H).1.out.1.1).val * γ₀.1.val * ((1 : H).1.out.1.1).inv = γ₀.1.val
          rw [hc', mul_assoc, ((1 : H).1.out.1.1).val_inv, mul_one]
        have heq : γ₀ = ⟨D.centerUnitsHom (hconj_mk 1).choose, hcenter_pos _⟩ * γ₀ :=
          hcomm.symm.trans (hconj_mk 1).choose_spec.2
        have hce : (hconj_mk 1).choose = 1 := by
          have h1' : ((D.centerUnitsHom (hconj_mk 1).choose : D.Carrierˣ) : D.Carrier) = 1 := by
            have h := congrArg (fun x : D.plusGroup τ₀ ↦ x.1 * γ₀.1⁻¹) heq.symm
            simpa [mul_assoc] using congrArg Units.val h
          exact Units.ext (by simpa [QuatAlg.centerUnitsHom] using congrArg QuaternionAlgebra.re h1')
        simp [hce]
      map_mul' s₁ s₂ := by
        obtain ⟨z₁₂, hz₁₂⟩ := QuotientGroup.mk_out_eq_mul
          ((D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q.out))
          (s₁.1.out * s₂.1.out)
        have hmk12 : (s₁ * s₂).1 = QuotientGroup.mk (s₁.1.out * s₂.1.out) := by
          change s₁.1 * s₂.1 = (QuotientGroup.mk (s₁.1.out * s₂.1.out) : Γ_q)
          conv_lhs => rw [← QuotientGroup.out_eq' s₁.1, ← QuotientGroup.out_eq' s₂.1]
          rfl
        have hz_eq : (s₁ * s₂).1.out.1 = s₁.1.out.1 * s₂.1.out.1 * z₁₂.1.1 :=
          congrArg (fun x : D.indefCosetStab τ₀ K q.out ↦ x.1) (hmk12 ▸ hz₁₂)
        have hz_comm : ∀ x : D.plusGroup τ₀, x * z₁₂.1.1 = z₁₂.1.1 * x := fun x ↦ by
          obtain ⟨az, haz⟩ := (Subgroup.mem_subgroupOf.mp z₁₂.2).1
          apply Subtype.ext; apply Units.ext
          have haz' : (D.centerUnitsHom az).val = z₁₂.1.1.1.val := congrArg Units.val haz
          change x.1.val * z₁₂.1.1.1.val = z₁₂.1.1.1.val * x.1.val
          rw [← haz']; exact (Algebra.commutes az.val x.1.val).symm
        have h_12 : (s₁ * s₂).1.out.1 * γ₀ * (s₁ * s₂).1.out.1⁻¹ =
            s₁.1.out.1 * (s₂.1.out.1 * γ₀ * s₂.1.out.1⁻¹) * s₁.1.out.1⁻¹ := by
          rw [hz_eq, mul_inv_rev, mul_inv_rev]
          rw [show (s₁.1.out.1 * s₂.1.out.1 * z₁₂.1.1) * γ₀ * (z₁₂.1.1⁻¹ * (s₂.1.out.1⁻¹ * s₁.1.out.1⁻¹)) =
              s₁.1.out.1 * s₂.1.out.1 * (z₁₂.1.1 * γ₀ * z₁₂.1.1⁻¹) * s₂.1.out.1⁻¹ * s₁.1.out.1⁻¹ by group,
            ← hz_comm γ₀, mul_assoc γ₀ z₁₂.1.1 z₁₂.1.1⁻¹, mul_inv_cancel, mul_one]
          group
        let u₁ := (hconj_mk s₁).choose
        let u₂ := (hconj_mk s₂).choose
        let u₁₂ := (hconj_mk (s₁ * s₂)).choose
        have hc₁ : s₁.1.out.1 * γ₀ * s₁.1.out.1⁻¹ = ⟨D.centerUnitsHom u₁, hcenter_pos u₁⟩ * γ₀ :=
          (hconj_mk s₁).choose_spec.2
        have hc₂ : s₂.1.out.1 * γ₀ * s₂.1.out.1⁻¹ = ⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ * γ₀ :=
          (hconj_mk s₂).choose_spec.2
        have hc₁₂ : (s₁ * s₂).1.out.1 * γ₀ * (s₁ * s₂).1.out.1⁻¹ =
            ⟨D.centerUnitsHom u₁₂, hcenter_pos u₁₂⟩ * γ₀ :=
          (hconj_mk (s₁ * s₂)).choose_spec.2
        have hc_comm : ∀ x : D.plusGroup τ₀,
            x * (⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ : D.plusGroup τ₀) =
            (⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ : D.plusGroup τ₀) * x := fun x ↦ by
          apply Subtype.ext; apply Units.ext
          exact (Algebra.commutes u₂.val x.1.val).symm
        have hc12_rhs : (⟨D.centerUnitsHom u₁₂, hcenter_pos u₁₂⟩ : D.plusGroup τ₀) * γ₀ =
            ⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ * (⟨D.centerUnitsHom u₁, hcenter_pos u₁⟩ * γ₀) := by
          calc (⟨D.centerUnitsHom u₁₂, hcenter_pos u₁₂⟩ : D.plusGroup τ₀) * γ₀
              = (s₁ * s₂).1.out.1 * γ₀ * (s₁ * s₂).1.out.1⁻¹ := hc₁₂.symm
            _ = s₁.1.out.1 * (s₂.1.out.1 * γ₀ * s₂.1.out.1⁻¹) * s₁.1.out.1⁻¹ := h_12
            _ = s₁.1.out.1 * (⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ * γ₀) * s₁.1.out.1⁻¹ := by rw [hc₂]
            _ = (s₁.1.out.1 * ⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩) * γ₀ * s₁.1.out.1⁻¹ := by rw [← mul_assoc]
            _ = (⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ * s₁.1.out.1) * γ₀ * s₁.1.out.1⁻¹ := by rw [hc_comm s₁.1.out.1]
            _ = ⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ * (s₁.1.out.1 * γ₀ * s₁.1.out.1⁻¹) := by group
            _ = ⟨D.centerUnitsHom u₂, hcenter_pos u₂⟩ * (⟨D.centerUnitsHom u₁, hcenter_pos u₁⟩ * γ₀) := by rw [hc₁]
        have h_eq' : (D.centerUnitsHom u₁₂ : D.Carrierˣ) = D.centerUnitsHom (u₁ * u₂) := by
          have h3 := congrArg (fun x : D.plusGroup τ₀ ↦ x.1 * γ₀.1⁻¹) hc12_rhs
          rw [mul_comm u₁ u₂]
          simpa [map_mul, mul_assoc] using h3
        have hu_eq : u₁₂ = u₁ * u₂ := by
          have hre := congrArg (fun x : D.Carrierˣ ↦ x.val.re) h_eq'
          exact Units.ext (by simpa [QuatAlg.centerUnitsHom] using hre)
        have hu₁_or : u₁ = 1 ∨ u₁ = -1 := by
          have hsq : (u₁ : F) ^ 2 = 1 := congrArg Units.val (hconj_mk s₁).choose_spec.1
          rcases mul_eq_zero.mp (by linear_combination hsq : ((u₁ : F) - 1) * ((u₁ : F) + 1) = 0) with h | h
          · exact Or.inl (Units.ext (sub_eq_zero.mp h))
          · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h))
        have hu₂_or : u₂ = 1 ∨ u₂ = -1 := by
          have hsq : (u₂ : F) ^ 2 = 1 := congrArg Units.val (hconj_mk s₂).choose_spec.1
          rcases mul_eq_zero.mp (by linear_combination hsq : ((u₂ : F) - 1) * ((u₂ : F) + 1) = 0) with h | h
          · exact Or.inl (Units.ext (sub_eq_zero.mp h))
          · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h))
        have hm1_ne : (-1 : Fˣ) ≠ 1 := fun h ↦ by
          have := congrArg Units.val h; norm_num at this
        change (if u₁₂ = 1 then (1 : ℤˣ) else -1) =
          (if u₁ = 1 then 1 else -1) * (if u₂ = 1 then 1 else -1)
        rw [hu_eq]
        rcases hu₁_or with h1 | h1 <;> rcases hu₂_or with h2 | h2 <;>
          simp [h1, h2, hm1_ne] }
  let S₀ : Subgroup Γ_q := χ.ker.map H.subtype
  have hS₀_le : S₀ ≤ H := Subgroup.map_subtype_le χ.ker
  have hfin_idx : Finite (H ⧸ S₀.subgroupOf H) := by
    have hker_eq : S₀.subgroupOf H = χ.ker := by
      ext s; simp [S₀, Subgroup.mem_subgroupOf]
    rw [hker_eq]
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ).toEquiv.symm
  have hs_comm (s : S₀) : s.1.out.1 * γ₀ * s.1.out.1⁻¹ = γ₀ := by
    obtain ⟨sh, hsh_ker, hsh_eq⟩ := s.2
    have h1 := (hconj_mk sh).choose_spec.2
    have hch : (hconj_mk sh).choose = 1 := by
      by_contra hne
      have hval : χ sh = -1 := by simp [χ, hne]
      have : χ sh = 1 := hsh_ker
      rw [hval] at this
      exact absurd this (by decide)
    have h1_unit : (⟨D.centerUnitsHom (hconj_mk sh).choose, hcenter_pos _⟩ : D.plusGroup τ₀) = 1 :=
      Subtype.ext (by dsimp only; rw [hch, map_one]; rfl)
    rw [h1_unit, one_mul] at h1
    have hsh_sub : sh.1 = s.1 := hsh_eq
    simpa [hsh_sub] using h1
  have hs_diag (s : S₀) :
      let d := h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹
      d.1 0 1 = 0 ∧ d.1 1 0 = 0 ∧ 0 < d.1 0 0 / d.1 1 1 := by
    let d := h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹
    have hcomm_mat : d * TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] =
        TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] * d := by
      rw [← hconj]
      have hc_gl : D.toGL2Real τ₀ hsplit s.1.out.1.1 * D.toGL2Real τ₀ hsplit γ₀.1 =
          D.toGL2Real τ₀ hsplit γ₀.1 * D.toGL2Real τ₀ hsplit s.1.out.1.1 := by
        rw [← map_mul, ← map_mul]
        congr 1
        have hs' : s.1.out.1 * γ₀ = γ₀ * s.1.out.1 := eq_mul_of_mul_inv_eq (hs_comm s)
        exact congrArg (fun x : D.plusGroup τ₀ ↦ x.1) hs'
      calc (h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹) * (h * D.toGL2Real τ₀ hsplit γ₀.1 * h⁻¹)
          = h * (D.toGL2Real τ₀ hsplit s.1.out.1.1 * D.toGL2Real τ₀ hsplit γ₀.1) * h⁻¹ := by group
        _ = h * (D.toGL2Real τ₀ hsplit γ₀.1 * D.toGL2Real τ₀ hsplit s.1.out.1.1) * h⁻¹ := by rw [hc_gl]
        _ = (h * D.toGL2Real τ₀ hsplit γ₀.1 * h⁻¹) * (h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹) := by group
    have h01_eq : d.1 0 1 * b = a * d.1 0 1 := by
      have h := congrArg (fun M : GL (Fin 2) ℝ ↦ M.1 0 1) hcomm_mat
      simpa [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h10_eq : d.1 1 0 * a = b * d.1 1 0 := by
      have h := congrArg (fun M : GL (Fin 2) ℝ ↦ M.1 1 0) hcomm_mat
      simpa [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hd01 : d.1 0 1 = 0 := (mul_eq_zero.mp (by linear_combination -h01_eq : (a - b) * d.1 0 1 = 0)).resolve_left (sub_ne_zero.mpr hab_ne)
    have hd10 : d.1 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h10_eq : (a - b) * d.1 1 0 = 0)).resolve_left (sub_ne_zero.mpr hab_ne)
    have hdet_pos : 0 < (d.det : ℝ) := by
      simp only [d, map_mul, map_inv, mul_inv_cancel_comm, toGL2Real_det_eq]
      exact s.1.out.1.2
    have hdet_eq : d.1 0 0 * d.1 1 1 = (d.det : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hd01, hd10]; ring
    have hdiv_pos : 0 < d.1 0 0 / d.1 1 1 := by
      have hprod : 0 < d.1 0 0 * d.1 1 1 := hdet_eq.symm ▸ hdet_pos
      rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos h1 h2
      · exact div_pos_of_neg_of_neg h1 h2
    exact ⟨hd01, hd10, hdiv_pos⟩
  let ψ : S₀ → ℝ := fun s ↦
    Real.log ((h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹).1 0 0 /
      (h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹).1 1 1)
  have hψ_smul (s : S₀) (u t : ℝ) :
      s.1 • (h⁻¹ • uhpUTEquiv (u, t)) = h⁻¹ • uhpUTEquiv (u, t + ψ s) := by
    let d := h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹
    obtain ⟨hd01, hd10, hdiv⟩ := hs_diag s
    have hd00 : d.1 0 0 ≠ 0 := fun h0 ↦ by rw [show d.1 0 0 = 0 from h0] at hdiv; simp at hdiv
    have hd11 : d.1 1 1 ≠ 0 := fun h0 ↦ by rw [show d.1 1 1 = 0 from h0] at hdiv; simp at hdiv
    have hd_eq : d = TauCeti.diagGL ![Units.mk0 (d.1 0 0) hd00, Units.mk0 (d.1 1 1) hd11] := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp
      · exact hd01
      · exact hd10
    have hprod_pos : 0 < d.1 0 0 * d.1 1 1 := by
      rcases div_pos_iff.mp hdiv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_pos h1 h2
      · exact mul_pos_of_neg_of_neg h1 h2
    rw [indefProjGamma_smul_out' D τ₀ hsplit K q.out s.1 (h⁻¹ • uhpUTEquiv (u, t))]
    rw [show D.toGL2Real τ₀ hsplit s.1.out.1.1 = h⁻¹ * d * h by simp [d]; group,
      mul_smul, mul_smul, smul_inv_smul, hd_eq, diagGL_smul_uhpUTEquiv hd00 hd11 hprod_pos u t]
  have hψ_one : ψ 1 = 0 := by
    have h1 := hψ_smul 1 0 0
    rw [OneMemClass.coe_one, one_smul] at h1
    have h2 : uhpUTEquiv (0, 0) = uhpUTEquiv (0, 0 + ψ 1) := smul_left_cancel h⁻¹ h1
    have h3 := congrArg Prod.snd (uhpUTEquiv.injective h2)
    simpa using h3.symm
  have hψ_mul (s₁ s₂ : S₀) : ψ (s₁ * s₂) = ψ s₁ + ψ s₂ := by
    have h1 := hψ_smul (s₁ * s₂) 0 0
    have h2 : (s₁ * s₂).1 • (h⁻¹ • uhpUTEquiv (0, 0)) =
        h⁻¹ • uhpUTEquiv (0, 0 + (ψ s₁ + ψ s₂)) := by
      change (s₁.1 * s₂.1) • _ = _
      rw [mul_smul, hψ_smul s₂ 0 0, hψ_smul s₁ 0 (0 + ψ s₂), add_assoc, add_comm (ψ s₂) (ψ s₁)]
    have h3 : uhpUTEquiv (0, 0 + ψ (s₁ * s₂)) = uhpUTEquiv (0, 0 + (ψ s₁ + ψ s₂)) :=
      smul_left_cancel h⁻¹ (h1.symm.trans h2)
    have h4 := congrArg Prod.snd (uhpUTEquiv.injective h3)
    simpa using h4
  have hψ_inv (s : S₀) : ψ s⁻¹ = -ψ s := by
    have h1 := hψ_mul s s⁻¹
    rw [mul_inv_cancel, hψ_one] at h1
    linarith
  have hψ_nat (s : S₀) (k : ℕ) : ψ (s ^ k) = (k : ℝ) * ψ s := by
    induction k with
    | zero => simp [hψ_one]
    | succ k ih => rw [pow_succ, hψ_mul, ih]; push_cast; ring
  have hψ_zpow (s : S₀) (n : ℤ) : ψ (s ^ n) = (n : ℝ) * ψ s := by
    cases n with
    | ofNat k => exact hψ_nat s k
    | negSucc k =>
      rw [zpow_negSucc, hψ_inv, hψ_nat]
      push_cast; ring
  have hψ_inj : ∀ s : S₀, ψ s = 0 → s = 1 := fun s hs0 ↦ by
    let d := h * D.toGL2Real τ₀ hsplit s.1.out.1.1 * h⁻¹
    obtain ⟨hd01, hd10, hdiv⟩ := hs_diag s
    have hdiv' : 0 < d.1 0 0 / d.1 1 1 := hdiv
    have hlog : Real.log (d.1 0 0 / d.1 1 1) = 0 := hs0
    have hdiv1 : d.1 0 0 / d.1 1 1 = 1 :=
      (Real.log_eq_zero.mp hlog).resolve_left hdiv'.ne' |>.resolve_right (by linarith)
    have hd11 : d.1 1 1 ≠ 0 := fun h0 ↦ by simp [h0] at hdiv'
    have hdeq : d.1 0 0 = d.1 1 1 := (div_eq_one_iff_eq hd11).mp hdiv1
    have htr_sq : (Matrix.trace d.1) ^ 2 = 4 * (d.det : ℝ) := by
      rw [Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
        hd01, hd10, hdeq]
      ring
    have htr_d : Matrix.trace d.1 = realEmb τ₀ (D.trd s.1.out.1.1.val) := by
      have h1 : Matrix.trace d.1 = Matrix.trace (D.toGL2Real τ₀ hsplit s.1.out.1.1).val := by
        change Matrix.trace (h.1 * (D.toGL2Real τ₀ hsplit s.1.out.1.1).1 * h.inv) = _
        rw [Matrix.trace_mul_comm (h.1 * _), ← mul_assoc, h.inv_val, one_mul]
      rw [h1, toGL2Real_tr_eq]
    have hdet_d : (d.det : ℝ) = realEmb τ₀ (D.nrd s.1.out.1.1.val) := by
      dsimp only [d]; simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [mul_assoc, mul_comm ((D.toGL2Real τ₀ hsplit s.1.out.1.1).det : ℝ), ← mul_assoc,
        mul_inv_cancel₀ hh_det.ne', one_mul, toGL2Real_det_eq]
    rw [htr_d, hdet_d] at htr_sq
    have hsq_F : (D.trd s.1.out.1.1.val) ^ 2 = 4 * D.nrd s.1.out.1.1.val :=
      (realEmb τ₀).injective (by simpa [map_pow, map_mul, map_ofNat] using htr_sq)
    have hcent : s.1.out.1.1 ∈ D.centerUnits := by
      by_contra hnc
      obtain ⟨τ₁, _, hram₁⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
      exact no_unipotent_of_ramInfPlace D ⟨τ₁, hram₁⟩ hnc hsq_F
    have hmem_in : s.1.out.1 ∈ D.indefCenterUnitsIn τ₀ K := by
      refine ⟨hcent, ?_⟩
      obtain ⟨k, hk, hkeq⟩ := s.1.out.2
      obtain ⟨a₀, ha₀⟩ := hcent
      have hcomm : q.out * D.diagEmb s.1.out.1.1 * q.out⁻¹ = D.diagEmb s.1.out.1.1 := by
        rw [← ha₀, diagEmb_centerUnitsHom_comm, mul_assoc, mul_inv_cancel, mul_one]
      have hk'' : q.out * k * q.out⁻¹ = D.diagEmb s.1.out.1.1 := hkeq
      rw [← hcomm] at hk''
      have hkeq' : k = D.diagEmb s.1.out.1.1 := by
        have h1 := congrArg (fun x ↦ q.out⁻¹ * x * q.out) hk''
        simpa [mul_assoc] using h1
      change D.diagEmb s.1.out.1.1 ∈ K
      rwa [← hkeq']
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' s.1]
    exact (QuotientGroup.eq_one_iff s.1.out).mpr (Subgroup.mem_subgroupOf.mpr hmem_in)
  have hψ_disc (B : ℝ) : {s : S₀ | |ψ s| ≤ B}.Finite := by
    let z_I : UpperHalfPlane := h⁻¹ • uhpUTEquiv (0, 0)
    let C_B : Set UpperHalfPlane :=
      (fun t : ℝ ↦ h⁻¹ • uhpUTEquiv (0, t)) '' Set.Icc (-|B|) |B|
    have hcont_path : Continuous (fun t : ℝ ↦ h⁻¹ • uhpUTEquiv (0, t)) := by
      refine (continuous_const_smul h⁻¹).comp ?_
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      have heq : (fun t : ℝ ↦ ((uhpUTEquiv (0, t) : UpperHalfPlane) : ℂ)) =
          fun t ↦ (Real.exp t : ℂ) * Complex.I := by
        ext t; apply Complex.ext
        · change (0 * Real.exp t) = ((Real.exp t : ℂ) * Complex.I).re
          rw [zero_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        · change Real.exp t = ((Real.exp t : ℂ) * Complex.I).im
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      change Continuous (fun t : ℝ ↦ ((uhpUTEquiv (0, t) : UpperHalfPlane) : ℂ))
      rw [heq]
      exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const
    have hC_B_cpt : IsCompact C_B := isCompact_Icc.image hcont_path
    have hfin := finite_indefProjGamma_inter_compact' D τ₀ hsplit hcurve hg K hopen hcpt q
      hC_B_cpt (isCompact_singleton (x := z_I))
    refine (hfin.preimage (Subtype.coe_injective.injOn)).subset fun s hs ↦ ?_
    refine ⟨z_I, Set.mem_singleton z_I, ?_⟩
    change s.1 • z_I ∈ C_B
    rw [hψ_smul s 0 0, zero_add]
    exact ⟨ψ s, abs_le.mp (hs.trans (le_abs_self B)), rfl⟩
  have hS₀_comm : ∀ s : H, s.1.out.1 * γ₀ * s.1.out.1⁻¹ = γ₀ → s.1 ∈ S₀ := fun s hs_eq ↦ by
    refine ⟨s, ?_, rfl⟩
    show χ s = 1
    have heq : γ₀ = ⟨D.centerUnitsHom (hconj_mk s).choose, hcenter_pos _⟩ * γ₀ :=
      hs_eq.symm.trans (hconj_mk s).choose_spec.2
    have hce : (hconj_mk s).choose = 1 := by
      have h1' : ((D.centerUnitsHom (hconj_mk s).choose : D.Carrierˣ) : D.Carrier) = 1 := by
        have h := congrArg (fun x : D.plusGroup τ₀ ↦ x.1 * γ₀.1⁻¹) heq.symm
        simpa [mul_assoc] using congrArg Units.val h
      exact Units.ext (by simpa [QuatAlg.centerUnitsHom] using congrArg QuaternionAlgebra.re h1')
    simp [χ, hce]
  exact ⟨⟨h, a, b, ha, hb, S₀, ψ, hh_det, hab_pos, hab_ne, hconj, hS₀_le, hfin_idx, hS₀_comm,
    hψ_one, hψ_mul, hψ_inv, hψ_zpow, hψ_inj, hψ_smul, hψ_disc⟩⟩

end Lib.HilbertGalois.ITF
