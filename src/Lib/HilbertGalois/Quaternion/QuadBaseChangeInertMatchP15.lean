module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP14
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

lemma exists_diag_factorization_LocInt {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) (hdet : M.det ≠ 0) :
    ∃ (P₁ P₂ : GL (Fin 2) (New.LocInt v)) (d₀ d₁ : New.LocInt v),
      P₁.1 * M * P₂.1 = Matrix.diagonal ![d₀, d₁] := by
  have hm_ne : ∃ p : Fin 2 × Fin 2, M p.1 p.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet
    simp [Matrix.det_fin_two, h (0, 0), h (0, 1), h (1, 0), h (1, 1)]
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun p ↦ Valued.v (M p.1 p.2).1) Finset.univ_nonempty
  have hp₀_ne : M p₀.1 p₀.2 ≠ 0 := by
    obtain ⟨q, hq⟩ := hm_ne
    intro h0
    have hle := hp₀_max q (Finset.mem_univ q)
    rw [h0] at hle
    change Valued.v (M q.1 q.2).1 ≤ Valued.v (0 : New.LocField v) at hle
    rw [map_zero] at hle
    exact hq (Subtype.ext (by_contra fun hne ↦ (Valued.v.ne_zero_iff.mpr hne) (le_antisymm hle zero_le)))
  let swapMat : Matrix (Fin 2) (Fin 2) (New.LocInt v) := !![0, 1; 1, 0]
  have hswap_unit : IsUnit swapMat.det := by simp [swapMat, Matrix.det_fin_two]
  let S₁ : GL (Fin 2) (New.LocInt v) :=
    if p₀.1 = 0 then 1 else Matrix.GeneralLinearGroup.mk'' swapMat hswap_unit
  let S₂ : GL (Fin 2) (New.LocInt v) :=
    if p₀.2 = 0 then 1 else Matrix.GeneralLinearGroup.mk'' swapMat hswap_unit
  let M₁ : Matrix (Fin 2) (Fin 2) (New.LocInt v) := S₁.1 * M * S₂.1
  have hsw00 : swapMat 0 0 = 0 := rfl
  have hsw01 : swapMat 0 1 = 1 := rfl
  have hsw10 : swapMat 1 0 = 1 := rfl
  have hsw11 : swapMat 1 1 = 0 := rfl
  have hM1_mul (i j : Fin 2) :
      M₁ i j = (S₁.1 i 0 * M 0 0 + S₁.1 i 1 * M 1 0) * S₂.1 0 j +
        (S₁.1 i 0 * M 0 1 + S₁.1 i 1 * M 1 1) * S₂.1 1 j := by
    change ((S₁.1 * M) * S₂.1) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hM1_00 : M₁ 0 0 = M p₀.1 p₀.2 := by
    rw [hM1_mul 0 0]
    by_cases hp1 : p₀.1 = 0 <;> by_cases hp2 : p₀.2 = 0
    · have hS1_00 : S₁.1 0 0 = 1 := by simp [S₁, hp1]
      have hS1_01 : S₁.1 0 1 = 0 := by simp [S₁, hp1]
      have hS2_00 : S₂.1 0 0 = 1 := by simp [S₂, hp2]
      have hS2_10 : S₂.1 1 0 = 0 := by simp [S₂, hp2]
      rw [hS1_00, hS1_01, hS2_00, hS2_10, hp1, hp2]; ring
    · have hp2' : p₀.2 = 1 := Fin.ext (by have := p₀.2.isLt; have := Fin.val_ne_of_ne hp2; omega)
      have hS1_00 : S₁.1 0 0 = 1 := by simp [S₁, hp1]
      have hS1_01 : S₁.1 0 1 = 0 := by simp [S₁, hp1]
      have hS2_00 : S₂.1 0 0 = swapMat 0 0 := by simp [S₂, hp2]
      have hS2_10 : S₂.1 1 0 = swapMat 1 0 := by simp [S₂, hp2]
      rw [hS1_00, hS1_01, hS2_00, hS2_10, hsw00, hsw10, hp1, hp2']; ring
    · have hp1' : p₀.1 = 1 := Fin.ext (by have := p₀.1.isLt; have := Fin.val_ne_of_ne hp1; omega)
      have hS1_00 : S₁.1 0 0 = swapMat 0 0 := by simp [S₁, hp1]
      have hS1_01 : S₁.1 0 1 = swapMat 0 1 := by simp [S₁, hp1]
      have hS2_00 : S₂.1 0 0 = 1 := by simp [S₂, hp2]
      have hS2_10 : S₂.1 1 0 = 0 := by simp [S₂, hp2]
      rw [hS1_00, hS1_01, hS2_00, hS2_10, hsw00, hsw01, hp1', hp2]; ring
    · have hp1' : p₀.1 = 1 := Fin.ext (by have := p₀.1.isLt; have := Fin.val_ne_of_ne hp1; omega)
      have hp2' : p₀.2 = 1 := Fin.ext (by have := p₀.2.isLt; have := Fin.val_ne_of_ne hp2; omega)
      have hS1_00 : S₁.1 0 0 = swapMat 0 0 := by simp [S₁, hp1]
      have hS1_01 : S₁.1 0 1 = swapMat 0 1 := by simp [S₁, hp1]
      have hS2_00 : S₂.1 0 0 = swapMat 0 0 := by simp [S₂, hp2]
      have hS2_10 : S₂.1 1 0 = swapMat 1 0 := by simp [S₂, hp2]
      rw [hS1_00, hS1_01, hS2_00, hS2_10, hsw00, hsw01, hsw10, hp1', hp2']; ring
  have hM1_max : ∀ i j : Fin 2, Valued.v (M₁ i j).1 ≤ Valued.v (M₁ 0 0).1 := by
    intro i j
    rw [hM1_00]
    have hfin1 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨k, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (congrArg Fin.succ (Fin.eq_zero k))
    have hM1_val (a b : Fin 2) : ∃ i' j' : Fin 2, M₁ a b = M i' j' := by
      have hS1a : (S₁.1 a 0 = 1 ∧ S₁.1 a 1 = 0) ∨ (S₁.1 a 0 = 0 ∧ S₁.1 a 1 = 1) := by
        by_cases hp1 : p₀.1 = 0
        · rcases hfin1 a with rfl | rfl
          · exact Or.inl ⟨by simp [S₁, hp1], by simp [S₁, hp1]⟩
          · exact Or.inr ⟨by simp [S₁, hp1], by simp [S₁, hp1]⟩
        · rcases hfin1 a with rfl | rfl
          · exact Or.inr ⟨by simp [S₁, hp1, hsw00], by simp [S₁, hp1, hsw01]⟩
          · exact Or.inl ⟨by simp [S₁, hp1, hsw10], by simp [S₁, hp1, hsw11]⟩
      have hS2b : (S₂.1 0 b = 1 ∧ S₂.1 1 b = 0) ∨ (S₂.1 0 b = 0 ∧ S₂.1 1 b = 1) := by
        by_cases hp2 : p₀.2 = 0
        · rcases hfin1 b with rfl | rfl
          · exact Or.inl ⟨by simp [S₂, hp2], by simp [S₂, hp2]⟩
          · exact Or.inr ⟨by simp [S₂, hp2], by simp [S₂, hp2]⟩
        · rcases hfin1 b with rfl | rfl
          · exact Or.inr ⟨by simp [S₂, hp2, hsw00], by simp [S₂, hp2, hsw10]⟩
          · exact Or.inl ⟨by simp [S₂, hp2, hsw01], by simp [S₂, hp2, hsw11]⟩
      rcases hS1a with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;> rcases hS2b with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
      · exact ⟨0, 0, by rw [hM1_mul, ha0, ha1, hb0, hb1]; ring⟩
      · exact ⟨0, 1, by rw [hM1_mul, ha0, ha1, hb0, hb1]; ring⟩
      · exact ⟨1, 0, by rw [hM1_mul, ha0, ha1, hb0, hb1]; ring⟩
      · exact ⟨1, 1, by rw [hM1_mul, ha0, ha1, hb0, hb1]; ring⟩
    obtain ⟨i', j', hij⟩ := hM1_val i j
    rw [hij]
    exact hp₀_max (i', j') (Finset.mem_univ _)
  have hM1_00_ne : (M₁ 0 0).1 ≠ 0 := fun h0 ↦ hp₀_ne (Subtype.ext (hM1_00 ▸ h0))
  let c : New.LocInt v := ⟨-(M₁ 0 1).1 / (M₁ 0 0).1, by
    change Valued.v (-(M₁ 0 1).1 / (M₁ 0 0).1) ≤ 1
    rw [neg_div, Valuation.map_neg, map_div₀]
    exact div_le_one_of_le₀ (hM1_max 0 1) zero_le⟩
  let r : New.LocInt v := ⟨-(M₁ 1 0).1 / (M₁ 0 0).1, by
    change Valued.v (-(M₁ 1 0).1 / (M₁ 0 0).1) ≤ 1
    rw [neg_div, Valuation.map_neg, map_div₀]
    exact div_le_one_of_le₀ (hM1_max 1 0) zero_le⟩
  let E_L : GL (Fin 2) (New.LocInt v) :=
    Matrix.GeneralLinearGroup.mk'' !![1, 0; r, 1] (by simp [Matrix.det_fin_two])
  let E_R : GL (Fin 2) (New.LocInt v) :=
    Matrix.GeneralLinearGroup.mk'' !![1, c; 0, 1] (by simp [Matrix.det_fin_two])
  refine ⟨E_L * S₁, S₂ * E_R, M₁ 0 0, M₁ 1 1 + r * M₁ 0 1, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  have hc_eq : (M₁ 0 0).1 * c.1 + (M₁ 0 1).1 = 0 := by
    simp only [c, neg_div, mul_neg, mul_div_cancel₀ _ hM1_00_ne, neg_add_cancel]
  have hr_eq : r.1 * (M₁ 0 0).1 + (M₁ 1 0).1 = 0 := by
    simp only [r, neg_div, neg_mul, div_mul_cancel₀ _ hM1_00_ne, neg_add_cancel]
  have h_prod : (E_L * S₁).1 * M * (S₂ * E_R).1 = E_L.1 * M₁ * E_R.1 := by
    simp only [Units.val_mul, M₁, Matrix.mul_assoc]
  rw [h_prod]
  have hEL00 : E_L.1 0 0 = 1 := rfl
  have hEL01 : E_L.1 0 1 = 0 := rfl
  have hEL10 : E_L.1 1 0 = r := rfl
  have hEL11 : E_L.1 1 1 = 1 := rfl
  have hER00 : E_R.1 0 0 = 1 := rfl
  have hER01 : E_R.1 0 1 = c := rfl
  have hER10 : E_R.1 1 0 = 0 := rfl
  have hER11 : E_R.1 1 1 = 1 := rfl
  have hd00 : Matrix.diagonal ![M₁ 0 0, M₁ 1 1 + r * M₁ 0 1] 0 0 = M₁ 0 0 := rfl
  have hd01 : Matrix.diagonal ![M₁ 0 0, M₁ 1 1 + r * M₁ 0 1] 0 1 = 0 := rfl
  have hd10 : Matrix.diagonal ![M₁ 0 0, M₁ 1 1 + r * M₁ 0 1] 1 0 = 0 := rfl
  have hd11 : Matrix.diagonal ![M₁ 0 0, M₁ 1 1 + r * M₁ 0 1] 1 1 = M₁ 1 1 + r * M₁ 0 1 := rfl
  have h_entry (i' j' : Fin 2) :
      (E_L.1 * M₁ * E_R.1) i' j' =
        (E_L.1 i' 0 * M₁ 0 0 + E_L.1 i' 1 * M₁ 1 0) * E_R.1 0 j' +
        (E_L.1 i' 0 * M₁ 0 1 + E_L.1 i' 1 * M₁ 1 1) * E_R.1 1 j' := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hc_sub : M₁ 0 0 * c + M₁ 0 1 = 0 := Subtype.ext hc_eq
  have hr_sub : r * M₁ 0 0 + M₁ 1 0 = 0 := Subtype.ext hr_eq
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [h_entry, hEL00, hEL01, hER00, hER10, hd00]; ring
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    rw [h_entry, hEL00, hEL01, hER01, hER11, hd01]
    calc (1 * M₁ 0 0 + 0 * M₁ 1 0) * c + (1 * M₁ 0 1 + 0 * M₁ 1 1) * 1
        = M₁ 0 0 * c + M₁ 0 1 := by ring
      _ = 0 := hc_sub
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    rw [h_entry, hEL10, hEL11, hER00, hER10, hd10]
    calc (r * M₁ 0 0 + 1 * M₁ 1 0) * 1 + (r * M₁ 0 1 + 1 * M₁ 1 1) * 0
        = r * M₁ 0 0 + M₁ 1 0 := by ring
      _ = 0 := hr_sub
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    rw [h_entry, hEL10, hEL11, hER01, hER11, hd11]
    calc (r * M₁ 0 0 + 1 * M₁ 1 0) * c + (r * M₁ 0 1 + 1 * M₁ 1 1) * 1
        = (r * M₁ 0 0 + M₁ 1 0) * c + (M₁ 1 1 + r * M₁ 0 1) := by ring
      _ = M₁ 1 1 + r * M₁ 0 1 := by rw [hr_sub, zero_mul, zero_add]

lemma card_fin2_quot_matrix {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) (hdet : M.det ≠ 0) :
    Finite ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin M).range.toAddSubgroup) ∧
      Nat.card ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin M).range.toAddSubgroup) =
        v.q ^ (-(Valued.v (M.det : New.LocInt v).1).log).natAbs := by
  obtain ⟨P₁, P₂, d₀, d₁, hfac⟩ := exists_diag_factorization_LocInt v M hdet
  have hP1_det : Valued.v (P₁.1.det : New.LocInt v).1 = 1 := by
    obtain ⟨u, hu⟩ := P₁.det.isUnit
    have hmul : (P₁.1.det : New.LocInt v).1 * (u⁻¹.1 : New.LocInt v).1 = 1 := by
      have h1 : u * u⁻¹ = 1 := mul_inv_cancel u
      have h2 : u.1 * (u⁻¹).1 = 1 := congrArg Units.val h1
      rw [hu] at h2
      exact congrArg Subtype.val h2
    have hv := congrArg Valued.v hmul
    rw [map_mul, map_one] at hv
    have hle1 : Valued.v (P₁.1.det : New.LocInt v).1 ≤ 1 := P₁.1.det.2
    have hle2 : Valued.v (u⁻¹.1 : New.LocInt v).1 ≤ 1 := u⁻¹.1.2
    have hge1 : 1 ≤ Valued.v (P₁.1.det : New.LocInt v).1 := by
      calc 1 = Valued.v (P₁.1.det : New.LocInt v).1 * Valued.v (u⁻¹.1 : New.LocInt v).1 := hv.symm
        _ ≤ Valued.v (P₁.1.det : New.LocInt v).1 * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
        _ = Valued.v (P₁.1.det : New.LocInt v).1 := mul_one _
    exact le_antisymm hle1 hge1
  have hP2_det : Valued.v (P₂.1.det : New.LocInt v).1 = 1 := by
    obtain ⟨u, hu⟩ := P₂.det.isUnit
    have hmul : (P₂.1.det : New.LocInt v).1 * (u⁻¹.1 : New.LocInt v).1 = 1 := by
      have h1 : u * u⁻¹ = 1 := mul_inv_cancel u
      have h2 : u.1 * (u⁻¹).1 = 1 := congrArg Units.val h1
      rw [hu] at h2
      exact congrArg Subtype.val h2
    have hv := congrArg Valued.v hmul
    rw [map_mul, map_one] at hv
    have hle1 : Valued.v (P₂.1.det : New.LocInt v).1 ≤ 1 := P₂.1.det.2
    have hle2 : Valued.v (u⁻¹.1 : New.LocInt v).1 ≤ 1 := u⁻¹.1.2
    have hge1 : 1 ≤ Valued.v (P₂.1.det : New.LocInt v).1 := by
      calc 1 = Valued.v (P₂.1.det : New.LocInt v).1 * Valued.v (u⁻¹.1 : New.LocInt v).1 := hv.symm
        _ ≤ Valued.v (P₂.1.det : New.LocInt v).1 * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
        _ = Valued.v (P₂.1.det : New.LocInt v).1 := mul_one _
    exact le_antisymm hle1 hge1
  have hd_prod : d₀ * d₁ = P₁.1.det * M.det * P₂.1.det := by
    have h := congrArg Matrix.det hfac
    simpa [Matrix.det_diagonal, Matrix.det_mul] using h.symm
  have hd0_ne : d₀ ≠ 0 := fun h0 ↦ hdet (by
    have h1 := hd_prod
    rw [h0, zero_mul] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso; have := hP1_det; rw [h3] at this; simp at this
      · exact h3
    · exfalso; have := hP2_det; rw [h2] at this; simp at this)
  have hd1_ne : d₁ ≠ 0 := fun h0 ↦ hdet (by
    have h1 := hd_prod
    rw [h0, mul_zero] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso; have := hP1_det; rw [h3] at this; simp at this
      · exact h3
    · exfalso; have := hP2_det; rw [h2] at this; simp at this)
  let D : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.diagonal ![d₀, d₁]
  have hrange : (Matrix.mulVecLin D).range = (Matrix.mulVecLin M).range.map (Matrix.mulVecLin P₁.1) := by
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨M.mulVec (P₂.1.mulVec y), ⟨P₂.1.mulVec y, rfl⟩, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      change (P₁.1 * M * P₂.1).mulVec y = x
      rw [hfac]; exact hy
    · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
      refine ⟨(P₂⁻¹).1.mulVec w, ?_⟩
      rw [Matrix.mulVec_mulVec]
      change (D * (P₂⁻¹).1).mulVec w = P₁.1.mulVec (M.mulVec w)
      rw [show D = P₁.1 * M * P₂.1 from hfac.symm, Matrix.mul_assoc (P₁.1 * M) P₂.1 (P₂⁻¹).1]
      simp [Matrix.mulVec_mulVec]
  let e₁ : ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin M).range.toAddSubgroup) ≃
      ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin D).range.toAddSubgroup) :=
    Equiv.ofBijective
      (QuotientAddGroup.map (Matrix.mulVecLin M).range.toAddSubgroup (Matrix.mulVecLin D).range.toAddSubgroup
        (Matrix.mulVecLin P₁.1).toAddMonoidHom fun x hx ↦ by
          change x ∈ (Matrix.mulVecLin M).range at hx
          change P₁.1.mulVec x ∈ (Matrix.mulVecLin D).range
          rw [hrange]; exact ⟨x, hx, rfl⟩)
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientAddGroup.induction_on with | _ a =>
        induction q₂ using QuotientAddGroup.induction_on with | _ b =>
        have hmem := QuotientAddGroup.eq.mp h
        have hmem' : P₁.1.mulVec (-a + b) ∈ (Matrix.mulVecLin D).range := by
          change -(P₁.1.mulVec a) + P₁.1.mulVec b ∈ (Matrix.mulVecLin D).range at hmem
          rwa [← Matrix.mulVec_neg, ← Matrix.mulVec_add] at hmem
        rw [hrange] at hmem'
        obtain ⟨c, hc, hce⟩ := hmem'
        apply QuotientAddGroup.eq.mpr
        have hce' : P₁.1.mulVec c = P₁.1.mulVec (-a + b) := hce
        have heq : -a + b = c := by
          calc -a + b = (P₁⁻¹).1.mulVec (P₁.1.mulVec (-a + b)) := by simp [Matrix.mulVec_mulVec]
            _ = (P₁⁻¹).1.mulVec (P₁.1.mulVec c) := by rw [hce']
            _ = c := by simp [Matrix.mulVec_mulVec]
        rw [heq]; exact hc,
      fun q ↦ by
        induction q using QuotientAddGroup.induction_on with | _ b =>
        refine ⟨QuotientAddGroup.mk ((P₁⁻¹).1.mulVec b), QuotientAddGroup.eq.mpr ?_⟩
        change -P₁.1.mulVec ((P₁⁻¹).1.mulVec b) + b ∈ (Matrix.mulVecLin D).range
        simp [Matrix.mulVec_mulVec]⟩
  let e₂ : ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin D).range.toAddSubgroup) ≃
      ((New.LocInt v ⧸ (AddMonoidHom.mulLeft d₀).range) ×
       (New.LocInt v ⧸ (AddMonoidHom.mulLeft d₁).range)) :=
    Equiv.ofBijective
      (fun q ↦ Quotient.liftOn' q
        (fun x ↦ (QuotientAddGroup.mk (x 0), QuotientAddGroup.mk (x 1)))
        fun x y h ↦ by
          have hmem : -x + y ∈ (Matrix.mulVecLin D).range := QuotientAddGroup.leftRel_apply.mp h
          obtain ⟨z, hz⟩ := hmem
          have hz0 : d₀ * z 0 = -x 0 + y 0 := by simpa [D, Matrix.mulVec_diagonal] using congrFun hz 0
          have hz1 : d₁ * z 1 = -x 1 + y 1 := by simpa [D, Matrix.mulVec_diagonal] using congrFun hz 1
          exact Prod.ext (QuotientAddGroup.eq.mpr ⟨z 0, hz0⟩) (QuotientAddGroup.eq.mpr ⟨z 1, hz1⟩))
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientAddGroup.induction_on with | _ x =>
        induction q₂ using QuotientAddGroup.induction_on with | _ y =>
        have h0 := QuotientAddGroup.eq.mp (congrArg Prod.fst h)
        have h1 := QuotientAddGroup.eq.mp (congrArg Prod.snd h)
        obtain ⟨z₀, hz₀⟩ := h0
        obtain ⟨z₁, hz₁⟩ := h1
        change d₀ * z₀ = -x 0 + y 0 at hz₀
        change d₁ * z₁ = -x 1 + y 1 at hz₁
        apply QuotientAddGroup.eq.mpr
        refine ⟨![z₀, z₁], funext fun i ↦ ?_⟩
        fin_cases i
        · simpa [D, Matrix.mulVec_diagonal] using hz₀
        · simpa [D, Matrix.mulVec_diagonal] using hz₁,
      fun ⟨a, b⟩ ↦ by
        induction a using QuotientAddGroup.induction_on with | _ x =>
        induction b using QuotientAddGroup.induction_on with | _ y =>
        exact ⟨QuotientAddGroup.mk ![x, y], rfl⟩⟩
  have hc0 := card_LocInt_quot_mulLeft v d₀ hd0_ne
  have hc1 := card_LocInt_quot_mulLeft v d₁ hd1_ne
  have _ := hc0.1
  have _ := hc1.1
  have he : ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin M).range.toAddSubgroup) ≃
      ((New.LocInt v ⧸ (AddMonoidHom.mulLeft d₀).range) ×
       (New.LocInt v ⧸ (AddMonoidHom.mulLeft d₁).range)) := e₁.trans e₂
  have _ : Finite ((New.LocInt v ⧸ (AddMonoidHom.mulLeft d₀).range) ×
       (New.LocInt v ⧸ (AddMonoidHom.mulLeft d₁).range)) := inferInstance
  refine ⟨Finite.of_equiv _ he.symm, ?_⟩
  rw [Nat.card_congr he, Nat.card_prod, hc0.2, hc1.2, ← pow_add]
  congr 1
  have hv_det : Valued.v (M.det : New.LocInt v).1 = Valued.v d₀.1 * Valued.v d₁.1 := by
    have := congrArg (fun x : New.LocInt v ↦ Valued.v x.1) hd_prod
    change Valued.v (d₀.1 * d₁.1) = Valued.v ((P₁.1.det : New.LocInt v).1 * (M.det : New.LocInt v).1 *
      (P₂.1.det : New.LocInt v).1) at this
    rw [map_mul, map_mul, map_mul, hP1_det, hP2_det, one_mul, mul_one] at this
    exact this.symm
  have hlog : (Valued.v (M.det : New.LocInt v).1).log =
      (Valued.v d₀.1).log + (Valued.v d₁.1).log := by
    rw [hv_det]
    have hd0_v : Valued.v d₀.1 ≠ 0 := Valued.v.ne_zero_iff.mpr (fun h ↦ hd0_ne (Subtype.ext h))
    have hd1_v : Valued.v d₁.1 ≠ 0 := Valued.v.ne_zero_iff.mpr (fun h ↦ hd1_ne (Subtype.ext h))
    obtain ⟨a₀, ha₀⟩ := WithZero.ne_zero_iff_exists.mp hd0_v
    obtain ⟨a₁, ha₁⟩ := WithZero.ne_zero_iff_exists.mp hd1_v
    rw [← ha₀, ← ha₁,
      show (a₀ : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a₀) from rfl,
      show (a₁ : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a₁) from rfl,
      ← WithZero.exp_add, WithZero.log_exp, WithZero.log_exp, WithZero.log_exp]
  have hle0 : (Valued.v d₀.1).log ≤ 0 := by
    have hv1 : Valued.v d₀.1 ≤ 1 := d₀.2
    have hd0_v : Valued.v d₀.1 ≠ 0 := Valued.v.ne_zero_iff.mpr (fun h ↦ hd0_ne (Subtype.ext h))
    obtain ⟨a₀, ha₀⟩ := WithZero.ne_zero_iff_exists.mp hd0_v
    rw [← ha₀, show (a₀ : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a₀) from rfl,
      WithZero.log_exp]
    rw [← ha₀, show (a₀ : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a₀) from rfl,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hv1
    exact hv1
  have hle1 : (Valued.v d₁.1).log ≤ 0 := by
    have hv1 : Valued.v d₁.1 ≤ 1 := d₁.2
    have hd1_v : Valued.v d₁.1 ≠ 0 := Valued.v.ne_zero_iff.mpr (fun h ↦ hd1_ne (Subtype.ext h))
    obtain ⟨a₁, ha₁⟩ := WithZero.ne_zero_iff_exists.mp hd1_v
    rw [← ha₁, show (a₁ : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a₁) from rfl,
      WithZero.log_exp]
    rw [← ha₁, show (a₁ : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a₁) from rfl,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hv1
    exact hv1
  rw [hlog]
  omega

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
