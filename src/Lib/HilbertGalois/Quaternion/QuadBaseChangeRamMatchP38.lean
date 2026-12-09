module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP31
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma split_psi_diag_vals {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (_hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hdet : Valued.v (δ.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    {c_diff m₁ m₂ : ℕ} (hdiff : Valued.v (lam₂ - lam₁) = WithZero.exp (-(c_diff : ℤ)))
    (hm₁ : Valued.v lam₁ = WithZero.exp (-(m₁ : ℤ)))
    (hm₂ : Valued.v lam₂ = WithZero.exp (-(m₂ : ℤ)))
    (hk_sum : m₁ + m₂ = k) (hc_ge : min m₁ m₂ ≤ c_diff)
    (hχ₁ : localQuadCharVal F d w hwσ lam₁ = 1)
    (hχ₂ : localQuadCharVal F d w hwσ lam₂ = 1) :
    let v := w.below F
    let m₀ := min m₁ m₂
    let d₀ := c_diff - m₀
    (∀ x : New.LocField v,
      iwahoriPsi F d w hwσ k ((glUpperOne v x)⁻¹ * δ * (glUpperOne v x)) =
        if Valued.v x ≤ WithZero.exp (d₀ : ℤ) then (v.q : ℂ) ^ m₀ else 0) ∧
    (∀ (x : New.LocField v) (c : New.ResField v),
      iwahoriPsi F d w hwσ k ((glUpperOne v x * (localIwahoriSwap v c).1)⁻¹ * δ *
        (glUpperOne v x * (localIwahoriSwap v c).1)) =
        if Valued.v (x + (repRes v c : New.LocInt v)) < WithZero.exp (d₀ : ℤ)
        then (v.q : ℂ) ^ m₀ else 0) := by
  intro v m₀ d₀
  have hlam₁_ne : lam₁ ≠ 0 := Valued.v.zero_iff.not.mp (hm₁ ▸ WithZero.exp_ne_zero)
  have hlam₂_ne : lam₂ ≠ 0 := Valued.v.zero_iff.not.mp (hm₂ ▸ WithZero.exp_ne_zero)
  have hdiag_conj (x : New.LocField v) :
      ((glUpperOne v x)⁻¹ * δ * (glUpperOne v x)).1 = !![lam₁, (lam₁ - lam₂) * x; 0, lam₂] := by
    have hx_inv : (glUpperOne v x)⁻¹.1 = !![1, -x; 0, 1] := by
      have hmul : (glUpperOne v x).1 * !![1, -x; 0, 1] = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩,
          ⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
      calc ((glUpperOne v x)⁻¹).1 = ((glUpperOne v x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperOne v x)⁻¹).1 * ((glUpperOne v x).1 * !![1, -x; 0, 1]) := by rw [hmul]
        _ = ((glUpperOne v x)⁻¹ * glUpperOne v x).1 * !![1, -x; 0, 1] := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = !![1, -x; 0, 1] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hx_mat : (glUpperOne v x).1 = !![1, x; 0, 1] := rfl
    rw [Units.val_mul, Units.val_mul, hx_inv, hδ, hx_mat]
    have hD : Matrix.diagonal ![lam₁, lam₂] = !![lam₁, 0; 0, lam₂] := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [hD, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
      by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring⟩,
      ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
      by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring⟩⟩
  refine ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · let g := (glUpperOne v x)⁻¹ * δ * (glUpperOne v x)
    have hg_det : Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
      have : g.det = δ.det := by
        dsimp only [g]; rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
      rwa [this]
    have hg10 : g.1 1 0 = 0 := by rw [hdiag_conj]; rfl
    have hg00 : Valued.v (g.1 0 0) = WithZero.exp (-(m₁ : ℤ)) := by rw [hdiag_conj]; exact hm₁
    have hg11 : Valued.v (g.1 1 1) = WithZero.exp (-(m₂ : ℤ)) := by rw [hdiag_conj]; exact hm₂
    have hg01_le_iff : Valued.v (g.1 0 1) ≤ WithZero.exp (-(m₀ : ℤ)) ↔
        Valued.v x ≤ WithZero.exp (d₀ : ℤ) := by
      rw [hdiag_conj]
      change Valued.v ((lam₁ - lam₂) * x) ≤ WithZero.exp (-(m₀ : ℤ)) ↔ _
      have hsub_v : Valued.v (lam₁ - lam₂) = WithZero.exp (-(c_diff : ℤ)) := by
        rw [show lam₁ - lam₂ = -(lam₂ - lam₁) by ring, Valuation.map_neg, hdiff]
      rw [map_mul, hsub_v]
      constructor <;> intro hle
      · calc Valued.v x = WithZero.exp (c_diff : ℤ) * (WithZero.exp (-(c_diff : ℤ)) * Valued.v x) := by
              rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (c_diff : ℤ) * WithZero.exp (-(m₀ : ℤ)) := mul_le_mul_of_nonneg_left hle zero_le
          _ = WithZero.exp (d₀ : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
      · calc WithZero.exp (-(c_diff : ℤ)) * Valued.v x
            ≤ WithZero.exp (-(c_diff : ℤ)) * WithZero.exp (d₀ : ℤ) := mul_le_mul_of_nonneg_left hle zero_le
          _ = WithZero.exp (-(m₀ : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    by_cases hx_le : Valued.v x ≤ WithZero.exp (d₀ : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_le h]
      have hg_int : ∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m₀ : ℤ)) := by
        rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by rw [hg00]; exact WithZero.exp_le_exp.mpr (by dsimp only [m₀]; omega),
          hg01_le_iff.mpr hx_le⟩,
          ⟨by rw [hg10, Valuation.map_zero]; exact zero_le,
          by rw [hg11]; exact WithZero.exp_le_exp.mpr (by dsimp only [m₀]; omega)⟩⟩
      have hg10_lt : Valued.v (g.1 1 0) < WithZero.exp (-(m₀ : ℤ)) := by
        rw [hg10, Valuation.map_zero]; exact WithZero.exp_pos
      rcases le_total m₁ m₂ with h12 | h21
      · have hm0_eq : m₀ = m₁ := min_eq_left h12
        rw [hm0_eq] at hg_int hg10_lt ⊢
        rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k g).1 m₁ (by omega) hg_int hg_det hg10_lt hg00,
          show g.1 0 0 = lam₁ from by rw [hdiag_conj]; rfl, hχ₁, mul_one]
      · have hm0_eq : m₀ = m₂ := min_eq_right h21
        by_cases hlt21 : m₂ < m₁
        · rw [hm0_eq] at hg_int hg10_lt ⊢
          rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k g).2 m₂ (by omega) hg_int hg_det hg10_lt hg11]
          have hdiv : (g.det : New.LocField v) / g.1 1 1 = lam₁ := by
            have hdet_g : (g.det : New.LocField v) = lam₁ * lam₂ := by
              have : g.det = δ.det := by
                dsimp only [g]; rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
              rw [this]; change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
            rw [hdet_g, show g.1 1 1 = lam₂ from by rw [hdiag_conj]; rfl]
            field_simp [hlam₂_ne]
          rw [hdiv, hχ₁, mul_one]
        · have heq12 : m₁ = m₂ := by omega
          have hm0_eq' : m₀ = m₁ := by dsimp only [m₀]; omega
          rw [hm0_eq'] at hg_int hg10_lt ⊢
          rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k g).1 m₁ (by omega) hg_int hg_det hg10_lt hg00,
            show g.1 0 0 = lam₁ from by rw [hdiag_conj]; rfl, hχ₁, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_le]
      dsimp only [iwahoriPsi]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a ha_le g]
      refine ite_eq_right_iff.mpr fun hcond ↦ ?_
      exfalso
      let m' := min a (k - a)
      rcases lt_or_ge m' m₀ with hlt | hge
      · have h00' : Valued.v (g.1 0 0) < WithZero.exp (-(m' : ℤ)) := by
          rw [hg00]; exact WithZero.exp_lt_exp.mpr (by dsimp only [m₀] at hlt; omega)
        have h11' : Valued.v (g.1 1 1) < WithZero.exp (-(m' : ℤ)) := by
          rw [hg11]; exact WithZero.exp_lt_exp.mpr (by dsimp only [m₀] at hlt; omega)
        have hc4 := hcond.2.2.2
        split_ifs at hc4
        · exact h11'.ne hc4
        · exact h00'.ne hc4
        · exact h00'.ne hc4.1
      · have h01_gt : WithZero.exp (-(m₀ : ℤ)) < Valued.v (g.1 0 1) :=
          lt_of_not_ge (fun hle ↦ hx_le (hg01_le_iff.mp hle))
        have h01_le : Valued.v (g.1 0 1) ≤ WithZero.exp (-(m' : ℤ)) := hcond.1 0 1
        exact lt_irrefl _ (h01_gt.trans_le (h01_le.trans (WithZero.exp_le_exp.mpr (by omega))))
  · have hsome_conj :
        ((glUpperOne v x * (localIwahoriSwap v c).1)⁻¹ * δ *
          (glUpperOne v x * (localIwahoriSwap v c).1)).1 =
          !![lam₂, 0; (lam₁ - lam₂) * (x + (repRes v c : New.LocInt v)), lam₁] := by
      obtain ⟨hs00, hs01, hs10, hs11⟩ := localIwahoriSwap_entries v c
      obtain ⟨hi00, hi01, hi10, hi11⟩ := localIwahoriSwap_inv_entries v c
      have hconj_m : ((glUpperOne v x * (localIwahoriSwap v c).1)⁻¹ * δ *
            (glUpperOne v x * (localIwahoriSwap v c).1)) =
          (localIwahoriSwap v c).1⁻¹ * ((glUpperOne v x)⁻¹ * δ * (glUpperOne v x)) *
            (localIwahoriSwap v c).1 := by group
      rw [hconj_m, Units.val_mul, Units.val_mul, hdiag_conj]
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hs00, hs10, hi00, hi01]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hs01, hs11, hi00, hi01]; ring⟩,
        ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hs00, hs10, hi10, hi11]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hs01, hs11, hi10, hi11]; ring⟩⟩
    let g := (glUpperOne v x * (localIwahoriSwap v c).1)⁻¹ * δ *
      (glUpperOne v x * (localIwahoriSwap v c).1)
    have hg_det : Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
      have : g.det = δ.det := by
        dsimp only [g]; rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
      rwa [this]
    have hg01 : g.1 0 1 = 0 := by rw [hsome_conj]; rfl
    have hg00 : Valued.v (g.1 0 0) = WithZero.exp (-(m₂ : ℤ)) := by rw [hsome_conj]; exact hm₂
    have hg11 : Valued.v (g.1 1 1) = WithZero.exp (-(m₁ : ℤ)) := by rw [hsome_conj]; exact hm₁
    have hg10_lt_iff : Valued.v (g.1 1 0) < WithZero.exp (-(m₀ : ℤ)) ↔
        Valued.v (x + (repRes v c : New.LocInt v)) < WithZero.exp (d₀ : ℤ) := by
      rw [hsome_conj]
      change Valued.v ((lam₁ - lam₂) * (x + (repRes v c : New.LocInt v))) < WithZero.exp (-(m₀ : ℤ)) ↔ _
      have hsub_v : Valued.v (lam₁ - lam₂) = WithZero.exp (-(c_diff : ℤ)) := by
        rw [show lam₁ - lam₂ = -(lam₂ - lam₁) by ring, Valuation.map_neg, hdiff]
      rw [map_mul, hsub_v]
      constructor <;> intro hlt
      · calc Valued.v (x + (repRes v c : New.LocInt v))
            = WithZero.exp (c_diff : ℤ) * (WithZero.exp (-(c_diff : ℤ)) * Valued.v _) := by
              rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ < WithZero.exp (c_diff : ℤ) * WithZero.exp (-(m₀ : ℤ)) :=
              mul_lt_mul_of_pos_left hlt WithZero.exp_pos
          _ = WithZero.exp (d₀ : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
      · calc WithZero.exp (-(c_diff : ℤ)) * Valued.v (x + (repRes v c : New.LocInt v))
            < WithZero.exp (-(c_diff : ℤ)) * WithZero.exp (d₀ : ℤ) :=
              mul_lt_mul_of_pos_left hlt WithZero.exp_pos
          _ = WithZero.exp (-(m₀ : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    by_cases hy_lt : Valued.v (x + (repRes v c : New.LocInt v)) < WithZero.exp (d₀ : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_lt h]
      have hg10_lt := hg10_lt_iff.mpr hy_lt
      have hg_int : ∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m₀ : ℤ)) := by
        rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by rw [hg00]; exact WithZero.exp_le_exp.mpr (by dsimp only [m₀]; omega),
          by rw [hg01, Valuation.map_zero]; exact zero_le⟩,
          ⟨hg10_lt.le,
          by rw [hg11]; exact WithZero.exp_le_exp.mpr (by dsimp only [m₀]; omega)⟩⟩
      rcases le_total m₂ m₁ with h21 | h12
      · have hm0_eq : m₀ = m₂ := min_eq_right h21
        rw [hm0_eq] at hg_int hg10_lt ⊢
        rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k g).1 m₂ (by omega) hg_int hg_det hg10_lt hg00,
          show g.1 0 0 = lam₂ from by rw [hsome_conj]; rfl, hχ₂, mul_one]
      · have hm0_eq : m₀ = m₁ := min_eq_left h12
        by_cases hlt12 : m₁ < m₂
        · rw [hm0_eq] at hg_int hg10_lt ⊢
          rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k g).2 m₁ (by omega) hg_int hg_det hg10_lt hg11]
          have hdiv : (g.det : New.LocField v) / g.1 1 1 = lam₂ := by
            have hdet_g : (g.det : New.LocField v) = lam₁ * lam₂ := by
              have : g.det = δ.det := by
                dsimp only [g]; rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
              rw [this]; change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
            rw [hdet_g, show g.1 1 1 = lam₁ from by rw [hsome_conj]; rfl]
            field_simp [hlam₁_ne]
          rw [hdiv, hχ₂, mul_one]
        · have heq21 : m₂ = m₁ := by omega
          have hm0_eq' : m₀ = m₂ := by dsimp only [m₀]; omega
          rw [hm0_eq'] at hg_int hg10_lt ⊢
          rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k g).1 m₂ (by omega) hg_int hg_det hg10_lt hg00,
            show g.1 0 0 = lam₂ from by rw [hsome_conj]; rfl, hχ₂, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_lt]
      dsimp only [iwahoriPsi]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a ha_le g]
      refine ite_eq_right_iff.mpr fun hcond ↦ ?_
      exfalso
      let m' := min a (k - a)
      rcases lt_or_ge m' m₀ with hlt | hge
      · have h00' : Valued.v (g.1 0 0) < WithZero.exp (-(m' : ℤ)) := by
          rw [hg00]; exact WithZero.exp_lt_exp.mpr (by dsimp only [m₀] at hlt; omega)
        have h11' : Valued.v (g.1 1 1) < WithZero.exp (-(m' : ℤ)) := by
          rw [hg11]; exact WithZero.exp_lt_exp.mpr (by dsimp only [m₀] at hlt; omega)
        have hc4 := hcond.2.2.2
        split_ifs at hc4
        · exact h11'.ne hc4
        · exact h00'.ne hc4
        · exact h00'.ne hc4.1
      · have h10_ge : WithZero.exp (-(m₀ : ℤ)) ≤ Valued.v (g.1 1 0) :=
          not_lt.mp (fun hlt ↦ hy_lt (hg10_lt_iff.mp hlt))
        have h10_lt : Valued.v (g.1 1 0) < WithZero.exp (-(m' : ℤ)) := hcond.2.2.1
        exact lt_irrefl _ (h10_ge.trans_lt (h10_lt.trans_le (WithZero.exp_le_exp.mpr (by omega))))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
