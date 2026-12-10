module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP12
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormInert
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Inert Split Non-Norm Orbital Vanishing

Proves `local_orbital_inert_split_nonNorm`: at an inert place `w` over `v`, if a regular split
element `δ ∈ GL₂(F_v)` has eigenvalues `αu, βu` that are both non-norms (`localQuadChar = -1`),
then the local orbital integral of `localConvPow v K_v (localInertBaseFn v) n` vanishes on `δ`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCNN

lemma val_odd_of_localQuadChar_neg_one {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (x : (New.LocField (w.below F))ˣ) (hx : localQuadChar F d w hwσ x = -1) :
    ∃ a : ℤ, Valued.v (x : New.LocField (w.below F)) = WithZero.exp (-(2 * a + 1)) := by
  let v := w.below F
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr x.ne_zero)
  let t : ℤ := Multiplicative.toAdd k
  have htx : Valued.v (x : New.LocField v) = WithZero.exp t := by
    rw [← hk]; rfl
  rcases Int.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have heven : Valued.v (x : New.LocField v) = WithZero.exp (2 * m) := by
      rw [htx, hm]; congr 1; omega
    have h1 := inert_even_v_is_localNorm hd hd8 h2 hσ hwσ hinert x m heven
    rw [h1] at hx
    norm_num at hx
  · refine ⟨-(m + 1), ?_⟩
    rw [htx, hm]
    congr 1; omega

lemma split_O_odd_diag_eval {F : Type} [Field F] [NumberField F] (v : New.FinPlace F)
    (m : ℕ) (αu βu : (New.LocField v)ˣ) (a₀ b₀ : ℤ)
    (hne : αu.1 ≠ βu.1)
    (hvα : Valued.v αu.1 = WithZero.exp (-(2 * a₀ + 1)))
    (hvβ : Valued.v βu.1 = WithZero.exp (-(2 * b₀ + 1)))
    (hsum : a₀ + b₀ + 1 = (m : ℤ))
    (hdet_eq : Valued.v (αu.1 * βu.1) = WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let K_v := New.localIntGL (Fin 2) v
    let Λ_v := QBCI.diagLattice (New.uniformizer v)
    let δ₀ := QBCI.diagGL2 αu βu
    {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) |
      QBCI.J_fn v m (x.out⁻¹ * δ₀ * x.out) ≠ 0}.Finite ∧
    (∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _),
      QBCI.J_fn v m (x.out⁻¹ * δ₀ * x.out)) = 0 := by
  intro K_v Λ_v δ₀
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  let k₀ : ℤ := min a₀ b₀
  let Z₀ := QBCI.diagSubgroup (New.LocField v)
  let f_v (g : GL (Fin 2) (New.LocField v)) : ℂ := QBCI.J_fn v m (g⁻¹ * δ₀ * g)
  have hf_v_inv : ∀ a b : GL (Fin 2) (New.LocField v),
      DoubleCoset.mk Z₀ K_v a = DoubleCoset.mk Z₀ K_v b → f_v a = f_v b := by
    intro a b hab
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hz' : δ₀ * z = z * δ₀ :=
      QBCI.diagSubgroup_comm δ₀ ((QBCI.diagSubgroup_eq_range _).mpr ⟨αu, βu, rfl⟩) z hz
    have heq : (z * a * k)⁻¹ * δ₀ * (z * a * k) = k⁻¹ * (a⁻¹ * δ₀ * a) * k := by
      calc (z * a * k)⁻¹ * δ₀ * (z * a * k) = k⁻¹ * a⁻¹ * (z⁻¹ * (δ₀ * z)) * a * k := by
            simp only [mul_inv_rev, mul_assoc]
        _ = k⁻¹ * a⁻¹ * (z⁻¹ * (z * δ₀)) * a * k := by rw [hz']
        _ = k⁻¹ * (a⁻¹ * δ₀ * a) * k := by group
    dsimp only [f_v]
    rw [heq, QBCI.J_fn_biInv v m (K_v.inv_mem hk) hk]
  have hΛv_eval (q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :
      f_v ((QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v q).out) = f_v (QBCI.uMat q.out) := by
    refine hf_v_inv _ _ (DoubleCoset.eq.mpr ?_)
    have hmk : DoubleCoset.mk Λ_v K_v (QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v q).out =
        DoubleCoset.mk Λ_v K_v (QBCI.uMat q.out) := Quotient.out_eq _
    obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp hmk
    exact ⟨l, QBCI.diagLattice_le_diagSubgroup ϖ_v hl, k, hk, heq⟩
  by_cases hk₀ : k₀ < 0
  · have hf0 (x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _)) : f_v x.out = 0 := by
      let q := (QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v).symm x
      have hx : x = QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v q :=
        ((QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v).apply_symm_apply x).symm
      rw [hx, hΛv_eval]
      dsimp only [f_v, QBCI.J_fn]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hI0 : QBCI.I_fn v (2 * (m - j))
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
            ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) = 0 := by
        dsimp only [QBCI.I_fn]
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨h_int, _⟩
        have hs_inv : (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j =
            Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) := by
          rw [← map_inv, ← map_pow]
        have h00_v : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
            ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 0 0) =
            WithZero.exp ((j : ℤ) - (2 * a₀ + 1)) := by
          rw [hs_inv, QBCI.scalar_GL2_mul_apply,
            show ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out) 0 0 = αu.1 from by
              rw [QBCI.uMat_inv_diag_uMat]; rfl,
            Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
            hϖ_v, hvα, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
            ← WithZero.exp_add]
          congr 1; ring
        have h11_v : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
            ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 1 1) =
            WithZero.exp ((j : ℤ) - (2 * b₀ + 1)) := by
          rw [hs_inv, QBCI.scalar_GL2_mul_apply,
            show ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out) 1 1 = βu.1 from by
              rw [QBCI.uMat_inv_diag_uMat]; rfl,
            Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
            hϖ_v, hvβ, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
            ← WithZero.exp_add]
          congr 1; ring
        have h00_le := h_int 0 0
        have h11_le := h_int 1 1
        rw [h00_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h00_le
        rw [h11_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h11_le
        omega
      rw [hI0, mul_zero]
    exact ⟨Set.finite_empty.subset fun x hx ↦ hx (hf0 x), by rw [tsum_congr fun x ↦ hf0 x, tsum_zero]⟩
  · have hk₀_ge : 0 ≤ k₀ := le_of_not_gt hk₀
    have ha₀_ge : 0 ≤ a₀ := le_trans hk₀_ge (min_le_left _ _)
    have hb₀_ge : 0 ≤ b₀ := le_trans hk₀_ge (min_le_right _ _)
    have hva_le : Valued.v αu.1 ≤ 1 := by rw [hvα, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hvb_le : Valued.v βu.1 ≤ 1 := by rw [hvβ, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hv_ab_ne : Valued.v (αu.1 - βu.1) ≠ 0 := Valued.v.ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨ec, hec⟩ := WithZero.ne_zero_iff_exists.mp hv_ab_ne
    let c : ℕ := (-Multiplicative.toAdd ec).natAbs
    have hc_eq : (c : ℤ) = -Multiplicative.toAdd ec := by
      have hle : Multiplicative.toAdd ec ≤ 0 := by
        have hv1 : Valued.v (αu.1 - βu.1) ≤ 1 := Valued.v.map_sub_le hva_le hvb_le
        rw [← hec, show (ec : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ec) from rfl,
          ← WithZero.exp_zero, WithZero.exp_le_exp] at hv1
        exact hv1
      simp only [c]; omega
    have hv_ab : Valued.v (αu.1 - βu.1) = WithZero.exp (-(c : ℤ)) := by
      rw [← hec, hc_eq, neg_neg]; rfl
    have h2k_le_c : 2 * k₀ + 1 ≤ (c : ℤ) := by
      have hle : Valued.v (αu.1 - βu.1) ≤ max (Valued.v αu.1) (Valued.v βu.1) :=
        Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)
      rw [hv_ab, hvα, hvβ] at hle
      rcases le_max_iff.mp hle with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega
    have h2k_le_m : 2 * k₀ + 1 ≤ (m : ℤ) := by omega
    have h_term_val (j : ℕ) (hj : j ∈ Finset.range (m + 1)) (q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :
        QBCI.I_fn v (2 * (m - j)) ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
            ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) =
          if (j : ℤ) ≤ 2 * k₀ + 1 ∧ Valued.v q.out ≤ WithZero.exp ((c : ℤ) - j) then 1 else 0 := by
      rw [Finset.mem_range] at hj
      have hs_inv : (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j =
          Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) := by
        rw [← map_inv, ← map_pow]
      have h00_v : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 0 0) =
          WithZero.exp ((j : ℤ) - (2 * a₀ + 1)) := by
        rw [hs_inv, QBCI.scalar_GL2_mul_apply,
          show ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out) 0 0 = αu.1 from by
            rw [QBCI.uMat_inv_diag_uMat]; rfl,
          Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
          hϖ_v, hvα, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
          ← WithZero.exp_add]
        congr 1; ring
      have h11_v : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 1 1) =
          WithZero.exp ((j : ℤ) - (2 * b₀ + 1)) := by
        rw [hs_inv, QBCI.scalar_GL2_mul_apply,
          show ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out) 1 1 = βu.1 from by
            rw [QBCI.uMat_inv_diag_uMat]; rfl,
          Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
          hϖ_v, hvβ, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
          ← WithZero.exp_add]
        congr 1; ring
      have h10_0 : (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 1 0) = 0 := by
        rw [hs_inv, QBCI.scalar_GL2_mul_apply,
          show ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out) 1 0 = 0 from by
            rw [QBCI.uMat_inv_diag_uMat]; rfl,
          mul_zero]
      have h01_v : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 0 1) =
          WithZero.exp ((j : ℤ) - (c : ℤ)) * Valued.v q.out := by
        rw [hs_inv, QBCI.scalar_GL2_mul_apply,
          show ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out) 0 1 = (αu.1 - βu.1) * q.out from by
            rw [QBCI.uMat_inv_diag_uMat]; rfl,
          Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_mul, map_pow, map_inv₀,
          hϖ_v, hv_ab, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
          ← mul_assoc, ← WithZero.exp_add]
        congr 1; congr 1; ring
      have hdet_ok : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out))).1.det = WithZero.exp (-((2 * (m - j) : ℕ) : ℤ)) := by
        have hs_det : (Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j)).1.det =
            ((New.uniformizer v : New.LocField v)⁻¹) ^ (2 * j) := by
          rw [QBCI.scalar_GL2_det, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
            ← pow_mul, mul_comm j 2]
        have hδ₀_det : Valued.v ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out).1.det =
            WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
          have hu_ne : Valued.v (QBCI.uMat q.out).1.det ≠ 0 :=
            Valued.v.ne_zero_iff.mpr (Units.ne_zero (QBCI.uMat q.out).det)
          rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
            QBCI.det_val_inv_GL, map_inv₀, mul_right_comm, inv_mul_cancel₀ hu_ne, one_mul]
          have hdiag_det : δ₀.1.det = αu.1 * βu.1 := by
            simp only [δ₀, QBCI.diagGL2_val, Matrix.det_diagonal, Fin.prod_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [hdiag_det, hdet_eq]
        rw [hs_inv, Units.val_mul, Matrix.det_mul, map_mul, hs_det, hδ₀_det, map_pow, map_inv₀,
          hϖ_v, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
        congr 1; omega
      have h01_iff : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) 0 1) ≤ 1 ↔
          Valued.v q.out ≤ WithZero.exp ((c : ℤ) - j) := by
        rw [h01_v]
        constructor
        · intro h
          calc Valued.v q.out
              = WithZero.exp ((c : ℤ) - j) * (WithZero.exp ((j : ℤ) - c) * Valued.v q.out) := by
                rw [← mul_assoc, ← WithZero.exp_add, show (c : ℤ) - ↑j + (↑j - ↑c) = 0 by ring,
                  WithZero.exp_zero, one_mul]
            _ ≤ WithZero.exp ((c : ℤ) - j) * 1 := mul_le_mul_of_nonneg_left h zero_le
            _ = WithZero.exp ((c : ℤ) - j) := mul_one _
        · intro h
          calc WithZero.exp ((j : ℤ) - c) * Valued.v q.out
              ≤ WithZero.exp ((j : ℤ) - c) * WithZero.exp ((c : ℤ) - j) :=
                mul_le_mul_of_nonneg_left h zero_le
            _ = 1 := by
              rw [← WithZero.exp_add, show (j : ℤ) - ↑c + (↑c - ↑j) = 0 by ring, WithZero.exp_zero]
      have h_all_iff : (∀ i' j' : Fin 2, Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) i' j') ≤ 1) ↔
          ((j : ℤ) ≤ 2 * k₀ + 1 ∧ Valued.v q.out ≤ WithZero.exp ((c : ℤ) - j)) := by
        constructor
        · intro h
          have h00 := h 0 0; have h11 := h 1 1; have h01 := h 0 1
          rw [h00_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h00
          rw [h11_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h11
          rw [h01_iff] at h01
          exact ⟨by omega, h01⟩
        · rintro ⟨hj_le, hq_le⟩ i' j'
          rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
          · rw [h00_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
          · obtain rfl := Fin.eq_zero j''; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
            exact h01_iff.mpr hq_le
          · obtain rfl := Fin.eq_zero i''; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
            rw [h10_0, map_zero]; exact zero_le
          · obtain rfl := Fin.eq_zero i''; obtain rfl := Fin.eq_zero j''
            rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
            rw [h11_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      dsimp only [QBCI.I_fn]
      simp only [hdet_ok, and_true, h_all_iff]
    let K : ℕ := k₀.natAbs
    have hK : (K : ℤ) = k₀ := by omega
    let S_c : Set (New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :=
      {q | Valued.v q.out ≤ WithZero.exp (c : ℤ)}
    have hSc_fin := (QBCI.card_ball_quotient_LocInt v c).1
    have h_supp_sub : {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) | f_v x.out ≠ 0} ⊆
        (QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v) '' S_c := by
      intro x hx
      let q := (QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v).symm x
      have hxq : x = QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v q :=
        ((QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v).apply_symm_apply x).symm
      rw [Set.mem_ofPred_eq, hxq, hΛv_eval] at hx
      dsimp only [f_v, QBCI.J_fn] at hx
      obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have hI_ne : QBCI.I_fn v (2 * (m - j)) ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j *
          ((QBCI.uMat q.out)⁻¹ * δ₀ * QBCI.uMat q.out)) ≠ 0 := right_ne_zero_of_mul hj_ne
      rw [h_term_val j hj q] at hI_ne
      split_ifs at hI_ne with hc
      · exact ⟨q, le_trans hc.2 (WithZero.exp_le_exp.mpr (by omega)), hxq.symm⟩
      · exact absurd rfl hI_ne
    have hv_fin : {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) | f_v x.out ≠ 0}.Finite :=
      (hSc_fin.image (QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v)).subset h_supp_sub
    refine ⟨hv_fin, ?_⟩
    have h_sum_eq : (∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _), f_v x.out) =
        ∑' q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup, f_v (QBCI.uMat q.out) := by
      rw [← Equiv.tsum_eq (QBCI.diagDoubleCosetEquiv v ϖ_v hϖ_v) (fun x ↦ f_v x.out)]
      exact tsum_congr fun q ↦ hΛv_eval q
    have h_supp_q : ∀ q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup,
        q ∉ hSc_fin.toFinset → f_v (QBCI.uMat q.out) = 0 := by
      intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      dsimp only [f_v, QBCI.J_fn]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [h_term_val j hj q]
      have hnot : ¬ ((j : ℤ) ≤ 2 * k₀ + 1 ∧ Valued.v q.out ≤ WithZero.exp ((c : ℤ) - j)) := fun hc ↦
        hq (le_trans hc.2 (WithZero.exp_le_exp.mpr (by omega)))
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, mul_zero]
    change (∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _), f_v x.out) = 0
    rw [h_sum_eq, tsum_eq_sum h_supp_q]
    have h_eval_q (q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :
        f_v (QBCI.uMat q.out) = ∑ j ∈ Finset.range (2 * K + 2), (-(v.q : ℂ)) ^ j *
          (if Valued.v q.out ≤ WithZero.exp ((c - j : ℕ) : ℤ) then 1 else 0) := by
      dsimp only [f_v, QBCI.J_fn]
      have hsub : Finset.range (2 * K + 2) ⊆ Finset.range (m + 1) := fun x hx ↦ by
        rw [Finset.mem_range] at hx ⊢; omega
      rw [← Finset.sum_subset hsub fun j hj1 hj2 ↦ by
        rw [Finset.mem_range] at hj1 hj2
        rw [h_term_val j (Finset.mem_range.mpr hj1) q]
        have hnot : ¬ ((j : ℤ) ≤ 2 * k₀ + 1 ∧ Valued.v q.out ≤ WithZero.exp ((c : ℤ) - j)) := fun _ ↦
          by omega
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, mul_zero]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [h_term_val j (hsub hj) q]
      have hj_le : (j : ℤ) ≤ 2 * k₀ + 1 := by omega
      have hcj : ((c - j : ℕ) : ℤ) = (c : ℤ) - j := by omega
      simp only [hj_le, true_and, hcj]
    rw [Finset.sum_congr rfl fun q _ ↦ h_eval_q q, Finset.sum_comm]
    have h_inner (j : ℕ) (hj : j ∈ Finset.range (2 * K + 2)) :
        (∑ q ∈ hSc_fin.toFinset, (-(v.q : ℂ)) ^ j *
          (if Valued.v q.out ≤ WithZero.exp ((c - j : ℕ) : ℤ) then 1 else 0)) =
        (-(1 : ℂ)) ^ j * (v.q : ℂ) ^ c := by
      rw [Finset.mem_range] at hj
      rw [← Finset.mul_sum]
      let S_j : Set (New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :=
        {q | Valued.v q.out ≤ WithZero.exp ((c - j : ℕ) : ℤ)}
      have hSj := QBCI.card_ball_quotient_LocInt v (c - j)
      have hSj_sub : hSj.1.toFinset ⊆ hSc_fin.toFinset := fun q hq ↦ by
        rw [Set.Finite.mem_toFinset] at hq ⊢
        exact le_trans hq (WithZero.exp_le_exp.mpr (by omega))
      have h_sum_ite : (∑ q ∈ hSc_fin.toFinset,
          if Valued.v q.out ≤ WithZero.exp ((c - j : ℕ) : ℤ) then (1 : ℂ) else 0) =
          (v.q : ℂ) ^ (c - j) := by
        rw [← Finset.sum_subset hSj_sub fun q _ hqn ↦ by
          rw [Set.Finite.mem_toFinset] at hqn
          exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hqn]
        have h_all1 : ∀ q ∈ hSj.1.toFinset,
            (if Valued.v q.out ≤ WithZero.exp ((c - j : ℕ) : ℤ) then (1 : ℂ) else 0) = 1 := fun q hq ↦ by
          rw [Set.Finite.mem_toFinset] at hq
          exact ite_eq_left_iff.mpr fun hc ↦ absurd hq hc
        rw [Finset.sum_congr rfl h_all1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_eq : hSj.1.toFinset.card = Nat.card S_j := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset hSj.1)
        rw [hcard_eq, hSj.2]
        norm_cast
      rw [h_sum_ite]
      calc (-(v.q : ℂ)) ^ j * (v.q : ℂ) ^ (c - j)
          = (-1 : ℂ) ^ j * ((v.q : ℂ) ^ j * (v.q : ℂ) ^ (c - j)) := by
              rw [neg_eq_neg_one_mul, mul_pow]; ring
        _ = (-1 : ℂ) ^ j * (v.q : ℂ) ^ c := by rw [← pow_add, show j + (c - j) = c by omega]
    rw [Finset.sum_congr rfl h_inner, ← Finset.sum_mul]
    have h_alt : (∑ j ∈ Finset.range (2 * K + 2), (-1 : ℂ) ^ j) = 0 := by
      rw [show 2 * K + 2 = (2 * K + 1) + 1 by omega, Finset.sum_range_succ]
      have h_even_sum : (∑ j ∈ Finset.range (2 * K + 1), (-1 : ℂ) ^ j) = 1 := by
        clear * -
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have he : (-1 : ℂ) ^ (2 * K + 1) = -1 := by simp [pow_add, pow_mul]
          have ho : (-1 : ℂ) ^ (2 * K + 2) = 1 := by simp [pow_add, pow_mul]
          rw [he, ho]; ring
      have h_last : (-1 : ℂ) ^ (2 * K + 1) = -1 := by simp [pow_add, pow_mul]
      rw [h_even_sum, h_last]; ring
    rw [h_alt, zero_mul]


end Lib.HilbertGalois.QBCNN

