module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP20
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP25
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma ell_J_eval {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m d s₀ : ℕ) (e_ram : ℕ) (he_ram : e_ram = 1 ∨ e_ram = 2)
    (p₀ q₀ a₀ b₀ : New.LocField v) (δ' : GL (Fin 2) (New.LocField v))
    (hδ'_mat : δ'.1 = ellToMat p₀ q₀ ⟨a₀, b₀⟩)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (ha₀_le : Valued.v a₀ ≤ WithZero.exp (-(m : ℤ)))
    (hb₀_v : Valued.v b₀ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)))
    (hδ'_nm : Valued.v (ellNm (⟨a₀, b₀⟩ : EllAlg p₀ q₀)) = WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let E := New.LocField v
    let ϖ_v := New.uniformizer v
    let h_d : GL (Fin 2) E := diagGL2 (1 : Eˣ) (ϖ_v ^ d)
    J_fn v m (h_d⁻¹ * δ' * h_d) =
      ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0 := by
  intro E ϖ_v h_d
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  dsimp only [J_fn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hs_inv : (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_v)⁻¹ ^ j =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ_v⁻¹ ^ j) := by
    rw [← map_inv, ← map_pow]
  let M := (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_v)⁻¹ ^ j * (h_d⁻¹ * δ' * h_d)
  have hM_det : Valued.v M.1.det = WithZero.exp (-((2 * (m - j) : ℕ) : ℤ)) := by
    have h1 : Valued.v (h_d⁻¹ * δ' * h_d).1.det = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
        det_val_inv_GL, map_inv₀, mul_right_comm,
        inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact h_d.det.ne_zero)),
        one_mul, hδ'_mat, ellToMat_det]
      exact hδ'_nm
    dsimp only [M]
    rw [hs_inv, Units.val_mul, Matrix.det_mul, map_mul, scalar_GL2_det,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_pow, map_inv₀, hϖ_v, h1,
      ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, ← WithZero.exp_add]
    congr 1; omega
  have hinv_d : (h_d⁻¹).1 = Matrix.diagonal ![1, ϖ_v.1 ^ (-((d : ℤ)))] := by
    have hu : (ϖ_v ^ d)⁻¹ = ϖ_v ^ (-((d : ℤ))) := by rw [← zpow_natCast, ← zpow_neg]
    change ((diagGL2 (1 : Eˣ) (ϖ_v ^ d))⁻¹).1 = _
    rw [diagGL2_inv, inv_one, hu]
    refine Matrix.ext fun a b ↦ ?_
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · simp [diagGL2_val, Units.val_one]
    · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [diagGL2_val]
    · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [diagGL2_val]
    · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp [diagGL2_val]
  have hd_val : h_d.1 = Matrix.diagonal ![1, (ϖ_v.1 : E) ^ d] := by
    refine Matrix.ext fun a b ↦ ?_
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · simp [h_d, diagGL2_val, Units.val_one]
    · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [h_d, diagGL2_val]
    · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [h_d, diagGL2_val]
    · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp [h_d, diagGL2_val, Units.val_pow_eq_pow_val]
  have hs_mat : ((Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_v)⁻¹ ^ j).1 =
      Matrix.diagonal ![ϖ_v.1 ^ (-((j : ℤ))), ϖ_v.1 ^ (-((j : ℤ)))] := by
    rw [hs_inv]
    have hu : ((ϖ_v⁻¹ ^ j : Eˣ) : E) = ϖ_v.1 ^ (-((j : ℤ))) := by
      rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, ← zpow_natCast, inv_zpow, zpow_neg]
    rw [show ((Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ_v⁻¹ ^ j)).1) =
        Matrix.scalar (Fin 2) ((ϖ_v⁻¹ ^ j : Eˣ) : E) from rfl, hu]
    refine Matrix.ext fun a b ↦ ?_
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · simp [Matrix.scalar_apply]
    · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [Matrix.scalar_apply]
    · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [Matrix.scalar_apply]
    · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [Matrix.scalar_apply]
  have hM_mat : M.1 = !![ϖ_v.1 ^ (-((j : ℤ))) * a₀,
        -ϖ_v.1 ^ (-((j : ℤ))) * q₀ * b₀ * ϖ_v.1 ^ d;
        ϖ_v.1 ^ (-((j + d : ℤ))) * b₀,
        ϖ_v.1 ^ (-((j : ℤ))) * (a₀ + p₀ * b₀)] := by
    dsimp only [M]
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hs_mat, hinv_d,
      hδ'_mat, hd_val, diag_mul_mat2, mat2_mul_diag, diag_mul_mat2]
    refine Matrix.ext fun a b ↦ ?_
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · simp [ellToMat]
    · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [ellToMat]; ring
    · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [ellToMat]
      simp only [zpow_add₀ ϖ_v.ne_zero, zpow_neg, zpow_natCast]; ring
    · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; simp [ellToMat]
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero d ϖ_v.ne_zero), one_mul]
  have hM00 : M.1 0 0 = ϖ_v.1 ^ (-((j : ℤ))) * a₀ := by rw [hM_mat]; rfl
  have hM01 : M.1 0 1 = -ϖ_v.1 ^ (-((j : ℤ))) * q₀ * b₀ * ϖ_v.1 ^ d := by rw [hM_mat]; rfl
  have hM10 : M.1 1 0 = ϖ_v.1 ^ (-((j + d : ℤ))) * b₀ := by rw [hM_mat]; rfl
  have hM11 : M.1 1 1 = ϖ_v.1 ^ (-((j : ℤ))) * (a₀ + p₀ * b₀) := by rw [hM_mat]; rfl
  have h_all_iff : (∀ a b : Fin 2, Valued.v (M a b) ≤ 1) ↔ j + d ≤ m + s₀ := by
    have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
      rcases he_ram with rfl | rfl
      · simp only [↓reduceIte, le_refl]
      · simp only [OfNat.ofNat_ne_one, ↓reduceIte, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h00_ok : Valued.v (M.1 0 0) ≤ 1 := by
      rw [hM00, map_mul, map_zpow₀, hϖ_v,
        ← WithZero.exp_zsmul, smul_eq_mul, show (-((j : ℤ)) * -1) = (j : ℤ) by ring]
      calc WithZero.exp (j : ℤ) * Valued.v a₀
          ≤ WithZero.exp (j : ℤ) * WithZero.exp (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left ha₀_le zero_le
        _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h01_ok : Valued.v (M.1 0 1) ≤ 1 := by
      rw [hM01, show -ϖ_v.1 ^ (-((j : ℤ))) * q₀ * b₀ * ϖ_v.1 ^ d =
          -(ϖ_v.1 ^ (-((j : ℤ))) * q₀ * b₀ * ϖ_v.1 ^ d) by ring,
        Valuation.map_neg Valued.v, map_mul, map_mul, map_mul, map_zpow₀, map_pow,
        hϖ_v, hq₀, hb₀_v, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, smul_eq_mul, nsmul_eq_mul]
      calc WithZero.exp (-((j : ℤ)) * -1) *
            (if e_ram = 1 then 1 else WithZero.exp (-1)) *
            WithZero.exp (-((m + s₀ : ℕ) : ℤ)) * WithZero.exp ((d : ℤ) * -1)
          ≤ WithZero.exp (j : ℤ) * 1 * WithZero.exp (-((m + s₀ : ℕ) : ℤ)) * 1 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul
                (by rw [show -((j : ℤ)) * -1 = (j : ℤ) by ring]) hk_le zero_le zero_le)
                le_rfl zero_le zero_le)
                (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) zero_le zero_le
        _ ≤ 1 := by
            rw [mul_one, mul_one, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h11_ok : Valued.v (M.1 1 1) ≤ 1 := by
      rw [hM11, map_mul, map_zpow₀, hϖ_v,
        ← WithZero.exp_zsmul, smul_eq_mul, show -((j : ℤ)) * -1 = (j : ℤ) by ring]
      have hpb : Valued.v (p₀ * b₀) ≤ WithZero.exp (-(m : ℤ)) := by
        rw [map_mul, hb₀_v]
        calc Valued.v p₀ * WithZero.exp (-((m + s₀ : ℕ) : ℤ))
            ≤ 1 * WithZero.exp (-(m : ℤ)) :=
              mul_le_mul (le_trans hp₀ hk_le) (WithZero.exp_le_exp.mpr (by omega)) zero_le zero_le
          _ = WithZero.exp (-(m : ℤ)) := one_mul _
      calc WithZero.exp (j : ℤ) * Valued.v (a₀ + p₀ * b₀)
          ≤ WithZero.exp (j : ℤ) * WithZero.exp (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left (Valued.v.map_add_le ha₀_le hpb) zero_le
        _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h10_v : Valued.v (M.1 1 0) = WithZero.exp ((j + d : ℤ) - ((m + s₀ : ℕ) : ℤ)) := by
      rw [hM10, map_mul, map_zpow₀, hϖ_v, hb₀_v, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add]
      congr 1; ring
    constructor
    · intro h
      have h10 : Valued.v (M.1 1 0) ≤ 1 := h 1 0
      rw [h10_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h10
      omega
    · intro hle a b
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact h00_ok
      · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h01_ok
      · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        rw [h10_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h11_ok
  have hI : I_fn v (2 * (m - j)) M = if j + d ≤ m + s₀ then 1 else 0 := by
    dsimp only [I_fn]
    simp only [hM_det, and_true, h_all_iff]
  change (-(v.q : ℂ)) ^ j * I_fn v (2 * (m - j)) M = _
  rw [hI]
  split_ifs <;> simp only [mul_one, mul_zero]

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
