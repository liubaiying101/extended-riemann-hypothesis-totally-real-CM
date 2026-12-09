module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP20
public import Lib.Weil.Unramified.HeckeGL
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma norm_ell_conj_companion {E : Type*} [Field E]
    (δ : GL (Fin 2) E) (hirred : ¬ ∃ α : E, α ^ 2 - δ.1.trace * α + (δ.det : E) = 0) :
    ∃ P : GL (Fin 2) E, P⁻¹ * δ * P =
      Matrix.GeneralLinearGroup.mk'' (ellCompanion δ.1.trace (δ.det : E))
        (by rw [ellCompanion, Matrix.det_fin_two]; simp; exact δ.det.ne_zero) := by
  have h10 : δ 1 0 ≠ 0 := by
    intro h0
    apply hirred
    refine ⟨δ 0 0, ?_⟩
    have htr : δ.1.trace = δ 0 0 + δ 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    have hdet : (δ.det : E) = δ 0 0 * δ 1 1 := by simp [Matrix.det_fin_two, h0]
    rw [htr, hdet]; ring
  let M : Matrix (Fin 2) (Fin 2) E := !![1, δ 0 0; 0, δ 1 0]
  have hM_det : M.det ≠ 0 := by simpa [M, Matrix.det_fin_two] using h10
  let P : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk'' M hM_det.isUnit
  refine ⟨P, ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change (δ.1 * M) i j = (M * ellCompanion δ.1.trace (δ.det : E)) i j
  have htr : δ.1.trace = δ 0 0 + δ 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : (δ.det : E) = δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 := by simp [Matrix.det_fin_two]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [M, ellCompanion, Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [M, ellCompanion, Matrix.mul_apply, Fin.sum_univ_two, htr, hdet]; ring
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [M, ellCompanion, Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [M, ellCompanion, Matrix.mul_apply, Fin.sum_univ_two, htr, hdet]; ring

lemma centralizer_companion {E : Type*} [Field E] {t n : E}
    (g : GL (Fin 2) E)
    (hcomm : g.1 * ellCompanion t n = ellCompanion t n * g.1) :
    ∃ x : EllAlg t n, x ≠ 0 ∧ g.1 = ellToMat t n x := by
  have h00 := congrFun (congrFun hcomm 0) 0
  have h10 := congrFun (congrFun hcomm 1) 0
  simp only [ellCompanion, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, zero_add, mul_one,
    one_mul] at h00 h10
  have h01 : g 0 1 = -n * g 1 0 := by linear_combination h00
  have h11 : g 1 1 = g 0 0 + t * g 1 0 := by linear_combination h10
  refine ⟨⟨g 0 0, g 1 0⟩, fun h0 ↦ g.det.ne_zero ?_, ?_⟩
  · have hre : g 0 0 = 0 := congrArg EllAlg.re h0
    have him : g 1 0 = 0 := congrArg EllAlg.im h0
    change g.1.det = 0
    rw [Matrix.det_fin_two, hre, him, h01, h11]; simp
  · refine Matrix.ext fun i j ↦ ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h01
    · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; rfl
    · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h11

lemma exists_ell_int_basis {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {t n : New.LocField v} (hreg : t ^ 2 ≠ 4 * n)
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - t * α + n = 0) :
    ∃ (e_ram : ℕ) (η : EllAlg t n),
      (e_ram = 1 ∨ e_ram = 2) ∧ η.im ≠ 0 ∧
      let k_val : WithZero (Multiplicative ℤ) := if e_ram = 1 then 1 else WithZero.exp (-1)
      Valued.v (ellNm η) = k_val ∧ Valued.v (ellTr η) ≤ k_val ∧
      (∀ a b : New.LocField v,
        Valued.v (ellNm (ellCoe t n a + ellCoe t n b * η)) =
          max (Valued.v a ^ 2) (k_val * Valued.v b ^ 2)) ∧
      (e_ram = 1 → ∀ r : New.ResField v,
        r ^ 2 - New.residueOrZero (ellTr η) * r + New.residueOrZero (ellNm η) ≠ 0) := by
  let E := New.LocField v
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  by_cases hodd : ∃ x₀ : EllAlg t n, x₀ ≠ 0 ∧ Odd (Valued.v (ellNm x₀)).log
  · obtain ⟨x₀, hx₀_ne, q, hq⟩ := hodd
    let η : EllAlg t n := ellCoe t n (ϖ_v.1 ^ (q + 1)) * x₀
    have hη_nm : Valued.v (ellNm η) = WithZero.exp (-1) := by
      rw [ellNm_mul, ellNm_coe, map_mul, map_pow, map_zpow₀, hϖ_v]
      have hx₀_v : Valued.v (ellNm x₀) ≠ 0 := Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred hx₀_ne)
      obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp hx₀_v
      have he_log : Multiplicative.toAdd e = 2 * q + 1 := by
        rw [← hq, ← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
          WithZero.log_exp]
      rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        he_log, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, smul_eq_mul, nsmul_eq_mul,
        ← WithZero.exp_add]
      congr 1; ring
    have hη_im : η.im ≠ 0 := by
      intro him
      have h_eq : η = ellCoe t n η.re := EllAlg.ext rfl him
      have heven : Valued.v (ellNm η) = Valued.v η.re ^ 2 := by
        conv_lhs => rw [h_eq]
        rw [ellNm_coe, map_pow]
      rw [hη_nm] at heven
      have hne0 : Valued.v η.re ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at heven
        exact WithZero.exp_ne_zero heven
      obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_inj] at heven
      omega
    have hη_tr : Valued.v (ellTr η) ≤ WithZero.exp (-1) := by
      have hsq : Valued.v (ellTr η) ^ 2 ≤ WithZero.exp (-1) :=
        hη_nm ▸ v_ellTr_sq_le_v_ellNm v hirred η
      rcases eq_or_ne (Valued.v (ellTr η)) 0 with h0 | hne0
      · rw [h0]; exact zero_le
      · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
          ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hsq
        rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
          WithZero.exp_le_exp]
        omega
    refine ⟨2, η, Or.inr rfl, hη_im, hη_nm, hη_tr, fun a b ↦ ?_, fun h2 ↦ by norm_num at h2⟩
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · have h0 : ellCoe t n (0 : E) = 0 := by ext <;> simp
      have hnm0 : ellNm (0 : EllAlg t n) = 0 := by simp [ellNm]
      rw [h0, zero_mul, add_zero, hnm0, map_zero, zero_pow two_ne_zero, mul_zero, max_self]
    · have h0 : ellCoe t n (0 : E) = 0 := by ext <;> simp
      rw [h0, zero_add, ellNm_mul, ellNm_coe, map_mul, hη_nm, mul_comm, map_pow, map_zero,
        zero_pow two_ne_zero, max_eq_right zero_le]
      rfl
    · have h0 : ellCoe t n (0 : E) = 0 := by ext <;> simp
      rw [h0, zero_mul, add_zero, ellNm_coe, map_pow, map_zero, zero_pow two_ne_zero, mul_zero,
        max_eq_left zero_le]
    · have hne : Valued.v (ellNm (ellCoe t n a)) ≠ Valued.v (ellNm (ellCoe t n b * η)) := by
        rw [ellNm_coe, ellNm_mul, ellNm_coe, map_mul, hη_nm, map_pow, map_pow]
        intro heq
        obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr ha)
        obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hb)
        rw [← hea, ← heb,
          show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
          show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
          ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, nsmul_eq_mul, nsmul_eq_mul,
          ← WithZero.exp_add, WithZero.exp_inj] at heq
        push_cast at heq
        omega
      rw [v_ellNm_add_eq_of_ne v hirred hne, ellNm_coe, ellNm_mul, ellNm_coe, map_mul, hη_nm,
        map_pow, map_pow, mul_comm]
      rfl
  · push Not at hodd
    have heven : ∀ x : EllAlg t n, x ≠ 0 → Even (Valued.v (ellNm x)).log := hodd
    have hdisc_ne : t ^ 2 - 4 * n ≠ 0 := sub_ne_zero.mpr hreg
    have hdisc_v : Valued.v (t ^ 2 - 4 * n) ≠ 0 := Valued.v.ne_zero_iff.mpr hdisc_ne
    let M : ℤ := (Valued.v (t ^ 2 - 4 * n)).log
    have hlower (a : E) : M ≤ (Valued.v (ellNm (⟨a, 1⟩ : EllAlg t n))).log := by
      let x : EllAlg t n := ⟨a, 1⟩
      have hne0 : x ≠ 0 := fun h0 ↦ one_ne_zero (congrArg EllAlg.im h0)
      have hnm_ne : Valued.v (ellNm x) ≠ 0 := Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred hne0)
      have hid : ellTr x ^ 2 - 4 * ellNm x = t ^ 2 - 4 * n := by
        simp [x, ellTr, ellNm]; ring
      have hv_le : Valued.v (t ^ 2 - 4 * n) ≤ Valued.v (ellNm x) := by
        rw [← hid]
        refine Valued.v.map_sub_le (by rw [map_pow]; exact v_ellTr_sq_le_v_ellNm v hirred x) ?_
        rw [map_mul]
        exact mul_le_of_le_one_left zero_le (v_natCast_le_one v 4)
      obtain ⟨ed, hed⟩ := WithZero.ne_zero_iff_exists.mp hdisc_v
      obtain ⟨ex, hex⟩ := WithZero.ne_zero_iff_exists.mp hnm_ne
      rw [← hed, ← hex,
        show (ed : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ed) from rfl,
        show (ex : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ex) from rfl,
        WithZero.exp_le_exp] at hv_le
      dsimp only [M]
      rw [← hed, ← hex,
        show (ed : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ed) from rfl,
        show (ex : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ex) from rfl,
        WithZero.log_exp, WithZero.log_exp]
      exact hv_le
    let P_min (k : ℕ) : Prop := ∃ a : E, (Valued.v (ellNm (⟨a, 1⟩ : EllAlg t n))).log = M + k
    have hex_min : ∃ k, P_min k := by
      refine ⟨((Valued.v (ellNm (⟨0, 1⟩ : EllAlg t n))).log - M).natAbs, 0, ?_⟩
      have h0 := hlower 0
      omega
    classical
    let k_min : ℕ := Nat.find hex_min
    obtain ⟨a₀, ha₀⟩ := Nat.find_spec hex_min
    have ha₀_min : ∀ a : E, (Valued.v (ellNm (⟨a₀, 1⟩ : EllAlg t n))).log ≤ (Valued.v (ellNm (⟨a, 1⟩ : EllAlg t n))).log := fun a ↦ by
      have ha_le := hlower a
      let d_a : ℕ := ((Valued.v (ellNm (⟨a, 1⟩ : EllAlg t n))).log - M).natAbs
      have hd_a : P_min d_a := ⟨a, by omega⟩
      have hk_le : k_min ≤ d_a := Nat.find_min' hex_min hd_a
      omega
    obtain ⟨k₀, hk₀⟩ := heven (⟨a₀, 1⟩ : EllAlg t n) (fun h0 ↦ one_ne_zero (congrArg EllAlg.im h0))
    let η : EllAlg t n := ellCoe t n (ϖ_v.1 ^ k₀) * (⟨a₀, 1⟩ : EllAlg t n)
    have hη_nm : Valued.v (ellNm η) = 1 := by
      have hne0 : (⟨a₀, 1⟩ : EllAlg t n) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg EllAlg.im h0)
      have hnm_ne : Valued.v (ellNm (⟨a₀, 1⟩ : EllAlg t n)) ≠ 0 := Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred hne0)
      obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp hnm_ne
      have he_log : Multiplicative.toAdd e = 2 * k₀ := by
        rw [← he,
          show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
          WithZero.log_exp] at hk₀
        omega
      rw [ellNm_mul, ellNm_coe, map_mul, map_pow, map_zpow₀, hϖ_v, ← he,
        show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        he_log, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, smul_eq_mul, nsmul_eq_mul,
        ← WithZero.exp_add, ← WithZero.exp_zero]
      congr 1; push_cast; ring
    have hη_im : η.im ≠ 0 := by
      have him : η.im = ϖ_v.1 ^ k₀ := by simp [η, ell_mul_im, ellCoe_re, ellCoe_im]
      rw [him]; exact zpow_ne_zero k₀ ϖ_v.ne_zero
    have hη_tr : Valued.v (ellTr η) ≤ 1 := by
      have hsq : Valued.v (ellTr η) ^ 2 ≤ 1 := hη_nm ▸ v_ellTr_sq_le_v_ellNm v hirred η
      exact le_of_sq_le_withZero (by simpa using hsq)
    have hshift_ge (c : E) : 1 ≤ Valued.v (ellNm (ellCoe t n c + η)) := by
      have heq : ellCoe t n c + η = ellCoe t n (ϖ_v.1 ^ k₀) * ⟨c * ϖ_v.1 ^ (-k₀) + a₀, 1⟩ := by
        ext
        · simp only [η, ell_add_re, ell_mul_re, ellCoe_re, ellCoe_im, mul_zero]
          rw [mul_add, mul_left_comm (ϖ_v.1 ^ k₀) c _, ← zpow_add₀ ϖ_v.ne_zero, add_neg_cancel,
            zpow_zero, mul_one]; ring_nf
        · simp only [η, ell_add_im, ell_mul_im, ellCoe_re, ellCoe_im, mul_one, zero_mul, add_zero, zero_add]
      rw [heq, ellNm_mul, ellNm_coe, map_mul, map_pow, map_zpow₀, hϖ_v, ← WithZero.exp_zsmul,
        ← WithZero.exp_nsmul, smul_eq_mul, nsmul_eq_mul]
      have hmin := ha₀_min (c * ϖ_v.1 ^ (-k₀) + a₀)
      have hne0 : (⟨c * ϖ_v.1 ^ (-k₀) + a₀, 1⟩ : EllAlg t n) ≠ 0 :=
        fun h0 ↦ one_ne_zero (congrArg EllAlg.im h0)
      have hnm_ne : Valued.v (ellNm (⟨c * ϖ_v.1 ^ (-k₀) + a₀, 1⟩ : EllAlg t n)) ≠ 0 :=
        Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred hne0)
      obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp hnm_ne
      rw [← he, show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      rw [← he,
        show (e : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd e) from rfl,
        WithZero.log_exp] at hmin
      push_cast; omega
    have hnorm_eq (a b : E) : Valued.v (ellNm (ellCoe t n a + ellCoe t n b * η)) =
        max (Valued.v a ^ 2) (Valued.v b ^ 2) := by
      rcases eq_or_ne b 0 with rfl | hb
      · have h0 : ellCoe t n (0 : E) = 0 := by ext <;> simp
        rw [h0, zero_mul, add_zero, ellNm_coe, map_pow, map_zero, zero_pow two_ne_zero,
          max_eq_left zero_le]
      · rcases lt_trichotomy (Valued.v a) (Valued.v b) with hlt | heq | hgt
        · have hne : Valued.v (ellNm (ellCoe t n a)) ≠ Valued.v (ellNm (ellCoe t n b * η)) := by
            rw [ellNm_coe, ellNm_mul, ellNm_coe, map_mul, hη_nm, mul_one, map_pow, map_pow]
            exact ne_of_lt (sq_lt_sq_withZero hlt)
          rw [v_ellNm_add_eq_of_ne v hirred hne, ellNm_coe, ellNm_mul, ellNm_coe, map_mul, hη_nm,
            mul_one, map_pow, map_pow, max_eq_right (sq_lt_sq_withZero hlt).le]
        · have hfac : ellCoe t n a + ellCoe t n b * η = ellCoe t n b * (ellCoe t n (a / b) + η) := by
            rw [mul_add, ← ellCoe_mul, mul_div_cancel₀ a hb]
          have hv_ab : Valued.v (a / b) = 1 := by
            rw [map_div₀, heq, div_self (Valued.v.ne_zero_iff.mpr hb)]
          have hv_le : Valued.v (ellNm (ellCoe t n (a / b) + η)) ≤ 1 := by
            refine le_trans (v_ellNm_add_le v hirred _ _) (max_le ?_ hη_nm.le)
            rw [ellNm_coe, map_pow, hv_ab, one_pow]
          have hv_1 : Valued.v (ellNm (ellCoe t n (a / b) + η)) = 1 :=
            le_antisymm hv_le (hshift_ge (a / b))
          rw [hfac, ellNm_mul, ellNm_coe, map_mul, map_pow, hv_1, mul_one, heq, max_self]
        · have hne : Valued.v (ellNm (ellCoe t n a)) ≠ Valued.v (ellNm (ellCoe t n b * η)) := by
            rw [ellNm_coe, ellNm_mul, ellNm_coe, map_mul, hη_nm, mul_one, map_pow, map_pow]
            exact ne_of_gt (sq_lt_sq_withZero hgt)
          rw [v_ellNm_add_eq_of_ne v hirred hne, ellNm_coe, ellNm_mul, ellNm_coe, map_mul, hη_nm,
            mul_one, map_pow, map_pow, max_eq_left (sq_lt_sq_withZero hgt).le]
    refine ⟨1, η, Or.inl rfl, hη_im, by simpa using hη_nm, by simpa using hη_tr,
      fun a b ↦ by simpa using hnorm_eq a b, fun _ r hr ↦ ?_⟩
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective r
    have hx_res : New.residueOrZero (x : E) = r := by rw [New.residueOrZero_coe]; exact hx
    have hpoly_val : Valued.v ((x : E) ^ 2 - ellTr η * (x : E) + ellNm η) = 1 := by
      have h1 : (x : E) ^ 2 - ellTr η * (x : E) + ellNm η =
          ellNm (ellCoe t n (-(x : E)) + ellCoe t n 1 * η) := by
        simp [ellNm, ellTr]; ring
      rw [h1, hnorm_eq, Valuation.map_neg Valued.v, map_one, one_pow]
      exact le_antisymm (max_le (by rw [sq]; exact mul_le_one' x.2 x.2) le_rfl) (le_max_right _ _)
    have hpoly_int : Valued.v ((x : E) ^ 2 - ellTr η * (x : E) + ellNm η) ≤ 1 := hpoly_val.le
    have h_res_eq : New.residueOrZero ((x : E) ^ 2 - ellTr η * (x : E) + ellNm η) =
        r ^ 2 - New.residueOrZero (ellTr η) * r + New.residueOrZero (ellNm η) := by
      have hx2 : Valued.v ((x : E) ^ 2) ≤ 1 := by rw [map_pow, sq]; exact mul_le_one' x.2 x.2
      have htx : Valued.v (ellTr η * (x : E)) ≤ 1 := by rw [map_mul]; exact mul_le_one' hη_tr x.2
      rw [residueOrZero_add_of_le (Valued.v.map_sub_le hx2 htx) hη_nm.le,
        residueOrZero_sub_of_le hx2 htx, residueOrZero_mul_of_le hη_tr x.2,
        show (x : E) ^ 2 = (x : E) * (x : E) from sq _,
        residueOrZero_mul_of_le x.2 x.2, hx_res, ← sq]
    have hlt : Valued.v ((x : E) ^ 2 - ellTr η * (x : E) + ellNm η) < 1 :=
      (New.residueOrZero_eq_zero_iff_lt hpoly_int).mp (by rw [h_res_eq]; exact hr)
    rw [hpoly_val] at hlt
    exact lt_irrefl 1 hlt

def ellBasisMap {E : Type*} [CommRing E] (t n : E) (η : EllAlg t n)
    (y : EllAlg (ellTr η) (ellNm η)) : EllAlg t n :=
  ellCoe t n y.re + ellCoe t n y.im * η

lemma ellBasisMap_mul {E : Type*} [CommRing E] {t n : E} (η : EllAlg t n)
    (x y : EllAlg (ellTr η) (ellNm η)) :
    ellBasisMap t n η (x * y) = ellBasisMap t n η x * ellBasisMap t n η y := by
  refine EllAlg.ext ?_ ?_
  · simp only [ellBasisMap, ell_add_re, ell_add_im, ell_mul_re, ell_mul_im,
      ellCoe_re, ellCoe_im]
    simp only [ellTr, ellNm]
    ring
  · simp only [ellBasisMap, ell_add_re, ell_add_im, ell_mul_re, ell_mul_im,
      ellCoe_re, ellCoe_im]
    simp only [ellTr, ellNm]
    ring

lemma ellBasisMap_nm {E : Type*} [CommRing E] {t n : E} (η : EllAlg t n)
    (y : EllAlg (ellTr η) (ellNm η)) :
    ellNm (ellBasisMap t n η y) = ellNm y := by
  simp only [ellBasisMap, ell_add_re, ell_add_im, ell_mul_re, ell_mul_im,
    ellCoe_re, ellCoe_im, ellTr, ellNm]
  ring

lemma ellBasisMap_tr {E : Type*} [CommRing E] {t n : E} (η : EllAlg t n)
    (y : EllAlg (ellTr η) (ellNm η)) :
    ellTr (ellBasisMap t n η y) = ellTr y := by
  simp only [ellBasisMap, ell_add_re, ell_add_im, ell_mul_re, ell_mul_im,
    ellCoe_re, ellCoe_im, ellTr]
  ring

lemma ellBasisMap_toMat {E : Type*} [CommRing E] {t n : E} (η : EllAlg t n)
    (y : EllAlg (ellTr η) (ellNm η)) :
    let B : Matrix (Fin 2) (Fin 2) E := !![1, η.re; 0, η.im]
    ellToMat t n (ellBasisMap t n η y) * B = B * ellToMat (ellTr η) (ellNm η) y := by
  intro B
  refine Matrix.ext fun i j ↦ ?_
  have h00 : (ellBasisMap t n η y).re * 1 + (-n * (ellBasisMap t n η y).im) * 0 =
      1 * y.re + η.re * y.im := by
    simp [ellBasisMap]; ring
  have h01' : (ellBasisMap t n η y).re * η.re + (-n * (ellBasisMap t n η y).im) * η.im =
      1 * (-ellNm η * y.im) + η.re * (y.re + ellTr η * y.im) := by
    simp [ellBasisMap, ellTr, ellNm]; ring
  have h10 : (ellBasisMap t n η y).im * 1 + ((ellBasisMap t n η y).re + t * (ellBasisMap t n η y).im) * 0 =
      0 * y.re + η.im * y.im := by
    simp [ellBasisMap]; ring
  have h11 : (ellBasisMap t n η y).im * η.re +
      ((ellBasisMap t n η y).re + t * (ellBasisMap t n η y).im) * η.im =
      0 * (-ellNm η * y.im) + η.im * (y.re + ellTr η * y.im) := by
    simp [ellBasisMap, ellTr]; ring
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simpa [B, ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h00
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simpa [B, ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h01'
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simpa [B, ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h10
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simpa [B, ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h11

lemma ellToMat_mulVec {E : Type*} [CommRing E] {t n : E} (x y : EllAlg t n) :
    ellToMat t n x *ᵥ ![y.re, y.im] = ![(x * y).re, (x * y).im] := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp [ellToMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [ellToMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

noncomputable def ellToMatGL {E : Type*} [Field E] {t n : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - t * α + n = 0) (x : EllAlg t n) (hx : x ≠ 0) :
    GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mk'' (ellToMat t n x)
    (by rw [ellToMat_det]; exact (ellNm_ne_zero hirred hx).isUnit)

lemma ellToMatGL_mul {E : Type*} [Field E] {t n : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - t * α + n = 0) {x y : EllAlg t n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ellToMatGL hirred (x * y) (fun h ↦ by
      have hnm := congrArg ellNm h
      rw [ellNm_mul, show ellNm (0 : EllAlg t n) = 0 from by simp [ellNm]] at hnm
      rcases mul_eq_zero.mp hnm with h1 | h2
      · exact ellNm_ne_zero hirred hx h1
      · exact ellNm_ne_zero hirred hy h2) =
      ellToMatGL hirred x hx * ellToMatGL hirred y hy := by
  apply Units.ext
  change ellToMat t n (x * y) = ellToMat t n x * ellToMat t n y
  exact ellToMat_mul x y

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
