module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP36
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP34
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

section CoreIdentityEllipticW

lemma p37_inv_Lambda {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (m : ℕ) (α'_u : (New.LocField w)ˣ) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let γ'' : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; α'_u.1, 0] (by simp [Matrix.det_fin_two])
    let Λ₀ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w)
    let K_w := New.localIntGL (Fin 2) w
    ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Λ₀ K_w a = DoubleCoset.mk Λ₀ K_w b →
      I_fn w m (a⁻¹ * γ'' * σ_loc a) = I_fn w m (b⁻¹ * γ'' * σ_loc b) := by
  intro v ι σ σ_loc ϖ_w γ'' Λ₀ K_w a b hab
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  obtain ⟨l, ⟨t, rfl⟩, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
  have hσk : σ_loc k ∈ K_w := by
    rw [mem_intGL_iff_det_fin2] at hk ⊢
    refine ⟨fun i j ↦ ?_, ?_⟩
    · change Valued.v (σ (k.1 i j)) ≤ 1; rw [v_locSigma F hwσ]; exact hk.1 i j
    · have hd1 : (σ_loc k).1.det = σ k.1.det := by simp [σ_loc, σ, Matrix.det_fin_two]
      rw [hd1, v_locSigma F hwσ]; exact hk.2
  have hσ_scal : σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t := by
    rw [map_zpow]; congr 1
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [σ_loc, Matrix.scalar, hσ_ϖw]
  have hcomm : ∀ x : GL (Fin 2) (New.LocField w),
      Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t * x =
        x * Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t := fun x ↦ by
    rw [← map_zpow]; exact scalar_GL2_mul_comm _ x
  have heq : (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t * a * k)⁻¹ * γ'' *
        σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t * a * k) =
      k⁻¹ * (a⁻¹ * γ'' * σ_loc a) * σ_loc k := by
    rw [map_mul, map_mul, hσ_scal]
    calc (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t * a * k)⁻¹ * γ'' *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t * σ_loc a * σ_loc k)
        = k⁻¹ * (a⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t)⁻¹ *
            (γ'' * Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ t)) * σ_loc a) * σ_loc k := by group
      _ = k⁻¹ * (a⁻¹ * γ'' * σ_loc a) * σ_loc k := by rw [← hcomm γ'']; group
  rw [heq, I_fn_biInv w m (K_w.inv_mem hk) hσk]

lemma p37_pos_iff {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (α'_u : (New.LocField w)ˣ)
    (hα'_v : Valued.v α'_u.1 = WithZero.exp (-(m : ℤ)))
    (e_nat : ℕ) (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let γ'' : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; α'_u.1, 0] (by simp [Matrix.det_fin_two])
    I_fn w m ((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)⁻¹ * γ'' *
      σ_loc (diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)) = 1 ↔
    e_nat ≤ m ∧ Valued.v q.out ≤ WithZero.exp (((m - e_nat) / 2 : ℕ) : ℤ) := by
  intro v ι σ σ_loc ϖ_w γ''
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  obtain ⟨hM, hdetM⟩ := twisted_e1_mat_entries hwσ α'_u ϖ_w hσ_ϖw (e_nat : ℤ) q.out
  have hM_det : Valued.v ((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)⁻¹ *
      γ'' * σ_loc (diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)).1.det =
      WithZero.exp (-(m : ℤ)) := by
    rw [hdetM, Valuation.map_neg Valued.v, hα'_v]
  rw [I_fn]
  simp only [hM_det, and_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  have h10_v : Valued.v (α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ))) = WithZero.exp ((e_nat : ℤ) - m) := by
    rw [map_mul, hα'_v, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add]
    congr 1; ring
  have h_vvarpi : Valued.v (ϖ_w.1 ^ (e_nat : ℤ)) = WithZero.exp (-(e_nat : ℤ)) := by
    rw [map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul]; congr 1; ring
  constructor
  · intro h
    have h10 := h 1 0
    have h01 := h 0 1
    rw [hM] at h10 h01
    change Valued.v (α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ))) ≤ 1 at h10
    rw [h10_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h10
    have he_le : e_nat ≤ m := by omega
    refine ⟨he_le, ?_⟩
    change Valued.v (ϖ_w.1 ^ (e_nat : ℤ) - α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * (q.out * σ q.out)) ≤ 1 at h01
    have hprod_le : Valued.v (α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * (q.out * σ q.out)) ≤ 1 := by
      rw [show α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * (q.out * σ q.out) =
          ϖ_w.1 ^ (e_nat : ℤ) - (ϖ_w.1 ^ (e_nat : ℤ) - α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * (q.out * σ q.out)) by ring]
      exact Valued.v.map_sub_le (h_vvarpi.le.trans (WithZero.exp_le_exp.mpr (by omega))) h01
    rw [map_mul, h10_v, map_mul, v_locSigma F hwσ] at hprod_le
    rcases eq_or_ne (Valued.v q.out) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    · obtain ⟨eq, heq⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← heq, show (eq : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eq) from rfl,
        ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at hprod_le
      rw [← heq, show (eq : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eq) from rfl,
        WithZero.exp_le_exp]
      omega
  · rintro ⟨he_le, hq_le⟩ i j
    rw [hM]
    have hq_exp : Valued.v q.out ≤ WithZero.exp ((m : ℤ) - e_nat) :=
      hq_le.trans (WithZero.exp_le_exp.mpr (by omega))
    have h00_ok : Valued.v (-α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * q.out) ≤ 1 := by
      rw [show -α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * q.out = -(α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * q.out) by ring,
        Valuation.map_neg Valued.v, map_mul, h10_v]
      calc WithZero.exp ((e_nat : ℤ) - m) * Valued.v q.out
          ≤ WithZero.exp ((e_nat : ℤ) - m) * WithZero.exp ((m : ℤ) - e_nat) :=
            mul_le_mul_of_nonneg_left hq_exp zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have h11_ok : Valued.v (α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * σ q.out) ≤ 1 := by
      rw [map_mul, h10_v, v_locSigma F hwσ]
      calc WithZero.exp ((e_nat : ℤ) - m) * Valued.v q.out
          ≤ WithZero.exp ((e_nat : ℤ) - m) * WithZero.exp ((m : ℤ) - e_nat) :=
            mul_le_mul_of_nonneg_left hq_exp zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have h10_ok : Valued.v (α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ))) ≤ 1 := by
      rw [h10_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h01_ok : Valued.v (ϖ_w.1 ^ (e_nat : ℤ) - α'_u.1 * ϖ_w.1 ^ (-(e_nat : ℤ)) * (q.out * σ q.out)) ≤ 1 := by
      refine Valued.v.map_sub_le (h_vvarpi.le.trans (WithZero.exp_le_exp.mpr (by omega))) ?_
      rw [map_mul, h10_v, map_mul, v_locSigma F hwσ]
      calc WithZero.exp ((e_nat : ℤ) - m) * (Valued.v q.out * Valued.v q.out)
          ≤ WithZero.exp ((e_nat : ℤ) - m) *
              (WithZero.exp (((m - e_nat) / 2 : ℕ) : ℤ) * WithZero.exp (((m - e_nat) / 2 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hq_le hq_le zero_le zero_le) zero_le
        _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact h00_ok
    · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h01_ok
    · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h10_ok
    · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h11_ok

lemma p37_pos_sum_eval (q : ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), q ^ (2 * ((m - j) / 2))) =
      if m % 2 = 1 then 2 * ∑ r ∈ Finset.range (m / 2 + 1), q ^ (2 * r)
      else 2 * ∑ r ∈ Finset.range (m / 2), q ^ (2 * r) + q ^ m := by
  have h_eq_refl : (∑ j ∈ Finset.range (m + 1), q ^ (2 * ((m - j) / 2))) =
      ∑ r ∈ Finset.range (m + 1), q ^ (2 * (r / 2)) := by
    rw [← Finset.sum_range_reflect (fun r ↦ q ^ (2 * (r / 2))) (m + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2
  have h_eval_nat (n : ℕ) :
      (∑ r ∈ Finset.range (n + 1), q ^ (2 * (r / 2))) =
      if n % 2 = 1 then 2 * ∑ r ∈ Finset.range (n / 2 + 1), q ^ (2 * r)
      else 2 * ∑ r ∈ Finset.range (n / 2), q ^ (2 * r) + q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hne : (k + k) % 2 ≠ 1 := by omega
        have hodd : (k + k + 1) % 2 = 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
          show (k + k) / 2 = k by omega,
          show (k + k + 1) / 2 = k by omega, Finset.sum_range_succ, mul_add]
        ring
      · have hodd : (2 * k + 1) % 2 = 1 := by omega
        have hev : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hev,
          show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega, Finset.sum_range_succ, mul_add]
        ring
  exact h_eq_refl.trans (h_eval_nat m)

lemma p37_neg_sum_eval (q : ℂ) (m s₀ : ℕ) :
    (∑ u ∈ Finset.range s₀, if m % 2 = 0 then q ^ m * ((q + 1) * q ^ u) else 0) =
      if m % 2 = 1 then 0
      else if s₀ = 0 then 0
      else q ^ m + 2 * ∑ r ∈ Finset.Ico (m + 1) (m + s₀), q ^ r + q ^ (m + s₀) := by
  by_cases hm : m % 2 = 1
  · simp [hm]
  · have hm0 : m % 2 = 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hm0 h]
    by_cases hs0 : s₀ = 0
    · subst hs0; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      clear * -
      induction t with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          Finset.Ico_self, Finset.sum_empty]
        ring
      | succ t ih =>
        rw [Nat.succ_eq_add_one] at ih ⊢
        rw [Finset.sum_range_succ, ih, show m + (t + 1 + 1) = (m + (t + 1)) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : m + 1 ≤ m + (t + 1))]
        rw [show q ^ m * ((q + 1) * q ^ (t + 1)) = q ^ (m + (t + 1)) + q ^ (m + (t + 1) + 1) by
          rw [pow_add, pow_add, pow_one]; ring]
        ring

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
