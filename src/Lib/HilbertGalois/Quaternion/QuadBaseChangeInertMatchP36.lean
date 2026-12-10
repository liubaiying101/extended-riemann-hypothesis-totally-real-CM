module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP35
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP14
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP31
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

lemma twisted_e1_neg_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m s₀ u : ℕ) (α'_u : (New.LocField w)ˣ)
    (hα'_v : Valued.v α'_u.1 = WithZero.exp (-(m : ℤ)))
    (a₀_v b₀_v : New.LocField (w.below F))
    (θ_w : New.LocInt w) (hθ_diff : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ_w.1 - θ_w.1) = 1)
    (hb₀_v : Valued.v b₀_v = WithZero.exp (-((m + s₀ : ℕ) : ℤ)))
    (hα'_eq : α'_u.1 = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀_v +
      New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀_v *
        New.locMap (quadExtGalAut F d).toRingHom hwσ θ_w.1) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let γ'' : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; α'_u.1, 0] (by simp [Matrix.det_fin_two])
    let e : ℤ := -((u + 1 : ℕ) : ℤ)
    let S_u : Set (New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :=
      {q | I_fn w m ((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' * σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)) = 1}
    S_u.Finite ∧
    Nat.card S_u = if m % 2 = 0 ∧ u + 1 ≤ s₀ then v.q ^ m * ((v.q + 1) * v.q ^ u) else 0 := by
  intro v ι σ σ_loc ϖ_w γ'' e S_u
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  let ϖ_w_int : New.LocInt w := ⟨ϖ_w.1, hϖw_v.le.trans (WithZero.exp_le_exp.mpr (by omega))⟩
  let β : New.LocField w := α'_u.1 * ϖ_w.1 ^ (-(m : ℤ))
  have hβ_v : Valued.v β = 1 := by
    dsimp only [β]
    rw [map_mul, hα'_v, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add]
    change WithZero.exp (-(m : ℤ) + -(m : ℤ) * -1) = 1
    rw [show -(m : ℤ) + -(m : ℤ) * -1 = 0 by ring, WithZero.exp_zero]
  have hσ_β_diff : Valued.v (σ β - β) = WithZero.exp (-(s₀ : ℤ)) := by
    have heq : σ β - β = ϖ_w.1 ^ (-(m : ℤ)) * ι b₀_v * (θ_w.1 - σ θ_w.1) := by
      dsimp only [β]
      rw [hα'_eq, map_mul, map_zpow₀, hσ_ϖw, map_add, map_mul,
        locSigma_comp_locIncl F hwσ, locSigma_comp_locIncl F hwσ,
        locSigma_involutive F hσ hwσ]
      ring
    rw [heq, map_mul, map_mul, map_zpow₀, hϖw_v, v_locIncl_inert F hd h2 hσ hwσ hinert,
      hb₀_v, ← Valuation.map_neg Valued.v, neg_sub, hθ_diff, mul_one,
      ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add]
    congr 1; push_cast; ring
  have h_mem_impl : ∀ q ∈ S_u, m % 2 = 0 ∧ u + 1 ≤ s₀ := by
    intro q hq
    rw [Set.mem_ofPred_eq, I_fn] at hq
    have hcond1 : ∀ i j : Fin 2,
        Valued.v (((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
          σ_loc (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)).1 i j) ≤ 1 := by
      by_contra hnot
      have hite : (if (∀ i j : Fin 2,
          Valued.v (((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)).1 i j) ≤ 1) ∧
          Valued.v ((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)).1.det =
            WithZero.exp (-(m : ℤ)) then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hnot
      exact zero_ne_one (hite.symm.trans hq)
    obtain ⟨hM, _⟩ := twisted_e1_mat_entries hwσ α'_u ϖ_w hσ_ϖw e q.out
    have h01 := hcond1 0 1
    rw [hM] at h01
    change Valued.v (ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)) ≤ 1 at h01
    have hve : Valued.v (ϖ_w.1 ^ e) = WithZero.exp ((u + 1 : ℕ) : ℤ) := by
      rw [map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul]
      congr 1; dsimp only [e]; ring
    have hgt1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v (ϖ_w.1 ^ e) := by
      rw [hve, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hv_prod : Valued.v (α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)) =
        WithZero.exp ((u + 1 : ℕ) : ℤ) := by
      by_contra hne
      have hne' : Valued.v (ϖ_w.1 ^ e) ≠ Valued.v (α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)) :=
        ne_comm.mp (hve ▸ hne)
      have heq_max : Valued.v (ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)) =
          max (Valued.v (ϖ_w.1 ^ e)) (Valued.v (α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out))) := by
        rw [sub_eq_add_neg, v_add_eq_max_of_ne w (by rwa [Valuation.map_neg]), Valuation.map_neg]
      rw [heq_max] at h01
      exact not_le_of_gt hgt1 (le_trans (le_max_left _ _) h01)
    have hq_ne : q.out ≠ 0 := fun h0 ↦ by
      simp [h0] at hv_prod
    obtain ⟨eq, heq⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hq_ne)
    have hvq_eq : Valued.v q.out = WithZero.exp (Multiplicative.toAdd eq) := heq.symm
    have hlog : -(m : ℤ) - ((u + 1 : ℕ) : ℤ) + 2 * Multiplicative.toAdd eq = ((u + 1 : ℕ) : ℤ) := by
      rw [map_mul, map_mul, map_mul, hα'_v, map_zpow₀, hϖw_v, v_locSigma F hwσ,
        hvq_eq, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_add,
        ← WithZero.exp_add, WithZero.exp_inj] at hv_prod
      dsimp only [e] at hv_prod
      omega
    have hm_even : m % 2 = 0 := by omega
    let k : ℕ := m / 2
    have hm_eq : m = 2 * k := by omega
    let y : New.LocField w := ϖ_w.1 ^ (k + u + 1) * q.out
    have hy_v : Valued.v y = 1 := by
      dsimp only [y]
      rw [map_mul, map_pow, hϖw_v, hvq_eq, ← WithZero.exp_nsmul, nsmul_eq_mul,
        ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj]
      omega
    have hfac : ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out) =
        ϖ_w.1 ^ e * (1 - β * y * σ y) := by
      dsimp only [β, y]
      rw [map_mul, map_pow, hσ_ϖw]
      have hpow2 : ϖ_w.1 ^ (-(m : ℤ)) * ϖ_w.1 ^ (k + u + 1) * ϖ_w.1 ^ (k + u + 1) = ϖ_w.1 ^ (-2 * e) := by
        rw [← zpow_natCast, ← zpow_add₀ ϖ_w.ne_zero, ← zpow_add₀ ϖ_w.ne_zero]
        congr 1; dsimp only [e]; omega
      have hpow3 : ϖ_w.1 ^ e * ϖ_w.1 ^ (-2 * e) = ϖ_w.1 ^ (-e) := by
        rw [← zpow_add₀ ϖ_w.ne_zero]; congr 1; ring
      calc ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)
          = ϖ_w.1 ^ e * 1 - α'_u.1 * (ϖ_w.1 ^ e * ϖ_w.1 ^ (-2 * e)) * (q.out * σ q.out) := by
            rw [mul_one, hpow3]
        _ = ϖ_w.1 ^ e * (1 - α'_u.1 * ϖ_w.1 ^ (-(m : ℤ)) * (ϖ_w.1 ^ (k + u + 1) * q.out) *
              (ϖ_w.1 ^ (k + u + 1) * σ q.out)) := by
            rw [← hpow2]; ring
    rw [hfac, map_mul, hve] at h01
    have h1β : Valued.v (1 - β * y * σ y) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
      rcases eq_or_ne (Valued.v (1 - β * y * σ y)) 0 with h0 | hne0
      · rw [h0]; exact zero_le
      · obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
          ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at h01
        rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
          WithZero.exp_le_exp]
        omega
    have h1σβ : Valued.v (1 - σ β * y * σ y) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
      have hy_inv : σ (σ y) = y := locSigma_involutive F hσ hwσ y
      have heq : 1 - σ β * y * σ y = σ (1 - β * y * σ y) := by
        calc 1 - σ β * y * σ y = 1 - σ β * σ (σ y) * σ y := by rw [hy_inv]
          _ = σ (1 - β * y * σ y) := by simp only [map_sub, map_one, map_mul]; ring
      rw [heq, v_locSigma F hwσ]
      exact h1β
    have hdiff_v : Valued.v ((σ β - β) * (y * σ y)) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
      rw [show (σ β - β) * (y * σ y) = (1 - β * y * σ y) - (1 - σ β * y * σ y) by ring]
      exact Valued.v.map_sub_le h1β h1σβ
    rw [map_mul Valued.v (σ β - β) (y * σ y)] at hdiff_v
    rw [map_mul Valued.v y (σ y), hσ_β_diff, v_locSigma F hwσ, hy_v, mul_one, mul_one,
      WithZero.exp_le_exp] at hdiff_v
    exact ⟨hm_even, by omega⟩
  by_cases hcond_ok : m % 2 = 0 ∧ u + 1 ≤ s₀
  swap
  · have h_empty : S_u = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hcond_ok (h_mem_impl q hq)
    rw [h_empty, ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond_ok]
    exact ⟨Set.finite_empty, by simp⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_ok h]
  rcases hcond_ok with ⟨hm_even, hus⟩
  let k : ℕ := m / 2
  have hm_eq : m = 2 * k := by omega
  have hs₀_ge : 1 ≤ s₀ := by omega
  have ha₀_v : Valued.v a₀_v = WithZero.exp (-(m : ℤ)) := by
    have h_b_lt : Valued.v (ι b₀_v * σ θ_w.1) < WithZero.exp (-(m : ℤ)) := by
      rw [map_mul, v_locIncl_inert F hd h2 hσ hwσ hinert, hb₀_v]
      calc WithZero.exp (-((m + s₀ : ℕ) : ℤ)) * Valued.v (σ θ_w.1)
          ≤ WithZero.exp (-((m + s₀ : ℕ) : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (by rw [v_locSigma F hwσ]; exact θ_w.2) zero_le
        _ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)) := mul_one _
        _ < WithZero.exp (-(m : ℤ)) := by rw [WithZero.exp_lt_exp]; omega
    have ha_ne : Valued.v (ι a₀_v) = WithZero.exp (-(m : ℤ)) := by
      by_contra hne
      have hne' : Valued.v (ι a₀_v) ≠ Valued.v (ι b₀_v * σ θ_w.1) := by
        intro h1
        have hlt_a : Valued.v (ι a₀_v) < WithZero.exp (-(m : ℤ)) := h1 ▸ h_b_lt
        have h_sum_lt : Valued.v (ι a₀_v + ι b₀_v * σ θ_w.1) < WithZero.exp (-(m : ℤ)) :=
          lt_of_le_of_lt (Valued.v.map_add_le (le_max_left _ _) (le_max_right _ _)) (max_lt hlt_a h_b_lt)
        rw [← hα'_eq, hα'_v] at h_sum_lt
        exact lt_irrefl _ h_sum_lt
      have hmax := v_add_eq_max_of_ne w hne'
      rw [← hα'_eq, hα'_v] at hmax
      rcases max_choice (Valued.v (ι a₀_v)) (Valued.v (ι b₀_v * σ θ_w.1)) with hL | hR
      · rw [hL] at hmax; exact hne hmax.symm
      · rw [hR] at hmax; rw [← hmax] at h_b_lt; exact lt_irrefl _ h_b_lt
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert] at ha_ne
  let α_unit_val : New.LocField v := (New.uniformizer v).1 ^ (-(m : ℤ)) * a₀_v
  have hα_unit_v : Valued.v α_unit_val = 1 := by
    dsimp only [α_unit_val]
    rw [map_mul, map_zpow₀, New.v_uniformizer, ha₀_v, ← WithZero.exp_zsmul, smul_eq_mul,
      ← WithZero.exp_add, show -(m : ℤ) * -1 + -(m : ℤ) = 0 by ring, WithZero.exp_zero]
  let α_inv : New.LocInt v := ⟨α_unit_val⁻¹, by
    change Valued.v α_unit_val⁻¹ ≤ 1; rw [map_inv₀, hα_unit_v, inv_one]⟩
  have hα_inv_v : Valued.v α_inv.1 = 1 := by change Valued.v α_unit_val⁻¹ = 1; rw [map_inv₀, hα_unit_v, inv_one]
  have hβ_approx : Valued.v (1 - β * ι α_inv.1) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
    have hdiff : β - ι α_unit_val = ϖ_w.1 ^ (-(m : ℤ)) * ι b₀_v * σ θ_w.1 := by
      dsimp only [β, α_unit_val]
      rw [hα'_eq, map_mul, map_zpow₀, show ι (New.uniformizer v).1 = ϖ_w.1 from rfl]
      ring
    have heq : 1 - β * ι α_inv.1 = -ι α_inv.1 * (β - ι α_unit_val) := by
      change 1 - β * ι α_unit_val⁻¹ = -ι α_unit_val⁻¹ * (β - ι α_unit_val)
      have hne0 : ι α_unit_val ≠ 0 := fun h0 ↦ by
        have hv : Valued.v (ι α_unit_val) = 1 := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
        rw [h0, map_zero] at hv; exact zero_ne_one hv
      rw [map_inv₀]; field_simp [hne0]; ring
    rw [heq, neg_mul, Valuation.map_neg Valued.v, map_mul,
      show Valued.v (ι α_inv.1) = 1 from by rw [v_locIncl_inert F hd h2 hσ hwσ hinert, hα_inv_v],
      one_mul, hdiff, map_mul, map_mul, map_zpow₀, hϖw_v, v_locIncl_inert F hd h2 hσ hwσ hinert, hb₀_v,
      ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add]
    calc WithZero.exp (-(m : ℤ) * -1 + -((m + s₀ : ℕ) : ℤ)) * Valued.v (σ θ_w.1)
        ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) * 1 := by
          refine mul_le_mul (WithZero.exp_le_exp.mpr (by omega))
            (by rw [v_locSigma F hwσ]; exact θ_w.2) zero_le zero_le
      _ = WithZero.exp (-((u + 1 : ℕ) : ℤ)) := mul_one _
  have hS_iff (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
      q ∈ S_u ↔ Valued.v (q.out) ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) ∧
        Valued.v ((ϖ_w.1 ^ (k + u + 1) * q.out) * σ (ϖ_w.1 ^ (k + u + 1) * q.out) - ι α_inv.1) ≤
          WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
    obtain ⟨hM, hdetM⟩ := twisted_e1_mat_entries hwσ α'_u ϖ_w hσ_ϖw e q.out
    have hM_det : Valued.v ((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
        σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)).1.det = WithZero.exp (-(m : ℤ)) := by
      rw [hdetM, Valuation.map_neg Valued.v, hα'_v]
    have hI_iff : q ∈ S_u ↔ ∀ i j : Fin 2, Valued.v
        (((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
          σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)) i j) ≤ 1 := by
      rw [Set.mem_ofPred_eq]
      change (if (∀ i j : Fin 2, Valued.v (((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)) i j) ≤ 1) ∧
          Valued.v ((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)).1.det = WithZero.exp (-(m : ℤ)) then (1 : ℂ) else 0) = 1 ↔ _
      simp only [hM_det, and_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    rw [hI_iff]
    let y : New.LocField w := ϖ_w.1 ^ (k + u + 1) * q.out
    have hfac : ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out) =
        ϖ_w.1 ^ e * (1 - β * y * σ y) := by
      dsimp only [β, y]
      rw [map_mul, map_pow, hσ_ϖw]
      have hpow2 : ϖ_w.1 ^ (-(m : ℤ)) * ϖ_w.1 ^ (k + u + 1) * ϖ_w.1 ^ (k + u + 1) = ϖ_w.1 ^ (-2 * e) := by
        rw [← zpow_natCast, ← zpow_add₀ ϖ_w.ne_zero, ← zpow_add₀ ϖ_w.ne_zero]
        congr 1; dsimp only [e]; omega
      have hpow3 : ϖ_w.1 ^ e * ϖ_w.1 ^ (-2 * e) = ϖ_w.1 ^ (-e) := by
        rw [← zpow_add₀ ϖ_w.ne_zero]; congr 1; ring
      calc ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)
          = ϖ_w.1 ^ e * 1 - α'_u.1 * (ϖ_w.1 ^ e * ϖ_w.1 ^ (-2 * e)) * (q.out * σ q.out) := by
            rw [mul_one, hpow3]
        _ = ϖ_w.1 ^ e * (1 - α'_u.1 * ϖ_w.1 ^ (-(m : ℤ)) * (ϖ_w.1 ^ (k + u + 1) * q.out) *
              (ϖ_w.1 ^ (k + u + 1) * σ q.out)) := by
            rw [← hpow2]; ring
    have hve : Valued.v (ϖ_w.1 ^ e) = WithZero.exp ((u + 1 : ℕ) : ℤ) := by
      rw [map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul]
      congr 1; dsimp only [e]; ring
    have h01_iff : Valued.v (ϖ_w.1 ^ e * (1 - β * y * σ y)) ≤ 1 ↔
        Valued.v (1 - β * y * σ y) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
      rw [map_mul, hve]
      rcases eq_or_ne (Valued.v (1 - β * y * σ y)) 0 with h0 | hne0
      · rw [h0, mul_zero]; simp only [zero_le]
      · obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
          ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_le_exp]
        omega
    have hy_diff_iff : Valued.v (1 - β * y * σ y) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) ↔
        Valued.v (y * σ y - ι α_inv.1) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
      have heq : 1 - β * y * σ y = (1 - β * ι α_inv.1) - β * (y * σ y - ι α_inv.1) := by ring
      have hmul_iff : Valued.v (β * (y * σ y - ι α_inv.1)) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) ↔
          Valued.v (y * σ y - ι α_inv.1) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
        rw [map_mul, hβ_v, one_mul]
      rw [← hmul_iff]
      constructor <;> intro h
      · rw [show β * (y * σ y - ι α_inv.1) = (1 - β * ι α_inv.1) - (1 - β * y * σ y) by ring]
        exact Valued.v.map_sub_le hβ_approx h
      · rw [heq]
        exact Valued.v.map_sub_le hβ_approx h
    constructor
    · intro h
      have h01 := h 0 1
      rw [hM] at h01
      change Valued.v (ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)) ≤ 1 at h01
      rw [hfac, h01_iff, hy_diff_iff] at h01
      have hy_v : Valued.v y = 1 := by
        have hlt : Valued.v (y * σ y - ι α_inv.1) < 1 :=
          lt_of_le_of_lt h01 (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
        have hια : Valued.v (ι α_inv.1) = 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert, hα_inv_v]
        have hysy : Valued.v (y * σ y) = 1 := by
          have heq : y * σ y = ι α_inv.1 + (y * σ y - ι α_inv.1) := by ring
          rw [heq, v_add_eq_max_of_ne w (by rw [hια]; exact hlt.ne'), hια]
          exact max_eq_left hlt.le
        rw [map_mul, v_locSigma F hwσ] at hysy
        rcases eq_or_ne (Valued.v y) 0 with h0 | hne0
        · rw [h0, zero_mul] at hysy; exact absurd hysy zero_ne_one
        · obtain ⟨ey, hey⟩ := WithZero.ne_zero_iff_exists.mp hne0
          rw [← hey, show (ey : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ey) from rfl,
            ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at hysy
          rw [← hey, show (ey : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ey) from rfl,
            ← WithZero.exp_zero, WithZero.exp_inj]
          omega
      have hq_le : Valued.v q.out ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) := by
        dsimp only [y] at hy_v
        rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul] at hy_v
        apply le_of_eq
        calc Valued.v q.out
            = WithZero.exp ((k + u + 1 : ℕ) : ℤ) *
                (WithZero.exp (((k + u + 1 : ℕ) : ℤ) * -1) * Valued.v q.out) := by
                rw [← mul_assoc, ← WithZero.exp_add,
                  show ((k + u + 1 : ℕ) : ℤ) + ((k + u + 1 : ℕ) : ℤ) * -1 = 0 by ring,
                  WithZero.exp_zero, one_mul]
          _ = WithZero.exp ((k + u + 1 : ℕ) : ℤ) := by rw [hy_v, mul_one]
      exact ⟨hq_le, h01⟩
    · rintro ⟨hq_le, hy_ok⟩ i j
      rw [hM]
      have h10_v : Valued.v (α'_u.1 * ϖ_w.1 ^ (-e)) ≤ WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) := by
        rw [map_mul, hα'_v, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
          ← WithZero.exp_add, WithZero.exp_le_exp]
        dsimp only [e]; omega
      have h00_ok : Valued.v (-α'_u.1 * ϖ_w.1 ^ (-e) * q.out) ≤ 1 := by
        rw [show -α'_u.1 * ϖ_w.1 ^ (-e) * q.out = -(α'_u.1 * ϖ_w.1 ^ (-e) * q.out) by ring,
          Valuation.map_neg Valued.v, map_mul]
        calc Valued.v (α'_u.1 * ϖ_w.1 ^ (-e)) * Valued.v q.out
            ≤ WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) * WithZero.exp ((k + u + 1 : ℕ) : ℤ) :=
              mul_le_mul h10_v hq_le zero_le zero_le
          _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      have h11_ok : Valued.v (α'_u.1 * ϖ_w.1 ^ (-e) * σ q.out) ≤ 1 := by
        rw [map_mul, v_locSigma F hwσ]
        calc Valued.v (α'_u.1 * ϖ_w.1 ^ (-e)) * Valued.v q.out
            ≤ WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) * WithZero.exp ((k + u + 1 : ℕ) : ℤ) :=
              mul_le_mul h10_v hq_le zero_le zero_le
          _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      have h10_ok : Valued.v (α'_u.1 * ϖ_w.1 ^ (-e)) ≤ 1 :=
        h10_v.trans (WithZero.exp_le_exp.mpr (by omega))
      have h01_ok : Valued.v (ϖ_w.1 ^ e - α'_u.1 * ϖ_w.1 ^ (-e) * (q.out * σ q.out)) ≤ 1 := by
        rw [hfac, h01_iff, hy_diff_iff]
        exact hy_ok
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact h00_ok
      · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h01_ok
      · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h10_ok
      · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h11_ok
  have hSu_fin : S_u.Finite := by
    refine (card_ball_quotient_LocInt w (k + u + 1)).1.subset fun q hq ↦ ?_
    exact ((hS_iff q).mp hq).1
  refine ⟨hSu_fin, ?_⟩
  let R_k := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ k)).range
  let e_fib := twisted_e1_quot_fib_equiv hwσ k u ϖ_w hϖw_v (ι α_inv.1)
  have hS_res_card := hensel_norm_fiber_card hd h2 hσ hwσ hinert u α_inv hα_inv_v
  have hRk_card : Nat.card R_k = v.q ^ m := by
    have hϖ_pow_ne : ϖ_w_int ^ k ≠ 0 := pow_ne_zero k (fun h0 ↦ ϖ_w.ne_zero (congrArg Subtype.val h0))
    have hc := (card_LocInt_quot_mulLeft w (ϖ_w_int ^ k) hϖ_pow_ne).2
    have hlog : (-(Valued.v (ϖ_w_int ^ k).1).log).natAbs = k := by
      change (-(Valued.v (ϖ_w.1 ^ k)).log).natAbs = k
      rw [map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.log_exp]; omega
    rw [hlog, hinert, ← pow_mul, show 2 * k = m from hm_eq.symm] at hc
    exact hc
  have hS_eq : S_u = { q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
      Valued.v q.out ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) ∧
      Valued.v ((ϖ_w.1 ^ (k + u + 1) * q.out) * σ (ϖ_w.1 ^ (k + u + 1) * q.out) - ι α_inv.1) ≤
        WithZero.exp (-((u + 1 : ℕ) : ℤ)) } := Set.ext hS_iff
  have hS_res_card' : Nat.card { p : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ (u + 1))).range |
      Valued.v (p.out.1 * σ p.out.1 - ι α_inv.1) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) } =
      (v.q + 1) * v.q ^ u := hS_res_card
  rw [hS_eq, twisted_e1_quot_lift_card hwσ k u ϖ_w hϖw_v (ι α_inv.1),
    Nat.card_congr e_fib, Nat.card_prod]
  change Nat.card _ * Nat.card R_k = _
  rw [hS_res_card', hRk_card, mul_comm]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
