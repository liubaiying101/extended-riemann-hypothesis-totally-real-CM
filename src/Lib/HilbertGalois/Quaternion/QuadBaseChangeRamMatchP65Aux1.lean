module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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

lemma elliptic_E23_subC_constr_even {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (m_t d_Δ : ℕ) {Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (h2w : Valued.v (2 : New.LocField w) = 1)
    (h2_ne_w : (2 : New.LocField w) ≠ 0)
    (t_u u_Δ : New.LocField (w.below F))
    (ht_u_v : Valued.v t_u = 1) (hu_Δ_v : Valued.v u_Δ = 1) (hu_Δ_ne : u_Δ ≠ 0)
    (tu_u uΔ_u : (New.LocField (w.below F))ˣ)
    (htu_u_def : tu_u = Units.mk0 t_u (Valued.v.zero_iff.not.mp (ht_u_v ▸ one_ne_zero)))
    (huΔ_u_def : uΔ_u = Units.mk0 u_Δ hu_Δ_ne)
    (hχ_tu : localQuadChar F d w hwσ tu_u = -1)
    (huΔ_res_ne : IsLocalRing.residue (New.LocInt (w.below F)) ⟨u_Δ, hu_Δ_v.le⟩ ≠ 0)
    (r_Δ : ℕ) (hr_Δ_ge : 1 ≤ r_Δ) (Δ' : New.LocField (w.below F))
    (hΔ'_def : Δ' = (ϖ : New.LocField (w.below F)) ^ (r_Δ : ℤ) * u_Δ)
    (hΔ_eq_u : Δ = (ϖ : New.LocField (w.below F)) ^ (d_Δ : ℤ) * u_Δ)
    (s : ℕ) (hs_eq : r_Δ = 2 * s) (hd_sum : d_Δ = 2 * (m_t + s)) :
    ∃ a' b' : New.LocField w,
      Valued.v a' ≤ 1 ∧ Valued.v b' = WithZero.exp (r_Δ : ℤ) ∧ b' ≠ 0 ∧
      a' * New.locMap (quadExtGalAut F d).toRingHom hwσ a' +
        b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' *
          New.locMap (algebraMap F (quadExtField F d)) rfl Δ' =
        New.locMap (algebraMap F (quadExtField F d)) rfl t_u ∧
      b' * New.locMap (quadExtGalAut F d).toRingHom hwσ a' +
        a' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' = 1 := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField v) := by rw [hϖ, hπσ]; ring
  have hs_ge : 1 ≤ s := by omega
  have hχ_uΔ : localQuadChar F d w hwσ uΔ_u = -1 := by
    rcases localQuadChar_sq w hwσ uΔ_u with h1 | hm1
    · exfalso
      have hu_sq := (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram uΔ_u (huΔ_u_def ▸ hu_Δ_v)).mp h1
      obtain ⟨r_res, hr_res⟩ := hu_sq
      obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective r_res
      have hx₀_v : Valued.v (x₀ : New.LocField v) = 1 := by
        by_contra! hne
        have hlt : Valued.v (x₀ : New.LocField v) < 1 := lt_of_le_of_ne x₀.2 hne
        have hr0 : r_res = 0 := hx₀ ▸ (IsLocalRing.residue_eq_zero_iff x₀).mpr
          ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt)
        rw [hr0, mul_zero] at hr_res
        exact huΔ_res_ne (by simpa [huΔ_u_def] using hr_res)
      have hsub_lt : Valued.v ((x₀ : New.LocField v) ^ 2 - u_Δ) < Valued.v (4 : New.LocField v) := by
        rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
        have hsub_res : IsLocalRing.residue (New.LocInt v) (x₀ ^ 2 - ⟨u_Δ, hu_Δ_v.le⟩) = 0 := by
          have hr_u : IsLocalRing.residue (New.LocInt v) ⟨u_Δ, hu_Δ_v.le⟩ = r_res ^ 2 := by
            simpa [huΔ_u_def, sq] using hr_res
          rw [map_sub, map_pow, hx₀, hr_u, sub_self]
        exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
          ((IsLocalRing.residue_eq_zero_iff _).mp hsub_res)
      obtain ⟨u_sq, hu_sq_eq, _⟩ := hensel_sq_locField v hx₀_v hsub_lt
      apply hΔ_ns
      refine ⟨(ϖ : New.LocField v) ^ (m_t + s : ℕ) * u_sq, ?_⟩
      calc Δ = (ϖ : New.LocField v) ^ (d_Δ : ℤ) * u_Δ := hΔ_eq_u
        _ = ((ϖ : New.LocField v) ^ (m_t + s : ℕ)) ^ 2 * u_sq ^ 2 := by
            rw [← hu_sq_eq, zpow_natCast, ← pow_mul]; congr 2; omega
        _ = ((ϖ : New.LocField v) ^ (m_t + s : ℕ) * u_sq) *
              ((ϖ : New.LocField v) ^ (m_t + s : ℕ) * u_sq) := by ring
    · exact hm1
  let rat_u : (New.LocField v)ˣ := tu_u * uΔ_u⁻¹
  have hrat_v : Valued.v (rat_u : New.LocField v) = 1 := by
    dsimp only [rat_u]
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    simp [htu_u_def, huΔ_u_def, ht_u_v, hu_Δ_v]
  have hχ_rat : localQuadChar F d w hwσ rat_u = 1 := by
    have hinv : localQuadChar F d w hwσ uΔ_u⁻¹ = -1 := by
      have hm := localQuadChar_mul hd hd8 hσ w hwσ hram uΔ_u uΔ_u⁻¹
      have h1 : localQuadChar F d w hwσ 1 = 1 := by
        simp only [localQuadChar]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, by simp⟩ h
      rw [mul_inv_cancel, h1, hχ_uΔ] at hm
      rcases localQuadChar_sq w hwσ uΔ_u⁻¹ with h | h
      · rw [h] at hm; norm_num at hm
      · exact h
    rw [localQuadChar_mul hd hd8 hσ w hwσ hram, hχ_tu, hinv]; norm_num
  have hrat_sq := (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram rat_u hrat_v).mp hχ_rat
  obtain ⟨y_res, hy_res⟩ := hrat_sq
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective y_res
  have hy₀_v : Valued.v (y₀ : New.LocField v) = 1 := by
    by_contra! hne
    have hlt : Valued.v (y₀ : New.LocField v) < 1 := lt_of_le_of_ne y₀.2 hne
    have hr0 : y_res = 0 := hy₀ ▸ (IsLocalRing.residue_eq_zero_iff y₀).mpr
      ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt)
    rw [hr0, mul_zero] at hy_res
    have hrat0 : IsLocalRing.residue (New.LocInt v) ⟨rat_u.1, hrat_v.le⟩ = 0 := by
      simpa using hy_res
    exact ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hrat0)).ne hrat_v
  let c_ev : New.LocField v :=
    (t_u - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) + u_Δ / 4)) / u_Δ
  have hc_ev_lt : Valued.v ((y₀ : New.LocField v) ^ 2 - c_ev) < Valued.v (4 : New.LocField v) := by
    rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    have hdiff_rat : Valued.v ((y₀ : New.LocField v) ^ 2 - rat_u.1) < 1 := by
      have hsub_res : IsLocalRing.residue (New.LocInt v) (y₀ ^ 2 - ⟨rat_u.1, hrat_v.le⟩) = 0 := by
        rw [map_sub, map_pow, hy₀, hy_res, sq, sub_self]
      exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hsub_res)
    have hrat_c : Valued.v (rat_u.1 - c_ev) < 1 := by
      have heq : rat_u.1 - c_ev =
          (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) + u_Δ / 4) / u_Δ := by
        dsimp only [rat_u, c_ev]
        rw [Units.val_mul, Units.val_inv_eq_inv_val, htu_u_def, huΔ_u_def, Units.val_mk0, Units.val_mk0]
        field_simp [hu_Δ_ne]; ring
      rw [heq, map_div₀, hu_Δ_v, div_one, map_mul, hϖv]
      have hle1 : Valued.v ((ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) + u_Δ / 4) ≤ 1 := by
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [map_zpow₀, hϖv, ← WithZero.exp_zsmul, WithZero.exp_le_one_iff]; simp
        · rw [map_div₀, hu_Δ_v, show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v]; norm_num
      calc WithZero.exp (-1) * Valued.v _ ≤ WithZero.exp (-1) * 1 :=
            mul_le_mul_of_nonneg_left hle1 WithZero.exp_pos.le
        _ < 1 := by rw [mul_one, WithZero.exp_lt_one_iff]; omega
    rw [show (y₀ : New.LocField v) ^ 2 - c_ev = ((y₀ : New.LocField v) ^ 2 - rat_u.1) + (rat_u.1 - c_ev) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hdiff_rat hrat_c)
  obtain ⟨u_b, hu_b_sq, hu_b_near⟩ := hensel_sq_locField v hy₀_v hc_ev_lt
  have hu_b_v : Valued.v u_b = 1 := by
    have hsub1 : Valued.v (u_b - y₀) < 1 := by simpa [h2v] using hu_b_near
    rw [show u_b = (y₀ : New.LocField v) + (u_b - y₀) by ring,
      Valued.v.map_add_of_distinct_val (by rw [hy₀_v]; exact hsub1.ne'),
      hy₀_v, max_eq_left (hy₀_v ▸ hsub1.le)]
  let a' : New.LocField w := ι ((ϖ : New.LocField v) ^ ((s - 1 : ℕ) : ℤ)) * (π : New.LocField w)
  let b' : New.LocField w := ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ))) - (2 * a')⁻¹
  have ha'_v : Valued.v a' = WithZero.exp (-((2 * s - 1 : ℕ) : ℤ)) := by
    dsimp only [a']
    rw [map_mul, v_locMap_ram_eq_sq w hram, map_zpow₀, hϖv, hπv]
    simp only [WithZero.exp]
    rw [← WithZero.coe_zpow, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have ha'_le : Valued.v a' ≤ 1 := ha'_v.le.trans (WithZero.exp_le_one_iff.mpr (by omega))
  have ha'_ne : a' ≠ 0 := Valued.v.zero_iff.not.mp (ha'_v ▸ WithZero.exp_ne_zero)
  have hb'_term1 : Valued.v (ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ)))) = WithZero.exp (r_Δ : ℤ) := by
    rw [v_locMap_ram_eq_sq w hram, map_mul, hu_b_v, one_mul, map_zpow₀, hϖv]
    simp only [WithZero.exp]
    rw [← WithZero.coe_zpow, ← WithZero.coe_pow, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hb'_term2 : Valued.v ((2 * a')⁻¹) = WithZero.exp ((2 * s - 1 : ℕ) : ℤ) := by
    rw [map_inv₀, map_mul, h2w, one_mul, ha'_v, ← WithZero.exp_neg, neg_neg]
  have hb'_lt : Valued.v ((2 * a')⁻¹) < Valued.v (ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ)))) := by
    rw [hb'_term1, hb'_term2, WithZero.exp_lt_exp]; omega
  have hb'_v : Valued.v b' = WithZero.exp (r_Δ : ℤ) := by
    dsimp only [b']
    rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hb'_lt.ne'),
      max_eq_left (by rw [Valuation.map_neg]; exact hb'_lt.le), hb'_term1]
  have hb'_ne : b' ≠ 0 := Valued.v.zero_iff.not.mp (hb'_v ▸ WithZero.exp_ne_zero)
  have hσa' : σ a' = -a' := by
    dsimp only [a']; rw [map_mul, locMap_gal_comp_incl, hπσ]; ring
  have hσb' : σ b' = ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ))) + (2 * a')⁻¹ := by
    dsimp only [b']
    rw [map_sub, locMap_gal_comp_incl, map_inv₀, map_mul σ 2 a',
      show σ (2 : New.LocField w) = 2 from map_ofNat σ 2, hσa']
    ring
  have heq10' : b' * σ a' + a' * σ b' = 1 := by
    rw [hσa', hσb']; dsimp only [b']; field_simp [ha'_ne]; ring
  have ha'σa' : a' * σ a' = ι ((ϖ : New.LocField v) ^ ((2 * s - 1 : ℕ) : ℤ)) := by
    rw [hσa']
    calc a' * (-a') = -(ι ((ϖ : New.LocField v) ^ ((s - 1 : ℕ) : ℤ)) ^ 2 * (π : New.LocField w) ^ 2) := by
          dsimp only [a']; ring
      _ = ι (((ϖ : New.LocField v) ^ ((s - 1 : ℕ) : ℤ)) ^ 2 * (ϖ : New.LocField v)) := by
          rw [hπ2, mul_neg, neg_neg, ← map_pow, ← map_mul]
      _ = ι ((ϖ : New.LocField v) ^ ((2 * s - 1 : ℕ) : ℤ)) := by
          congr 1
          rw [← zpow_natCast ((ϖ : New.LocField v) ^ ((s - 1 : ℕ) : ℤ)) 2,
            ← zpow_mul, ← zpow_add_one₀ ϖ.ne_zero]
          congr 1; push_cast; omega
  have hb'σb' : b' * σ b' =
      ι (u_b ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) +
        (ϖ : New.LocField v) ^ (-((2 * s - 1 : ℕ) : ℤ)) / 4) := by
    have ha'2 : a' ^ 2 = -ι ((ϖ : New.LocField v) ^ ((2 * s - 1 : ℕ) : ℤ)) := by
      calc a' ^ 2 = -(a' * σ a') := by rw [hσa']; ring
        _ = _ := by rw [ha'σa']
    rw [hσb']; dsimp only [b']
    calc (ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ))) - (2 * a')⁻¹) *
          (ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ))) + (2 * a')⁻¹)
        = ι (u_b * (ϖ : New.LocField v) ^ (-(s : ℤ))) ^ 2 - (4 * a' ^ 2)⁻¹ := by
          field_simp [ha'_ne]; ring
      _ = ι (u_b ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ))) +
            ι ((ϖ : New.LocField v) ^ (-((2 * s - 1 : ℕ) : ℤ)) / 4) := by
          rw [ha'2, ← map_pow, mul_neg, ← map_ofNat ι 4, ← map_mul, inv_neg, sub_neg_eq_add,
            ← map_inv₀]
          refine congrArg₂ (· + ·) (congrArg ι ?_) (congrArg ι ?_)
          · rw [mul_pow, ← zpow_natCast ((ϖ : New.LocField v) ^ (-(s : ℤ))) 2, ← zpow_mul,
              show (-(s : ℤ)) * ((2 : ℕ) : ℤ) = -(r_Δ : ℤ) by omega]
          · rw [zpow_neg, inv_eq_one_div]; ring
      _ = _ := (map_add _ _ _).symm
  have heq00' : a' * σ a' + b' * σ b' * ι Δ' = ι t_u := by
    rw [ha'σa', hb'σb', ← map_mul, ← map_add]
    congr 1
    rw [hΔ'_def]
    have hce : u_b ^ 2 * u_Δ + (ϖ : New.LocField v) *
        ((ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) + u_Δ / 4) = t_u := by
      rw [hu_b_sq]; dsimp only [c_ev]; field_simp [hu_Δ_ne]; ring
    have hp1 : (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ) = 1 := by
      rw [← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero]
    have hp2 : (ϖ : New.LocField v) ^ (-((2 * s - 1 : ℕ) : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ) =
        (ϖ : New.LocField v) := by
      rw [← zpow_add₀ ϖ.ne_zero, show -((2 * s - 1 : ℕ) : ℤ) + (r_Δ : ℤ) = 1 by omega, zpow_one]
    have hp3 : (ϖ : New.LocField v) ^ ((2 * s - 1 : ℕ) : ℤ) =
        (ϖ : New.LocField v) * (ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) := by
      rw [← zpow_one_add₀ ϖ.ne_zero]; congr 1; omega
    calc (ϖ : New.LocField v) ^ ((2 * s - 1 : ℕ) : ℤ) +
          (u_b ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) +
            (ϖ : New.LocField v) ^ (-((2 * s - 1 : ℕ) : ℤ)) / 4) *
          ((ϖ : New.LocField v) ^ (r_Δ : ℤ) * u_Δ)
        = (ϖ : New.LocField v) * (ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) +
          u_b ^ 2 * ((ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ)) * u_Δ +
          ((ϖ : New.LocField v) ^ (-((2 * s - 1 : ℕ) : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ)) *
            (u_Δ / 4) := by rw [hp3]; ring
      _ = u_b ^ 2 * u_Δ + (ϖ : New.LocField v) *
            ((ϖ : New.LocField v) ^ ((2 * s - 2 : ℕ) : ℤ) + u_Δ / 4) := by
          rw [hp1, hp2]; ring
      _ = t_u := hce
  exact ⟨a', b', ha'_le, hb'_v, hb'_ne, heq00', heq10'⟩

omit [Algebra F New.Ω] in
lemma elliptic_E23_subC_impossible_even (v : New.FinPlace F)
    (d_Δ : ℕ) (hd_even : Even d_Δ) {Δ : New.LocField v}
    (hΔ_ne : Δ ≠ 0) (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    {ϖ : (New.LocField v)ˣ} (hϖv : Valued.v (ϖ : New.LocField v) = WithZero.exp (-1))
    {w_i : New.LocField v} (hw_i_le : Valued.v w_i ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)))
    (y_F x_F : New.LocField v) :
    WithZero.exp (-(d_Δ : ℤ)) ≤
      Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) := by
  obtain ⟨s_d, hd_even_eq⟩ := hd_even
  by_cases hx_le : Valued.v x_F ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ))
  · have hge : WithZero.exp (-(d_Δ : ℤ)) ≤ Valued.v (Δ - y_F ^ 2) := by
      have h1 := val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns y_F
      rw [Valuation.map_sub_swap, hΔ_v] at h1; exact h1
    have hcross_lt : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) < WithZero.exp (-(d_Δ : ℤ)) := by
      rw [map_mul, map_mul, map_mul, h2v, one_mul, hϖv]
      calc WithZero.exp (-1) * Valued.v w_i * Valued.v x_F
          ≤ WithZero.exp (-1) * WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) *
              WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_i_le WithZero.exp_pos.le) hx_le zero_le
              (mul_nonneg WithZero.exp_pos.le WithZero.exp_pos.le)
        _ = WithZero.exp (-1 + -((d_Δ / 2 : ℕ) : ℤ) + -((d_Δ / 2 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add, ← WithZero.exp_add]
        _ < WithZero.exp (-(d_Δ : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
    have hϖx2_lt : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) < WithZero.exp (-(d_Δ : ℤ)) := by
      rw [map_mul, hϖv, map_pow]
      calc WithZero.exp (-1) * Valued.v x_F ^ 2
          ≤ WithZero.exp (-1) * (WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hx_le 2) WithZero.exp_pos.le
        _ = WithZero.exp (-1 + 2 * -((d_Δ / 2 : ℕ) : ℤ)) := by
            simp only [WithZero.exp]
            rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj]
            exact Multiplicative.toAdd.injective (by simp)
        _ < WithZero.exp (-(d_Δ : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
    have hrest_lt : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) <
        Valued.v (Δ - y_F ^ 2) := by
      rw [sub_eq_add_neg]
      exact ((Valuation.map_add _ _ _).trans_lt (max_lt hcross_lt
        (by rw [Valuation.map_neg]; exact hϖx2_lt))).trans_le hge
    rw [show Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2 =
        (Δ - y_F ^ 2) + (2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) by ring,
      Valued.v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le]
    exact hge
  · have hx_gt : WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) < Valued.v x_F := lt_of_not_ge hx_le
    have hx0 : x_F ≠ 0 := fun h0 ↦ by simp [h0] at hx_gt
    have hϖx2_gt : WithZero.exp (-(d_Δ : ℤ)) < Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
      obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
      rw [← hrx, WithZero.exp, WithZero.coe_lt_coe] at hx_gt
      have hlog := Multiplicative.toAdd_lt.mpr hx_gt
      simp only [toAdd_ofAdd] at hlog
      rw [map_mul, hϖv, map_pow, ← hrx]
      simp only [WithZero.exp]
      rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
      exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
    have hcross_lt : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) <
        Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
      rw [map_mul, map_mul, map_mul, h2v, one_mul, map_mul, map_pow, sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hw_i_le.trans_lt hx_gt)
        (hϖv ▸ WithZero.exp_pos)) (Valued.v.pos_iff.mpr hx0)
    have hodd_ϖx2 : ∃ e : ℤ, Valued.v ((ϖ : New.LocField v) * x_F ^ 2) =
        WithZero.exp (2 * e - 1) := by
      obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
      refine ⟨Multiplicative.toAdd rx, ?_⟩
      rw [map_mul, hϖv, map_pow, ← hrx]
      simp only [WithZero.exp]
      rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj]
      exact Multiplicative.toAdd.injective (by simp; ring)
    have hdy_ne : Valued.v (Δ - y_F ^ 2) ≠ Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
      have hge : WithZero.exp (-(d_Δ : ℤ)) ≤ Valued.v (Δ - y_F ^ 2) := by
        have h1 := val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns y_F
        rw [Valuation.map_sub_swap, hΔ_v] at h1; exact h1
      have hdy_even : ∃ e : ℤ, Valued.v (Δ - y_F ^ 2) = WithZero.exp (2 * e) := by
        by_cases hlt : Valued.v (y_F ^ 2) < Valued.v Δ
        · refine ⟨-(s_d : ℤ), ?_⟩
          rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
            max_eq_left (by rw [Valuation.map_neg]; exact hlt.le), hΔ_v]
          congr 1; omega
        · have hle : Valued.v Δ ≤ Valued.v (y_F ^ 2) := not_lt.mp hlt
          have heq_y : Valued.v (Δ - y_F ^ 2) = Valued.v (y_F ^ 2) := by
            by_cases hdy_gt : Valued.v Δ < Valued.v (y_F ^ 2)
            · rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hdy_gt.ne),
                Valuation.map_neg, max_eq_right hdy_gt.le]
            · have hy_eq : Valued.v (y_F ^ 2) = Valued.v Δ := le_antisymm (not_lt.mp hdy_gt) hle
              refine le_antisymm ?_ (by rw [hy_eq, hΔ_v]; exact hge)
              rw [sub_eq_add_neg]
              exact (Valuation.map_add _ _ _).trans (max_le hy_eq.symm.le (by rw [Valuation.map_neg]))
          have hy0 : y_F ≠ 0 := fun h0 ↦ by simp [h0] at hle; exact hΔ_ne hle
          obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
          refine ⟨Multiplicative.toAdd ry, ?_⟩
          rw [heq_y, map_pow, ← hry, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj]
          exact Multiplicative.toAdd.injective (by simp)
      intro heq
      obtain ⟨e₁, he₁⟩ := hdy_even
      obtain ⟨e₂, he₂⟩ := hodd_ϖx2
      rw [he₁, he₂] at heq
      have hlog := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp heq)
      simp only [toAdd_ofAdd] at hlog
      omega
    have hterm_val : Valued.v ((Δ - y_F ^ 2) - (ϖ : New.LocField v) * x_F ^ 2) =
        max (Valued.v (Δ - y_F ^ 2)) (Valued.v ((ϖ : New.LocField v) * x_F ^ 2)) := by
      rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hdy_ne),
        Valuation.map_neg]
    have hmain_ge : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) ≤
        Valued.v ((Δ - y_F ^ 2) - (ϖ : New.LocField v) * x_F ^ 2) := by
      rw [hterm_val]; exact le_max_right _ _
    rw [show Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2 =
        ((Δ - y_F ^ 2) - (ϖ : New.LocField v) * x_F ^ 2) + 2 * (ϖ : New.LocField v) * w_i * x_F by ring,
      Valued.v.map_add_of_distinct_val (hcross_lt.trans_le hmain_ge).ne',
      max_eq_left (hcross_lt.le.trans hmain_ge)]
    exact hϖx2_gt.le.trans hmain_ge

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
