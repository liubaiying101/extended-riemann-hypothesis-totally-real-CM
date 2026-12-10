module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP59
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP61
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

lemma elliptic_E23_subC_constr_odd {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (m_t d_Δ : ℕ) {Δ : New.LocField (w.below F)}
    (hΔ_nsw : ¬ IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (t_u u_Δ : New.LocField (w.below F))
    (ht_u_v : Valued.v t_u = 1) (hu_Δ_v : Valued.v u_Δ = 1) (hu_Δ_ne : u_Δ ≠ 0)
    (htu_res_ns : ¬ IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨t_u, ht_u_v.le⟩))
    (htu_res_ne : IsLocalRing.residue (New.LocInt (w.below F)) ⟨t_u, ht_u_v.le⟩ ≠ 0)
    (huΔ_res_ne : IsLocalRing.residue (New.LocInt (w.below F)) ⟨u_Δ, hu_Δ_v.le⟩ ≠ 0)
    (r_Δ : ℕ) (Δ' : New.LocField (w.below F))
    (hΔ'_def : Δ' = (ϖ : New.LocField (w.below F)) ^ (r_Δ : ℤ) * u_Δ)
    (hΔ_eq_u : Δ = (ϖ : New.LocField (w.below F)) ^ (d_Δ : ℤ) * u_Δ)
    (s : ℕ) (hr_eq : r_Δ = 2 * s + 1) (hd_sum : d_Δ = 2 * (m_t + s) + 1) :
    ∃ a' b' : New.LocField w,
      Valued.v a' ≤ 1 ∧ Valued.v b' = WithZero.exp (r_Δ : ℤ) ∧ b' ≠ 0 ∧
      a' * New.locMap (quadExtGalAut F d).toRingHom hwσ a' +
        b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' *
          New.locMap (algebraMap F (quadExtField F d)) rfl Δ' =
        New.locMap (algebraMap F (quadExtField F d)) rfl t_u ∧
      b' * New.locMap (quadExtGalAut F d).toRingHom hwσ a' +
        a' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' = 1 ∧
      ∃ a₀_u u₂ : New.LocField (w.below F),
        Valued.v a₀_u = 1 ∧ Valued.v u₂ = 1 ∧ u₂ ≠ 0 ∧
        b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' =
          New.locMap (algebraMap F (quadExtField F d)) rfl
            ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField (w.below F)) ^ (-(r_Δ : ℤ))) ∧
        ∀ hle : Valued.v u₂ ≤ 1, IsLocalRing.residue (New.LocInt (w.below F)) ⟨u₂, hle⟩ ≠ 0 := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField v) := by rw [hϖ, hπσ]; ring
  have hm_uΔ_ns : ¬ IsSquare (-IsLocalRing.residue (New.LocInt v) ⟨u_Δ, hu_Δ_v.le⟩) := by
    intro hsq
    rw [show -IsLocalRing.residue (New.LocInt v) ⟨u_Δ, hu_Δ_v.le⟩ =
        IsLocalRing.residue (New.LocInt v) (-⟨u_Δ, hu_Δ_v.le⟩) from (map_neg _ _).symm] at hsq
    obtain ⟨r_res, hr_res⟩ := hsq
    obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective r_res
    have hx₀_v : Valued.v (x₀ : New.LocField v) = 1 := by
      by_contra! hne
      have hlt : Valued.v (x₀ : New.LocField v) < 1 := lt_of_le_of_ne x₀.2 hne
      have hr0 : r_res = 0 := hx₀ ▸ (IsLocalRing.residue_eq_zero_iff x₀).mpr
        ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt)
      rw [hr0, mul_zero] at hr_res
      have hneg0 : IsLocalRing.residue (New.LocInt v) (-⟨u_Δ, hu_Δ_v.le⟩) = 0 := by
        simpa using hr_res
      rw [map_neg, neg_eq_zero] at hneg0
      exact huΔ_res_ne hneg0
    have hsub_lt : Valued.v ((x₀ : New.LocField v) ^ 2 - (-u_Δ)) < Valued.v (4 : New.LocField v) := by
      rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
      have hsub_res : IsLocalRing.residue (New.LocInt v) (x₀ ^ 2 - (-⟨u_Δ, hu_Δ_v.le⟩)) = 0 := by
        rw [map_sub, map_pow, hx₀, hr_res, sq, sub_self]
      exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hsub_res)
    obtain ⟨u_sq, hu_sq_eq, _⟩ := hensel_sq_locField v hx₀_v hsub_lt
    have hd_odd : Odd d_Δ := ⟨m_t + s, by omega⟩
    have hιϖ_sq : ι (-ϖ : New.LocField v) = (π : New.LocField w) ^ 2 := by
      rw [map_neg, hϖ, hπσ]; ring
    apply hΔ_nsw
    refine ⟨(π : New.LocField w) ^ d_Δ * ι u_sq, ?_⟩
    have hΔ_eq' : Δ = (-(ϖ : New.LocField v)) ^ d_Δ * (-u_Δ) := by
      obtain ⟨t_o, ht_o⟩ := hd_odd
      have hpow1 : (-1 : New.LocField v) ^ d_Δ = -1 := by
        rw [ht_o, pow_add, pow_mul]; norm_num
      rw [show (-(ϖ : New.LocField v)) ^ d_Δ = (-1 : New.LocField v) ^ d_Δ * (ϖ : New.LocField v) ^ d_Δ by
        rw [← mul_pow]; simp, hpow1]
      calc Δ = (ϖ : New.LocField v) ^ (d_Δ : ℤ) * u_Δ := hΔ_eq_u
        _ = _ := by rw [zpow_natCast]; ring
    rw [hΔ_eq', map_mul, map_pow, hιϖ_sq, ← hu_sq_eq, map_pow]; ring
  obtain ⟨a₀_bar, u₂_bar, ha₀_bar_ne, hres_eq⟩ := resField_sq_add_mul_sq_eq hd hd8 hσ w hwσ hram
    huΔ_res_ne htu_res_ne hm_uΔ_ns htu_res_ns
  have hu₂_bar_ne : u₂_bar ≠ 0 := fun h0 ↦ htu_res_ns ⟨a₀_bar, by
    rw [← hres_eq, h0, zero_pow two_ne_zero, mul_zero, add_zero, sq]⟩
  obtain ⟨a₀_int, ha₀_int⟩ := IsLocalRing.residue_surjective a₀_bar
  obtain ⟨x₂_int, hx₂_int⟩ := IsLocalRing.residue_surjective u₂_bar
  have ha₀_u_v : Valued.v (a₀_int : New.LocField v) = 1 := by
    by_contra! hne
    have hlt : Valued.v (a₀_int : New.LocField v) < 1 := lt_of_le_of_ne a₀_int.2 hne
    exact ha₀_bar_ne (ha₀_int ▸ (IsLocalRing.residue_eq_zero_iff a₀_int).mpr
      ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt))
  have hx₂_v : Valued.v (x₂_int : New.LocField v) = 1 := by
    by_contra! hne
    have hlt : Valued.v (x₂_int : New.LocField v) < 1 := lt_of_le_of_ne x₂_int.2 hne
    exact hu₂_bar_ne (hx₂_int ▸ (IsLocalRing.residue_eq_zero_iff x₂_int).mpr
      ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt))
  let a₀_u : New.LocField v := a₀_int
  let c_odd : New.LocField v :=
    (t_u - a₀_u ^ 2) / u_Δ - (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2)
  have hc_odd_lt : Valued.v ((x₂_int : New.LocField v) ^ 2 - c_odd) < Valued.v (4 : New.LocField v) := by
    rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    let diff_int : New.LocInt v := ⟨u_Δ, hu_Δ_v.le⟩ * (x₂_int ^ 2) - (⟨t_u, ht_u_v.le⟩ - a₀_int ^ 2)
    have hdiff_res : IsLocalRing.residue (New.LocInt v) diff_int = 0 := by
      dsimp only [diff_int]
      rw [map_sub, map_mul, map_sub, map_pow, map_pow, hx₂_int, ha₀_int]
      linear_combination hres_eq
    have hdiff_lt : Valued.v ((diff_int : New.LocField v)) < 1 :=
      (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hdiff_res)
    have h1 : Valued.v ((x₂_int : New.LocField v) ^ 2 - (t_u - a₀_u ^ 2) / u_Δ) < 1 := by
      rw [show (x₂_int : New.LocField v) ^ 2 - (t_u - a₀_u ^ 2) / u_Δ = (diff_int : New.LocField v) / u_Δ by
        dsimp only [diff_int, a₀_u]; push_cast; field_simp [hu_Δ_ne]]
      rw [map_div₀, hu_Δ_v, div_one]; exact hdiff_lt
    have h2 : Valued.v ((ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2)) < 1 := by
      rw [map_div₀, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
        show (r_Δ : ℤ) • (-1 : ℤ) = -(r_Δ : ℤ) by simp,
        map_mul, show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow,
        one_mul, map_pow, ha₀_u_v, one_pow, div_one, WithZero.exp_lt_one_iff]
      omega
    rw [show (x₂_int : New.LocField v) ^ 2 - c_odd =
        ((x₂_int : New.LocField v) ^ 2 - (t_u - a₀_u ^ 2) / u_Δ) +
          (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2) by dsimp only [c_odd]; ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
  obtain ⟨u₂, hu₂_sq, hu₂_near⟩ := hensel_sq_locField v hx₂_v hc_odd_lt
  have hu₂_v : Valued.v u₂ = 1 := by
    have hsub1 : Valued.v (u₂ - x₂_int) < 1 := by simpa [h2v] using hu₂_near
    rw [show u₂ = (x₂_int : New.LocField v) + (u₂ - x₂_int) by ring,
      Valued.v.map_add_of_distinct_val (by rw [hx₂_v]; exact hsub1.ne'),
      hx₂_v, max_eq_left (hx₂_v ▸ hsub1.le)]
  have hu₂_ne : u₂ ≠ 0 := Valued.v.zero_iff.not.mp (hu₂_v ▸ one_ne_zero)
  have ha₀_u_ne : a₀_u ≠ 0 := Valued.v.zero_iff.not.mp (ha₀_u_v ▸ one_ne_zero)
  let a' : New.LocField w := ι a₀_u
  let b' : New.LocField w :=
    ι ((2 * a₀_u)⁻¹) - ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹
  have ha'_v : Valued.v a' = 1 := by
    dsimp only [a']; rw [v_locMap_ram_eq_sq w hram, ha₀_u_v, one_pow]
  have hb'_term1 : Valued.v (ι ((2 * a₀_u)⁻¹)) = 1 := by
    rw [v_locMap_ram_eq_sq w hram, map_inv₀, map_mul, h2v, ha₀_u_v, one_mul, inv_one, one_pow]
  have hb'_term2 : Valued.v (ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹) =
      WithZero.exp (r_Δ : ℤ) := by
    rw [map_mul, v_locMap_ram_eq_sq w hram, map_mul, hu₂_v, one_mul, map_zpow₀, hϖv,
      map_inv₀, hπv, ← WithZero.exp_neg, neg_neg]
    simp only [WithZero.exp]
    rw [← WithZero.coe_zpow, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hb'_lt : Valued.v (ι ((2 * a₀_u)⁻¹)) <
      Valued.v (ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹) := by
    rw [hb'_term1, hb'_term2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hb'_v : Valued.v b' = WithZero.exp (r_Δ : ℤ) := by
    dsimp only [b']
    rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hb'_lt.ne),
      Valuation.map_neg, max_eq_right hb'_lt.le, hb'_term2]
  have hb'_ne : b' ≠ 0 := Valued.v.zero_iff.not.mp (hb'_v ▸ WithZero.exp_ne_zero)
  have hσa' : σ a' = a' := locMap_gal_comp_incl w hwσ a₀_u
  have hσb' : σ b' =
      ι ((2 * a₀_u)⁻¹) + ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹ := by
    dsimp only [b', σ]
    rw [map_sub, locMap_gal_comp_incl, map_mul, locMap_gal_comp_incl,
      map_inv₀ (New.locMap (quadExtGalAut F d).toRingHom hwσ) (π : New.LocField w), hπσ, inv_neg]
    ring
  have heq10' : b' * σ a' + a' * σ b' = 1 := by
    rw [hσa', hσb']; dsimp only [b', a']
    rw [show (ι ((2 * a₀_u)⁻¹) - ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹) *
          ι a₀_u + ι a₀_u * (ι ((2 * a₀_u)⁻¹) +
          ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹) =
        2 * ι ((2 * a₀_u)⁻¹) * ι a₀_u by ring,
      ← map_ofNat ι 2, ← map_mul, ← map_mul, ← map_one ι]
    congr 1; field_simp [ha₀_u_ne]
  have hb'σb' : b' * σ b' =
      ι ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ))) := by
    rw [hσb']; dsimp only [b']
    have hπ_inv2 : ((π : New.LocField w)⁻¹) ^ 2 = -(ι (ϖ : New.LocField v))⁻¹ := by
      rw [inv_pow, hπ2]; ring
    have hpow_r : ((ϖ : New.LocField v) ^ (-(s : ℤ))) ^ 2 * (ϖ : New.LocField v)⁻¹ =
        (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) := by
      rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ ϖ.ne_zero]
      congr 1; push_cast; omega
    calc (ι ((2 * a₀_u)⁻¹) - ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹) *
          (ι ((2 * a₀_u)⁻¹) + ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) * (π : New.LocField w)⁻¹)
        = ι ((2 * a₀_u)⁻¹) ^ 2 -
            ι (u₂ * (ϖ : New.LocField v) ^ (-(s : ℤ))) ^ 2 * ((π : New.LocField w)⁻¹) ^ 2 := by ring
      _ = ι ((4 * a₀_u ^ 2)⁻¹) + ι (u₂ ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ))) := by
          rw [hπ_inv2, mul_neg, sub_neg_eq_add, ← map_pow, ← map_pow, ← map_inv₀, ← map_mul]
          exact congrArg₂ (· + ·) (congrArg ι (by field_simp [ha₀_u_ne]; ring))
            (congrArg ι (by rw [mul_pow, mul_assoc, hpow_r]))
      _ = _ := (map_add _ _ _).symm
  have heq00' : a' * σ a' + b' * σ b' * ι Δ' = ι t_u := by
    rw [hσa', hb'σb', show a' * a' = ι (a₀_u ^ 2) from by dsimp only [a']; rw [← map_mul, sq],
      ← map_mul, ← map_add]
    congr 1
    rw [hΔ'_def]
    have hp1 : (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ) = 1 := by
      rw [← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero]
    have hc_mul : u_Δ * u₂ ^ 2 =
        t_u - a₀_u ^ 2 - u_Δ * (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2) := by
      rw [hu₂_sq]; dsimp only [c_odd]; field_simp [hu_Δ_ne, ha₀_u_ne]
    calc a₀_u ^ 2 + ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ))) *
          ((ϖ : New.LocField v) ^ (r_Δ : ℤ) * u_Δ)
        = a₀_u ^ 2 + u_Δ * (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2) +
          u_Δ * u₂ ^ 2 * ((ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ)) := by ring
      _ = t_u := by rw [hp1, mul_one, hc_mul]; ring
  have hu₂_res_ne : IsLocalRing.residue (New.LocInt v) ⟨u₂, hu₂_v.le⟩ ≠ 0 := fun h0 ↦
    ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)).ne hu₂_v
  exact ⟨a', b', ha'_v.le.trans (by simp), hb'_v, hb'_ne, heq00', heq10',
    ⟨a₀_u, u₂, ha₀_u_v, hu₂_v, hu₂_ne, hb'σb', fun _ ↦ hu₂_res_ne⟩⟩

lemma elliptic_E23_subC_card {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ L_min : ℕ) (hk_lt : k < d_Δ)
    {Δ : New.LocField (w.below F)}
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (γ₀' : GL (Fin 2) (New.LocField w)) {a₀ b₀ : New.LocField w}
    (hγ'_mat : γ₀'.1 = !![a₀, b₀ * New.locMap (algebraMap F (quadExtField F d)) rfl Δ; b₀, a₀])
    {u_r w_i : New.LocField (w.below F)}
    (ha₀_eq : a₀ = b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl u_r +
      New.locMap (algebraMap F (quadExtField F d)) rfl w_i * (π : New.LocField w)))
    (ha₀_le : Valued.v a₀ ≤ 1) (hb₀_v : Valued.v b₀ = WithZero.exp (L_min : ℤ))
    (hu_r_v : Valued.v u_r = WithZero.exp (-(L_min : ℤ)))
    (hw_i_le : Valued.v w_i ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)))
    (m_t : ℕ) (hm_t_2 : 2 * m_t = k) (hL_min_def : L_min = d_Δ - m_t)
    (j : ℕ) (hj : j < k + 1) :
    (Nat.card {z' : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        Valued.v (b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl Δ -
            ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) *
              New.locMap (quadExtGalAut F d).toRingHom hwσ ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)) +
          a₀ * (New.locMap (quadExtGalAut F d).toRingHom hwσ ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) -
            (π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)) ≤
          WithZero.exp (-((L_min + j : ℕ) : ℤ))} : ℂ) =
      ((w.below F).q : ℂ) ^ (j / 2) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  let M_w := L_min + (j + 1) / 2
  have hP_cong (z₁ z₂ : New.LocField w)
      (hz₁ : Valued.v z₁ ≤ WithZero.exp (-(L_min : ℤ)))
      (hz₂ : Valued.v z₂ ≤ WithZero.exp (-(L_min : ℤ)))
      (hdz : Valued.v (z₁ - z₂) ≤ WithZero.exp (-((L_min + j : ℕ) : ℤ))) :
      Valued.v (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) ≤ WithZero.exp (-((L_min + j : ℕ) : ℤ)) ↔
      Valued.v (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) ≤ WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by
    have hdiff_expr :
        Valued.v ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) ≤
          WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by
      have heq : (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) =
          b₀ * ((z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂)) + a₀ * (σ (z₂ - z₁) - (z₂ - z₁)) := by
        rw [map_sub, map_sub]; ring
      rw [heq]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hb₀_v]
        have h1 : Valued.v ((z₁ - z₂) * σ z₁) ≤ WithZero.exp (-(L_min : ℤ)) *
            WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by
          rw [map_mul, hσv, mul_comm]; exact mul_le_mul hz₁ hdz zero_le WithZero.exp_pos.le
        have h2 : Valued.v (z₂ * σ (z₁ - z₂)) ≤ WithZero.exp (-(L_min : ℤ)) *
            WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by
          rw [map_mul, hσv]; exact mul_le_mul hz₂ hdz zero_le WithZero.exp_pos.le
        calc WithZero.exp (L_min : ℤ) * Valued.v ((z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂))
            ≤ WithZero.exp (L_min : ℤ) * (WithZero.exp (-(L_min : ℤ)) * WithZero.exp (-((L_min + j : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_left ((Valuation.map_add _ _ _).trans (max_le h1 h2)) WithZero.exp_pos.le
          _ = WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by
              rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
      · rw [map_mul]
        have h3 : Valued.v (σ (z₂ - z₁) - (z₂ - z₁)) ≤ WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by
          rw [sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans (max_le
            (by rw [hσv, show z₂ - z₁ = -(z₁ - z₂) by ring, Valuation.map_neg]; exact hdz)
            (by rw [Valuation.map_neg, show z₂ - z₁ = -(z₁ - z₂) by ring, Valuation.map_neg]; exact hdz))
        exact (mul_le_mul ha₀_le h3 zero_le zero_le_one).trans_eq (one_mul _)
    constructor <;> intro hv
    · rw [show b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂) =
          (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) +
            ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
              (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le hv hdiff_expr)
    · rw [show b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁) =
          (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
              (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hv (by rw [Valuation.map_neg]; exact hdiff_expr))
  have hP_iff (y_F x_F : New.LocField v)
      (_hy : Valued.v y_F ≤ WithZero.exp (-(((L_min + 1) / 2 : ℕ) : ℤ)))
      (_hx : Valued.v x_F ≤ WithZero.exp (-((L_min / 2 : ℕ) : ℤ))) :
      Valued.v (b₀ * (ι Δ - (ι y_F + ι x_F * (π : New.LocField w)) *
            σ (ι y_F + ι x_F * (π : New.LocField w))) +
          a₀ * (σ (ι y_F + ι x_F * (π : New.LocField w)) -
            (ι y_F + ι x_F * (π : New.LocField w)))) ≤ WithZero.exp (-((L_min + j : ℕ) : ℤ)) ↔
        Valued.v y_F ≤ WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ)) ∧
        Valued.v x_F ≤ WithZero.exp (-((M_w / 2 : ℕ) : ℤ)) := by
    rw [(elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ₀' hγ'_mat 0 _).2 u_r w_i y_F x_F ha₀_eq rfl,
      map_mul, hb₀_v, sub_eq_add_neg, ← neg_mul, ← map_neg ι, v_locMap_add_anti w hram hπv, Valuation.map_neg]
    have hshift :
        WithZero.exp (L_min : ℤ) * max
          (Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
            (ϖ : New.LocField v) * x_F ^ 2) ^ 2)
          (Valued.v (2 * u_r * x_F) ^ 2 * WithZero.exp (-1)) ≤
          WithZero.exp (-((L_min + j : ℕ) : ℤ)) ↔
        Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
          (ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) ∧
        Valued.v (u_r * x_F) ≤ WithZero.exp (-((L_min + j / 2 : ℕ) : ℤ)) := by
      constructor
      · intro h
        have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_max_left _ _) WithZero.exp_pos.le).trans h)
          (WithZero.exp_pos (a := -(L_min : ℤ))).le
        have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_max_right _ _) WithZero.exp_pos.le).trans h)
          (WithZero.exp_pos (a := -(L_min : ℤ))).le
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at h1 h2
        rw [mul_assoc, map_mul, h2v, one_mul] at h2
        refine ⟨?_, ?_⟩
        · by_cases hq0 : Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
              (ϖ : New.LocField v) * x_F ^ 2 = 0
          · simp [hq0]
          · obtain ⟨rq, hrq⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hq0)
            rw [← hrq, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at h1
            have hlog := Multiplicative.toAdd_le.mpr h1
            simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
            rw [← hrq, WithZero.exp, WithZero.coe_le_coe]
            exact Multiplicative.toAdd_le.mp (by simp; omega)
        · by_cases hux0 : u_r * x_F = 0
          · simp [hux0]
          · obtain ⟨rux, hrux⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hux0)
            rw [← hrux] at h2
            simp only [WithZero.exp] at h2
            rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe] at h2
            have hlog := Multiplicative.toAdd_le.mpr h2
            simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
            rw [← hrux, WithZero.exp, WithZero.coe_le_coe]
            exact Multiplicative.toAdd_le.mp (by simp; omega)
      · rintro ⟨h1, h2⟩
        refine (mul_le_mul_of_nonneg_left
          (max_le (c := WithZero.exp (-((2 * L_min + j : ℕ) : ℤ))) ?_ ?_) WithZero.exp_pos.le).trans
          (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
        · calc Valued.v _ ^ 2 ≤ (WithZero.exp (-(M_w : ℤ))) ^ 2 := pow_le_pow_left' h1 2
            _ ≤ WithZero.exp (-((2 * L_min + j : ℕ) : ℤ)) := by
                simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
                exact Multiplicative.toAdd_le.mp (by simp; omega)
        · rw [mul_assoc, map_mul, h2v, one_mul]
          calc Valued.v (u_r * x_F) ^ 2 * WithZero.exp (-1)
              ≤ (WithZero.exp (-((L_min + j / 2 : ℕ) : ℤ))) ^ 2 * WithZero.exp (-1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left' h2 2) WithZero.exp_pos.le
            _ ≤ WithZero.exp (-((2 * L_min + j : ℕ) : ℤ)) := by
                simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
                exact Multiplicative.toAdd_le.mp (by simp; omega)
    rw [hshift]
    exact elliptic_quad_box_iff hd8 w hram hϖv hΔ_v (by omega) (by omega) hu_r_v hw_i_le
  rw [elliptic_w_shifted_box_card hd hd8 hσ w hwσ hram hπv hπσ hϖv hϖ
    (by omega) (by omega) (by omega) (by omega) _ hP_cong hP_iff, Nat.cast_pow]
  congr 2; omega

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
