module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSubfield
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

/-!
# Stabilizers of `CuspPUnram` under `G := (ZMod N)ˣ` (`g = 1`)

For `N = pe * m` with `Nat.Coprime m p`, `p ∣ pe`, proves that the stabilizer in `G := (ZMod N)ˣ`
of any `Γ₁(N)`-cusp `[A • ∞]` with `pe ∣ A 1 0` is contained in `{±1} × S₀`, where `S₀` is a
subgroup of order coprime to `p`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped Matrix MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

/-- Subgroup `S₀` of `(ZMod (pe * m))ˣ` trivial mod `pe` and mod every prime `q ∣ m`. -/
def cuspStabS0 (pe m : ℕ) [NeZero pe] [NeZero m] : Subgroup (ZMod (pe * m))ˣ where
  carrier := {a | Units.map (ZMod.castHom (dvd_mul_right pe m) (ZMod pe)).toMonoidHom a = 1 ∧
    ∀ q : ℕ, q.Prime → ∀ hqm : q ∣ m,
      Units.map (ZMod.castHom (dvd_trans hqm (dvd_mul_left m pe)) (ZMod q)).toMonoidHom a = 1}
  one_mem' := ⟨map_one _, fun _ _ _ ↦ map_one _⟩
  mul_mem' {a b} ha hb := ⟨by rw [map_mul, ha.1, hb.1, one_mul],
    fun q hq hqm ↦ by rw [map_mul, ha.2 q hq hqm, hb.2 q hq hqm, one_mul]⟩
  inv_mem' {a} ha := ⟨by rw [map_inv, ha.1, inv_one],
    fun q hq hqm ↦ by rw [map_inv, ha.2 q hq hqm, inv_one]⟩

theorem natCard_cuspStabS0_coprime {p pe m : ℕ} (hp : p.Prime) [NeZero pe] [NeZero m]
    (hcop : Nat.Coprime m p) (hN1 : 1 < pe * m) :
    Nat.Coprime (Nat.card (cuspStabS0 pe m)) p := by
  let N := pe * m
  have hN_pos : 0 < N := mul_pos (NeZero.pos pe) (NeZero.pos m)
  have hN_gt1 : Fact (1 < N) := ⟨hN1⟩
  rw [Nat.coprime_comm]
  refine hp.coprime_iff_not_dvd.mpr fun hpdvd ↦ ?_
  have : Finite (cuspStabS0 pe m) := inferInstance
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu_ord⟩ := _root_.exists_prime_orderOf_dvd_card' p (G := cuspStabS0 pe m) hpdvd
  have hu_pow : u ^ p = 1 := hu_ord ▸ pow_orderOf_eq_one u
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hu_ord, h1, orderOf_one])
  have hu_val_ge : 1 ≤ ((u : (ZMod N)ˣ) : ZMod N).val := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have h0' : ((u : (ZMod N)ˣ) : ZMod N) = 0 := by
      rw [← ZMod.natCast_zmod_val ((u : (ZMod N)ˣ) : ZMod N), h0, Nat.cast_zero]
    exact (u : (ZMod N)ˣ).ne_zero h0'
  let d := ((u : (ZMod N)ˣ) : ZMod N).val - 1
  let g := Nat.gcd d N
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right _ _
  have hpe_dvd_d : pe ∣ d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hu_val_ge, ZMod.natCast_val, sub_eq_zero]
    simpa using congrArg Units.val u.2.1
  have hpe_dvd_g : pe ∣ g := Nat.dvd_gcd hpe_dvd_d (dvd_mul_right pe m)
  have hg_lt_N : g < N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hN_pos hg_dvd_N) fun hgN ↦ hu_ne1 ?_
    have hNd : N ∣ d := hgN ▸ Nat.gcd_dvd_left d N
    apply Subtype.ext; apply Units.ext
    change ((u : (ZMod N)ˣ) : ZMod N) = 1
    have hd0 : (d : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff d N).mpr hNd
    rw [Nat.cast_sub hu_val_ge, ZMod.natCast_zmod_val, sub_eq_zero] at hd0
    simpa using hd0
  have hNg_gt : 1 < N / g := by
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
    exact (Nat.lt_div_iff_mul_lt' hg_dvd_N 1).mpr (by simpa using hg_lt_N)
  let q := (N / g).minFac
  have hq_prime : q.Prime := Nat.minFac_prime hNg_gt.ne'
  have hq_dvd_Ng : q ∣ N / g := Nat.minFac_dvd _
  have hqg_dvd_N : q * g ∣ N := by
    obtain ⟨r, hr⟩ := hq_dvd_Ng
    rw [← Nat.mul_div_cancel' hg_dvd_N, hr]
    exact ⟨r, by ring⟩
  have hNg_dvd_m : N / g ∣ m := by
    obtain ⟨s, hs⟩ := hpe_dvd_g
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
    obtain ⟨t, ht⟩ := hg_dvd_N
    have hpt : pe * m = pe * (s * t) := calc
      pe * m = N := rfl
      _ = g * t := ht
      _ = (pe * s) * t := by rw [hs]
      _ = pe * (s * t) := mul_assoc _ _ _
    have hm_eq : m = s * t := Nat.eq_of_mul_eq_mul_left (NeZero.pos pe) hpt
    have hNg_eq : N / g = t := by
      have : N = g * t := ht
      rw [this, Nat.mul_div_cancel_left _ hg0]
    exact hNg_eq ▸ ⟨s, by rw [hm_eq, mul_comm]⟩
  have hq_dvd_m : q ∣ m := dvd_trans hq_dvd_Ng hNg_dvd_m
  have hq_ne_p : q ≠ p := fun hqp ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (hqp ▸ hq_dvd_m) (dvd_refl p))
  have hq_dvd_d : q ∣ d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hu_val_ge, ZMod.natCast_val, sub_eq_zero]
    simpa using congrArg Units.val (u.2.2 q hq_prime hq_dvd_m)
  have hq_dvd_g : q ∣ g := Nat.dvd_gcd hq_dvd_d (dvd_trans hq_dvd_m (dvd_mul_left m pe))
  have hqg_dvd_g2 : q * g ∣ g ^ 2 := by
    rw [sq]; exact Nat.mul_dvd_mul_right hq_dvd_g g
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_left d N
  have hnot_q_dvd_t : ¬ q ∣ t := by
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
    have hdg : d / g = t := by
      have : d = g * t := ht
      rw [this, Nat.mul_div_cancel_left _ hg0]
    have hcop_dt : Nat.Coprime t (N / g) := hdg ▸ Nat.coprime_div_gcd_div_gcd hg0
    intro hqt
    exact hq_prime.not_dvd_one (hcop_dt.gcd_eq_one ▸ Nat.dvd_gcd hqt hq_dvd_Ng)
  have hu_eq : ((u : (ZMod N)ˣ) : ZMod N).val = 1 + g * t := by
    change d = g * t at ht
    dsimp only [d] at ht
    omega
  have hpow_zmod : ((((u : (ZMod N)ˣ) : ZMod N).val : ZMod (q * g)) ^ p) = 1 := by
    have h1 : (((u : (ZMod N)ˣ) : ZMod N).val : ZMod N) ^ p = 1 := by
      rw [ZMod.natCast_zmod_val]
      have h := congrArg (fun x : cuspStabS0 pe m ↦ ((x : (ZMod N)ˣ) : ZMod N)) hu_pow
      simpa using h
    have h2 : (ZMod.castHom hqg_dvd_N (ZMod (q * g)))
        ((((u : (ZMod N)ˣ) : ZMod N).val : ZMod N) ^ p) = 1 := by
      rw [h1, map_one]
    rwa [map_pow, map_natCast] at h2
  have hbin : (((1 + g * t : ℕ) : ZMod (q * g)) ^ p) = 1 + (p : ZMod (q * g)) * g * t := by
    have hg0 : ((g : ZMod (q * g)) ^ 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hqg_dvd_g2
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_comm 1 _, add_pow]
    have hgt2 : ∀ k ∈ Finset.range (p + 1), 2 ≤ k →
        ((g : ZMod (q * g)) * t) ^ k * (1 : ZMod (q * g)) ^ (p - k) *
          (p.choose k : ZMod (q * g)) = 0 := by
      intro k _ hk
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk
      rw [hr, mul_pow, pow_add, hg0]
      ring
    have h01 : (Finset.range (p + 1)).filter (· < 2) = {0, 1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      have := hp.two_le; omega
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1)) (· < 2)]
    have hrest : ∑ k ∈ (Finset.range (p + 1)).filter (fun k ↦ ¬ k < 2),
        ((g : ZMod (q * g)) * t) ^ k * (1 : ZMod (q * g)) ^ (p - k) *
          (p.choose k : ZMod (q * g)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hgt2 k (Finset.mem_filter.mp hk).1 (Nat.le_of_not_lt (Finset.mem_filter.mp hk).2)
    rw [hrest, add_zero, h01, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [Nat.choose_one_right]
    ring
  rw [hu_eq, hbin, add_eq_left] at hpow_zmod
  have hdvd_qg : q * g ∣ p * g * t := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hpow_zmod
  have hdvd_q : q ∣ p * t := by
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
    have : q * g ∣ (p * t) * g := by
      convert hdvd_qg using 1
      ring
    exact (mul_dvd_mul_iff_right hg0.ne').mp this
  rcases hq_prime.dvd_mul.mp hdvd_q with hqp | hqt
  · exact hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp)
  · exact hnot_q_dvd_t hqt

theorem cuspOrbitOfSL2Z_Gamma1_diagSL_eq_iff {pe m : ℕ} [NeZero pe] [NeZero m]
    (A γ_a : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) {a : (ZMod (pe * m))ˣ}
    (hγa : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ_a =
      diagSL (pe * m) a)
    (hcusp : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ_a * A) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A) :
    ∃ ε : ℤˣ, ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (a : ZMod (pe * m)) = (ε : ZMod pe) ∧
      ((Units.map (Int.castRingHom (ZMod (pe * m))).toMonoidHom ε)⁻¹ * a) ∈
        cuspStabS0 pe m := by
  let N := pe * m
  have h10_mod : (((γ_a * A) 1 0 : ℤ) : ZMod N) = (a : ZMod N) * (A 1 0 : ZMod N) := by
    have h : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (γ_a * A)) 1 0 =
        (diagSL N a * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A) 1 0 := by
      rw [map_mul, hγa]
    change (((γ_a * A) 1 0 : ℤ) : ZMod N) = _ at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [diagSL]
  have h11_mod : (((γ_a * A) 1 1 : ℤ) : ZMod N) = (a : ZMod N) * (A 1 1 : ZMod N) := by
    have h : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (γ_a * A)) 1 1 =
        (diagSL N a * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A) 1 1 := by
      rw [map_mul, hγa]
    change (((γ_a * A) 1 1 : ℤ) : ZMod N) = _ at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [diagSL]
  have key (ε : ℤˣ) (j : ℤ)
      (hc : (((γ_a * A) 1 0 : ℤ) : ZMod N) = (ε : ZMod N) * (A 1 0 : ZMod N))
      (hd : (((γ_a * A) 1 1 : ℤ) : ZMod N) = (ε : ZMod N) * (A 1 1 + j * A 1 0 : ZMod N)) :
      ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (a : ZMod N) = (ε : ZMod pe) ∧
        ((Units.map (Int.castRingHom (ZMod N)).toMonoidHom ε)⁻¹ * a) ∈ cuspStabS0 pe m := by
    let u := (Units.map (Int.castRingHom (ZMod N)).toMonoidHom ε)⁻¹ * a
    have hA11_pe_unit : IsUnit ((A 1 1 : ℤ) : ZMod pe) := by
      have hdet : (A 0 0 : ZMod pe) * (A 1 1 : ZMod pe) -
          (A 0 1 : ZMod pe) * (A 1 0 : ZMod pe) = 1 := by
        have h := congrArg (Int.castRingHom (ZMod pe)) A.det_coe
        rw [Matrix.det_fin_two] at h; simpa using h
      have h0 : ((A 1 0 : ℤ) : ZMod pe) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) pe).mpr hA10
      rw [h0, mul_zero, sub_zero, mul_comm] at hdet
      exact IsUnit.of_mul_eq_one _ hdet
    have ha_pe : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (a : ZMod N) = (ε : ZMod pe) := by
      have hd_pe := congrArg (ZMod.castHom (dvd_mul_right pe m) (ZMod pe)) (h11_mod.symm.trans hd)
      have h0 : ((A 1 0 : ℤ) : ZMod pe) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) pe).mpr hA10
      simp only [map_mul, map_add, map_intCast] at hd_pe
      rw [h0, mul_zero, add_zero] at hd_pe
      exact hA11_pe_unit.mul_right_cancel hd_pe
    refine ⟨ha_pe, ?_, fun q hq hqm ↦ ?_⟩
    · apply Units.ext
      have hε : ZMod.castHom (dvd_mul_right pe m) (ZMod pe)
          (((Units.map (Int.castRingHom (ZMod N)).toMonoidHom ε)⁻¹ : (ZMod N)ˣ) : ZMod N) =
          (ε : ZMod pe)⁻¹ := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      change (ZMod.castHom (dvd_mul_right pe m) (ZMod pe))
        (((Units.map (Int.castRingHom (ZMod N)).toMonoidHom ε)⁻¹ * a : (ZMod N)ˣ) : ZMod N) = 1
      rw [Units.val_mul, map_mul, hε, ha_pe]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    · have : Fact q.Prime := ⟨hq⟩
      let πq := ZMod.castHom (dvd_trans hqm (dvd_mul_left m pe)) (ZMod q)
      have h_eps_inv : πq ((Units.map (Int.castRingHom (ZMod N)).toMonoidHom ε)⁻¹ : (ZMod N)ˣ) =
          (ε : ZMod q)⁻¹ := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      have hu_eq_q : πq (u : ZMod N) = (ε : ZMod q)⁻¹ * πq (a : ZMod N) := by
        simp only [u, Units.val_mul, map_mul, h_eps_inv]
      have hu10 : πq (u : ZMod N) * (A 1 0 : ZMod q) = (A 1 0 : ZMod q) := by
        have hc_q := congrArg πq (h10_mod.symm.trans hc)
        simp only [map_mul, map_intCast] at hc_q
        rw [hu_eq_q, mul_assoc, hc_q, ← mul_assoc]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      have hu11 : πq (u : ZMod N) * (A 1 1 : ZMod q) =
          (A 1 1 : ZMod q) + (j : ZMod q) * (A 1 0 : ZMod q) := by
        have hd_q := congrArg πq (h11_mod.symm.trans hd)
        simp only [map_mul, map_add, map_intCast] at hd_q
        rw [hu_eq_q, mul_assoc, hd_q, ← mul_assoc]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      apply Units.ext
      change πq (u : ZMod N) = 1
      by_cases h0 : (A 1 0 : ZMod q) = 0
      · have hA11_ne0 : (A 1 1 : ZMod q) ≠ 0 := fun h11 ↦ by
          have hdet : (A 0 0 : ZMod q) * (A 1 1 : ZMod q) -
              (A 0 1 : ZMod q) * (A 1 0 : ZMod q) = 1 := by
            have h := congrArg (Int.castRingHom (ZMod q)) A.det_coe
            rw [Matrix.det_fin_two] at h; simpa using h
          rw [h0, h11, mul_zero, mul_zero, sub_zero] at hdet
          exact zero_ne_one hdet
        rw [h0, mul_zero, add_zero] at hu11
        exact mul_right_cancel₀ hA11_ne0 (by simpa using hu11)
      · exact mul_right_cancel₀ h0 (by simpa using hu10)
  rw [eq_comm, TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at hcusp
  obtain ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ := hcusp
  · exact ⟨1, key 1 j (by simpa using hc) (by simpa using hd)⟩
  · exact ⟨-1, key (-1) j (by simpa [neg_mul, one_mul] using hc) (by
      rw [hd]; push_cast; ring)⟩

end Lib.HilbertModularForms.Silliman.DegreeOne
