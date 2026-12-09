module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprime
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeEight
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormUnified
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12CuspEval
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Unified `CuspUnitFormAt` Constructors (`g = 1`)

Constructs `exists_cuspUnitFormAt_all` (for every regular cusp `A` with `pe ∣ A₁₀`, excluding
only the irregular cusp `m = 4 ∧ 2 ∣∣ A₁₀`) and `exists_cuspUnitFormAt_one_q_int` (at `A = 1`,
with integer `q`-expansion at `∞`).
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspUnitUnified

private def mkCuspUnitFormAt_of_raw {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {w0 w : ℕ} (hw0_le : w0 ≤ 5) (hw0_odd : Odd w0)
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (A : SL(2, ℤ))
    (FA0 : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w0 : ℤ))
    (hFA0_q : ∀ n : ℕ, (qExpansion 1 FA0).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hFA0_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
      ∀ (C_L : CuspLocalLiftBridge B hmL),
      FA0 ∈ integralAtCusps C_L.rNToComplex.range ((Gamma1 (pe * m)).map (mapGL ℝ)) (w0 : ℤ))
    (z0 : ℤ) (hz0_ndvd : ¬ (p : ℤ) ∣ z0)
    (hz0 : (qExpansion ((pe * m : ℕ) : ℝ) (slashToGamma FA0 A)).coeff 0 = (z0 : ℂ)) :
    { U : CuspUnitFormAt B pe w A //
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 FA0).coeff n = z) →
        ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 U.FA).coeff n = z } := by
  let N := pe * m
  have hdiff_ge : 4 ≤ w - w0 := by omega
  have hdiff_ev : Even (w - w0) := Nat.even_iff.mpr (by
    have h1 := Nat.odd_iff.mp hw_odd; have h2 := Nat.odd_iff.mp hw0_odd; omega)
  have hw_eq : (w0 : ℤ) + ((w - w0 : ℕ) : ℤ) = (w : ℤ) := by omega
  let U := evenLevelOneUnitForm (w - w0) (Or.inr hdiff_ge) hdiff_ev N
  let FA := _root_.ModularForm.mcast hw_eq (FA0.mul U)
  let FA_tr := slashToGamma FA A
  have hKm_le : Subfield.closure {z : ℂ | z ^ m = 1} ≤ Subfield.closure {z : ℂ | z ^ N = 1} := by
    refine Subfield.closure_le.mpr fun z hz ↦ Subfield.subset_closure ?_
    change z ^ N = 1
    rw [show N = m * pe by dsimp [N]; ring, pow_mul, hz, one_pow]
  obtain ⟨hl_q, hl_int, hl_c⟩ := liftWeight_mul_even_pub hw0_le hw_odd hw0_odd hw13 FA0
    (fun n ↦ hKm_le (hFA0_q n))
  have hz0_tr : (qExpansion N FA_tr).coeff 0 = (z0 : ℂ) :=
    (hl_c A).trans hz0
  have hz0_ne0 : (z0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hz0_ndvd (h ▸ dvd_zero _)
  have hFA_ne0 : FA ≠ 0 := fun h0 ↦ hz0_ne0 <| by
    have hcoe0 : (FA_tr : ℍ → ℂ) = 0 := by
      rw [coe_slashToGamma, h0, FunLike.coe_zero, SlashAction.zero_slash]
    have hq0 : (qExpansion N FA_tr).coeff 0 = 0 := by
      rw [show (FA_tr : ℍ → ℂ) = ((0 : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N)
        (w : ℤ)) : ℍ → ℂ) from hcoe0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
    rw [← hz0_tr, hq0]
  have hFA_q : ∀ n : ℕ, (qExpansion 1 FA).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} :=
    hl_q (Subfield.closure {z : ℂ | z ^ m = 1}).toSubring hFA0_q
  have hFA_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
      ∀ (C_L : CuspLocalLiftBridge B hmL),
      FA ∈ integralAtCusps C_L.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w : ℤ) :=
    fun L _ hmL hLp C_L ↦ hl_int C_L.rNToComplex.range (hFA0_int L hmL hLp C_L)
  refine ⟨⟨FA, FA_tr, hFA_ne0, hFA_q, hFA_int, rfl, z0, hz0_ndvd,
    by simpa only [N, Nat.cast_mul] using hz0_tr⟩, fun hq_int n ↦ ?_⟩
  obtain ⟨z, hz⟩ := hl_q (Int.castRingHom ℂ).range (fun k ↦ let ⟨z, hz⟩ := hq_int k; ⟨z, hz.symm⟩) n
  exact ⟨z, hz.symm⟩

lemma nonempty_cuspUnitFormAt_coprime_aux {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) (hm3 : 3 ≤ m)
    {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w) (A : SL(2, ℤ))
    (hirr : ¬ (m = 4 ∧ (2 : ℤ) ∣ A 1 0 ∧ ¬ (4 : ℤ) ∣ A 1 0)) :
    Nonempty { U : CuspUnitFormAt B pe w A // A = 1 → ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 U.FA).coeff n = z } := by
  let N := pe * m
  have hp : p.Prime := Fact.out
  have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa only [map_one, inv_one, one_smul] using
      natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
  by_cases h3m : 3 ∣ m
  · have h3N : 3 ∣ N := dvd_trans h3m (dvd_mul_left m pe)
    have h3N' : 3 * 1 ∣ N := by simpa using h3N
    let incl := Gamma1_map_le_Gamma1_map_of_dvd h3N'
    by_cases h3A : (3 : ℤ) ∣ A 1 0
    · obtain ⟨F0, hF0q, _, hF0int, hA_ex⟩ := baseForm_p3 (pe := 3) (m := 1) (dvd_refl 3)
      obtain ⟨Ftr0, hsl0, _, h0, _⟩ := hA_ex A h3A
      let FA0 := _root_.ModularForm.restrict incl F0
      have hq0_eq : (qExpansion N (slashToGamma FA0 A)).coeff 0 = (qExpansion 1 Ftr0).coeff 0 :=
        qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma FA0 A) Ftr0 (Nat.cast_pos.mpr (NeZero.pos N))
          one_pos hN_per (TauCeti.one_mem_strictPeriods_Gamma1_map 3) hsl0.symm
      have hsub (z0 : ℤ) (hz0 : (qExpansion 1 Ftr0).coeff 0 = z0) (hnd : ¬ (p : ℤ) ∣ z0) :=
        mkCuspUnitFormAt_of_raw B (by decide) (by decide) hw_odd hw13 A FA0
          (fun n ↦ let ⟨z, hz⟩ := hF0q n; hz ▸ intCast_mem _ z)
          (fun L _ hmL _ C ↦ (restrict_mem_integralAtCusps_iff incl).mpr
            (hF0int _ (cycRoots_mem_of_dvd_pub C (dvd_trans h3m hmL))))
          z0 hnd (hq0_eq.trans hz0)
      rcases h0 with h0 | h0
      · have hu := hsub 1 (by simpa using h0) (by exact_mod_cast hp.not_dvd_one)
        exact ⟨⟨hu.1, fun _ ↦ hu.2 hF0q⟩⟩
      · have hu := hsub (-1) (by simpa using h0)
          (fun hd : (p : ℤ) ∣ -1 ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_neg.mp hd)))
        exact ⟨⟨hu.1, fun _ ↦ hu.2 hF0q⟩⟩
    · have hAne1 : A ≠ 1 := fun h1 ↦ h3A (by simp [h1])
      have h0_cases := smallColForm3_slash_coeff_zero h3N A h3A
      have hsub (z0 : ℤ) (hz0 : (qExpansion N (slashToGamma (smallColForm3 h3N) A)).coeff 0 = z0)
          (hnd : ¬ (p : ℤ) ∣ z0) :=
        mkCuspUnitFormAt_of_raw B (by decide) (by decide) hw_odd hw13 A (smallColForm3 h3N)
          (fun n ↦ smallColForm3_qExpansion_mem h3N
            (fun ζ hζ ↦ Subfield.subset_closure (show ζ ^ m = 1 from by
              obtain ⟨t, ht⟩ := h3m; rw [ht, pow_mul, hζ, one_pow])) n)
          (fun L _ hmL _ C ↦ smallColForm3_integralAtCusps h3N
            (cycRoots_mem_of_dvd_pub C (dvd_trans h3m hmL)))
          z0 hnd hz0
      rcases h0_cases with h0 | h0
      · exact ⟨⟨(hsub 1 (by simpa using h0) (by exact_mod_cast hp.not_dvd_one)).1,
          fun h1 ↦ absurd h1 hAne1⟩⟩
      · exact ⟨⟨(hsub (-1) (by simpa using h0)
          (fun hd : (p : ℤ) ∣ -1 ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_neg.mp hd)))).1,
          fun h1 ↦ absurd h1 hAne1⟩⟩
  · by_cases hqm_ex : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ m
    · obtain ⟨q, hq_prime, hq5, hqm⟩ := hqm_ex
      have : NeZero q := ⟨by omega⟩
      have hqp : q ≠ p := fun heq ↦ by
        have hd : q ∣ Nat.gcd m p := Nat.dvd_gcd hqm (heq ▸ dvd_refl p)
        rw [hcop.gcd_eq_one] at hd; exact hq_prime.ne_one (Nat.dvd_one.mp hd)
      obtain ⟨w0, hw0, _, a, ha1, haq, hndvd⟩ := exists_coprime_bernoulli_weight hp hq_prime hq5 hqp
      have hq_odd : Odd q := Nat.odd_iff.mpr ((hq_prime.eq_two_or_odd).resolve_left (by omega))
      have hqN : q ∣ N := dvd_trans hqm (dvd_mul_left m pe)
      have hw5 : w0 = 5 → ¬ 3 ∣ q := fun _ h3q ↦ by
        have := (Nat.Prime.dvd_iff_eq hq_prime (by decide)).mp h3q; omega
      have hw0_le : w0 ≤ 5 := by rcases hw0 with rfl | rfl <;> omega
      have hw0_odd : Odd w0 := by rcases hw0 with rfl | rfl <;> decide
      have ha_ne0 : (a : ZMod q) ≠ 0 := fun h0 ↦ by
        have hd := (ZMod.natCast_eq_zero_iff a q).mp h0
        have hle := Nat.le_of_dvd ha1 hd; omega
      have ha_val : (a : ZMod q).val = a := ZMod.val_natCast_of_lt (by omega)
      let z0 : ℤ := bernoulliIntConst w0 q a
      have hz0_eq : bernoulliIntConst w0 q (a : ZMod q).val = z0 := by rw [ha_val]
      by_cases hqA : (q : ℤ) ∣ A 1 0
      · let FA0 := coprimeRowForm q N hqN w0 hw0 ((a : ZMod q) * (A 1 1 : ZMod q))
        have hFA0_q_int := (coprimeRowForm_qExpansion_int q N hqN hq_odd hw0 hw5
          ((a : ZMod q) * (A 1 1 : ZMod q))).1
        have hsl : (slashToGamma FA0 A : ℍ → ℂ) = (coprimeRowForm q N hqN w0 hw0 (a : ZMod q) : ℍ → ℂ) :=
          coprimeRowForm_slash_gamma0 q N hqN hw0 (a : ZMod q) A hqA
        have hq0 : (qExpansion N (slashToGamma FA0 A)).coeff 0 = (z0 : ℂ) := by
          rw [qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma FA0 A)
              (coprimeRowForm q N hqN w0 hw0 (a : ZMod q))
              (Nat.cast_pos.mpr (NeZero.pos N)) one_pos hN_per
              (TauCeti.one_mem_strictPeriods_Gamma1_map N) hsl,
            (coprimeRowForm_qExpansion_int q N hqN hq_odd hw0 hw5 (a : ZMod q)).2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h ha_ne0), hz0_eq]
        have hu := mkCuspUnitFormAt_of_raw B hw0_le hw0_odd hw_odd hw13 A FA0
          (fun n ↦ let ⟨z, hz⟩ := hFA0_q_int n; hz ▸ intCast_mem _ z)
          (fun L _ hmL _ C ↦ coprimeRowForm_integralAtCusps q N hqN hq_prime hq_odd hw0 hw5 _
            (cycRoots_mem_of_dvd_pub C (dvd_trans hqm hmL)))
          z0 hndvd hq0
        exact ⟨⟨hu.1, fun _ ↦ hu.2 hFA0_q_int⟩⟩
      · have hAne1 : A ≠ 1 := fun h1 ↦ hqA (by simp [h1])
        have : Fact q.Prime := ⟨hq_prime⟩
        have hA10_ne0 : (A 1 0 : ZMod q) ≠ 0 :=
          fun h0 ↦ hqA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        let a' : ZMod q := -(a : ZMod q) * (A 1 0 : ZMod q)⁻¹
        have ha'_mul : -a' * (A 1 0 : ZMod q) = (a : ZMod q) := by
          calc -a' * (A 1 0 : ZMod q)
              = (a : ZMod q) * ((A 1 0 : ZMod q)⁻¹ * (A 1 0 : ZMod q)) := by
                dsimp only [a']; ring
            _ = (a : ZMod q) := by rw [inv_mul_cancel₀ hA10_ne0, mul_one]
        have hne0' : -a' * (A 1 0 : ZMod q) ≠ 0 := ha'_mul ▸ ha_ne0
        have hq0 := coprimeColForm_slash_coeff_zero q N hqN hq_odd hw0 hw5 A a' hne0'
        rw [ha'_mul, hz0_eq] at hq0
        have hu := mkCuspUnitFormAt_of_raw B hw0_le hw0_odd hw_odd hw13 A
          (coprimeColForm q N hqN w0 hw0 a')
          (fun n ↦ coprimeColForm_qExpansion_mem q N hqN hw0 a' (fun ζ hζ ↦
            Subfield.subset_closure (show ζ ^ m = 1 from by
              obtain ⟨t, ht⟩ := hqm; rw [ht, pow_mul, hζ, one_pow])) n)
          (fun L _ hmL _ C ↦ coprimeColForm_integralAtCusps q N hqN hq_odd hw0 hw5 a'
            (cycRoots_mem_of_dvd_pub C (dvd_trans hqm hmL)))
          z0 hndvd hq0
        exact ⟨⟨hu.1, fun h1 ↦ absurd h1 hAne1⟩⟩
    · have h4m : 4 ∣ m := by
        rcases nat_ge3_decomp_pub m hm3 with h4 | h3 | hq
        · exact h4
        · exact absurd h3 h3m
        · exact absurd hq hqm_ex
      have h4N : 4 ∣ N := dvd_trans h4m (dvd_mul_left m pe)
      have h4N' : 4 * 1 ∣ N := by simpa using h4N
      let incl := Gamma1_map_le_Gamma1_map_of_dvd h4N'
      by_cases h4A : (4 : ℤ) ∣ A 1 0
      · obtain ⟨F0, hF0q, _, hF0int, hA_ex⟩ := baseForm_p2 (pe := 4) (m := 1) (dvd_refl 4)
        obtain ⟨Ftr0, hsl0, _, h0, _⟩ := hA_ex A h4A
        let FA0 := _root_.ModularForm.restrict incl F0
        have hq0_eq : (qExpansion N (slashToGamma FA0 A)).coeff 0 = (qExpansion 1 Ftr0).coeff 0 :=
          qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma FA0 A) Ftr0
            (Nat.cast_pos.mpr (NeZero.pos N)) one_pos hN_per
            (TauCeti.one_mem_strictPeriods_Gamma1_map 4) hsl0.symm
        have hsub (z0 : ℤ) (hz0 : (qExpansion 1 Ftr0).coeff 0 = z0) (hnd : ¬ (p : ℤ) ∣ z0) :=
          mkCuspUnitFormAt_of_raw B (by decide) (by decide) hw_odd hw13 A FA0
            (fun n ↦ let ⟨z, hz⟩ := hF0q n; hz ▸ intCast_mem _ z)
            (fun L _ hmL _ C ↦ (restrict_mem_integralAtCusps_iff incl).mpr
              (hF0int _ (cycRoots_mem_of_dvd_pub C (dvd_trans h4m hmL))))
            z0 hnd (hq0_eq.trans hz0)
        rcases h0 with h0 | h0
        · have hu := hsub 1 (by simpa using h0) (by exact_mod_cast hp.not_dvd_one)
          exact ⟨⟨hu.1, fun _ ↦ hu.2 hF0q⟩⟩
        · have hu := hsub (-1) (by simpa using h0)
            (fun hd : (p : ℤ) ∣ -1 ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_neg.mp hd)))
          exact ⟨⟨hu.1, fun _ ↦ hu.2 hF0q⟩⟩
      · by_cases h2A : (2 : ℤ) ∣ A 1 0
        · have hAne1 : A ≠ 1 := fun h1 ↦ h4A (by simp [h1])
          have hm_ne4 : m ≠ 4 := fun hm4 ↦ hirr ⟨hm4, h2A, h4A⟩
          have h8m : 8 ∣ m := by
            obtain ⟨k, hk⟩ := h4m
            have hk_ne0 : k ≠ 0 := by rintro rfl; exact NeZero.ne m (by simpa using hk)
            have hk_ne1 : k ≠ 1 := fun h1 ↦ hm_ne4 (by rw [hk, h1])
            have hk2 : 2 ∣ k := by
              by_contra h2nk
              let q := k.minFac
              have hqp : q.Prime := Nat.minFac_prime (by omega)
              have hqk : q ∣ k := Nat.minFac_dvd k
              have hqm : q ∣ m := dvd_trans hqk ⟨4, by rw [hk]; ring⟩
              have hq2 : q ≠ 2 := fun h2' ↦ h2nk (h2' ▸ hqk)
              have hq3 : q ≠ 3 := fun h3' ↦ h3m (h3' ▸ hqm)
              have hlt5 : ∀ x : ℕ, 2 ≤ x → x < 5 → x = 2 ∨ x = 3 ∨ x = 4 := fun _ _ _ ↦ by omega
              refine hqm_ex ⟨q, hqp, Nat.le_of_not_lt fun h5 ↦ ?_, hqm⟩
              rcases hlt5 q hqp.two_le h5 with h | h | h
              · exact hq2 h
              · exact hq3 h
              · exact absurd (h ▸ hqp) (by decide)
            obtain ⟨t, ht⟩ := hk2
            exact ⟨t, by rw [hk, ht]; ring⟩
          have h8N : 8 ∣ N := dvd_trans h8m (dvd_mul_left m pe)
          have hp2 : p ≠ 2 := fun hp2 ↦ by subst hp2; exact absurd (Nat.dvd_gcd (dvd_trans (by decide : 2 ∣ 4) h4m) (dvd_refl 2)) (by rw [hcop.gcd_eq_one]; decide)
          have hnd8 : ¬ (p : ℤ) ∣ 8 := fun hd ↦ hp2 <|
            ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) hp.ne_one).mp
              (hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp (by simpa using hd : (p : ℤ) ∣ ((2 ^ 3 : ℕ) : ℤ))))).symm
          have h0_cases := smallColForm8_slash_coeff_zero h8N A h2A h4A
          have hsub (z0 : ℤ) (hz0 : (qExpansion N (slashToGamma (smallColForm8 h8N) A)).coeff 0 = z0)
              (hnd : ¬ (p : ℤ) ∣ z0) :=
            mkCuspUnitFormAt_of_raw B (by decide) (by decide) hw_odd hw13 A (smallColForm8 h8N)
              (fun n ↦ smallColForm8_qExpansion_mem h8N
                (fun ζ hζ ↦ Subfield.subset_closure (show ζ ^ m = 1 from by
                  obtain ⟨t, ht⟩ := h8m; rw [ht, pow_mul, hζ, one_pow])) n)
              (fun L _ hmL _ C ↦ smallColForm8_integralAtCusps h8N
                (cycRoots_mem_of_dvd_pub C (dvd_trans h8m hmL)))
              z0 hnd hz0
          rcases h0_cases with h0 | h0
          · exact ⟨⟨(hsub 8 (by simpa using h0) hnd8).1, fun h1 ↦ absurd h1 hAne1⟩⟩
          · exact ⟨⟨(hsub (-8) (by simpa using h0) (fun hd ↦ hnd8 (dvd_neg.mp hd))).1,
              fun h1 ↦ absurd h1 hAne1⟩⟩
        · have hAne1 : A ≠ 1 := fun h1 ↦ h4A (by simp [h1])
          have h0_cases := smallColForm4_slash_coeff_zero h4N A h2A
          have hsub (z0 : ℤ) (hz0 : (qExpansion N (slashToGamma (smallColForm4 h4N) A)).coeff 0 = z0)
              (hnd : ¬ (p : ℤ) ∣ z0) :=
            mkCuspUnitFormAt_of_raw B (by decide) (by decide) hw_odd hw13 A (smallColForm4 h4N)
              (fun n ↦ smallColForm4_qExpansion_mem h4N
                (fun ζ hζ ↦ Subfield.subset_closure (show ζ ^ m = 1 from by
                  obtain ⟨t, ht⟩ := h4m; rw [ht, pow_mul, hζ, one_pow])) n)
              (fun L _ hmL _ C ↦ smallColForm4_integralAtCusps h4N
                (cycRoots_mem_of_dvd_pub C (dvd_trans h4m hmL)))
              z0 hnd hz0
          rcases h0_cases with h0 | h0
          · exact ⟨⟨(hsub 1 (by simpa using h0) (by exact_mod_cast hp.not_dvd_one)).1,
              fun h1 ↦ absurd h1 hAne1⟩⟩
          · exact ⟨⟨(hsub (-1) (by simpa using h0)
              (fun hd : (p : ℤ) ∣ -1 ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_neg.mp hd)))).1,
              fun h1 ↦ absurd h1 hAne1⟩⟩

theorem exists_cuspUnitFormAt_all {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (A : SL(2, ℤ)) (hA : (pe : ℤ) ∣ A 1 0)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨
      (3 ≤ m ∧ ¬ (m = 4 ∧ (2 : ℤ) ∣ A 1 0 ∧ ¬ (4 : ℤ) ∣ A 1 0))) :
    Nonempty { U : CuspUnitFormAt B pe w A //
      A = 1 → ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 U.FA).coeff n = z } := by
  let N := pe * m
  have hp : p.Prime := Fact.out
  by_cases hp_div : p ∣ pe ∧ (p = 2 → 4 ∣ pe)
  · obtain ⟨FA, FA_tr, hFA_sl, hFA_qz, hFA_tr_q, hFA_int, z0, hz0_ndvd, hz0⟩ :=
      exists_baseOddForm_at_cusp (m := m) hp_div.1 hp_div.2 hw_odd hw13 A hA
    have hz0_ne0 : (z0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hz0_ndvd (h ▸ dvd_zero _)
    have hFA_ne0 : FA ≠ 0 := fun h0 ↦ hz0_ne0 <| by
      have hcoe0 : (FA_tr : ℍ → ℂ) = 0 := by
        rw [hFA_sl, h0, FunLike.coe_zero, SlashAction.zero_slash]
      have hq0 : (qExpansion 1 FA_tr).coeff 0 = 0 := by
        rw [show (FA_tr : ℍ → ℂ) = ((0 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ))
          (w : ℤ)) : ℍ → ℂ) from hcoe0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
      rw [← hz0, hq0]
    let FA_tr_G := slashToGamma FA A
    have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      simpa only [map_one, inv_one, one_smul] using
        natCast_mem_strictPeriods_conjAct_of_Gamma_le
          (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
    have hz0_N : (qExpansion N FA_tr_G).coeff 0 = (z0 : ℂ) := by
      rw [qExpansion_coeff_zero_eq_of_coe_eq FA_tr_G FA_tr (Nat.cast_pos.mpr (NeZero.pos N))
        one_pos hN_per (TauCeti.one_mem_strictPeriods_Gamma1_map N) hFA_sl.symm, hz0]
    refine ⟨⟨⟨FA, FA_tr_G, hFA_ne0,
      fun n ↦ let ⟨z, hz⟩ := hFA_qz n; hz ▸ intCast_mem _ z,
      fun L _ _ hLp C_L ↦ (hFA_int _ (cycRoots_mem_of_dvd_pub C_L hLp)).1,
      rfl, z0, hz0_ndvd, by simpa only [N, Nat.cast_mul] using hz0_N⟩, fun _ ↦ hFA_qz⟩⟩
  · exact nonempty_cuspUnitFormAt_coprime_aux B (hcase.resolve_left hp_div).1 hw_odd hw13 A
      (hcase.resolve_left hp_div).2

end CuspUnitUnified

end Lib.HilbertModularForms.Silliman.DegreeOne
