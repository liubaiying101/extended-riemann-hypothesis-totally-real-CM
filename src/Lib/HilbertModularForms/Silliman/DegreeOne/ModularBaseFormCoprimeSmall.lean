module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeCol
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.LSeries.ZMod

/-!
# Small-Level Coprime-Cusp Base Forms (`v = 4, 8, 3`, `g = 1`)

Constructs unit forms for cusps NOT divisible by `4`, `8`, or `3` when `4 ∣ m`, `8 ∣ m`, or
`3 ∣ m`:
1. `smallColForm4` (`v = 4`, weight `3`): `coeff 0 = ±1` whenever `Odd A₁₀`, integral over `ℤ[i]`.
2. `smallColForm8` (`v = 8`, weight `3`): `coeff 0 = ±8` whenever `2 ∣ A₁₀ ∧ ¬ 4 ∣ A₁₀`,
   integral over `ℤ[i]`.
3. `smallColForm3` (`v = 3`, weight `5`): `coeff 0 = ±1` whenever `¬ 3 ∣ A₁₀`, integral over
   `ℤ[ζ₃]`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section SmallCoprimeCusps

def smallScale (w0 v : ℕ) : ℂ :=
  (((w0 - 1).factorial : ℂ) * (v : ℂ) ^ w0) / (2 * (-2 * π * Complex.I) ^ w0)

lemma smallScale_mul_qFactor {w0 v : ℕ} [NeZero v] (_hw : w0 = 3 ∨ w0 = 5) :
    smallScale w0 v * ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (v : ℂ) ^ w0)) = 1 / 2 := by
  have hfac : ((w0 - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hpow : (-2 * π * Complex.I : ℂ) ^ w0 ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  dsimp only [smallScale]; field_simp

private lemma smallScale_mul_tsum_stdDiff_one {v w0 : ℕ} [NeZero v] (hw : w0 = 3 ∨ w0 = 5)
    (hv2 : 2 ≤ v) (hne : (1 : ZMod v) ≠ -(1 : ZMod v)) :
    smallScale w0 v * ∑' d : ℤ, stdDiff (1 : ZMod v) (d : ZMod v) * (d : ℂ) ^ (-(w0 : ℤ)) =
      (v : ℂ) ^ w0 / (w0 : ℂ) * (((Polynomial.bernoulli w0).eval (1 / (v : ℚ)) : ℚ) : ℂ) := by
  have hw2 : 2 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  have hw_odd : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
  rw [(ZMod.hasSum_mul_zpow_neg_bernoulli (stdDiff (1 : ZMod v)) hw2).tsum_eq]
  have h1v : (1 : ZMod v).val = 1 := @ZMod.val_one v ⟨by omega⟩
  have hnegv : (-(1 : ZMod v)).val = v - 1 := by
    rw [ZMod.neg_val, ite_eq_right (by intro h; have := hne; simp [h] at this), h1v]
  have h1_le : 1 ≤ v := by omega
  have hB_sym : (Polynomial.bernoulli w0).eval (((-(1 : ZMod v)).val : ℚ) / v) =
      -(Polynomial.bernoulli w0).eval ((1 : ℚ) / v) := by
    have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
    have hsub : (((-(1 : ZMod v)).val : ℚ) / v) = 1 - (1 : ℚ) / v := by
      rw [hnegv, Nat.cast_sub h1_le, Nat.cast_one]; field_simp
    rw [hsub]; rcases hw with rfl | rfl <;> [rw [eval_bernoulli_three, eval_bernoulli_three];
      rw [eval_bernoulli_five, eval_bernoulli_five]] <;> ring
  have hsum : ∑ j : ZMod v, ZMod.dft (stdDiff (1 : ZMod v)) j *
        (((Polynomial.bernoulli w0).eval ((j.val : ℚ) / v) : ℚ) : ℂ) =
      2 * (v : ℂ) * (((Polynomial.bernoulli w0).eval ((1 : ℚ) / v) : ℚ) : ℂ) := by
    simp_rw [dft_stdDiff (1 : ZMod v), mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∀ u : ZMod v, ∑ j : ZMod v, (v : ℂ) * (if j = u then (1 : ℂ) else 0) *
        (((Polynomial.bernoulli w0).eval ((j.val : ℚ) / v) : ℚ) : ℂ) =
        (v : ℂ) * (((Polynomial.bernoulli w0).eval ((u.val : ℚ) / v) : ℚ) : ℂ) := fun u ↦ by
      rw [Finset.sum_eq_single u (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ u) h)]; simp
    rw [h1 1, h1 (-1), h1v, hB_sym]; push_cast; ring
  have hfac_eq : (w0.factorial : ℂ) = (w0 : ℂ) * ((w0 - 1).factorial : ℂ) := by
    rcases hw with rfl | rfl <;> norm_num [Nat.factorial]
  have h2pi_eq : (-2 * π * Complex.I : ℂ) ^ w0 = -(2 * π * Complex.I) ^ w0 := by
    rw [show (-2 * π * Complex.I : ℂ) ^ w0 = (-1 : ℂ) ^ w0 * (2 * π * Complex.I) ^ w0 from by
      rw [← mul_pow]; congr 1; ring, hw_odd, neg_one_mul]
  have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have h2pi0 : (2 * π * Complex.I : ℂ) ^ w0 ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hw0_ne : (w0 : ℂ) ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  have hfac0 : ((w0 - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hsum]; dsimp only [smallScale]; rw [h2pi_eq, hfac_eq]; field_simp

lemma smallScale3_4_tsum_stdDiff :
    smallScale 3 4 * ∑' d : ℤ, stdDiff (1 : ZMod 4) (d : ZMod 4) * (d : ℂ) ^ (-(3 : ℤ)) = 1 := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, smallScale_mul_tsum_stdDiff_one (v := 4)
    (Or.inl rfl) (by decide) (by decide), eval_bernoulli_three]; norm_num

lemma smallScale5_3_tsum_stdDiff :
    smallScale 5 3 * ∑' d : ℤ, stdDiff (1 : ZMod 3) (d : ZMod 3) * (d : ℂ) ^ (-(5 : ℤ)) = -1 := by
  rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, smallScale_mul_tsum_stdDiff_one (v := 3)
    (Or.inr rfl) (by decide) (by decide), eval_bernoulli_five]; norm_num

lemma smallOddSymm_integralAtCusps {v N w0 : ℕ} [NeZero v] [NeZero N] (hvN : v ∣ N)
    (hw : w0 = 3 ∨ w0 = 5) {W : (Fin 2 → ZMod v) → ℂ}
    (hW_inv : ∀ γ ∈ Gamma1 v, ∀ a,
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) = W a)
    (hW_odd : ∀ x, W (-x) = -W x)
    (hW_mem : ∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ v = 1 → ζ ∈ R) → ∀ x, W x ∈ R)
    (hW_const : ∀ (R : Subring ℂ), (∀ ζ : ℂ, ζ ^ v = 1 → ζ ∈ R) → ∀ (γ : SL(2, ℤ)),
      smallScale w0 v *
        ∑' d : ℤ, W ((![0, (d : ZMod v)] : Fin 2 → ZMod v) ᵥ*
          (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) *
          (d : ℂ) ^ (-(w0 : ℤ)) ∈ R)
    {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ v = 1 → ζ ∈ R) :
    smallScale w0 v • weightedEisensteinSeriesMF_gamma1 hvN W
      (by rcases hw with rfl | rfl <;> decide) hW_inv ∈
      integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) := by
  have hk3 : 3 ≤ (w0 : ℤ) := by rcases hw with rfl | rfl <;> decide
  have hk3N : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  let f0 := weightedEisensteinSeriesMF_gamma1 (dvd_refl v) W hk3 hW_inv
  have hrf : smallScale w0 v • weightedEisensteinSeriesMF_gamma1 hvN W
        (by rcases hw with rfl | rfl <;> decide) hW_inv =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hvN) (smallScale w0 v • f0) := by
    ext τ; rfl
  rw [hrf, restrict_mem_integralAtCusps_iff (Gamma1_map_le_Gamma1_map_of_dvd hvN),
    mem_integralAtCusps_iff_qExpansion_coeff_mem (N := v) (Subgroup.map_mono (Gamma_le_Gamma1 v))]
  intro γ n
  let W' : (Fin 2 → ZMod v) → ℂ := fun a ↦
    W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)))
  have htr : translate (smallScale w0 v • f0) (mapGL ℝ γ) =
      smallScale w0 v • translate f0 (mapGL ℝ γ) := by
    have h := (translateₗ (k := (w0 : ℤ)) (mapGL ℝ γ) (by simp)).map_smul (smallScale w0 v) f0
    rwa [translateₗ_apply, translateₗ_apply] at h
  have hfγ : ⇑(translate f0 (mapGL ℝ γ)) = weightedEisensteinSeries W' w0 := by
    rw [coe_translate, coe_weightedEisensteinSeriesMF_gamma1]
    exact (ModularForm.SL_slash _ γ).symm.trans (weightedEisensteinSeries_slash_apply W w0 γ)
  have hvγ := natCast_mem_strictPeriods_conjAct_of_Gamma_le (Subgroup.map_mono (Gamma_le_Gamma1 v)) γ
  rw [htr, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos v)) hvγ,
    PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' hvγ hk3N hfγ n]
  split_ifs with hn
  · exact hW_const R hR γ
  · have hw1 : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
    have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal,
          ZMod.dft (fun d ↦ W' ![(x.1 : ZMod v), d] + (-1) ^ w0 * W' ![-(x.1 : ZMod v), -d])
            (-(x.2 : ZMod v)) * (x.2 : ℂ) ^ (w0 - 1) =
        2 * ∑ x ∈ n.divisorsAntidiagonal,
          ZMod.dft (fun d ↦ W' ![(x.1 : ZMod v), d]) (-(x.2 : ZMod v)) * (x.2 : ℂ) ^ (w0 - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfold (d : ZMod v) :
          W' ![(x.1 : ZMod v), d] + (-1 : ℂ) ^ w0 * W' ![-(x.1 : ZMod v), -d] =
            2 * W' ![(x.1 : ZMod v), d] := by
        have hneg : ![-(x.1 : ZMod v), -d] = - ![(x.1 : ZMod v), d] := by ext i; fin_cases i <;> rfl
        have hW'neg : W' ![-(x.1 : ZMod v), -d] = -W' ![(x.1 : ZMod v), d] := by
          dsimp only [W']; rw [hneg, Matrix.neg_vecMul]; exact hW_odd _
        rw [hw1, hW'neg]; ring
      have hdft2 : ZMod.dft (fun d ↦ W' ![(x.1 : ZMod v), d] + (-1) ^ w0 * W' ![-(x.1 : ZMod v), -d])
            (-(x.2 : ZMod v)) =
          2 * ZMod.dft (fun d ↦ W' ![(x.1 : ZMod v), d]) (-(x.2 : ZMod v)) := by
        simp_rw [hfold, ZMod.dft_apply, smul_eq_mul, mul_left_comm _ (2 : ℂ), ← Finset.mul_sum]
      rw [hdft2]; ring
    have hmul_eq (S : ℂ) : smallScale w0 v *
        ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (v : ℂ) ^ w0) * (2 * S)) = S := by
      calc smallScale w0 v *
            ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (v : ℂ) ^ w0) * (2 * S))
          = (smallScale w0 v *
              ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (v : ℂ) ^ w0))) * 2 * S := by ring
        _ = (1 / 2 : ℂ) * 2 * S := by rw [smallScale_mul_qFactor hw]
        _ = S := by ring
    rw [hsum_eq, hmul_eq]
    exact R.sum_mem fun x _ ↦ R.mul_mem
      (ZMod.dft_apply_mem hR (fun d ↦ hW_mem R hR _) _) (R.pow_mem (natCast_mem R _) _)

private lemma smallColForm_qExpansion_mem {v N w0 : ℕ} [NeZero v] [NeZero N] (hvN : v ∣ N)
    (hw : w0 = 3 ∨ w0 = 5) (a : ZMod v) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ v = 1 → ζ ∈ R) (n : ℕ) :
    (qExpansion 1 (smallScale w0 v • weightedEisensteinSeriesMF_gamma1 hvN (coprimeColWeight a)
      (by rcases hw with rfl | rfl <;> decide : (3 : ℤ) ≤ (w0 : ℤ))
      (coprimeColWeight_gamma1 a))).coeff n ∈ R := by
  have hk3 : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  let g0 := weightedEisensteinSeriesMF_gamma1 hvN (coprimeColWeight a)
    (by exact_mod_cast hk3 : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeColWeight_gamma1 a)
  let f := smallScale w0 v • g0
  have hq_exp : qExpansion v f = PowerSeries.expand v (NeZero.ne v) (qExpansion 1 f) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos v)
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma1_map N))
  have hf_val : ⇑g0 = weightedEisensteinSeries (coprimeColWeight a) w0 := rfl
  have hv_per : (v : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    simpa using AddSubgroup.nsmul_mem ((Gamma1 N).map (mapGL ℝ)).strictPeriods
      (one_mem_strictPeriods_Gamma1_map N) v
  rcases eq_or_ne n 0 with rfl | hn
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff 0) hq_exp
    rw [PowerSeries.coeff_expand, ite_eq_left (dvd_zero v), Nat.zero_div] at hc
    change (qExpansion 1 f).coeff 0 ∈ R
    rw [← hc, show ⇑f = smallScale w0 v • ⇑g0 from FunLike.coe_smul _ _,
      ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos v)) hv_per, PowerSeries.coeff_smul,
      smul_eq_mul, qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hv_per hk3 hf_val 0, ite_eq_left rfl]
    simp [coprimeColWeight, stdDiff_zero_right, R.zero_mem]
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff (v * n)) hq_exp
    rw [PowerSeries.coeff_expand_mul] at hc
    change (qExpansion 1 f).coeff n ∈ R
    rw [← hc, show ⇑f = smallScale w0 v • ⇑g0 from FunLike.coe_smul _ _,
      ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos v)) hv_per, PowerSeries.coeff_smul,
      smul_eq_mul, qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hv_per hk3 hf_val (v * n),
      ite_eq_right (mul_ne_zero (NeZero.ne v) hn)]
    have hw1 : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
    have hsum : ∑ x ∈ (v * n).divisorsAntidiagonal,
          ZMod.dft (fun d ↦ coprimeColWeight a ![(x.1 : ZMod v), d] +
            (-1) ^ w0 * coprimeColWeight a ![-(x.1 : ZMod v), -d]) (-(x.2 : ZMod v)) *
            (x.2 : ℂ) ^ (w0 - 1) =
        2 * (v : ℂ) * ∑ x ∈ (v * n).divisorsAntidiagonal,
          (if (-(x.2 : ZMod v)) = 0 then stdDiff a (x.1 : ZMod v) else 0) * (x.2 : ℂ) ^ (w0 - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfn : (fun d : ZMod v ↦ coprimeColWeight a ![(x.1 : ZMod v), d] +
          (-1) ^ w0 * coprimeColWeight a ![-(x.1 : ZMod v), -d]) =
          fun _ ↦ 2 * stdDiff a (x.1 : ZMod v) := by
        ext d; simp [coprimeColWeight, hw1, stdDiff_neg]; ring
      rw [hfn, dft_const_apply]; split_ifs <;> ring
    have hmul_eq (S : ℂ) : smallScale w0 v *
        ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (v : ℂ) ^ w0) * (2 * (v : ℂ) * S)) =
        (v : ℂ) * S := by
      calc _ = (smallScale w0 v * ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (v : ℂ) ^ w0))) *
            (2 * (v : ℂ)) * S := by ring
        _ = (v : ℂ) * S := by rw [smallScale_mul_qFactor hw]; ring
    rw [hsum, hmul_eq]
    refine R.mul_mem (natCast_mem R v) (R.sum_mem fun x _ ↦ R.mul_mem ?_ (R.pow_mem (natCast_mem R _) _))
    split_ifs <;> [exact stdDiff_mem_subring hR _ _; exact R.zero_mem]

def smallColForm4 {N : ℕ} [NeZero N] (h4N : 4 ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 3 :=
  smallScale 3 4 • weightedEisensteinSeriesMF_gamma1 h4N (coprimeColWeight (1 : ZMod 4))
    (by decide) (coprimeColWeight_gamma1 (1 : ZMod 4))

def smallColForm3 {N : ℕ} [NeZero N] (h3N : 3 ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 5 :=
  smallScale 5 3 • weightedEisensteinSeriesMF_gamma1 h3N (coprimeColWeight (1 : ZMod 3))
    (by decide) (coprimeColWeight_gamma1 (1 : ZMod 3))

lemma smallColForm4_qExpansion_mem {N : ℕ} [NeZero N] (h4N : 4 ∣ N) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ 4 = 1 → ζ ∈ R) (n : ℕ) :
    (qExpansion 1 (smallColForm4 h4N)).coeff n ∈ R := smallColForm_qExpansion_mem h4N (Or.inl rfl) 1 hR n

lemma smallColForm3_qExpansion_mem {N : ℕ} [NeZero N] (h3N : 3 ∣ N) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ 3 = 1 → ζ ∈ R) (n : ℕ) :
    (qExpansion 1 (smallColForm3 h3N)).coeff n ∈ R := smallColForm_qExpansion_mem h3N (Or.inr rfl) 1 hR n

private lemma smallCol4_tsum_coeff (γ : SL(2, ℤ)) :
    smallScale 3 4 * ∑' d : ℤ, coprimeColWeight (1 : ZMod 4) ((![0, (d : ZMod 4)] : Fin 2 → ZMod 4) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4))) * (d : ℂ) ^ (-((3 : ℕ) : ℤ)) =
      if (-(γ 1 0 : ZMod 4)) = 1 then (1 : ℂ) else if (-(γ 1 0 : ZMod 4)) = 3 then -1 else 0 := by
  have hvec (d : ℤ) : coprimeColWeight (1 : ZMod 4) ((![0, (d : ZMod 4)] : Fin 2 → ZMod 4) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4))) =
      stdDiff (-(γ 1 0 : ZMod 4)) (d : ZMod 4) := by
    have h0 : ((![0, (d : ZMod 4)] : Fin 2 → ZMod 4) ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 4)) :
        Matrix (Fin 2) (Fin 2) (ZMod 4))) 0 = -(d : ZMod 4) * (γ 1 0 : ZMod 4) := by
      rw [show (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) =
        (((γ : SL(2, ZMod 4))⁻¹ : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) from by simp [map_inv],
        Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.vecMul, dotProduct]
    rw [coprimeColWeight, h0]; simp only [stdDiff]; congr 2 <;> ring
  simp_rw [hvec]
  have key (x : ZMod 4) : smallScale 3 4 * ∑' d : ℤ, stdDiff x (d : ZMod 4) * (d : ℂ) ^ (-((3 : ℕ) : ℤ)) =
      if x = 1 then (1 : ℂ) else if x = 3 then -1 else 0 := by
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      rcases (by have := x.val_lt; omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with
        h | h | h | h
      · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
      · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val x, h]; rfl)))
    rcases hx with rfl | rfl | rfl | rfl
    · simp_rw [stdDiff_zero_left, zero_mul, tsum_zero, mul_zero]; rfl
    · rw [ite_eq_left rfl, show -((3 : ℕ) : ℤ) = -(3 : ℤ) from rfl, smallScale3_4_tsum_stdDiff]
    · have h2 : ∀ d : ZMod 4, stdDiff (2 : ZMod 4) d = 0 := fun d ↦ by
        dsimp only [stdDiff]; rw [show (- (2 : ZMod 4)) = (2 : ZMod 4) from by decide, sub_self]
      simp_rw [h2, zero_mul, tsum_zero, mul_zero]; rfl
    · rw [ite_eq_right (by decide), ite_eq_left rfl, show (3 : ZMod 4) = -1 from by decide]
      simp_rw [show ∀ d : ZMod 4, stdDiff (-1 : ZMod 4) d = -stdDiff (1 : ZMod 4) d from
        fun d ↦ by simp [stdDiff], neg_mul, tsum_neg, mul_neg]
      rw [show -((3 : ℕ) : ℤ) = -(3 : ℤ) from rfl, smallScale3_4_tsum_stdDiff]
  exact key _

private lemma smallCol3_tsum_coeff (γ : SL(2, ℤ)) :
    smallScale 5 3 * ∑' d : ℤ, coprimeColWeight (1 : ZMod 3) ((![0, (d : ZMod 3)] : Fin 2 → ZMod 3) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3))) * (d : ℂ) ^ (-((5 : ℕ) : ℤ)) =
      if (-(γ 1 0 : ZMod 3)) = 1 then (-1 : ℂ) else if (-(γ 1 0 : ZMod 3)) = 2 then 1 else 0 := by
  have hvec (d : ℤ) : coprimeColWeight (1 : ZMod 3) ((![0, (d : ZMod 3)] : Fin 2 → ZMod 3) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3))) =
      stdDiff (-(γ 1 0 : ZMod 3)) (d : ZMod 3) := by
    have h0 : ((![0, (d : ZMod 3)] : Fin 2 → ZMod 3) ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 3)) :
        Matrix (Fin 2) (Fin 2) (ZMod 3))) 0 = -(d : ZMod 3) * (γ 1 0 : ZMod 3) := by
      rw [show (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
        (((γ : SL(2, ZMod 3))⁻¹ : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) from by simp [map_inv],
        Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.vecMul, dotProduct]
    rw [coprimeColWeight, h0]; simp only [stdDiff]; congr 2 <;> ring
  simp_rw [hvec]
  have key (x : ZMod 3) : smallScale 5 3 * ∑' d : ℤ, stdDiff x (d : ZMod 3) * (d : ℂ) ^ (-((5 : ℕ) : ℤ)) =
      if x = 1 then (-1 : ℂ) else if x = 2 then 1 else 0 := by
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
      rcases (by have := x.val_lt; omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
      · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
      · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl))
      · exact Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val x, h]; rfl))
    rcases hx with rfl | rfl | rfl
    · simp_rw [stdDiff_zero_left, zero_mul, tsum_zero, mul_zero]; rfl
    · rw [ite_eq_left rfl, show -((5 : ℕ) : ℤ) = -(5 : ℤ) from rfl, smallScale5_3_tsum_stdDiff]
    · rw [ite_eq_right (by decide), ite_eq_left rfl, show (2 : ZMod 3) = -1 from by decide]
      simp_rw [show ∀ d : ZMod 3, stdDiff (-1 : ZMod 3) d = -stdDiff (1 : ZMod 3) d from
        fun d ↦ by simp [stdDiff], neg_mul, tsum_neg, mul_neg]
      rw [show -((5 : ℕ) : ℤ) = -(5 : ℤ) from rfl, smallScale5_3_tsum_stdDiff]; norm_num
  exact key _

lemma smallColForm4_integralAtCusps {N : ℕ} [NeZero N] (h4N : 4 ∣ N) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ 4 = 1 → ζ ∈ R) :
    smallColForm4 h4N ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) 3 :=
  smallOddSymm_integralAtCusps h4N (Or.inl rfl) (coprimeColWeight_gamma1 1)
    (fun x ↦ stdDiff_neg 1 (x 0)) (fun R' hR' _ ↦ stdDiff_mem_subring hR' _ _)
    (fun R' _ γ ↦ by rw [smallCol4_tsum_coeff γ]; split_ifs <;>
      [exact R'.one_mem; exact R'.neg_mem R'.one_mem; exact R'.zero_mem]) hR

lemma smallColForm3_integralAtCusps {N : ℕ} [NeZero N] (h3N : 3 ∣ N) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ 3 = 1 → ζ ∈ R) :
    smallColForm3 h3N ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) 5 :=
  smallOddSymm_integralAtCusps h3N (Or.inr rfl) (coprimeColWeight_gamma1 1)
    (fun x ↦ stdDiff_neg 1 (x 0)) (fun R' hR' _ ↦ stdDiff_mem_subring hR' _ _)
    (fun R' _ γ ↦ by rw [smallCol3_tsum_coeff γ]; split_ifs <;>
      [exact R'.neg_mem R'.one_mem; exact R'.one_mem; exact R'.zero_mem]) hR

private lemma smallCol_slash_coeff_zero_eq {v N w0 : ℕ} [NeZero v] [NeZero N] (hvN : v ∣ N)
    (hw : w0 = 3 ∨ w0 = 5) (a : ZMod v) (A : SL(2, ℤ)) :
    let F := smallScale w0 v • weightedEisensteinSeriesMF_gamma1 hvN (coprimeColWeight a)
      (by rcases hw with rfl | rfl <;> decide : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeColWeight_gamma1 a)
    (qExpansion N (slashToGamma F A)).coeff 0 =
      smallScale w0 v * ∑' d : ℤ, coprimeColWeight a ((![0, (d : ZMod v)] : Fin 2 → ZMod v) ᵥ*
        (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) *
        (d : ℂ) ^ (-(w0 : ℤ)) := by
  intro F
  have hk3 : (3 : ℤ) ≤ (w0 : ℤ) := by rcases hw with rfl | rfl <;> decide
  have hk3N : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  let Fv := smallScale w0 v • weightedEisensteinSeriesMF_gamma1 (dvd_refl v) (coprimeColWeight a)
    hk3 (coprimeColWeight_gamma1 a)
  have hper (M : ℕ) [NeZero M] :
      (M : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa only [map_one, inv_one, one_smul] using
      natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (le_refl (_root_.CongruenceSubgroup.Gamma M : Subgroup (GL (Fin 2) ℝ))) 1
  have hN_per := hper N; have hv_per := hper v
  have hcoe_F : (slashToGamma F A : ℍ → ℂ) = (slashToGamma Fv A : ℍ → ℂ) := by
    rw [coe_slashToGamma, coe_slashToGamma]
    change (⇑(smallScale w0 v • weightedEisensteinSeriesMF_gamma1 hvN (coprimeColWeight a) hk3
        (coprimeColWeight_gamma1 a)) ∣[(w0 : ℤ)] mapGL ℝ A) =
      (⇑(smallScale w0 v • weightedEisensteinSeriesMF_gamma1 (dvd_refl v) (coprimeColWeight a) hk3
        (coprimeColWeight_gamma1 a)) ∣[(w0 : ℤ)] mapGL ℝ A)
    rw [FunLike.coe_smul, FunLike.coe_smul,
      coe_weightedEisensteinSeriesMF_gamma1, coe_weightedEisensteinSeriesMF_gamma1]
  rw [qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma F A) (slashToGamma Fv A)
    (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr (NeZero.pos v)) hN_per hv_per hcoe_F]
  let W' : (Fin 2 → ZMod v) → ℂ := fun x ↦
    coprimeColWeight a (x ᵥ* (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)))
  let g0 := weightedEisensteinSeriesMF_gamma1 (dvd_refl v) (coprimeColWeight a) hk3 (coprimeColWeight_gamma1 a)
  have hf_raw : ⇑(slashToGamma g0 A) = weightedEisensteinSeries W' w0 := by
    change ((g0 : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) = _
    rw [show (g0 : ℍ → ℂ) = weightedEisensteinSeries (coprimeColWeight a) w0 from rfl,
      show (weightedEisensteinSeries (coprimeColWeight a) (w0 : ℤ) ∣[(w0 : ℤ)] mapGL ℝ A) =
        (weightedEisensteinSeries (coprimeColWeight a) (w0 : ℤ) ∣[(w0 : ℤ)] A) from
        (_root_.ModularForm.SL_slash _ A).symm, weightedEisensteinSeries_slash_apply]
  have hcoe_f : ⇑(slashToGamma Fv A) = smallScale w0 v • ⇑(slashToGamma g0 A) := by
    have hσ : UpperHalfPlane.σ (mapGL ℝ A) (smallScale w0 v) = smallScale w0 v := by simp [UpperHalfPlane.σ]
    ext τ
    rw [coe_slashToGamma, Pi.smul_apply, smul_eq_mul, coe_slashToGamma]
    change ((smallScale w0 v • (g0 : ℍ → ℂ)) ∣[(w0 : ℤ)] mapGL ℝ A) τ = _
    simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ, mul_assoc]
  rw [hcoe_f, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos v)) hv_per,
    PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' hv_per hk3N hf_raw 0, ite_eq_left rfl]

lemma smallColForm4_slash_coeff_zero {N : ℕ} [NeZero N] (h4N : 4 ∣ N)
    (A : SL(2, ℤ)) (hodd : ¬ (2 : ℤ) ∣ A 1 0) :
    (qExpansion N (slashToGamma (smallColForm4 h4N) A)).coeff 0 = 1 ∨
    (qExpansion N (slashToGamma (smallColForm4 h4N) A)).coeff 0 = -1 := by
  dsimp only [smallColForm4]
  simp_rw [smallCol_slash_coeff_zero_eq h4N (Or.inl rfl) 1 A, smallCol4_tsum_coeff A]
  have hmod : (A 1 0 : ZMod 4) = ((A 1 0 % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod _ 4).symm
  have h2 : A 1 0 % 4 = 1 ∨ A 1 0 % 4 = 3 := by omega
  rcases h2 with h | h
  · have hc : -(A 1 0 : ZMod 4) = 3 := by rw [hmod, h]; decide
    exact Or.inr (by rw [hc, ite_eq_right (by decide), ite_eq_left rfl])
  · have hc : -(A 1 0 : ZMod 4) = 1 := by rw [hmod, h]; decide
    exact Or.inl (by rw [hc, ite_eq_left rfl])

lemma smallColForm3_slash_coeff_zero {N : ℕ} [NeZero N] (h3N : 3 ∣ N)
    (A : SL(2, ℤ)) (hndvd : ¬ (3 : ℤ) ∣ A 1 0) :
    (qExpansion N (slashToGamma (smallColForm3 h3N) A)).coeff 0 = 1 ∨
    (qExpansion N (slashToGamma (smallColForm3 h3N) A)).coeff 0 = -1 := by
  dsimp only [smallColForm3]
  simp_rw [smallCol_slash_coeff_zero_eq h3N (Or.inr rfl) 1 A, smallCol3_tsum_coeff A]
  have hmod : (A 1 0 : ZMod 3) = ((A 1 0 % 3 : ℤ) : ZMod 3) := (ZMod.intCast_mod _ 3).symm
  have h3 : A 1 0 % 3 = 1 ∨ A 1 0 % 3 = 2 := by omega
  rcases h3 with h | h
  · have hc : -(A 1 0 : ZMod 3) = 2 := by rw [hmod, h]; decide
    exact Or.inl (by rw [hc, ite_eq_right (by decide), ite_eq_left rfl])
  · have hc : -(A 1 0 : ZMod 3) = 1 := by rw [hmod, h]; decide
    exact Or.inr (by rw [hc, ite_eq_left rfl])

end SmallCoprimeCusps

end Lib.HilbertModularForms.Silliman.DegreeOne
