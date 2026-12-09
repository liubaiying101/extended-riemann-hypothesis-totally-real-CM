module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeBase
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.LSeries.ZMod

/-!
# Odd-Symmetric Weighted Forms at Odd Primes `q ≥ 5` (`g = 1`)

For any prime `q ≥ 5` dividing `N`, `w0 ∈ {3, 5}` (`w0 = 5 → ¬ 3 ∣ q`), and residue `a : ZMod q`,
constructs both the row-0 (`∞`-cusp) and col-0 (non-`q`-divisible cusps) odd-weight modular
forms `coprimeRowForm` and `coprimeColForm` on `Γ₁(N)` with all-cusp integrality over `ℤ[ζ_q]`
and integer Bernoulli constant terms.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CoprimeOddSymm

def stdDiff {q : ℕ} [NeZero q] (b d : ZMod q) : ℂ :=
  ZMod.stdAddChar (b * d) - ZMod.stdAddChar (-b * d)

lemma stdDiff_neg {q : ℕ} [NeZero q] (b d : ZMod q) : stdDiff b (-d) = -stdDiff b d := by
  simp [stdDiff, mul_neg, neg_mul]

lemma stdDiff_zero_left {q : ℕ} [NeZero q] (d : ZMod q) : stdDiff (0 : ZMod q) d = 0 := by
  simp [stdDiff]

lemma stdDiff_zero_right {q : ℕ} [NeZero q] (b : ZMod q) : stdDiff b (0 : ZMod q) = 0 := by
  simp [stdDiff]

lemma stdDiff_mem_subring {q : ℕ} [NeZero q] {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) (b d : ZMod q) : stdDiff b d ∈ R := by
  have h1 (x : ZMod q) : ZMod.stdAddChar x ∈ R := by
    refine hR _ ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  exact R.sub_mem (h1 _) (h1 _)

lemma dft_stdDiff {q : ℕ} [NeZero q] (b k : ZMod q) :
    ZMod.dft (stdDiff b) k =
      (q : ℂ) * ((if k = b then 1 else 0) - (if k = -b then 1 else 0)) := by
  have hterm (u j : ZMod q) :
      ZMod.dft (fun d : ZMod q ↦ ZMod.stdAddChar (u * d)) j =
        if j = u then (q : ℂ) else 0 := by
    rw [ZMod.dft_apply]
    have hmul : ∀ d : ZMod q, ZMod.stdAddChar (-j * d) • ZMod.stdAddChar (u * d) =
        ZMod.stdAddChar ((u - j) * d) := fun d ↦ by
      rw [smul_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    have hsum : (∑ d : ZMod q, ZMod.stdAddChar (-(d * j)) • ZMod.stdAddChar (u * d)) =
        ∑ d : ZMod q, ZMod.stdAddChar ((u - j) * d) :=
      Finset.sum_congr rfl fun d _ ↦ by rw [show -(d * j) = -j * d from by ring]; exact hmul d
    rw [hsum]
    split_ifs with h
    · simp [h, ZMod.card]
    · let ψ : AddChar (ZMod q) ℂ :=
        { toFun := fun d ↦ ZMod.stdAddChar ((u - j) * d)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun x y ↦ by rw [mul_add, AddChar.map_add_eq_mul] }
      have hne : ψ ≠ 1 := fun h1 ↦ by
        have hval : ZMod.stdAddChar (u - j) = ZMod.stdAddChar (0 : ZMod q) := by
          simpa [ψ] using congrFun (congrArg DFunLike.coe h1) (1 : ZMod q)
        exact h (sub_eq_zero.mp (ZMod.injective_stdAddChar hval)).symm
      simpa [ψ] using AddChar.sum_eq_zero_of_ne_one hne
  have hsub : ZMod.dft (stdDiff b) k =
      ZMod.dft (fun d : ZMod q ↦ ZMod.stdAddChar (b * d)) k -
        ZMod.dft (fun d : ZMod q ↦ ZMod.stdAddChar (-b * d)) k := by
    rw [ZMod.dft_apply, ZMod.dft_apply, ZMod.dft_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact smul_sub _ _ _
  rw [hsub, hterm b k, hterm (-b) k]
  split_ifs <;> ring

def coprimeScale (w0 q : ℕ) : ℂ :=
  (((w0 - 1).factorial : ℂ) * (w0 : ℂ) * (q : ℂ) ^ w0) / (2 * (-2 * π * Complex.I) ^ w0)

lemma coprimeScale_mul_qFactor {w0 q : ℕ} [NeZero q] (_hw : w0 = 3 ∨ w0 = 5) :
    coprimeScale w0 q * ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0)) =
      (w0 : ℂ) / 2 := by
  have hfac : ((w0 - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpow : (-2 * π * Complex.I : ℂ) ^ w0 ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  dsimp only [coprimeScale]
  field_simp

lemma coprimeScale_mul_tsum_stdDiff {q : ℕ} [NeZero q] (hq_odd : Odd q) {w0 : ℕ}
    (hw : w0 = 3 ∨ w0 = 5) (hw5 : w0 = 5 → ¬ 3 ∣ q) (u : ZMod q) :
    coprimeScale w0 q * ∑' d : ℤ, stdDiff u (d : ZMod q) * (d : ℂ) ^ (-(w0 : ℤ)) =
      if u = 0 then (0 : ℂ) else (bernoulliIntConst w0 q u.val : ℂ) := by
  split_ifs with hu0
  · simp [hu0, stdDiff_zero_left]
  have hw2 : 2 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  have hw_odd : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
  have hhas := (ZMod.hasSum_mul_zpow_neg_bernoulli (stdDiff u) hw2).tsum_eq
  rw [hhas]
  have hsum : ∑ j : ZMod q, ZMod.dft (stdDiff u) j *
        (((Polynomial.bernoulli w0).eval ((j.val : ℚ) / q) : ℚ) : ℂ) =
      2 * (q : ℂ) * (((Polynomial.bernoulli w0).eval ((u.val : ℚ) / q) : ℚ) : ℂ) := by
    have hneg_val : (-u).val = q - u.val := by rw [ZMod.neg_val u]; simp [hu0]
    have hB_sym : (Polynomial.bernoulli w0).eval (((-u).val : ℚ) / q) =
        -(Polynomial.bernoulli w0).eval ((u.val : ℚ) / q) := by
      have hsub : ((((-u).val : ℚ)) / q) = 1 - ((u.val : ℚ) / q) := by
        rw [hneg_val, Nat.cast_sub u.val_lt.le]
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        field_simp
      rw [hsub]
      rcases hw with rfl | rfl
      · rw [eval_bernoulli_three, eval_bernoulli_three]; ring
      · rw [eval_bernoulli_five, eval_bernoulli_five]; ring
    have hune : u ≠ -u := fun h ↦ by
      have h2 : (2 * u : ZMod q) = 0 := by
        rw [two_mul]; conv_lhs => rhs; rw [h]
        exact add_neg_cancel u
      have hdvd : q ∣ 2 * u.val := (ZMod.natCast_eq_zero_iff (2 * u.val) q).mp (by
        simpa [ZMod.natCast_zmod_val] using h2)
      have hq_dvd_u : q ∣ u.val := hq_odd.coprime_two_right.dvd_of_dvd_mul_left hdvd
      have hpos_u : 0 < u.val := ZMod.val_pos.mpr hu0
      exact absurd (Nat.le_of_dvd hpos_u hq_dvd_u) u.val_lt.not_ge
    simp_rw [dft_stdDiff u, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∀ v : ZMod q, ∑ j : ZMod q, (q : ℂ) * (if j = v then (1 : ℂ) else 0) *
        (((Polynomial.bernoulli w0).eval ((j.val : ℚ) / q) : ℚ) : ℂ) =
        (q : ℂ) * (((Polynomial.bernoulli w0).eval ((v.val : ℚ) / q) : ℚ) : ℂ) := fun v ↦ by
      rw [Finset.sum_eq_single v (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ v) h)]
      simp
    rw [h1 u, h1 (-u), hB_sym]; push_cast; ring
  rw [hsum]
  have hB_int : (q : ℂ) ^ w0 * (((Polynomial.bernoulli w0).eval ((u.val : ℚ) / q) : ℚ) : ℂ) =
      (bernoulliIntConst w0 q u.val : ℂ) := by
    have hq_rat : ((q : ℚ) ^ w0) * (Polynomial.bernoulli w0).eval ((u.val : ℚ) / q) =
        (bernoulliIntConst w0 q u.val : ℚ) := by
      rcases hw with rfl | rfl
      · simpa [bernoulliIntConst] using q3_bernoulli_eval_int q (NeZero.pos q) hq_odd u.val
      · simpa [bernoulliIntConst] using q5_bernoulli_eval_int q (NeZero.pos q) hq_odd (hw5 rfl) u.val
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast] using
      congrArg (Rat.cast : ℚ → ℂ) hq_rat
  have hfac_eq : (w0.factorial : ℂ) = (w0 : ℂ) * ((w0 - 1).factorial : ℂ) := by
    rcases hw with rfl | rfl <;> norm_num [Nat.factorial]
  have h2pi_eq : (-2 * π * Complex.I : ℂ) ^ w0 = -(2 * π * Complex.I) ^ w0 := by
    have : (-2 * π * Complex.I : ℂ) ^ w0 = (-1 : ℂ) ^ w0 * (2 * π * Complex.I) ^ w0 := by
      rw [← mul_pow]; congr 1; ring
    rw [this, hw_odd, neg_one_mul]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2pi0 : (2 * π * Complex.I : ℂ) ^ w0 ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hw0_ne : (w0 : ℂ) ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  have hfac0 : ((w0 - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc coprimeScale w0 q * (-(2 * π * Complex.I) ^ w0 / (w0.factorial * q) *
          (2 * q * (((Polynomial.bernoulli w0).eval ((u.val : ℚ) / q) : ℚ) : ℂ)))
      = (q : ℂ) ^ w0 * (((Polynomial.bernoulli w0).eval ((u.val : ℚ) / q) : ℚ) : ℂ) := by
          dsimp only [coprimeScale]; rw [h2pi_eq, hfac_eq]; field_simp
    _ = (bernoulliIntConst w0 q u.val : ℂ) := hB_int

lemma oddSymm_integralAtCusps {q N w0 : ℕ} [NeZero q] [NeZero N] (hqN : q ∣ N)
    (_hq_odd : Odd q) (hw : w0 = 3 ∨ w0 = 5) (_hw5 : w0 = 5 → ¬ 3 ∣ q)
    {W : (Fin 2 → ZMod q) → ℂ}
    (hW_odd : ∀ x, W (-x) = -W x)
    (hW_mem : ∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) → ∀ x, W x ∈ R)
    (hW_const : ∀ (R : Subring ℂ), (∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) → ∀ (γ : SL(2, ℤ)),
      coprimeScale w0 q *
        ∑' d : ℤ, W ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
          (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) *
          (d : ℂ) ^ (-(w0 : ℤ)) ∈ R)
    {f : ModularForm ((Gamma1 q).map (mapGL ℝ)) (w0 : ℤ)}
    (hf : ⇑f = weightedEisensteinSeries W (w0 : ℤ))
    {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) :
    ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hqN) (coprimeScale w0 q • f) ∈
      integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) := by
  rw [restrict_mem_integralAtCusps_iff (Gamma1_map_le_Gamma1_map_of_dvd hqN),
    mem_integralAtCusps_iff_qExpansion_coeff_mem (N := q) (Subgroup.map_mono (Gamma_le_Gamma1 q))]
  intro γ n
  let W' : (Fin 2 → ZMod q) → ℂ := fun a ↦
    W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)))
  have htr : translate (coprimeScale w0 q • f) (mapGL ℝ γ) =
      coprimeScale w0 q • translate f (mapGL ℝ γ) := by
    have h := (translateₗ (k := (w0 : ℤ)) (mapGL ℝ γ) (by simp)).map_smul (coprimeScale w0 q) f
    rwa [translateₗ_apply, translateₗ_apply] at h
  have hfγ : ⇑(translate f (mapGL ℝ γ)) = weightedEisensteinSeries W' w0 := by
    rw [coe_translate, hf]
    exact (ModularForm.SL_slash _ γ).symm.trans (weightedEisensteinSeries_slash_apply W w0 γ)
  have hqγ := natCast_mem_strictPeriods_conjAct_of_Gamma_le (Subgroup.map_mono (Gamma_le_Gamma1 q)) γ
  have hk3 : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  rw [htr, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos q)) hqγ,
    PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' hqγ hk3 hfγ n]
  split_ifs with hn
  · exact hW_const R hR γ
  · have hfold (x : ℕ × ℕ) (d : ZMod q) :
        W' ![(x.1 : ZMod q), d] + (-1 : ℂ) ^ w0 * W' ![-(x.1 : ZMod q), -d] =
          2 * W' ![(x.1 : ZMod q), d] := by
      have hw1 : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
      have hneg : ![- (x.1 : ZMod q), -d] = - ![(x.1 : ZMod q), d] := by ext i; fin_cases i <;> rfl
      have hW'neg : W' ![- (x.1 : ZMod q), -d] = -W' ![(x.1 : ZMod q), d] := by
        dsimp only [W']; rw [hneg, Matrix.neg_vecMul]; exact hW_odd _
      rw [hw1, hW'neg]; ring
    have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal,
          ZMod.dft (fun d ↦ W' ![(x.1 : ZMod q), d] + (-1) ^ w0 * W' ![-(x.1 : ZMod q), -d])
            (-(x.2 : ZMod q)) * (x.2 : ℂ) ^ (w0 - 1) =
        2 * ∑ x ∈ n.divisorsAntidiagonal,
          ZMod.dft (fun d ↦ W' ![(x.1 : ZMod q), d]) (-(x.2 : ZMod q)) * (x.2 : ℂ) ^ (w0 - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hdft2 : ZMod.dft (fun d ↦ W' ![(x.1 : ZMod q), d] + (-1) ^ w0 * W' ![-(x.1 : ZMod q), -d])
            (-(x.2 : ZMod q)) =
          2 * ZMod.dft (fun d ↦ W' ![(x.1 : ZMod q), d]) (-(x.2 : ZMod q)) := by
        simp_rw [hfold x, ZMod.dft_apply, smul_eq_mul, mul_left_comm _ (2 : ℂ), ← Finset.mul_sum]
      rw [hdft2]; ring
    have hmul_eq (S : ℂ) : coprimeScale w0 q *
        ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0) * (2 * S)) =
        (w0 : ℂ) * S := by
      calc coprimeScale w0 q *
            ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0) * (2 * S))
          = (coprimeScale w0 q *
              ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0))) * 2 * S := by ring
        _ = ((w0 : ℂ) / 2) * 2 * S := by rw [coprimeScale_mul_qFactor hw]
        _ = (w0 : ℂ) * S := by ring
    rw [hsum_eq, hmul_eq]
    refine R.mul_mem (natCast_mem R w0) (R.sum_mem fun x _ ↦ R.mul_mem
      (ZMod.dft_apply_mem hR (fun d ↦ hW_mem R hR _) _) (R.pow_mem (natCast_mem R _) _))

def coprimeRowWeight {q : ℕ} [NeZero q] (a : ZMod q) (x : Fin 2 → ZMod q) : ℂ :=
  if x 0 = 0 then stdDiff a (x 1) else 0

lemma coprimeRowWeight_gamma1 {q : ℕ} [NeZero q] (a : ZMod q) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 q)
    (x : Fin 2 → ZMod q) :
    coprimeRowWeight a (x ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) :
      Matrix (Fin 2) (Fin 2) (ZMod q))) = coprimeRowWeight a x := by
  simp only [coprimeRowWeight, gamma1_vecMul_zero_inv γ hγ x]
  split_ifs with hx0
  · rw [gamma1_vecMul_one_inv_of_zero γ hγ hx0]
  · rfl

def coprimeRowForm (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N) (w0 : ℕ)
    (hw : w0 = 3 ∨ w0 = 5) (a : ZMod q) : ModularForm ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) :=
  let hk3 : 3 ≤ (w0 : ℤ) := by rcases hw with rfl | rfl <;> decide
  coprimeScale w0 q • weightedEisensteinSeriesMF_gamma1 hqN (coprimeRowWeight a) hk3
    (coprimeRowWeight_gamma1 a)

lemma coprimeRowForm_qExpansion_int (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N)
    (hq_odd : Odd q) {w0 : ℕ} (hw : w0 = 3 ∨ w0 = 5) (hw5 : w0 = 5 → ¬ 3 ∣ q) (a : ZMod q) :
    (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 (coprimeRowForm q N hqN w0 hw a)).coeff n = z) ∧
    ((qExpansion 1 (coprimeRowForm q N hqN w0 hw a)).coeff 0 =
      if a = 0 then (0 : ℂ) else (bernoulliIntConst w0 q a.val : ℂ)) := by
  let f := coprimeRowForm q N hqN w0 hw a
  have hq_exp : qExpansion q f = PowerSeries.expand q (NeZero.ne q) (qExpansion 1 f) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos q)
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma1_map N))
  have hk3 : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  have hf_val : ⇑(weightedEisensteinSeriesMF_gamma1 hqN (coprimeRowWeight a)
      (by exact_mod_cast hk3 : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeRowWeight_gamma1 a)) =
      weightedEisensteinSeries (coprimeRowWeight a) w0 := rfl
  have hqN_per : (q : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    simpa using AddSubgroup.nsmul_mem ((Gamma1 N).map (mapGL ℝ)).strictPeriods
      (one_mem_strictPeriods_Gamma1_map N) q
  have h0 : (qExpansion 1 f).coeff 0 =
      if a = 0 then (0 : ℂ) else (bernoulliIntConst w0 q a.val : ℂ) := by
    have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff 0) hq_exp
    rw [PowerSeries.coeff_expand] at hc
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div] at hc
    rw [← hc]
    dsimp only [f, coprimeRowForm]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos q)) hqN_per,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hqN_per hk3 hf_val 0]
    simp only [↓reduceIte, coprimeRowWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact coprimeScale_mul_tsum_stdDiff hq_odd hw hw5 a
  refine ⟨fun n ↦ ?_, h0⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [h0]; split_ifs <;> [exact ⟨0, Int.cast_zero.symm⟩; exact ⟨_, rfl⟩]
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff (q * n)) hq_exp
    rw [PowerSeries.coeff_expand_mul] at hc
    rw [← hc]
    dsimp only [f, coprimeRowForm]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos q)) hqN_per,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hqN_per hk3 hf_val (q * n)]
    simp only [mul_ne_zero (NeZero.ne q) hn, ↓reduceIte]
    have hw1 : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
    have hsum : ∑ x ∈ (q * n).divisorsAntidiagonal,
          ZMod.dft (fun d ↦ coprimeRowWeight a ![(x.1 : ZMod q), d] +
            (-1) ^ w0 * coprimeRowWeight a ![-(x.1 : ZMod q), -d]) (-(x.2 : ZMod q)) *
            (x.2 : ℂ) ^ (w0 - 1) =
        2 * (q : ℂ) * ∑ x ∈ (q * n).divisorsAntidiagonal,
          ((if (x.1 : ZMod q) = 0 then
              (if (-(x.2 : ZMod q)) = a then (1 : ℤ) else 0) -
              (if (-(x.2 : ZMod q)) = -a then (1 : ℤ) else 0)
            else 0 : ℤ) : ℂ) * (x.2 : ℂ) ^ (w0 - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : (x.1 : ZMod q) = 0
      · have _hneg0 : -(x.1 : ZMod q) = 0 := by rw [hx0, neg_zero]
        have hfn : (fun d : ZMod q ↦ coprimeRowWeight a ![(x.1 : ZMod q), d] +
            (-1) ^ w0 * coprimeRowWeight a ![-(x.1 : ZMod q), -d]) =
            (2 : ℂ) • stdDiff a := by
          ext d; simp [coprimeRowWeight, hx0, hw1, stdDiff_neg]; ring
        have hd2 : ZMod.dft ((2 : ℂ) • stdDiff a) = (2 : ℂ) • ZMod.dft (stdDiff a) :=
          ZMod.dft.map_smul (2 : ℂ) (stdDiff a)
        rw [hfn, hd2, Pi.smul_apply, smul_eq_mul, dft_stdDiff]
        simp only [hx0, ite_true, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
        ring
      · have hneg0 : -(x.1 : ZMod q) ≠ 0 := by rwa [ne_eq, neg_eq_zero]
        have hfn : (fun d : ZMod q ↦ coprimeRowWeight a ![(x.1 : ZMod q), d] +
            (-1) ^ w0 * coprimeRowWeight a ![-(x.1 : ZMod q), -d]) = 0 := by
          ext d; simp [coprimeRowWeight, hx0, hneg0]
        simp [hfn, hx0]
    have hmul_eq (S : ℂ) : coprimeScale w0 q *
        ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0) * (2 * (q : ℂ) * S)) =
        ((w0 * q : ℕ) : ℂ) * S := by
      calc coprimeScale w0 q *
            ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0) * (2 * (q : ℂ) * S))
          = (coprimeScale w0 q *
              ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0))) *
              (2 * (q : ℂ)) * S := by ring
        _ = ((w0 : ℂ) / 2) * (2 * (q : ℂ)) * S := by rw [coprimeScale_mul_qFactor hw]
        _ = ((w0 * q : ℕ) : ℂ) * S := by push_cast; ring
    rw [hsum, hmul_eq]
    refine ⟨(w0 * q : ℤ) * ∑ x ∈ (q * n).divisorsAntidiagonal,
      (if (x.1 : ZMod q) = 0 then
        (if (-(x.2 : ZMod q)) = a then (1 : ℤ) else 0) -
        (if (-(x.2 : ZMod q)) = -a then (1 : ℤ) else 0) else 0) * (x.2 : ℤ) ^ (w0 - 1), ?_⟩
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
      Finset.mul_sum]

end CoprimeOddSymm

end Lib.HilbertModularForms.Silliman.DegreeOne
