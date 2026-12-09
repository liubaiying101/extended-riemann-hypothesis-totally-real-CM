module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeSmall
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Level-`8` Coprime-Cusp Base Form (`v = 8`, `g = 1`)

Constructs `smallColForm8` (weight `3`, level `8 ∣ N`) whose constant term at any cusp `γ` is
`0` (when `4 ∣ γ₁₀`), `±8` (when `2 ∣∣ γ₁₀`), or `±1` (when `Odd γ₁₀`), and which is integral at
all cusps over `ℤ[i]` (`∀ ζ, ζ ^ 8 = 1 → ζ ∈ R`).
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section LevelEightCol

def zmod8TwoI : ℂ := ZMod.stdAddChar (2 : ZMod 8) - ZMod.stdAddChar (-2 : ZMod 8)

private lemma zmod8TwoI_eq : zmod8TwoI = 2 * Complex.I := by
  have h2 : ZMod.stdAddChar (2 : ZMod 8) = Complex.I := by
    rw [show (2 : ZMod 8) = ((2 : ℤ) : ZMod 8) from rfl, ZMod.stdAddChar_coe,
      show (2 * π * Complex.I * ((2 : ℤ) : ℂ) / (8 : ℕ) : ℂ) = ↑π / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hn2 : ZMod.stdAddChar (-2 : ZMod 8) = -Complex.I := by
    rw [AddChar.map_neg_eq_inv, h2, inv_I]
  dsimp only [zmod8TwoI]; rw [h2, hn2]; ring

private lemma zmod8TwoI_mem {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ 8 = 1 → ζ ∈ R) :
    zmod8TwoI ∈ R := by
  have hmem (x : ZMod 8) : ZMod.stdAddChar x ∈ R := by
    refine hR _ ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  exact R.sub_mem (hmem _) (hmem _)

def smallColWeight8 (x : Fin 2 → ZMod 8) : ℂ :=
  if x 0 = (2 : ZMod 8) then zmod8TwoI else if x 0 = (6 : ZMod 8) then -zmod8TwoI else 0

private lemma smallColWeight8_pair (a b : ZMod 8) :
    smallColWeight8 ![a, b] = if a = 2 then zmod8TwoI else if a = 6 then -zmod8TwoI else 0 := rfl

lemma smallColWeight8_gamma1 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 8) (x : Fin 2 → ZMod 8) :
    smallColWeight8 (x ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8))) =
      smallColWeight8 x := by
  dsimp only [smallColWeight8]; rw [gamma1_vecMul_zero_inv γ hγ x]

lemma smallColWeight8_neg (x : Fin 2 → ZMod 8) : smallColWeight8 (-x) = -smallColWeight8 x := by
  have hx0 : (-x) 0 = -x 0 := rfl
  have key (y : ZMod 8) :
      (if -y = (2 : ZMod 8) then zmod8TwoI else if -y = (6 : ZMod 8) then -zmod8TwoI else 0) =
      -(if y = (2 : ZMod 8) then zmod8TwoI else if y = (6 : ZMod 8) then -zmod8TwoI else 0) := by
    have hy : y = 2 ∨ y = 6 ∨ (y ≠ 2 ∧ y ≠ 6) := by
      rcases eq_or_ne y 2 with rfl | h2; exact Or.inl rfl
      rcases eq_or_ne y 6 with rfl | h6; exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr ⟨h2, h6⟩)
    rcases hy with rfl | rfl | ⟨h2, h6⟩
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left rfl]
    · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left rfl]; ring
    · have h2' : -y ≠ 2 := fun h ↦ h6 (by rw [show y = -(-y) from (neg_neg y).symm, h]; decide)
      have h6' : -y ≠ 6 := fun h ↦ h2 (by rw [show y = -(-y) from (neg_neg y).symm, h]; decide)
      rw [ite_eq_right h2', ite_eq_right h6', ite_eq_right h2, ite_eq_right h6, neg_zero]
  exact (show smallColWeight8 (-x) = _ from by dsimp only [smallColWeight8]; rw [hx0]).trans (key (x 0))

def smallColForm8 {N : ℕ} [NeZero N] (h8N : 8 ∣ N) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 3 :=
  smallScale 3 8 • weightedEisensteinSeriesMF_gamma1 h8N smallColWeight8 (by decide)
    smallColWeight8_gamma1

lemma smallColForm8_qExpansion_mem {N : ℕ} [NeZero N] (h8N : 8 ∣ N) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ 8 = 1 → ζ ∈ R) (n : ℕ) :
    (qExpansion 1 (smallColForm8 h8N)).coeff n ∈ R := by
  let g0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) 3 :=
    weightedEisensteinSeriesMF_gamma1 h8N smallColWeight8 (by decide) smallColWeight8_gamma1
  let f := smallScale 3 8 • g0
  have hq_exp : qExpansion ((8 : ℕ) : ℝ) f = PowerSeries.expand 8 (NeZero.ne 8) (qExpansion 1 f) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos 8)
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma1_map N))
  have hf_val : ⇑g0 = weightedEisensteinSeries smallColWeight8 3 := rfl
  have h8_per : ((8 : ℕ) : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    simpa using AddSubgroup.nsmul_mem ((Gamma1 N).map (mapGL ℝ)).strictPeriods
      (one_mem_strictPeriods_Gamma1_map N) 8
  rcases eq_or_ne n 0 with rfl | hn
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff 0) hq_exp
    rw [PowerSeries.coeff_expand, ite_eq_left (dvd_zero 8), Nat.zero_div] at hc
    change (qExpansion 1 f).coeff 0 ∈ R
    rw [← hc, show ⇑f = smallScale 3 8 • ⇑g0 from FunLike.coe_smul _ _,
      ModularForm.qExpansion_smul (by norm_num) h8_per, PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ h8_per (by decide) hf_val 0, ite_eq_left rfl]
    have h0 (d : ℤ) : smallColWeight8 ![0, (d : ZMod 8)] = 0 := by
      rw [smallColWeight8_pair]; exact (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
    simp_rw [h0, zero_mul, tsum_zero, mul_zero]; exact R.zero_mem
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff (8 * n)) hq_exp
    rw [PowerSeries.coeff_expand_mul] at hc
    change (qExpansion 1 f).coeff n ∈ R
    rw [← hc, show ⇑f = smallScale 3 8 • ⇑g0 from FunLike.coe_smul _ _,
      ModularForm.qExpansion_smul (by norm_num) h8_per, PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ h8_per (by decide) hf_val (8 * n),
      ite_eq_right (mul_ne_zero (by decide) hn)]
    have hsum : ∑ x ∈ (8 * n).divisorsAntidiagonal,
          ZMod.dft (fun d ↦ smallColWeight8 ![(x.1 : ZMod 8), d] +
            (-1) ^ 3 * smallColWeight8 ![-(x.1 : ZMod 8), -d]) (-(x.2 : ZMod 8)) *
            (x.2 : ℂ) ^ (3 - 1) =
        2 * (8 : ℂ) * ∑ x ∈ (8 * n).divisorsAntidiagonal,
          (if (-(x.2 : ZMod 8)) = 0 then smallColWeight8 ![(x.1 : ZMod 8), 0] else 0) *
            (x.2 : ℂ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfn : (fun d : ZMod 8 ↦ smallColWeight8 ![(x.1 : ZMod 8), d] +
          (-1) ^ 3 * smallColWeight8 ![-(x.1 : ZMod 8), -d]) =
          fun _ ↦ 2 * smallColWeight8 ![(x.1 : ZMod 8), 0] := by
        ext d
        have hneg : ![-(x.1 : ZMod 8), -d] = - ![(x.1 : ZMod 8), d] := by
          ext i; fin_cases i <;> rfl
        rw [hneg, smallColWeight8_neg]
        have heq : smallColWeight8 ![(x.1 : ZMod 8), d] = smallColWeight8 ![(x.1 : ZMod 8), 0] := by
          dsimp only [smallColWeight8]; rfl
        rw [heq]; ring
      rw [hfn, dft_const_apply]; split_ifs <;> ring
    have hmul_eq (S : ℂ) : smallScale 3 8 *
        ((-2 * π * Complex.I) ^ 3 / (((3 - 1).factorial : ℂ) * ((8 : ℕ) : ℂ) ^ 3) *
          (2 * ((8 : ℕ) : ℂ) * S)) = ((8 : ℕ) : ℂ) * S := by
      calc _ = (smallScale 3 8 * ((-2 * π * Complex.I) ^ 3 /
            (((3 - 1).factorial : ℂ) * ((8 : ℕ) : ℂ) ^ 3))) * (2 * ((8 : ℕ) : ℂ)) * S := by ring
        _ = (1 / 2 : ℂ) * (2 * ((8 : ℕ) : ℂ)) * S := by
          rw [smallScale_mul_qFactor (w0 := 3) (v := 8) (Or.inl rfl)]
        _ = ((8 : ℕ) : ℂ) * S := by ring
    rw [hsum, show (2 : ℂ) * (8 : ℂ) * ∑ x ∈ (8 * n).divisorsAntidiagonal,
        (if -(x.2 : ZMod 8) = 0 then smallColWeight8 ![(x.1 : ZMod 8), 0] else 0) * (x.2 : ℂ) ^ 2 =
        2 * ((8 : ℕ) : ℂ) * ∑ x ∈ (8 * n).divisorsAntidiagonal,
        (if -(x.2 : ZMod 8) = 0 then smallColWeight8 ![(x.1 : ZMod 8), 0] else 0) * (x.2 : ℂ) ^ 2 from rfl,
      hmul_eq]
    refine R.mul_mem (natCast_mem R 8) (R.sum_mem fun x _ ↦ R.mul_mem ?_
      (R.pow_mem (natCast_mem R _) _))
    split_ifs
    · dsimp only [smallColWeight8]; split_ifs
      · exact zmod8TwoI_mem hR
      · exact R.neg_mem (zmod8TwoI_mem hR)
      · exact R.zero_mem
    · exact R.zero_mem

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun s := s.elim (fun e ↦ 2 * e) (fun e ↦ 2 * e + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv s := by
    rcases s with e | e <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [ite_eq_left (by omega : (2 * e) % 2 = 0)]; congr 1; omega
    · rw [ite_eq_right (by omega : (2 * e + 1) % 2 ≠ 0)]; congr 1; omega
  right_inv n := by
    dsimp only; split_ifs with h
    · exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
    · dsimp only [Sum.elim_inr]; omega

private lemma stdDiff_four_eq_twoI (d : ZMod 4) :
    stdDiff (1 : ZMod 4) d =
      if d = 1 then zmod8TwoI else if d = 3 then -zmod8TwoI else 0 := by
  have h1 : stdDiff (1 : ZMod 4) 1 = 2 * Complex.I := by
    have h : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
      rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) from rfl, ZMod.stdAddChar_coe,
        show (2 * π * Complex.I * ((1 : ℤ) : ℂ) / (4 : ℕ) : ℂ) = ↑π / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have hinv : ZMod.stdAddChar (-1 : ZMod 4) = -Complex.I := by
      rw [AddChar.map_neg_eq_inv, h, inv_I]
    simp [stdDiff, h, hinv]; ring
  rw [zmod8TwoI_eq]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
    rcases (by have := d.val_lt; omega : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3) with
      h | h | h | h <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val d, h]; rfl);
        exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val d, h]; rfl));
        exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val d, h]; rfl)));
        exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val d, h]; rfl)))]
  rcases hd with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact stdDiff_zero_right _
  · rw [ite_eq_left rfl, h1]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simp [stdDiff, show -(2 : ZMod 4) = 2 by decide]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, show (3 : ZMod 4) = -1 by decide, stdDiff_neg, h1]

private lemma smallCol8_tsum_coeff (γ : SL(2, ℤ)) :
    smallScale 3 8 * ∑' d : ℤ, smallColWeight8 ((![0, (d : ZMod 8)] : Fin 2 → ZMod 8) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8))) *
      (d : ℂ) ^ (-(3 : ℤ)) =
      let c := -(γ 1 0 : ZMod 8)
      if c = 0 ∨ c = 4 then 0
      else if c = 2 then 8
      else if c = 6 then -8
      else if c = 1 ∨ c = 5 then 1
      else -1 := by
  have hmap : (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8)) =
      (((γ : SL(2, ZMod 8))⁻¹ : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8)) := by
    simp [map_inv]
  have hvec (d : ℤ) : smallColWeight8 ((![0, (d : ZMod 8)] : Fin 2 → ZMod 8) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8))) =
      smallColWeight8 ![(-(γ 1 0 : ZMod 8)) * (d : ZMod 8), 0] := by
    have h0 : ((![0, (d : ZMod 8)] : Fin 2 → ZMod 8) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8))) 0 =
        (-(γ 1 0 : ZMod 8)) * (d : ZMod 8) := by
      rw [hmap, Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.vecMul, dotProduct]; ring
    dsimp only [smallColWeight8]; rw [h0, Matrix.cons_val_zero]
  have hs8 : smallScale 3 8 = 8 * smallScale 3 4 := by
    dsimp only [smallScale]; push_cast; ring
  have hs_sum : Summable fun d : ℤ ↦ stdDiff (1 : ZMod 4) (d : ZMod 4) * (d : ℂ) ^ (-(3 : ℤ)) :=
    (ZMod.hasSum_mul_zpow_neg_bernoulli (stdDiff (1 : ZMod 4)) (by decide)).summable
  have hs_abs : Summable fun d : ℤ ↦ ‖(d : ℂ) ^ (-(3 : ℤ))‖ := by
    simpa [norm_zpow] using Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3)
  have hsumm_c (c : ZMod 8) :
      Summable fun d : ℤ ↦ smallColWeight8 ![c * (d : ZMod 8), 0] * (d : ℂ) ^ (-(3 : ℤ)) := by
    refine Summable.of_norm ((hs_abs.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp only [smallColWeight8]; rw [zmod8TwoI_eq]
    split_ifs <;> norm_num
  have htwo_eq (d : ℤ) :
      smallColWeight8 ![(2 : ZMod 8) * (d : ZMod 8), 0] = stdDiff (1 : ZMod 4) (d : ZMod 4) := by
    have hm4 : (d : ZMod 4) = ((d % 8 : ℤ) : ZMod 4) := by
      rw [← ZMod.intCast_mod (d % 8) 4, Int.emod_emod_of_dvd _ (by decide), ZMod.intCast_mod]
    have hd8 : (d : ZMod 8) = ((d % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod d 8).symm
    have hnat (n : ℕ) (hn : n < 8) :
        smallColWeight8 ![(2 : ZMod 8) * (n : ZMod 8), 0] = stdDiff (1 : ZMod 4) (n : ZMod 4) := by
      rw [smallColWeight8_pair, stdDiff_four_eq_twoI]
      interval_cases n <;> first
        | (rw [ite_eq_left (by decide), ite_eq_left (by decide)])
        | (rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)])
        | (rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)])
    rw [hd8, hm4]
    have hnonneg : 0 ≤ d % 8 := Int.emod_nonneg _ (by decide)
    rw [show ((d % 8 : ℤ) : ZMod 8) = (((d % 8).toNat : ℕ) : ZMod 8) from by rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg],
      show ((d % 8 : ℤ) : ZMod 4) = (((d % 8).toNat : ℕ) : ZMod 4) from by rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]]
    exact hnat _ (by omega)
  have hunit_eval (c : ZMod 8) (hc_eq : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7) :
      smallScale 3 8 * ∑' d : ℤ, smallColWeight8 ![c * (d : ZMod 8), 0] * (d : ℂ) ^ (-(3 : ℤ)) =
        if c = 1 ∨ c = 5 then 1 else -1 := by
    have hsplit : ∑' d : ℤ, smallColWeight8 ![c * (d : ZMod 8), 0] * (d : ℂ) ^ (-(3 : ℤ)) =
        (∑' e : ℤ, smallColWeight8 ![c * ((2 * e : ℤ) : ZMod 8), 0] * ((2 * e : ℤ) : ℂ) ^ (-(3 : ℤ))) +
          (∑' e : ℤ, smallColWeight8 ![c * ((2 * e + 1 : ℤ) : ZMod 8), 0] * ((2 * e + 1 : ℤ) : ℂ) ^ (-(3 : ℤ))) := by
      have hs_all := (Equiv.summable_iff intEvenOddEquiv).mpr (hsumm_c c)
      rw [← intEvenOddEquiv.tsum_eq]
      exact Summable.tsum_sum (hs_all.comp_injective Sum.inl_injective) (hs_all.comp_injective Sum.inr_injective)
    have hodd0 : ∀ e : ℤ, smallColWeight8 ![c * ((2 * e + 1 : ℤ) : ZMod 8), 0] = 0 := fun e ↦ by
      rw [show ((2 * e + 1 : ℤ) : ZMod 8) = (((2 * e + 1) % 8 : ℤ) : ZMod 8) from (ZMod.intCast_mod _ 8).symm,
        smallColWeight8_pair]
      have hr : (2 * e + 1) % 8 = 1 ∨ (2 * e + 1) % 8 = 3 ∨ (2 * e + 1) % 8 = 5 ∨ (2 * e + 1) % 8 = 7 := by omega
      rcases hc_eq with rfl | rfl | rfl | rfl <;> (rcases hr with h | h | h | h <;> rw [h]) <;>
        exact (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
    have heven_eq (e : ℤ) :
        smallColWeight8 ![c * ((2 * e : ℤ) : ZMod 8), 0] =
          (if c = 1 ∨ c = 5 then (1 : ℂ) else -1) * stdDiff (1 : ZMod 4) (e : ZMod 4) := by
      rcases hc_eq with rfl | rfl | rfl | rfl
      · rw [ite_eq_left (Or.inl rfl), ← htwo_eq e, one_mul, one_mul]
        congr 1; funext i; fin_cases i <;> simp
      · rw [ite_eq_right (by decide), ← htwo_eq e, neg_one_mul, ← smallColWeight8_neg]; congr 1
        funext i; fin_cases i <;> [exact (by simp [Pi.neg_apply]; rw [← mul_assoc, show (3 : ZMod 8) * 2 = -2 by decide]; ring); simp]
      · rw [ite_eq_left (Or.inr rfl), one_mul, ← htwo_eq e]; congr 1
        funext i; fin_cases i <;> [exact (by simp; rw [← mul_assoc, show (5 : ZMod 8) * 2 = 2 by decide]); simp]
      · rw [ite_eq_right (by decide), ← htwo_eq e, neg_one_mul, ← smallColWeight8_neg]; congr 1
        funext i; fin_cases i <;> [exact (by simp [Pi.neg_apply]; rw [← mul_assoc, show (7 : ZMod 8) * 2 = -2 by decide]; ring); simp]
    have hzpow (e : ℤ) : ((2 * e : ℤ) : ℂ) ^ (-(3 : ℤ)) = (1 / 8 : ℂ) * (e : ℂ) ^ (-(3 : ℤ)) := by
      push_cast; rw [mul_zpow]; norm_num
    simp_rw [hodd0, zero_mul, tsum_zero, add_zero] at hsplit
    rw [hsplit]
    simp_rw [heven_eq, hzpow, show ∀ (s : ℂ) (a b : ℂ), s * a * ((1 / 8 : ℂ) * b) =
        (s * (1 / 8 : ℂ)) * (a * b) by intros; ring, tsum_mul_left]
    rw [hs8]
    calc (8 * smallScale 3 4) * ((if c = 1 ∨ c = 5 then (1 : ℂ) else -1) * (1 / 8 : ℂ) *
            ∑' e : ℤ, stdDiff (1 : ZMod 4) (e : ZMod 4) * (e : ℂ) ^ (-(3 : ℤ))) =
        (if c = 1 ∨ c = 5 then (1 : ℂ) else -1) *
          (smallScale 3 4 * ∑' e : ℤ, stdDiff (1 : ZMod 4) (e : ZMod 4) * (e : ℂ) ^ (-(3 : ℤ))) := by ring
      _ = if c = 1 ∨ c = 5 then 1 else -1 := by rw [smallScale3_4_tsum_stdDiff, mul_one]
  simp_rw [hvec]
  have key (c : ZMod 8) :
      smallScale 3 8 * ∑' d : ℤ, smallColWeight8 ![c * (d : ZMod 8), 0] * (d : ℂ) ^ (-(3 : ℤ)) =
        if c = 0 ∨ c = 4 then 0 else if c = 2 then 8 else if c = 6 then -8
        else if c = 1 ∨ c = 5 then 1 else -1 := by
    have key_nat (n : ℕ) (hn : n < 8) :
        smallScale 3 8 * ∑' d : ℤ, smallColWeight8 ![(n : ZMod 8) * (d : ZMod 8), 0] * (d : ℂ) ^ (-(3 : ℤ)) =
          if (n : ZMod 8) = 0 ∨ (n : ZMod 8) = 4 then 0 else if (n : ZMod 8) = 2 then 8
          else if (n : ZMod 8) = 6 then -8 else if (n : ZMod 8) = 1 ∨ (n : ZMod 8) = 5 then 1 else -1 := by
      interval_cases n
      · have h0 (d : ℤ) : smallColWeight8 ![((0 : ℕ) : ZMod 8) * (d : ZMod 8), 0] = 0 := by
          dsimp only [smallColWeight8]; simp only [Matrix.cons_val_zero, Nat.cast_zero, zero_mul]
          exact (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
        simp_rw [h0, zero_mul, tsum_zero, mul_zero]; exact (ite_eq_left (Or.inl rfl)).symm
      · exact (hunit_eval 1 (Or.inl rfl)).trans (by rw [ite_eq_left (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left (by decide)])
      · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp_rw [Nat.cast_ofNat, htwo_eq, hs8, mul_assoc, smallScale3_4_tsum_stdDiff]; norm_num
      · exact (hunit_eval 3 (Or.inr (Or.inl rfl))).trans (by rw [ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)])
      · have h4 (d : ℤ) : smallColWeight8 ![((4 : ℕ) : ZMod 8) * (d : ZMod 8), 0] = 0 := by
          have hmod : (d : ZMod 8) = ((d % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod d 8).symm
          have h4d : ((4 : ℕ) : ZMod 8) * (d : ZMod 8) = 0 ∨ ((4 : ℕ) : ZMod 8) * (d : ZMod 8) = 4 := by
            rw [hmod]; rcases (by omega : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
              d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7) with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
          dsimp only [smallColWeight8]
          rcases h4d with h | h <;> rw [Matrix.cons_val_zero, h, ite_eq_right (by decide), ite_eq_right (by decide)]
        simp_rw [h4, zero_mul, tsum_zero, mul_zero]; rfl
      · exact (hunit_eval 5 (Or.inr (Or.inr (Or.inl rfl)))).trans (by rw [ite_eq_left (Or.inr rfl),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)])
      · have hn2 : ∀ d : ℤ, smallColWeight8 ![((6 : ℕ) : ZMod 8) * (d : ZMod 8), 0] = -stdDiff (1 : ZMod 4) (d : ZMod 4) := fun d ↦ by
          have hneg : ![((6 : ℕ) : ZMod 8) * (d : ZMod 8), 0] = -![(2 : ZMod 8) * (d : ZMod 8), 0] := by
            funext i; fin_cases i
            · change ((6 : ℕ) : ZMod 8) * (d : ZMod 8) = -((2 : ZMod 8) * (d : ZMod 8))
              rw [show ((6 : ℕ) : ZMod 8) = -2 by decide]; ring
            · exact neg_zero.symm
          rw [hneg, smallColWeight8_neg, htwo_eq]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        simp_rw [hn2, neg_mul, tsum_neg, mul_neg, hs8, mul_assoc, smallScale3_4_tsum_stdDiff]; norm_num
      · exact (hunit_eval 7 (Or.inr (Or.inr (Or.inr rfl)))).trans (by rw [ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)])
    simpa only [ZMod.natCast_zmod_val] using key_nat c.val c.val_lt
  exact key _

lemma smallColForm8_integralAtCusps {N : ℕ} [NeZero N] (h8N : 8 ∣ N) {R : Subring ℂ}
    (hR : ∀ ζ : ℂ, ζ ^ 8 = 1 → ζ ∈ R) :
    smallColForm8 h8N ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) 3 :=
  smallOddSymm_integralAtCusps h8N (Or.inl rfl) smallColWeight8_gamma1 smallColWeight8_neg
    (fun R' hR' _ ↦ by
      dsimp only [smallColWeight8]; split_ifs
      · exact zmod8TwoI_mem hR'
      · exact R'.neg_mem (zmod8TwoI_mem hR')
      · exact R'.zero_mem)
    (fun R' _ γ ↦ by
      have hm : smallScale 3 8 * ∑' d : ℤ, smallColWeight8 ((![0, (d : ZMod 8)] : Fin 2 → ZMod 8) ᵥ*
          (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8))) *
          (d : ℂ) ^ (-((3 : ℕ) : ℤ)) = let c := -(γ 1 0 : ZMod 8)
          if c = 0 ∨ c = 4 then 0 else if c = 2 then 8 else if c = 6 then -8
          else if c = 1 ∨ c = 5 then 1 else -1 := by
        simpa only [show -((3 : ℕ) : ℤ) = -(3 : ℤ) from rfl] using smallCol8_tsum_coeff γ
      rw [hm]; dsimp only; split_ifs
      · exact R'.zero_mem
      · exact natCast_mem R' 8
      · exact R'.neg_mem (natCast_mem R' 8)
      · exact R'.one_mem
      · exact R'.neg_mem R'.one_mem) hR

lemma smallColForm8_slash_coeff_zero {N : ℕ} [NeZero N] (h8N : 8 ∣ N)
    (A : SL(2, ℤ)) (h2 : (2 : ℤ) ∣ A 1 0) (h4 : ¬ (4 : ℤ) ∣ A 1 0) :
    (qExpansion N (slashToGamma (smallColForm8 h8N) A)).coeff 0 = 8 ∨
    (qExpansion N (slashToGamma (smallColForm8 h8N) A)).coeff 0 = -8 := by
  let f8 := slashToGamma (smallColForm8 (dvd_refl 8)) A
  have hper (M : ℕ) [NeZero M] : (M : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa only [map_one, inv_one, one_smul] using
      natCast_mem_strictPeriods_conjAct_of_Gamma_le (le_refl _) 1
  have hcoe_f8 : (slashToGamma (smallColForm8 h8N) A : ℍ → ℂ) = (f8 : ℍ → ℂ) := by
    rw [coe_slashToGamma, coe_slashToGamma,
      show ⇑(smallColForm8 h8N) = smallScale 3 8 • weightedEisensteinSeries smallColWeight8 3 from rfl,
      show ⇑(smallColForm8 (dvd_refl 8)) = smallScale 3 8 • weightedEisensteinSeries smallColWeight8 3 from rfl]
  rw [qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma (smallColForm8 h8N) A) f8
    (Nat.cast_pos.mpr (NeZero.pos N)) (by norm_num) (hper N) (hper 8) hcoe_f8]
  let W' : (Fin 2 → ZMod 8) → ℂ := fun x ↦
    smallColWeight8 (x ᵥ* (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod 8)) : Matrix (Fin 2) (Fin 2) (ZMod 8)))
  let g0 : ModularForm ((Gamma1 8).map (mapGL ℝ)) 3 :=
    weightedEisensteinSeriesMF_gamma1 (dvd_refl 8) smallColWeight8 (by decide) smallColWeight8_gamma1
  have hf_raw : ⇑(slashToGamma g0 A) = weightedEisensteinSeries W' 3 := by
    change ((g0 : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A) = _
    rw [show (g0 : ℍ → ℂ) = weightedEisensteinSeries smallColWeight8 3 from rfl,
      show (weightedEisensteinSeries smallColWeight8 (3 : ℤ) ∣[(3 : ℤ)] mapGL ℝ A) =
        (weightedEisensteinSeries smallColWeight8 (3 : ℤ) ∣[(3 : ℤ)] A) from
        (_root_.ModularForm.SL_slash _ A).symm, weightedEisensteinSeries_slash_apply]
  have hcoe_f : ⇑f8 = smallScale 3 8 • ⇑(slashToGamma g0 A) := by
    have hσ : UpperHalfPlane.σ (mapGL ℝ A) (smallScale 3 8) = smallScale 3 8 := by simp [UpperHalfPlane.σ]
    ext τ
    change (⇑(smallColForm8 (dvd_refl 8)) ∣[(3 : ℤ)] mapGL ℝ A) τ =
      smallScale 3 8 * (⇑g0 ∣[(3 : ℤ)] mapGL ℝ A) τ
    rw [show ⇑(smallColForm8 (dvd_refl 8)) = smallScale 3 8 • ⇑g0 from FunLike.coe_smul _ _]
    simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ, mul_assoc]
  rw [hcoe_f, ModularForm.qExpansion_smul (by norm_num) (hper 8), PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' (hper 8) (by decide) hf_raw 0, ite_eq_left rfl]
  have hts : smallScale 3 8 * ∑' d : ℤ, W' ![0, (d : ZMod 8)] * (d : ℂ) ^ (-((3 : ℕ) : ℤ)) =
      let c := -(A 1 0 : ZMod 8)
      if c = 0 ∨ c = 4 then 0 else if c = 2 then 8 else if c = 6 then -8
      else if c = 1 ∨ c = 5 then 1 else -1 := by
    simpa only [W', show -((3 : ℕ) : ℤ) = -(3 : ℤ) from rfl] using smallCol8_tsum_coeff A
  rw [hts]
  have hc_cases : -(A 1 0 : ZMod 8) = 2 ∨ -(A 1 0 : ZMod 8) = 6 := by
    have hm : A 1 0 % 8 = 2 ∨ A 1 0 % 8 = 6 := by omega
    have hmod : (A 1 0 : ZMod 8) = ((A 1 0 % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod _ 8).symm
    rcases hm with h | h <;> [exact Or.inr (by rw [hmod, h]; decide); exact Or.inl (by rw [hmod, h]; decide)]
  rcases hc_cases with hc | hc
  · exact Or.inl (by dsimp only; rw [hc, ite_eq_right (by decide), ite_eq_left rfl])
  · exact Or.inr (by dsimp only; rw [hc, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl])

end LevelEightCol

end Lib.HilbertModularForms.Silliman.DegreeOne
