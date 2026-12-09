module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeOddSymm
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Coprime-Level Row & Col Base Forms + `slashToGamma` (`g = 1`)

Constructs:
1. `slashToGamma`: turns `FA ∣[w] A` into a `ModularForm (Gamma N) w` for any `FA ∈ M_w(Γ₁(N))`
   and `A ∈ SL₂(ℤ)`.
2. `coprimeRowForm_integralAtCusps` & `coprimeRowForm_slash_gamma0`.
3. `coprimeColForm`, `coprimeColForm_qExpansion`, `coprimeColForm_integralAtCusps`, and
   `coprimeColForm_slash_coeff_zero`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CoprimeRowAndCol

def slashToGamma {N : ℕ} [NeZero N] {k : ℤ}
    (F : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (A : SL(2, ℤ)) :
    _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N) k where
  toFun := (F : ℍ → ℂ) ∣[k] mapGL ℝ A
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    have hconj : A * γ * A⁻¹ ∈ _root_.CongruenceSubgroup.Gamma N := by
      change γ ∈ _root_.CongruenceSubgroup.Gamma N at hγ
      rw [Gamma_mem'] at hγ ⊢
      have hm := congrArg (fun M : SL(2, ZMod N) ↦
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A) * M *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)⁻¹) hγ
      simpa only [map_mul, map_inv, map_one, mul_one, mul_inv_cancel] using hm
    have hγ1 : A * γ * A⁻¹ ∈ Gamma1 N := Gamma_le_Gamma1 N hconj
    have hconj' : mapGL ℝ A * mapGL ℝ γ = mapGL ℝ (A * γ * A⁻¹) * mapGL ℝ A := by
      simp only [← map_mul]; congr 1; group
    rw [← SlashAction.slash_mul, hconj', SlashAction.slash_mul,
      show ((F : ℍ → ℂ) ∣[k] mapGL ℝ (A * γ * A⁻¹)) = (F : ℍ → ℂ) from
        F.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ1)]
  holo' := (_root_.ModularForm.translate F (mapGL ℝ A)).holo'
  bdd_at_cusps' {c} hc := by
    have hcSL := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
    intro γ _
    have hc' : IsCusp ((mapGL ℝ (A * γ)) • OnePoint.infty) ((Gamma1 N).map (mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr (isCusp_SL2Z_iff'.mpr ⟨A * γ, rfl⟩)
    have hF := F.bdd_at_cusps' hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc')] at hF
    have hsl_eq : ((F : ℍ → ℂ) ∣[k] mapGL ℝ A) ∣[k] γ = (F : ℍ → ℂ) ∣[k] (A * γ) := by
      rw [_root_.ModularForm.SL_slash, _root_.ModularForm.SL_slash, ← SlashAction.slash_mul]
      congr 1; exact (map_mul (mapGL ℝ) A γ).symm
    rw [hsl_eq]
    exact hF (A * γ) rfl

lemma coe_slashToGamma {N : ℕ} [NeZero N] {k : ℤ}
    (F : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (A : SL(2, ℤ)) :
    (slashToGamma F A : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[k] mapGL ℝ A) := rfl

lemma qExpansion_dvd_coeff_zero {q N : ℕ} [NeZero q] [NeZero N] (hqN : q ∣ N) {k : ℤ}
    (f : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N) k)
    (hq_per : (q : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods) :
    (qExpansion N f).coeff 0 = (qExpansion q f).coeff 0 := by
  obtain ⟨r, hr⟩ := hqN
  have hr0 : r ≠ 0 := by rintro rfl; exact NeZero.ne N (by simp [hr])
  have hq_exp : qExpansion N f = PowerSeries.expand r hr0 (qExpansion q f) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hmul : (r : ℝ) * q = N := by rw [hr]; push_cast; ring
    have hres := TauCeti.qExpansion_nat_mul (Nat.cast_ne_zero.mpr (NeZero.ne q)) hr_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f hq_per)
      (ModularFormClass.analyticAt_cuspFunction_zero f hq_pos hq_per)
    rwa [hmul] at hres
  rw [hq_exp, PowerSeries.coeff_expand, ite_eq_left (dvd_zero r), Nat.zero_div]

lemma coprimeRowForm_integralAtCusps (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N)
    (hq_prime : q.Prime) (hq_odd : Odd q) {w0 : ℕ} (hw : w0 = 3 ∨ w0 = 5)
    (hw5 : w0 = 5 → ¬ 3 ∣ q) (a : ZMod q) {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) :
    coprimeRowForm q N hqN w0 hw a ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have hk3 : 3 ≤ (w0 : ℤ) := by rcases hw with rfl | rfl <;> decide
  let f0 := weightedEisensteinSeriesMF_gamma1 (dvd_refl q) (coprimeRowWeight a) hk3
    (coprimeRowWeight_gamma1 a)
  have hmem : ∀ R' : Subring ℂ, (∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R') →
      ∀ x, coprimeRowWeight a x ∈ R' := fun R' hR' x ↦ by
    dsimp only [coprimeRowWeight]; split_ifs
    · exact stdDiff_mem_subring hR' _ _
    · exact R'.zero_mem
  have hodd : ∀ x, coprimeRowWeight a (-x) = -coprimeRowWeight a x := fun x ↦ by
    have hx0 : (-x) 0 = -x 0 := rfl
    simp only [coprimeRowWeight, hx0, neg_eq_zero]; split_ifs with h
    · exact stdDiff_neg a (x 1)
    · ring
  have hconst : ∀ (R' : Subring ℂ), (∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R') → ∀ (γ : SL(2, ℤ)),
      coprimeScale w0 q * ∑' d : ℤ, coprimeRowWeight a ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) *
        (d : ℂ) ^ (-(w0 : ℤ)) ∈ R' := fun R' hR' γ ↦ by
    have hvec (d : ℤ) : (![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) =
        ![-(d : ZMod q) * (γ 1 0 : ZMod q), (d : ZMod q) * (γ 0 0 : ZMod q)] := by
      have hm : (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) =
          (((γ : SL(2, ZMod q))⁻¹ : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
        simp [map_inv]
      rw [hm, Matrix.SpecialLinearGroup.SL2_inv_expl]
      ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct]
    have hc (d : ℤ) : coprimeRowWeight a ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        if -(d : ZMod q) * (γ 1 0 : ZMod q) = 0 then
          stdDiff a ((d : ZMod q) * (γ 0 0 : ZMod q)) else 0 := by
      rw [hvec d]; rfl
    simp_rw [hc]
    by_cases hγ : (q : ℤ) ∣ γ 1 0
    · have hq0 : (γ 1 0 : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hγ
      have hts : ∀ d : ℤ, (if -(d : ZMod q) * (γ 1 0 : ZMod q) = 0 then
            stdDiff a ((d : ZMod q) * (γ 0 0 : ZMod q)) else 0) =
          stdDiff (a * (γ 0 0 : ZMod q)) (d : ZMod q) := fun d ↦ by
        simp only [hq0, mul_zero, ite_true, stdDiff]; congr 2 <;> ring
      simp_rw [hts]
      rw [coprimeScale_mul_tsum_stdDiff hq_odd hw hw5]
      split_ifs
      · exact R'.zero_mem
      · exact intCast_mem R' _
    · have hnz : (γ 1 0 : ZMod q) ≠ 0 := fun h ↦ hγ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      have hts : ∀ d : ℤ, (if -(d : ZMod q) * (γ 1 0 : ZMod q) = 0 then
            stdDiff a ((d : ZMod q) * (γ 0 0 : ZMod q)) else 0) = 0 := fun d ↦ by
        split_ifs with hd
        · simp [neg_eq_zero.mp (mul_eq_zero.mp hd |>.resolve_right hnz), stdDiff_zero_right]
        · rfl
      simp_rw [hts, zero_mul, tsum_zero, mul_zero]; exact R'.zero_mem
  have hf_eq : coprimeRowForm q N hqN w0 hw a =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hqN) (coprimeScale w0 q • f0) := by
    ext τ; rfl
  rw [hf_eq]; exact oddSymm_integralAtCusps hqN hq_odd hw hw5 hodd hmem hconst rfl hR

lemma coprimeRowForm_slash_gamma0 (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N)
    {w0 : ℕ} (hw : w0 = 3 ∨ w0 = 5) (a : ZMod q) (A : SL(2, ℤ)) (hA : (q : ℤ) ∣ A 1 0) :
    ((coprimeRowForm q N hqN w0 hw (a * (A 1 1 : ZMod q)) : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) =
      (coprimeRowForm q N hqN w0 hw a : ℍ → ℂ) := by
  have hmap : (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) =
      (((A : SL(2, ZMod q))⁻¹ : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
    simp [map_inv]
  have hq0 : (A 1 0 : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hA
  have hdet : (A 0 0 : ZMod q) * (A 1 1 : ZMod q) = 1 := by
    have h := congrArg (Int.castRingHom (ZMod q)) A.det_coe
    rw [Matrix.det_fin_two] at h
    simpa [hq0] using h
  have hW_eq (x : Fin 2 → ZMod q) :
      coprimeRowWeight (a * (A 1 1 : ZMod q)) (x ᵥ*
        (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) =
      coprimeRowWeight a x := by
    let y := x ᵥ* (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))
    have hy0 : y 0 = x 0 * (A 1 1 : ZMod q) := by
      dsimp only [y]; rw [hmap, Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.vecMul, dotProduct, hq0]
    have hy1 : y 1 = -x 0 * (A 0 1 : ZMod q) + x 1 * (A 0 0 : ZMod q) := by
      dsimp only [y]; rw [hmap, Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.vecMul, dotProduct]
    have hdet' : (A 1 1 : ZMod q) * (A 0 0 : ZMod q) = 1 := by rw [mul_comm, hdet]
    have hiff : x 0 * (A 1 1 : ZMod q) = 0 ↔ x 0 = 0 :=
      ⟨fun h ↦ by simpa [mul_assoc, hdet'] using congrArg (· * (A 0 0 : ZMod q)) h, fun h ↦ by rw [h, zero_mul]⟩
    change (if y 0 = 0 then stdDiff (a * (A 1 1 : ZMod q)) (y 1) else 0) = if x 0 = 0 then stdDiff a (x 1) else 0
    rw [hy0, hy1]; simp_rw [hiff]
    split_ifs with h0
    · simp only [h0, neg_zero, zero_mul, zero_add, stdDiff]
      have h1' : a * (A 1 1 : ZMod q) * (x 1 * (A 0 0 : ZMod q)) = a * x 1 := by
        calc _ = a * ((A 1 1 : ZMod q) * (A 0 0 : ZMod q)) * x 1 := by ring
          _ = a * x 1 := by rw [hdet', mul_one]
      have h2' : -(a * (A 1 1 : ZMod q)) * (x 1 * (A 0 0 : ZMod q)) = -a * x 1 := by
        calc _ = -a * ((A 1 1 : ZMod q) * (A 0 0 : ZMod q)) * x 1 := by ring
          _ = -a * x 1 := by rw [hdet', mul_one]
      rw [h1', h2']
    · rfl
  ext τ
  have hσ : UpperHalfPlane.σ (mapGL ℝ A) (coprimeScale w0 q) = coprimeScale w0 q := by simp [UpperHalfPlane.σ]
  have hL : ((coprimeRowForm q N hqN w0 hw (a * (A 1 1 : ZMod q)) : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) τ =
      coprimeScale w0 q * (weightedEisensteinSeries
        (coprimeRowWeight (a * (A 1 1 : ZMod q))) (w0 : ℤ) ∣[(w0 : ℤ)] mapGL ℝ A) τ := by
    simp only [coprimeRowForm, FunLike.coe_smul, coe_weightedEisensteinSeriesMF_gamma1,
      ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ, mul_assoc]
  rw [hL, show (weightedEisensteinSeries (coprimeRowWeight (a * (A 1 1 : ZMod q))) (w0 : ℤ)
      ∣[(w0 : ℤ)] mapGL ℝ A) =
    (weightedEisensteinSeries (coprimeRowWeight (a * (A 1 1 : ZMod q))) (w0 : ℤ) ∣[(w0 : ℤ)] A) from
      (_root_.ModularForm.SL_slash _ A).symm, weightedEisensteinSeries_slash_apply]
  change coprimeScale w0 q * weightedEisensteinSeries _ (w0 : ℤ) τ =
    coprimeScale w0 q * weightedEisensteinSeries (coprimeRowWeight a) (w0 : ℤ) τ
  simp_rw [hW_eq]

def coprimeColWeight {q : ℕ} [NeZero q] (a : ZMod q) (x : Fin 2 → ZMod q) : ℂ :=
  stdDiff a (x 0)

lemma coprimeColWeight_gamma1 {q : ℕ} [NeZero q] (a : ZMod q) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 q)
    (x : Fin 2 → ZMod q) :
    coprimeColWeight a (x ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) :
      Matrix (Fin 2) (Fin 2) (ZMod q))) = coprimeColWeight a x := by
  rw [coprimeColWeight, coprimeColWeight, gamma1_vecMul_zero_inv γ hγ x]

def coprimeColForm (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N) (w0 : ℕ)
    (hw : w0 = 3 ∨ w0 = 5) (a : ZMod q) : ModularForm ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) :=
  let hk3 : 3 ≤ (w0 : ℤ) := by rcases hw with rfl | rfl <;> decide
  coprimeScale w0 q • weightedEisensteinSeriesMF_gamma1 hqN (coprimeColWeight a) hk3
    (coprimeColWeight_gamma1 a)

lemma coprimeColForm_qExpansion_mem (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N)
    {w0 : ℕ} (hw : w0 = 3 ∨ w0 = 5) (a : ZMod q)
    {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) (n : ℕ) :
    (qExpansion 1 (coprimeColForm q N hqN w0 hw a)).coeff n ∈ R := by
  let f := coprimeColForm q N hqN w0 hw a
  have hq_exp : qExpansion q f = PowerSeries.expand q (NeZero.ne q) (qExpansion 1 f) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos q)
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma1_map N))
  have hk3 : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  have hf_val : ⇑(weightedEisensteinSeriesMF_gamma1 hqN (coprimeColWeight a)
      (by exact_mod_cast hk3 : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeColWeight_gamma1 a)) =
      weightedEisensteinSeries (coprimeColWeight a) w0 := rfl
  have hqN_per : (q : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    simpa using AddSubgroup.nsmul_mem ((Gamma1 N).map (mapGL ℝ)).strictPeriods
      (one_mem_strictPeriods_Gamma1_map N) q
  rcases eq_or_ne n 0 with rfl | hn
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff 0) hq_exp
    rw [PowerSeries.coeff_expand, ite_eq_left (dvd_zero q), Nat.zero_div] at hc
    rw [← hc]; dsimp only [f, coprimeColForm]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos q)) hqN_per,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hqN_per hk3 hf_val 0, ite_eq_left rfl]
    simp [coprimeColWeight, stdDiff_zero_right, R.zero_mem]
  · have hc := congrArg (fun S : PowerSeries ℂ ↦ S.coeff (q * n)) hq_exp
    rw [PowerSeries.coeff_expand_mul] at hc; rw [← hc]; dsimp only [f, coprimeColForm]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos q)) hqN_per,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries _ hqN_per hk3 hf_val (q * n),
      ite_eq_right (mul_ne_zero (NeZero.ne q) hn)]
    have hw1 : (-1 : ℂ) ^ w0 = -1 := by rcases hw with rfl | rfl <;> norm_num
    have hsum : ∑ x ∈ (q * n).divisorsAntidiagonal,
          ZMod.dft (fun d ↦ coprimeColWeight a ![(x.1 : ZMod q), d] +
            (-1) ^ w0 * coprimeColWeight a ![-(x.1 : ZMod q), -d]) (-(x.2 : ZMod q)) *
            (x.2 : ℂ) ^ (w0 - 1) =
        2 * (q : ℂ) * ∑ x ∈ (q * n).divisorsAntidiagonal,
          (if (-(x.2 : ZMod q)) = 0 then stdDiff a (x.1 : ZMod q) else 0) *
            (x.2 : ℂ) ^ (w0 - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfn : (fun d : ZMod q ↦ coprimeColWeight a ![(x.1 : ZMod q), d] +
          (-1) ^ w0 * coprimeColWeight a ![-(x.1 : ZMod q), -d]) =
          fun _ ↦ 2 * stdDiff a (x.1 : ZMod q) := by
        ext d; simp [coprimeColWeight, hw1, stdDiff_neg]; ring
      rw [hfn, dft_const_apply]
      split_ifs <;> ring
    have hmul_eq (S : ℂ) : coprimeScale w0 q *
        ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0) * (2 * (q : ℂ) * S)) =
        ((w0 * q : ℕ) : ℂ) * S := by
      calc _ = (coprimeScale w0 q *
              ((-2 * π * Complex.I) ^ w0 / ((w0 - 1).factorial * (q : ℂ) ^ w0))) * (2 * (q : ℂ)) * S := by ring
        _ = ((w0 * q : ℕ) : ℂ) * S := by rw [coprimeScale_mul_qFactor hw]; push_cast; ring
    rw [hsum, hmul_eq]
    refine R.mul_mem (natCast_mem R (w0 * q)) (R.sum_mem fun x _ ↦ R.mul_mem ?_
      (R.pow_mem (natCast_mem R _) _))
    split_ifs
    · exact stdDiff_mem_subring hR _ _
    · exact R.zero_mem

lemma coprimeColForm_integralAtCusps (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N)
    (hq_odd : Odd q) {w0 : ℕ} (hw : w0 = 3 ∨ w0 = 5) (hw5 : w0 = 5 → ¬ 3 ∣ q) (a : ZMod q)
    {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R) :
    coprimeColForm q N hqN w0 hw a ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) := by
  have hk3 : 3 ≤ (w0 : ℤ) := by rcases hw with rfl | rfl <;> decide
  let f0 := weightedEisensteinSeriesMF_gamma1 (dvd_refl q) (coprimeColWeight a) hk3
    (coprimeColWeight_gamma1 a)
  have hmem : ∀ R' : Subring ℂ, (∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R') →
      ∀ x, coprimeColWeight a x ∈ R' := fun R' hR' x ↦ stdDiff_mem_subring hR' _ _
  have hodd : ∀ x, coprimeColWeight a (-x) = -coprimeColWeight a x := fun x ↦
    stdDiff_neg a (x 0)
  have hconst : ∀ (R' : Subring ℂ), (∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ R') → ∀ (γ : SL(2, ℤ)),
      coprimeScale w0 q * ∑' d : ℤ, coprimeColWeight a ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) *
        (d : ℂ) ^ (-(w0 : ℤ)) ∈ R' := fun R' hR' γ ↦ by
    have hmap : (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) =
        (((γ : SL(2, ZMod q))⁻¹ : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
      simp [map_inv]
    have hvec (d : ℤ) : ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 =
        -(d : ZMod q) * (γ 1 0 : ZMod q) := by
      rw [hmap, Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp [Matrix.vecMul, dotProduct]
    have hts : ∀ d : ℤ, coprimeColWeight a ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        stdDiff (-a * (γ 1 0 : ZMod q)) (d : ZMod q) := fun d ↦ by
      rw [coprimeColWeight, hvec]; simp only [stdDiff]; congr 2 <;> ring
    simp_rw [hts]
    rw [coprimeScale_mul_tsum_stdDiff hq_odd hw hw5]
    split_ifs
    · exact R'.zero_mem
    · exact intCast_mem R' _
  have hf_eq : coprimeColForm q N hqN w0 hw a =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hqN) (coprimeScale w0 q • f0) := by
    ext τ; rfl
  rw [hf_eq]
  exact oddSymm_integralAtCusps hqN hq_odd hw hw5 hodd hmem hconst rfl hR

lemma qExpansion_coeff_zero_eq_of_coe_eq {𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f₁ : _root_.ModularForm 𝒢₁ k) (f₂ : _root_.ModularForm 𝒢₂ k)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hp₁ : h₁ ∈ 𝒢₁.strictPeriods) (hp₂ : h₂ ∈ 𝒢₂.strictPeriods)
    (hcoe : (f₁ : ℍ → ℂ) = (f₂ : ℍ → ℂ)) :
    (qExpansion h₁ f₁).coeff 0 = (qExpansion h₂ f₂).coeff 0 := by
  have ha₁ : AnalyticAt ℂ (cuspFunction h₁ (f₁ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f₁ hh₁ hp₁
  have ha₂ : AnalyticAt ℂ (cuspFunction h₂ (f₂ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f₂ hh₂ hp₂
  have h1 : (qExpansion h₁ f₁).coeff 0 = cuspFunction h₁ (f₁ : ℍ → ℂ) 0 := by
    have := UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt ha₁
    rwa [UpperHalfPlane.laurentQExpansion_of_analyticAt ha₁, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff] at this
  have h2 : (qExpansion h₂ f₂).coeff 0 = cuspFunction h₂ (f₂ : ℍ → ℂ) 0 := by
    have := UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt ha₂
    rwa [UpperHalfPlane.laurentQExpansion_of_analyticAt ha₂, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff] at this
  have ht₁ : Filter.Tendsto (f₁ : ℍ → ℂ) UpperHalfPlane.atImInfty (nhds ((qExpansion h₁ f₁).coeff 0)) := by
    rw [h1]; exact (ha₁.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty hh₁)).congr
      fun τ ↦ UpperHalfPlane.eq_cuspFunction τ hh₁.ne' (SlashInvariantFormClass.periodic_comp_ofComplex f₁ hp₁)
  have ht₂ : Filter.Tendsto (f₁ : ℍ → ℂ) UpperHalfPlane.atImInfty (nhds ((qExpansion h₂ f₂).coeff 0)) := by
    rw [h2, hcoe]; exact (ha₂.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty hh₂)).congr
      fun τ ↦ UpperHalfPlane.eq_cuspFunction τ hh₂.ne' (SlashInvariantFormClass.periodic_comp_ofComplex f₂ hp₂)
  exact tendsto_nhds_unique ht₁ ht₂

lemma coprimeColForm_slash_coeff_zero (q N : ℕ) [NeZero q] [NeZero N] (hqN : q ∣ N)
    (hq_odd : Odd q) {w0 : ℕ} (hw : w0 = 3 ∨ w0 = 5) (hw5 : w0 = 5 → ¬ 3 ∣ q)
    (A : SL(2, ℤ)) (a : ZMod q) (ha_ne0 : -a * (A 1 0 : ZMod q) ≠ 0) :
    (qExpansion N (slashToGamma (coprimeColForm q N hqN w0 hw a) A)).coeff 0 =
      (bernoulliIntConst w0 q (-a * (A 1 0 : ZMod q)).val : ℂ) := by
  let fq := slashToGamma (coprimeColForm q q (dvd_refl q) w0 hw a) A
  have hper (M : ℕ) [NeZero M] :
      (M : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa only [map_one, inv_one, one_smul] using
      natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (le_refl (_root_.CongruenceSubgroup.Gamma M : Subgroup (GL (Fin 2) ℝ))) 1
  have hN_per := hper N; have hq_per := hper q
  have hk3 : 3 ≤ w0 := by rcases hw with rfl | rfl <;> decide
  have hcoe_fq : (slashToGamma (coprimeColForm q N hqN w0 hw a) A : ℍ → ℂ) = (fq : ℍ → ℂ) := by
    rw [coe_slashToGamma, coe_slashToGamma]
    change (⇑(coprimeScale w0 q • weightedEisensteinSeriesMF_gamma1 hqN (coprimeColWeight a)
        (by exact_mod_cast hk3 : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeColWeight_gamma1 a)) ∣[(w0 : ℤ)]
        mapGL ℝ A) =
      (⇑(coprimeScale w0 q • weightedEisensteinSeriesMF_gamma1 (dvd_refl q) (coprimeColWeight a)
        (by exact_mod_cast hk3 : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeColWeight_gamma1 a)) ∣[(w0 : ℤ)]
        mapGL ℝ A)
    rw [FunLike.coe_smul, FunLike.coe_smul,
      coe_weightedEisensteinSeriesMF_gamma1, coe_weightedEisensteinSeriesMF_gamma1]
  rw [qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma (coprimeColForm q N hqN w0 hw a) A) fq
    (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr (NeZero.pos q)) hN_per hq_per hcoe_fq]
  let W' : (Fin 2 → ZMod q) → ℂ := fun x ↦
    coprimeColWeight a (x ᵥ* (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)))
  let g0 := weightedEisensteinSeriesMF_gamma1 (dvd_refl q) (coprimeColWeight a)
    (by exact_mod_cast hk3 : (3 : ℤ) ≤ (w0 : ℤ)) (coprimeColWeight_gamma1 a)
  have hf_raw : ⇑(slashToGamma g0 A) = weightedEisensteinSeries W' w0 := by
    change ((g0 : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) = _
    rw [show (g0 : ℍ → ℂ) = weightedEisensteinSeries (coprimeColWeight a) w0 from rfl,
      show ((weightedEisensteinSeries (coprimeColWeight a) (w0 : ℤ) : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) =
        (weightedEisensteinSeries (coprimeColWeight a) (w0 : ℤ) ∣[(w0 : ℤ)] A) from
        (_root_.ModularForm.SL_slash _ A).symm,
      weightedEisensteinSeries_slash_apply]
  have hcoe_tr : ⇑fq = coprimeScale w0 q • weightedEisensteinSeries W' w0 := by
    change ((coprimeScale w0 q • g0 : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) = _
    have hσ : UpperHalfPlane.σ (mapGL ℝ A) (coprimeScale w0 q) = coprimeScale w0 q := by
      simp [UpperHalfPlane.σ]
    ext τ
    have hsm : ((coprimeScale w0 q • (g0 : ℍ → ℂ)) ∣[(w0 : ℤ)] mapGL ℝ A) τ =
        coprimeScale w0 q * ((g0 : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) τ := by
      simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ, mul_assoc]
    rw [hsm]; exact congrArg (coprimeScale w0 q * ·) (congrFun hf_raw τ)
  rw [show (qExpansion q fq).coeff 0 = coprimeScale w0 q * (qExpansion q (slashToGamma g0 A)).coeff 0 from by
      rw [show ⇑fq = coprimeScale w0 q • ⇑(slashToGamma g0 A) from by rw [hcoe_tr, hf_raw],
        ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos q)) hq_per, PowerSeries.coeff_smul, smul_eq_mul],
    qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' hq_per hk3 hf_raw 0, ite_eq_left rfl]
  have hts : ∀ d : ℤ, W' ![0, (d : ZMod q)] = stdDiff (-a * (A 1 0 : ZMod q)) (d : ZMod q) := fun d ↦ by
    dsimp only [W', coprimeColWeight]
    have h0 : ((![0, (d : ZMod q)] : Fin 2 → ZMod q) ᵥ*
        (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 =
        -(d : ZMod q) * (A 1 0 : ZMod q) := by
      have hm : (((A⁻¹ : SL(2, ℤ)) : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) =
          (((A : SL(2, ZMod q))⁻¹ : SL(2, ZMod q)) : Matrix (Fin 2) (Fin 2) (ZMod q)) := by simp [map_inv]
      rw [hm, Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.vecMul, dotProduct]
    rw [h0]; simp only [stdDiff]; congr 2 <;> ring
  simp_rw [hts]; rw [coprimeScale_mul_tsum_stdDiff hq_odd hw hw5, ite_eq_right ha_ne0]

end CoprimeRowAndCol

end Lib.HilbertModularForms.Silliman.DegreeOne
