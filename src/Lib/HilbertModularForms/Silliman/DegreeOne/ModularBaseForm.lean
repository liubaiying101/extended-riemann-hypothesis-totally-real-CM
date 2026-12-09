module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Odd-Weight `p`-Integral Base Modular Forms (`p = 2, 3` & Level-1 Units, `g = 1`)

Provides:
1. Level-1 even-weight unit form `evenLevelOneUnitForm` (`E₄^a * E₆^b`) for `n = 0` or `4 ≤ n`.
2. `slash_normalizedCharEis_of_gamma0` and explicit base odd-weight `p`-integral forms for
   `p = 2` (weight `3`, `4 ∣ pe`) and `p = 3` (weight `5`, `3 ∣ pe`).
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField
  TauCeti TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section LevelOneUnit

def evenLevelOneA (n : ℕ) : ℕ := if n = 0 then 0 else n / 4 - n % 4 / 2
def evenLevelOneB (n : ℕ) : ℕ := if n = 0 then 0 else n % 4 / 2

lemma evenLevelOne_wt (n : ℕ) (hn : n = 0 ∨ 4 ≤ n) (hev : Even n) :
    (evenLevelOneA n : ℤ) * 4 + (evenLevelOneB n : ℤ) * 6 = n := by
  rcases hn with rfl | hn4
  · simp [evenLevelOneA, evenLevelOneB]
  · obtain ⟨t, ht⟩ := hev
    dsimp only [evenLevelOneA, evenLevelOneB]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

def evenLevelOneUnitForm (n : ℕ) (hn : n = 0 ∨ 4 ≤ n) (hev : Even n) (N : ℕ) [NeZero N] :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) (n : ℤ) :=
  ModularForm.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 N))
    (ModularForm.mcast (evenLevelOne_wt n hn hev)
      ((E₄.pow (evenLevelOneA n)).mul (E₆.pow (evenLevelOneB n))))

theorem evenLevelOneUnitForm_slash (n : ℕ) (hn : n = 0 ∨ 4 ≤ n) (hev : Even n)
    (N : ℕ) [NeZero N] (A : SL(2, ℤ)) :
    ((evenLevelOneUnitForm n hn hev N : ℍ → ℂ) ∣[(n : ℤ)] mapGL ℝ A) =
      evenLevelOneUnitForm n hn hev N := by
  let m0 : ModularForm 𝒮ℒ (n : ℤ) :=
    ModularForm.mcast (evenLevelOne_wt n hn hev)
      ((E₄.pow (evenLevelOneA n)).mul (E₆.pow (evenLevelOneB n)))
  change (m0 : ℍ → ℂ) ∣[(n : ℤ)] mapGL ℝ A = m0
  exact m0.slash_action_eq' (mapGL ℝ A) ⟨A, rfl⟩

theorem evenLevelOneUnitForm_qExpansion_int (n : ℕ) (hn : n = 0 ∨ 4 ≤ n) (hev : Even n)
    (N : ℕ) [NeZero N] :
    (qExpansion 1 (evenLevelOneUnitForm n hn hev N)).coeff 0 = 1 ∧
    ∀ i : ℕ, ∃ z : ℤ, (qExpansion 1 (evenLevelOneUnitForm n hn hev N)).coeff i = z := by
  let a := evenLevelOneA n
  let b := evenLevelOneB n
  let m0 : ModularForm 𝒮ℒ (n : ℤ) :=
    ModularForm.mcast (evenLevelOne_wt n hn hev) ((E₄.pow a).mul (E₆.pow b))
  have hcoe : (m0 : ℍ → ℂ) = (E₄.pow a : ℍ → ℂ) * (E₆.pow b : ℍ → ℂ) := rfl
  have hq_eq : qExpansion 1 (evenLevelOneUnitForm n hn hev N) = qExpansion 1 (m0 : ℍ → ℂ) := rfl
  have hqm : qExpansion 1 (m0 : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3) ^ a *
          (1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5) ^ b) := by
    rw [hcoe, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      map_mul, map_pow, map_pow, TauCeti.ModularForm.qExpansion_E₄_eq,
      TauCeti.ModularForm.qExpansion_E₆_eq]
  refine ⟨?_, fun i ↦ ⟨_, by rw [hq_eq, hqm, PowerSeries.coeff_map]; rfl⟩⟩
  rw [hq_eq, hcoe, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  ring

end LevelOneUnit

section SmallPrimesBase

theorem slash_normalizedCharEis_of_gamma0 {v N k : ℕ} [NeZero v] [NeZero N]
    (hk : 3 ≤ (k : ℤ)) (hvN : v ∣ N) (φ : DirichletCharacter ℂ v)
    (A : SL(2, ℤ)) (hAv : (v : ℤ) ∣ A 1 0) :
    ((ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hvN)
        (normalizedCharEisensteinSeriesMF (N := v) (1 : DirichletCharacter ℂ 1) φ hk
          (by rw [one_mul])) : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ A) =
      (φ (A 1 1 : ZMod v)) •
        (ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hvN)
          (normalizedCharEisensteinSeriesMF (N := v) (1 : DirichletCharacter ℂ 1) φ hk
            (by rw [one_mul])) : ℍ → ℂ) := by
  let f := normalizedCharEisensteinSeriesMF (N := v) (1 : DirichletCharacter ℂ 1) φ hk
    (by rw [one_mul])
  have hmem := normalizedCharEisensteinSeriesMF_mem_modFormCharSpace
    (N := v) (1 : DirichletCharacter ℂ 1) φ hk (by rw [one_mul])
  have hchar : (1 : DirichletCharacter ℂ 1).changeLevel ((dvd_mul_right 1 v).trans (by rw [one_mul])) *
      φ.changeLevel ((dvd_mul_left v 1).trans (by rw [one_mul])) = φ := by
    ext x
    simp [DirichletCharacter.changeLevel]
  rw [hchar] at hmem
  have hA0 : A ∈ Gamma0 v := Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) v).mpr hAv)
  have hfl : (f : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ A =
      (φ.toUnitHom ((Gamma0Map v).toHomUnits ⟨A, hA0⟩) : ℂ) • (f : ℍ → ℂ) :=
    (mem_modFormCharSpace_iff_nebentypus (k : ℤ) φ.toUnitHom f).mp hmem ⟨A, hA0⟩
  have hunit : (φ.toUnitHom ((Gamma0Map v).toHomUnits ⟨A, hA0⟩) : ℂ) = φ (A 1 1 : ZMod v) := by
    simp [Gamma0Map_apply]
  change (f : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ A = φ (A 1 1 : ZMod v) • (f : ℍ → ℂ)
  rw [hfl, hunit]

private lemma zmod4_univ : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
private lemma zmod3_univ : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

lemma eval_bernoulli_three (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    _root_.bernoulli_three, Nat.choose]; ring

lemma eval_bernoulli_five (x : ℚ) :
    (Polynomial.bernoulli 5).eval x = x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    _root_.bernoulli_three, _root_.bernoulli_four, _root_.bernoulli_five, Nat.choose]
  norm_num; ring

lemma coeff_qExpansion_smul {N : ℕ} [NeZero N] {k : ℤ} (c : ℂ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (c • (f : ℍ → ℂ))).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_smul,
    smul_eq_mul]

lemma smul_slash_SL (c : ℂ) (f : ℍ → ℂ) (k : ℤ) (A : SL(2, ℤ)) :
    (c • f) ∣[k] mapGL ℝ A = c • (f ∣[k] mapGL ℝ A) := by
  ext τ
  have hσ : UpperHalfPlane.σ (mapGL ℝ A) c = c := by simp [UpperHalfPlane.σ]
  simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ, mul_assoc]

private lemma baseForm_kronecker {D : ℤ} {k N : ℕ} [NeZero N] [NeZero D.natAbs]
    (hD0 : D < 0) (hD_mod : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4])
    (hD_case : D.natAbs = 4 ∨ D.natAbs.Prime) (hk3 : 3 ≤ k) (hpar_k : (-1 : ℂ) ^ k = -1)
    (hvN : D.natAbs ∣ N) (hprim : (TauCeti.kroneckerChar ℂ D hD_mod (ne_of_lt hD0)).IsPrimitive)
    (scale : ℤ) (hscale_dvd : (D.natAbs : ℤ) ∣ scale)
    (h0 : (scale : ℂ) * (-(TauCeti.kroneckerChar ℂ D hD_mod
      (ne_of_lt hD0)).generalizedBernoulli k / (2 * k)) = 1) :
    ∃ F : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ),
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
      ((qExpansion 1 F).coeff 0 = 1) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ D.natAbs = 1 → ζ ∈ R) →
        F ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) ∧
      ∀ (A : SL(2, ℤ)), (D.natAbs : ℤ) ∣ A 1 0 →
        ∃ Ftr : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ),
          (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ A) ∧
          (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z) ∧
          ((qExpansion 1 Ftr).coeff 0 = 1 ∨ (qExpansion 1 Ftr).coeff 0 = -1) ∧
          (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ D.natAbs = 1 → ζ ∈ R) →
            Ftr ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) := by
  have hk : 3 ≤ (k : ℤ) := by exact_mod_cast hk3
  let χ := TauCeti.kroneckerChar ℂ D hD_mod (ne_of_lt hD0)
  have hχ_odd : χ (-1) = -1 := by
    have hsig : D.sign = -1 := by
      rcases D with n | n
      · exact absurd hD0 (Int.not_lt.mpr (Int.natCast_nonneg n))
      · rfl
    simp [χ, hsig]
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * χ (-1) = (-1) ^ (k : ℤ) := by
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul, hχ_odd,
      show (-1 : ℂ) ^ (k : ℤ) = (-1 : ℂ) ^ k from by norm_cast, hpar_k]
  let G0 := normalizedCharEisensteinSeriesMF (N := D.natAbs) (1 : DirichletCharacter ℂ 1) χ hk
    (by rw [one_mul])
  let G := ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hvN) G0
  have hq0 : (qExpansion 1 G).coeff 0 = -χ.generalizedBernoulli k / (2 * k) := by
    change (qExpansion 1 G0).coeff 0 = _
    rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero _ _ _ _ hpar hprim]; simp only [↓reduceIte]
  have hqn (n : ℕ) (hn : n ≠ 0) : ∃ z : ℤ, (qExpansion 1 G).coeff n = z := by
    change ∃ z : ℤ, (qExpansion 1 G0).coeff n = z
    rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff _ _ _ _ hpar hprim hn,
      DirichletCharacter.twistedDivisorSum_apply]
    refine ⟨∑ d ∈ n.divisors, TauCeti.kroneckerSym D d * (d : ℤ) ^ (k - 1), ?_⟩
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd : χ (d : ZMod D.natAbs) = (TauCeti.kroneckerSym D d : ℂ) := by simp [χ]
    rw [hd, show ((1 : DirichletCharacter ℂ 1) (n / d : ZMod 1)) = 1 from by
      rw [show ((n / d : ℕ) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one], one_mul]
  let F : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) := (scale : ℂ) • G
  have hqF (n : ℕ) : ∃ z : ℤ, (qExpansion 1 F).coeff n = z := by
    dsimp only [F]; rw [FunLike.coe_smul, coeff_qExpansion_smul (N := N)]
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, by rw [hq0, h0, Int.cast_one]⟩
    · obtain ⟨z, hz⟩ := hqn n hn; exact ⟨scale * z, by rw [hz]; push_cast; ring⟩
  have hF0 : (qExpansion 1 F).coeff 0 = 1 := by
    dsimp only [F]; rw [FunLike.coe_smul, coeff_qExpansion_smul (N := N), hq0, h0]
  have hF_int (R : Subring ℂ) (hR_zeta : ∀ ζ : ℂ, ζ ^ D.natAbs = 1 → ζ ∈ R) :
      F ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) := by
    have hR_χ (a : ZMod D.natAbs) : χ a ∈ R := by
      rcases TauCeti.kroneckerChar_isQuadratic (R := ℂ) hD_mod (ne_of_lt hD0) a with h | h | h
      · exact h ▸ R.zero_mem
      · exact h ▸ R.one_mem
      · exact h ▸ R.neg_mem R.one_mem
    obtain ⟨t, ht⟩ := hscale_dvd
    have hs_div : (scale : ℂ) / (D.natAbs : ℂ) ∈ R := by
      have hd0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
      rw [show (scale : ℂ) = (D.natAbs : ℂ) * (t : ℂ) from by
          have := congrArg (Int.cast : ℤ → ℂ) ht; simpa using this,
        mul_div_cancel_left₀ _ hd0]
      exact intCast_mem R t
    have h0_mem : (qExpansion 1 ((scale : ℂ) • G0)).coeff 0 ∈ R := by
      change (qExpansion 1 F).coeff 0 ∈ R; rw [hF0]; exact R.one_mem
    have hG0 := normalizedCharEis_smul_mem_integralAtCusps hD_case hk3 hpar_k hχ_odd hprim hR_zeta
      hR_χ scale hs_div h0_mem
    rw [show F = ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hvN) ((scale : ℂ) • G0)
      from by ext τ; rfl]
    exact (restrict_mem_integralAtCusps_iff (Gamma1_map_le_Gamma1_map_of_dvd hvN)).mpr hG0
  refine ⟨F, hqF, hF0, hF_int, fun A hAv ↦ ?_⟩
  let Ftr : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) := (χ (A 1 1 : ZMod D.natAbs)) • F
  have hslash : (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ A) := by
    have hGsl := slash_normalizedCharEis_of_gamma0 hk hvN χ A hAv
    change (((χ (A 1 1 : ZMod D.natAbs) • ((scale : ℂ) • G)) : ModularForm _ (k : ℤ)) : ℍ → ℂ) =
      (((scale : ℂ) • G : ModularForm _ (k : ℤ)) : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ A
    rw [FunLike.coe_smul, FunLike.coe_smul, smul_slash_SL, hGsl]; exact smul_comm _ _ _
  have hχA : χ (A 1 1 : ZMod D.natAbs) = 1 ∨ χ (A 1 1 : ZMod D.natAbs) = -1 := by
    have hdet : ((A 0 0 : ℤ) : ZMod D.natAbs) * (A 1 1 : ZMod D.natAbs) -
        (A 0 1 : ZMod D.natAbs) * (A 1 0 : ZMod D.natAbs) = 1 := by
      have h := congrArg (Int.castRingHom (ZMod D.natAbs)) A.det_coe
      rw [Matrix.det_fin_two] at h; simpa using h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hAv, mul_zero, sub_zero] at hdet
    have hu : IsUnit (A 1 1 : ZMod D.natAbs) := ⟨⟨A 1 1, A 0 0, by rw [mul_comm, hdet], hdet⟩, rfl⟩
    rcases (TauCeti.kroneckerChar_isQuadratic (R := ℂ) hD_mod (ne_of_lt hD0))
        (A 1 1 : ZMod D.natAbs) with h0 | h1 | hn1
    · exact False.elim ((hu.map χ.toMonoidHom).ne_zero h0)
    · exact Or.inl h1
    · exact Or.inr hn1
  refine ⟨Ftr, hslash, fun n ↦ ?_, ?_, fun R hR ↦ ?_⟩
  · dsimp only [Ftr]; rw [FunLike.coe_smul, coeff_qExpansion_smul (N := N)]
    obtain ⟨z, hz⟩ := hqF n
    rcases hχA with h | h <;> rw [h, hz]
    · exact ⟨z, by simp⟩
    · exact ⟨-z, by simp⟩
  · dsimp only [Ftr]; rw [FunLike.coe_smul, coeff_qExpansion_smul (N := N), hF0, mul_one]; exact hχA
  · rcases hχA with h | h
    · exact (show Ftr = F from by simp [Ftr, h]) ▸ hF_int R hR
    · exact (show Ftr = -F from by simp [Ftr, h]) ▸ (integralAtCusps R _ _).neg_mem (hF_int R hR)
theorem baseForm_p2 {pe m : ℕ} [NeZero pe] [NeZero m] (hpe4 : 4 ∣ pe) :
    ∃ F : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3,
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
      ((qExpansion 1 F).coeff 0 = 1) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ 4 = 1 → ζ ∈ R) →
        F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 3) ∧
      ∀ (A : SL(2, ℤ)), (pe : ℤ) ∣ A 1 0 →
        ∃ Ftr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3,
          (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A) ∧
          (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z) ∧
          ((qExpansion 1 Ftr).coeff 0 = 1 ∨ (qExpansion 1 Ftr).coeff 0 = -1) ∧
          (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ 4 = 1 → ζ ∈ R) →
            Ftr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 3) := by
  have : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
  let χ4 := TauCeti.kroneckerChar ℂ (-4) (Or.inl (by decide)) (by decide)
  have hχ4_odd : χ4 (-1) = -1 := by
    have h := TauCeti.kroneckerChar_neg_one (R := ℂ) (D := -4) (Or.inl (by decide)) (by decide)
    simpa [χ4, show (-4 : ℤ).sign = -1 from by decide] using h
  have hχ4_prim : χ4.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hc4 : χ4.conductor ∣ 4 := by simpa using χ4.conductor_dvd_level
    have hcne1 : χ4.conductor ≠ 1 :=
      TauCeti.conductor_kroneckerChar_ne_one_of_neg (Or.inl (by decide)) (by decide) (by decide)
    have hcne2 : χ4.conductor ≠ 2 := fun h2 ↦ by
      obtain ⟨hd, χ₀, hχ₀⟩ := h2 ▸ χ4.factorsThrough_conductor
      have h1 : χ₀ (-1) = 1 := by rw [show (-1 : ZMod 2) = 1 from by decide, map_one]
      have hneg := congrFun (congrArg DFunLike.coe hχ₀) (-1 : (ZMod (-4 : ℤ).natAbs)ˣ)
      have hr : (DirichletCharacter.changeLevel hd χ₀) (-1 : (ZMod (-4 : ℤ).natAbs)ˣ) = χ₀ (-1) := by
        rw [DirichletCharacter.changeLevel]
        change (MulChar.ofUnitHom ((MulChar.toUnitHom χ₀).comp (ZMod.unitsMap hd))) _ = _
        rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply]; congr 1
      rw [hr, h1] at hneg
      have hodd : χ4 (-1 : (ZMod (-4 : ℤ).natAbs)ˣ) = -1 := hχ4_odd
      rw [hodd] at hneg; norm_num at hneg
    have hmem : χ4.conductor ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨hc4, by decide⟩
    rw [show Nat.divisors 4 = {1, 2, 4} from by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h hcne1
    · exact absurd h hcne2
    · simpa using h
  have hv0 : χ4 0 = 0 := χ4.map_zero' (by decide)
  have hv1 : χ4 1 = 1 := map_one χ4
  have hv2 : χ4 2 = 0 := χ4.map_nonunit (by decide)
  have hv3 : χ4 3 = -1 := by rw [show (3 : ZMod (-4 : ℤ).natAbs) = -1 from by decide, hχ4_odd]
  have hB3 : χ4.generalizedBernoulli 3 = (3 / 2 : ℂ) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide),
      zmod4_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hv0, hv1, hv2, hv3]
    simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat,
      show (1 : ZMod (-4 : ℤ).natAbs).val = 1 from by decide, eval_bernoulli_three,
      show (3 : ZMod (-4 : ℤ).natAbs).val = 3 from by decide,
      show ((-4 : ℤ).natAbs : ℚ) = 4 from by norm_num]; norm_num
  obtain ⟨F, hqF, hF0, hFint, hA_ex⟩ := baseForm_kronecker (k := 3) (by decide) (Or.inl (by decide))
    (by decide) (by decide) (by norm_num) (dvd_trans hpe4 (dvd_mul_right pe m)) hχ4_prim (-4)
    (by decide) (by rw [hB3]; norm_num)
  exact ⟨F, hqF, hF0, by simpa using hFint, fun A hA ↦ by
    obtain ⟨Ftr, hsl, hq, h0, htr⟩ := hA_ex A (dvd_trans (by exact_mod_cast hpe4) hA)
    exact ⟨Ftr, hsl, hq, h0, by simpa using htr⟩⟩
theorem baseForm_p3 {pe m : ℕ} [NeZero pe] [NeZero m] (hpe3 : 3 ∣ pe) :
    ∃ F : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 5,
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
      ((qExpansion 1 F).coeff 0 = 1) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ 3 = 1 → ζ ∈ R) →
        F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 5) ∧
      ∀ (A : SL(2, ℤ)), (pe : ℤ) ∣ A 1 0 →
        ∃ Ftr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 5,
          (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(5 : ℤ)] mapGL ℝ A) ∧
          (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z) ∧
          ((qExpansion 1 Ftr).coeff 0 = 1 ∨ (qExpansion 1 Ftr).coeff 0 = -1) ∧
          (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ 3 = 1 → ζ ∈ R) →
            Ftr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 5) := by
  have : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
  let χ3 := TauCeti.kroneckerChar ℂ (-3) (Or.inr (by decide)) (by decide)
  have hχ3_odd : χ3 (-1) = -1 := by
    have h := TauCeti.kroneckerChar_neg_one (R := ℂ) (D := -3) (Or.inr (by decide)) (by decide)
    simpa [χ3, show (-3 : ℤ).sign = -1 from by decide] using h
  have hχ3_prim : χ3.IsPrimitive :=
    DirichletCharacter.isPrimitive_of_ne_one_of_prime (by decide) fun h1 ↦ by
      have := congrFun (congrArg DFunLike.coe h1) (-1)
      rw [hχ3_odd, MulChar.one_apply isUnit_one.neg] at this; norm_num at this
  have hv0 : χ3 0 = 0 := χ3.map_zero' (by decide)
  have hv1 : χ3 1 = 1 := map_one χ3
  have hv2 : χ3 2 = -1 := by rw [show (2 : ZMod (-3 : ℤ).natAbs) = -1 from by decide, hχ3_odd]
  have hB5 : χ3.generalizedBernoulli 5 = (-10 / 3 : ℂ) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide),
      zmod3_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hv0, hv1, hv2]
    simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat,
      show (1 : ZMod (-3 : ℤ).natAbs).val = 1 from by decide, eval_bernoulli_five,
      show (2 : ZMod (-3 : ℤ).natAbs).val = 2 from by decide,
      show ((-3 : ℤ).natAbs : ℚ) = 3 from by norm_num]; norm_num
  obtain ⟨F, hqF, hF0, hFint, hA_ex⟩ := baseForm_kronecker (k := 5) (by decide) (Or.inr (by decide))
    (by decide) (by decide) (by norm_num) (dvd_trans hpe3 (dvd_mul_right pe m)) hχ3_prim 3
    (by decide) (by rw [hB5]; norm_num)
  exact ⟨F, hqF, hF0, by simpa using hFint, fun A hA ↦ by
    obtain ⟨Ftr, hsl, hq, h0, htr⟩ := hA_ex A (dvd_trans (by exact_mod_cast hpe3) hA)
    exact ⟨Ftr, hsl, hq, h0, by simpa using htr⟩⟩

end SmallPrimesBase

end Lib.HilbertModularForms.Silliman.DegreeOne
