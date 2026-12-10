module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Coprime-Level Base Helpers: `Γ₁`-Weighted Eisenstein Series & Bernoulli Units (`g = 1`)

Constructs:
1. `weightedEisensteinSeriesMF_gamma1`: `ModularForm ((Gamma1 N).map (mapGL ℝ)) k` from a
   `Γ₁(v)`-invariant residue weight `W : (Fin 2 → ZMod v) → ℂ` for any `v ∣ N` and `3 ≤ k`.
2. `q3_bernoulli_int`, `q5_bernoulli_int`, and `exists_coprime_bernoulli_weight`: for any primes
   `p ≠ q` with `5 ≤ q`, exhibits `w0 ∈ {3, 5}` and `1 ≤ a` (`2 * a < q`) with `p`-adic unit
   constant term integer `z₀(w0, q, a)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries UpperHalfPlane
open scoped Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CoprimeWeightAndBernoulli

def weightedEisensteinSeriesSIF_gamma1 {v : ℕ} [NeZero v]
    (W : (Fin 2 → ZMod v) → ℂ) (k : ℤ)
    (hW : ∀ γ : SL(2, ℤ), γ ∈ Gamma1 v → ∀ a : Fin 2 → ZMod v,
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) = W a) :
    SlashInvariantForm ((Gamma1 v).map (mapGL ℝ)) k where
  toFun := weightedEisensteinSeries W k
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    change (weightedEisensteinSeries W k ∣[k] γ) = weightedEisensteinSeries W k
    rw [weightedEisensteinSeries_slash_apply]
    congr 1; funext a; exact hW γ hγ a

def weightedEisensteinSeriesMF_gamma1 {v N : ℕ} [NeZero v] [NeZero N] (hv : v ∣ N)
    (W : (Fin 2 → ZMod v) → ℂ) {k : ℤ} (hk : 3 ≤ k)
    (hW : ∀ γ : SL(2, ℤ), γ ∈ Gamma1 v → ∀ a : Fin 2 → ZMod v,
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) = W a) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  let mf := weightedEisensteinSeriesMF W hk
  have hcoe : (⇑mf.toSlashInvariantForm : ℍ → ℂ) = weightedEisensteinSeries W k :=
    coe_weightedEisensteinSeriesMF W hk
  have hbdd : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 v).map (mapGL ℝ)) →
      c.IsBoundedAt (weightedEisensteinSeries W k) k := fun {c} hc ↦ by
    have h := mf.bdd_at_cusps'
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc))
    exact hcoe ▸ h
  ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hv)
    { toSlashInvariantForm := weightedEisensteinSeriesSIF_gamma1 W k hW
      holo' := by
        rw [show (⇑(weightedEisensteinSeriesSIF_gamma1 W k hW) : ℍ → ℂ) = ⇑mf.toSlashInvariantForm from
          hcoe.symm]
        exact mf.holo'
      bdd_at_cusps' := hbdd }

lemma coe_weightedEisensteinSeriesMF_gamma1 {v N : ℕ} [NeZero v] [NeZero N] (hv : v ∣ N)
    (W : (Fin 2 → ZMod v) → ℂ) {k : ℤ} (hk : 3 ≤ k)
    (hW : ∀ γ : SL(2, ℤ), γ ∈ Gamma1 v → ∀ a : Fin 2 → ZMod v,
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) = W a) :
    ⇑(weightedEisensteinSeriesMF_gamma1 hv W hk hW) = weightedEisensteinSeries W k :=
  rfl

lemma gamma1_vecMul_zero_inv {v : ℕ} [NeZero v] (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 v)
    (a : Fin 2 → ZMod v) :
    (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) 0 = a 0 := by
  have hinv := (Gamma1_mem v γ⁻¹).mp (inv_mem hγ)
  have h00 : ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) 0 0 = 1 := hinv.1
  have h10 : ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) 1 0 = 0 := hinv.2.2
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00, h10, mul_one, mul_zero, add_zero]

lemma gamma1_vecMul_one_inv_of_zero {v : ℕ} [NeZero v] (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 v)
    {a : Fin 2 → ZMod v} (ha0 : a 0 = 0) :
    (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) 1 = a 1 := by
  have hinv := (Gamma1_mem v γ⁻¹).mp (inv_mem hγ)
  have h11 : ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) 1 1 = 1 := hinv.2.1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, h11, zero_mul, zero_add, mul_one]

lemma dft_const_apply {v : ℕ} [NeZero v] (c : ℂ) (k : ZMod v) :
    ZMod.dft (fun _ : ZMod v ↦ c) k = if k = 0 then (v : ℂ) * c else 0 := by
  rw [ZMod.dft_apply]
  split_ifs with hk
  · simp [hk, ZMod.card]
  · have hne : ZMod.stdAddChar.mulShift (-k) ≠ 1 :=
      (ZMod.isPrimitive_stdAddChar v) (neg_ne_zero.mpr hk)
    have hsum : ∑ x : ZMod v, (ZMod.stdAddChar : AddChar (ZMod v) ℂ) (-k * x) = 0 := by
      simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hne
    calc ∑ a : ZMod v, ZMod.stdAddChar (-(a * k)) • c
        = c * ∑ a : ZMod v, (ZMod.stdAddChar : AddChar (ZMod v) ℂ) (-k * a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [smul_eq_mul, show -(a * k) = -k * a by ring, mul_comm c _]
      _ = 0 := by rw [hsum, mul_zero]

lemma two_dvd_bernoulli3_num (q : ℕ) (hq : Odd q) (b : ℤ) :
    (2 : ℤ) ∣ b * (2 * b - q) * (b - q) := by
  have hq2 : (q : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hq
  have h2 : (2 : ℤ) ∣ b * (b - q) := by
    have : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases this with hb | hb <;> [exact dvd_mul_of_dvd_left (by omega) _;
      exact dvd_mul_of_dvd_right (by omega) _]
  rw [show b * (2 * b - q) * (b - q) = (b * (b - q)) * (2 * b - q) by ring]
  exact dvd_mul_of_dvd_left h2 _

lemma six_dvd_bernoulli5_num (q : ℕ) (hq_odd : Odd q) (hq3 : ¬ 3 ∣ q) (b : ℤ) :
    (6 : ℤ) ∣ 6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b := by
  have h2 : (2 : ℤ) ∣ 6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b := by
    have hq2 : (q : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hq_odd
    have hbq : (2 : ℤ) ∣ b * (b - q) := by
      rcases (show b % 2 = 0 ∨ b % 2 = 1 from by omega) with hb | hb
      · exact dvd_mul_of_dvd_left ⟨b / 2, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨(b - q) / 2, by omega⟩ _
    have hid : 6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b =
        2 * (3 * b ^ 5 - 8 * q * b ^ 4 + 5 * q ^ 2 * b ^ 3) +
          (b * (b - q)) * (q * (b ^ 2 + b * q + q ^ 2)) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hbq _)
  have h3 : (3 : ℤ) ∣ 6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b := by
    have hb3 : (3 : ℤ) ∣ b * (b ^ 2 - 1) := by
      rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 from by omega) with hb | hb | hb
      · exact dvd_mul_of_dvd_left ⟨b / 3, by omega⟩ _
      · obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 3 * k + 1 := ⟨b / 3, by omega⟩
        exact dvd_mul_of_dvd_right ⟨3 * k ^ 2 + 2 * k, by ring⟩ _
      · obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 3 * k + 2 := ⟨b / 3, by omega⟩
        exact dvd_mul_of_dvd_right ⟨3 * k ^ 2 + 4 * k + 1, by ring⟩ _
    have hq3_ndvd : ¬ (3 : ℤ) ∣ (q : ℤ) := fun h ↦ hq3 (by exact_mod_cast h)
    have hq3_sq : (3 : ℤ) ∣ (q : ℤ) ^ 2 - 1 := by
      rcases (show (q : ℤ) % 3 = 1 ∨ (q : ℤ) % 3 = 2 from by omega) with hq' | hq'
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, (q : ℤ) = 3 * k + 1 := ⟨(q : ℤ) / 3, by omega⟩
        rw [hk]; exact ⟨3 * k ^ 2 + 2 * k, by ring⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, (q : ℤ) = 3 * k + 2 := ⟨(q : ℤ) / 3, by omega⟩
        rw [hk]; exact ⟨3 * k ^ 2 + 4 * k + 1, by ring⟩
    have hid : 6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b =
        3 * (2 * b ^ 5 - 5 * q * b ^ 4 + 3 * q ^ 2 * b ^ 3) +
          q ^ 2 * (b * (b ^ 2 - 1)) - q ^ 2 * b * ((q : ℤ) ^ 2 - 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hb3 _))
      (dvd_mul_of_dvd_right hq3_sq _)
  exact (show IsCoprime (2 : ℤ) 3 from by decide).mul_dvd h2 h3

lemma q3_bernoulli_eval_int (q : ℕ) (hq : 0 < q) (hq_odd : Odd q) (b : ℤ) :
    ((q : ℚ) ^ 3) * (Polynomial.bernoulli 3).eval ((b : ℚ) / q) =
      ((b * (2 * b - q) * (b - q) / 2 : ℤ) : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hm : ((b * (2 * b - q) * (b - q) / 2 : ℤ) : ℚ) * 2 =
      ((b * (2 * b - q) * (b - q) : ℤ) : ℚ) := by
    exact_mod_cast Int.ediv_mul_cancel (two_dvd_bernoulli3_num q hq_odd b)
  rw [eval_bernoulli_three]
  apply mul_right_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  rw [hm]; push_cast; field_simp; ring

lemma q5_bernoulli_eval_int (q : ℕ) (hq : 0 < q) (hq_odd : Odd q) (hq3 : ¬ 3 ∣ q) (b : ℤ) :
    ((q : ℚ) ^ 5) * (Polynomial.bernoulli 5).eval ((b : ℚ) / q) =
      (((6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b) / 6 : ℤ) : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hm : (((6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b) / 6 : ℤ) : ℚ) * 6 =
      (((6 * b ^ 5 - 15 * q * b ^ 4 + 10 * q ^ 2 * b ^ 3 - q ^ 4 * b : ℤ) : ℚ)) := by
    exact_mod_cast Int.ediv_mul_cancel (six_dvd_bernoulli5_num q hq_odd hq3 b)
  rw [eval_bernoulli_five]
  apply mul_right_cancel₀ (by norm_num : (6 : ℚ) ≠ 0)
  rw [hm]; push_cast; field_simp; ring

def bernoulliIntConst (w0 q a : ℕ) : ℤ :=
  if w0 = 3 then (a : ℤ) * (2 * a - q) * (a - q) / 2
  else (6 * (a : ℤ) ^ 5 - 15 * q * (a : ℤ) ^ 4 + 10 * q ^ 2 * (a : ℤ) ^ 3 - q ^ 4 * a) / 6

lemma exists_coprime_bernoulli_weight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hne : q ≠ p) :
    ∃ w0 : ℕ, (w0 = 3 ∨ w0 = 5) ∧ (w0 = 3 → p ≠ 3) ∧
      ∃ a : ℕ, 1 ≤ a ∧ 2 * a < q ∧ ¬ (p : ℤ) ∣ bernoulliIntConst w0 q a := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨3, Or.inl rfl, fun _ ↦ by decide, 2, by omega, by omega, ?_⟩
    have h2 : (2 : ℤ) ∣ (2 : ℤ) * (4 - q) * (2 - q) := two_dvd_bernoulli3_num q hq_odd 2
    simp only [bernoulliIntConst, ↓reduceIte]
    have hq_mod : (q : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hq_odd
    have hval : ((2 : ℕ) : ℤ) * (2 * (2 : ℕ) - q) * ((2 : ℕ) - q) / 2 = (4 - q) * (2 - q) := by
      rw [show ((2 : ℕ) : ℤ) * (2 * (2 : ℕ) - q) * ((2 : ℕ) - q) = 2 * ((4 - q) * (2 - q)) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    rw [hval]
    have h4 : (4 - (q : ℤ)) % 2 = 1 := by omega
    have h2' : (2 - (q : ℤ)) % 2 = 1 := by omega
    intro hdvd
    have h1 : ((4 - (q : ℤ)) * (2 - q)) % 2 = 0 := by simpa using Int.emod_eq_zero_of_dvd hdvd
    have hm : ((4 - (q : ℤ)) * (2 - q)) % 2 = ((4 - (q : ℤ)) % 2 * ((2 - q) % 2)) % 2 :=
      Int.mul_emod _ _ _
    rw [h4, h2', h1] at hm; norm_num at hm
  · by_cases hp3 : p = 3
    · subst hp3
      have hq3 : ¬ 3 ∣ q := fun h ↦ hne ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
      by_cases hq5_eq : q = 5
      · subst hq5_eq
        refine ⟨5, Or.inr rfl, fun h ↦ by omega, 1, by omega, by omega, ?_⟩
        simp only [bernoulliIntConst, show (5 : ℕ) ≠ 3 from by decide, ↓reduceIte]; norm_num
      · by_cases hq7_eq : q = 7
        · subst hq7_eq
          refine ⟨5, Or.inr rfl, fun h ↦ by omega, 1, by omega, by omega, ?_⟩
          simp only [bernoulliIntConst, show (5 : ℕ) ≠ 3 from by decide, ↓reduceIte]; norm_num
        · have hq11 : 11 ≤ q := by
            have := Nat.Prime.eq_two_or_odd hq
            have h9 : q ≠ 9 := fun h9 ↦ hq3 (h9 ▸ by decide)
            omega
          by_cases h1 : (3 : ℤ) ∣ bernoulliIntConst 5 q 1
          · refine ⟨5, Or.inr rfl, fun h ↦ by omega, 4, by omega, by omega, ?_⟩
            intro h4
            have hsub : (3 : ℤ) ∣ bernoulliIntConst 5 q 4 - bernoulliIntConst 5 q 1 := dvd_sub h4 h1
            simp only [bernoulliIntConst, show (5 : ℕ) ≠ 3 from by decide, ↓reduceIte] at hsub
            have hd1 := six_dvd_bernoulli5_num q hq_odd hq3 1
            have hd4 := six_dvd_bernoulli5_num q hq_odd hq3 4
            have h18 : (18 : ℤ) ∣
                (6 * (4 : ℤ) ^ 5 - 15 * q * 4 ^ 4 + 10 * q ^ 2 * 4 ^ 3 - q ^ 4 * 4) -
                  (6 * (1 : ℤ) ^ 5 - 15 * q * 1 ^ 4 + 10 * q ^ 2 * 1 ^ 3 - q ^ 4 * 1) := by
              obtain ⟨k, hk⟩ := hsub
              have hmul := congrArg (6 * ·) hk
              rw [mul_sub, Int.mul_ediv_cancel' (by simpa using hd4),
                Int.mul_ediv_cancel' (by simpa using hd1)] at hmul
              refine ⟨k, ?_⟩; push_cast at hmul; linarith
            have hid : (6 * (4 : ℤ) ^ 5 - 15 * q * 4 ^ 4 + 10 * q ^ 2 * 4 ^ 3 - q ^ 4 * 4) -
                (6 * (1 : ℤ) ^ 5 - 15 * q * 1 ^ 4 + 10 * q ^ 2 * 1 ^ 3 - q ^ 4 * 1) =
                18 * (341 - 212 * q + 35 * q ^ 2) - 3 * q * ((q : ℤ) ^ 3 + 3) := by ring
            have h18q : (18 : ℤ) ∣ 3 * (q : ℤ) * ((q : ℤ) ^ 3 + 3) := by
              rw [hid] at h18
              exact (dvd_sub_right (dvd_mul_right _ _)).mp h18
            have h6q : (6 : ℤ) ∣ (q : ℤ) * ((q : ℤ) ^ 3 + 3) := by
              rcases h18q with ⟨t, ht⟩
              exact ⟨t, by linarith⟩
            have h3_or : (3 : ℤ) ∣ (q : ℤ) * ((q : ℤ) ^ 3 + 3) := dvd_trans (by decide) h6q
            have hp3z : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
            rcases hp3z.dvd_or_dvd h3_or with h3q | h3q3
            · exact hq3 (by exact_mod_cast h3q)
            · have h3q3' : (3 : ℤ) ∣ (q : ℤ) ^ 3 := (dvd_add_left (dvd_refl 3)).mp h3q3
              exact hq3 (by exact_mod_cast hp3z.dvd_of_dvd_pow h3q3')
          · exact ⟨5, Or.inr rfl, fun h ↦ by omega, 1, by omega, by omega, h1⟩
    · have hp5 : 5 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
      by_cases hq5_eq : q = 5
      · subst hq5_eq
        refine ⟨3, Or.inl rfl, fun _ ↦ hp3, 1, by omega, by omega, ?_⟩
        simp only [bernoulliIntConst, ↓reduceIte]
        intro h
        have hd : (p : ℤ) ∣ 6 := by simpa using h
        have hle := Int.le_of_dvd (by decide) hd
        have : p = 5 ∨ p = 6 := by omega
        rcases this with rfl | rfl <;> [exact absurd hd (by decide); exact absurd hp (by decide)]
      · by_cases hq7_eq : q = 7
        · subst hq7_eq
          refine ⟨3, Or.inl rfl, fun _ ↦ hp3, 3, by omega, by omega, ?_⟩
          simp only [bernoulliIntConst, ↓reduceIte]
          intro h
          have hd : (p : ℤ) ∣ 6 := by simpa using h
          have hle := Int.le_of_dvd (by decide) hd
          have : p = 5 ∨ p = 6 := by omega
          rcases this with rfl | rfl <;> [exact absurd hd (by decide); exact absurd hp (by decide)]
        · have hq11 : 11 ≤ q := by
            have := Nat.Prime.eq_two_or_odd hq
            have h9 : q ≠ 9 := fun h9 ↦ hq.not_dvd_one (by
              have : 3 ∣ 9 := by decide
              have : 3 ∣ q := h9 ▸ this
              exact absurd ((hq.eq_one_or_self_of_dvd 3 this).resolve_left (by decide)) (by omega))
            omega
          by_contra! h_all
          have hdiv (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
              (p : ℤ) ∣ (2 * (a : ℤ) - q) ∨ (p : ℤ) ∣ ((a : ℤ) - q) := by
            have hpz := Nat.prime_iff_prime_int.mp hp
            have h2a := h_all 3 (Or.inl rfl) (fun _ ↦ hp3) a ha1 (by omega)
            simp only [bernoulliIntConst, ↓reduceIte] at h2a
            have hd2 := two_dvd_bernoulli3_num q hq_odd a
            have hmul : (p : ℤ) ∣ (a : ℤ) * (2 * a - q) * (a - q) := by
              obtain ⟨k, hk⟩ := h2a
              have hk' := congrArg (2 * ·) hk
              rw [Int.mul_ediv_cancel' hd2] at hk'
              exact ⟨2 * k, by linarith⟩
            have hpa : ¬ (p : ℤ) ∣ (a : ℤ) := fun hd ↦ by
              have hle := Int.le_of_dvd (by omega) hd; omega
            rcases hpz.dvd_or_dvd hmul with h12 | h3
            · exact Or.inl ((hpz.dvd_or_dvd h12).resolve_left hpa)
            · exact Or.inr h3
          have hn (a b : ℕ) (ha : 1 ≤ a) (hb : a < b) (hb3 : b ≤ 3)
              (hpa : (p : ℤ) ∣ (2 * (a : ℤ) - q)) (hpb : (p : ℤ) ∣ (2 * (b : ℤ) - q)) : False := by
            have hd : (p : ℤ) ∣ 2 * ((b : ℤ) - a) := by
              simpa [mul_sub] using dvd_sub hpb hpa
            have hle := Int.le_of_dvd (by omega) hd; omega
          have hm (a b : ℕ) (ha : 1 ≤ a) (hb : a < b) (hb3 : b ≤ 3)
              (hpa : (p : ℤ) ∣ ((a : ℤ) - q)) (hpb : (p : ℤ) ∣ ((b : ℤ) - q)) : False := by
            have hd : (p : ℤ) ∣ ((b : ℤ) - a) := by simpa using dvd_sub hpb hpa
            have hle := Int.le_of_dvd (by omega) hd; omega
          rcases hdiv 1 le_rfl (by omega) with h1 | h1 <;>
          rcases hdiv 2 (by omega) (by omega) with h2 | h2 <;>
          rcases hdiv 3 (by omega) (by omega) with h3 | h3
          · exact hn 1 2 le_rfl (by omega) (by omega) h1 h2
          · exact hn 1 2 le_rfl (by omega) (by omega) h1 h2
          · exact hn 1 3 le_rfl (by omega) (by omega) h1 h3
          · exact hm 2 3 (by omega) (by omega) (by omega) h2 h3
          · exact hn 2 3 (by omega) (by omega) (by omega) h2 h3
          · exact hm 1 3 le_rfl (by omega) (by omega) h1 h3
          · exact hm 1 2 le_rfl (by omega) (by omega) h1 h2
          · exact hm 1 2 le_rfl (by omega) (by omega) h1 h2

end CoprimeWeightAndBernoulli

end Lib.HilbertModularForms.Silliman.DegreeOne
