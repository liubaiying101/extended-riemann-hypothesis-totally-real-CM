module

public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormLarge
import Mathlib.Tactic.Lemma

/-!
# Unified Odd-Weight `p`-Integral Base Modular Forms (`g = 1`)

Combines `p = 2`, `p = 3`, `p ≥ 5` and `evenLevelOneUnitForm` to export:
- `exists_baseOddForm_at_cusp`: for any odd `w ≥ 13` and any cusp `A ∈ SL₂(ℤ)` with `pe ∣ A₁₀`,
  weight-`w` forms `F, Ftr` with `Ftr = F ∣[w] A`, integer `q`-expansions, and `p ∤ coeff 0 Ftr`.
- `exists_nonzero_ratOddForm`: a nonzero weight-`w` form `F` with integer `q`-expansion such that
  `F ∣[w] A` is also a weight-`w` `Γ₁`-form with integer `q`-expansion for every `A` with `pe ∣ A₁₀`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti.ModularForm
  UpperHalfPlane
open scoped MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section UnifiedBaseOdd

private lemma root_dvd_mem {R : Subring ℂ} {a b : ℕ} (hab : a ∣ b)
    (hR : ∀ ζ : ℂ, ζ ^ b = 1 → ζ ∈ R) : ∀ ζ : ℂ, ζ ^ a = 1 → ζ ∈ R := fun ζ hζ ↦ by
  obtain ⟨t, rfl⟩ := hab
  exact hR ζ (by rw [pow_mul, hζ, one_pow])

private lemma evenUnit_mem_integralAtCusps {pe m k : ℕ} [NeZero pe] [NeZero m]
    (hk_ge : 4 ≤ k) (hk_ev : Even k) (R : Subring ℂ) :
    evenLevelOneUnitForm k (Or.inr hk_ge) hk_ev (pe * m) ∈
      integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (k : ℤ) := by
  let a := evenLevelOneA k
  let b := evenLevelOneB k
  let U0 : ModularForm 𝒮ℒ (k : ℤ) :=
    ModularForm.mcast (evenLevelOne_wt k (Or.inr hk_ge) hk_ev) ((E₄.pow a).mul (E₆.pow b))
  obtain ⟨_, hUq⟩ := evenLevelOneUnitForm_qExpansion_int k (Or.inr hk_ge) hk_ev (pe * m)
  exact eq_SL2Z_mem_integralAtCusps _ U0 rfl hUq

private lemma mul_qExpansion_int {pe m w₁ w₂ w : ℕ} [NeZero pe] [NeZero m]
    (hw : (w₁ : ℤ) + (w₂ : ℤ) = (w : ℤ))
    (F₁ : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₁ : ℤ))
    (F₂ : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₂ : ℤ))
    (h₁ : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F₁).coeff n = z)
    (h₂ : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F₂).coeff n = z) :
    ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 (ModularForm.mcast hw (F₁.mul F₂))).coeff n = z := by
  intro n
  let P₁ : PowerSeries ℤ := PowerSeries.mk fun k ↦ (h₁ k).choose
  let P₂ : PowerSeries ℤ := PowerSeries.mk fun k ↦ (h₂ k).choose
  have hP₁ : P₁.map (Int.castRingHom ℂ) = qExpansion 1 F₁ :=
    PowerSeries.ext fun k ↦ by simpa [P₁] using (h₁ k).choose_spec.symm
  have hP₂ : P₂.map (Int.castRingHom ℂ) = qExpansion 1 F₂ :=
    PowerSeries.ext fun k ↦ by simpa [P₂] using (h₂ k).choose_spec.symm
  have hq : qExpansion 1 (ModularForm.mcast hw (F₁.mul F₂)) =
      (P₁ * P₂).map (Int.castRingHom ℂ) := by
    rw [map_mul, hP₁, hP₂]
    change qExpansion 1 (F₁.mul F₂ : ℍ → ℂ) = _
    simpa using ModularForm.qExpansion_mul_coe one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map (pe * m)) F₁ F₂
  refine ⟨(P₁ * P₂).coeff n, ?_⟩
  rw [hq, PowerSeries.coeff_map]; rfl

private lemma mcast_slash {pe m : ℕ} [NeZero pe] [NeZero m]
    {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (f : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) k₁) (A : SL(2, ℤ)) :
    ((ModularForm.mcast hk f : ModularForm _ k₂) : ℍ → ℂ) ∣[k₂] mapGL ℝ A =
      (f : ℍ → ℂ) ∣[k₁] mapGL ℝ A := by
  subst hk; rfl

private lemma mul_slash_evenUnit {pe m w₀ w : ℕ} [NeZero pe] [NeZero m]
    (hdiff_ge : 4 ≤ w - w₀) (hdiff_ev : Even (w - w₀)) (hw : (w₀ : ℤ) + ((w - w₀ : ℕ) : ℤ) = w)
    (F₁ F₂ : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ))
    (A : SL(2, ℤ)) (hF : (F₂ : ℍ → ℂ) = ((F₁ : ℍ → ℂ) ∣[(w₀ : ℤ)] mapGL ℝ A)) :
    let U := evenLevelOneUnitForm (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
    ((ModularForm.mcast hw (F₂.mul U) : ModularForm _ (w : ℤ)) : ℍ → ℂ) =
      ((ModularForm.mcast hw (F₁.mul U) : ModularForm _ (w : ℤ)) : ℍ → ℂ) ∣[(w : ℤ)]
        mapGL ℝ A := by
  intro U
  have hU_sl : ((U : ℍ → ℂ) ∣[((w - w₀ : ℕ) : ℤ)] mapGL ℝ A) = U :=
    evenLevelOneUnitForm_slash (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m) A
  have hmul_sl : (((F₁.mul U : ModularForm _ _) : ℍ → ℂ) ∣[((w₀ : ℤ) + ((w - w₀ : ℕ) : ℤ))]
      mapGL ℝ A) =
    (((F₁ : ℍ → ℂ) ∣[(w₀ : ℤ)] mapGL ℝ A) * ((U : ℍ → ℂ) ∣[((w - w₀ : ℕ) : ℤ)] mapGL ℝ A)) := by
    simpa using ModularForm.mul_slash (w₀ : ℤ) ((w - w₀ : ℕ) : ℤ) (mapGL ℝ A)
      (F₁ : ℍ → ℂ) (U : ℍ → ℂ)
  rw [mcast_slash hw (F₁.mul U) A, hmul_sl, ← hF, hU_sl]
  rfl

private lemma evenUnit_coeff_zero_mul {pe m w₀ w : ℕ} [NeZero pe] [NeZero m]
    (hdiff_ge : 4 ≤ w - w₀) (hdiff_ev : Even (w - w₀)) (hw : (w₀ : ℤ) + ((w - w₀ : ℕ) : ℤ) = w)
    (F₀ : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ)) :
    let U := evenLevelOneUnitForm (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
    (qExpansion 1 (ModularForm.mcast hw (F₀.mul U))).coeff 0 = (qExpansion 1 F₀).coeff 0 := by
  intro U
  obtain ⟨hU0, _⟩ := evenLevelOneUnitForm_qExpansion_int (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
  have hq : qExpansion 1 (ModularForm.mcast hw (F₀.mul U)) = qExpansion 1 F₀ * qExpansion 1 U := by
    change qExpansion 1 (F₀.mul U : ℍ → ℂ) = _
    simpa using ModularForm.qExpansion_mul_coe one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map (pe * m)) F₀ U
  rw [hq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff]
  change (qExpansion 1 F₀).coeff 0 *
    (qExpansion 1 (evenLevelOneUnitForm (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m))).coeff 0 = _
  rw [hU0, mul_one]

theorem exists_baseOddForm_at_cusp {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hpe_p : p ∣ pe) (hp2 : p = 2 → 4 ∣ pe)
    {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (A : SL(2, ℤ)) (hA : (pe : ℤ) ∣ A 1 0) :
    ∃ (F Ftr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)),
      (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) ∧
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
        F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ) ∧
        Ftr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) ∧
      ∃ z0 : ℤ, ¬ (p : ℤ) ∣ z0 ∧ (qExpansion 1 Ftr).coeff 0 = (z0 : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hdvd4 : 4 ∣ 12 * p * (p - 1) :=
    ⟨3 * p * (p - 1), by ring⟩
  have hdvd3 : 3 ∣ 12 * p * (p - 1) :=
    ⟨4 * p * (p - 1), by ring⟩
  have hdvdp : p ∣ 12 * p * (p - 1) := ⟨12 * (p - 1), by ring⟩
  have hdvdq : (p - 1) ∣ 12 * p * (p - 1) := ⟨12 * p, by ring⟩
  have build_of_base : ∀ (w₀ : ℕ), Odd w₀ → 4 ≤ w - w₀ →
      ∀ (F0 F0tr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ)),
      (F0tr : ℍ → ℂ) = ((F0 : ℍ → ℂ) ∣[(w₀ : ℤ)] mapGL ℝ A) →
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F0).coeff n = z) →
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F0tr).coeff n = z) →
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
        F0 ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ) ∧
        F0tr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ)) →
      (∃ z0 : ℤ, ¬ (p : ℤ) ∣ z0 ∧ (qExpansion 1 F0tr).coeff 0 = (z0 : ℂ)) →
      ∃ (F Ftr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)),
        (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) ∧
        (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
        (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z) ∧
        (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
          F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ) ∧
          Ftr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) ∧
        ∃ z0 : ℤ, ¬ (p : ℤ) ∣ z0 ∧ (qExpansion 1 Ftr).coeff 0 = (z0 : ℂ) := by
    intro w₀ hw₀_odd hdiff_ge F0 F0tr hF0_sl hF0_q hF0tr_q hF0_int ⟨z0, hz0_ndvd, hz0⟩
    have hdiff_ev : Even (w - w₀) := Nat.even_iff.mpr (by
      have h1 := Nat.odd_iff.mp hw_odd; have h2 := Nat.odd_iff.mp hw₀_odd; omega)
    let U := evenLevelOneUnitForm (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
    obtain ⟨_, hUq⟩ := evenLevelOneUnitForm_qExpansion_int (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
    have hw_eq : (w₀ : ℤ) + ((w - w₀ : ℕ) : ℤ) = (w : ℤ) := by omega
    refine ⟨ModularForm.mcast hw_eq (F0.mul U), ModularForm.mcast hw_eq (F0tr.mul U),
      mul_slash_evenUnit hdiff_ge hdiff_ev hw_eq F0 F0tr A hF0_sl,
      mul_qExpansion_int hw_eq F0 U hF0_q hUq,
      mul_qExpansion_int hw_eq F0tr U hF0tr_q hUq,
      fun R hR ↦ ⟨(mcast_mem_integralAtCusps_iff hw_eq _).mpr
        (mul_mem_integralAtCusps (hF0_int R hR).1 (evenUnit_mem_integralAtCusps hdiff_ge hdiff_ev R)),
        (mcast_mem_integralAtCusps_iff hw_eq _).mpr
        (mul_mem_integralAtCusps (hF0_int R hR).2 (evenUnit_mem_integralAtCusps hdiff_ge hdiff_ev R))⟩,
      z0, hz0_ndvd, ?_⟩
    rw [evenUnit_coeff_zero_mul hdiff_ge hdiff_ev hw_eq F0tr, hz0]
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    obtain ⟨F0, hq1, _, h0int, hA_ex⟩ := baseForm_p2 (m := m) (hp2 rfl)
    obtain ⟨F0tr, hsl, hq2, h0, h0tr_int⟩ := hA_ex A hA
    refine build_of_base 3 (by decide) (by omega) F0 F0tr hsl hq1 hq2
      (fun R hR ↦ ⟨h0int R (root_dvd_mem hdvd4 hR), h0tr_int R (root_dvd_mem hdvd4 hR)⟩) ?_
    rcases h0 with h0 | h0
    · exact ⟨1, by decide, by simpa using h0⟩
    · exact ⟨-1, by decide, by simpa using h0⟩
  · by_cases hp3_eq : p = 3
    · subst hp3_eq
      obtain ⟨F0, hq1, _, h0int, hA_ex⟩ := baseForm_p3 (m := m) hpe_p
      obtain ⟨F0tr, hsl, hq2, h0, h0tr_int⟩ := hA_ex A hA
      refine build_of_base 5 (by decide) (by omega) F0 F0tr hsl hq1 hq2
        (fun R hR ↦ ⟨h0int R (root_dvd_mem hdvd3 hR), h0tr_int R (root_dvd_mem hdvd3 hR)⟩) ?_
      rcases h0 with h0 | h0
      · exact ⟨1, by decide, by simpa using h0⟩
      · exact ⟨-1, by decide, by simpa using h0⟩
    · have hp5 : 5 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
      obtain ⟨F0tr, hq2, ⟨z0, hz0, hz0_eq⟩, h0tr_int, hA_ex⟩ := baseForm_largePrime (m := m) hp5 hpe_p
      obtain ⟨F0, hsl, hq1, h0int⟩ := hA_ex A hA
      exact build_of_base 3 (by decide) (by omega) F0 F0tr hsl hq1 hq2
        (fun R hR ↦ ⟨h0int R (root_dvd_mem hdvdp hR) (root_dvd_mem hdvdq hR),
          h0tr_int R (root_dvd_mem hdvdp hR) (root_dvd_mem hdvdq hR)⟩)
        ⟨z0, hz0, hz0_eq⟩

theorem exists_nonzero_ratOddForm {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hpe_p : p ∣ pe) (hp2 : p = 2 → 4 ∣ pe)
    {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w) :
    ∃ F : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ),
      F ≠ 0 ∧ (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
        F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) ∧
      ∀ (A : SL(2, ℤ)), (pe : ℤ) ∣ A 1 0 →
        ∃ FA : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ),
          (FA : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) ∧
          (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 FA).coeff n = z) ∧
          (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
            FA ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hdvd4 : 4 ∣ 12 * p * (p - 1) := ⟨3 * p * (p - 1), by ring⟩
  have hdvd3 : 3 ∣ 12 * p * (p - 1) := ⟨4 * p * (p - 1), by ring⟩
  have hdvdp : p ∣ 12 * p * (p - 1) := ⟨12 * (p - 1), by ring⟩
  have hdvdq : (p - 1) ∣ 12 * p * (p - 1) := ⟨12 * p, by ring⟩
  have build_ref : ∀ (w₀ : ℕ), Odd w₀ → 4 ≤ w - w₀ →
      ∀ F0 : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ),
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F0).coeff n = z) →
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
        F0 ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ)) →
      (∃ z0 : ℤ, ¬ (p : ℤ) ∣ z0 ∧ (qExpansion 1 F0).coeff 0 = (z0 : ℂ)) →
      (∀ A : SL(2, ℤ), (pe : ℤ) ∣ A 1 0 →
        ∃ FA0 : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ),
          (FA0 : ℍ → ℂ) = ((F0 : ℍ → ℂ) ∣[(w₀ : ℤ)] mapGL ℝ A) ∧
          (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 FA0).coeff n = z) ∧
          (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
            FA0 ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w₀ : ℤ))) →
      ∃ F : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ),
        F ≠ 0 ∧ (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
        (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
          F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) ∧
        ∀ (A : SL(2, ℤ)), (pe : ℤ) ∣ A 1 0 →
          ∃ FA : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ),
            (FA : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) ∧
            (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 FA).coeff n = z) ∧
            (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
              FA ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) := by
    intro w₀ hw₀_odd hdiff_ge F0 hF0_q hF0_int ⟨z0, hz0_ndvd, hz0⟩ hA0
    have hdiff_ev : Even (w - w₀) := Nat.even_iff.mpr (by
      have h1 := Nat.odd_iff.mp hw_odd; have h2 := Nat.odd_iff.mp hw₀_odd; omega)
    let U := evenLevelOneUnitForm (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
    obtain ⟨_, hUq⟩ := evenLevelOneUnitForm_qExpansion_int (w - w₀) (Or.inr hdiff_ge) hdiff_ev (pe * m)
    have hw_eq : (w₀ : ℤ) + ((w - w₀ : ℕ) : ℤ) = (w : ℤ) := by omega
    let F := ModularForm.mcast hw_eq (F0.mul U)
    refine ⟨F, fun h0 ↦ ?_, mul_qExpansion_int hw_eq F0 U hF0_q hUq,
      (fun R hR ↦ (mcast_mem_integralAtCusps_iff hw_eq _).mpr
        (mul_mem_integralAtCusps (hF0_int R hR) (evenUnit_mem_integralAtCusps hdiff_ge hdiff_ev R))),
      fun A hA ↦ ?_⟩
    · have hq0 : (qExpansion 1 F).coeff 0 = 0 := by
        have hF0coe : (F : ℍ → ℂ) = 0 := by ext τ; simp [h0]
        rw [hF0coe, UpperHalfPlane.qExpansion_zero, map_zero]
      rw [evenUnit_coeff_zero_mul hdiff_ge hdiff_ev hw_eq F0, hz0] at hq0
      have hz00 : z0 = 0 := by exact_mod_cast hq0
      exact hz0_ndvd (hz00 ▸ dvd_zero _)
    · obtain ⟨FA0, hFA0_sl, hFA0_q, hFA0_int⟩ := hA0 A hA
      exact ⟨ModularForm.mcast hw_eq (FA0.mul U),
        mul_slash_evenUnit hdiff_ge hdiff_ev hw_eq F0 FA0 A hFA0_sl,
        mul_qExpansion_int hw_eq FA0 U hFA0_q hUq,
        fun R hR ↦ (mcast_mem_integralAtCusps_iff hw_eq _).mpr
          (mul_mem_integralAtCusps (hFA0_int R hR) (evenUnit_mem_integralAtCusps hdiff_ge hdiff_ev R))⟩
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    obtain ⟨F0, hq1, h0, h0int, hA_ex⟩ := baseForm_p2 (m := m) (hp2 rfl)
    exact build_ref 3 (by decide) (by omega) F0 hq1 (fun R hR ↦ h0int R (root_dvd_mem hdvd4 hR))
      ⟨1, by decide, by simpa using h0⟩ fun A hA ↦ by
      obtain ⟨Ftr, hsl, hq2, _, htr_int⟩ := hA_ex A hA
      exact ⟨Ftr, hsl, hq2, fun R hR ↦ htr_int R (root_dvd_mem hdvd4 hR)⟩
  · by_cases hp3_eq : p = 3
    · subst hp3_eq
      obtain ⟨F0, hq1, h0, h0int, hA_ex⟩ := baseForm_p3 (m := m) hpe_p
      exact build_ref 5 (by decide) (by omega) F0 hq1 (fun R hR ↦ h0int R (root_dvd_mem hdvd3 hR))
        ⟨1, by decide, by simpa using h0⟩ fun A hA ↦ by
        obtain ⟨Ftr, hsl, hq2, _, htr_int⟩ := hA_ex A hA
        exact ⟨Ftr, hsl, hq2, fun R hR ↦ htr_int R (root_dvd_mem hdvd3 hR)⟩
    · have hp5 : 5 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
      obtain ⟨F0, hq1, ⟨z0, hz0, hz0_eq⟩, h0int, hA_ex⟩ := baseForm_largePrime (m := m) hp5 hpe_p
      refine build_ref 3 (by decide) (by omega) F0 hq1
        (fun R hR ↦ h0int R (root_dvd_mem hdvdp hR) (root_dvd_mem hdvdq hR))
        ⟨z0, hz0, hz0_eq⟩ fun A hA ↦ ?_
      have hAinv10 : (pe : ℤ) ∣ (A⁻¹ : SL(2, ℤ)) 1 0 := by
        have hinv : (A⁻¹ : SL(2, ℤ)) 1 0 = - A 1 0 := by
          simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
        rw [hinv]; exact dvd_neg.mpr hA
      obtain ⟨FA0, hsl_inv, hFA0_q, hFA0_int⟩ := hA_ex A⁻¹ hAinv10
      refine ⟨FA0, ?_, hFA0_q, fun R hR ↦ hFA0_int R (root_dvd_mem hdvdp hR) (root_dvd_mem hdvdq hR)⟩
      calc (FA0 : ℍ → ℂ) = ((FA0 : ℍ → ℂ) ∣[(3 : ℤ)] ((mapGL ℝ A⁻¹) * (mapGL ℝ A))) := by
            rw [← map_mul, inv_mul_cancel, map_one, SlashAction.slash_one]
        _ = (((FA0 : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A⁻¹) ∣[(3 : ℤ)] mapGL ℝ A) :=
            SlashAction.slash_mul (3 : ℤ) _ _ (FA0 : ℍ → ℂ)
        _ = ((F0 : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A) := by rw [← hsl_inv]

end UnifiedBaseOdd

end Lib.HilbertModularForms.Silliman.DegreeOne
