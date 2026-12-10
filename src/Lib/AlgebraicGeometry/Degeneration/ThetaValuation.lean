module

public import Lib.AlgebraicGeometry.Degeneration.ThetaValuationBase
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Valuation of Theta Functions at 2-Torsion Points and Cusps

Exact rigidified 2-torsion valuation and unique dominant mode bounds (`rigidTwoVal`), mod-2 coset
classification `Y / Y^2 → (Fin g → ZMod 2)` and charpoly dominance `norm_E0_eq` in all residue
characteristics (including `p = 2`), strict decay at odd cusps, unit-congruence at even cusps,
and Heisenberg shift invariance of the quadratic valuation bound.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers

private lemma finite_quotient_of_le {G : Type*} [AddCommGroup G] {H₁ H₂ : AddSubgroup G}
    (h12 : H₁ ≤ H₂) (hfin : Finite (G ⧸ H₁)) : Finite (G ⧸ H₂) :=
  Finite.of_surjective (QuotientAddGroup.lift H₁ (QuotientAddGroup.mk' H₂) fun _ hx ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (h12 hx))
    fun q ↦ let ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q; ⟨QuotientAddGroup.mk x, by rw [← hx]; rfl⟩
private lemma odd_quotient_two_smul_mem {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hfin : Finite (G ⧸ H)) (hodd : Odd (Nat.card (G ⧸ H))) {x : G} (hx : 2 • x ∈ H) : x ∈ H := by
  have := Fintype.ofFinite (G ⧸ H); let q : G ⧸ H := QuotientAddGroup.mk x
  have h2q : (2 : ℕ) • q = 0 := by rw [← QuotientAddGroup.mk_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  have hdvdC : addOrderOf q ∣ Fintype.card (G ⧸ H) := addOrderOf_dvd_card
  rcases (Nat.dvd_prime Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero h2q) with h1 | h2
  · have hq0 : q = 0 := by simpa [h1] using addOrderOf_nsmul_eq_zero q
    exact (QuotientAddGroup.eq_zero_iff x).mp hq0
  · rw [h2, ← Nat.card_eq_fintype_card] at hdvdC; exact absurd (even_iff_two_dvd.mpr hdvdC) (Nat.not_even_iff_odd.mpr hodd)
private lemma norm_pow_four_sub_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {u v : K} {M : ℝ}
    (hM : 0 < M) (huv : ‖u - v‖ < M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖u ^ 4 - v ^ 4‖ < M ^ 4 := by
  have hle : ∀ a b : ℕ, a + b = 3 → ‖u ^ a * v ^ b‖ ≤ M ^ 3 := fun a b hab ↦ by
    rw [norm_mul, norm_pow, norm_pow, ← hab, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu a) (pow_le_pow_left₀ (norm_nonneg _) hv b) (pow_nonneg (norm_nonneg _) b) (pow_nonneg hM.le a)
  have h3 : ‖u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3‖ ≤ M ^ 3 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le ((IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans <| max_le (by simpa using hle 3 0 rfl) (by simpa using hle 2 1 rfl)) (by simpa using hle 1 2 rfl)) (by simpa using hle 0 3 rfl)
  rw [show u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) by ring, norm_mul, show M ^ 4 = M * M ^ 3 by ring]
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right huv (pow_pos hM 3))
private lemma prod_le_pow_card' {ι K : Type*} [NormedField K] (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∏ i ∈ s, f i‖ ≤ M ^ s.card := by
  classical
  rw [norm_prod]; induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self _ _)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM
private lemma norm_prod_sub_prod_lt {ι K : Type*} [NormedField K] [IsUltrametricDist K] (s : Finset ι) (f g : ι → K) {M : ℝ}
    (hM : 0 < M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) (hfg : ∀ i ∈ s, ‖f i - g i‖ < M) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    have hts : ∀ i ∈ t, i ∈ insert a t := fun i hi ↦ Finset.mem_insert_of_mem hi
    rw [show f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i = (f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (prod_le_pow_card' t f hM.le fun i hi ↦ hf i (hts i hi)) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (hfg a (Finset.mem_insert_self _ _)) (pow_pos hM _))
    · rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hg a (Finset.mem_insert_self _ _)) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (ih (fun i hi ↦ hf i (hts i hi)) (fun i hi ↦ hg i (hts i hi)) (fun i hi ↦ hfg i (hts i hi))) hM)
private lemma norm_sub_lt_of_sub_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {a b c : K} {B : ℝ}
    (ha : ‖a - c‖ < B) (hb : ‖b - c‖ < B) : ‖a - b‖ < B := by
  rw [show a - b = (a - c) + (-(b - c)) by ring]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rw [norm_neg]; exact hb))
end Helpers

namespace EntireAutomorphyFactor

section TwoTorsionValuation
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple) (χ₀ : Fin g → ℤ)
  (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {L₀ : AddSubgroup (Fin g → ℤ)}
  (hL₀_pol : a.polRange ≤ L₀) (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀)))
  (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀) (C₀ : ℝ)

private lemma valQuadExt_pos_of_two_smul {m χ : Fin g → ℤ} (h : 2 • m + χ ≠ 0) :
    0 < a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ i : ℝ)) := by
  refine lt_of_le_of_ne (a.valQuadExt_nonneg ha _) (Ne.symm fun h0 ↦ h (funext fun i ↦ ?_))
  have hi : (m i : ℝ) + (1 / 2 : ℝ) * (χ i : ℝ) = 0 := congrFun ((a.valQuadExt_eq_zero_iff ha _).mp h0) i
  exact Int.cast_injective (α := ℝ) (by simp only [Pi.add_apply, two_nsmul, Int.cast_add, Pi.zero_apply, Int.cast_zero]; linarith)

private lemma term_norm_twoTorsion (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {θ : EntireLaurent K g}
    (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x : Fin g → Kˣ} {y_δ : Y} (hx2 : x ^ 2 = y_δ.1) (m : Fin g → ℤ) :
    let M_x := Real.exp (-C₀ - (1 / 4 : ℝ) * Real.log ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖)
    (m - χ_star ∈ L₀ → ‖θ.coeff m * (evalChar m x).val‖ =
      M_x * Real.exp (-(1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ)))) ∧
    (2 • m + χ₀ + a.φ y_δ ≠ 0 → ‖θ.coeff m * (evalChar m x).val‖ < M_x) ∧ ‖θ.coeff m * (evalChar m x).val‖ ≤ M_x := by
  intro M_x
  have hchar : ‖(evalChar m x).val‖ = Real.exp (-(∑ i : Fin g, (m i : ℝ) * logNorm x i)) := by
    rw [← neg_log_norm_evalChar, neg_neg, Real.exp_log (norm_pos_iff.mpr (evalChar m x).ne_zero)]
  have heq : m - χ_star ∈ L₀ → ‖θ.coeff m * (evalChar m x).val‖ =
      M_x * Real.exp (-(1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ))) := fun hm ↦ by
    rw [norm_mul, hθ_val m hm, hchar, ← Real.exp_add, ← Real.exp_add]; congr 1
    linarith [a.valQuadExt_complete_square_twoTorsion ha m χ₀ hsym hx2]
  refine ⟨heq, fun hne ↦ ?_, ?_⟩
  · by_cases hm : m - χ_star ∈ L₀
    · rw [heq hm]; refine mul_lt_of_lt_one_right (Real.exp_pos _) (Real.exp_lt_one_iff.mpr ?_)
      have hpos := valQuadExt_pos_of_two_smul ha (m := m) (χ := χ₀ + a.φ y_δ) (by rwa [← add_assoc])
      rw [show (fun i : Fin g ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ)) = fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * ((χ₀ + a.φ y_δ) i : ℝ) by ext i; simp; ring]; linarith
    · simp [hθ_supp m hm]; exact Real.exp_pos _
  · by_cases hm : m - χ_star ∈ L₀
    · rw [heq hm]; exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [a.valQuadExt_nonneg ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ))]))
    · simp [hθ_supp m hm]; exact (Real.exp_pos _).le
private lemma M_x_pow_four_mul {x : Fin g → Kˣ} {y_δ : Y} :
    Real.exp (-C₀ - (1 / 4 : ℝ) * Real.log ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖) ^ 4 * ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖ = Real.exp (-4 * C₀) := by
  let D := ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖
  have hD : 0 < D := norm_pos_iff.mpr (mul_ne_zero (evalChar χ₀ x).ne_zero (a.d y_δ).ne_zero)
  rw [← Real.exp_natCast_mul, show (4 : ℕ) * (-C₀ - (1 / 4 : ℝ) * Real.log D) = -4 * C₀ + -Real.log D by norm_num; ring, Real.exp_add, Real.exp_neg, Real.exp_log hD, mul_assoc, inv_mul_cancel₀ hD.ne', mul_one]
include ha hsym in
theorem norm_rigidTwoVal_le {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x : Fin g → Kˣ} {y_δ : Y} (hx2 : x ^ 2 = y_δ.1) : ‖a.rigidTwoVal χ₀ θ x y_δ‖ ≤ Real.exp (-4 * C₀) := by
  have hle := EntireLaurent.norm_eval_le_of_forall_le x θ (Real.exp_pos _).le fun m ↦ (term_norm_twoTorsion ha χ₀ χ_star C₀ hsym hθ_supp hθ_val hx2 m).2.2
  rw [rigidTwoVal, norm_mul, norm_pow, ← M_x_pow_four_mul χ₀ C₀ (x := x) (y_δ := y_δ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) (norm_nonneg _)
include ha hsym in
theorem norm_rigidTwoVal_lt_of_not_even {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x : Fin g → Kˣ} {y_δ : Y} (hx2 : x ^ 2 = y_δ.1) (hnot : ¬ ∃ m₀ : Fin g → ℤ, 2 • m₀ + χ₀ + a.φ y_δ = 0) :
    ‖a.rigidTwoVal χ₀ θ x y_δ‖ < Real.exp (-4 * C₀) := by
  have hlt := EntireLaurent.norm_eval_lt_of_forall_lt x θ (Real.exp_pos _) fun m ↦ (term_norm_twoTorsion ha χ₀ χ_star C₀ hsym hθ_supp hθ_val hx2 m).2.1 fun h0 ↦ hnot ⟨m, h0⟩
  rw [rigidTwoVal, norm_mul, norm_pow, ← M_x_pow_four_mul χ₀ C₀ (x := x) (y_δ := y_δ)]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)) (norm_pos_iff.mpr (mul_ne_zero (evalChar χ₀ x).ne_zero (a.d y_δ).ne_zero))

include ha hL₀_pol hL₀_odd hχ_star in
theorem mem_of_two_smul_add_eq_zero {m₀ : Fin g → ℤ} {y_δ : Y} (hm₀ : 2 • m₀ + χ₀ + a.φ y_δ = 0) : m₀ - χ_star ∈ L₀ := by
  refine odd_quotient_two_smul_mem (finite_quotient_of_le hL₀_pol (a.finite_quotient_polRange ha.1 ha.2.1)) hL₀_odd ?_
  rw [show 2 • (m₀ - χ_star) = -(2 • χ_star + χ₀) - a.φ y_δ by
    ext i; have hi := congrFun hm₀ i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, two_nsmul, Pi.zero_apply, Pi.neg_apply] at hi ⊢; omega]
  exact L₀.sub_mem (L₀.neg_mem hχ_star) (hL₀_pol ⟨y_δ, rfl⟩)
include ha hsym hL₀_pol hL₀_odd hχ_star in
theorem norm_rigidTwoVal_sub_dominant_lt {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x : Fin g → Kˣ} {y_δ : Y} (hx2 : x ^ 2 = y_δ.1) {m₀ : Fin g → ℤ} (hm₀ : 2 • m₀ + χ₀ + a.φ y_δ = 0) :
    ‖a.rigidTwoVal χ₀ θ x y_δ - (θ.coeff m₀ * (evalChar m₀ x).val) ^ 4 * ((evalChar χ₀ x).val * (a.d y_δ : K))‖ < Real.exp (-4 * C₀) ∧
      ‖a.rigidTwoVal χ₀ θ x y_δ‖ = Real.exp (-4 * C₀) := by
  let M_x := Real.exp (-C₀ - (1 / 4 : ℝ) * Real.log ‖(evalChar χ₀ x).val * (a.d y_δ : K)‖)
  have hm₀_norm : ‖θ.coeff m₀ * (evalChar m₀ x).val‖ = M_x := by
    rw [(term_norm_twoTorsion ha χ₀ χ_star C₀ hsym hθ_supp hθ_val hx2 m₀).1
      (mem_of_two_smul_add_eq_zero ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star hm₀)]
    have h0 : (fun i : Fin g ↦ (m₀ i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) + (1 / 2 : ℝ) * (a.φ y_δ i : ℝ)) = 0 := by
      ext i; have hi : (2 : ℝ) * (m₀ i : ℝ) + (χ₀ i : ℝ) + (a.φ y_δ i : ℝ) = 0 := by exact_mod_cast (by simpa [two_nsmul] using congrFun hm₀ i : 2 * m₀ i + χ₀ i + a.φ y_δ i = 0)
      simp only [Pi.zero_apply]; linarith
    rw [h0, valQuadExt, a.valBilinExt_zero_left]; simp [M_x]
  have hother : ∀ m ≠ m₀, ‖θ.coeff m * (evalChar m x).val‖ < M_x := fun m hm ↦
    (term_norm_twoTorsion ha χ₀ χ_star C₀ hsym hθ_supp hθ_val hx2 m).2.1 fun h0 ↦ hm <| by ext i; have h1 := congrFun h0 i; have h2 := congrFun hm₀ i; simp at h1 h2; omega
  obtain ⟨hsub, heq⟩ := EntireLaurent.norm_eval_sub_dominant_lt x θ (Real.exp_pos _) hm₀_norm hother
  refine ⟨?_, by rw [rigidTwoVal, norm_mul, norm_pow, heq, M_x_pow_four_mul]⟩
  rw [rigidTwoVal, ← sub_mul, norm_mul, ← M_x_pow_four_mul χ₀ C₀ (x := x) (y_δ := y_δ)]
  exact mul_lt_mul_of_pos_right (norm_pow_four_sub_lt (Real.exp_pos _) hsub heq.le hm₀_norm.le)
    (norm_pos_iff.mpr (mul_ne_zero (evalChar χ₀ x).ne_zero (a.d y_δ).ne_zero))
end TwoTorsionValuation

section ModTwoCoset
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple) (hpol_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ a.polRange)))

/-- Subgroup `Y^2 ≤ Y` of squares in the period lattice. -/
def twoCosetSubgroup (Y : Subgroup (Fin g → Kˣ)) : Subgroup Y where
  carrier := {y | ∃ z : Y, y = z ^ 2}
  mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, (mul_pow z₁ z₂ 2).symm⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, by group⟩

private lemma two_smul_add_eq_zero_iff_zmod (χ₁ χ₂ : Fin g → ℤ) :
    (∃ m : Fin g → ℤ, 2 • m + χ₁ + χ₂ = 0) ↔ ∀ i : Fin g, (χ₁ i : ZMod 2) + (χ₂ i : ZMod 2) = 0 := by
  constructor
  · rintro ⟨m, hm⟩ i
    have hcast : ((2 * m i + χ₁ i + χ₂ i : ℤ) : ZMod 2) = 0 := by rw [show 2 * m i + χ₁ i + χ₂ i = 0 by simpa [two_nsmul] using congrFun hm i]; simp
    push_cast at hcast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul, zero_add] at hcast; exact hcast
  · intro h; refine ⟨fun i ↦ -((χ₁ i + χ₂ i) / 2), funext fun i ↦ ?_⟩
    have hdvd : (2 : ℤ) ∣ (χ₁ i + χ₂ i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact h i)
    simp only [Pi.add_apply, two_nsmul, Pi.zero_apply]; omega

include ha hpol_odd in
theorem phi_mod_two_mem_zpow_iff (y : Y) : (∀ i : Fin g, (a.φ y i : ZMod 2) = 0) ↔ y ∈ twoCosetSubgroup Y := by
  constructor
  · intro h
    have hdvd : ∀ i : Fin g, (2 : ℤ) ∣ a.φ y i := fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h i)
    let w : Fin g → ℤ := fun i ↦ a.φ y i / 2
    have h2w : 2 • w = a.φ y := funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
    obtain ⟨z, hz⟩ := odd_quotient_two_smul_mem (a.finite_quotient_polRange ha.1 ha.2.1) hpol_odd (by rw [h2w]; exact ⟨y, rfl⟩)
    exact ⟨z, ha.2.1 (by rw [sq, a.φ_mul, ← two_nsmul, hz, h2w])⟩
  · rintro ⟨z, rfl⟩ i; rw [sq, a.φ_mul, Pi.add_apply, ← two_mul]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨a.φ z i, rfl⟩
include ha hpol_odd in
theorem phi_mod_two_surjective (v : Fin g → ZMod 2) : ∃ y : Y, ∀ i : Fin g, (a.φ y i : ZMod 2) = v i := by
  have := a.finite_quotient_polRange ha.1 ha.2.1; have := Fintype.ofFinite ((Fin g → ℤ) ⧸ a.polRange)
  let N := Nat.card ((Fin g → ℤ) ⧸ a.polRange); let χ : Fin g → ℤ := fun i ↦ ((v i).val : ℤ)
  have hNmem : (N : ℤ) • χ ∈ a.polRange := by
    have hq : N • QuotientAddGroup.mk χ = (0 : (Fin g → ℤ) ⧸ a.polRange) :=
      (addOrderOf_dvd_iff_nsmul_eq_zero).mp (by simpa [N, Nat.card_eq_fintype_card] using addOrderOf_dvd_card (x := QuotientAddGroup.mk χ))
    rw [← QuotientAddGroup.mk_nsmul] at hq; simpa using (QuotientAddGroup.eq_zero_iff _).mp hq
  obtain ⟨y, hy⟩ := hNmem; refine ⟨y, fun i ↦ ?_⟩
  have hi : (a.φ y i : ZMod 2) = (N : ZMod 2) * v i := by simpa [χ] using congrArg (Int.cast : ℤ → ZMod 2) (congrFun hy i)
  have hN1 : (N : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hpol_odd; change ((N : ℤ) : ZMod 2) = 1
    rw [show (N : ℤ) = 2 * k + 1 by exact_mod_cast hk]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul, zero_add]
  rw [hi, hN1, one_mul]
include ha hpol_odd in
theorem existsUnique_mod_two_coset (χ₀ : Fin g → ℤ) :
    ∃! q₀ : Y ⧸ twoCosetSubgroup Y, ∀ y : Y, (∃ m₀ : Fin g → ℤ, 2 • m₀ + χ₀ + a.φ y = 0) ↔ QuotientGroup.mk y = q₀ := by
  obtain ⟨y₀, hy₀⟩ := phi_mod_two_surjective ha hpol_odd (fun i ↦ -(χ₀ i : ZMod 2))
  refine ⟨QuotientGroup.mk y₀, fun y ↦ ?_, fun q hq ↦ ?_⟩
  · rw [two_smul_add_eq_zero_iff_zmod, QuotientGroup.eq, ← Subgroup.inv_mem_iff, show (y⁻¹ * y₀)⁻¹ = y₀⁻¹ * y by group, ← phi_mod_two_mem_zpow_iff ha hpol_odd]
    exact forall_congr' fun i ↦ by rw [a.φ_mul, a.φ_inv, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, hy₀ i]; constructor <;> intro h <;> linear_combination h
  · obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q
    rw [← hy, eq_comm, QuotientGroup.eq, ← phi_mod_two_mem_zpow_iff ha hpol_odd]
    have hy_ev := (two_smul_add_eq_zero_iff_zmod χ₀ (a.φ y)).mp ((hq y).mpr hy)
    intro i; rw [a.φ_mul, a.φ_inv, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, hy₀ i]; linear_combination hy_ev i
include ha in
theorem norm_E0_eq (χ₀ : Fin g → ℤ) (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {L₀ : AddSubgroup (Fin g → ℤ)}
    (hL₀_pol : a.polRange ≤ L₀) (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀))) (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀) (C₀ : ℝ)
    {ι : Type*} [Fintype ι] (x_of : ι → (Fin g → Kˣ)) (y_of : ι → Y) (hx2 : ∀ δ, (x_of δ) ^ 2 = (y_of δ).1)
    (S_dom : Finset ι) (hS_card : S_dom.card = 2 ^ g) (hS_dom : ∀ δ, δ ∈ S_dom ↔ ∃ m₀ : Fin g → ℤ, 2 • m₀ + χ₀ + a.φ (y_of δ) = 0)
    {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) :
    let v : ι → K := fun δ ↦ a.rigidTwoVal χ₀ θ (x_of δ) (y_of δ)
    let E₀ := (∏ δ : ι, (Polynomial.X - Polynomial.C (v δ))).coeff (Fintype.card ι - 2 ^ g)
    ‖(-1 : K) ^ (2 ^ g) * E₀ - ∏ δ ∈ S_dom, v δ‖ < Real.exp (-4 * (2 ^ g : ℝ) * C₀) ∧ ‖E₀‖ = Real.exp (-4 * (2 ^ g : ℝ) * C₀) := by
  intro v E₀
  have hdom := coeff_prod_X_sub_C_unique_dominant v S_dom hS_card (Real.exp_pos (-4 * C₀))
    (fun δ hδ ↦ (norm_rigidTwoVal_sub_dominant_lt ha χ₀ hsym hL₀_pol hL₀_odd χ_star hχ_star C₀ hθ_supp hθ_val (hx2 δ) ((hS_dom δ).mp hδ).choose_spec).2)
    (fun δ hδ ↦ norm_rigidTwoVal_lt_of_not_even ha χ₀ hsym χ_star C₀ hθ_supp hθ_val (hx2 δ) ((hS_dom δ).not.mp hδ))
  rwa [show Real.exp (-4 * C₀) ^ (2 ^ g) = Real.exp (-4 * (2 ^ g : ℝ) * C₀) by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring] at hdom
end ModTwoCoset

section CuspsAndHeisenberg
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple) (χ₀ : Fin g → ℤ)

private lemma even_cusp_eval_one_aux (C₀ : ℝ) {μ : Fin g → ℤ} (hμ : χ₀ = 2 • μ) {L₀ : AddSubgroup (Fin g → ℤ)}
    {χ_star' : Fin g → ℤ} (hmem : -μ - χ_star' ∈ L₀) {f : EntireLaurent K g} (hf_supp : ∀ m, m - χ_star' ∉ L₀ → f.coeff m = 0)
    (hf_val : ∀ m, m - χ_star' ∈ L₀ → ‖f.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) :
    ‖EntireLaurent.eval (L := K) 1 f - f.coeff (-μ)‖ < Real.exp (-C₀) ∧ ‖EntireLaurent.eval (L := K) 1 f‖ = Real.exp (-C₀) := by
  have hmain : ‖f.coeff (-μ) * (evalChar (-μ) (1 : Fin g → Kˣ)).val‖ = Real.exp (-C₀) := by
    simp only [evalChar_one, Units.val_one, mul_one, hf_val (-μ) hmem]
    rw [show (fun i : Fin g ↦ ((-μ) i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)) = 0 by ext i; simp [hμ]]; simp [valQuadExt]
  have hother : ∀ m ≠ -μ, ‖f.coeff m * (evalChar m (1 : Fin g → Kˣ)).val‖ < Real.exp (-C₀) := fun m hm ↦ by
    simp only [evalChar_one, Units.val_one, mul_one]; by_cases hmm : m - χ_star' ∈ L₀
    · rw [hf_val m hmm, Real.exp_lt_exp]; nlinarith [valQuadExt_pos_of_two_smul ha (m := m) (χ := χ₀) fun h0 ↦ hm <| by ext i; have hi := congrFun h0 i; simp [hμ] at hi ⊢; omega]
    · simp [hf_supp m hmm]; exact Real.exp_pos _
  simpa using EntireLaurent.norm_eval_sub_dominant_lt 1 f (Real.exp_pos _) hmain hother

include ha in
theorem odd_cusp_norm_eval_one_lt (C₀ : ℝ) (hodd : ¬ ∃ μ : Fin g → ℤ, χ₀ = 2 • μ) {f : EntireLaurent K g}
    (hf : ∀ m, ‖f.coeff m‖ ≤ Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) :
    ‖EntireLaurent.eval (L := K) 1 f‖ < Real.exp (-C₀) ∧ ‖(EntireLaurent.eval (L := K) 1 f) ^ (4 * 2 ^ g)‖ < Real.exp (-4 * (2 ^ g : ℝ) * C₀) := by
  have hlt1 : ‖EntireLaurent.eval (L := K) 1 f‖ < Real.exp (-C₀) := EntireLaurent.norm_eval_lt_of_forall_lt 1 f (Real.exp_pos (-C₀)) fun m ↦ by
    simp only [evalChar_one, Units.val_one, mul_one]; refine (hf m).trans_lt (Real.exp_lt_exp.mpr ?_)
    nlinarith [valQuadExt_pos_of_two_smul ha (m := m) (χ := χ₀) fun h0 ↦ hodd ⟨-m, by ext i; have hi := congrFun h0 i; simp at hi ⊢; omega⟩]
  exact ⟨hlt1, by rw [norm_pow]; exact (pow_lt_pow_left₀ hlt1 (norm_nonneg _) (by positivity)).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring)⟩
include ha in
theorem even_cusp_theta_eval_one {L₀ : AddSubgroup (Fin g → ℤ)} (hL₀_pol : a.polRange ≤ L₀) (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀)))
    (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀) (C₀ : ℝ) {μ : Fin g → ℤ} (hμ : χ₀ = 2 • μ) {θ : EntireLaurent K g}
    (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) :
    -μ - χ_star ∈ L₀ ∧ ‖EntireLaurent.eval (L := K) 1 θ - θ.coeff (-μ)‖ < Real.exp (-C₀) ∧ ‖EntireLaurent.eval (L := K) 1 θ‖ = Real.exp (-C₀) := by
  have hmem := mem_of_two_smul_add_eq_zero ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star (m₀ := -μ) (by rw [a.φ_one, hμ]; ext i; simp)
  exact ⟨hmem, even_cusp_eval_one_aux ha χ₀ C₀ hμ hmem hθ_supp hθ_val⟩
include ha in
theorem even_cusp_rigidTwoVal_sub_pow_lt (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {L₀ : AddSubgroup (Fin g → ℤ)}
    (hL₀_pol : a.polRange ≤ L₀) (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀))) (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀)
    (C₀ : ℝ) {μ : Fin g → ℤ} (hμ : χ₀ = 2 • μ) {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {h : Fin g → Kˣ} (hh2 : h ^ 2 = 1) : ‖a.rigidTwoVal χ₀ θ h 1 - (EntireLaurent.eval (L := K) 1 θ) ^ 4‖ < Real.exp (-4 * C₀) := by
  have h1 := (norm_rigidTwoVal_sub_dominant_lt ha χ₀ hsym hL₀_pol hL₀_odd χ_star hχ_star C₀ hθ_supp hθ_val hh2 (m₀ := -μ) (by rw [a.φ_one, hμ]; ext i; simp)).1
  have hev4 : evalChar (-μ) h ^ 4 = 1 := by
    have hsq : evalChar (-μ) h ^ 2 = 1 := by simpa only [sq, evalChar_mul] using show evalChar (-μ) (h ^ 2) = 1 by rw [hh2, evalChar_one]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, one_pow]
  have hχ0 : evalChar χ₀ h = 1 := by
    rw [hμ, two_nsmul, evalChar_add, ← sq]; simpa only [sq, evalChar_mul] using show evalChar μ (h ^ 2) = 1 by rw [hh2, evalChar_one]
  have h1' : ‖a.rigidTwoVal χ₀ θ h 1 - (θ.coeff (-μ)) ^ 4‖ < Real.exp (-4 * C₀) := by simpa [mul_pow, ← Units.val_pow_eq_pow_val, hev4, hχ0, a.d_one] using h1
  obtain ⟨hmem, hsub1, heq1⟩ := even_cusp_theta_eval_one ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ hθ_supp hθ_val
  have hμ_norm : ‖θ.coeff (-μ)‖ = Real.exp (-C₀) := by rw [hθ_val (-μ) hmem, show (fun i : Fin g ↦ ((-μ) i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)) = 0 by ext i; simp [hμ]]; simp [valQuadExt]
  exact norm_sub_lt_of_sub_lt h1' (by simpa [← Real.exp_natCast_mul] using norm_pow_four_sub_lt (Real.exp_pos (-C₀)) hsub1 heq1.le hμ_norm.le)
include ha in
theorem even_cusp_E0_sub_pow_lt (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {L₀ : AddSubgroup (Fin g → ℤ)}
    (hL₀_pol : a.polRange ≤ L₀) (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀))) (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀)
    (C₀ : ℝ) {μ : Fin g → ℤ} (hμ : χ₀ = 2 • μ) {ι : Type*} [Fintype ι] (x_of : ι → (Fin g → Kˣ)) (y_of : ι → Y)
    (hx2 : ∀ δ, (x_of δ) ^ 2 = (y_of δ).1) (S_dom : Finset ι) (hS_card : S_dom.card = 2 ^ g)
    (hS_dom : ∀ δ, δ ∈ S_dom ↔ ∃ m₀ : Fin g → ℤ, 2 • m₀ + χ₀ + a.φ (y_of δ) = 0) (hS_one : ∀ δ ∈ S_dom, y_of δ = 1)
    {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) :
    let E₀ := (∏ δ : ι, (Polynomial.X - Polynomial.C (a.rigidTwoVal χ₀ θ (x_of δ) (y_of δ)))).coeff (Fintype.card ι - 2 ^ g)
    ‖(-1 : K) ^ (2 ^ g) * E₀ - (EntireLaurent.eval (L := K) 1 θ) ^ (4 * 2 ^ g)‖ < Real.exp (-4 * (2 ^ g : ℝ) * C₀) := by
  intro E₀
  have hdom := (norm_E0_eq ha χ₀ hsym hL₀_pol hL₀_odd χ_star hχ_star C₀ x_of y_of hx2 S_dom hS_card hS_dom hθ_supp hθ_val).1
  have hev1 := (even_cusp_theta_eval_one ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ hθ_supp hθ_val).2.2
  have hprod := norm_prod_sub_prod_lt S_dom (fun δ ↦ a.rigidTwoVal χ₀ θ (x_of δ) (y_of δ)) (fun _ ↦ (EntireLaurent.eval (L := K) 1 θ) ^ 4)
    (Real.exp_pos (-4 * C₀)) (fun δ _ ↦ norm_rigidTwoVal_le ha χ₀ hsym χ_star C₀ hθ_supp hθ_val (hx2 δ))
    (fun _ _ ↦ by rw [norm_pow, hev1, ← Real.exp_natCast_mul]; simp)
    (fun δ hδ ↦ by rw [hS_one δ hδ]; exact even_cusp_rigidTwoVal_sub_pow_lt ha χ₀ hsym hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ hθ_supp hθ_val (by simpa [hS_one δ hδ] using hx2 δ))
  rw [Finset.prod_const, hS_card, ← pow_mul, ← Real.exp_natCast_mul, show ((2 ^ g : ℕ) : ℝ) * (-4 * C₀) = -4 * (2 ^ g : ℝ) * C₀ by push_cast; ring] at hprod
  rw [show (-1 : K) ^ (2 ^ g) * E₀ - (EntireLaurent.eval (L := K) 1 θ) ^ (4 * 2 ^ g) = ((-1 : K) ^ (2 ^ g) * E₀ - ∏ δ ∈ S_dom, a.rigidTwoVal χ₀ θ (x_of δ) (y_of δ)) +
    (∏ δ ∈ S_dom, a.rigidTwoVal χ₀ θ (x_of δ) (y_of δ) - (EntireLaurent.eval (L := K) 1 θ) ^ (4 * 2 ^ g)) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdom hprod)
private lemma amplePhiMatrix_det_ne_zero' : (a.amplePhiMatrix ha).det ≠ 0 := by
  let b := a.ampleBasis ha; let ΦZ : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i k ↦ a.φ (b i) k
  change ((Int.castRingHom ℝ).mapMatrix ΦZ).det ≠ 0; rw [← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]
  intro hdet; obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet; apply hn0
  have hφ0 : a.φ (∏ i : Fin g, b i ^ n i) = a.φ 1 := by rw [a.φ_prod, a.φ_one]; ext k; simpa [a.φ_zpow, ΦZ, Matrix.vecMul, dotProduct] using congrFun hn k
  have hlog : ∑ i : Fin g, (n i : ℝ) • logNorm (b i : Fin g → Kˣ) = 0 := by simpa [logNorm_prod, logNorm_zpow] using congrArg (logNorm (K := K)) (congrArg Subtype.val (ha.2.1 hφ0))
  ext i; exact Int.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp ha.2.2.choose_spec.choose_spec.2.1 _ hlog i)
private lemma valBilinExt_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → Fin g → ℝ) (w : Fin g → ℝ) :
    a.valBilinExt ha (∑ j ∈ s, c j • v j) w = ∑ j ∈ s, c j * a.valBilinExt ha (v j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih => rw [Finset.sum_insert hjt, Finset.sum_insert hjt, a.valBilinExt_add_left, a.valBilinExt_smul_left, ih]
private lemma sum_mul_logNorm_eq_valBilinExt {x_s : Fin g → Kˣ} {χ_s : Fin g → ℤ}
    (hcompat : ∀ y : Y, evalChar χ_s y.1 = evalChar (a.φ y) x_s) (v : Fin g → ℝ) :
    ∑ i : Fin g, v i * logNorm x_s i = a.valBilinExt ha v (fun i ↦ (χ_s i : ℝ)) := by
  let b := a.ampleBasis ha; let u := v ᵥ* (a.amplePhiMatrix ha)⁻¹
  have hv : v = ∑ j : Fin g, u j • fun i ↦ (a.φ (b j) i : ℝ) := by
    have hmul : v = u ᵥ* a.amplePhiMatrix ha := by dsimp [u]; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (amplePhiMatrix_det_ne_zero' ha).isUnit, Matrix.vecMul_one]
    ext i; rw [congrFun hmul i]; simp [amplePhiMatrix, Matrix.vecMul, dotProduct]; rfl
  have hb : ∀ j : Fin g, ∑ i : Fin g, (a.φ (b j) i : ℝ) * logNorm x_s i = a.valBilinExt ha (fun i ↦ (a.φ (b j) i : ℝ)) (fun i ↦ (χ_s i : ℝ)) := fun j ↦ by
    have hlog := congrArg (fun z : Kˣ ↦ -Real.log ‖(z : K)‖) (hcompat (b j))
    rw [neg_log_norm_evalChar, neg_log_norm_evalChar] at hlog; rw [← hlog, a.valBilinExt_symm, a.valBilinExt_dot_logNorm]
  conv_lhs => rw [hv]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hb, ← valBilinExt_sum_left, ← hv]
include ha in
theorem thetaTranslate_val_formula {L₀ : AddSubgroup (Fin g → ℤ)} (χ_star : Fin g → ℤ) (C₀ : ℝ) {θ : EntireLaurent K g}
    (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x_s : Fin g → Kˣ} {χ_s : Fin g → ℤ} {c_s : Kˣ} (hcompat : ∀ y : Y, evalChar χ_s y.1 = evalChar (a.φ y) x_s)
    (hc_s : ‖(c_s : K)‖ = Real.exp (-((1 / 2 : ℝ) * (∑ i, (χ₀ i : ℝ) * logNorm x_s i) + (1 / 2 : ℝ) * (∑ i, (χ_s i : ℝ) * logNorm x_s i)))) :
    (∀ k, k - (χ_star + χ_s) ∉ L₀ → (thetaTranslate x_s χ_s c_s θ).coeff k = 0) ∧
    (∀ k, k - (χ_star + χ_s) ∈ L₀ → ‖(thetaTranslate x_s χ_s c_s θ).coeff k‖ =
      Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (k i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) := by
  refine ⟨fun k hk ↦ by rw [thetaTranslate_coeff, hθ_supp _ (by rwa [add_comm χ_star χ_s, sub_add_eq_sub_sub] at hk), mul_zero], fun k hk ↦ ?_⟩
  have hm : (k - χ_s) - χ_star ∈ L₀ := by rwa [add_comm χ_star χ_s, sub_add_eq_sub_sub] at hk
  have hchar : ‖(evalChar (k - χ_s) x_s).val‖ = Real.exp (-(∑ i : Fin g, ((k - χ_s) i : ℝ) * logNorm x_s i)) := by
    rw [← neg_log_norm_evalChar, neg_neg, Real.exp_log (norm_pos_iff.mpr (evalChar (k - χ_s) x_s).ne_zero)]
  rw [thetaTranslate_coeff, norm_mul, norm_mul, hc_s, hchar, hθ_val _ hm, ← Real.exp_add, ← Real.exp_add]; congr 1
  let u : Fin g → ℝ := fun i ↦ ((k - χ_s) i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ); let w : Fin g → ℝ := fun i ↦ (χ_s i : ℝ)
  have huw : u + w = fun i ↦ (k i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) := by ext i; simp [u, w]; ring
  have hbil : a.valBilinExt ha u w = a.valBilinExt ha (fun i ↦ ((k - χ_s) i : ℝ)) w + (1 / 2 : ℝ) * a.valBilinExt ha (fun i ↦ (χ₀ i : ℝ)) w := by
    rw [show u = (fun i ↦ ((k - χ_s) i : ℝ)) + (1 / 2 : ℝ) • (fun i ↦ (χ₀ i : ℝ)) by ext i; simp [u], a.valBilinExt_add_left, a.valBilinExt_smul_left]
  rw [← huw, ← a.half_valQuadExt_add ha u w, sum_mul_logNorm_eq_valBilinExt ha hcompat, sum_mul_logNorm_eq_valBilinExt ha hcompat,
    sum_mul_logNorm_eq_valBilinExt ha hcompat, show a.valQuadExt ha w = a.valBilinExt ha w w from rfl, hbil]; linarith
include ha in
theorem even_cusp_thetaTranslate_eval_one_lt {L₀ : AddSubgroup (Fin g → ℤ)} (hL₀_pol : a.polRange ≤ L₀)
    (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀))) (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀)
    (C₀ : ℝ) {μ : Fin g → ℤ} (hμ : χ₀ = 2 • μ) {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x_s : Fin g → Kˣ} {χ_s : Fin g → ℤ} {c_s : Kˣ} (hχs : χ_s ∉ L₀) (hcompat : ∀ y : Y, evalChar χ_s y.1 = evalChar (a.φ y) x_s)
    (hc_s : ‖(c_s : K)‖ = Real.exp (-((1 / 2 : ℝ) * (∑ i, (χ₀ i : ℝ) * logNorm x_s i) + (1 / 2 : ℝ) * (∑ i, (χ_s i : ℝ) * logNorm x_s i)))) :
    ‖EntireLaurent.eval (L := K) 1 (thetaTranslate x_s χ_s c_s θ)‖ < Real.exp (-C₀) := by
  obtain ⟨hsupp, hval⟩ := thetaTranslate_val_formula ha χ₀ χ_star C₀ hθ_supp hθ_val hcompat hc_s
  have hmem := (even_cusp_theta_eval_one ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ hθ_supp hθ_val).1
  refine EntireLaurent.norm_eval_lt_of_forall_lt 1 _ (Real.exp_pos (-C₀)) fun k ↦ ?_
  simp only [evalChar_one, Units.val_one, mul_one]; by_cases hk : k = -μ
  · subst hk; simp [hsupp _ fun h ↦ hχs (by rw [show χ_s = (-μ - χ_star) - (-μ - (χ_star + χ_s)) by abel]; exact L₀.sub_mem hmem h)]; exact Real.exp_pos _
  · by_cases hkm : k - (χ_star + χ_s) ∈ L₀
    · rw [hval k hkm, Real.exp_lt_exp]; nlinarith [valQuadExt_pos_of_two_smul ha (m := k) (χ := χ₀) fun h0 ↦ hk <| by ext i; have hi := congrFun h0 i; simp [hμ] at hi ⊢; omega]
    · simp [hsupp k hkm]; exact Real.exp_pos _
include ha in
theorem even_cusp_thetaTranslate_eval_one_zero {L₀ : AddSubgroup (Fin g → ℤ)} (hL₀_pol : a.polRange ≤ L₀)
    (hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀))) (χ_star : Fin g → ℤ) (hχ_star : 2 • χ_star + χ₀ ∈ L₀)
    (C₀ : ℝ) {μ : Fin g → ℤ} (hμ : χ₀ = 2 • μ) {θ : EntireLaurent K g} (hθ_supp : ∀ m, m - χ_star ∉ L₀ → θ.coeff m = 0)
    (hθ_val : ∀ m, m - χ_star ∈ L₀ → ‖θ.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)))))
    {x_s : Fin g → Kˣ} {c_s : Kˣ} (hcompat : ∀ y : Y, 1 = evalChar (a.φ y) x_s)
    (hc_s : ‖(c_s : K)‖ = Real.exp (-((1 / 2 : ℝ) * (∑ i, (χ₀ i : ℝ) * logNorm x_s i)))) :
    ‖EntireLaurent.eval (L := K) 1 (thetaTranslate x_s 0 c_s θ) - (c_s : K) * (evalChar (-μ) x_s).val * EntireLaurent.eval (L := K) 1 θ‖ < Real.exp (-C₀) := by
  have hcompat' : ∀ y : Y, evalChar (0 : Fin g → ℤ) y.1 = evalChar (a.φ y) x_s := fun y ↦ by simpa using hcompat y
  obtain ⟨hsupp, hval⟩ := thetaTranslate_val_formula ha χ₀ χ_star C₀ hθ_supp hθ_val hcompat' (by simpa using hc_s)
  obtain ⟨hmem, hsub1, _⟩ := even_cusp_theta_eval_one ha χ₀ hL₀_pol hL₀_odd χ_star hχ_star C₀ hμ hθ_supp hθ_val
  have hlogx : ∀ i : Fin g, logNorm x_s i = 0 := fun i ↦ by
    have h := sum_mul_logNorm_eq_valBilinExt ha hcompat' (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same, one_mul,
      show (fun j : Fin g ↦ ((0 : Fin g → ℤ) j : ℝ)) = 0 from funext fun _ ↦ Int.cast_zero, a.valBilinExt_zero_right] at h; exact h
  have hnorm_cx : ‖(c_s : K) * (evalChar (-μ) x_s).val‖ = 1 := by
    have hchar : ‖(evalChar (-μ) x_s).val‖ = 1 := by
      have h0 : -Real.log ‖(evalChar (-μ) x_s).val‖ = 0 := by rw [neg_log_norm_evalChar]; simp_rw [hlogx]; simp
      have := congrArg Real.exp (neg_eq_zero.mp h0); rwa [Real.exp_log (norm_pos_iff.mpr (evalChar (-μ) x_s).ne_zero), Real.exp_zero] at this
    rw [norm_mul, hc_s, hchar]; simp_rw [hlogx]; simp
  have hf_sub := (even_cusp_eval_one_aux ha χ₀ C₀ hμ (by simpa using hmem : -μ - (χ_star + 0) ∈ L₀) hsupp hval).1
  rw [show (thetaTranslate x_s 0 c_s θ).coeff (-μ) = (c_s : K) * (evalChar (-μ) x_s).val * θ.coeff (-μ) by simp [thetaTranslate_coeff]] at hf_sub
  exact norm_sub_lt_of_sub_lt hf_sub (by rw [← mul_sub, norm_mul, hnorm_cx, one_mul]; exact hsub1)end CuspsAndHeisenberg
end EntireAutomorphyFactor
end Lib.AlgebraicGeometry.Degeneration
