module

public import Lib.HilbertModularForms.Geometry.Engine.GAGASheetBridge
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import Lib.HilbertModularForms.Geometry.Compactification.PolyGrowthExtension
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Algebraic-Analytic Helpers for A6 GAGA (`ComponentGAGAData`)

Polynomial-growth/discriminant bounds (`PolySheetBounds`), codimension-1 DVR/PowerSeries
regularity and global invertible-sheaf gluing (`CodimOneHolomorphic`), and the `sheet_to_global`
builder (`SheetToGlobal`) turning rational sheet expressions into `ComponentGAGAData`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField Polynomial TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors NumberField Polynomial

namespace Lib.HilbertModularForms.Geometry.Engine
universe u
section PolySheetBounds

private lemma polyBound_add {g : ℕ} {f₁ f₂ : (Fin g → ℂ) → ℝ}
    (h₁ : ∃ C d, 0 ≤ C ∧ ∀ x, f₁ x ≤ C * (1 + ∑ k, ‖x k‖) ^ d)
    (h₂ : ∃ C d, 0 ≤ C ∧ ∀ x, f₂ x ≤ C * (1 + ∑ k, ‖x k‖) ^ d) :
    ∃ C d, 0 ≤ C ∧ ∀ x, f₁ x + f₂ x ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  rcases h₁ with ⟨C₁, d₁, hC₁, hf₁⟩; rcases h₂ with ⟨C₂, d₂, hC₂, hf₂⟩
  refine ⟨C₁ + C₂, max d₁ d₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  have hB : 1 ≤ 1 + ∑ k : Fin g, ‖x k‖ := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (x k))]
  calc f₁ x + f₂ x ≤ C₁ * (1 + ∑ k, ‖x k‖) ^ max d₁ d₂ + C₂ * (1 + ∑ k, ‖x k‖) ^ max d₁ d₂ :=
        add_le_add ((hf₁ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left _ _)) hC₁))
          ((hf₂ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right _ _)) hC₂))
    _ = (C₁ + C₂) * (1 + ∑ k, ‖x k‖) ^ max d₁ d₂ := by ring

private lemma polyBound_sum {g : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin g → ℂ) → ℝ)
    (hf : ∀ i ∈ s, ∃ C d, 0 ≤ C ∧ ∀ x, f i x ≤ C * (1 + ∑ k, ‖x k‖) ^ d) :
    ∃ C d, 0 ≤ C ∧ ∀ x, ∑ i ∈ s, f i x ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun _ ↦ by simp⟩
  | insert a s ha ih =>
    rcases polyBound_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨C, d, hC, hbd⟩
    exact ⟨C, d, hC, fun x ↦ by simpa [Finset.sum_insert ha] using hbd x⟩

/-- Every multivariate polynomial on `ℂ^g` has polynomial norm growth in `1 + ∑ k, ‖x k‖`. -/
theorem mvPoly_eval_norm_le {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x : Fin g → ℂ, ‖MvPolynomial.eval x P‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg a, fun x ↦ by simp⟩
  | add p q hp hq => rcases polyBound_add hp hq with ⟨C, d, hC, hbd⟩; exact ⟨C, d, hC, fun x ↦ by simpa [map_add] using (norm_add_le _ _).trans (hbd x)⟩
  | mul_X p i hp =>
    rcases hp with ⟨C, d, hC, h⟩; refine ⟨C, d + 1, hC, fun x ↦ ?_⟩
    have hxi : ‖x i‖ ≤ 1 + ∑ k, ‖x k‖ := by linarith [Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k)) (Finset.mem_univ i)]
    calc ‖MvPolynomial.eval x (p * MvPolynomial.X i)‖ = ‖MvPolynomial.eval x p‖ * ‖x i‖ := by simp [map_mul]
      _ ≤ (C * (1 + ∑ k, ‖x k‖) ^ d) * (1 + ∑ k, ‖x k‖) := mul_le_mul (h x) hxi (norm_nonneg _) (by positivity)
      _ = C * (1 + ∑ k, ‖x k‖) ^ (d + 1) := by ring

/-- Cauchy root growth bound for roots of a polynomial with multivariate polynomial coefficients. -/
theorem poly_root_poly_bound {g : ℕ} (R : (MvPolynomial (Fin g) ℂ)[X]) (hR : 1 ≤ R.natDegree) :
    ∃ (M d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, MvPolynomial.eval x R.leadingCoeff ≠ 0 →
      ∀ α : ℂ, (R.map (MvPolynomial.eval x)).eval α = 0 →
        ‖(MvPolynomial.eval x R.leadingCoeff) ^ M * α‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  have hcoeffs := polyBound_sum (Finset.range R.natDegree) (fun k x ↦ ‖MvPolynomial.eval x (R.coeff k)‖) fun k _ ↦ mvPoly_eval_norm_le (R.coeff k)
  rcases polyBound_add (mvPoly_eval_norm_le R.leadingCoeff) hcoeffs with ⟨C, d, hC, hbd⟩
  refine ⟨1, d, C, hC, fun x hx α hα ↦ ?_⟩
  let q := R.map (MvPolynomial.eval x)
  have hq_deg : q.natDegree = R.natDegree := le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by simpa [q, Polynomial.coeff_map] using hx))
  have hcrb := cauchy_root_bound (hq_deg ▸ hR) hα
  rw [show q.leadingCoeff = MvPolynomial.eval x R.leadingCoeff by rw [Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_map, Polynomial.leadingCoeff], hq_deg] at hcrb
  rw [pow_one, norm_mul]
  have hcrb' : ‖MvPolynomial.eval x R.leadingCoeff‖ * ‖α‖ ≤ ‖MvPolynomial.eval x R.leadingCoeff‖ + ∑ k ∈ Finset.range R.natDegree, ‖MvPolynomial.eval x (R.coeff k)‖ := by
    simpa [q, Polynomial.coeff_map] using hcrb
  exact hcrb'.trans (hbd x)

private lemma sqNorm_mul_X_sub_eq (h : ℂ[X]) (a : ℂ) {N : ℕ} (hN : h.natDegree < N) :
    ∑ k ∈ Finset.range (N + 1), ‖(h * (X - C a)).coeff k‖ ^ 2 = ∑ k ∈ Finset.range (N + 1), ‖(h * (C (star a) * X - 1)).coeff k‖ ^ 2 := by
  have hsq : ∀ u v : ℂ, ‖u - a * v‖ ^ 2 - ‖star a * u - v‖ ^ 2 = (1 - ‖a‖ ^ 2) * ‖u‖ ^ 2 - (1 - ‖a‖ ^ 2) * ‖v‖ ^ 2 := fun u v ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have h0 : ‖(h * (X - C a)).coeff 0‖ ^ 2 - ‖(h * (C (star a) * X - 1)).coeff 0‖ ^ 2 = (‖a‖ ^ 2 - 1) * ‖h.coeff 0‖ ^ 2 := by
    have hc1 : (h * (X - C a)).coeff 0 = -a * h.coeff 0 := by rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub]; ring
    have hc2 : (h * (C (star a) * X - 1)).coeff 0 = -h.coeff 0 := by rw [mul_sub, coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_zero, mul_zero, mul_one, zero_sub]
    rw [hc1, hc2, norm_mul, norm_neg, norm_neg, mul_pow]; ring
  have hsucc : ∑ k ∈ Finset.range N, (‖(h * (X - C a)).coeff (k + 1)‖ ^ 2 - ‖(h * (C (star a) * X - 1)).coeff (k + 1)‖ ^ 2) =
      ∑ k ∈ Finset.range N, ((1 - ‖a‖ ^ 2) * ‖h.coeff k‖ ^ 2 - (1 - ‖a‖ ^ 2) * ‖h.coeff (k + 1)‖ ^ 2) := Finset.sum_congr rfl fun k _ ↦ by
    have hc1 : (h * (X - C a)).coeff (k + 1) = h.coeff k - a * h.coeff (k + 1) := by rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]; ring
    have hc2 : (h * (C (star a) * X - 1)).coeff (k + 1) = star a * h.coeff k - h.coeff (k + 1) := by rw [mul_sub, coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X, mul_one]
    rw [hc1, hc2, hsq]
  have hdiff : ∑ k ∈ Finset.range (N + 1), (‖(h * (X - C a)).coeff k‖ ^ 2 - ‖(h * (C (star a) * X - 1)).coeff k‖ ^ 2) = 0 := by
    rw [Finset.sum_range_succ', h0, hsucc, Finset.sum_range_sub' (fun k ↦ (1 - ‖a‖ ^ 2) * ‖h.coeff k‖ ^ 2) N, Polynomial.coeff_eq_zero_of_natDegree_lt hN]; simp; ring
  exact sub_eq_zero.mp (by simpa [Finset.sum_sub_distrib] using hdiff)

private lemma landau_mahler_norm_le {e : ℕ} (lc : ℂ) (α : Fin e → ℂ) :
    ‖lc‖ * ∏ i : Fin e, max 1 ‖α i‖ ≤ ∑ k ∈ Finset.range (e + 1), ‖(C lc * ∏ i : Fin e, (X - C (α i))).coeff k‖ := by
  by_cases hlc : lc = 0; · subst hlc; simp
  let f : Fin e → ℂ[X] := fun i ↦ if ‖α i‖ ≤ 1 then X - C (α i) else C (star (α i)) * (X - C ((star (α i))⁻¹))
  have hf_deg : ∀ i, (f i).natDegree = 1 := fun i ↦ by
    dsimp only [f]; split_ifs with hi
    · exact Polynomial.natDegree_X_sub_C _
    · rw [Polynomial.natDegree_C_mul (fun h0 ↦ hi (by simp [star_eq_zero.mp h0])), Polynomial.natDegree_X_sub_C]
  have hf_lc : ∀ i, ‖(f i).leadingCoeff‖ = max 1 ‖α i‖ := fun i ↦ by
    dsimp only [f]; split_ifs with hi
    · simp [Polynomial.monic_X_sub_C, max_eq_left hi]
    · rw [Polynomial.leadingCoeff_mul_monic (Polynomial.monic_X_sub_C _), Polynomial.leadingCoeff_C, norm_star, max_eq_right (le_of_not_ge hi)]
  have hsq_inv : ∀ (s : Finset (Fin e)) (r : ℂ[X]), r.natDegree + s.card ≤ e →
      ∑ k ∈ Finset.range (e + 1), ‖(r * ∏ i ∈ s, f i).coeff k‖ ^ 2 = ∑ k ∈ Finset.range (e + 1), ‖(r * ∏ i ∈ s, (X - C (α i))).coeff k‖ ^ 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro r _; simp
    | insert a s ha ih =>
      intro r hr; have hcard := Finset.card_insert_of_notMem ha
      have hr' : (r * f a).natDegree + s.card ≤ e := (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by rw [hf_deg a]; omega)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← mul_assoc, ih _ hr']
      have hs_deg : (∏ i ∈ s, (X - C (α i))).natDegree ≤ s.card := (Polynomial.natDegree_prod_le _ _).trans (by simp)
      have hprod_lt : (r * ∏ i ∈ s, (X - C (α i))).natDegree < e := (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hs_deg _)).trans_lt (by omega)
      rw [show r * f a * ∏ i ∈ s, (X - C (α i)) = (r * ∏ i ∈ s, (X - C (α i))) * f a by ring,
        show r * ((X - C (α a)) * ∏ i ∈ s, (X - C (α i))) = (r * ∏ i ∈ s, (X - C (α i))) * (X - C (α a)) by ring]
      by_cases ha1 : ‖α a‖ ≤ 1
      · simp [f, ha1]
      · have hfa : f a = C (star (α a)) * X - 1 := by
          have ha' : star (α a) ≠ 0 := fun h0 ↦ ha1 (by simp [star_eq_zero.mp h0])
          dsimp only [f]; split_ifs; simp only [mul_sub, ← map_mul, mul_inv_cancel₀ ha', map_one]
        rw [hfa]; exact (sqNorm_mul_X_sub_eq _ (α a) hprod_lt).symm
  let q : ℂ[X] := C lc * ∏ i : Fin e, f i
  have hq_deg : q.natDegree ≤ e := Polynomial.natDegree_mul_le.trans (by simpa using (Polynomial.natDegree_prod_le _ _).trans (by simp [hf_deg]))
  have hq_lc : ‖q.leadingCoeff‖ = ‖lc‖ * ∏ i : Fin e, max 1 ‖α i‖ := by
    rw [show q = C lc * ∏ i : Fin e, f i from rfl, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_prod, norm_mul, norm_prod]
    exact congrArg (‖lc‖ * ·) (Finset.prod_congr rfl fun i _ ↦ hf_lc i)
  have hq_le_sq : ‖q.leadingCoeff‖ ^ 2 ≤ ∑ k ∈ Finset.range (e + 1), ‖q.coeff k‖ ^ 2 := by
    rw [Polynomial.leadingCoeff]; exact Finset.single_le_sum (f := fun k ↦ ‖q.coeff k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_deg))
  rw [← hq_lc]
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp
    (hq_le_sq.trans ((hsq_inv Finset.univ (C lc) (by simp)).symm ▸ Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)))

/-- Discriminant-denominator bound on reciprocal sheet differences `‖α_i - α_j‖⁻¹`. -/
theorem poly_root_diff_inv_bound {g e M₀ : ℕ}
    (R : (MvPolynomial (Fin g) ℂ)[X]) (Δ : MvPolynomial (Fin g) ℂ) (hM₀ : 2 * e - 2 ≤ M₀)
    (α : (Fin g → ℂ) → Fin e → ℂ)
    (hsplit : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 →
      R.map (MvPolynomial.eval x) = Polynomial.C (MvPolynomial.eval x R.leadingCoeff) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (α x i)))
    (hdiff_le : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 →
      ‖MvPolynomial.eval x Δ‖ ≤ ‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖α x i - α x j‖) :
    let P := R.leadingCoeff * Δ
    ∃ (M d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, MvPolynomial.eval x P ≠ 0 → ∀ i j : Fin e, i ≠ j →
      ‖(MvPolynomial.eval x P) ^ M‖ * ‖α x i - α x j‖⁻¹ ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  intro P
  have hR_sum_bd := polyBound_sum (Finset.range (e + 1)) (fun k x ↦ ‖MvPolynomial.eval x (R.coeff k)‖) fun k _ ↦ mvPoly_eval_norm_le (R.coeff k)
  rcases mvPoly_eval_norm_le R.leadingCoeff with ⟨C_lc, d_lc, hC_lc, hbd_lc⟩
  rcases hR_sum_bd with ⟨C_R, d_R, hC_R, hbd_R⟩
  let K₀ : ℕ := M₀ - (2 * e - 2) + 1
  refine ⟨1, K₀ * d_lc + (2 * e - 2) * d_R, (2 : ℝ) ^ (e * (e - 1)) * C_lc ^ K₀ * C_R ^ (2 * e - 2), by positivity, fun x hx i j hij ↦ ?_⟩
  have hmahler_bd : ‖MvPolynomial.eval x R.leadingCoeff‖ * ∏ u : Fin e, max 1 ‖α x u‖ ≤ C_R * (1 + ∑ k, ‖x k‖) ^ d_R := by
    have hm := landau_mahler_norm_le (MvPolynomial.eval x R.leadingCoeff) (α x); rw [← hsplit x hx] at hm
    exact hm.trans (by simpa [Polynomial.coeff_map] using hbd_R x)
  have hmax_pos : ∀ u : Fin e, 1 ≤ max 1 ‖α x u‖ := fun u ↦ le_max_left _ _
  have hpair_le : ∀ u v : Fin e, ‖α x u - α x v‖ ≤ 2 * max 1 ‖α x u‖ * max 1 ‖α x v‖ := fun u v ↦ by
    have h1 : ‖α x u‖ ≤ max 1 ‖α x u‖ * max 1 ‖α x v‖ := (mul_one _).symm.trans_le (mul_le_mul (le_max_right _ _) (hmax_pos v) zero_le_one (by positivity))
    have h2 : ‖α x v‖ ≤ max 1 ‖α x u‖ * max 1 ‖α x v‖ := (one_mul _).symm.trans_le (mul_le_mul (hmax_pos u) (le_max_right _ _) (norm_nonneg _) (by positivity))
    linarith [norm_sub_le (α x u) (α x v)]
  let Mprod : ℝ := ∏ u : Fin e, max 1 ‖α x u‖
  let S : Finset (Σ _ : Fin e, Fin e) := Finset.univ.sigma fun u ↦ Finset.univ.erase u
  have hoff_maj : ∏ p ∈ S, (2 * max 1 ‖α x p.1‖ * max 1 ‖α x p.2‖) = (2 : ℝ) ^ (e * (e - 1)) * Mprod ^ (2 * e - 2) := by
    rw [Finset.prod_sigma]
    have hsplit_u : ∀ u : Fin e, ∏ v ∈ Finset.univ.erase u, (2 * max 1 ‖α x u‖ * max 1 ‖α x v‖) =
        2 ^ (e - 1) * (max 1 ‖α x u‖) ^ (e - 1) * (Mprod / max 1 ‖α x u‖) := fun u ↦ by
      have hmul := Finset.mul_prod_erase Finset.univ (fun v ↦ max 1 ‖α x v‖) (Finset.mem_univ u)
      have hpos : max 1 ‖α x u‖ ≠ 0 := by linarith [hmax_pos u]
      have hdiv : ∏ v ∈ Finset.univ.erase u, max 1 ‖α x v‖ = Mprod / max 1 ‖α x u‖ := (eq_div_iff hpos).mpr (by rw [mul_comm]; exact hmul)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hdiv]
    have he1 : 1 ≤ e := Fin.pos i; have hM : Mprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦ by linarith [hmax_pos u]
    have hexp : (e - 1) + e = 2 * e - 2 + 1 := by omega
    rw [Finset.prod_congr rfl fun u _ ↦ hsplit_u u, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm (e - 1) e]
    calc (2 : ℝ) ^ (e * (e - 1)) * Mprod ^ (e - 1) * (Mprod ^ e / Mprod) = (2 : ℝ) ^ (e * (e - 1)) * (Mprod ^ ((e - 1) + e) / Mprod) := by ring
      _ = (2 : ℝ) ^ (e * (e - 1)) * Mprod ^ (2 * e - 2) := by rw [hexp, pow_succ, mul_div_cancel_right₀ _ hM]
  have hdiv_le : ‖MvPolynomial.eval x Δ‖ * ‖α x i - α x j‖⁻¹ ≤ ‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * ((2 : ℝ) ^ (e * (e - 1)) * Mprod ^ (2 * e - 2)) := by
    by_cases h0 : ‖α x i - α x j‖ = 0; · simp [h0]; positivity
    have hij_mem : (⟨i, j⟩ : Σ _ : Fin e, Fin e) ∈ S := Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩
    have hrem : ∏ p ∈ S.erase ⟨i, j⟩, ‖α x p.1 - α x p.2‖ ≤ ∏ p ∈ S, (2 * max 1 ‖α x p.1‖ * max 1 ‖α x p.2‖) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ hpair_le p.1 p.2)).trans
        (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _) (fun _ _ ↦ by positivity) fun p _ _ ↦ by nlinarith [hmax_pos p.1, hmax_pos p.2])
    calc ‖MvPolynomial.eval x Δ‖ * ‖α x i - α x j‖⁻¹
        ≤ (‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * (‖α x i - α x j‖ * ∏ p ∈ S.erase ⟨i, j⟩, ‖α x p.1 - α x p.2‖)) * ‖α x i - α x j‖⁻¹ := by
          rw [Finset.mul_prod_erase S (fun p ↦ ‖α x p.1 - α x p.2‖) hij_mem, Finset.prod_sigma]; exact mul_le_mul_of_nonneg_right (hdiff_le x hx) (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * ∏ p ∈ S.erase ⟨i, j⟩, ‖α x p.1 - α x p.2‖ := by field_simp [h0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrem.trans_eq hoff_maj) (by positivity)
  have hM₀_eq : M₀ + 1 = K₀ + (2 * e - 2) := by omega
  calc ‖(MvPolynomial.eval x P) ^ 1‖ * ‖α x i - α x j‖⁻¹ = ‖MvPolynomial.eval x R.leadingCoeff‖ * (‖MvPolynomial.eval x Δ‖ * ‖α x i - α x j‖⁻¹) := by simp [P, map_mul, mul_assoc]
    _ ≤ ‖MvPolynomial.eval x R.leadingCoeff‖ * (‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * ((2 : ℝ) ^ (e * (e - 1)) * Mprod ^ (2 * e - 2))) := mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
    _ = (2 : ℝ) ^ (e * (e - 1)) * ‖MvPolynomial.eval x R.leadingCoeff‖ ^ K₀ * (‖MvPolynomial.eval x R.leadingCoeff‖ * Mprod) ^ (2 * e - 2) := by
        rw [show ‖MvPolynomial.eval x R.leadingCoeff‖ * (‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * ((2 : ℝ) ^ (e * (e - 1)) * Mprod ^ (2 * e - 2))) =
            (2 : ℝ) ^ (e * (e - 1)) * (‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ * ‖MvPolynomial.eval x R.leadingCoeff‖) * Mprod ^ (2 * e - 2) by ring, ← pow_succ, hM₀_eq, pow_add, mul_pow]; ring
    _ ≤ (2 : ℝ) ^ (e * (e - 1)) * (C_lc * (1 + ∑ k, ‖x k‖) ^ d_lc) ^ K₀ * (C_R * (1 + ∑ k, ‖x k‖) ^ d_R) ^ (2 * e - 2) := by have := hbd_lc x; gcongr
    _ = (2 : ℝ) ^ (e * (e - 1)) * C_lc ^ K₀ * C_R ^ (2 * e - 2) * (1 + ∑ k, ‖x k‖) ^ (K₀ * d_lc + (2 * e - 2) * d_R) := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

end PolySheetBounds

section CodimOneHolomorphic

/-- DVR-pullback divisibility criterion on a normal Noetherian domain. -/
theorem dvd_of_codimOne_localHom {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] {a b : A} (hb : b ≠ 0)
    (hreg : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 → b ∈ P →
      ∃ (R : Type*) (_ : CommRing R) (_ : IsDomain R) (φ : Localization.AtPrime P →+* R),
        (∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P), ¬ IsUnit (φ x)) ∧
        (∃ p ∈ P, φ (algebraMap A (Localization.AtPrime P) p) ≠ 0) ∧ φ (algebraMap A (Localization.AtPrime P) b) ∣ φ (algebraMap A (Localization.AtPrime P) a)) :
    b ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha; · exact dvd_zero b
  refine dvd_of_codimOne_regular hb fun P hP hht ↦ ?_; have : P.IsPrime := hP
  by_cases hbP : b ∈ P
  · let A_P := Localization.AtPrime P
    have : IsDomain A_P := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    have : IsLocalRing A_P := IsLocalization.AtPrime.isLocalRing A_P P
    have : IsDiscreteValuationRing A_P := IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hht A_P
    rcases hreg P hht hbP with ⟨R, _, _, φ, hmax, ⟨p, hpP, hp_ne⟩, ⟨c, hc⟩⟩
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A_P
    have hπ_max : π ∈ IsLocalRing.maximalIdeal A_P := (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
    have hπ_ne : φ π ≠ 0 := fun h0 ↦ hp_ne <| by
      have hp_dvd : π ∣ algebraMap A A_P p := by
        rw [← Ideal.mem_span_singleton, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, ← IsLocalization.AtPrime.map_eq_maximalIdeal P A_P]
        exact Ideal.mem_map_of_mem _ hpP
      rcases hp_dvd with ⟨d, hd⟩; rw [hd, map_mul, h0, zero_mul]
    obtain ⟨m, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ((map_ne_zero_iff _ (IsLocalization.injective A_P P.primeCompl_le_nonZeroDivisors)).mpr ha) hπ
    obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ((map_ne_zero_iff _ (IsLocalization.injective A_P P.primeCompl_le_nonZeroDivisors)).mpr hb) hπ
    have hnm : n ≤ m := by
      by_contra! hlt
      have hba : algebraMap A A_P b = (ub * ua⁻¹ * π ^ (n - m) : A_P) * algebraMap A A_P a := by
        rw [hua, hub, show π ^ n = π ^ (n - m) * π ^ m by rw [← pow_add, Nat.sub_add_cancel hlt.le]]
        have : (ub : A_P) * (ua⁻¹ : A_Pˣ) * (ua : A_P) = ub := by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        calc (ub : A_P) * (π ^ (n - m) * π ^ m) = ((ub : A_P) * (ua⁻¹ : A_Pˣ) * (ua : A_P)) * (π ^ (n - m) * π ^ m) := by rw [this]
          _ = _ := by ring
      have hφb_ne : φ (algebraMap A A_P b) ≠ 0 := by rw [hub, map_mul, map_pow]; exact mul_ne_zero ((Units.isUnit ub).map φ).ne_zero (pow_ne_zero _ hπ_ne)
      have h1' : 1 = φ (ub * ua⁻¹ * π ^ (n - m) : A_P) * c := mul_right_cancel₀ hφb_ne <| by
        calc 1 * φ (algebraMap A A_P b) = φ (algebraMap A A_P b) := one_mul _
          _ = φ (ub * ua⁻¹ * π ^ (n - m) : A_P) * φ (algebraMap A A_P a) := by conv_lhs => rw [hba, map_mul]
          _ = _ := by rw [hc]; ring
      have hexp1 : n - m = (n - m - 1) + 1 := by omega
      refine hmax π hπ_max (isUnit_iff_exists_inv.mpr ⟨φ (ub * ua⁻¹ * π ^ (n - m - 1) : A_P) * c, ?_⟩)
      calc φ π * (φ (ub * ua⁻¹ * π ^ (n - m - 1) : A_P) * c) = φ (ub * ua⁻¹ * (π ^ (n - m - 1) * π) : A_P) * c := by simp only [map_mul]; ring
        _ = φ (ub * ua⁻¹ * π ^ (n - m) : A_P) * c := by rw [← pow_succ, ← hexp1]
        _ = 1 := h1'.symm
    have hdiv : algebraMap A A_P b ∣ algebraMap A A_P a := by
      refine ⟨ua * ub⁻¹ * π ^ (m - n), ?_⟩
      rw [hua, hub, show π ^ m = π ^ n * π ^ (m - n) by rw [← pow_add, Nat.add_sub_cancel' hnm]]
      have : (ub : A_P) * (ub⁻¹ : A_Pˣ) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (ua : A_P) * (π ^ n * π ^ (m - n)) = (ua : A_P) * ((ub : A_P) * (ub⁻¹ : A_Pˣ)) * (π ^ n * π ^ (m - n)) := by rw [this, mul_one]
        _ = _ := by ring
    rcases hdiv with ⟨q, hq⟩; obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.primeCompl q; dsimp only at hrs
    refine ⟨s.1, s.2, r, IsLocalization.injective A_P P.primeCompl_le_nonZeroDivisors ?_⟩
    rw [map_mul, map_mul, hq, mul_left_comm, mul_comm (algebraMap A A_P s.1) q, hrs]
  · exact ⟨b, hbP, a, rfl⟩

/-- `PowerSeries ℂ`-valuation criterion for divisibility in a normal Noetherian `ℂ`-algebra domain. -/
theorem dvd_of_codimOne_powerSeries {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra ℂ A] {a b : A} (hb : b ≠ 0)
    (hreg : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 → b ∈ P →
      ∃ ψ : A →ₐ[ℂ] PowerSeries ℂ, RingHom.ker (PowerSeries.constantCoeff.comp ψ.toRingHom) = P ∧ (∃ p ∈ P, ψ p ≠ 0) ∧ PowerSeries.order (ψ b) ≤ PowerSeries.order (ψ a)) :
    b ∣ a := by
  refine dvd_of_codimOne_localHom hb fun P _ hht hbP ↦ ?_
  rcases hreg P hht hbP with ⟨ψ, hker, ⟨p, hpP, hp_ne⟩, hord⟩
  let A_P := Localization.AtPrime P
  have hunit : ∀ s : P.primeCompl, IsUnit (ψ.toRingHom s.1) := fun s ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (hker ▸ h0))
  let φ : A_P →+* PowerSeries ℂ := IsLocalization.lift hunit
  have hφ_comp : ∀ x : A, φ (algebraMap A A_P x) = ψ x := fun x ↦ IsLocalization.lift_eq hunit x
  refine ⟨PowerSeries ℂ, inferInstance, inferInstance, φ, fun x hx hxu ↦ ?_, ⟨p, hpP, by rw [hφ_comp]; exact hp_ne⟩, ?_⟩
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A_P, IsLocalization.mem_map_algebraMap_iff P.primeCompl A_P] at hx
    obtain ⟨⟨p', s⟩, hsp⟩ := hx
    have hmul : ψ s.1 * φ x = ψ p'.1 := by rw [← hφ_comp, ← hφ_comp, ← map_mul, ← hsp, mul_comm]
    have hc : PowerSeries.constantCoeff (ψ s.1) * PowerSeries.constantCoeff (φ x) = 0 := by
      have := congrArg PowerSeries.constantCoeff hmul; rw [map_mul] at this
      exact this.trans (by change p'.1 ∈ RingHom.ker (PowerSeries.constantCoeff.comp ψ.toRingHom); rw [hker]; exact p'.2)
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hxu).ne_zero ((mul_eq_zero.mp hc).resolve_left fun h0 ↦ s.2 (hker ▸ h0))
  · rw [hφ_comp, hφ_comp]
    rcases eq_or_ne (ψ a) 0 with ha0 | ha0; · rw [ha0]; exact dvd_zero _
    have hb0 : ψ b ≠ 0 := fun hb0 ↦ by rw [hb0, PowerSeries.order_zero] at hord; exact ha0 (PowerSeries.order_eq_top.mp (top_le_iff.mp hord))
    have htoNat : (ψ b).order.toNat ≤ (ψ a).order.toNat := ENat.toNat_le_of_le_natCast (hord.trans_eq (PowerSeries.coe_toNat_order ha0).symm)
    obtain ⟨u, hu⟩ := (PowerSeries.isUnit_divided_by_X_pow_order hb0).exists_right_inv
    refine ⟨PowerSeries.X ^ ((ψ a).order.toNat - (ψ b).order.toNat) * (ψ a).divXPowOrder * u, ?_⟩
    symm; nth_rw 1 [← PowerSeries.X_pow_order_mul_divXPowOrder (f := ψ b)]
    calc (PowerSeries.X ^ (ψ b).order.toNat * (ψ b).divXPowOrder) * (PowerSeries.X ^ ((ψ a).order.toNat - (ψ b).order.toNat) * (ψ a).divXPowOrder * u)
        = (PowerSeries.X ^ (ψ b).order.toNat * PowerSeries.X ^ ((ψ a).order.toNat - (ψ b).order.toNat)) * ((ψ b).divXPowOrder * u) * (ψ a).divXPowOrder := by ring
      _ = PowerSeries.X ^ (ψ a).order.toNat * (ψ a).divXPowOrder := by rw [← pow_add, Nat.add_sub_cancel' htoNat, hu, mul_one]
      _ = ψ a := PowerSeries.X_pow_order_mul_divXPowOrder

/-- Holomorphic-ratio divisibility criterion on a normal Noetherian `ℂ`-algebra domain embedded in `HolomorphicHalfSpaceRing F`. -/
theorem dvd_of_codimOne_holomorphic {F : Type} [Field F] [NumberField F]
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra ℂ A] (ev : A →ₐ[ℂ] HolomorphicHalfSpaceRing F)
    {a b : A} (hb : b ≠ 0) (f : HolomorphicHalfSpaceRing F) (heq : ev a = ev b * f)
    (hreg : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 → b ∈ P →
      ∃ ψ : A →ₐ[ℂ] PowerSeries ℂ, (∃ toPS : HolomorphicHalfSpaceRing F →+* PowerSeries ℂ, ψ.toRingHom = toPS.comp ev.toRingHom) ∧
        RingHom.ker (PowerSeries.constantCoeff.comp ψ.toRingHom) = P ∧ (∃ p ∈ P, ψ p ≠ 0)) :
    b ∣ a := by
  refine dvd_of_codimOne_powerSeries hb fun P _ hht hbP ↦ ?_
  rcases hreg P hht hbP with ⟨ψ, ⟨toPS, hcomp⟩, hker, hp⟩; refine ⟨ψ, hker, hp, ?_⟩
  have ha' : ψ a = toPS (ev a) := congrArg (fun φ : A →+* PowerSeries ℂ ↦ φ a) hcomp
  have hb' : ψ b = toPS (ev b) := congrArg (fun φ : A →+* PowerSeries ℂ ↦ φ b) hcomp
  rw [ha', heq, map_mul, ← hb']; exact le_self_add.trans (PowerSeries.le_order_mul _ _)

/-- Glues local sections of an invertible sheaf representing the same rational function over an open cover of an integral scheme into a unique global section. -/
theorem existsUnique_globalSection_of_local_rationalFunction {Y : Scheme.{u}} [IsIntegral Y]
    (ℒ : InvertibleSheaf Y) {U₀ : Y.Opens} (e₀ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over U₀) PUnit ≅ ℒ.obj.over U₀)
    (hU₀ : Dense (U₀ : Set Y)) {ι : Type*} (U : ι → Y.Opens) (hU_cover : ⨆ i, U i = ⊤) (q : Y.functionField)
    (hlocal : ∀ i [Nonempty (U i)], ∃ s : Γ(ℒ.obj, U i), Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ (U i) s = q) :
    ∃! s : Γ(ℒ.obj, ⊤), Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ ⊤ s = q := by
  classical
  let s_loc : ∀ i, Γ(ℒ.obj, U i) := fun i ↦ if h : Nonempty (U i) then Classical.choose (hlocal i) else 0
  have hs_loc : ∀ i [Nonempty (U i)], Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ (U i) (s_loc i) = q :=
    fun i hi ↦ by dsimp only [s_loc]; split_ifs; exact Classical.choose_spec (hlocal i)
  have hcompat : TopCat.Presheaf.IsCompatible ℒ.obj.presheaf U s_loc := fun i j ↦ by
    by_cases hij : Nonempty (U i ⊓ U j : Y.Opens)
    · have : Nonempty (U i) := ⟨⟨hij.some.1, hij.some.2.1⟩⟩; have : Nonempty (U j) := ⟨⟨hij.some.1, hij.some.2.2⟩⟩
      refine Scheme.Modules.rationalFunction_injective ℒ.obj e₀ hU₀ (U i ⊓ U j) ?_
      rw [Scheme.Modules.rationalFunction_map, Scheme.Modules.rationalFunction_map, hs_loc i, hs_loc j]
    · exact TopCat.Presheaf.section_ext ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ (U i ⊓ U j) _ _ fun x hx ↦ (hij ⟨⟨x, hx⟩⟩).elim
  obtain ⟨s, hs_res, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    U ⊤ (fun i ↦ (U i).leTop) (fun x _ ↦ hU_cover ▸ Opens.mem_top x) s_loc hcompat
  obtain ⟨i₀, hi₀⟩ := Opens.mem_iSup.mp (hU_cover ▸ Opens.mem_top (genericPoint Y))
  have : Nonempty (U i₀) := ⟨⟨genericPoint Y, hi₀⟩⟩
  have hsq : Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ ⊤ s = q := by
    have hres : ℒ.obj.presheaf.map (U i₀).leTop.op s = s_loc i₀ := hs_res i₀
    rw [← Scheme.Modules.rationalFunction_map ℒ.obj e₀ hU₀ (U i₀).leTop s, hres, hs_loc i₀]
  exact ⟨s, hsq, fun s' hs' ↦ Scheme.Modules.rationalFunction_injective ℒ.obj e₀ hU₀ ⊤ (hs'.trans hsq.symm)⟩

/-- Glues a rational section `q ∈ K(Y)` into a unique global section of an invertible sheaf `ℒ` whenever `q` has regular local coordinates `b_i ∣ a_i` on every chart of a trivializing cover. -/
theorem existsUnique_globalSection_of_local_dvd {Y : Scheme.{u}} [IsIntegral Y]
    (ℒ : InvertibleSheaf Y) {U₀ : Y.Opens} (e₀ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over U₀) PUnit ≅ ℒ.obj.over U₀)
    (hU₀ : Dense (U₀ : Set Y)) {ι : Type*} (U : ι → Y.Opens) (hU_cover : ⨆ i, U i = ⊤)
    (t : ∀ i, _root_.SheafOfModules.free (R := Y.ringCatSheaf.over (U i)) PUnit ≅ ℒ.obj.over (U i)) (q : Y.functionField)
    (hdvd : ∀ i [Nonempty (U i)], ∃ a b : Γ(Y, U i), b ≠ 0 ∧ b ∣ a ∧
      Y.germToFunctionField (U i) b * q = Y.germToFunctionField (U i) a * Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ (U i) (Scheme.Modules.trivializationGenerator ℒ.obj (t i))) :
    ∃! s : Γ(ℒ.obj, ⊤), Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ ⊤ s = q := by
  refine existsUnique_globalSection_of_local_rationalFunction ℒ e₀ hU₀ U hU_cover q fun i _ ↦ ?_
  rcases hdvd i with ⟨a, b, hb, ⟨r, rfl⟩, hmul⟩
  refine ⟨r • Scheme.Modules.trivializationGenerator ℒ.obj (t i), ?_⟩
  rw [Scheme.Modules.rationalFunction_smul]
  rw [map_mul, mul_assoc] at hmul
  exact (mul_left_cancel₀ ((map_ne_zero_iff _ (Y.germToFunctionField_injective (U i))).mpr hb) hmul).symm
end CodimOneHolomorphic
section SheetToGlobal

/-- Packages `ComponentGAGAData` from a rational-function extraction over `SheetedCoverData` + codimension-1 DVR-pullback regularity + global invertible-sheaf gluing on `Y`. -/
def mkComponentGAGAData_of_rational_criterion {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {Y : Scheme.{0}} [IsIntegral Y] (ℒ : InvertibleSheaf Y) [Module ℂ Γ(ℒ.obj, ⊤)]
    (an : Γ(ℒ.obj, ⊤) →ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c) (an_injective : Function.Injective an)
    (w : ℕ) (hw : 0 < w) (f₀ : HolomorphicHalfSpaceRing F) (hf₀_mem : f₀ ∈ classicalPrincipalSubmodule P w 𝔪 c) (hf₀_ne : f₀ ≠ 0)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F) (hf_basis_mem : ∀ i, f_basis i ∈ classicalPrincipalSubmodule P w 𝔪 c)
    (exists_shift : ∃ (r : ℕ) (h : HolomorphicHalfSpaceRing F), 0 < r ∧ h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c ∧ h ≠ 0)
    {U₀ : Y.Opens} (e₀ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over U₀) PUnit ≅ ℒ.obj.over U₀) (hU₀ : Dense (U₀ : Set Y))
    {ι : Type*} (U : ι → Y.Opens) (hU_cover : ⨆ i, U i = ⊤) (t : ∀ i, _root_.SheafOfModules.free (R := Y.ringCatSheaf.over (U i)) PUnit ≅ ℒ.obj.over (U i))
    (hNoeth : ∀ i, IsNoetherianRing Γ(Y, U i)) (hIC : ∀ i, IsIntegrallyClosed Γ(Y, U i)) {e : ℕ}
    (extract : ∀ (f : ClassicalPrincipalForms P k 𝔪 c) (r : ℕ) (h : HolomorphicHalfSpaceRing F),
      0 < r → h ∈ classicalPrincipalSubmodule P ((r * w : ℕ) - k) 𝔪 c → h ≠ 0 →
      (∃ (Q : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]), Q ≠ 0 ∧
        letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
        Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis i) / algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
          (algebraMap (HolomorphicHalfSpaceRing F) _ (⟨f.1, f.2.1.2⟩ * h) / algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r)) = 0) →
      ∃ D : SheetedCoverData (Fintype.card (InfinitePlace F)) e,
        ∀ (Q₀ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (A : Fin e → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ), Q₀ ≠ 0 →
          (∀ x, MvPolynomial.eval x D.P ≠ 0 → MvPolynomial.eval x Q₀ ≠ 0 ∧
            ∀ j : Fin e, MvPolynomial.eval x Q₀ * D.h x j = ∑ m : Fin e, MvPolynomial.eval x (A m) * (D.α x j) ^ (m : ℕ)) →
          ∃ q : Y.functionField, (∀ s : Γ(ℒ.obj, ⊤), Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ ⊤ s = q → an s = f) ∧
            (∀ i [Nonempty (U i)], ∃ a b : Γ(Y, U i), b ≠ 0 ∧
              Y.germToFunctionField (U i) b * q = Y.germToFunctionField (U i) a * Scheme.Modules.rationalFunction ℒ.obj e₀ hU₀ (U i) (Scheme.Modules.trivializationGenerator ℒ.obj (t i)) ∧
              (∀ (P' : Ideal Γ(Y, U i)) [P'.IsPrime], P'.height = 1 → b ∈ P' →
                ∃ (R : Type*) (_ : CommRing R) (_ : IsDomain R) (φ : Localization.AtPrime P' →+* R),
                  (∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P'), ¬ IsUnit (φ x)) ∧
                  (∃ p ∈ P', φ (algebraMap Γ(Y, U i) (Localization.AtPrime P') p) ≠ 0) ∧
                  φ (algebraMap Γ(Y, U i) (Localization.AtPrime P') b) ∣ φ (algebraMap Γ(Y, U i) (Localization.AtPrime P') a)))) :
    ComponentGAGAData F P k 𝔪 c where
  AlgSections := Γ(ℒ.obj, ⊤); an := an; an_injective := an_injective; w := w; hw := hw
  f₀ := f₀; hf₀_mem := hf₀_mem; hf₀_ne := hf₀_ne; f_basis := f_basis; hf_basis_mem := hf_basis_mem; exists_shift := exists_shift
  sheet_to_global f r h hr hh hh_ne hQ := by
    rcases extract f r h hr hh hh_ne hQ with ⟨D, hD⟩; rcases exists_rational_sheet_expr D with ⟨Q₀, A, hQ₀, h_eq⟩
    rcases hD Q₀ A hQ₀ h_eq with ⟨q, hq_an, hq_loc⟩
    obtain ⟨s, hs, -⟩ := existsUnique_globalSection_of_local_dvd ℒ e₀ hU₀ U hU_cover t q fun i _ ↦ by
      rcases hq_loc i with ⟨a, b, hb, hmul, hreg⟩
      have : IsDomain Γ(Y, U i) := Function.Injective.isDomain (Y.germToFunctionField (U i)).hom (Y.germToFunctionField_injective (U i))
      have := hNoeth i; have := hIC i; exact ⟨a, b, hb, dvd_of_codimOne_localHom hb hreg, hmul⟩
    exact ⟨s, hq_an s hs⟩
end SheetToGlobal
end Lib.HilbertModularForms.Geometry.Engine
