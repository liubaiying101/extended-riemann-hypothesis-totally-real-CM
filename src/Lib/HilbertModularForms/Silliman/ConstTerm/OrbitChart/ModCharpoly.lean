module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Characteristic Polynomial of Modular Multiplication (`ModCharpoly`)

`modMulMatrix`, `modCharpoly`, `modCharpoly_eval₂_eq_zero`, `modCharpoly_map_eq_prod`, and
`norm_coeff_prod_X_sub_C_le`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Classical Matrix Polynomial

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

/-- Matrix of multiplication by `∑ r : Fin e, C (A r) * X^r` modulo a monic degree-`e` polynomial
`R` in the monomial basis `1, X, ..., X^{e-1}`. -/
def modMulMatrix {R₀ : Type*} [CommRing R₀] {e : ℕ} (R : R₀[X]) (A : Fin e → R₀) :
    Matrix (Fin e) (Fin e) R₀ :=
  let P_A : R₀[X] := ∑ r : Fin e, Polynomial.C (A r) * Polynomial.X ^ (r : ℕ)
  fun i j ↦ ((P_A * Polynomial.X ^ (j : ℕ)) %ₘ R).coeff (i : ℕ)

/-- Characteristic polynomial of `modMulMatrix R A`. -/
def modCharpoly {R₀ : Type*} [CommRing R₀] {e : ℕ} (R : R₀[X]) (A : Fin e → R₀) : R₀[X] :=
  (modMulMatrix R A).charpoly

lemma modCharpoly_monic {R₀ : Type*} [CommRing R₀] {e : ℕ} (R : R₀[X]) (A : Fin e → R₀) :
    (modCharpoly R A).Monic :=
  Matrix.charpoly_monic _

lemma modCharpoly_natDegree {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] {e : ℕ}
    (R : R₀[X]) (A : Fin e → R₀) :
    (modCharpoly R A).natDegree = e := by
  rw [modCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma modMulMatrix_eigen_rel {R₀ K : Type*} [CommRing R₀] [Field K] {e : ℕ}
    (R : R₀[X]) (hR : R.Monic) (hR_deg : R.natDegree = e) (A : Fin e → R₀)
    (φ : R₀ →+* K) {α : K} (hα : R.eval₂ φ α = 0) (j : Fin e) :
    ((modMulMatrix R A).map φ)ᵀ.mulVec (fun i : Fin e ↦ α ^ (i : ℕ)) j =
      (∑ r : Fin e, φ (A r) * α ^ (r : ℕ)) * α ^ (j : ℕ) := by
  have : Nontrivial R₀ := φ.domain_nontrivial
  let P_A : R₀[X] := ∑ r : Fin e, Polynomial.C (A r) * Polynomial.X ^ (r : ℕ)
  let rem := (P_A * Polynomial.X ^ (j : ℕ)) %ₘ R
  have hdiv : rem + R * ((P_A * Polynomial.X ^ (j : ℕ)) /ₘ R) = P_A * Polynomial.X ^ (j : ℕ) :=
    Polynomial.modByMonic_add_div (P_A * Polynomial.X ^ (j : ℕ)) R
  have hrem_deg : rem.natDegree < e ∨ rem = 0 := by
    by_cases h0 : rem = 0
    · exact Or.inr h0
    · left; rw [← hR_deg]
      have hdeg := Polynomial.degree_modByMonic_lt (P_A * Polynomial.X ^ (j : ℕ)) hR
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hR.ne_zero] at hdeg
      exact_mod_cast hdeg
  have hev := congrArg (Polynomial.eval₂ φ α) hdiv
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hα, zero_mul, add_zero,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hev
  have hPA_ev : P_A.eval₂ φ α = ∑ r : Fin e, φ (A r) * α ^ (r : ℕ) := by
    change Polynomial.eval₂RingHom φ α P_A = _
    simp [P_A, map_sum, map_mul, map_pow]
  have hrem_ev : rem.eval₂ φ α = ∑ i : Fin e, φ (rem.coeff (i : ℕ)) * α ^ (i : ℕ) := by
    rcases hrem_deg with hlt | h0
    · rw [Polynomial.eval₂_eq_sum_range' φ (n := e) hlt, ← Fin.sum_univ_eq_sum_range]
    · simp [h0]
  rw [hPA_ev, hrem_ev] at hev
  exact hev

lemma modCharpoly_eval₂_eq_zero {R₀ K : Type*} [CommRing R₀] [Field K] {e : ℕ} (he : 0 < e)
    (R : R₀[X]) (hR : R.Monic) (hR_deg : R.natDegree = e) (A : Fin e → R₀)
    (φ : R₀ →+* K) {α : K} (hα : R.eval₂ φ α = 0) :
    (modCharpoly R A).eval₂ φ (∑ r : Fin e, φ (A r) * α ^ (r : ℕ)) = 0 := by
  let M : Matrix (Fin e) (Fin e) K := ((modMulMatrix R A).map φ)ᵀ
  let v : Fin e → K := fun i ↦ α ^ (i : ℕ)
  let μ : K := ∑ r : Fin e, φ (A r) * α ^ (r : ℕ)
  have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, he⟩; simp [v] at this
  have heig : M.mulVec v = μ • v := funext (modMulMatrix_eigen_rel R hR hR_deg A φ hα)
  have hdet : (Matrix.scalar (Fin e) μ - M).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, heig]
    ext j; simp [Matrix.scalar_apply]
  have hmap : (modCharpoly R A).map φ = M.charpoly := by
    rw [modCharpoly, ← Matrix.charpoly_map, ← Matrix.charpoly_transpose]
  rw [← Polynomial.eval_map, hmap, Matrix.eval_charpoly]
  exact hdet

lemma modCharpoly_map_eq_prod {R₀ K : Type*} [CommRing R₀] [Field K] {e : ℕ}
    (R : R₀[X]) (hR : R.Monic) (hR_deg : R.natDegree = e) (A : Fin e → R₀)
    (φ : R₀ →+* K) (αs : Fin e → K) (hinj : Function.Injective αs)
    (hroots : ∀ k : Fin e, R.eval₂ φ (αs k) = 0) :
    (modCharpoly R A).map φ =
      ∏ k : Fin e, (Polynomial.X - Polynomial.C (∑ r : Fin e, φ (A r) * (αs k) ^ (r : ℕ))) := by
  let M : Matrix (Fin e) (Fin e) K := ((modMulMatrix R A).map φ)ᵀ
  let V : Matrix (Fin e) (Fin e) K := (Matrix.vandermonde αs)ᵀ
  let μ : Fin e → K := fun k ↦ ∑ r : Fin e, φ (A r) * (αs k) ^ (r : ℕ)
  have hV_det : IsUnit V.det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hinj.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))).isUnit
  have hMV : M * V = V * Matrix.diagonal μ := by
    ext j k
    have hcol : (M * V) j k = M.mulVec (fun i ↦ (αs k) ^ (i : ℕ)) j := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply]
    rw [hcol, modMulMatrix_eigen_rel R hR hR_deg A φ (hroots k) j]
    simp [V, Matrix.vandermonde_apply, Matrix.mul_diagonal, mul_comm, μ]
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr hV_det
  have hsim : M.charpoly = (Matrix.diagonal μ).charpoly := by
    have hconj : (↑U⁻¹ : Matrix (Fin e) (Fin e) K) * M * (↑U : Matrix (Fin e) (Fin e) K) =
        Matrix.diagonal μ := by
      rw [mul_assoc, hU, hMV, ← hU, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← hconj, Matrix.charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  rw [modCharpoly, ← Matrix.charpoly_map, ← Matrix.charpoly_transpose, hsim, Matrix.charpoly_diagonal]

private lemma norm_coeff_finset_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ j ∈ s, ‖a j‖ ≤ B) :
    ∀ k : ℕ, ‖(∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff k‖ ≤
      (s.card.choose k : ℝ) * B ^ (s.card - k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k; cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | @insert x s hx ih =>
    intro k
    have hax : ‖a x‖ ≤ B := ha x (Finset.mem_insert_self x s)
    have ih' := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hx, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Finset.card_insert_of_notMem hx]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, pow_succ']
      exact mul_le_mul hax (by simpa using ih' 0) (norm_nonneg _) hB
    | succ k =>
      rw [Polynomial.coeff_X_mul, Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.succ_sub_succ]
      refine (norm_sub_le _ _).trans (add_le_add (ih' k) ?_)
      rw [norm_mul]
      by_cases hks : k < s.card
      · have hexp : s.card - k = (s.card - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        exact (mul_le_mul hax (ih' (k + 1)) (norm_nonneg _) hB).trans_eq (by ring)
      · have h0 : s.card.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h1 := ih' (k + 1); rw [h0, Nat.cast_zero, zero_mul] at h1
        rw [h0, Nat.cast_zero, zero_mul, norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)),
          norm_zero, mul_zero]

lemma norm_coeff_prod_X_sub_C_le {e : ℕ} (a : Fin e → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ j : Fin e, ‖a j‖ ≤ B) (k : ℕ) :
    ‖(∏ j : Fin e, (Polynomial.X - Polynomial.C (a j))).coeff k‖ ≤ (e.choose k : ℝ) * B ^ (e - k) := by
  simpa using norm_coeff_finset_prod_X_sub_C_le Finset.univ a hB (fun j _ ↦ ha j) k

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
