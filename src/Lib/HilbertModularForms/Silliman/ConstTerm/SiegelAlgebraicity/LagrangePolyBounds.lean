module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cauchy Root Bounds, Polynomial Growth, and Lagrange Division Identity (`LagrangePolyBounds`)

1. `cauchy_root_bound`: for monic `p : Polynomial ℂ` and root `ζ`, `‖ζ‖ ≤ 1 + ∑_{i < deg p} ‖p.coeff i‖`.
2. `norm_mvPolynomial_eval_le_poly`: `‖Q(t)‖ ≤ C * (1 + ‖t‖)^N` for `Q : MvPolynomial (Fin g) ℂ`.
3. `norm_monic_mvPoly_root_le` & `norm_scaled_poly_root_le`: uniform polynomial growth bounds on
   roots of `μ(t, X) = 0` and scaled roots `P_top(t) * ζ` of `∑_{j ≤ d} R_j(t) ζ^j = 0`.
4. `lagrangeDivCoeff` & `lagrangeDivCoeff_identities`: explicit `H_r(Y)` satisfying
   `(x - y) * ∑ H_r(y) x^r = μ(x) - μ(y)` and `∑ H_r(y) y^r = μ'(y)`.
-/

@[expose] public section

noncomputable section

open Complex Polynomial
open scoped Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section LagrangePolyBounds

/-- Cauchy's root bound for a monic complex polynomial. -/
lemma cauchy_root_bound (p : Polynomial ℂ) (hp : p.Monic) {ζ : ℂ} (hζ : p.eval ζ = 0) :
    ‖ζ‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  by_cases hle1 : ‖ζ‖ ≤ 1
  · linarith [Finset.sum_nonneg (s := Finset.range p.natDegree) fun i _ ↦ norm_nonneg (p.coeff i)]
  · push Not at hle1
    have hd_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C] at hζ
      have h1 : p.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, hd0] using hp
      exact one_ne_zero (h1 ▸ hζ)
    have hsplit : ζ ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * ζ ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hζ
      exact eq_neg_of_add_eq_zero_right hζ
    have hnorm : ‖ζ‖ ^ p.natDegree ≤
        (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖ζ‖ ^ (p.natDegree - 1) := by
      rw [← norm_pow, hsplit, norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hle1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (norm_nonneg _)
    have hpow_pos : 0 < ‖ζ‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
    have hle_sum : ‖ζ‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
      apply le_of_mul_le_mul_right _ hpow_pos
      rw [← pow_succ', show p.natDegree - 1 + 1 = p.natDegree by omega]
      exact hnorm
    linarith

/-- Every `Q ∈ MvPolynomial (Fin g) ℂ` has polynomial norm growth `‖Q(t)‖ ≤ C * (1 + ‖t‖)^N`. -/
lemma norm_mvPolynomial_eval_le_poly {g : ℕ} (Q : MvPolynomial (Fin g) ℂ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ t : Fin g → ℂ, ‖MvPolynomial.eval t Q‖ ≤ C * (1 + ‖t‖) ^ N := by
  let N : ℕ := Q.totalDegree
  let C : ℝ := ∑ d ∈ Q.support, ‖Q.coeff d‖
  refine ⟨C, N, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun t ↦ ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  have h1 : ∏ i : Fin g, ‖t i ^ d i‖ ≤ ∏ i : Fin g, (1 + ‖t‖) ^ d i := by
    gcongr with i
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm t i).trans (by linarith)) _
  refine h1.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (by linarith [norm_nonneg t])
    (by
      have hdeg := MvPolynomial.le_totalDegree hd
      simpa [Finsupp.sum_fintype] using hdeg)

/-- Uniform polynomial growth bound on roots of a monic polynomial `μ ∈ (ℂ[X₁..X_g])[Y]`. -/
lemma norm_monic_mvPoly_root_le {g : ℕ} (μ : Polynomial (MvPolynomial (Fin g) ℂ)) (hμ : μ.Monic) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (t : Fin g → ℂ) (lam : ℂ), (μ.map (MvPolynomial.eval t)).eval lam = 0 →
        ‖lam‖ ≤ C * (1 + ‖t‖) ^ N := by
  let d := μ.natDegree
  choose C_i N_i hC_nn hC_bd using fun i : Fin d ↦ norm_mvPolynomial_eval_le_poly (μ.coeff i.1)
  let N : ℕ := Finset.univ.sup N_i
  let C : ℝ := 1 + ∑ i : Fin d, C_i i
  refine ⟨C, N, add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hC_nn i), fun t lam hlam ↦ ?_⟩
  have h1t : 1 ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
  have hmon_t : (μ.map (MvPolynomial.eval t)).Monic := hμ.map _
  have hcb := cauchy_root_bound _ hmon_t hlam
  rw [hμ.natDegree_map] at hcb
  calc ‖lam‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖(μ.map (MvPolynomial.eval t)).coeff i‖ := hcb
    _ ≤ 1 * (1 + ‖t‖) ^ N + ∑ i : Fin d, C_i i * (1 + ‖t‖) ^ N := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine add_le_add (by simpa using one_le_pow₀ h1t) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Polynomial.coeff_map]
      exact (hC_bd i t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1t (Finset.le_sup (f := N_i) (Finset.mem_univ i))) (hC_nn i))
    _ = C * (1 + ‖t‖) ^ N := by dsimp only [C]; rw [← Finset.sum_mul]; ring

/-- Uniform polynomial growth bound on `P_top(t) * ζ` whenever `∑_{j ≤ d} R_j(t) ζ^j = 0` (`1 ≤ d`). -/
lemma norm_scaled_poly_root_le {g d : ℕ} (hd : 1 ≤ d)
    (R : Fin (d + 1) → MvPolynomial (Fin g) ℂ) :
    let P_top := R (Fin.last d)
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (t : Fin g → ℂ) (ζ : ℂ),
        (∑ j : Fin (d + 1), MvPolynomial.eval t (R j) * ζ ^ j.1 = 0) →
        ‖MvPolynomial.eval t P_top * ζ‖ ≤ C * (1 + ‖t‖) ^ N := by
  intro P_top
  choose C_j N_j hC_nn hC_bd using fun j : Fin d ↦
    norm_mvPolynomial_eval_le_poly (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1))
  let N : ℕ := Finset.univ.sup N_j
  let C : ℝ := 1 + ∑ j : Fin d, C_j j
  refine ⟨C, N, add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ hC_nn j), fun t ζ hrel ↦ ?_⟩
  have h1t : 1 ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
  let q_mon : Polynomial ℂ := Polynomial.X ^ d +
    ∑ j : Fin d, Polynomial.C (MvPolynomial.eval t (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1))) *
      Polynomial.X ^ j.1
  have hdeg_lt : (∑ j : Fin d, Polynomial.C (MvPolynomial.eval t
      (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1))) * Polynomial.X ^ j.1).degree <
      (Polynomial.X ^ d : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ ↦ ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr j.2)
  have hq_monic : q_mon.Monic := (Polynomial.monic_X_pow d).add_of_left hdeg_lt
  have hq_deg : q_mon.natDegree = d := by
    have hlt : (∑ j : Fin d, Polynomial.C (MvPolynomial.eval t
        (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1))) * Polynomial.X ^ j.1).natDegree < d := by
      by_cases h0 : (∑ j : Fin d, Polynomial.C (MvPolynomial.eval t
          (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1))) * Polynomial.X ^ j.1) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
        simpa [Polynomial.degree_X_pow] using hdeg_lt
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
      Polynomial.natDegree_X_pow]
  have hq_root : q_mon.eval (MvPolynomial.eval t P_top * ζ) = 0 := by
    have hmul := congrArg (· * MvPolynomial.eval t P_top ^ (d - 1)) hrel
    rw [zero_mul, Finset.sum_mul, Fin.sum_univ_castSucc] at hmul
    dsimp only [q_mon]
    rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      show Polynomial.eval (MvPolynomial.eval t P_top * ζ)
          (∑ j : Fin d, Polynomial.C (MvPolynomial.eval t (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1))) *
            Polynomial.X ^ j.1) =
        ∑ j : Fin d, MvPolynomial.eval t (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1)) *
          (MvPolynomial.eval t P_top * ζ) ^ j.1 from by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp]
    rw [← hmul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, mul_pow]
      have hexp : d - 1 - j.1 + j.1 = d - 1 := Nat.sub_add_cancel (by omega)
      calc MvPolynomial.eval t (R ⟨j.1, _⟩) * MvPolynomial.eval t P_top ^ (d - 1 - j.1) *
              (MvPolynomial.eval t P_top ^ j.1 * ζ ^ j.1)
          = MvPolynomial.eval t (R ⟨j.1, _⟩) * ζ ^ j.1 *
              (MvPolynomial.eval t P_top ^ (d - 1 - j.1) * MvPolynomial.eval t P_top ^ j.1) := by ring
        _ = _ := by rw [← pow_add, hexp]; rfl
    · rw [mul_pow, show MvPolynomial.eval t (R (Fin.last d)) = MvPolynomial.eval t P_top from rfl,
        mul_right_comm, ← pow_succ', show d - 1 + 1 = d by omega]; rfl
  have hcb := cauchy_root_bound q_mon hq_monic hq_root
  rw [hq_deg] at hcb
  calc ‖MvPolynomial.eval t P_top * ζ‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖q_mon.coeff i‖ := hcb
    _ ≤ 1 * (1 + ‖t‖) ^ N + ∑ j : Fin d, C_j j * (1 + ‖t‖) ^ N := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine add_le_add (by simpa using one_le_pow₀ h1t) (Finset.sum_le_sum fun j _ ↦ ?_)
      have hcoeff_j : q_mon.coeff j.1 = MvPolynomial.eval t (R ⟨j.1, by omega⟩ * P_top ^ (d - 1 - j.1)) := by
        dsimp only [q_mon]
        have hsum_c : (∑ j' : Fin d,
            Polynomial.C (MvPolynomial.eval t (R ⟨j'.1, by omega⟩ * P_top ^ (d - 1 - j'.1))) *
              Polynomial.X ^ j'.1).coeff j.1 =
            ∑ j' : Fin d,
              (Polynomial.C (MvPolynomial.eval t (R ⟨j'.1, by omega⟩ * P_top ^ (d - 1 - j'.1))) *
                Polynomial.X ^ j'.1).coeff j.1 := map_sum (Polynomial.lcoeff ℂ j.1) _ _
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right j.2.ne, zero_add, hsum_c,
          Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
        · intro j' _ hj'; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h ↦ hj' (Fin.ext h.symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hcoeff_j]
      exact (hC_bd j t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1t (Finset.le_sup (f := N_j) (Finset.mem_univ j))) (hC_nn j))
    _ = C * (1 + ‖t‖) ^ N := by dsimp only [C]; rw [← Finset.sum_mul]; ring

/-- Lagrange division polynomial `H_r(Y) = ∑_{m=r+1}^d c_m Y^{m-1-r}` for `μ ∈ R[X]` of degree `d`. -/
def lagrangeDivCoeff {R : Type*} [CommRing R] (μ : Polynomial R) (d : ℕ) (r : Fin d) :
    Polynomial R :=
  ∑ m ∈ Finset.Ico (r.1 + 1) (d + 1), Polynomial.C (μ.coeff m) * Polynomial.X ^ (m - 1 - r.1)

/-- Polynomial division identity `(x - y) * ∑_{r < d} H_r(y) x^r = μ(x) - μ(y)` and diagonal
evaluation `∑_{r < d} H_r(y) y^r = μ'(y)` for `deg μ ≤ d`. -/
lemma lagrangeDivCoeff_identities {R : Type*} [CommRing R] (μ : Polynomial R) {d : ℕ}
    (hdeg : μ.natDegree ≤ d) (x y : R) :
    (x - y) * (∑ r : Fin d, (lagrangeDivCoeff μ d r).eval y * x ^ r.1) = μ.eval x - μ.eval y ∧
    (∑ r : Fin d, (lagrangeDivCoeff μ d r).eval y * y ^ r.1) = (Polynomial.derivative μ).eval y := by
  have hswap (z : R) :
      ∑ r : Fin d, (lagrangeDivCoeff μ d r).eval y * z ^ r.1 =
        ∑ m ∈ Finset.Ico 1 (d + 1), μ.coeff m * ∑ r ∈ Finset.range m, y ^ (m - 1 - r) * z ^ r := by
    simp_rw [lagrangeDivCoeff, ← Polynomial.coe_evalRingHom, map_sum,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨r, m⟩ hm
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ico, true_and] at hm
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp; omega, hm.2⟩,
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · rintro ⟨r₁, m₁⟩ _ ⟨r₂, m₂⟩ _ h
      have hfst : m₁ = m₂ := congrArg Sigma.fst h
      have hsnd : r₁.1 = r₂.1 := by simpa using congrArg Sigma.snd h
      exact Sigma.ext (Fin.ext hsnd) (by simpa [Fin.ext hsnd] using hfst)
    · rintro ⟨m, r⟩ hm
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hm
      refine ⟨⟨⟨r, by omega⟩, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ico.mpr ⟨by dsimp; omega, hm.1.2⟩⟩, rfl⟩
    · rintro ⟨r, m⟩ _; ring
  constructor
  · rw [hswap x, Finset.mul_sum]
    have hgeom (m : ℕ) (_ : 1 ≤ m) :
        (x - y) * (μ.coeff m * ∑ r ∈ Finset.range m, y ^ (m - 1 - r) * x ^ r) =
          μ.coeff m * x ^ m - μ.coeff m * y ^ m := by
      have h1 : (x - y) * ∑ r ∈ Finset.range m, x ^ r * y ^ (m - 1 - r) = x ^ m - y ^ m := by
        simpa [mul_comm] using geom_sum₂_mul x y m
      have h2 : ∑ r ∈ Finset.range m, y ^ (m - 1 - r) * x ^ r =
          ∑ r ∈ Finset.range m, x ^ r * y ^ (m - 1 - r) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [h2, mul_left_comm, h1, mul_sub]
    rw [Finset.sum_congr rfl fun m hm ↦ hgeom m (Finset.mem_Ico.mp hm).1, Finset.sum_sub_distrib,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d)]
    ring
  · rw [hswap y]
    have hdiag (m : ℕ) (_ : 1 ≤ m) :
        μ.coeff m * ∑ r ∈ Finset.range m, y ^ (m - 1 - r) * y ^ r =
          (m : R) * μ.coeff m * y ^ (m - 1) := by
      have h1 : ∑ r ∈ Finset.range m, y ^ (m - 1 - r) * y ^ r = (m : R) * y ^ (m - 1) := by
        have hterm (r : ℕ) (hr : r ∈ Finset.range m) : y ^ (m - 1 - r) * y ^ r = y ^ (m - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1]; ring
    rw [Finset.sum_congr rfl fun m hm ↦ hdiag m (Finset.mem_Ico.mp hm).1,
      Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_of_le (((Polynomial.natDegree_derivative_le μ).trans (Nat.sub_le _ _)).trans hdeg)),
      Finset.sum_range_succ, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg),
      zero_mul, zero_mul, add_zero]
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega)
    · intro m₁ hm₁ m₂ hm₂ h; have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega
    · intro k hk
      exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
    · intro m hm
      rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by have := Finset.mem_Ico.mp hm; omega]
      have hm1 : (m : R) = ((m - 1 : ℕ) : R) + 1 := by
        have hnat : ((m - 1 + 1 : ℕ) : R) = (m : R) := by
          rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hm).1]
        simpa [Nat.cast_add, Nat.cast_one] using hnat.symm
      rw [hm1]; ring

end LagrangePolyBounds

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
