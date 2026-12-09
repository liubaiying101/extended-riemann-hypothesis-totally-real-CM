module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Multivariate Ultrametric Newton–Hensel Lifting over Banach Algebras

* `matNorm`, `norm_mulVec_le`: sup-entry norm on square matrices and `mulVec` bound.
* `evalSys`, `jacSys`, `exists_taylor_bound_evalSys`: ultrametric Taylor remainder bounds.
* `existsUnique_mvNewton_root`, `exists_mvNewton_lift_of_approx`: multivariate ultrametric
  Newton–Hensel root theorem and parameterized implicit-function lift.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPolynomial

section MatrixNorm
variable {m : ℕ} {B : Type*} [NormedCommRing B]

/-- Sup-entry norm on square `m × m` matrices over a normed commutative ring. -/
def matNorm (M : Matrix (Fin m) (Fin m) B) : ℝ := ⨆ i, ⨆ j, ‖M i j‖

theorem matNorm_nonneg (M : Matrix (Fin m) (Fin m) B) : 0 ≤ matNorm M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [matNorm]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hm⟩
      (le_ciSup_of_le (Set.finite_range (fun j ↦ ‖M ⟨0, hm⟩ j‖)).bddAbove ⟨0, hm⟩ (norm_nonneg _))

theorem norm_entry_le_matNorm (M : Matrix (Fin m) (Fin m) B) (i j : Fin m) : ‖M i j‖ ≤ matNorm M :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i (le_ciSup (Set.finite_range (fun j ↦ ‖M i j‖)).bddAbove j)

theorem matNorm_le_of_forall_le {M : Matrix (Fin m) (Fin m) B} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, ‖M i j‖ ≤ C) : matNorm M ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [matNorm] using hC
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; exact ciSup_le fun i ↦ ciSup_le fun j ↦ h i j

theorem norm_mulVec_le [IsUltrametricDist B] (M : Matrix (Fin m) (Fin m) B) (v : Fin m → B) :
    ‖M.mulVec v‖ ≤ matNorm M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matNorm_nonneg M) (norm_nonneg v))).2 fun i ↦ ?_
  dsimp [Matrix.mulVec, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (matNorm_nonneg M) (norm_nonneg v))
    fun j _ ↦ (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_matNorm M i j)
      (norm_le_pi_norm v j) (norm_nonneg _) (matNorm_nonneg M))

end MatrixNorm

section TaylorBound
variable {B : Type*} [NormedCommRing B] [IsUltrametricDist B]

private lemma norm_sub_le_max' {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

/-- Evaluation of a system of `m` polynomials in `m` variables. -/
def evalSys {m : ℕ} (P : Fin m → MvPolynomial (Fin m) B) (y : Fin m → B) : Fin m → B :=
  fun i ↦ eval y (P i)

/-- Jacobian matrix `∂(P i)/∂(X j)` of a polynomial system evaluated at `y`. -/
def jacSys {m : ℕ} (P : Fin m → MvPolynomial (Fin m) B) (y : Fin m → B) : Matrix (Fin m) (Fin m) B :=
  fun i j ↦ eval y (pderiv j (P i))

private lemma exists_eval_bound_mvPoly {σ : Type*} [Fintype σ] (p : MvPolynomial σ B) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ x : σ → B, ‖x‖ ≤ R → ‖eval x p‖ ≤ C := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, norm_nonneg _, fun x _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Cp, hCp, hbp⟩ := hp; obtain ⟨Cq, hCq, hbq⟩ := hq
    exact ⟨max Cp Cq, le_max_of_le_left hCp, fun x hx ↦ by
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hbp x hx) (hbq x hx))⟩
  | mul_X p k hp =>
    obtain ⟨Cp, hCp, hbp⟩ := hp
    exact ⟨Cp * R, mul_nonneg hCp hR, fun x hx ↦ by
      rw [map_mul, eval_X]
      exact (norm_mul_le _ _).trans (mul_le_mul (hbp x hx) ((norm_le_pi_norm x k).trans hx) (norm_nonneg _) hCp)⟩

private lemma exists_taylor_bound_mvPoly {σ : Type*} [Fintype σ] (p : MvPolynomial σ B) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∀ x h : σ → B, ‖x‖ ≤ R → ‖h‖ ≤ R →
      ‖eval (x + h) p - eval x p - ∑ j : σ, eval x (pderiv j p) * h j‖ ≤ L * ‖h‖ ^ 2 ∧
        ∀ j : σ, ‖eval (x + h) (pderiv j p) - eval x (pderiv j p)‖ ≤ L * ‖h‖ := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, le_rfl, fun x h _ _ ↦ ⟨by simp, fun j ↦ by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨Lp, hLp, hbp⟩ := hp; obtain ⟨Lq, hLq, hbq⟩ := hq
    refine ⟨max Lp Lq, le_max_of_le_left hLp, fun x h hx hh ↦ ⟨?_, fun j ↦ ?_⟩⟩
    · rw [show eval (x + h) (p + q) - eval x (p + q) - ∑ j : σ, eval x (pderiv j (p + q)) * h j =
          (eval (x + h) p - eval x p - ∑ j : σ, eval x (pderiv j p) * h j) +
          (eval (x + h) q - eval x q - ∑ j : σ, eval x (pderiv j q) * h j) by
        simp only [map_add, add_mul, Finset.sum_add_distrib]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
        ((hbp x h hx hh).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        ((hbq x h hx hh).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    · rw [show eval (x + h) (pderiv j (p + q)) - eval x (pderiv j (p + q)) =
          (eval (x + h) (pderiv j p) - eval x (pderiv j p)) +
          (eval (x + h) (pderiv j q) - eval x (pderiv j q)) by simp only [map_add]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
        (((hbp x h hx hh).2 j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (((hbq x h hx hh).2 j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  | mul_X p k hp =>
    classical
    obtain ⟨Lp, hLp, hbp⟩ := hp
    choose Mj hMj_nn hMj using fun j : σ ↦ exists_eval_bound_mvPoly (pderiv j p) hR
    let M' : ℝ := ∑ j : σ, Mj j; have hM'_nn : 0 ≤ M' := Finset.sum_nonneg fun j _ ↦ hMj_nn j
    have hM'_bd : ∀ j x, ‖x‖ ≤ R → ‖eval x (pderiv j p)‖ ≤ M' :=
      fun j x hx ↦ (hMj j x hx).trans (Finset.single_le_sum (fun i _ ↦ hMj_nn i) (Finset.mem_univ j))
    let D : ℝ := max (Lp * R) M'; have hD_nn : 0 ≤ D := le_max_of_le_right hM'_nn
    let L : ℝ := max (Lp * R) D; have hL_nn : 0 ≤ L := le_max_of_le_right hD_nn
    refine ⟨L, hL_nn, fun x h hx hh ↦ ?_⟩
    have hxh : ‖x + h‖ ≤ R := (IsUltrametricDist.norm_add_le_max x h).trans (max_le hx hh)
    have hdiff_p : ‖eval (x + h) p - eval x p‖ ≤ D * ‖h‖ := by
      rw [show eval (x + h) p - eval x p =
          (eval (x + h) p - eval x p - ∑ j : σ, eval x (pderiv j p) * h j) + ∑ j : σ, eval x (pderiv j p) * h j by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have h1 : Lp * ‖h‖ ≤ D := (mul_le_mul_of_nonneg_left hh hLp).trans (le_max_left _ _)
        exact (hbp x h hx hh).1.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hD_nn (norm_nonneg _)) fun j _ ↦
          (norm_mul_le _ _).trans (mul_le_mul ((hM'_bd j x hx).trans (le_max_right _ _)) (norm_le_pi_norm h j) (norm_nonneg _) hD_nn)
    have hpd_X : ∀ j : σ, pderiv j (p * X k) = pderiv j p * X k + if j = k then p else 0 := fun j ↦ by
      rw [pderiv_mul]; by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, pderiv_X_of_ne (Ne.symm hjk)]
    have hsum_X : ∑ j : σ, eval x (pderiv j (p * X k)) * h j =
        (∑ j : σ, eval x (pderiv j p) * h j) * x k + eval x p * h k := by
      have hterm : ∀ j : σ, eval x (pderiv j (p * X k)) * h j =
          eval x (pderiv j p) * h j * x k + if j = k then eval x p * h k else 0 := fun j ↦ by
        rw [hpd_X j]; split_ifs with hjk <;> simp [hjk] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [show eval (x + h) (p * X k) - eval x (p * X k) - ∑ j : σ, eval x (pderiv j (p * X k)) * h j =
          (eval (x + h) p - eval x p - ∑ j : σ, eval x (pderiv j p) * h j) * x k +
          (eval (x + h) p - eval x p) * h k by rw [hsum_X]; simp only [map_mul, eval_X, Pi.add_apply]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((norm_mul_le _ _).trans ((mul_le_mul (hbp x h hx hh).1 ((norm_le_pi_norm x k).trans hx)
          (norm_nonneg _) (mul_nonneg hLp (sq_nonneg _))).trans
          (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
        ((norm_mul_le _ _).trans ((mul_le_mul hdiff_p (norm_le_pi_norm h k) (norm_nonneg _)
          (mul_nonneg hD_nn (norm_nonneg _))).trans
          (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))))
    · rw [show eval (x + h) (pderiv j (p * X k)) - eval x (pderiv j (p * X k)) =
          (eval (x + h) (pderiv j p) - eval x (pderiv j p)) * x k + eval (x + h) (pderiv j p) * h k +
          (if j = k then eval (x + h) p - eval x p else 0) by rw [hpd_X j]; split_ifs <;> simp <;> ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((norm_mul_le _ _).trans ((mul_le_mul ((hbp x h hx hh).2 j) ((norm_le_pi_norm x k).trans hx)
            (norm_nonneg _) (mul_nonneg hLp (norm_nonneg _))).trans
            (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
          ((norm_mul_le _ _).trans (mul_le_mul ((hM'_bd j (x + h) hxh).trans
            ((le_max_right (Lp * R) M').trans (le_max_right (Lp * R) D))) (norm_le_pi_norm h k) (norm_nonneg _) hL_nn)))) ?_)
      split_ifs
      · exact hdiff_p.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      · simp [mul_nonneg hL_nn (norm_nonneg _)]

/-- **Ultrametric multivariate Taylor remainder bound** for a polynomial system `P` on the ball of radius `R`. -/
theorem exists_taylor_bound_evalSys {m : ℕ} (P : Fin m → MvPolynomial (Fin m) B) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∀ x h : Fin m → B, ‖x‖ ≤ R → ‖h‖ ≤ R →
      ‖evalSys P (x + h) - evalSys P x - (jacSys P x).mulVec h‖ ≤ L * ‖h‖ ^ 2 ∧
        matNorm (jacSys P (x + h) - jacSys P x) ≤ L * ‖h‖ := by
  choose Li hLi_nn hLi using fun i ↦ exists_taylor_bound_mvPoly (P i) hR
  have hL_nn : 0 ≤ ∑ i : Fin m, Li i := Finset.sum_nonneg fun i _ ↦ hLi_nn i
  have hL_le : ∀ i, Li i ≤ ∑ k : Fin m, Li k := fun i ↦ Finset.single_le_sum (fun k _ ↦ hLi_nn k) (Finset.mem_univ i)
  refine ⟨∑ i : Fin m, Li i, hL_nn, fun x h hx hh ↦ ⟨?_, ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (sq_nonneg _))).2 fun i ↦ ?_
    simpa [evalSys, jacSys, Matrix.mulVec, dotProduct] using (hLi i x h hx hh).1.trans (mul_le_mul_of_nonneg_right (hL_le i) (sq_nonneg _))
  · refine matNorm_le_of_forall_le (mul_nonneg hL_nn (norm_nonneg _)) fun i j ↦ ?_
    simpa [jacSys] using ((hLi i x h hx hh).2 j).trans (mul_le_mul_of_nonneg_right (hL_le i) (norm_nonneg _))

end TaylorBound

section NewtonHensel
variable {B : Type*} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]

omit [IsUltrametricDist B] [CompleteSpace B] in
private lemma norm_sum_elim_le {g m : ℕ} (a : Fin g → B) (b : Fin m → B) :
    ‖Sum.elim a b‖ ≤ max ‖a‖ ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))).2 fun s ↦ by
    cases s with
    | inl j => exact (norm_le_pi_norm a j).trans (le_max_left _ _)
    | inr j => exact (norm_le_pi_norm b j).trans (le_max_right _ _)

private lemma existsUnique_zero_of_approxInv {m : ℕ} (F : (Fin m → B) → (Fin m → B))
    (J : (Fin m → B) → Matrix (Fin m) (Fin m) B) (y₀ : Fin m → B) (J₀ Jinv : Matrix (Fin m) (Fin m) B)
    (hJ : J₀ * Jinv = 1) (hJ_left : Jinv * J₀ = 1) {r c : ℝ} (hr : 0 ≤ r) (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hstep : matNorm Jinv * ‖F y₀‖ ≤ r)
    (hRem : ∀ y₁ y₂ : Fin m → B, y₁ ∈ Metric.closedBall y₀ r → y₂ ∈ Metric.closedBall y₀ r →
      matNorm Jinv * ‖F y₁ - F y₂ - (J y₂).mulVec (y₁ - y₂)‖ ≤ c * ‖y₁ - y₂‖)
    (hJac : ∀ y₂ : Fin m → B, y₂ ∈ Metric.closedBall y₀ r → matNorm Jinv * matNorm (J y₂ - J₀) ≤ c) :
    ∃! y : Fin m → B, F y = 0 ∧ ‖y - y₀‖ ≤ r := by
  let Φ : (Fin m → B) → (Fin m → B) := fun y ↦ y - Jinv.mulVec (F y)
  have hΦ_diff : ∀ y₁ y₂, Φ y₁ - Φ y₂ = (y₁ - y₂) - Jinv.mulVec (F y₁ - F y₂) := fun y₁ y₂ ↦ by simp only [Φ, Matrix.mulVec_sub]; abel
  have hcontr : ∀ y₁ y₂, y₁ ∈ Metric.closedBall y₀ r → y₂ ∈ Metric.closedBall y₀ r → ‖Φ y₁ - Φ y₂‖ ≤ c * ‖y₁ - y₂‖ := fun y₁ y₂ hy₁ hy₂ ↦ by
    have hid : Φ y₁ - Φ y₂ = -Jinv.mulVec ((F y₁ - F y₂ - (J y₂).mulVec (y₁ - y₂)) + (J y₂ - J₀).mulVec (y₁ - y₂)) := by
      rw [hΦ_diff]; conv_lhs => rw [show y₁ - y₂ = Jinv.mulVec (J₀.mulVec (y₁ - y₂)) by rw [Matrix.mulVec_mulVec, hJ_left, Matrix.one_mulVec]]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
    rw [hid, norm_neg]
    refine (norm_mulVec_le Jinv _).trans ((mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (matNorm_nonneg Jinv)).trans ?_)
    rw [mul_max_of_nonneg _ _ (matNorm_nonneg Jinv)]
    exact max_le (hRem y₁ y₂ hy₁ hy₂) (((mul_le_mul_of_nonneg_left (norm_mulVec_le _ _)
      (matNorm_nonneg Jinv)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (hJac y₂ hy₂) (norm_nonneg _)))
  have hΦ₀ : ‖Φ y₀ - y₀‖ ≤ r := by
    rw [show Φ y₀ - y₀ = -Jinv.mulVec (F y₀) by simp [Φ], norm_neg]; exact (norm_mulVec_le Jinv (F y₀)).trans hstep
  have hy₀_mem : y₀ ∈ Metric.closedBall y₀ r := by simp [hr]
  have hmaps : Set.MapsTo Φ (Metric.closedBall y₀ r) (Metric.closedBall y₀ r) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, show Φ y - y₀ = (Φ y - Φ y₀) + (Φ y₀ - y₀) by abel]
    have hy' : ‖y - y₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hcontr y y₀ hy hy₀_mem).trans
      ((mul_le_mul hc₁.le hy' (norm_nonneg _) zero_le_one).trans_eq (one_mul r))) hΦ₀)
  have hcw : ContractingWith c.toNNReal (hmaps.restrict Φ _ _) := ⟨Real.toNNReal_lt_one.mpr hc₁, fun y₁ y₂ ↦ by
    have hcoe : (c.toNNReal : ENNReal) = ENNReal.ofReal c := rfl
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hcoe, ← ENNReal.ofReal_mul hc₀]
    exact ENNReal.ofReal_le_ofReal (hcontr y₁ y₂ y₁.2 y₂.2)⟩
  obtain ⟨y, hy_mem, hy_fix, -, -⟩ := hcw.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps hy₀_mem (edist_ne_top _ _)
  have hy_zero : F y = 0 := by
    have hJy : Jinv.mulVec (F y) = 0 := sub_eq_self.mp hy_fix
    calc F y = (J₀ * Jinv).mulVec (F y) := by rw [hJ, Matrix.one_mulVec]
      _ = J₀.mulVec (Jinv.mulVec (F y)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hJy, Matrix.mulVec_zero]
  refine ⟨y, ⟨hy_zero, by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem⟩, fun y' ⟨hy'_zero, hy'_norm⟩ ↦ ?_⟩
  have hy'_mem : y' ∈ Metric.closedBall y₀ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy'_norm
  exact congrArg Subtype.val <| hcw.fixedPoint_unique' (x := ⟨y', hy'_mem⟩) (y := ⟨y, hy_mem⟩) (Subtype.ext (by simp [Φ, hy'_zero])) (Subtype.ext hy_fix)

/-- **Multivariate Ultrametric Newton–Hensel Theorem** for a polynomial system `P` over a
complete ultrametric normed commutative ring `B`. -/
theorem existsUnique_mvNewton_root {m : ℕ} (P : Fin m → MvPolynomial (Fin m) B)
    (y₀ : Fin m → B) (Jinv : Matrix (Fin m) (Fin m) B) (hJ : jacSys P y₀ * Jinv = 1)
    {L : ℝ} (hL_nn : 0 ≤ L)
    (hTaylor : ∀ x h : Fin m → B, ‖x‖ ≤ max 1 (‖y₀‖ + 1) → ‖h‖ ≤ max 1 (‖y₀‖ + 1) →
      ‖evalSys P (x + h) - evalSys P x - (jacSys P x).mulVec h‖ ≤ L * ‖h‖ ^ 2 ∧
        matNorm (jacSys P (x + h) - jacSys P x) ≤ L * ‖h‖)
    (hball : ‖evalSys P y₀‖ * max 1 (matNorm Jinv) ≤ 1)
    (hconv : L * (max 1 (matNorm Jinv)) ^ 2 * ‖evalSys P y₀‖ < 1) :
    ∃! y : Fin m → B, evalSys P y = 0 ∧ ‖y - y₀‖ ≤ max 1 (matNorm Jinv) * ‖evalSys P y₀‖ := by
  let M : ℝ := max 1 (matNorm Jinv)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  let r : ℝ := M * ‖evalSys P y₀‖
  have hr_le_one : r ≤ 1 := by simpa [r, M, mul_comm] using hball
  refine existsUnique_zero_of_approxInv (evalSys P) (jacSys P) y₀ (jacSys P y₀) Jinv hJ (mul_eq_one_comm.mp hJ)
    (mul_nonneg hM_nn (norm_nonneg _)) (mul_nonneg (mul_nonneg hL_nn (sq_nonneg M)) (norm_nonneg _)) hconv
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) ?_ ?_
  · intro y₁ y₂ hy₁ hy₂; rw [Metric.mem_closedBall, dist_eq_norm] at hy₁ hy₂
    have hy₂_norm : ‖y₂‖ ≤ max 1 (‖y₀‖ + 1) := by
      rw [show y₂ = y₀ + (y₂ - y₀) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) ((hy₂.trans hr_le_one).trans (le_max_left _ _)))
    have h12_norm : ‖y₁ - y₂‖ ≤ r := by
      rw [show y₁ - y₂ = (y₁ - y₀) - (y₂ - y₀) by abel]; exact (norm_sub_le_max' _ _).trans (max_le hy₁ hy₂)
    have ht₁ := (hTaylor y₂ (y₁ - y₂) hy₂_norm ((h12_norm.trans hr_le_one).trans (le_max_left _ _))).1
    rw [add_sub_cancel] at ht₁
    calc matNorm Jinv * ‖evalSys P y₁ - evalSys P y₂ - (jacSys P y₂).mulVec (y₁ - y₂)‖
        ≤ M * (L * ‖y₁ - y₂‖ ^ 2) := mul_le_mul (le_max_right _ _) ht₁ (norm_nonneg _) hM_nn
      _ ≤ M * (L * (r * ‖y₁ - y₂‖)) := by gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right h12_norm (norm_nonneg _)
      _ = L * M ^ 2 * ‖evalSys P y₀‖ * ‖y₁ - y₂‖ := by simp only [r]; ring
  · intro y₂ hy₂; rw [Metric.mem_closedBall, dist_eq_norm] at hy₂
    have ht₂ := (hTaylor y₀ (y₂ - y₀) ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      ((hy₂.trans hr_le_one).trans (le_max_left _ _))).2
    rw [add_sub_cancel] at ht₂
    calc matNorm Jinv * matNorm (jacSys P y₂ - jacSys P y₀)
        ≤ M * (L * ‖y₂ - y₀‖) := mul_le_mul (le_max_right _ _) ht₂ (matNorm_nonneg _) hM_nn
      _ ≤ M * (L * r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy₂ hL_nn) hM_nn
      _ = L * M ^ 2 * ‖evalSys P y₀‖ := by dsimp [r]; ring

/-- **Parameterized Ultrametric Newton–Hensel Lifting**: given polynomial equations
`Q : Fin m → MvPolynomial (Fin g ⊕ Fin m) B` with a solution `(t₀, z₀)` whose `z`-Jacobian at
`(t₀, z₀)` is invertible, every `t` sufficiently close to `t₀` lifts uniquely to a solution `z`
near `z₀` with `‖z - z₀‖ ≤ C * ‖t - t₀‖`. -/
theorem exists_mvNewton_lift_of_approx {g m : ℕ} (Q : Fin m → MvPolynomial (Fin g ⊕ Fin m) B)
    (t₀ : Fin g → B) (z₀ : Fin m → B) (hsol : ∀ i : Fin m, eval (Sum.elim t₀ z₀) (Q i) = 0)
    (Jinv : Matrix (Fin m) (Fin m) B)
    (hJ : (Matrix.of fun i j ↦ eval (Sum.elim t₀ z₀) (pderiv (Sum.inr j) (Q i))) * Jinv = 1) :
    ∃ δ > 0, ∃ C > 0, ∀ t : Fin g → B, ‖t - t₀‖ < δ →
      ∃! z : Fin m → B, (∀ i : Fin m, eval (Sum.elim t z) (Q i) = 0) ∧ ‖z - z₀‖ ≤ C * ‖t - t₀‖ := by
  let x₀ : Fin g ⊕ Fin m → B := Sum.elim t₀ z₀; let R : ℝ := max 1 (‖x₀‖ + 1)
  have hx₀_R : ‖x₀‖ ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  choose Li hLi_nn hLi using fun i ↦ exists_taylor_bound_mvPoly (Q i) (le_trans zero_le_one (le_max_left _ _))
  let L : ℝ := ∑ i : Fin m, Li i; have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ hLi_nn i
  have hL_le : ∀ i, Li i ≤ L := fun i ↦ Finset.single_le_sum (fun k _ ↦ hLi_nn k) (Finset.mem_univ i)
  have hJ₀_bd : ∀ i : Fin m, ∃ B₀ ≥ 0, ∀ j : Fin g, ‖eval x₀ (pderiv (Sum.inl j) (Q i))‖ ≤ B₀ := fun i ↦ by
    choose Bj hBj_nn hBj using fun j ↦ exists_eval_bound_mvPoly (pderiv (Sum.inl j) (Q i)) (le_trans zero_le_one (le_max_left _ _))
    exact ⟨∑ j : Fin g, Bj j, Finset.sum_nonneg fun j _ ↦ hBj_nn j, fun j ↦
      (hBj j x₀ hx₀_R).trans (Finset.single_le_sum (fun k _ ↦ hBj_nn k) (Finset.mem_univ j))⟩
  choose Bi hBi_nn hBi using hJ₀_bd
  let B₀ : ℝ := ∑ i : Fin m, Bi i; let C₀ : ℝ := max L B₀
  have hC₀_nn : 0 ≤ C₀ := le_max_of_le_right (Finset.sum_nonneg fun i _ ↦ hBi_nn i)
  let M : ℝ := max 1 (matNorm Jinv); have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  let C : ℝ := max 1 (M * C₀); have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Kmax : ℝ := max 1 (max C (M * L * max 1 C))
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := (2 * Kmax)⁻¹; have hδ_pos : 0 < δ := by positivity
  have hKδ : Kmax * δ ≤ 1 / 2 := by rw [show Kmax * (2 * Kmax)⁻¹ = 1 / 2 by field_simp]
  have ht_le_x₀ : ‖t₀‖ ≤ ‖x₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ by simpa [x₀] using norm_le_pi_norm x₀ (Sum.inl j)
  have hz_le_x₀ : ‖z₀‖ ≤ ‖x₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ by simpa [x₀] using norm_le_pi_norm x₀ (Sum.inr j)
  refine ⟨δ, hδ_pos, C, hC_pos, fun t ht ↦ ?_⟩
  let F : (Fin m → B) → (Fin m → B) := fun z i ↦ eval (Sum.elim t z) (Q i)
  let J : (Fin m → B) → Matrix (Fin m) (Fin m) B := fun z ↦ Matrix.of fun i j ↦ eval (Sum.elim t z) (pderiv (Sum.inr j) (Q i))
  let J₀ : Matrix (Fin m) (Fin m) B := Matrix.of fun i j ↦ eval x₀ (pderiv (Sum.inr j) (Q i))
  have ht_one : ‖t - t₀‖ ≤ 1 := ht.le.trans (((le_mul_of_one_le_left hδ_pos.le (le_max_left _ _)).trans hKδ).trans (by norm_num))
  have hF₀ : ‖F z₀‖ ≤ C₀ * ‖t - t₀‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC₀_nn (norm_nonneg _))).2 fun i ↦ ?_
    let ht0 : Fin g ⊕ Fin m → B := Sum.elim (t - t₀) 0
    have hht0_norm : ‖ht0‖ ≤ ‖t - t₀‖ := (norm_sum_elim_le _ _).trans (by simp)
    have hti := (hLi i x₀ ht0 hx₀_R ((hht0_norm.trans ht_one).trans (le_max_left _ _))).1
    rw [show x₀ + ht0 = Sum.elim t z₀ by ext s; cases s <;> simp [x₀, ht0], hsol i, sub_zero] at hti
    have hlin : ∑ s : Fin g ⊕ Fin m, eval x₀ (pderiv s (Q i)) * ht0 s =
        ∑ j : Fin g, eval x₀ (pderiv (Sum.inl j) (Q i)) * (t j - t₀ j) := by rw [Fintype.sum_sum_type]; simp [ht0]
    rw [show F z₀ i = (eval (Sum.elim t z₀) (Q i) - ∑ s, eval x₀ (pderiv s (Q i)) * ht0 s) +
        ∑ j : Fin g, eval x₀ (pderiv (Sum.inl j) (Q i)) * (t j - t₀ j) by rw [← hlin]; simp [F]]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have hsq : ‖ht0‖ ^ 2 ≤ 1 * ‖t - t₀‖ := by rw [sq]; exact mul_le_mul (hht0_norm.trans ht_one) hht0_norm (norm_nonneg _) zero_le_one
      exact hti.trans ((mul_le_mul (hL_le i) hsq (sq_nonneg _) hL_nn).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_left L B₀) (norm_nonneg _)))
    · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (M := B) (mul_nonneg hC₀_nn (norm_nonneg _)) fun j _ ↦
        (norm_mul_le _ _).trans (mul_le_mul ((hBi i j).trans ((Finset.single_le_sum (fun k _ ↦ hBi_nn k)
          (Finset.mem_univ i)).trans (le_max_right _ _))) (norm_le_pi_norm (t - t₀) j) (norm_nonneg _) hC₀_nn)
  let r : ℝ := C * ‖t - t₀‖; have hr_nn : 0 ≤ r := mul_nonneg hC_pos.le (norm_nonneg _)
  have hCδ : C * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ_pos.le).trans hKδ
  have hr_one : r ≤ 1 := ((mul_le_mul_of_nonneg_left ht.le hC_pos.le).trans hCδ).trans (by norm_num)
  have hML_le : M * L * max ‖t - t₀‖ r ≤ 1 / 2 := calc
    M * L * max ‖t - t₀‖ r = M * L * (max 1 C * ‖t - t₀‖) := by rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    _ ≤ (M * L * max 1 C) * δ := by rw [← mul_assoc]; gcongr
    _ ≤ Kmax * δ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ_pos.le
    _ ≤ 1 / 2 := hKδ
  suffices h : ∃! z : Fin m → B, F z = 0 ∧ ‖z - z₀‖ ≤ r by simpa [F, funext_iff] using h
  refine existsUnique_zero_of_approxInv F J z₀ J₀ Jinv hJ (mul_eq_one_comm.mp hJ) hr_nn (c := 1 / 2)
    (by norm_num) (by norm_num) ((mul_le_mul (le_max_right _ _) hF₀ (norm_nonneg _) hM_nn).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right 1 (M * C₀)) (norm_nonneg _))) ?_ ?_
  · intro z₁ z₂ hz₁ hz₂; rw [Metric.mem_closedBall, dist_eq_norm] at hz₁ hz₂
    have ht_R : ‖t‖ ≤ R := by
      rw [show t = t₀ + (t - t₀) by abel]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((ht_le_x₀.trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _)) (ht_one.trans (le_max_left _ _)))
    have hz₂_R : ‖z₂‖ ≤ R := by
      rw [show z₂ = z₀ + (z₂ - z₀) by abel]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((hz_le_x₀.trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _)) ((hz₂.trans hr_one).trans (le_max_left _ _)))
    have h12_r : ‖z₁ - z₂‖ ≤ r := by rw [show z₁ - z₂ = (z₁ - z₀) - (z₂ - z₀) by abel]; exact (norm_sub_le_max' _ _).trans (max_le hz₁ hz₂)
    have hRem : ‖F z₁ - F z₂ - (J z₂).mulVec (z₁ - z₂)‖ ≤ L * r * ‖z₁ - z₂‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hL_nn hr_nn) (norm_nonneg _))).2 fun i ↦ ?_
      let hz12 : Fin g ⊕ Fin m → B := Sum.elim 0 (z₁ - z₂)
      have hhz12 : ‖hz12‖ ≤ ‖z₁ - z₂‖ := (norm_sum_elim_le _ _).trans (by simp)
      have hti := (hLi i (Sum.elim t z₂) hz12 ((norm_sum_elim_le _ _).trans (max_le ht_R hz₂_R))
        ((hhz12.trans (h12_r.trans hr_one)).trans (le_max_left _ _))).1
      rw [show Sum.elim t z₂ + hz12 = Sum.elim t z₁ by ext s; cases s <;> simp [hz12]] at hti
      have hlin : ∑ s : Fin g ⊕ Fin m, eval (Sum.elim t z₂) (pderiv s (Q i)) * hz12 s = ((J z₂).mulVec (z₁ - z₂)) i := by
        rw [Fintype.sum_sum_type]; simp [hz12, J, Matrix.mulVec, dotProduct]
      rw [hlin] at hti
      have hsq : ‖hz12‖ ^ 2 ≤ r * ‖z₁ - z₂‖ := by rw [sq]; exact mul_le_mul (hhz12.trans h12_r) hhz12 (norm_nonneg _) hr_nn
      exact hti.trans (by rw [mul_assoc]; exact mul_le_mul (hL_le i) hsq (sq_nonneg _) hL_nn)
    calc matNorm Jinv * ‖F z₁ - F z₂ - (J z₂).mulVec (z₁ - z₂)‖
        ≤ M * (L * r * ‖z₁ - z₂‖) := mul_le_mul (le_max_right _ _) hRem (norm_nonneg _) hM_nn
      _ = M * L * r * ‖z₁ - z₂‖ := by ring
      _ ≤ M * L * max ‖t - t₀‖ r * ‖z₁ - z₂‖ := by gcongr; exact le_max_right _ _
      _ ≤ (1 / 2) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hML_le (norm_nonneg _)
  · intro z₂ hz₂; rw [Metric.mem_closedBall, dist_eq_norm] at hz₂
    let htz : Fin g ⊕ Fin m → B := Sum.elim (t - t₀) (z₂ - z₀)
    have hhtz : ‖htz‖ ≤ max ‖t - t₀‖ r := (norm_sum_elim_le _ _).trans (max_le_max_left _ hz₂)
    have hJac : matNorm (J z₂ - J₀) ≤ L * max ‖t - t₀‖ r := matNorm_le_of_forall_le
      (mul_nonneg hL_nn (le_max_of_le_right hr_nn)) fun i j ↦ by
      have hti := (hLi i x₀ htz hx₀_R ((hhtz.trans (max_le ht_one hr_one)).trans (le_max_left _ _))).2 (Sum.inr j)
      rw [show x₀ + htz = Sum.elim t z₂ by ext s; cases s <;> simp [x₀, htz]] at hti
      exact hti.trans (mul_le_mul (hL_le i) hhtz (norm_nonneg _) hL_nn)
    exact ((mul_le_mul (le_max_right _ _) hJac (matNorm_nonneg _) hM_nn).trans (by rw [← mul_assoc])).trans hML_le

end NewtonHensel
end Lib.AlgebraicGeometry.Degeneration
