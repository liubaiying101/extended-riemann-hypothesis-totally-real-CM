module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Polynomial-Growth Holomorphic Extension across Algebraic Hypersurfaces

Contains the Cauchy root bound (`cauchy_root_bound`), the 1-variable Liouville polynomial theorem
(`entire_polyGrowth_isPolynomial`), and the multivariable removable-singularity and Liouville
polynomial extension (`isPolynomial_of_polyGrowth_compl_zeroLocus`) used by
`SheetedCoverLagrange`.
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial
open scoped Polynomial Topology

namespace Lib.HilbertModularForms.Geometry.Compactification

/-- **Cauchy root bound:** every complex root `z` of a nonconstant polynomial `p ∈ ℂ[X]` satisfies
`‖lc(p)‖ · ‖z‖ ≤ ‖lc(p)‖ + ∑_{k < deg p} ‖p_k‖`. -/
theorem cauchy_root_bound {p : ℂ[X]} (hp : 1 ≤ p.natDegree) {z : ℂ} (hz : p.eval z = 0) :
    ‖p.leadingCoeff‖ * ‖z‖ ≤ ‖p.leadingCoeff‖ + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · calc ‖p.leadingCoeff‖ * ‖z‖ ≤ ‖p.leadingCoeff‖ * 1 :=
        mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
      _ ≤ ‖p.leadingCoeff‖ + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
        simpa using Finset.sum_nonneg fun k _ ↦ norm_nonneg (p.coeff k)
  · have hsum : p.leadingCoeff * z ^ p.natDegree =
        - ∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k := by
      have hev := hz
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree] at hev
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hev)
    have hnorm : ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree ≤
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k := by
      rw [← norm_pow, ← norm_mul]
      exact (congrArg norm hsum).le.trans (by
        simpa only [norm_neg, norm_mul, norm_pow] using
          norm_sum_le (Finset.range p.natDegree) fun k ↦ p.coeff k * z ^ k)
    have hrhs : ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact pow_le_pow_right₀ hz1.le (Nat.le_pred_of_lt (Finset.mem_range.mp hk))
    have hmul : (‖p.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (p.natDegree - 1) ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) := by
      have hpow_eq : ‖z‖ * ‖z‖ ^ (p.natDegree - 1) = ‖z‖ ^ p.natDegree := by
        rw [← pow_succ', Nat.sub_add_cancel hp]
      rw [mul_assoc, hpow_eq]
      exact hnorm.trans hrhs
    exact (le_of_mul_le_mul_right hmul (pow_pos (zero_lt_one.trans hz1) _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

/-- **1-variable Liouville polynomial theorem:** an entire function with `‖h(z)‖ ≤ C (1 + ‖z‖)^d`
is a polynomial of degree at most `d`. -/
theorem entire_polyGrowth_isPolynomial {h : ℂ → ℂ} (hh : Differentiable ℂ h) {d : ℕ} {C : ℝ}
    (hbd : ∀ z : ℂ, ‖h z‖ ≤ C * (1 + ‖z‖) ^ d) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ z : ℂ, h z = p.eval z := by
  induction d generalizing h C with
  | zero =>
    have hb : Bornology.IsBounded (Set.range h) :=
      (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : ℂ) C)).subset (by
        rintro _ ⟨z, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hbd z)
    refine ⟨Polynomial.C (h 0), by simp, fun z ↦ ?_⟩
    simpa using hh.apply_eq_apply_of_bounded hb z 0
  | succ d ih =>
    let h₁ : ℂ → ℂ := dslope h 0
    have hh₁ : Differentiable ℂ h₁ := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hh.differentiableOn)
    rcases (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hh₁.continuous.norm.continuousOn with ⟨M, hM⟩
    let C₁ : ℝ := max (max M 0) (2 * max C 0 + ‖h 0‖)
    have hbd₁ : ∀ z : ℂ, ‖h₁ z‖ ≤ C₁ * (1 + ‖z‖) ^ d := by
      intro z
      have h1d : (1 : ℝ) ≤ (1 + ‖z‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg z])
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · exact (hM ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩).trans
          ((le_max_left M 0 |>.trans (le_max_left _ _)).trans <|
            le_mul_of_one_le_right (le_max_of_le_left (le_max_right M 0)) h1d)
      · have hne : z ≠ 0 := by rintro rfl; simp at hz; linarith
        have hval : ‖h₁ z‖ ≤ ‖h z‖ / ‖z‖ + ‖h 0‖ / ‖z‖ := by
          dsimp only [h₁]
          rw [dslope_of_ne h hne, slope_def_field, sub_zero, norm_div, ← add_div]
          exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg z)
        have h1 : ‖h z‖ / ‖z‖ ≤ 2 * max C 0 * (1 + ‖z‖) ^ d := by
          rw [div_le_iff₀ (by linarith)]
          calc ‖h z‖ ≤ max C 0 * ((1 + ‖z‖) ^ d * (1 + ‖z‖)) := by
                rw [← pow_succ]
                exact (hbd z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
            _ ≤ max C 0 * ((1 + ‖z‖) ^ d * (2 * ‖z‖)) := by gcongr; linarith
            _ = 2 * max C 0 * (1 + ‖z‖) ^ d * ‖z‖ := by ring
        have h2 : ‖h 0‖ / ‖z‖ ≤ ‖h 0‖ * (1 + ‖z‖) ^ d :=
          (div_le_self (norm_nonneg _) hz.le).trans (le_mul_of_one_le_right (norm_nonneg _) h1d)
        calc ‖h₁ z‖ ≤ (2 * max C 0 + ‖h 0‖) * (1 + ‖z‖) ^ d := by linarith
          _ ≤ C₁ * (1 + ‖z‖) ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases ih hh₁ hbd₁ with ⟨p₁, hp₁_deg, hp₁_eval⟩
    refine ⟨Polynomial.C (h 0) + Polynomial.X * p₁, ?_, fun z ↦ ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      rcases eq_or_ne p₁ 0 with rfl | hp₁
      · simp
      · rw [Polynomial.natDegree_X_mul hp₁]; exact Nat.succ_le_succ hp₁_deg
    · have hs : h z = h 0 + z * h₁ z := by
        have := sub_smul_dslope h 0 z
        simp only [sub_zero, smul_eq_mul] at this
        linear_combination -this
      simp [hs, hp₁_eval z]

private lemma mvPoly_continuous_eval {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    Continuous (fun x : Fin g → ℂ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simpa only [map_add] using show Continuous (fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q) from hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using show Continuous (fun x ↦ MvPolynomial.eval x p * x i) from hp.mul (continuous_apply i)

private lemma eval_cons_finSuccEquiv {g : ℕ} (P : MvPolynomial (Fin (g + 1)) ℂ) (t : ℂ) (y : Fin g → ℂ) :
    MvPolynomial.eval (Fin.cons t y) P = ((MvPolynomial.finSuccEquiv ℂ g P).map (MvPolynomial.eval y)).eval t := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, Polynomial.map_mul, Polynomial.eval_mul]; congr 1
    cases i using Fin.cases with | zero => simp [MvPolynomial.finSuccEquiv_X_zero] | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma exists_eval_ne_zero {g : ℕ} {P : MvPolynomial (Fin g) ℂ} (hP : P ≠ 0) :
    ∃ x : Fin g → ℂ, MvPolynomial.eval x P ≠ 0 := by
  induction g with
  | zero =>
    have hC (Q : MvPolynomial (Fin 0) ℂ) : Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      induction Q using MvPolynomial.induction_on with
      | C a => simp | add p q hp hq => rw [map_add]; conv_lhs => rw [hp, hq]; rw [← map_add] | mul_X _ i => exact i.elim0
    exact ⟨Fin.elim0, fun h ↦ hP (by rw [hC P, h, map_zero])⟩
  | succ g ih =>
    let Q := MvPolynomial.finSuccEquiv ℂ g P
    have hQ : Q ≠ 0 := fun h ↦ hP ((MvPolynomial.finSuccEquiv ℂ g).injective (by simpa [Q] using h))
    obtain ⟨y, hy⟩ := ih (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    let py := Q.map (MvPolynomial.eval y)
    have hpy : py ≠ 0 := fun h ↦ hy <| by
      have hc : py.coeff Q.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
      simpa [py, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hc
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset py.roots.toFinset
    exact ⟨Fin.cons t y, fun h0 ↦ ht <| Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hpy).mpr (by dsimp only [Polynomial.IsRoot, py]; rwa [← eval_cons_finSuccEquiv])⟩

private lemma remove_finite_singularities (S : Finset ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ) (hbd : ∀ c : ℂ, BddAbove (norm ∘ f '' (Metric.ball c 1 \ (↑S : Set ℂ)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t ∉ S, F t = f t := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, differentiableOn_univ.mp (by simpa using hf), fun _ _ ↦ rfl⟩
  | @insert c S hc ih =>
    let f' : ℂ → ℂ := Function.update f c ((nhdsWithin c {c}ᶜ).limUnder f)
    let s : Set ℂ := Metric.ball c 1 ∩ (↑S : Set ℂ)ᶜ
    have hs_open : IsOpen s := Metric.isOpen_ball.inter S.finite_toSet.isClosed.isOpen_compl
    have hs_mem : c ∈ s := ⟨Metric.mem_ball_self zero_lt_one, hc⟩
    have hs_sub : s \ {c} ⊆ (↑(insert c S) : Set ℂ)ᶜ := fun z ⟨⟨_, hzS⟩, hzc⟩ hz ↦ (Finset.mem_insert.mp hz).elim hzc hzS
    have hds : DifferentiableOn ℂ f' s := Complex.differentiableOn_update_limUnder_of_bddAbove
      (hs_open.mem_nhds hs_mem) (hf.mono hs_sub)
      ((hbd c).mono (Set.image_mono (show s \ {c} ⊆ Metric.ball c 1 \ (↑(insert c S) : Set ℂ) from fun z hz ↦ ⟨hz.1.1, hs_sub hz⟩)))
    have hdf' : DifferentiableOn ℂ f' (↑S : Set ℂ)ᶜ := fun z hz ↦ by
      by_cases hzc : z = c
      · exact hzc ▸ (hds.differentiableAt (hs_open.mem_nhds hs_mem)).differentiableWithinAt
      · have hmem : z ∈ (↑(insert c S) : Set ℂ)ᶜ := fun h ↦ (Finset.mem_insert.mp h).elim hzc hz
        exact ((hf.differentiableAt ((insert c S).finite_toSet.isClosed.isOpen_compl.mem_nhds hmem)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hzc) fun w hw ↦ Function.update_of_ne hw _ _)).differentiableWithinAt
    have hbd' : ∀ z : ℂ, BddAbove (norm ∘ f' '' (Metric.ball z 1 \ (↑S : Set ℂ))) := fun z ↦
      ((hbd z).insert ‖f' c‖).mono <| by
        rintro _ ⟨w, ⟨hw1, hwS⟩, rfl⟩; by_cases hwc : w = c
        · exact hwc ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨w, ⟨hw1, fun h ↦ (Finset.mem_insert.mp h).elim hwc hwS⟩, by simp [f', Function.update_of_ne hwc]⟩
    obtain ⟨F, hF, hFeq⟩ := ih hdf' hbd'
    exact ⟨F, hF, fun t ht ↦ by
      rw [hFeq t fun h ↦ ht (Finset.mem_insert_of_mem h)]
      exact Function.update_of_ne (fun h ↦ ht (by rw [h]; exact Finset.mem_insert_self c S)) _ _⟩

private lemma norm_le_of_sphere_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} {R M : ℝ}
    (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere w R, ‖f z‖ ≤ M) : ‖f w‖ ≤ M := by
  have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) (c := w) (w := w) (s := ∅) Set.countable_empty (Metric.mem_ball_self hR) hf.continuous.continuousOn (fun x _ ↦ hf x)
  have hbound : ∀ z ∈ Metric.sphere w R, ‖(z - w)⁻¹ • f z‖ ≤ R⁻¹ * M := fun z hz ↦ by
    have hdist : ‖z - w‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [smul_eq_mul, norm_mul, norm_inv, hdist]; exact mul_le_mul_of_nonneg_left (hsph z hz) (inv_nonneg.mpr hR.le)
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound
  rw [← hcif, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity), Complex.norm_ofNat]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hR0 : R ≠ 0 := hR.ne'
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(w, R), (z - w)⁻¹ • f z‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R⁻¹ * M)) := by gcongr
    _ = M := by field_simp

private lemma exists_avoiding_circle (Z : Finset ℂ) (t : ℂ) :
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ (Z.card : ℝ) + 1 ∧ ∀ z ∈ Metric.sphere t R, z ∉ Z := by
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℝ) + 1) := fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  have hcard : (Z.image (fun z ↦ dist z t)).card < ((Finset.range (Z.card + 1)).image (fun k : ℕ ↦ (k : ℝ) + 1)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; exact Nat.lt_succ_of_le Finset.card_image_le
  obtain ⟨R, hRmem, hRnmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hRmem
  exact ⟨(k : ℝ) + 1, by linarith, by
    have : (k : ℝ) ≤ Z.card := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)); linarith,
    fun z hz hzZ ↦ hRnmem (Finset.mem_image.mpr ⟨z, hzZ, Metric.mem_sphere.mp hz⟩)⟩

private lemma lagrange_coeff_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    (hvs : Set.InjOn v s) {q : ℂ[X]} (hq : q.natDegree < s.card) (k : ℕ) :
    q.coeff k = ∑ i ∈ s, q.eval (v i) * (Lagrange.basis s v i).coeff k := by
  have hdeg : q.degree < (s.card : WithBot ℕ) := by
    by_cases h0 : q = 0; · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hq
  conv_lhs => rw [Lagrange.eq_interpolate hvs hdeg, Lagrange.interpolate_apply]
  change (Polynomial.lcoeff ℂ k) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.coeff_C_mul]

/-- **Multivariable removable singularities + Liouville via 1-var slicing & Lagrange interpolation:**
a holomorphic function on `ℂ^g \ V(P)` with polynomial growth extends to a polynomial. -/
theorem isPolynomial_of_polyGrowth_compl_zeroLocus {g : ℕ} {P : MvPolynomial (Fin g) ℂ}
    (hP : P ≠ 0) {H : (Fin g → ℂ) → ℂ}
    (hhol : DifferentiableOn ℂ H {x | MvPolynomial.eval x P ≠ 0})
    {d : ℕ} {C : ℝ} (hbd : ∀ x, MvPolynomial.eval x P ≠ 0 → ‖H x‖ ≤ C * (1 + ∑ i, ‖x i‖) ^ d) :
    ∃ A : MvPolynomial (Fin g) ℂ,
      ∀ x, MvPolynomial.eval x P ≠ 0 → H x = MvPolynomial.eval x A := by
  induction g generalizing d C with
  | zero => exact ⟨MvPolynomial.C (H Fin.elim0), fun x _ ↦ by simp [Subsingleton.elim x Fin.elim0]⟩
  | succ g ih =>
    let Q := MvPolynomial.finSuccEquiv ℂ g P
    have hQ : Q ≠ 0 := fun h ↦ hP ((MvPolynomial.finSuccEquiv ℂ g).injective (by simpa [Q] using h))
    let P_lc := Q.leadingCoeff; have hP_lc : P_lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    let py : (Fin g → ℂ) → ℂ[X] := fun y ↦ Q.map (MvPolynomial.eval y)
    have hpy_ne : ∀ {y}, MvPolynomial.eval y P_lc ≠ 0 → py y ≠ 0 := fun {y} hy h0 ↦ hy <| by
      have hc : (py y).coeff Q.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
      simpa [py, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hc
    have hopenP : IsOpen {x : Fin (g + 1) → ℂ | MvPolynomial.eval x P ≠ 0} := (mvPoly_continuous_eval P).isOpen_preimage _ isOpen_ne
    have hcons_bd : ∀ {y : Fin g → ℂ} {t : ℂ} {M : ℝ}, MvPolynomial.eval (Fin.cons t y) P ≠ 0 →
        ‖t‖ ≤ M → ‖H (Fin.cons t y)‖ ≤ max C 0 * (1 + M + ∑ i, ‖y i‖) ^ d := fun {y t M} ht hM ↦ by
      have hsum : ∑ i : Fin (g + 1), ‖(Fin.cons t y : Fin (g + 1) → ℂ) i‖ = ‖t‖ + ∑ i, ‖y i‖ := by
        simpa using Fin.sum_univ_succ (fun i ↦ ‖(Fin.cons t y : Fin (g + 1) → ℂ) i‖)
      refine (hbd _ ht).trans ?_; rw [hsum]
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg t]) _) (by positivity) (le_max_right _ _)
    have hex_Hy : ∀ y : Fin g → ℂ, MvPolynomial.eval y P_lc ≠ 0 → ∃ Hy : ℂ → ℂ,
        Differentiable ℂ Hy ∧ ∀ t, MvPolynomial.eval (Fin.cons t y) P ≠ 0 → Hy t = H (Fin.cons t y) := by
      intro y hy; let Z := (py y).roots.toFinset
      have hne : ∀ t ∉ Z, MvPolynomial.eval (Fin.cons t y) P ≠ 0 := fun t ht h0 ↦ ht <|
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpy_ne hy)).mpr (by dsimp only [Polynomial.IsRoot, py]; rwa [← eval_cons_finSuccEquiv]))
      have hfd : DifferentiableOn ℂ (fun t : ℂ ↦ H (Fin.cons t y)) (↑Z : Set ℂ)ᶜ := fun t ht ↦
        ((hhol.differentiableAt (hopenP.mem_nhds (hne t ht))).comp t (differentiableAt_pi.mpr
          (Fin.cases differentiableAt_id (fun j ↦ differentiableAt_const (y j))))).differentiableWithinAt
      have hfbd : ∀ c : ℂ, BddAbove (norm ∘ (fun t : ℂ ↦ H (Fin.cons t y)) '' (Metric.ball c 1 \ (↑Z : Set ℂ))) := fun c ↦
        ⟨max C 0 * (1 + (‖c‖ + 1) + ∑ i, ‖y i‖) ^ d, by
          rintro _ ⟨t, ⟨ht1, htZ⟩, rfl⟩; exact hcons_bd (hne t htZ) (by
            have := Metric.mem_ball.mp ht1; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le t c])⟩
      obtain ⟨F, hF, hFeq⟩ := remove_finite_singularities Z hfd hfbd
      exact ⟨F, hF, fun t ht ↦ hFeq t fun htZ ↦ ht <| by
        rw [eval_cons_finSuccEquiv]; exact (Polynomial.mem_roots (hpy_ne hy)).mp (Multiset.mem_toFinset.mp htZ)⟩
    classical
    let Hy : (Fin g → ℂ) → ℂ → ℂ := fun y ↦ if hy : MvPolynomial.eval y P_lc ≠ 0 then Classical.choose (hex_Hy y hy) else 0
    have hHy_spec : ∀ {y} (hy : MvPolynomial.eval y P_lc ≠ 0), Hy y = Classical.choose (hex_Hy y hy) := fun hy ↦ by
      dsimp only [Hy]; split; rfl; exact absurd hy ‹_›
    have hHy_diff : ∀ {y}, MvPolynomial.eval y P_lc ≠ 0 → Differentiable ℂ (Hy y) := fun hy ↦ (hHy_spec hy) ▸ (Classical.choose_spec (hex_Hy _ hy)).1
    have hHy_eq : ∀ {y t}, MvPolynomial.eval y P_lc ≠ 0 → MvPolynomial.eval (Fin.cons t y) P ≠ 0 → Hy y t = H (Fin.cons t y) := fun hy ht ↦
      (hHy_spec hy) ▸ (Classical.choose_spec (hex_Hy _ hy)).2 _ ht
    have hHy_bd : ∀ {y} (t : ℂ), MvPolynomial.eval y P_lc ≠ 0 →
        ‖Hy y t‖ ≤ max C 0 * (1 + (‖t‖ + (Q.natDegree : ℝ) + 1) + ∑ i, ‖y i‖) ^ d := by
      intro y t hy; let Z := (py y).roots.toFinset
      have hZ : Z.card ≤ Q.natDegree := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (py y)).trans Polynomial.natDegree_map_le)
      obtain ⟨R, hR1, hRZ, hRavoid⟩ := exists_avoiding_circle Z t
      refine norm_le_of_sphere_le (hHy_diff hy) (by linarith) fun w hw ↦ ?_
      have hwP : MvPolynomial.eval (Fin.cons w y) P ≠ 0 := fun h0 ↦ hRavoid w hw <|
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpy_ne hy)).mpr (by dsimp only [Polynomial.IsRoot, py]; rwa [← eval_cons_finSuccEquiv]))
      rw [hHy_eq hy hwP]; exact hcons_bd hwP (by
        have hdist : ‖w - t‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
        have : R ≤ (Q.natDegree : ℝ) + 1 := hRZ.trans (by gcongr); linarith [norm_sub_norm_le w t])
    have hHy_poly : ∀ {y}, MvPolynomial.eval y P_lc ≠ 0 → ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ t, Hy y t = q.eval t := fun {y} hy ↦
      entire_polyGrowth_isPolynomial (hHy_diff hy) (C := max C 0 * (1 + (Q.natDegree : ℝ) + 1 + ∑ i, ‖y i‖) ^ d) fun t ↦ by
        have hy_nn : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h1 : 1 + (‖t‖ + (Q.natDegree : ℝ) + 1) + ∑ i, ‖y i‖ ≤ (1 + (Q.natDegree : ℝ) + 1 + ∑ i, ‖y i‖) * (1 + ‖t‖) := by nlinarith [norm_nonneg t]
        calc ‖Hy y t‖ ≤ max C 0 * (1 + (‖t‖ + (Q.natDegree : ℝ) + 1) + ∑ i, ‖y i‖) ^ d := hHy_bd t hy
          _ ≤ max C 0 * ((1 + (Q.natDegree : ℝ) + 1 + ∑ i, ‖y i‖) * (1 + ‖t‖)) ^ d := by gcongr
          _ = (max C 0 * (1 + (Q.natDegree : ℝ) + 1 + ∑ i, ‖y i‖) ^ d) * (1 + ‖t‖) ^ d := by rw [mul_pow]; ring
    let nodes0 : ℕ → ℂ := Nat.cast; let S0 : Finset ℕ := Finset.range (d + 1)
    let a : ℕ → (Fin g → ℂ) → ℂ := fun k y ↦ ∑ j ∈ S0, Hy y (nodes0 j) * (Lagrange.basis S0 nodes0 j).coeff k
    have ha_eq : ∀ {y}, MvPolynomial.eval y P_lc ≠ 0 → ∀ t : ℂ, Hy y t = ∑ k ∈ S0, a k y * t ^ k := by
      intro y hy t; obtain ⟨q, hqdeg, hqeval⟩ := hHy_poly hy
      have hinj : Set.InjOn nodes0 (S0 : Set ℕ) := fun _ _ _ _ h ↦ Nat.cast_injective h
      rw [hqeval t, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqdeg)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lagrange_coeff_eq S0 nodes0 hinj (by simpa [S0] using Nat.lt_succ_of_le hqdeg) k]
      exact congrArg (· * t ^ k) (Finset.sum_congr rfl fun j _ ↦ by rw [hqeval])
    have ha_hol : ∀ k ∈ S0, DifferentiableOn ℂ (a k) {y | MvPolynomial.eval y P_lc ≠ 0} := by
      intro k _ y₀ hy₀
      let M₀ : NNReal := (py y₀).roots.toFinset.sup (fun z ↦ ‖z‖₊); let R₀ : ℝ := 1 + (M₀ : ℝ)
      let v : Fin (d + 1) → ℂ := fun i ↦ (R₀ + (i : ℕ) : ℝ)
      have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun _ _ _ _ h ↦
        Fin.ext (Nat.cast_injective (add_left_cancel (Complex.ofReal_injective h)))
      have hv_ne : ∀ i : Fin (d + 1), MvPolynomial.eval (Fin.cons (v i) y₀) P ≠ 0 := fun i h0 ↦ by
        rw [eval_cons_finSuccEquiv] at h0
        have hle : (‖v i‖₊ : ℝ) ≤ (M₀ : ℝ) := NNReal.coe_le_coe.mpr (Finset.le_sup
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpy_ne hy₀)).mpr h0)))
        have hvi : ‖v i‖ = R₀ + (i : ℝ) := by rw [Complex.norm_real, Real.norm_of_nonneg]; positivity
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith [show ‖v i‖ = (‖v i‖₊ : ℝ) from rfl]
      let U : Set (Fin g → ℂ) := {y | MvPolynomial.eval y P_lc ≠ 0} ∩ ⋂ i : Fin (d + 1), {y | MvPolynomial.eval (Fin.cons (v i) y) P ≠ 0}
      have hU_open : IsOpen U := ((mvPoly_continuous_eval P_lc).isOpen_preimage _ isOpen_ne).inter
        (isOpen_iInter_of_finite fun i ↦ ((mvPoly_continuous_eval P).comp (continuous_pi (Fin.cases continuous_const continuous_apply))).isOpen_preimage _ isOpen_ne)
      have hlocal : ∀ y ∈ U, a k y = ∑ i : Fin (d + 1), H (Fin.cons (v i) y) * (Lagrange.basis Finset.univ v i).coeff k := by
        intro y hyU; obtain ⟨q, hqdeg, hqeval⟩ := hHy_poly hyU.1
        have h1 := lagrange_coeff_eq S0 nodes0 (fun _ _ _ _ h ↦ Nat.cast_injective h) (by simpa [S0] using Nat.lt_succ_of_le hqdeg) k
        have h2 := lagrange_coeff_eq Finset.univ v hv_inj (by simpa using Nat.lt_succ_of_le hqdeg) k
        rw [show a k y = q.coeff k from by rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hqeval], h2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← hqeval (v i), hHy_eq hyU.1 (Set.mem_iInter.mp hyU.2 i)]
      have hdiff_sum : DifferentiableAt ℂ (fun y ↦ ∑ i : Fin (d + 1), H (Fin.cons (v i) y) * (Lagrange.basis Finset.univ v i).coeff k) y₀ :=
        DifferentiableAt.fun_sum fun i _ ↦ ((hhol.differentiableAt (hopenP.mem_nhds (hv_ne i))).comp y₀
          (differentiableAt_pi.mpr (Fin.cases (differentiableAt_const (v i)) (fun j ↦ differentiableAt_apply j y₀)))).mul_const _
      exact (hdiff_sum.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨hy₀, Set.mem_iInter.mpr hv_ne⟩) hlocal)).differentiableWithinAt
    have ha_bd : ∀ k ∈ S0, ∃ Ck : ℝ, ∀ y, MvPolynomial.eval y P_lc ≠ 0 → ‖a k y‖ ≤ Ck * (1 + ∑ i, ‖y i‖) ^ d := fun k _ ↦ by
      let B : ℝ := ∑ j ∈ S0, ‖(Lagrange.basis S0 nodes0 j).coeff k‖
      let Cbase : ℝ := max C 0 * (1 + (d : ℝ) + (Q.natDegree : ℝ) + 1) ^ d
      refine ⟨B * Cbase, fun y hy ↦ (norm_sum_le _ _).trans ?_⟩
      calc ∑ j ∈ S0, ‖Hy y (nodes0 j) * (Lagrange.basis S0 nodes0 j).coeff k‖
          ≤ ∑ j ∈ S0, ‖(Lagrange.basis S0 nodes0 j).coeff k‖ * (Cbase * (1 + ∑ i, ‖y i‖) ^ d) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_; rw [norm_mul, mul_comm]
            refine mul_le_mul_of_nonneg_left ((hHy_bd (nodes0 j) hy).trans ?_) (norm_nonneg _)
            have hj_le : ‖nodes0 j‖ ≤ (d : ℝ) := by rw [Complex.norm_natCast]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            have hy_nn : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            have h1 : 1 + (‖nodes0 j‖ + (Q.natDegree : ℝ) + 1) + ∑ i, ‖y i‖ ≤ (1 + (d : ℝ) + (Q.natDegree : ℝ) + 1) * (1 + ∑ i, ‖y i‖) := by nlinarith
            calc max C 0 * (1 + (‖nodes0 j‖ + (Q.natDegree : ℝ) + 1) + ∑ i, ‖y i‖) ^ d
                ≤ max C 0 * ((1 + (d : ℝ) + (Q.natDegree : ℝ) + 1) * (1 + ∑ i, ‖y i‖)) ^ d := by gcongr
              _ = Cbase * (1 + ∑ i, ‖y i‖) ^ d := by rw [mul_pow]; ring
        _ = B * Cbase * (1 + ∑ i, ‖y i‖) ^ d := by rw [← Finset.sum_mul]; ring
    have hex_Ak : ∀ k : ℕ, ∃ Ak : MvPolynomial (Fin g) ℂ, k ∈ S0 → ∀ y, MvPolynomial.eval y P_lc ≠ 0 → a k y = MvPolynomial.eval y Ak := fun k ↦ by
      by_cases hk : k ∈ S0
      · obtain ⟨Ck, hCk⟩ := ha_bd k hk; obtain ⟨Ak, hAk⟩ := ih hP_lc (ha_hol k hk) hCk; exact ⟨Ak, fun _ ↦ hAk⟩
      · exact ⟨0, fun h ↦ (hk h).elim⟩
    choose Ak hAk using hex_Ak
    let A : MvPolynomial (Fin (g + 1)) ℂ := (MvPolynomial.finSuccEquiv ℂ g).symm (∑ k ∈ S0, Polynomial.monomial k (Ak k))
    refine ⟨A, fun x hx ↦ ?_⟩
    have hagree_dense : ∀ z : Fin (g + 1) → ℂ, MvPolynomial.eval z P ≠ 0 →
        MvPolynomial.eval (Fin.tail z) P_lc ≠ 0 → H z = MvPolynomial.eval z A := fun z hz hlc ↦ by
      have hz' : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
      conv_lhs => rw [hz']
      rw [← hHy_eq hlc (hz' ▸ hz), ha_eq hlc, hz', eval_cons_finSuccEquiv]
      simp only [A, AlgEquiv.apply_symm_apply, Polynomial.map_sum, Polynomial.map_monomial]
      conv_rhs => change (Polynomial.evalRingHom (z 0)) _; rw [map_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hAk k hk _ hlc]
    obtain ⟨v, hv⟩ := exists_eval_ne_zero hP_lc
    let y₀ : Fin g → ℂ := Fin.tail x
    let lineP : ℂ[X] := MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (y₀ i) + Polynomial.X * Polynomial.C (v i - y₀ i)) P_lc
    have hline_eval : ∀ R' : MvPolynomial (Fin g) ℂ, ∀ z : ℂ,
        (MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (y₀ i) + Polynomial.X * Polynomial.C (v i - y₀ i)) R').eval z =
        MvPolynomial.eval (y₀ + z • (v - y₀)) R' := fun R' z ↦ by
      induction R' using MvPolynomial.induction_on with
      | C c => simp | add p q hp hq => simp only [map_add, Polynomial.eval_add]; rw [hp, hq]
      | mul_X p i hp => simp only [map_mul, Polynomial.eval_mul]; rw [hp]; simp [mul_comm z]
    have hline_ne : lineP ≠ 0 := fun h0 ↦ hv <| by
      have h1 : lineP.eval 1 = 0 := by simp [h0]
      rwa [hline_eval P_lc 1, show y₀ + (1 : ℂ) • (v - y₀) = v by ext i; simp] at h1
    let seq : ℕ → Fin (g + 1) → ℂ := fun n ↦ Fin.cons (x 0) (y₀ + ((n + 1 : ℕ) : ℂ)⁻¹ • (v - y₀))
    have htend_seq : Filter.Tendsto seq Filter.atTop (𝓝 x) := by
      have hnorm : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := fun n ↦ by rw [norm_inv, Complex.norm_natCast, Nat.cast_succ]
      have ht0 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) Filter.atTop (𝓝 (0 : ℂ)) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| by
          simp_rw [hnorm]
          simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
      have hy_tend : Filter.Tendsto (fun n : ℕ ↦ y₀ + ((n + 1 : ℕ) : ℂ)⁻¹ • (v - y₀)) Filter.atTop (𝓝 y₀) := by
        have := (tendsto_const_nhds (x := y₀)).add (ht0.smul (tendsto_const_nhds (x := v - y₀))); rwa [zero_smul, add_zero] at this
      rw [tendsto_pi_nhds]; intro i; cases i using Fin.cases with | zero => simp [seq] | succ j => simpa [seq, y₀, Fin.tail] using (tendsto_pi_nhds.mp hy_tend) j
    have hev_P : ∀ᶠ n in Filter.atTop, MvPolynomial.eval (seq n) P ≠ 0 := htend_seq.eventually (hopenP.mem_nhds hx)
    have hev_lc : ∀ᶠ n in Filter.atTop, MvPolynomial.eval (Fin.tail (seq n)) P_lc ≠ 0 := by
      have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) := fun a b h ↦ Nat.succ_injective (Nat.cast_injective (inv_injective h))
      let bad : Finset ℕ := lineP.roots.toFinset.preimage (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) hinj.injOn
      refine Filter.eventually_atTop.mpr ⟨bad.sup id + 1, fun n hn ↦ ?_⟩
      have hn' : n ∉ bad := fun hmem ↦ by have := Finset.le_sup (f := id) hmem; dsimp at this; omega
      have htail : Fin.tail (seq n) = y₀ + ((n + 1 : ℕ) : ℂ)⁻¹ • (v - y₀) := by ext j; simp [seq]
      rw [htail, ← hline_eval P_lc]; exact fun hroot ↦ hn' (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hline_ne).mpr hroot)))
    exact tendsto_nhds_unique ((hhol.continuousOn.continuousAt (hopenP.mem_nhds hx)).tendsto.comp htend_seq)
      (((mvPoly_continuous_eval A).continuousAt.tendsto.comp htend_seq).congr'
        (by filter_upwards [hev_P, hev_lc] with n hnP hnlc; exact (hagree_dense _ hnP hnlc).symm))

end Lib.HilbertModularForms.Geometry.Compactification
