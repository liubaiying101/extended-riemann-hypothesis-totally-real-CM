module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Lib.HilbertModularForms.Geometry.Compactification.PolyGrowthExtension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Sheeted-Cover Lagrange Rationality

Eliminates analytic connectedness of `V(Q)` from elementary Lagrange–Sturm GAGA: given an
`e`-sheeted holomorphic cover over `ℂ^g \ V(P)` with primitive element `α` and algebraically
dependent function `h`, symmetric Lagrange interpolation coefficients `c_r(x)` are single-valued
holomorphic with polynomial growth (via `cauchy_root_bound`) and therefore rational by
`isPolynomial_of_polyGrowth_compl_zeroLocus`.
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial
open scoped Polynomial Topology

namespace Lib.HilbertModularForms.Geometry.Compactification

/-- Analytic data of an `e`-sheeted cover `M_𝒫(m, ζ)_ℂ → ℂ^g \ V(P)` carrying a primitive
element `α` and an algebraically dependent meromorphic function `h = (f · h_shift) / f₀^r`. -/
structure SheetedCoverData (g e : ℕ) where
  /-- Nonzero polynomial cutting out the branch/polar locus `D = V(P) ⊂ ℂ^g`. -/
  P : MvPolynomial (Fin g) ℂ
  hP : P ≠ 0
  /-- Values of the primitive element `α` on the `e` sheets over `x ∈ ℂ^g \ V(P)`. -/
  α : (Fin g → ℂ) → Fin e → ℂ
  /-- Values of the weight-`0` function `u` on the `e` sheets over `x ∈ ℂ^g \ V(P)`. -/
  h : (Fin g → ℂ) → Fin e → ℂ
  /-- The `e` sheets of `α` are pairwise distinct off `V(P)`. -/
  distinct : ∀ x, MvPolynomial.eval x P ≠ 0 → Function.Injective (α x)
  /-- Polynomial growth bound on reciprocal sheet differences `1 / (α_i - α_j)`. -/
  disc_poly_bound : ∃ (M d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ x, MvPolynomial.eval x P ≠ 0 → ∀ i j : Fin e, i ≠ j →
      ‖(MvPolynomial.eval x P) ^ M‖ * ‖α x i - α x j‖⁻¹ ≤ C * (1 + ∑ k, ‖x k‖) ^ d
  /-- Polynomial growth bound on the primitive element sheets `α_i`. -/
  α_poly_bound : ∃ (M d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ x, MvPolynomial.eval x P ≠ 0 → ∀ i : Fin e,
      ‖(MvPolynomial.eval x P) ^ M * α x i‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d
  /-- Algebraic dependence polynomial `Q(x; T)` vanishing on every sheet `h_i(x)`. -/
  Q : (MvPolynomial (Fin g) ℂ)[X]
  hQ_deg : 1 ≤ Q.natDegree
  hQ_lc : ∀ x, MvPolynomial.eval x P ≠ 0 → MvPolynomial.eval x Q.leadingCoeff ≠ 0
  hQ_eval : ∀ x, MvPolynomial.eval x P ≠ 0 → ∀ i : Fin e,
    (Q.map (MvPolynomial.eval x)).eval (h x i) = 0
  /-- Locally near every `x₀ ∉ V(P)`, the unordered `e` sheets `(α_i, h_i)` vary holomorphically. -/
  local_holomorphic : ∀ x₀, MvPolynomial.eval x₀ P ≠ 0 →
    ∃ U ∈ 𝓝 x₀, ∃ (α' h' : (Fin g → ℂ) → Fin e → ℂ),
      (∀ i, DifferentiableOn ℂ (fun x ↦ α' x i) U ∧ DifferentiableOn ℂ (fun x ↦ h' x i) U) ∧
      ∀ x ∈ U, ∃ σ : Equiv.Perm (Fin e), ∀ i, α' x i = α x (σ i) ∧ h' x i = h x (σ i)

/-- The `r`-th coefficient `c_r(x)` of the Lagrange interpolant across the `e` sheets over `x`. -/
def lagrangeSheetCoeff {g e : ℕ} (D : SheetedCoverData g e) (r : Fin e) (x : Fin g → ℂ) : ℂ :=
  (Lagrange.interpolate Finset.univ (D.α x) (D.h x)).coeff (r : ℕ)

private lemma mvPoly_differentiable {g : ℕ} (F : MvPolynomial (Fin g) ℂ) :
    Differentiable ℂ (fun x : Fin g → ℂ ↦ MvPolynomial.eval x F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [differentiable_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private lemma differentiableOn_prod {g : ℕ} {U : Set (Fin g → ℂ)} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin g → ℂ) → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mvPoly_exists_eval_ne_zero :
    ∀ {g : ℕ} (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → ∃ x : Fin g → ℂ, MvPolynomial.eval x P ≠ 0
  | 0, P, hP => by
    have hC : ∀ Q : MvPolynomial (Fin 0) ℂ, Q = MvPolynomial.C (MvPolynomial.eval 0 Q) := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add]; nth_rw 1 [hp, hq]
      | mul_X _ i => exact Fin.elim0 i
    exact ⟨0, fun h0 ↦ hP (by rw [hC P, h0, map_zero])⟩
  | n + 1, P, hP => by
    let q := MvPolynomial.finSuccEquiv ℂ n P
    have hq_lc : q.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr ((MvPolynomial.finSuccEquiv ℂ n).map_ne_zero_iff.mpr hP)
    obtain ⟨s, hs⟩ := mvPoly_exists_eval_ne_zero q.leadingCoeff hq_lc
    let p : ℂ[X] := q.map (MvPolynomial.eval s)
    have hp_ne : p ≠ 0 := fun h0 ↦ hs (by simpa [p] using congrArg (fun f : ℂ[X] ↦ f.coeff q.natDegree) h0)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    refine ⟨Fin.cons y s, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    simpa [p, Polynomial.mem_roots hp_ne] using hy

private lemma polyBound_add {g : ℕ} {S : Set (Fin g → ℂ)} {f₁ f₂ : (Fin g → ℂ) → ℝ}
    (h₁ : ∃ d C, 0 ≤ C ∧ ∀ x ∈ S, f₁ x ≤ C * (1 + ∑ k, ‖x k‖) ^ d)
    (h₂ : ∃ d C, 0 ≤ C ∧ ∀ x ∈ S, f₂ x ≤ C * (1 + ∑ k, ‖x k‖) ^ d) :
    ∃ d C, 0 ≤ C ∧ ∀ x ∈ S, f₁ x + f₂ x ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  rcases h₁ with ⟨d₁, C₁, hC₁, hf₁⟩; rcases h₂ with ⟨d₂, C₂, hC₂, hf₂⟩
  refine ⟨max d₁ d₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx ↦ ?_⟩
  have hB : 1 ≤ 1 + ∑ k : Fin g, ‖x k‖ := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (x k))]
  calc f₁ x + f₂ x
      ≤ C₁ * (1 + ∑ k, ‖x k‖) ^ max d₁ d₂ + C₂ * (1 + ∑ k, ‖x k‖) ^ max d₁ d₂ :=
        add_le_add ((hf₁ x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left _ _)) hC₁))
          ((hf₂ x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right _ _)) hC₂))
    _ = (C₁ + C₂) * (1 + ∑ k, ‖x k‖) ^ max d₁ d₂ := by ring

private lemma polyBound_sum {g : ℕ} {S : Set (Fin g → ℂ)} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin g → ℂ) → ℝ)
    (hf : ∀ i ∈ s, ∃ d C, 0 ≤ C ∧ ∀ x ∈ S, f i x ≤ C * (1 + ∑ k, ‖x k‖) ^ d) :
    ∃ d C, 0 ≤ C ∧ ∀ x ∈ S, ∑ i ∈ s, f i x ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun x _ ↦ by simp⟩
  | insert a s ha ih =>
    rcases polyBound_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨d, C, hC, hbd⟩
    exact ⟨d, C, hC, fun x hx ↦ by simpa [Finset.sum_insert ha] using hbd x hx⟩

private lemma mvPoly_poly_bound {g : ℕ} (F : MvPolynomial (Fin g) ℂ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Fin g → ℂ, ‖MvPolynomial.eval x F‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, ‖a‖, norm_nonneg a, fun x ↦ by simp⟩
  | add p q hp hq =>
    rcases hp with ⟨d₁, C₁, hC₁, h₁⟩; rcases hq with ⟨d₂, C₂, hC₂, h₂⟩
    rcases polyBound_add (S := Set.univ) ⟨d₁, C₁, hC₁, fun x _ ↦ h₁ x⟩ ⟨d₂, C₂, hC₂, fun x _ ↦ h₂ x⟩ with
      ⟨d, C, hC, hbd⟩
    exact ⟨d, C, hC, fun x ↦ by simpa [map_add] using (norm_add_le _ _).trans (hbd x (Set.mem_univ x))⟩
  | mul_X p i hp =>
    rcases hp with ⟨d, C, hC, h⟩
    refine ⟨d + 1, C, hC, fun x ↦ ?_⟩
    have hxi : ‖x i‖ ≤ 1 + ∑ k, ‖x k‖ := by
      linarith [Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k)) (Finset.mem_univ i)]
    calc ‖MvPolynomial.eval x (p * MvPolynomial.X i)‖ = ‖MvPolynomial.eval x p‖ * ‖x i‖ := by simp [map_mul]
      _ ≤ (C * (1 + ∑ k, ‖x k‖) ^ d) * (1 + ∑ k, ‖x k‖) := mul_le_mul (h x) hxi (norm_nonneg _) (by positivity)
      _ = C * (1 + ∑ k, ‖x k‖) ^ (d + 1) := by ring

private lemma lagrange_interpolate_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] (v r : ι → F) (σ : Equiv.Perm ι) :
    Lagrange.interpolate Finset.univ (v ∘ σ) (r ∘ σ) = Lagrange.interpolate Finset.univ v r := by
  rw [Lagrange.interpolate_eq_sum, Lagrange.interpolate_eq_sum]
  refine Finset.sum_equiv σ (fun i ↦ by simp) fun i _ ↦ ?_
  have hprod : ∀ (f : ι → F[X]),
      ∏ j ∈ Finset.univ.erase i, f (σ j) = ∏ k ∈ Finset.univ.erase (σ i), f k := fun f ↦
    Finset.prod_equiv σ (fun j ↦ by simp [σ.injective.ne_iff]) (fun _ _ ↦ rfl)
  have hprodF : ∏ j ∈ Finset.univ.erase i, (v (σ i) - v (σ j)) =
      ∏ k ∈ Finset.univ.erase (σ i), (v (σ i) - v k) :=
    Finset.prod_equiv σ (fun j ↦ by simp [σ.injective.ne_iff]) (fun _ _ ↦ rfl)
  simp only [Function.comp_apply]
  rw [hprodF, hprod (fun k ↦ X - C (v k))]

private lemma prod_X_sub_C_coeff_differentiableOn {g : ℕ} (U : Set (Fin g → ℂ))
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : (Fin g → ℂ) → ι → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (fun x ↦ f x i) U) :
    ∀ k : ℕ, DifferentiableOn ℂ (fun x ↦ (∏ j ∈ s, (X - C (f x j))).coeff k) U := by
  induction s using Finset.induction_on with
  | empty => intro k; simp [differentiableOn_const]
  | insert a s ha ih =>
    intro k; simp_rw [Finset.prod_insert ha]
    cases k with
    | zero =>
      have h0 : ∀ x, ((X - C (f x a)) * ∏ j ∈ s, (X - C (f x j))).coeff 0 =
          -(f x a) * (∏ j ∈ s, (X - C (f x j))).coeff 0 := fun x ↦ by
        rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, neg_mul]
      simp_rw [h0]; exact (hf a).neg.mul (ih 0)
    | succ m =>
      have hm : ∀ x, ((X - C (f x a)) * ∏ j ∈ s, (X - C (f x j))).coeff (m + 1) =
          (∏ j ∈ s, (X - C (f x j))).coeff m - f x a * (∏ j ∈ s, (X - C (f x j))).coeff (m + 1) :=
        fun x ↦ by rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      simp_rw [hm]; exact (ih m).sub ((hf a).mul (ih (m + 1)))

private lemma prod_X_sub_C_coeff_norm_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ℂ) (v : ι → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ j ∈ s, ‖p * v j‖ ≤ B) :
    ∀ k : ℕ, ‖p ^ s.card * (∏ j ∈ s, (X - C (v j))).coeff k‖ ≤ (‖p‖ + B) ^ s.card := by
  have heq : ∀ s' : Finset ι,
      C (p ^ s'.card) * ∏ j ∈ s', (X - C (v j)) = ∏ j ∈ s', (C p * X - C (p * v j)) := by
    intro s'; induction s' using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ', map_mul, Finset.prod_insert ha,
        Finset.prod_insert ha, ← ih]; simp only [map_mul]; ring
  suffices hmain : ∀ s' : Finset ι, (∀ j ∈ s', ‖p * v j‖ ≤ B) →
      ∀ k : ℕ, ‖(∏ j ∈ s', (C p * X - C (p * v j))).coeff k‖ ≤ (‖p‖ + B) ^ s'.card by
    intro k; simpa only [← coeff_C_mul, heq s] using hmain s hB k
  intro s' hs'; induction s' using Finset.induction_on with
  | empty => intro k; simp [Polynomial.coeff_one]; split_ifs <;> norm_num
  | insert a s' ha ih =>
    intro k; have ih' := ih (fun j hj ↦ hs' j (Finset.mem_insert_of_mem hj))
    have haB : ‖p * v a‖ ≤ B := hs' a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    cases k with
    | zero =>
      have h0 : ((C p * X - C (p * v a)) * ∏ j ∈ s', (C p * X - C (p * v j))).coeff 0 =
          -(p * v a) * (∏ j ∈ s', (C p * X - C (p * v j))).coeff 0 := by
        rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_sub, coeff_C_mul, neg_mul]
      rw [h0, norm_mul, norm_neg]
      calc ‖p * v a‖ * ‖(∏ j ∈ s', (C p * X - C (p * v j))).coeff 0‖
          ≤ B * (‖p‖ + B) ^ s'.card := mul_le_mul haB (ih' 0) (norm_nonneg _) hB0
        _ ≤ (‖p‖ + B) * (‖p‖ + B) ^ s'.card :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg p)) (by positivity)
    | succ m =>
      have hm : ((C p * X - C (p * v a)) * ∏ j ∈ s', (C p * X - C (p * v j))).coeff (m + 1) =
          p * (∏ j ∈ s', (C p * X - C (p * v j))).coeff m -
            (p * v a) * (∏ j ∈ s', (C p * X - C (p * v j))).coeff (m + 1) := by
        rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]
      rw [hm]
      calc _ ≤ ‖p‖ * ‖(∏ j ∈ s', (C p * X - C (p * v j))).coeff m‖ +
              ‖p * v a‖ * ‖(∏ j ∈ s', (C p * X - C (p * v j))).coeff (m + 1)‖ :=
            (norm_sub_le _ _).trans (by simp only [norm_mul, le_refl])
        _ ≤ ‖p‖ * (‖p‖ + B) ^ s'.card + B * (‖p‖ + B) ^ s'.card :=
            add_le_add (mul_le_mul_of_nonneg_left (ih' m) (norm_nonneg p))
              (mul_le_mul haB (ih' (m + 1)) (norm_nonneg _) hB0)
        _ = (‖p‖ + B) * (‖p‖ + B) ^ s'.card := by ring

/-- **Step (iii) — Lagrange interpolation across `e` sheets (`Audit A Gap 1` item 2):**
eliminates analytic connectedness of `V(Q)` completely; yields `h ∈ ℂ(x_1, ..., x_g)[α]`. -/
theorem lagrange_sheets_rational {g e : ℕ} (D : SheetedCoverData g e) :
    ∃ (Q₀ : MvPolynomial (Fin g) ℂ) (A : Fin e → MvPolynomial (Fin g) ℂ),
      Q₀ ≠ 0 ∧
      (∀ x, MvPolynomial.eval x D.P ≠ 0 → MvPolynomial.eval x Q₀ ≠ 0) ∧
      ∀ x, MvPolynomial.eval x D.P ≠ 0 → ∀ i : Fin e,
        MvPolynomial.eval x Q₀ * D.h x i =
          ∑ r : Fin e, MvPolynomial.eval x (A r) * (D.α x i) ^ (r : ℕ) := by
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · exact ⟨1, Fin.elim0, one_ne_zero, fun x _ ↦ by simp, fun x _ i ↦ Fin.elim0 i⟩
  rcases D.disc_poly_bound with ⟨M_disc, d_disc, C_disc, hC_disc, hdisc⟩
  rcases D.α_poly_bound with ⟨M_α, d_α, C_α, hC_α, hα⟩
  let K : ℕ := (e - 1) * (M_disc + M_α)
  let Q₀ : MvPolynomial (Fin g) ℂ := D.P ^ K * D.Q.leadingCoeff
  have hlc_ne : D.Q.leadingCoeff ≠ 0 := fun h0 ↦ by
    obtain ⟨x₀, hx₀⟩ := mvPoly_exists_eval_ne_zero D.P D.hP; exact D.hQ_lc x₀ hx₀ (by simp [h0])
  have hQ₀_ne : Q₀ ≠ 0 := mul_ne_zero (pow_ne_zero K D.hP) hlc_ne
  have hQ₀_eval : ∀ x, MvPolynomial.eval x D.P ≠ 0 → MvPolynomial.eval x Q₀ ≠ 0 := fun x hx ↦ by
    simp only [Q₀, map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero K hx) (D.hQ_lc x hx)
  let S : Set (Fin g → ℂ) := {x | MvPolynomial.eval x D.P ≠ 0}
  have hS_open : IsOpen S := isOpen_ne.preimage (mvPoly_differentiable D.P).continuous
  let H : Fin e → (Fin g → ℂ) → ℂ := fun r x ↦ MvPolynomial.eval x Q₀ * lagrangeSheetCoeff D r x
  have hH_hol : ∀ r : Fin e, DifferentiableOn ℂ (H r) S := by
    intro r x₀ hx₀
    rcases D.local_holomorphic x₀ hx₀ with ⟨U, hU, α', h', hdiff', hperm⟩
    let V : Set (Fin g → ℂ) := U ∩ S
    have hV_nhds : V ∈ 𝓝 x₀ := Filter.inter_mem hU (hS_open.mem_nhds hx₀)
    let G : (Fin g → ℂ) → ℂ := fun x ↦
      MvPolynomial.eval x Q₀ * (Lagrange.interpolate Finset.univ (α' x) (h' x)).coeff (r : ℕ)
    have hG_eq : ∀ x ∈ V, H r x = G x := fun x hx ↦ by
      rcases hperm x hx.1 with ⟨σ, hσ⟩
      dsimp only [H, G, lagrangeSheetCoeff]
      rw [show α' x = D.α x ∘ σ from funext fun i ↦ (hσ i).1,
        show h' x = D.h x ∘ σ from funext fun i ↦ (hσ i).2, lagrange_interpolate_perm]
    have hG_diff : DifferentiableOn ℂ G V := by
      have hcoeff_eq : ∀ x, (Lagrange.interpolate Finset.univ (α' x) (h' x)).coeff (r : ℕ) =
          ∑ i : Fin e, (h' x i / ∏ j ∈ Finset.univ.erase i, (α' x i - α' x j)) *
            (∏ j ∈ Finset.univ.erase i, (X - C (α' x j))).coeff (r : ℕ) := fun x ↦ by
        rw [Lagrange.interpolate_eq_sum, finsetSum_coeff]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coeff_C_mul]
      simp_rw [G, hcoeff_eq]
      refine (mvPoly_differentiable Q₀).differentiableOn.mul (DifferentiableOn.fun_sum fun i _ ↦ ?_)
      refine DifferentiableOn.mul ?_
        (prod_X_sub_C_coeff_differentiableOn V (Finset.univ.erase i) α'
          (fun j ↦ (hdiff' j).1.mono Set.inter_subset_left) (r : ℕ))
      have hnum : DifferentiableOn ℂ (fun x ↦ h' x i) V := (hdiff' i).2.mono Set.inter_subset_left
      have hden : DifferentiableOn ℂ (fun x ↦ ∏ j ∈ Finset.univ.erase i, (α' x i - α' x j)) V :=
        differentiableOn_prod _ _ fun j _ ↦ ((hdiff' i).1.sub (hdiff' j).1).mono Set.inter_subset_left
      have hden_ne : ∀ x ∈ V, ∏ j ∈ Finset.univ.erase i, (α' x i - α' x j) ≠ 0 := fun x hx ↦ by
        rw [Finset.prod_ne_zero_iff]; intro j hj; rcases hperm x hx.1 with ⟨σ, hσ⟩
        have hσne : σ i ≠ σ j := fun heq ↦ (Finset.mem_erase.mp hj).1 (σ.injective heq).symm
        rw [(hσ i).1, (hσ j).1, sub_ne_zero]; exact fun heq ↦ hσne (D.distinct x hx.2 heq)
      simp_rw [div_eq_mul_inv]
      exact hnum.mul fun x hx ↦ (differentiableAt_inv_iff.mpr (hden_ne x hx)).comp_differentiableWithinAt x (hden x hx)
    exact ((hG_diff.differentiableAt hV_nhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hV_nhds hG_eq)).differentiableWithinAt
  have hH_bd : ∀ r : Fin e, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x, MvPolynomial.eval x D.P ≠ 0 → ‖H r x‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
    intro r
    let term : Fin e → (Fin g → ℂ) → ℂ := fun i x ↦
      (MvPolynomial.eval x D.Q.leadingCoeff * D.h x i) *
        ((MvPolynomial.eval x D.P ^ M_disc) ^ (e - 1) *
          (∏ j ∈ Finset.univ.erase i, (D.α x i - D.α x j))⁻¹) *
        ((MvPolynomial.eval x D.P ^ M_α) ^ (e - 1) *
          (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (D.α x j))).coeff (r : ℕ))
    have hcoeff_eq : ∀ x, H r x = ∑ i : Fin e, term i x := fun x ↦ by
      dsimp only [H, lagrangeSheetCoeff, term]
      rw [Lagrange.interpolate_eq_sum, finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_C_mul]; simp only [Q₀, map_mul, map_pow, K, div_eq_mul_inv]; ring_nf
    suffices hS_bd : ∃ d C, 0 ≤ C ∧ ∀ x ∈ S, ∑ i : Fin e, ‖term i x‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d by
      rcases hS_bd with ⟨d, C, hC, hbd⟩
      exact ⟨d, C, hC, fun x hx ↦ by rw [hcoeff_eq]; exact (norm_sum_le _ _).trans (hbd x hx)⟩
    refine polyBound_sum Finset.univ (fun i x ↦ ‖term i x‖) fun i _ ↦ ?_
    have hlc_bd : ∃ d C, 0 ≤ C ∧ ∀ x ∈ S,
        ‖MvPolynomial.eval x D.Q.leadingCoeff‖ ≤ C * (1 + ∑ k, ‖x k‖) ^ d := by
      rcases mvPoly_poly_bound D.Q.leadingCoeff with ⟨d, C, hC, h⟩; exact ⟨d, C, hC, fun x _ ↦ h x⟩
    have hcoeffs_bd : ∃ d C, 0 ≤ C ∧ ∀ x ∈ S,
        ∑ k ∈ Finset.range D.Q.natDegree, ‖MvPolynomial.eval x (D.Q.coeff k)‖ ≤
          C * (1 + ∑ k, ‖x k‖) ^ d :=
      polyBound_sum (Finset.range D.Q.natDegree) (fun k x ↦ ‖MvPolynomial.eval x (D.Q.coeff k)‖)
        fun k _ ↦ by rcases mvPoly_poly_bound (D.Q.coeff k) with ⟨d, C, hC, h⟩; exact ⟨d, C, hC, fun x _ ↦ h x⟩
    rcases polyBound_add hlc_bd hcoeffs_bd with ⟨d₁, C₁, hC₁, hbd₁⟩
    rcases mvPoly_poly_bound (D.P ^ M_α) with ⟨dP, CP, hCP, hbdP⟩
    refine ⟨d₁ + d_disc * (e - 1) + max dP d_α * (e - 1),
      C₁ * C_disc ^ (e - 1) * (CP + C_α) ^ (e - 1), by positivity, fun x hx ↦ ?_⟩
    have hB1 : 1 ≤ 1 + ∑ k : Fin g, ‖x k‖ := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (x k))]
    have h1 : ‖MvPolynomial.eval x D.Q.leadingCoeff * D.h x i‖ ≤ C₁ * (1 + ∑ k, ‖x k‖) ^ d₁ := by
      let q := D.Q.map (MvPolynomial.eval x)
      have hq_deg : q.natDegree = D.Q.natDegree := le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by simpa [q, Polynomial.coeff_map] using D.hQ_lc x hx))
      have hcrb := cauchy_root_bound (hq_deg ▸ D.hQ_deg) (D.hQ_eval x hx i)
      rw [show q.leadingCoeff = MvPolynomial.eval x D.Q.leadingCoeff by
        rw [Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_map, Polynomial.leadingCoeff], hq_deg] at hcrb
      have hsum_eq : ∑ k ∈ Finset.range D.Q.natDegree, ‖q.coeff k‖ =
          ∑ k ∈ Finset.range D.Q.natDegree, ‖MvPolynomial.eval x (D.Q.coeff k)‖ :=
        Finset.sum_congr rfl fun k _ ↦ by simp [q, Polynomial.coeff_map]
      rw [norm_mul]; exact (hsum_eq ▸ hcrb).trans (hbd₁ x hx)
    have hcard : (Finset.univ.erase i : Finset (Fin e)).card = e - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have h2 : ‖(MvPolynomial.eval x D.P ^ M_disc) ^ (e - 1) *
        (∏ j ∈ Finset.univ.erase i, (D.α x i - D.α x j))⁻¹‖ ≤
        C_disc ^ (e - 1) * (1 + ∑ k, ‖x k‖) ^ (d_disc * (e - 1)) := by
      have hprod_le : ∀ s : Finset (Fin e), (∀ j ∈ s, j ≠ i) →
          ∏ j ∈ s, ‖MvPolynomial.eval x D.P ^ M_disc‖ * ‖D.α x i - D.α x j‖⁻¹ ≤
            ∏ _j ∈ s, C_disc * (1 + ∑ k, ‖x k‖) ^ d_disc := fun s hs ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hdisc x hx i a (hs a (Finset.mem_insert_self a s)).symm)
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) (by positivity) (by positivity)
      calc _ = ∏ j ∈ Finset.univ.erase i, ‖MvPolynomial.eval x D.P ^ M_disc‖ * ‖D.α x i - D.α x j‖⁻¹ := by
            rw [norm_mul, norm_inv, norm_pow, norm_prod, ← hcard, ← Finset.prod_const,
              ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        _ ≤ ∏ _j ∈ Finset.univ.erase i, C_disc * (1 + ∑ k, ‖x k‖) ^ d_disc :=
            hprod_le _ fun j hj ↦ (Finset.mem_erase.mp hj).1
        _ = _ := by rw [Finset.prod_const, hcard, mul_pow, ← pow_mul]
    have h3 : ‖(MvPolynomial.eval x D.P ^ M_α) ^ (e - 1) *
        (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (D.α x j))).coeff (r : ℕ)‖ ≤
        (CP + C_α) ^ (e - 1) * (1 + ∑ k, ‖x k‖) ^ (max dP d_α * (e - 1)) := by
      have hbd := prod_X_sub_C_coeff_norm_le (Finset.univ.erase i)
        (MvPolynomial.eval x D.P ^ M_α) (D.α x) (C_α * (1 + ∑ k, ‖x k‖) ^ d_α)
        (by positivity) (fun j _ ↦ hα x hx j) (r : ℕ)
      rw [hcard] at hbd
      have hP' : ‖MvPolynomial.eval x D.P ^ M_α‖ ≤ CP * (1 + ∑ k, ‖x k‖) ^ dP := by
        simpa [map_pow] using hbdP x
      have hsum : ‖MvPolynomial.eval x D.P ^ M_α‖ + C_α * (1 + ∑ k, ‖x k‖) ^ d_α ≤
          (CP + C_α) * (1 + ∑ k, ‖x k‖) ^ max dP d_α :=
        calc _ ≤ CP * (1 + ∑ k, ‖x k‖) ^ max dP d_α + C_α * (1 + ∑ k, ‖x k‖) ^ max dP d_α :=
              add_le_add (hP'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (le_max_left _ _)) hCP))
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (le_max_right _ _)) hC_α)
          _ = _ := by ring
      calc _ ≤ _ := hbd
        _ ≤ ((CP + C_α) * (1 + ∑ k, ‖x k‖) ^ max dP d_α) ^ (e - 1) := pow_le_pow_left₀ (by positivity) hsum _
        _ = _ := by rw [mul_pow, ← pow_mul]
    dsimp only [term]; rw [norm_mul, norm_mul]
    calc _ ≤ (C₁ * (1 + ∑ k, ‖x k‖) ^ d₁) * (C_disc ^ (e - 1) * (1 + ∑ k, ‖x k‖) ^ (d_disc * (e - 1))) *
            ((CP + C_α) ^ (e - 1) * (1 + ∑ k, ‖x k‖) ^ (max dP d_α * (e - 1))) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  choose A hA using fun r : Fin e ↦
    let ⟨_, _, _, hbd⟩ := hH_bd r
    isPolynomial_of_polyGrowth_compl_zeroLocus D.hP (hH_hol r) hbd
  refine ⟨Q₀, A, hQ₀_ne, hQ₀_eval, fun x hx i ↦ ?_⟩
  let L := Lagrange.interpolate Finset.univ (D.α x) (D.h x)
  have hL_deg : L.degree < e := by
    simpa [L, Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (D.h x) (D.distinct x hx).injOn
  have hL_nat : L.natDegree < e := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · simpa [hL0] using he_pos
    · exact (Polynomial.natDegree_lt_iff_degree_lt hL0).mpr hL_deg
  have hL_sum : D.h x i = ∑ r : Fin e, lagrangeSheetCoeff D r x * (D.α x i) ^ (r : ℕ) := by
    rw [← Lagrange.eval_interpolate_at_node (D.h x) (D.distinct x hx).injOn (Finset.mem_univ i)]
    change L.eval (D.α x i) = _
    rw [Polynomial.eval_eq_sum_range' hL_nat, ← Fin.sum_univ_eq_sum_range]; rfl
  rw [hL_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, ← hA r x hx]

end Lib.HilbertModularForms.Geometry.Compactification
