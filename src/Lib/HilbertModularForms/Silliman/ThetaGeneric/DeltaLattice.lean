module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# The glued lattice `Δ_p = A_{p-1}^4 + C` (scaled by `p`)

For integers `a, b` with `p ∣ 1 + a² + b²`, the self-dual code `C = ⟨(1,0,a,b), (0,1,b,-a)⟩ ⊂ 𝔽_p⁴`
glues four copies of `A_{p-1}` into a unimodular lattice. We work with `p · Δ_p ⊂ ℤ^{4 × p}`:

`lat p a b = {y | every block sum is 0, ∃ c₁ c₂, y(k,i) ≡ c₁ v₁(k) + c₂ v₂(k) (mod p)}`,

with the form `dot y y' / p²`. Main results:

* `sq_dvd_dot`: the form is integral on `lat`;
* `self_dual`: every rational sum-zero vector pairing integrally with `lat` lies in `lat`;
* `shift`: cyclic coordinate shift in each block; it preserves `lat` and `dot`, `shift^p = 1`,
  and it has no nonzero fixed sum-zero rational vector.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric.DeltaP

variable (p : ℕ) (a b : ℤ)

/-- Index set `Fin 4 × Fin p` of the ambient `ℤ^{4p}`. -/
abbrev Idx := Fin 4 × Fin p

/-- First glue word `(1, 0, a, b)`. -/
def v1 : Fin 4 → ℤ := ![1, 0, a, b]

/-- Second glue word `(0, 1, b, -a)`. -/
def v2 : Fin 4 → ℤ := ![0, 1, b, -a]

/-- Codeword `c₁ v₁ + c₂ v₂`. -/
def glue (c₁ c₂ : ℤ) (k : Fin 4) : ℤ := c₁ * v1 a b k + c₂ * v2 a b k

/-- The lattice `p · Δ_p ⊂ ℤ^{4p}`. -/
def lat : Submodule ℤ (Idx p → ℤ) where
  carrier := {y | (∀ k, ∑ i, y (k, i) = 0) ∧
    ∃ c₁ c₂ : ℤ, ∀ k i, (p : ℤ) ∣ y (k, i) - glue a b c₁ c₂ k}
  add_mem' := by
    rintro y y' ⟨hs, c₁, c₂, hc⟩ ⟨hs', c₁', c₂', hc'⟩
    refine ⟨fun k ↦ by simp [Finset.sum_add_distrib, hs k, hs' k], c₁ + c₁', c₂ + c₂',
      fun k i ↦ ?_⟩
    have := dvd_add (hc k i) (hc' k i)
    convert this using 1; simp only [glue, Pi.add_apply]; ring
  zero_mem' := ⟨fun k ↦ by simp, 0, 0, fun k i ↦ by simp [glue]⟩
  smul_mem' := by
    rintro n y ⟨hs, c₁, c₂, hc⟩
    refine ⟨fun k ↦ by simp [← Finset.mul_sum, hs k], n * c₁, n * c₂, fun k i ↦ ?_⟩
    have := dvd_mul_of_dvd_right (hc k i) n
    convert this using 1; simp only [glue, Pi.smul_apply, smul_eq_mul]; ring

/-- Standard dot product on `ℤ^{4p}`. -/
def dot (y y' : Idx p → ℤ) : ℤ := ∑ x, y x * y' x

variable {p a b}

theorem dot_comm (y y' : Idx p → ℤ) : dot p y y' = dot p y' y := by
  simp only [dot, mul_comm]

private theorem block_sum_n (hp : p ≠ 0) {y : Idx p → ℤ} {c₁ c₂ : ℤ} (n : Fin 4 → Fin p → ℤ)
    (hs : ∀ k, ∑ i, y (k, i) = 0) (hn : ∀ k i, y (k, i) - glue a b c₁ c₂ k = p * n k i)
    (k : Fin 4) : ∑ i, n k i = -glue a b c₁ c₂ k := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have h := hs k
  rw [Finset.sum_congr rfl fun i _ ↦ (by linear_combination hn k i :
    y (k, i) = p * n k i + glue a b c₁ c₂ k), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact mul_left_cancel₀ hp' (by linear_combination h)

/-- **Integrality:** `p² ∣ y · y'` on `lat`. -/
theorem sq_dvd_dot (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2) (hp : p ≠ 0) {y y' : Idx p → ℤ}
    (hy : y ∈ lat p a b) (hy' : y' ∈ lat p a b) : (p : ℤ) ^ 2 ∣ dot p y y' := by
  obtain ⟨hs, c₁, c₂, hc⟩ := hy
  obtain ⟨hs', c₁', c₂', hc'⟩ := hy'
  choose n hn using hc
  choose n' hn' using hc'
  obtain ⟨K, hK⟩ := hab
  have hsn := block_sum_n hp n hs hn
  have hsn' := block_sum_n hp n' hs' hn'
  set g := glue a b c₁ c₂
  set g' := glue a b c₁' c₂'
  have hk : ∀ k, ∑ i, y (k, i) * y' (k, i) = p ^ 2 * ∑ i, n k i * n' k i -
      p * (g k * g' k) := by
    intro k
    have hterm : ∀ i, y (k, i) * y' (k, i) = p ^ 2 * (n k i * n' k i) + p * g k * n' k i +
        p * g' k * n k i + g k * g' k := by
      intro i
      have e1 : y (k, i) = p * n k i + g k := by linear_combination hn k i
      have e2 : y' (k, i) = p * n' k i + g' k := by linear_combination hn' k i
      rw [e1, e2]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsn k, hsn' k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨∑ k, ∑ i, n k i * n' k i - K * (c₁ * c₁' + c₂ * c₂'), ?_⟩
  rw [dot, Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ ↦ hk k]
  simp only [Fin.sum_univ_four, g, g', glue, v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-(p : ℤ) * (c₁ * c₁' + c₂ * c₂')) * hK

/-- The integral form `B(y, y') = (y · y') / p²` on `lat`. -/
def form (y y' : Idx p → ℤ) : ℤ := dot p y y' / (p : ℤ) ^ 2

theorem sq_mul_form (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2) (hp : p ≠ 0) {y y' : Idx p → ℤ}
    (hy : y ∈ lat p a b) (hy' : y' ∈ lat p a b) : (p : ℤ) ^ 2 * form y y' = dot p y y' :=
  Int.mul_ediv_cancel' (sq_dvd_dot hab hp hy hy')

/-! ### Self-duality -/

private theorem sum_mul_single {z : Idx p → ℚ} (x₀ : Idx p) (c : ℤ) :
    ∑ x, z x * ((Pi.single x₀ c : Idx p → ℤ) x : ℚ) = z x₀ * c := by
  simp [Pi.single_apply]

/-- **Self-duality:** a rational sum-zero vector pairing integrally (after `/ p²`) with `lat`
is an element of `lat`. -/
theorem self_dual (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2) (hp : 1 < p) (z : Idx p → ℚ)
    (hz_sum : ∀ k, ∑ i, z (k, i) = 0)
    (hz : ∀ y ∈ lat p a b, ∃ n : ℤ, ∑ x, z x * (y x : ℚ) = (p : ℚ) ^ 2 * n) :
    ∃ y ∈ lat p a b, ∀ x, z x = y x := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let i₀ : Fin p := ⟨0, by omega⟩
  -- Step 1: `z (k, i) - z (k, i₀) ∈ p ℤ`.
  have h1 : ∀ k i, ∃ n : ℤ, z (k, i) - z (k, i₀) = p * n := by
    intro k i
    let y : Idx p → ℤ := Pi.single (k, i) (p : ℤ) - Pi.single (k, i₀) (p : ℤ)
    have hy : y ∈ lat p a b := by
      refine ⟨fun k' ↦ ?_, 0, 0, fun k' i' ↦ ?_⟩
      · simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Prod.mk.injEq]
        by_cases hk : k' = k <;> simp [hk]
      · simp only [y, glue, Pi.sub_apply, Pi.single_apply, zero_mul, add_zero, sub_zero]
        split_ifs <;> simp
    obtain ⟨n, hn⟩ := hz y hy
    refine ⟨n, mul_left_cancel₀ hp0 ?_⟩
    have : ∑ x, z x * (y x : ℚ) = z (k, i) * p - z (k, i₀) * p := by
      simp only [y, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, sum_mul_single,
        Int.cast_natCast]
    linear_combination this.symm.trans hn
  choose n hn using h1
  -- Step 2: `z (k, i₀) = t k ∈ ℤ`.
  let t : Fin 4 → ℤ := fun k ↦ -∑ i, n k i
  have ht : ∀ k, z (k, i₀) = t k := by
    intro k
    have hsum := hz_sum k
    rw [Finset.sum_congr rfl fun i _ ↦ (by linear_combination hn k i :
      z (k, i) = z (k, i₀) + p * n k i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    simp only [t, Int.cast_neg, Int.cast_sum]
    exact mul_left_cancel₀ hp0 (by linear_combination hsum)
  have hz_eq : ∀ k i, z (k, i) = t k + p * n k i := fun k i ↦ by
    linear_combination ht k + hn k i
  -- Step 3: glue tests give `p ∣ ∑ glue · t`.
  have h3 : ∀ c₁ c₂ : ℤ, ∃ N : ℤ, ∑ k, glue a b c₁ c₂ k * t k = p * N := by
    intro c₁ c₂
    set g := glue a b c₁ c₂
    let y : Idx p → ℤ := fun x ↦ g x.1 - if x.2 = i₀ then (p : ℤ) * g x.1 else 0
    have hy : y ∈ lat p a b := by
      refine ⟨fun k ↦ ?_, c₁, c₂, fun k i ↦ ?_⟩
      · simp [y, Finset.sum_sub_distrib]
      · show (p : ℤ) ∣ (g k - _) - g k
        split_ifs
        · exact ⟨-g k, by ring⟩
        · exact ⟨0, by ring⟩
    obtain ⟨N, hN⟩ := hz y hy
    refine ⟨-N, ?_⟩
    have hpair : ∑ x, z x * (y x : ℚ) = -(p : ℚ) * ∑ k, (g k : ℚ) * t k := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [y, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ← Finset.sum_mul, hz_sum k, zero_mul, ht k]
      ring
    have : ((∑ k, g k * t k : ℤ) : ℚ) = ((p * -N : ℤ) : ℚ) := by
      push_cast
      exact mul_left_cancel₀ (neg_ne_zero.mpr hp0) (by linear_combination hpair.symm.trans hN)
    exact_mod_cast this
  obtain ⟨N₁, hN₁⟩ := h3 1 0
  obtain ⟨N₂, hN₂⟩ := h3 0 1
  obtain ⟨K, hK⟩ := hab
  simp only [glue, v1, v2, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hN₁ hN₂
  -- Step 4: assemble the lattice vector.
  refine ⟨fun x ↦ t x.1 + p * n x.1 x.2, ⟨fun k ↦ ?_, t 0, t 1, fun k i ↦ ?_⟩, fun x ↦ ?_⟩
  · have h := hz_sum k
    simp only [hz_eq] at h
    exact_mod_cast h
  · simp only
    have hk : (p : ℤ) ∣ t k - glue a b (t 0) (t 1) k := by
      fin_cases k
      · exact ⟨0, by simp [glue, v1, v2]⟩
      · exact ⟨0, by simp [glue, v1, v2]⟩
      · exact ⟨K * t 2 - a * N₁ - b * N₂, by
          simp only [glue, v1, v2]; simp
          linear_combination t 2 * hK - a * hN₁ - b * hN₂⟩
      · exact ⟨K * t 3 - b * N₁ + a * N₂, by
          simp only [glue, v1, v2]; simp
          linear_combination t 3 * hK - b * hN₁ + a * hN₂⟩
    have := dvd_add hk (dvd_mul_right (p : ℤ) (n k i))
    convert this using 1; ring
  · simp [hz_eq]

/-! ### The cyclic shift -/

variable [NeZero p]

open Fin.NatCast

/-- Cyclic shift `y ↦ (k, i) ↦ y (k, i + 1)` on each block. -/
def shift (R : Type*) [CommRing R] : (Idx p → R) →ₗ[R] (Idx p → R) :=
  LinearMap.funLeft R R (fun x : Idx p ↦ (x.1, x.2 + 1))

theorem shift_apply {R : Type*} [CommRing R] (y : Idx p → R) (x : Idx p) :
    shift R y x = y (x.1, x.2 + 1) := rfl

theorem shift_pow_apply {R : Type*} [CommRing R] (j : ℕ) (y : Idx p → R) (x : Idx p) :
    (shift R ^ j) y x = y (x.1, x.2 + (j : Fin p)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply, ih]
    congr 2; push_cast; abel

theorem shift_pow_p {R : Type*} [CommRing R] : shift (p := p) R ^ p = 1 := by
  refine LinearMap.ext fun y ↦ funext fun x ↦ ?_
  rw [shift_pow_apply, Fin.natCast_self, add_zero]; rfl

private theorem sum_shift {M : Type*} [AddCommMonoid M] (f : Fin p → M) :
    ∑ i, f (i + 1) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl

theorem shift_block_sum {R : Type*} [CommRing R] (y : Idx p → R) (k : Fin 4) :
    ∑ i, shift R y (k, i) = ∑ i, y (k, i) :=
  sum_shift (fun i ↦ y (k, i))

theorem shift_mem {y : Idx p → ℤ} (hy : y ∈ lat p a b) : shift ℤ y ∈ lat p a b := by
  obtain ⟨hs, c₁, c₂, hc⟩ := hy
  exact ⟨fun k ↦ (shift_block_sum y k).trans (hs k), c₁, c₂, fun k i ↦ hc k (i + 1)⟩

theorem dot_shift (y y' : Idx p → ℤ) : dot p (shift ℤ y) (shift ℤ y') = dot p y y' := by
  simp only [dot, Fintype.sum_prod_type, shift_apply]
  exact Finset.sum_congr rfl fun k _ ↦ sum_shift (fun i ↦ y (k, i) * y' (k, i))

/-- The shift has no nonzero fixed sum-zero rational vector. -/
theorem shift_fpf (z : Idx p → ℚ) (hz_sum : ∀ k, ∑ i, z (k, i) = 0) (hz : shift ℚ z = z) :
    z = 0 := by
  have hconst : ∀ k (j : ℕ), z (k, (j : Fin p)) = z (k, 0) := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      have := congrFun hz (k, (j : Fin p))
      rw [shift_apply] at this
      push_cast; rw [this, ih]
  funext ⟨k, i⟩
  have hi : z (k, i) = z (k, 0) := by simpa using hconst k i.val
  have h := hz_sum k
  rw [Finset.sum_congr rfl fun i _ ↦ (by simpa using hconst k i.val : z (k, i) = z (k, 0)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [hi, Pi.zero_apply]
  exact (mul_eq_zero.mp h).resolve_left hp0

end Lib.HilbertModularForms.Silliman.ThetaGeneric.DeltaP
