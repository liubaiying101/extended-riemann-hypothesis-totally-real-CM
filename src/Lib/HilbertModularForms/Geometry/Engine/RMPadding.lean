module

public import Mathlib.NumberTheory.NumberField.Basic

/-!
# CM-Free Totally Real Padding Tuples (`RMHasPadding`) and `𝓞_F`-Riemann Tuples

Adapts `Lib.Shimura.IntegralModel.PELDataExistence.eventually_hasPadding` to an arbitrary totally
real number field `F` (with trivial involution `star = id`, zero `CMBase`, zero `IsCMField`).
Provides odd, prime-to-`2p` padding degrees `r` with `ℤ`-spanning `a : Fin (r - 3) → 𝓞 F`
satisfying `c^2 + 3 + ∑ (a l)^2 = r`, feeding the CM-free extension of both addition and the full
`𝓞_F`-action on the universal RM abelian scheme `A → U_ab`.
-/

@[expose] public section

noncomputable section

open Filter Fin Finset NumberField
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- A totally real padding of `c ∈ 𝓞 F` of degree `r`: a tuple `a : Fin (r - 3) → 𝓞 F` spanning
`𝓞 F` over `ℤ` and satisfying `c * c + 3 + ∑ l, a l * a l = r` in `𝓞 F`. -/
def RMHasPadding (F : Type) [Field F] [NumberField F] (r : ℕ) (c : 𝓞 F) : Prop :=
  ∃ a : Fin (r - 3) → 𝓞 F,
    Submodule.span ℤ (Set.range a) = ⊤ ∧ c * c + 3 + ∑ l, a l * a l = r

/-- An `𝓞_F`-Riemann tuple of degree `r`: pairs `(a_l, b_l) ∈ 𝓞 F × 𝓞 F` satisfying
`∑ a_l^2 = r` and `∑ a_l * b_l = 0` (totally real `star = id` analogue of `IsRiemannTuple`). -/
def IsRMRiemannTuple {F K : Type} [Field F] [NumberField F] [Fintype K]
    (r : ℕ) (p : K → 𝓞 F × 𝓞 F) : Prop :=
  (∑ l : K, (p l).1 * (p l).1 = (r : 𝓞 F)) ∧ (∑ l : K, (p l).1 * (p l).2 = 0)

/-- The canonical totally real padding tuple `Bool ⊕ (Bool ⊕ Fin (r - 3)) → 𝓞 F × 𝓞 F` with
entries `(1, 0), (1, 0), (d, 1), (1, -d), (a l, 0)`. -/
def rmPaddingTuple {F : Type} [Field F] [NumberField F] {r : ℕ}
    (a : Fin (r - 3) → 𝓞 F) (d : 𝓞 F) :
    Bool ⊕ (Bool ⊕ Fin (r - 3)) → 𝓞 F × 𝓞 F :=
  Sum.elim (fun _ ↦ (1, 0)) (Sum.elim (fun b ↦ cond b (1, -d) (d, 1)) (fun l ↦ (a l, 0)))

/-- Doubled coefficient family `(0, (k l).2)` on `.inl` and `p l` on `.inr`. -/
def rmDoubledCoeffs {F K : Type} [Field F] [NumberField F]
    (p k : K → 𝓞 F × 𝓞 F) : K ⊕ K → 𝓞 F × 𝓞 F :=
  Sum.elim (fun l ↦ (0, (k l).2)) p

theorem rmPaddingTuple_inl {F : Type} [Field F] [NumberField F] {r : ℕ}
    (a : Fin (r - 3) → 𝓞 F) (d : 𝓞 F) (l : Bool) :
    rmPaddingTuple a d (Sum.inl l) = (1, 0) :=
  rfl

theorem isRMRiemannTuple_rmPaddingTuple {F : Type} [Field F] [NumberField F] {r : ℕ}
    {a : Fin (r - 3) → 𝓞 F} {d : 𝓞 F} (ha : d * d + 3 + ∑ l, a l * a l = (r : 𝓞 F)) :
    IsRMRiemannTuple r (rmPaddingTuple a d) := by
  constructor
  · simp only [Fintype.sum_sum_type, Fintype.sum_bool, rmPaddingTuple, Sum.elim_inl, Sum.elim_inr,
      Bool.cond_true, Bool.cond_false]
    linear_combination ha
  · simp only [Fintype.sum_sum_type, Fintype.sum_bool, rmPaddingTuple, Sum.elim_inl, Sum.elim_inr,
      Bool.cond_true, Bool.cond_false, mul_zero, sum_const_zero, add_zero]
    ring

theorem isRMRiemannTuple_rmPaddingTuple_one_zero {F : Type} [Field F] [NumberField F]
    {r : ℕ} (hr : 3 ≤ r) :
    IsRMRiemannTuple r (rmPaddingTuple (r := r) (1 : Fin (r - 3) → 𝓞 F) 0) := by
  refine isRMRiemannTuple_rmPaddingTuple ?_
  simp only [Pi.one_apply, mul_one, Fin.sum_const, nsmul_eq_mul, zero_mul, zero_add]
  norm_cast
  omega

theorem eventually_rmHasPadding {F : Type} [Field F] [NumberField F] (c : 𝓞 F) :
    ∀ᶠ r : ℕ in Filter.atTop, RMHasPadding F r c := by
  let b : Module.Basis (Fin (Module.finrank ℤ (𝓞 F))) ℤ (𝓞 F) := Module.finBasis ℤ (𝓞 F)
  let d : ℕ := Module.finrank ℤ (𝓞 F)
  let v : Fin (1 + d) → 𝓞 F := Fin.append ![c] b
  obtain ⟨n, hn⟩ : ∃ a : Fin d → ℤ,
      b.equivFun.symm a = ∑ l : Fin (1 + d), (1 - v l * v l) :=
    b.equivFun.symm.surjective _
  let zeros : ℕ := (∑ i : Fin d, (n i * n i).natAbs) + 1
  rw [← Filter.map_add_atTop_eq_nat (1 + d + (d + zeros) + 3), Filter.eventually_map]
  filter_upwards with m
  refine ⟨Fin.append (m := m) 1 (Fin.append v (Fin.append (n := zeros) (fun i ↦ b i + n i) 0)),
    ?_, ?_⟩
  · refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd _ (Fin.castAdd _ (Fin.natAdd _ i)), by simp [v]⟩
  change c * c + 3 + ∑ l : Fin (m + (1 + d + (d + zeros))), _ = _
  rw [Fin.sum_univ_add]
  simp only [Module.Basis.equivFun_symm_apply, zsmul_eq_mul, Fin.sum_univ_add, Fin.sum_univ_one,
    Fin.append_left, Fin.append_right, v, Matrix.cons_val_zero, sum_sub_distrib, Fin.sum_const,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hn
  simp only [Fin.append_left, Fin.append_right, Pi.one_apply, mul_one, Fin.sum_const,
    nsmul_eq_mul, Fin.sum_univ_add, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, v,
    Fin.sum_univ_one, Matrix.cons_val_zero, mul_add, add_mul, sum_add_distrib, zeros,
    Nat.cast_add, Nat.cast_sum, Nat.cast_one]
  have hsq : (∑ i : Fin d, (((n i * n i).natAbs : ℕ) : 𝓞 F)) =
      ∑ i : Fin d, (n i : 𝓞 F) * (n i : 𝓞 F) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg (n i)), Int.cast_mul]
  have hcross : ∑ i : Fin d, b i * (n i : 𝓞 F) = ∑ i : Fin d, (n i : 𝓞 F) * b i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsq, hcross, hn]
  ring

theorem exists_rmHasPadding_coprime {F : Type} [Field F] [NumberField F]
    {p : ℕ} (hp : p ≠ 0) (c : 𝓞 F) :
    ∃ r : ℕ, 3 ≤ r ∧ Nat.Coprime r (2 * p) ∧ RMHasPadding F r c := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_rmHasPadding c)
  have hmul : N + 3 ≤ (N + 3) * (2 * p) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨(N + 3) * (2 * p) + 1, by omega, ?_, hN _ (by omega)⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 := Nat.gcd_dvd_left ((N + 3) * (2 * p) + 1) (2 * p)
  have h2 := Nat.gcd_dvd_right ((N + 3) * (2 * p) + 1) (2 * p)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2 (N + 3))).mp h1)

end Lib.HilbertModularForms.Geometry.Engine
