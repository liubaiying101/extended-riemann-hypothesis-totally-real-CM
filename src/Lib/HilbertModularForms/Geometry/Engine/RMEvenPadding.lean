module

public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct

/-!
# Even-Parity Totally Real Padding Tuples (`RMHasEvenPadding`)

Strengthens `RMHasPadding F r c` with the even-sum condition
`∃ u : 𝓞 F, c + ∑ l, a l - ((r - 3 : ℕ) : 𝓞 F) = 2 * u`, which automatically holds for every
totally real number field `F` (including when `2 ∣ d_F`) and directly supplies the `heven`
hypothesis of `RMShiftedRiemann.rmShiftedRiemann_evenPad`.
-/

@[expose] public section

noncomputable section

open Filter Fin Finset NumberField
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- An even-parity totally real padding of `c ∈ 𝓞 F` of degree `r`: a `ℤ`-spanning tuple
`a : Fin (r - 3) → 𝓞 F` with `c^2 + 3 + ∑ (a l)^2 = r` and `c + ∑ a l - (r - 3) ∈ 2 𝓞_F`. -/
def RMHasEvenPadding (F : Type) [Field F] [NumberField F] (r : ℕ) (c : 𝓞 F) : Prop :=
  ∃ a : Fin (r - 3) → 𝓞 F,
    Submodule.span ℤ (Set.range a) = ⊤ ∧
    c * c + 3 + ∑ l, a l * a l = r ∧
    ∃ u : 𝓞 F, c + ∑ l, a l - ((r - 3 : ℕ) : 𝓞 F) = (2 : 𝓞 F) * u

/-- Every even padding is in particular an `RMHasPadding`. -/
theorem RMHasEvenPadding.toRMHasPadding {F : Type} [Field F] [NumberField F] {r : ℕ} {c : 𝓞 F}
    (h : RMHasEvenPadding F r c) : RMHasPadding F r c :=
  let ⟨a, hspan, hsq, _⟩ := h
  ⟨a, hspan, hsq⟩

/-- For every totally real number field `F` (including `2 ∣ d_F`) and every `c : 𝓞 F`, all
sufficiently large `r : ℕ` admit an even-parity padding `RMHasEvenPadding F r c`. -/
theorem eventually_rmHasEvenPadding {F : Type} [Field F] [NumberField F] (c : 𝓞 F) :
    ∀ᶠ r : ℕ in Filter.atTop, RMHasEvenPadding F r c := by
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
    ?_, ?_, ?_⟩
  · refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd _ (Fin.castAdd _ (Fin.natAdd _ i)), by simp [v]⟩
  · change c * c + 3 + ∑ l : Fin (m + (1 + d + (d + zeros))), _ = _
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
  · have hpar : ∀ i : Fin d, ∃ q : ℤ, n i - n i * n i = 2 * q := fun i ↦ by
      rcases Int.even_or_odd (n i) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q - 2 * q * q, by rw [hq]; ring⟩
      · exact ⟨-2 * q * q - q, by rw [hq]; ring⟩
    choose q hq using hpar
    refine ⟨c + ∑ i : Fin d, b i - (d : 𝓞 F) - 1 + ∑ i : Fin d, (q i : 𝓞 F), ?_⟩
    change c + ∑ l : Fin (m + (1 + d + (d + zeros))), _ -
        ((m + (1 + d + (d + zeros)) : ℕ) : 𝓞 F) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.one_apply, Fin.sum_const, nsmul_eq_mul,
      mul_one, Fin.sum_univ_add, Pi.zero_apply, sum_const_zero, add_zero, v, Fin.sum_univ_one,
      Matrix.cons_val_zero, sum_add_distrib, zeros, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
    have hsq : (∑ i : Fin d, (((n i * n i).natAbs : ℕ) : 𝓞 F)) =
        ∑ i : Fin d, (n i : 𝓞 F) * (n i : 𝓞 F) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg (n i)), Int.cast_mul]
    have hdiff : ∑ i : Fin d, (n i : 𝓞 F) - ∑ i : Fin d, (n i : 𝓞 F) * (n i : 𝓞 F) =
        2 * ∑ i : Fin d, (q i : 𝓞 F) := by
      rw [← sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact_mod_cast hq i
    rw [hsq]
    linear_combination hdiff

/-- Existence of an odd, coprime-to-`2p` degree `r ≥ 3` admitting `RMHasEvenPadding F r c`. -/
theorem exists_rmHasEvenPadding_coprime {F : Type} [Field F] [NumberField F]
    {p : ℕ} (hp : p ≠ 0) (c : 𝓞 F) :
    ∃ r : ℕ, 3 ≤ r ∧ Nat.Coprime r (2 * p) ∧ RMHasEvenPadding F r c := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_rmHasEvenPadding c)
  have hmul : N + 3 ≤ (N + 3) * (2 * p) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨(N + 3) * (2 * p) + 1, by omega, ?_, hN _ (by omega)⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 := Nat.gcd_dvd_left ((N + 3) * (2 * p) + 1) (2 * p)
  have h2 := Nat.gcd_dvd_right ((N + 3) * (2 * p) + 1) (2 * p)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2 (N + 3))).mp h1)

/-- The canonical padding tuples `rmPaddingTuple a (-c)` and `rmPaddingTuple 1 0` satisfy the
even-parity sum hypothesis `∃ u, ∑ (p l).1 - ∑ (q l).1 = 2 * u` of `rmShiftedRiemann_evenPad`. -/
theorem rmPaddingTuple_sum_sub_even {F : Type} [Field F] [NumberField F] {r : ℕ}
    {a : Fin (r - 3) → 𝓞 F} {c : 𝓞 F}
    (heven : ∃ u : 𝓞 F, c + ∑ l, a l - ((r - 3 : ℕ) : 𝓞 F) = (2 : 𝓞 F) * u) :
    ∃ u : 𝓞 F,
      ∑ l, (rmPaddingTuple a (-c) l).1 -
        ∑ l, (rmPaddingTuple (r := r) (1 : Fin (r - 3) → 𝓞 F) 0 l).1 = (2 : 𝓞 F) * u := by
  obtain ⟨u, hu⟩ := heven
  refine ⟨u - c, ?_⟩
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, rmPaddingTuple, Sum.elim_inl, Sum.elim_inr,
    Bool.cond_true, Bool.cond_false, Pi.one_apply, Fin.sum_const, nsmul_eq_mul, mul_one]
  linear_combination hu

end Lib.HilbertModularForms.Geometry.Engine
