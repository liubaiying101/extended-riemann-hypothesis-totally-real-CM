module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Voronoi Cell Generation and Unique Minimum for Positive-Definite Lattices

Abstract lattice geometry (independent of theta series) for a symmetric positive-definite bilinear
form `B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ` on a `ℚ`-vector space `V` and nested `ℤ`-submodules `Λ ≤ Λ'`:

* `voronoiSet Λ Λ' B N`: elements `c ∈ Λ'` satisfying `2 * B c x < N * B x x` for all
  `x ∈ Λ \ {0}`.
* `span_voronoiSet` (P5c-1): assuming `2 < N` (in particular `3 ≤ N`) and discreteness
  `∃ D : ℚ, 0 < D ∧ ∀ w ∈ Λ', ∃ k : ℤ, D * B w w = k`, the Voronoi set generates `Λ'` over `ℤ`:
  `Submodule.span ℤ (voronoiSet Λ Λ' B N) = Λ'`. Specialised forms
  `span_voronoiSet_of_natDenom` (`B w w = k / D`) and `span_voronoiSet_of_int` (`B w w ∈ ℤ`)
  are also provided.
* `unique_min_of_mem_voronoiSet` (P5c-2): for `c ∈ voronoiSet Λ Λ' B N`, `c / N` (i.e. `N⁻¹ • c`)
  is the strict unique minimum of `v ↦ B v v` on the coset `N⁻¹ • c + Λ`, and equivalently
  `c` is the strict unique minimum on `c + N • Λ` (`unique_min_scaled_of_mem_voronoiSet`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section Voronoi

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The scaled open Voronoi cell of `Λ` inside `Λ'` for a bilinear form `B` and scale `N`:
`{c ∈ Λ' | ∀ x ∈ Λ, x ≠ 0 → 2 * B c x < N * B x x}`. -/
def voronoiSet (Λ Λ' : Submodule ℤ V) (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (N : ℚ) : Set V :=
  {c | c ∈ Λ' ∧ ∀ x ∈ Λ, x ≠ 0 → 2 * B c x < N * B x x}

theorem mem_voronoiSet_iff {Λ Λ' : Submodule ℤ V} {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {N : ℚ} {c : V} :
    c ∈ voronoiSet Λ Λ' B N ↔ c ∈ Λ' ∧ ∀ x ∈ Λ, x ≠ 0 → 2 * B c x < N * B x x :=
  Iff.rfl

theorem zero_mem_voronoiSet {Λ Λ' : Submodule ℤ V} {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (hB_pos : ∀ x, x ≠ 0 → 0 < B x x) {N : ℚ} (hN : 0 < N) :
    0 ∈ voronoiSet Λ Λ' B N := by
  refine ⟨Λ'.zero_mem, fun x _ hx0 ↦ ?_⟩
  rw [map_zero, LinearMap.zero_apply, mul_zero]
  exact mul_pos hN (hB_pos x hx0)

/-- **P5c-1 (Voronoi generation, general discreteness).** If `B` is symmetric positive definite,
`Λ ≤ Λ'`, `2 < N` (in particular `3 ≤ N`), and `B w w` lies in `D⁻¹ · ℤ` for some `D > 0` on `Λ'`,
then `voronoiSet Λ Λ' B N` spans `Λ'` over `ℤ`. -/
theorem span_voronoiSet {Λ Λ' : Submodule ℤ V} (hΛ : Λ ≤ Λ') {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (hB_symm : ∀ x y, B x y = B y x) (hB_pos : ∀ x, x ≠ 0 → 0 < B x x)
    (hdisc : ∃ D : ℚ, 0 < D ∧ ∀ w ∈ Λ', ∃ k : ℤ, D * B w w = k)
    {N : ℚ} (hN : 2 < N) :
    Submodule.span ℤ (voronoiSet Λ Λ' B N) = Λ' := by
  have hB_nonneg : ∀ x : V, 0 ≤ B x x := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hB_pos x hx).le
  refine le_antisymm (Submodule.span_le.mpr fun c hc ↦ hc.1) ?_
  obtain ⟨D, hD, hD_int⟩ := hdisc
  have hnat_of_mem : ∀ w ∈ Λ', ∃ n : ℕ, D * B w w = n := fun w hw ↦ by
    obtain ⟨k, hk⟩ := hD_int w hw
    have hk_nonneg : 0 ≤ k := by
      have : (0 : ℚ) ≤ k := hk ▸ mul_nonneg hD.le (hB_nonneg w)
      exact_mod_cast this
    refine ⟨k.toNat, ?_⟩
    rw [hk]
    exact_mod_cast (Int.toNat_of_nonneg hk_nonneg).symm
  have hind : ∀ (n : ℕ) (w : V), w ∈ Λ' → D * B w w = n →
      w ∈ Submodule.span ℤ (voronoiSet Λ Λ' B N) := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hwΛ' hw_norm
      by_cases hwV : w ∈ voronoiSet Λ Λ' B N
      · exact Submodule.subset_span hwV
      · simp only [mem_voronoiSet_iff, hwΛ', true_and, not_forall, not_lt] at hwV
        obtain ⟨x, hxΛ, hx0, hx_ge⟩ := hwV
        have hBxx : 0 < B x x := hB_pos x hx0
        have hB_sub : B (w - x) (w - x) = B w w - 2 * B w x + B x x := by
          simp only [map_sub, LinearMap.sub_apply, hB_symm x w]
          ring
        have hB_x_lt : B x x < B w w := by
          nlinarith [hB_nonneg (w - x)]
        have hB_sub_lt : B (w - x) (w - x) < B w w := by
          nlinarith
        have hxΛ' : x ∈ Λ' := hΛ hxΛ
        have hsubΛ' : w - x ∈ Λ' := Λ'.sub_mem hwΛ' hxΛ'
        obtain ⟨mx, hmx_eq⟩ := hnat_of_mem x hxΛ'
        obtain ⟨ms, hms_eq⟩ := hnat_of_mem (w - x) hsubΛ'
        have hmx_lt : mx < n := by
          have hq : (mx : ℚ) < n := by
            rw [← hmx_eq, ← hw_norm]
            exact mul_lt_mul_of_pos_left hB_x_lt hD
          exact_mod_cast hq
        have hms_lt : ms < n := by
          have hq : (ms : ℚ) < n := by
            rw [← hms_eq, ← hw_norm]
            exact mul_lt_mul_of_pos_left hB_sub_lt hD
          exact_mod_cast hq
        have hx_span : x ∈ Submodule.span ℤ (voronoiSet Λ Λ' B N) :=
          ih mx hmx_lt x hxΛ' hmx_eq
        have hsub_span : w - x ∈ Submodule.span ℤ (voronoiSet Λ Λ' B N) :=
          ih ms hms_lt (w - x) hsubΛ' hms_eq
        simpa [sub_add_cancel] using add_mem hsub_span hx_span
  intro w hw
  obtain ⟨n, hn⟩ := hnat_of_mem w hw
  exact hind n w hw hn

/-- **P5c-1 (natural denominator form).** Discreteness hypothesis `B w w = k / D` with `D : ℕ`,
`0 < D`, `k : ℕ`, and `3 ≤ N`. -/
theorem span_voronoiSet_of_natDenom {Λ Λ' : Submodule ℤ V} (hΛ : Λ ≤ Λ')
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} (hB_symm : ∀ x y, B x y = B y x)
    (hB_pos : ∀ x, x ≠ 0 → 0 < B x x)
    (hdisc : ∃ D : ℕ, 0 < D ∧ ∀ w ∈ Λ', ∃ k : ℕ, B w w = (k : ℚ) / D)
    {N : ℚ} (hN : 3 ≤ N) :
    Submodule.span ℤ (voronoiSet Λ Λ' B N) = Λ' := by
  refine span_voronoiSet hΛ hB_symm hB_pos ?_ (by linarith)
  obtain ⟨D, hD, hDk⟩ := hdisc
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
  refine ⟨D, hDpos, fun w hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := hDk w hw
  refine ⟨(k : ℤ), ?_⟩
  rw [hk, mul_div_cancel₀ _ hDpos.ne', Int.cast_natCast]

/-- **P5c-1 (integral form).** Discreteness hypothesis `∀ w ∈ Λ', ∃ k : ℤ, B w w = k`. -/
theorem span_voronoiSet_of_int {Λ Λ' : Submodule ℤ V} (hΛ : Λ ≤ Λ')
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} (hB_symm : ∀ x y, B x y = B y x)
    (hB_pos : ∀ x, x ≠ 0 → 0 < B x x)
    (hint : ∀ w ∈ Λ', ∃ k : ℤ, B w w = k)
    {N : ℚ} (hN : 2 < N) :
    Submodule.span ℤ (voronoiSet Λ Λ' B N) = Λ' :=
  span_voronoiSet hΛ hB_symm hB_pos
    ⟨1, zero_lt_one, fun w hw ↦ by simpa using hint w hw⟩ hN

/-- **P5c-2 (strict unique minimum of `B` on `N⁻¹ • c + Λ`).** For any `c ∈ voronoiSet Λ Λ' B N`
and any nonzero `x ∈ Λ`, `B (N⁻¹ • c) (N⁻¹ • c) < B (N⁻¹ • c + x) (N⁻¹ • c + x)`.
(Positivity `0 < N` follows automatically from `c ∈ voronoiSet` and `x ∈ Λ \ {0}`.) -/
theorem unique_min_of_mem_voronoiSet {Λ Λ' : Submodule ℤ V} {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (hB_symm : ∀ x y, B x y = B y x) (hB_pos : ∀ x, x ≠ 0 → 0 < B x x)
    {N : ℚ} {c : V} (hc : c ∈ voronoiSet Λ Λ' B N) :
    ∀ x ∈ Λ, x ≠ 0 → B (N⁻¹ • c) (N⁻¹ • c) < B (N⁻¹ • c + x) (N⁻¹ • c + x) := by
  intro x hx hx0
  have h1 : 2 * B c x < N * B x x := hc.2 x hx hx0
  have h2 : 2 * B c (-x) < N * B (-x) (-x) := hc.2 (-x) (Λ.neg_mem hx) (neg_ne_zero.mpr hx0)
  have h2' : -(2 * B c x) < N * B x x := by
    simpa [map_neg, LinearMap.neg_apply, neg_mul] using h2
  have hBxx : 0 < B x x := hB_pos x hx0
  have hNpos : 0 < N := by nlinarith
  have hNinv : 0 < N⁻¹ := inv_pos.mpr hNpos
  have hexpand : B (N⁻¹ • c + x) (N⁻¹ • c + x) - B (N⁻¹ • c) (N⁻¹ • c) =
      N⁻¹ * (2 * B c x + N * B x x) := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB_symm x c]
    field_simp [hNpos.ne']
    ring
  have hpos : 0 < N⁻¹ * (2 * B c x + N * B x x) := mul_pos hNinv (by linarith)
  linarith

/-- Scaled form of **P5c-2**: for `c ∈ voronoiSet Λ Λ' B N` and nonzero `x ∈ Λ`,
`B c c < B (c + N • x) (c + N • x)`. -/
theorem unique_min_scaled_of_mem_voronoiSet {Λ Λ' : Submodule ℤ V} {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (hB_symm : ∀ x y, B x y = B y x) (hB_pos : ∀ x, x ≠ 0 → 0 < B x x)
    {N : ℚ} {c : V} (hc : c ∈ voronoiSet Λ Λ' B N) :
    ∀ x ∈ Λ, x ≠ 0 → B c c < B (c + N • x) (c + N • x) := by
  intro x hx hx0
  have h1 : 2 * B c x < N * B x x := hc.2 x hx hx0
  have h2 : 2 * B c (-x) < N * B (-x) (-x) := hc.2 (-x) (Λ.neg_mem hx) (neg_ne_zero.mpr hx0)
  have h2' : -(2 * B c x) < N * B x x := by
    simpa [map_neg, LinearMap.neg_apply, neg_mul] using h2
  have hBxx : 0 < B x x := hB_pos x hx0
  have hNpos : 0 < N := by nlinarith
  have hexpand : B (c + N • x) (c + N • x) - B c c = N * (2 * B c x + N * B x x) := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB_symm x c]
    ring
  have hpos : 0 < N * (2 * B c x + N * B x x) := mul_pos hNpos (by linarith)
  linarith

end Voronoi

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
