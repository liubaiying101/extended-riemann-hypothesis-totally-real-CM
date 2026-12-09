module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.DiagonalSum
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Uniform Two-Piece Laurent Splitting

For a complete ultrametric normed commutative ring `A` and `f : A`, let `L(f) = A⟨f⟩`,
`G(f) = A⟨f⁻¹⟩`, and `O(f) = A⟨f, f⁻¹⟩` carry their canonical quotient Gauss norms.

* `exists_uniform_laurent_split_eps`: every `w : O(f)` splits as
  `geToOverlap f v - leToOverlap f u = w` with `‖u‖ ≤ ‖w‖ + ε` and `‖v‖ ≤ ‖w‖ + ε`, with
  constant `1` (plus `ε`) completely independent of `A` and `f`.
* `exists_uniform_laurent_split`: when `A` is affinoid over `K`, every `w : O(f)` splits with
  uniform constant `C = 2` (`‖u‖ ≤ 2 * ‖w‖` and `‖v‖ ≤ 2 * ‖w‖`), independent of `A` and `f`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open Filter Topology TauCeti TauCeti.LaurentCover
open _root_.MvPowerSeries TauCeti.MvPowerSeries

local notation "L(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → _)
local notation "G(" f ")" => LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ f)
local notation "O(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)

private noncomputable abbrev diagStep : Fin 2 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1

private theorem index_cases (ν : Fin 2 →₀ ℕ) :
    (∃ μ, ν = μ + diagStep) ∨ (∃ s : Fin 1 →₀ ℕ, ν = Finsupp.embDomain Fin.castSuccEmb s) ∨
      ∃ s : Fin 1 →₀ ℕ, ν = Finsupp.embDomain (Fin.succEmb 1) s + Finsupp.single 1 1 := by
  simp only [Finsupp.ext_iff, Fin.forall_fin_two]
  rcases ν 1 with _ | k
  · exact .inr (.inl ⟨Finsupp.single 0 (ν 0), by simp⟩)
  rcases ν 0 with _ | m
  · exact .inr (.inr ⟨Finsupp.single 0 k, by simp⟩)
  · exact .inl ⟨Finsupp.single 0 m + Finsupp.single 1 k, by simp⟩

private theorem coeff_add_single_X_one_mul {A : Type*} [CommRing A]
    (q : MvPowerSeries (Fin 2) A) (μ : Fin 2 →₀ ℕ) :
    coeff (μ + Finsupp.single 1 1) (X 1 * q) = coeff μ q := by
  rw [add_comm, X_def, coeff_add_monomial_mul, one_mul]

private theorem coeff_add_diagStep_one_sub_mul {A : Type*} [CommRing A]
    (w : MvPowerSeries (Fin 2) A) (μ : Fin 2 →₀ ℕ) :
    coeff (μ + diagStep) ((1 - X 0 * X 1) * w) = coeff (μ + diagStep) w - coeff μ w := by
  have hle : diagStep ≤ μ + diagStep := le_add_self
  simp [sub_mul, X_def, monomial_mul_monomial, coeff_monomial_mul, hle]

private theorem coeff_one_sub_mul_of_eq_zero {A : Type*} [CommRing A]
    (w : MvPowerSeries (Fin 2) A) {ν : Fin 2 →₀ ℕ} (hν : ν 0 = 0 ∨ ν 1 = 0) :
    coeff ν ((1 - X 0 * X 1) * w) = coeff ν w := by
  have hnot : ¬ diagStep ≤ ν := by
    rcases hν with hν | hν <;> simp [Finsupp.le_def, Fin.forall_fin_two, hν]
  simp [sub_mul, X_def, monomial_mul_monomial, coeff_monomial_mul, hnot]

private theorem eq_rename_add_X_mul_rename_add_one_sub_mul_of_coeff {A : Type*} [CommRing A]
    {u w : MvPowerSeries (Fin 2) A} {a b : MvPowerSeries (Fin 1) A} {S : (Fin 2 →₀ ℕ) → A}
    (hS : ∀ ν, S ν = coeff ν u + S (ν + diagStep))
    (ha : ∀ s, coeff s a = S (Finsupp.embDomain Fin.castSuccEmb s))
    (hb : ∀ s, coeff s b = S (Finsupp.embDomain (Fin.succEmb 1) s + Finsupp.single 1 1))
    (hw : ∀ ν, coeff ν w = -S (ν + diagStep)) :
    u = rename Fin.castSuccEmb a + X 1 * rename (Fin.succEmb 1) b + (1 - X 0 * X 1) * w := by
  ext ν
  rw [map_add, map_add]
  rcases index_cases ν with ⟨μ, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hX : coeff (μ + diagStep) (X 1 * rename (Fin.succEmb 1) b) = 0 := by
      rw [X_def, coeff_monomial_mul, one_mul, ite_eq_right_iff]
      exact fun _ ↦ coeff_rename_eq_zero_of_apply_ne_zero (j := 0) _ b (by simp) (by simp)
    rw [coeff_rename_eq_zero_of_apply_ne_zero (j := 1) _ _ (by simp) (by simp), hX,
      coeff_add_diagStep_one_sub_mul, hw, hw]
    linear_combination -hS (μ + diagStep)
  · have hX : coeff (Finsupp.embDomain Fin.castSuccEmb s) (X 1 * rename (Fin.succEmb 1) b) = 0 :=
      X_dvd_iff.mp (dvd_mul_right _ _) _ (by simp [Finsupp.embDomain_of_notMem_range])
    rw [coeff_embDomain_rename, hX,
      coeff_one_sub_mul_of_eq_zero _ (.inr (by simp [Finsupp.embDomain_of_notMem_range])), ha, hw]
    linear_combination -hS (Finsupp.embDomain Fin.castSuccEmb s)
  · rw [coeff_rename_eq_zero_of_apply_ne_zero (j := 1) _ _ (by simp) (by simp),
      coeff_add_single_X_one_mul, coeff_embDomain_rename,
      coeff_one_sub_mul_of_eq_zero _ (.inl (by simp [Finsupp.embDomain_of_notMem_range])), hb, hw]
    linear_combination -hS (Finsupp.embDomain (Fin.succEmb 1) s + Finsupp.single 1 1)

private theorem isRestricted_one_iff_tendsto_coeff {A : Type*} [NormedCommRing A]
    {k : ℕ} {f : MvPowerSeries (Fin k) A} :
    IsRestricted (fun _ : Fin k ↦ (1 : ℝ)) f ↔ Tendsto (fun t ↦ coeff t f) cofinite (𝓝 0) := by
  simp [IsRestricted, tendsto_zero_iff_norm_tendsto_zero]

/-- **Uniform-constant (`1 + ε`) two-piece Laurent splitting**: for any complete ultrametric
normed commutative ring `A`, any `f : A`, any `w : O(f)`, and any `ε > 0`, there exist `u : L(f)`
and `v : G(f)` with `geToOverlap f v - leToOverlap f u = w`, `‖u‖ ≤ ‖w‖ + ε`, and
`‖v‖ ≤ ‖w‖ + ε`. -/
theorem exists_uniform_laurent_split_eps {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] (f : A) (w : O(f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : L(f)) (v : G(f)),
      geToOverlap f v - leToOverlap f u = w ∧ ‖u‖ ≤ ‖w‖ + ε ∧ ‖v‖ ≤ ‖w‖ + ε := by
  let I := laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)
  obtain ⟨F, hFw, hFn⟩ := Submodule.Quotient.norm_mk_lt w hε
  have hFu : Tendsto (fun ν ↦ coeff ν (F : MvPowerSeries (Fin 2) A)) cofinite (𝓝 0) :=
    isRestricted_one_iff_tendsto_coeff.mp F.property
  let S : (Fin 2 →₀ ℕ) → A := fun ν ↦
    ∑' n : ℕ, coeff (ν + n • diagStep) (F : MvPowerSeries (Fin 2) A)
  have hS_norm (ν : Fin 2 →₀ ℕ) : ‖S ν‖ ≤ ‖F‖ :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg F) fun n ↦
      norm_coeff_le_norm F (ν + n • diagStep)
  have hS_tendsto : Tendsto S cofinite (𝓝 0) :=
    (F : MvPowerSeries (Fin 2) A).tendsto_tsum_coeff_add_nsmul hFu diagStep
  let a₀ : MvPowerSeries (Fin 1) A := fun s ↦ S (Finsupp.embDomain Fin.castSuccEmb s)
  let b₀ : MvPowerSeries (Fin 1) A := fun s ↦ S (Finsupp.embDomain (Fin.succEmb 1) s + Finsupp.single 1 1)
  let w₀ : MvPowerSeries (Fin 2) A := fun ν ↦ -S (ν + diagStep)
  have ha_res : IsRestricted (fun _ : Fin 1 ↦ (1 : ℝ)) a₀ :=
    isRestricted_one_iff_tendsto_coeff.mpr
      (hS_tendsto.comp (Finsupp.embDomain_injective _).tendsto_cofinite)
  have hb_res : IsRestricted (fun _ : Fin 1 ↦ (1 : ℝ)) b₀ :=
    isRestricted_one_iff_tendsto_coeff.mpr
      (hS_tendsto.comp ((add_left_injective _).comp (Finsupp.embDomain_injective _)).tendsto_cofinite)
  have hw_res : IsRestricted (fun _ : Fin 2 ↦ (1 : ℝ)) w₀ :=
    isRestricted_one_iff_tendsto_coeff.mpr <| by
      change Tendsto (fun t ↦ -S (t + diagStep)) cofinite (𝓝 0)
      simpa only [Function.comp_def, neg_zero] using
        (hS_tendsto.comp (add_left_injective diagStep).tendsto_cofinite).neg
  let a : IsRestricted.subring (R := A) (fun _ : Fin 1 ↦ 1) := ⟨a₀, ha_res⟩
  let b : IsRestricted.subring (R := A) (fun _ : Fin 1 ↦ 1) :=
    ⟨X 0 * b₀, (isRestricted_X _ 0).mul hb_res⟩
  let w' : IsRestricted.subring (R := A) (fun _ : Fin 2 ↦ 1) := ⟨w₀, hw_res⟩
  have ha_norm : ‖a‖ ≤ ‖F‖ := norm_le_iff.mpr fun s ↦ by
    have hcoeff : ‖coeff s (a : MvPowerSeries (Fin 1) A)‖ ≤ ‖F‖ :=
      hS_norm (Finsupp.embDomain Fin.castSuccEmb s)
    simpa using hcoeff
  have hb_norm : ‖b‖ ≤ ‖F‖ := norm_le_iff.mpr fun s ↦ by
    have hcoeff : ‖coeff s (b : MvPowerSeries (Fin 1) A)‖ ≤ ‖F‖ := by
      change ‖coeff s (X 0 * b₀)‖ ≤ ‖F‖
      rw [X_def, coeff_monomial_mul]
      split_ifs with hs
      · rw [one_mul]
        exact hS_norm (Finsupp.embDomain (Fin.succEmb 1) (s - Finsupp.single 0 1) +
          Finsupp.single 1 1)
      · simp [norm_nonneg]
    simpa using hcoeff
  have hF_eq : (F : MvPowerSeries (Fin 2) A) =
      rename Fin.castSuccEmb a₀ + rename (Fin.succEmb 1) (X 0 * b₀) +
        (1 - X 0 * X 1) * w₀ := by
    have h := eq_rename_add_X_mul_rename_add_one_sub_mul_of_coeff (a := a₀) (b := b₀) (w := w₀)
      ((F : MvPowerSeries (Fin 2) A).tsum_coeff_add_nsmul_eq hFu (by simp) (d := diagStep))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hX1 : X (1 : Fin 2) * rename (Fin.succEmb 1) b₀ = rename (Fin.succEmb 1) (X 0 * b₀) := by
      simp [map_mul, rename_X]
    rwa [hX1] at h
  have hker : Ideal.Quotient.mk I (1 - ⟨X 0, isRestricted_X _ 0⟩ * ⟨X 1, isRestricted_X _ 1⟩) = 0 := by
    rw [map_sub, map_one, map_mul,
      show (⟨X (0 : Fin 2), isRestricted_X _ 0⟩ : IsRestricted.subring (R := A) (fun _ : Fin 2 ↦ 1)) =
        ⟨X (Fin.castAdd 1 (0 : Fin 1)), isRestricted_X _ _⟩ from rfl,
      show (⟨X (1 : Fin 2), isRestricted_X _ 1⟩ : IsRestricted.subring (R := A) (fun _ : Fin 2 ↦ 1)) =
        ⟨X (Fin.natAdd 1 (0 : Fin 1)), isRestricted_X _ _⟩ from rfl,
      LaurentFraction.mk_X_castAdd 0, LaurentFraction.mk_X_natAdd 0,
      LaurentFraction.algebraMap_mul_inverse_algebraMap 0, sub_self]
  let u₀ : L(f) := Ideal.Quotient.mk _ a
  let v : G(f) := Ideal.Quotient.mk _ b
  refine ⟨-u₀, v, ?_, ?_, ?_⟩
  · have hFw' : Ideal.Quotient.mk I F = w := hFw
    have hsub : F = ⟨rename Fin.castSuccEmb (a : MvPowerSeries (Fin 1) A),
          a.property.rename_of_injective (c := fun _ ↦ 1) Fin.castSuccEmb⟩ +
        ⟨rename (Fin.succEmb 1) (b : MvPowerSeries (Fin 1) A),
          b.property.rename_of_injective (c := fun _ ↦ 1) (Fin.succEmb 1)⟩ +
        (1 - ⟨X 0, isRestricted_X _ 0⟩ * ⟨X 1, isRestricted_X _ 1⟩) * w' :=
      Subtype.ext hF_eq
    have hF_mk := congrArg (Ideal.Quotient.mk I) hsub
    have hmul : Ideal.Quotient.mk I
        ((1 - ⟨X 0, isRestricted_X _ 0⟩ * ⟨X 1, isRestricted_X _ 1⟩) * w') = 0 := by
      rw [map_mul, hker, zero_mul]
    rw [hFw', map_add, map_add, hmul, add_zero] at hF_mk
    rw [map_neg, sub_neg_eq_add, leToOverlap_mk, geToOverlap_mk, hF_mk, add_comm]
  · rw [norm_neg]
    exact (Submodule.Quotient.norm_mk_le _ a).trans (ha_norm.trans hFn.le)
  · exact (Submodule.Quotient.norm_mk_le _ b).trans (hb_norm.trans hFn.le)

/-- **Uniform-constant (`C = 2`) two-piece Laurent splitting**: for any affinoid `K`-algebra `A`,
any `f : A`, and any `w : O(f)`, there exist `u : L(f)` and `v : G(f)` with
`geToOverlap f v - leToOverlap f u = w`, `‖u‖ ≤ 2 * ‖w‖`, and `‖v‖ ≤ 2 * ‖w‖`. -/
theorem exists_uniform_laurent_split {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] (hA : IsAffinoidAlgebra K A) (f : A) (w : O(f)) :
    ∃ (u : L(f)) (v : G(f)),
      geToOverlap f v - leToOverlap f u = w ∧ ‖u‖ ≤ 2 * ‖w‖ ∧ ‖v‖ ≤ 2 * ‖w‖ := by
  have := hA.isRestricted_subring.isClosed_ideal
    (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, 0, by simp, by simp, by simp⟩
  · obtain ⟨u, v, huv, hu, hv⟩ := exists_uniform_laurent_split_eps f w (norm_pos_iff.mpr hw)
    exact ⟨u, v, huv, hu.trans_eq (two_mul ‖w‖).symm, hv.trans_eq (two_mul ‖w‖).symm⟩

end Lib.AlgebraicGeometry.Degeneration
