module

public import Lib.HilbertGalois.Carayol.CarayolQuatLattice
public import Lib.HilbertGalois.Carayol.CarayolQuatRealGroup
import Lib.HilbertGalois.Carayol.CarayolQuatNormBound
import Mathlib.Tactic.TypeStar

/-!
# A uniform first-minimum bound for moved quaternion lattices

Let `D` be an indefinite Shimura-curve quaternion algebra over `F` with `[F : ℚ] ≥ 2`, and let `L`
be a quaternion lattice. For every `h` in the real norm-one group, every nonzero vector of
`h • quatRealLattice D L` has length at least a constant `ε > 0` independent of `h`.

Proof: `h` preserves each signed form, so `|τ (nrd x)| ≤ ‖(h • coords x)_τ‖²`. The product over
`τ` is bounded below (`exists_prod_abs_nrd_ge`), and AM–GM bounds the sum of the blocks from below.

* `quatMovedLattice`: the `ℤ`-span of `h • coords(L)`.
* `mem_quatMovedLattice_iff`.
* `exists_quatMoved_firstMin`: the uniform bound.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatShortVector

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The lattice `h • quatRealLattice D L`. -/
def quatMovedLattice (D : QuatAlg F) (h : ∀ τ : InfinitePlace F, D.atInfPlace τ)
    (L : AddSubgroup D.Carrier) : Submodule ℤ (quatRealSpace F) :=
  Submodule.span ℤ (quatRealAct D h '' (quatRealCoords D '' (L : Set D.Carrier)))

/-- Membership in the moved lattice. -/
theorem mem_quatMovedLattice_iff (D : QuatAlg F) (h : ∀ τ : InfinitePlace F, D.atInfPlace τ)
    (L : AddSubgroup D.Carrier) (y : quatRealSpace F) :
    y ∈ quatMovedLattice D h L ↔ ∃ x ∈ L, quatRealAct D h (quatRealCoords D x) = y := by
  let f : D.Carrier →+ quatRealSpace F :=
    (quatRealActLin D h).toAddMonoidHom.comp
      ⟨⟨quatRealCoords D, quatRealCoords_zero D⟩, quatRealCoords_add D⟩
  have hS : quatRealAct D h '' (quatRealCoords D '' (L : Set D.Carrier)) =
      ((L.map f).toIntSubmodule : Set (quatRealSpace F)) := by
    rw [AddSubgroup.coe_toIntSubmodule, AddSubgroup.coe_map, Set.image_image]
    rfl
  change y ∈ Submodule.span ℤ (quatRealAct D h '' (quatRealCoords D '' (L : Set D.Carrier))) ↔ _
  rw [hS, Submodule.span_eq]
  rfl

/-- AM–GM in the form used here: if the blocks `s τ ≥ 0` have product at least `c > 0`, then their
sum is at least `card * c ^ (1 / card)`, in particular at least `min 1 c`. -/
theorem min_one_le_sum_of_le_prod {ι : Type*} [Fintype ι] [Nonempty ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) {c : ℝ} (hc : 0 < c) (hprod : c ≤ ∏ i, s i) :
    min 1 c ≤ ∑ i, s i := by
  classical
  have _ := hc
  by_cases h1 : ∃ i, 1 ≤ s i
  · obtain ⟨i₀, hi₀⟩ := h1
    calc
      min 1 c ≤ 1 := min_le_left _ _
      _ ≤ s i₀ := hi₀
      _ ≤ ∑ i, s i := Finset.single_le_sum (fun i _ ↦ hs i) (Finset.mem_univ i₀)
  · have hlt : ∀ i, s i < 1 := fun i ↦ lt_of_not_ge fun hi ↦ h1 ⟨i, hi⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hprod_le : ∏ i, s i ≤ s i₀ := by
      rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i₀)]
      exact mul_le_of_le_one_right (hs i₀)
        (Finset.prod_le_one₀ (fun i _ ↦ hs i) (fun i _ ↦ (hlt i).le))
    calc
      min 1 c ≤ c := min_le_right _ _
      _ ≤ ∏ i, s i := hprod
      _ ≤ s i₀ := hprod_le
      _ ≤ ∑ i, s i := Finset.single_le_sum (fun i _ ↦ hs i) (Finset.mem_univ i₀)

/-- **Uniform first minimum.** Some `ε > 0` bounds from below the length of every nonzero vector of
every moved lattice `h • coords(L)` with `h` of reduced norm `1` at all real places. -/
theorem exists_quatMoved_firstMin {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ quatRealNormOne D, ∀ y ∈ quatMovedLattice D h L, y ≠ 0 → ε ≤ ‖y‖ := by
  obtain ⟨c, hc, hc_prod⟩ := exists_prod_abs_nrd_ge hF hindef hL
  refine ⟨Real.sqrt (min 1 c), Real.sqrt_pos.mpr (lt_min one_pos hc), ?_⟩
  intro h hh y hy hy0
  obtain ⟨x, hxL, rfl⟩ := (mem_quatMovedLattice_iff D h L y).mp hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hy0
    rw [quatRealCoords_zero]
    exact (quatRealActLin D h).map_zero
  let s : InfinitePlace F → ℝ := fun τ ↦ ∑ i : Fin 4, (quatRealAct D h (quatRealCoords D x)) (τ, i) ^ 2
  have hs : ∀ τ, 0 ≤ s τ := fun τ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hle : ∀ τ, |realEmb τ (D.nrd x)| ≤ s τ := fun τ ↦ by
    have hnrd : realEmb τ (D.nrd x) = quatRealForm D τ (quatRealAct D h (quatRealCoords D x)) := by
      rw [quatRealForm_act, hh τ, one_mul, quatRealForm_coords]
    rw [hnrd]
    exact abs_quatRealForm_le D τ _
  have hprod : c ≤ ∏ τ, s τ := by
    refine (hc_prod x hxL hx0).trans ?_
    gcongr with τ _
    exact hle τ
  have hsum : min 1 c ≤ ‖quatRealAct D h (quatRealCoords D x)‖ ^ 2 := by
    rw [norm_sq_quatRealSpace]
    exact min_one_le_sum_of_le_prod hs hc hprod
  calc
    Real.sqrt (min 1 c) ≤ Real.sqrt (‖quatRealAct D h (quatRealCoords D x)‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = ‖quatRealAct D h (quatRealCoords D x)‖ := Real.sqrt_sq (norm_nonneg _)

end QuatShortVector

end Lib.HilbertGalois.Carayol
