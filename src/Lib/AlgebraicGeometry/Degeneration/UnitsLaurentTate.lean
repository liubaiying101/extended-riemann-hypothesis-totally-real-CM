module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Units of Polyannuli and Entire Laurent Series

Proves multiplicativity of the Gauss norm on poly-spheres (`PolyannulusRadii.sphere`), characterizes
units on poly-spheres and general polyannuli over complete ultrametric normed fields, and
classifies units of `EntireLaurent K g`.

## Main results

* `Lib.AlgebraicGeometry.Degeneration.Polyannulus.norm_mul_sphere`: the Gauss norm on a
  poly-sphere is multiplicative.
* `Lib.AlgebraicGeometry.Degeneration.Polyannulus.isDomain_sphere`: `Polyannulus K g (sphere ρ hρ)`
  is an integral domain.
* `Lib.AlgebraicGeometry.Degeneration.Polyannulus.isUnit_sphere_iff`: characterization of units on
  a poly-sphere by a unique dominant coefficient.
* `Lib.AlgebraicGeometry.Degeneration.Polyannulus.exists_dominant_of_isUnit`: a unit on any closed
  polyannulus has a unique monomial that strictly dominates on every poly-sphere inside it.
* `Lib.AlgebraicGeometry.Degeneration.EntireLaurent`: the `K`-algebra of entire Laurent series,
  with `isUnit_entireLaurent_iff` and `entireLaurentUnitsEquiv` showing every unit is a monomial.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

private lemma norm_tsum_lt_of_forall_lt {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {F : α → E} (hF : Summable F) {B : ℝ} (hB : 0 < B) (h : ∀ a, ‖F a‖ < B) : ‖∑' a, F a‖ < B := by
  classical
  have hfin : {a | B / 2 ≤ ‖F a‖}.Finite := by
    simpa [eventually_cofinite, not_lt, Real.dist_eq] using Metric.tendsto_nhds.mp hF.tendsto_cofinite_zero (B / 2) (half_pos hB)
  let s := hfin.toFinset
  rcases s.eq_empty_or_nonempty with hs | hs
  · have hle : ∀ a, ‖F a‖ ≤ B / 2 := fun a ↦ le_of_not_gt fun hgt ↦ by have : a ∈ s := hfin.mem_toFinset.mpr hgt.le; simp [hs] at this
    exact (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hB).le hle).trans_lt (half_lt_self hB)
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' hs (fun a ↦ ‖F a‖)
    have hle : ∀ a, ‖F a‖ ≤ max ‖F a₀‖ (B / 2) := fun a ↦ if ha : a ∈ s
      then ((Finset.le_sup' (fun x ↦ ‖F x‖) ha).trans_eq ha₀).trans (le_max_left _ _)
      else (lt_of_not_ge fun hge ↦ ha (hfin.mem_toFinset.mpr hge)).le.trans (le_max_right _ _)
    exact (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (le_max_left _ _)) hle).trans_lt (max_lt (h a₀) (half_lt_self hB))

private lemma norm_tsum_eq_of_forall_lt {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {F : α → E} (hF : Summable F) (a₀ : α) (h : ∀ a ≠ a₀, ‖F a‖ < ‖F a₀‖) : ‖∑' a, F a‖ = ‖F a₀‖ := by
  classical
  by_cases hne : ∃ a, a ≠ a₀
  · obtain ⟨a, ha⟩ := hne; have hpos : 0 < ‖F a₀‖ := (norm_nonneg _).trans_lt (h a ha)
    let S : α → E := fun x ↦ if x = a₀ then F a₀ else 0
    have hS : Summable S := (hasSum_single a₀ (f := S) fun x hx ↦ ite_eq_right hx).summable
    have hSa : ∑' x, S x = F a₀ := by simp [S]
    have hlt : ‖(∑' x, F x) - F a₀‖ < ‖F a₀‖ := by
      conv_lhs => rw [← hSa, ← hF.tsum_sub hS]
      refine norm_tsum_lt_of_forall_lt (hF.sub hS) hpos fun x ↦ ?_
      dsimp only [S]; split_ifs with hx
      · simpa [hx] using hpos
      · simpa using h x hx
    rw [← sub_add_cancel (∑' x, F x) (F a₀), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  · rw [tsum_eq_single a₀ fun a ha ↦ absurd ha (not_exists.mp hne a)]

namespace Polyannulus

section Sphere
variable {K : Type*} [NormedField K] {g : ℕ} {ρ : Fin g → ℝ} {hρ : ∀ i, 0 < ρ i}

/-- Exponents where `f` on the poly-sphere `sphere ρ hρ` attains its Gauss norm. -/
def dominantExponents (f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) : Set (Fin g → ℤ) :=
  {m | ‖f.coeff m‖ * polyannulusWeight ρ ρ m = ‖f‖}
theorem dominantExponents_nonempty (f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) : (dominantExponents f).Nonempty := exists_norm_coeff_mul_weight_eq_norm f
theorem dominantExponents_finite {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) : (dominantExponents f).Finite :=
  (finite_norm_coeff_mul_weight_ge f (norm_pos_iff.mpr hf)).subset fun _ hm ↦ hm.ge
open Classical in
/-- Finite set of dominant exponents of `f` viewed in `Lex (Fin g → ℤ)`. -/
def dominantLexFinset (f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) (hf : f ≠ 0) : Finset (Lex (Fin g → ℤ)) :=
  (dominantExponents_finite hf).toFinset.image toLex
theorem dominantLexFinset_nonempty {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) : (dominantLexFinset f hf).Nonempty :=
  ⟨toLex (dominantExponents_nonempty f).some, Finset.mem_image_of_mem _ ((dominantExponents_finite hf).mem_toFinset.mpr (dominantExponents_nonempty f).some_mem)⟩
open Classical in
/-- Maximum dominant exponent in `Lex (Fin g → ℤ)` for `f` on `sphere ρ hρ` (`0` if `f = 0`). -/
def lexMax (f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) : Lex (Fin g → ℤ) :=
  if hf : f ≠ 0 then (dominantLexFinset f hf).max' (dominantLexFinset_nonempty hf) else 0
open Classical in
/-- Minimum dominant exponent in `Lex (Fin g → ℤ)` for `f` on `sphere ρ hρ` (`0` if `f = 0`). -/
def lexMin (f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) : Lex (Fin g → ℤ) :=
  if hf : f ≠ 0 then (dominantLexFinset f hf).min' (dominantLexFinset_nonempty hf) else 0
theorem ofLex_lexMax_mem {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) : ofLex (lexMax f) ∈ dominantExponents f := by
  classical dsimp only [lexMax]; split_ifs; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.max'_mem _ (dominantLexFinset_nonempty hf))
  exact (dominantExponents_finite hf).mem_toFinset.mp ha
theorem ofLex_lexMin_mem {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) : ofLex (lexMin f) ∈ dominantExponents f := by
  classical dsimp only [lexMin]; split_ifs; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.min'_mem _ (dominantLexFinset_nonempty hf))
  exact (dominantExponents_finite hf).mem_toFinset.mp ha
theorem le_lexMax {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) {m : Fin g → ℤ} (hm : m ∈ dominantExponents f) : toLex m ≤ lexMax f := by
  classical dsimp only [lexMax]; split_ifs; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ ((dominantExponents_finite hf).mem_toFinset.mpr hm))
theorem lexMin_le {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) {m : Fin g → ℤ} (hm : m ∈ dominantExponents f) : lexMin f ≤ toLex m := by
  classical dsimp only [lexMin]; split_ifs; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((dominantExponents_finite hf).mem_toFinset.mpr hm))
theorem lexMin_le_lexMax {f : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) : lexMin f ≤ lexMax f := lexMin_le hf (ofLex_lexMax_mem hf)
@[simp] theorem dominantExponents_one : dominantExponents (1 : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) = {0} := by
  ext m; change ‖(monomial (PolyannulusRadii.sphere ρ hρ) 0 (1 : K)).coeff m‖ * polyannulusWeight ρ ρ m = ‖(1 : Polyannulus K g _)‖ ↔ m = 0
  rw [norm_one, monomial_coeff]; split_ifs with hm <;> simp [hm]
private lemma sphere_one_ne_zero : (1 : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) ≠ 0 :=
  fun h ↦ (one_ne_zero (α := ℝ)) (by simpa using congrArg norm h)
@[simp] theorem lexMax_one : lexMax (1 : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) = 0 := by
  have hmem := ofLex_lexMax_mem (sphere_one_ne_zero (K := K) (hρ := hρ)); rw [dominantExponents_one] at hmem; exact ofLex.injective (by simpa using hmem)
@[simp] theorem lexMin_one : lexMin (1 : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) = 0 := by
  have hmem := ofLex_lexMin_mem (sphere_one_ne_zero (K := K) (hρ := hρ)); rw [dominantExponents_one] at hmem; exact ofLex.injective (by simpa using hmem)
private lemma lexMax_unique_pair {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0) (a : Fin g → ℤ)
    (ha : a ≠ ofLex (lexMax f)) : a ∉ dominantExponents f ∨ ofLex (lexMax f) + ofLex (lexMax h) - a ∉ dominantExponents h := by
  rcases lt_or_gt_of_ne (toLex.injective.ne ha) with hlt | hgt
  · right; intro hb; exact ((show toLex a + toLex (ofLex (lexMax f) + ofLex (lexMax h) - a) = lexMax f + lexMax h from ofLex.injective (by simp)) ▸
      add_lt_add_of_lt_of_le hlt (le_lexMax hh hb)).false
  · left; intro ha'; exact (lt_of_lt_of_le hgt (le_lexMax hf ha')).false
private lemma lexMin_unique_pair {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0) (a : Fin g → ℤ)
    (ha : a ≠ ofLex (lexMin f)) : a ∉ dominantExponents f ∨ ofLex (lexMin f) + ofLex (lexMin h) - a ∉ dominantExponents h := by
  rcases lt_or_gt_of_ne (toLex.injective.ne ha) with hlt | hgt
  · left; intro ha'; exact (lt_of_le_of_lt (lexMin_le hf ha') hlt).false
  · right; intro hb; exact ((show toLex a + toLex (ofLex (lexMin f) + ofLex (lexMin h) - a) = lexMin f + lexMin h from ofLex.injective (by simp)) ▸
      add_lt_add_of_lt_of_le hgt (lexMin_le hh hb)).false

section CompleteSphere
variable [IsUltrametricDist K] [CompleteSpace K]
private lemma mul_term_lt_of_not_dominant {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0)
    {m a : Fin g → ℤ} (hnot : a ∉ dominantExponents f ∨ m - a ∉ dominantExponents h) :
    ‖f.coeff a * h.coeff (m - a)‖ * polyannulusWeight ρ ρ m < ‖f‖ * ‖h‖ := by
  have hw := polyannulusWeight_pos hρ (fun _ ↦ le_rfl)
  have hwm : polyannulusWeight ρ ρ m = polyannulusWeight ρ ρ a * polyannulusWeight ρ ρ (m - a) := by rw [← polyannulusWeight_add_eq_of_eq hρ, add_sub_cancel]
  calc ‖f.coeff a * h.coeff (m - a)‖ * polyannulusWeight ρ ρ m
      = (‖f.coeff a‖ * polyannulusWeight ρ ρ a) * (‖h.coeff (m - a)‖ * polyannulusWeight ρ ρ (m - a)) := by rw [norm_mul, hwm]; ring
    _ < ‖f‖ * ‖h‖ := by
        rcases hnot with ha | hb
        · exact (mul_le_mul_of_nonneg_left (norm_coeff_mul_weight_le h _) (mul_nonneg (norm_nonneg _) (hw _).le)).trans_lt
            (mul_lt_mul_of_pos_right (lt_of_le_of_ne (norm_coeff_mul_weight_le f a) ha) (norm_pos_iff.mpr hh))
        · exact (mul_le_mul_of_nonneg_right (norm_coeff_mul_weight_le f _) (mul_nonneg (norm_nonneg _) (hw _).le)).trans_lt
            (mul_lt_mul_of_pos_left (lt_of_le_of_ne (norm_coeff_mul_weight_le h _) hb) (norm_pos_iff.mpr hf))

private lemma mul_coeff_norm_of_unique_pair {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0)
    {a₀ b₀ : Fin g → ℤ} (ha₀ : a₀ ∈ dominantExponents f) (hb₀ : b₀ ∈ dominantExponents h)
    (huniq : ∀ a ≠ a₀, a ∉ dominantExponents f ∨ a₀ + b₀ - a ∉ dominantExponents h) :
    ‖(f * h).coeff (a₀ + b₀)‖ * polyannulusWeight ρ ρ (a₀ + b₀) = ‖f‖ * ‖h‖ := by
  have hw := polyannulusWeight_pos hρ (fun _ ↦ le_rfl)
  have hmain : ‖f.coeff a₀ * h.coeff b₀‖ * polyannulusWeight ρ ρ (a₀ + b₀) = ‖f‖ * ‖h‖ := by
    rw [norm_mul, polyannulusWeight_add_eq_of_eq hρ, mul_mul_mul_comm, ha₀, hb₀]
  have hlt : ∀ a ≠ a₀, ‖f.coeff a * h.coeff (a₀ + b₀ - a)‖ < ‖f.coeff a₀ * h.coeff (a₀ + b₀ - a₀)‖ := fun a ha ↦ by
    rw [add_sub_cancel_left, ← mul_lt_mul_iff_left₀ (hw (a₀ + b₀)), hmain]; exact mul_term_lt_of_not_dominant hf hh (huniq a ha)
  rw [mul_coeff, norm_tsum_eq_of_forall_lt (summable_mul_coeff f h (a₀ + b₀)) a₀ hlt, add_sub_cancel_left, hmain]
/-- **Multiplicativity of the Gauss norm on poly-spheres.** -/
theorem norm_mul_sphere (f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) : ‖f * h‖ = ‖f‖ * ‖h‖ := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne h 0 with rfl | hh; · simp
  exact le_antisymm (norm_mul_le f h) <| (mul_coeff_norm_of_unique_pair hf hh (ofLex_lexMax_mem hf)
    (ofLex_lexMax_mem hh) (lexMax_unique_pair hf hh)) ▸ norm_coeff_mul_weight_le (f * h) _
instance isDomain_sphere : IsDomain (Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) :=
  have : Nontrivial (Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) := ⟨⟨1, 0, sphere_one_ne_zero⟩⟩
  have : NoZeroDivisors (Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) := ⟨fun {f h} hfh ↦
    (mul_eq_zero.mp (by rw [← norm_mul_sphere, hfh, norm_zero])).imp norm_eq_zero.mp norm_eq_zero.mp⟩
  NoZeroDivisors.to_isDomain _
private lemma exists_dominant_add_eq {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0)
    {m : Fin g → ℤ} (hm : m ∈ dominantExponents (f * h)) : ∃ a ∈ dominantExponents f, m - a ∈ dominantExponents h := by
  by_contra! hnot; have hw := polyannulusWeight_pos hρ (fun _ ↦ le_rfl)
  have hsum := norm_tsum_lt_of_forall_lt (summable_mul_coeff f h m)
    (div_pos (mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hh)) (hw m)) fun a ↦
    (lt_div_iff₀ (hw m)).mpr (mul_term_lt_of_not_dominant hf hh (by by_cases ha : a ∈ dominantExponents f; exacts [Or.inr (hnot a ha), Or.inl ha]))
  rw [← mul_coeff, lt_div_iff₀ (hw m), ← norm_mul_sphere] at hsum; exact hsum.ne hm
theorem lexMax_mul_sphere {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0) :
    lexMax (f * h) = lexMax f + lexMax h := by
  have hfh : f * h ≠ 0 := mul_ne_zero hf hh
  refine le_antisymm ?_ (le_lexMax hfh ?_)
  · obtain ⟨a, ha, hb⟩ := exists_dominant_add_eq hf hh (ofLex_lexMax_mem hfh)
    exact (show lexMax (f * h) = toLex a + toLex (ofLex (lexMax (f * h)) - a) from ofLex.injective (by simp)) ▸ add_le_add (le_lexMax hf ha) (le_lexMax hh hb)
  · have := mul_coeff_norm_of_unique_pair hf hh (ofLex_lexMax_mem hf) (ofLex_lexMax_mem hh) (lexMax_unique_pair hf hh)
    rwa [← norm_mul_sphere] at this
theorem lexMin_mul_sphere {f h : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)} (hf : f ≠ 0) (hh : h ≠ 0) :
    lexMin (f * h) = lexMin f + lexMin h := by
  have hfh : f * h ≠ 0 := mul_ne_zero hf hh
  refine le_antisymm (lexMin_le hfh ?_) ?_
  · have := mul_coeff_norm_of_unique_pair hf hh (ofLex_lexMin_mem hf) (ofLex_lexMin_mem hh) (lexMin_unique_pair hf hh)
    rwa [← norm_mul_sphere] at this
  · obtain ⟨a, ha, hb⟩ := exists_dominant_add_eq hf hh (ofLex_lexMin_mem hfh)
    exact (show lexMin (f * h) = toLex a + toLex (ofLex (lexMin (f * h)) - a) from ofLex.injective (by simp)) ▸ add_le_add (lexMin_le hf ha) (lexMin_le hh hb)
/-- **Units on a poly-sphere**: `u` is a unit iff a unique monomial strictly dominates all others. -/
theorem isUnit_sphere_iff (u : Polyannulus K g (PolyannulusRadii.sphere ρ hρ)) :
    IsUnit u ↔ ∃ m₀ : Fin g → ℤ, u.coeff m₀ ≠ 0 ∧ ∀ m ≠ m₀, ‖u.coeff m‖ * polyannulusWeight ρ ρ m < ‖u.coeff m₀‖ * polyannulusWeight ρ ρ m₀ := by
  let r := PolyannulusRadii.sphere ρ hρ; have hw := polyannulusWeight_pos hρ (fun _ ↦ le_rfl)
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hu0 : u ≠ 0 := fun h ↦ sphere_one_ne_zero (by rw [← huv, h, zero_mul])
    have hv0 : v ≠ 0 := fun h ↦ sphere_one_ne_zero (by rw [← huv, h, mul_zero])
    have hmax : lexMax u + lexMax v = 0 := by rw [← lexMax_mul_sphere hu0 hv0, huv, lexMax_one]
    have hmin : lexMin u + lexMin v = 0 := by rw [← lexMin_mul_sphere hu0 hv0, huv, lexMin_one]
    have heq : lexMin u = lexMax u := le_antisymm (lexMin_le_lexMax hu0) <| le_of_add_le_add_right (by rw [hmin, ← hmax]; gcongr; exact lexMin_le_lexMax hv0)
    have hdom := ofLex_lexMax_mem hu0
    refine ⟨ofLex (lexMax u), norm_ne_zero_iff.mp (left_ne_zero_of_mul (hdom.symm ▸ (norm_pos_iff.mpr hu0).ne')), fun m hm ↦ ?_⟩
    rw [hdom]; exact lt_of_le_of_ne (norm_coeff_mul_weight_le u m) fun hmem ↦ hm <| congrArg ofLex (le_antisymm (le_lexMax hu0 hmem) (heq ▸ lexMin_le hu0 hmem))
  · rintro ⟨m₀, hm₀, hdom⟩
    let c := u.coeff m₀; let v : Polyannulus K g r := monomial r (-m₀) c⁻¹ * u
    suffices hv : IsUnit v by
      have hu : u = monomial r m₀ c * v := by dsimp [v]; rw [← mul_assoc, monomial_mul, add_neg_cancel, mul_inv_cancel₀ hm₀, monomial_zero_one, one_mul]
      exact hu ▸ (isUnit_monomial r m₀ hm₀).mul hv
    have hvcoeff : ∀ m, v.coeff m = c⁻¹ * u.coeff (m + m₀) := fun m ↦ by
      change (monomial r (-m₀) c⁻¹ * u).coeff m = _; rw [mul_coeff, tsum_eq_single (-m₀) fun a ha ↦ by simp [ha]]; simp [sub_neg_eq_add]
    have hvnorm : ‖1 - v‖ < 1 := by
      obtain ⟨m₁, hm₁⟩ := exists_norm_coeff_mul_weight_eq_norm (1 - v)
      rw [← hm₁, sub_coeff, ← monomial_zero_one, monomial_coeff]
      rcases eq_or_ne m₁ 0 with rfl | hm₁0
      · simp [hvcoeff, c, inv_mul_cancel₀ hm₀]
      · simp only [hm₁0, ↓reduceIte, zero_sub, norm_neg, hvcoeff, norm_mul, norm_inv]
        have hlt := hdom (m₁ + m₀) (by simpa using hm₁0); rw [polyannulusWeight_add_eq_of_eq hρ m₁ m₀] at hlt
        have hlt' : ‖u.coeff (m₁ + m₀)‖ * polyannulusWeight ρ ρ m₁ < ‖c‖ := (mul_lt_mul_iff_left₀ (hw m₀)).mp (by simpa only [mul_assoc] using hlt)
        dsimp only [r]; rw [mul_assoc, inv_mul_lt_iff₀ (norm_pos_iff.mpr hm₀), mul_one]; exact hlt'
    simpa [sub_sub_cancel] using (Units.oneSub (1 - v) hvnorm).isUnit
end CompleteSphere
end Sphere
section GeneralUnits
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
/-- **Global dominance for polyannulus units**: a unit on `Polyannulus K g r` has a unique
monomial that strictly dominates all other terms on every poly-sphere inside `r`. -/
theorem exists_dominant_of_isUnit {r : PolyannulusRadii g} {u : Polyannulus K g r} (hu : IsUnit u) :
    ∃! m₀ : Fin g → ℤ, u.coeff m₀ ≠ 0 ∧ ∀ ρ : Fin g → ℝ, (∀ i, r.ρ i ≤ ρ i ∧ ρ i ≤ r.R i) →
        ∀ m ≠ m₀, ‖u.coeff m‖ * polyannulusWeight ρ ρ m < ‖u.coeff m₀‖ * polyannulusWeight ρ ρ m₀ := by
  let B : Set (Fin g → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (r.ρ i) (r.R i)
  have hBconn : IsPreconnected B := (isConnected_univ_pi.mpr fun i ↦ isConnected_Icc (r.le i)).isPreconnected
  have h_ex : ∀ ρ ∈ B, ∃ m₀ : Fin g → ℤ, u.coeff m₀ ≠ 0 ∧ ∀ m ≠ m₀, ‖u.coeff m‖ * polyannulusWeight ρ ρ m < ‖u.coeff m₀‖ * polyannulusWeight ρ ρ m₀ :=
    fun ρ hρB ↦ (isUnit_sphere_iff (restrict (r₁ := PolyannulusRadii.sphere ρ fun i ↦ (r.pos i).trans_le (hρB i trivial).1) (fun i ↦ hρB i trivial) u)).mp (hu.map (restrict _))
  let domExp : B → Fin g → ℤ := fun ρ ↦ Classical.choose (h_ex ρ.1 ρ.2)
  have hdomExp : ∀ ρ : B, u.coeff (domExp ρ) ≠ 0 ∧ ∀ m ≠ domExp ρ, ‖u.coeff m‖ * polyannulusWeight ρ.1 ρ.1 m < ‖u.coeff (domExp ρ)‖ * polyannulusWeight ρ.1 ρ.1 (domExp ρ) :=
    fun ρ ↦ Classical.choose_spec (h_ex ρ.1 ρ.2)
  have huniq : ∀ {ρ : Fin g → ℝ} {m₁ m₂ : Fin g → ℤ}, (∀ m ≠ m₁, ‖u.coeff m‖ * polyannulusWeight ρ ρ m < ‖u.coeff m₁‖ * polyannulusWeight ρ ρ m₁) →
      (∀ m ≠ m₂, ‖u.coeff m‖ * polyannulusWeight ρ ρ m < ‖u.coeff m₂‖ * polyannulusWeight ρ ρ m₂) → m₁ = m₂ :=
    fun h₁ h₂ ↦ by by_contra hne; exact ((h₁ _ (Ne.symm hne)).trans (h₂ _ hne)).false
  have hloc : IsLocallyConstant domExp := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro ρ₀; let m₀ := domExp ρ₀
    have hρ₀pos : ∀ i, 0 < ρ₀.1 i := fun i ↦ (r.pos i).trans_le (ρ₀.2 i trivial).1
    have hpos₀ : 0 < ‖u.coeff m₀‖ * polyannulusWeight ρ₀.1 ρ₀.1 m₀ := mul_pos (norm_pos_iff.mpr (hdomExp ρ₀).1) (polyannulusWeight_pos hρ₀pos (fun _ ↦ le_rfl) m₀)
    let ε := (‖u.coeff m₀‖ * polyannulusWeight ρ₀.1 ρ₀.1 m₀) / 2; let F : Finset (Fin g → ℤ) := (u.finite_norm_coeff_mul_weight_ge (half_pos hpos₀)).toFinset
    have hcont : ∀ m : Fin g → ℤ, ContinuousAt (fun s : Fin g → ℝ ↦ ‖u.coeff m‖ * polyannulusWeight s s m) ρ₀.1 := fun m ↦
      continuousAt_const.mul (by simp only [polyannulusWeight, ite_self]; exact tendsto_finsetProd Finset.univ (fun i _ ↦ (continuous_apply i).continuousAt.zpow₀ (m i) (Or.inl (hρ₀pos i).ne')))
    have h1 : ∀ᶠ s in 𝓝 ρ₀.1, ε < ‖u.coeff m₀‖ * polyannulusWeight s s m₀ := (hcont m₀).eventually (lt_mem_nhds (half_lt_self hpos₀))
    have h2 : ∀ᶠ s in 𝓝 ρ₀.1, ∀ m ∈ F.erase m₀, ‖u.coeff m‖ * polyannulusWeight s s m < ‖u.coeff m₀‖ * polyannulusWeight s s m₀ := by
      rw [eventually_all_finset]; intro m hm
      exact (((hcont m₀).sub (hcont m)).eventually (lt_mem_nhds (sub_pos.mpr ((hdomExp ρ₀).2 m (Finset.ne_of_mem_erase hm))))).mono fun _ hs ↦ sub_pos.mp hs
    refine (continuous_subtypeVal.continuousAt.eventually (h1.and h2)).mono fun s ⟨hs1, hs2⟩ ↦ huniq (hdomExp s).2 fun m hm ↦ ?_
    by_cases hmF : m ∈ F
    · exact hs2 m (Finset.mem_erase.mpr ⟨hm, hmF⟩)
    · have hlt_r : ‖u.coeff m‖ * polyannulusWeight r.ρ r.R m < ε := by simpa [F] using hmF
      exact (mul_le_mul_of_nonneg_left (polyannulusWeight_mono r.pos (fun i ↦ (s.2 i trivial).1) (fun _ ↦ le_rfl) (fun i ↦ (s.2 i trivial).2) m) (norm_nonneg _)).trans_lt (hlt_r.trans hs1)
  have : PreconnectedSpace B := Subtype.preconnectedSpace hBconn
  let r₀ : B := ⟨r.ρ, fun i _ ↦ ⟨le_rfl, r.le i⟩⟩
  refine ⟨domExp r₀, ⟨(hdomExp r₀).1, fun ρ hρ m hm ↦ ?_⟩, fun m₁ ⟨_, hm₁⟩ ↦ huniq (hm₁ r.ρ (fun i ↦ ⟨le_rfl, r.le i⟩)) (hdomExp r₀).2⟩
  have hconst := hloc.apply_eq_of_preconnectedSpace ⟨ρ, fun i _ ↦ hρ i⟩ r₀
  rw [← hconst]; rw [← hconst] at hm; exact (hdomExp ⟨ρ, fun i _ ↦ hρ i⟩).2 m hm
end GeneralUnits
end Polyannulus
/-- Entire Laurent series in `g` variables over a normed field `K`: Laurent series converging on
every closed polyannulus `PolyannulusRadii g`. -/
structure EntireLaurent (K : Type*) [NormedField K] (g : ℕ) where
  coeff : (Fin g → ℤ) → K
  tendsto_zero : ∀ r : PolyannulusRadii g, Tendsto (fun m ↦ ‖coeff m‖ * polyannulusWeight r.ρ r.R m) cofinite (𝓝 0)
namespace EntireLaurent
section Additive
variable {K : Type*} [NormedField K] {g : ℕ}
@[ext] theorem ext {f h : EntireLaurent K g} (H : ∀ m, f.coeff m = h.coeff m) : f = h := by cases f; cases h; congr; exact funext H
/-- The monomial `a · X^m` as an entire Laurent series. -/
def monomial (m : Fin g → ℤ) (a : K) : EntireLaurent K g := ⟨fun n ↦ if n = m then a else 0, fun r ↦ (Polyannulus.monomial r m a).tendsto_zero⟩
@[simp] theorem monomial_coeff (m n : Fin g → ℤ) (a : K) : (monomial m a : EntireLaurent K g).coeff n = if n = m then a else 0 := rfl
instance : Zero (EntireLaurent K g) := ⟨⟨0, fun r ↦ (0 : Polyannulus K g r).tendsto_zero⟩⟩
instance : One (EntireLaurent K g) := ⟨monomial 0 1⟩
instance : Add (EntireLaurent K g) := ⟨fun f h ↦ ⟨fun m ↦ f.coeff m + h.coeff m, fun r ↦ (⟨f.coeff, f.tendsto_zero r⟩ + ⟨h.coeff, h.tendsto_zero r⟩ : Polyannulus K g r).tendsto_zero⟩⟩
instance : Neg (EntireLaurent K g) := ⟨fun f ↦ ⟨fun m ↦ -f.coeff m, fun r ↦ (-⟨f.coeff, f.tendsto_zero r⟩ : Polyannulus K g r).tendsto_zero⟩⟩
instance : AddCommGroup (EntireLaurent K g) where
  sub f h := ⟨fun m ↦ f.coeff m - h.coeff m, fun r ↦ (⟨f.coeff, f.tendsto_zero r⟩ - ⟨h.coeff, h.tendsto_zero r⟩ : Polyannulus K g r).tendsto_zero⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _; add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec
instance : Module K (EntireLaurent K g) where
  smul c f := ⟨fun m ↦ c * f.coeff m, fun r ↦ (c • (⟨f.coeff, f.tendsto_zero r⟩ : Polyannulus K g r)).tendsto_zero⟩
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _; smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _; add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _
@[simp] theorem zero_coeff (m : Fin g → ℤ) : (0 : EntireLaurent K g).coeff m = 0 := rfl
@[simp] theorem add_coeff (f h : EntireLaurent K g) (m : Fin g → ℤ) : (f + h).coeff m = f.coeff m + h.coeff m := rfl
@[simp] theorem neg_coeff (f : EntireLaurent K g) (m : Fin g → ℤ) : (-f).coeff m = -f.coeff m := rfl
@[simp] theorem sub_coeff (f h : EntireLaurent K g) (m : Fin g → ℤ) : (f - h).coeff m = f.coeff m - h.coeff m := rfl
@[simp] theorem smul_coeff (c : K) (f : EntireLaurent K g) (m : Fin g → ℤ) : (c • f).coeff m = c * f.coeff m := rfl
@[simp] theorem monomial_zero_one : monomial 0 (1 : K) = (1 : EntireLaurent K g) := rfl
end Additive
section Algebra
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
instance : Mul (EntireLaurent K g) := ⟨fun f h ↦ ⟨fun m ↦ ∑' a, f.coeff a * h.coeff (m - a),
  fun r ↦ (⟨f.coeff, f.tendsto_zero r⟩ * ⟨h.coeff, h.tendsto_zero r⟩ : Polyannulus K g r).tendsto_zero⟩⟩
omit [CompleteSpace K] in
theorem mul_coeff (f h : EntireLaurent K g) (m : Fin g → ℤ) : (f * h).coeff m = ∑' a : Fin g → ℤ, f.coeff a * h.coeff (m - a) := rfl
omit [CompleteSpace K] in
@[simp] theorem monomial_mul (m n : Fin g → ℤ) (a b : K) : (monomial m a : EntireLaurent K g) * monomial n b = monomial (m + n) (a * b) :=
  ext fun k ↦ congrArg (·.coeff k) (Polyannulus.monomial_mul (PolyannulusRadii.unit g) m n a b)
instance : CommRing (EntireLaurent K g) where
  mul_assoc f₁ f₂ f₃ := ext fun m ↦ congrArg (·.coeff m) (mul_assoc (⟨f₁.coeff, f₁.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _) ⟨f₂.coeff, f₂.tendsto_zero _⟩ ⟨f₃.coeff, f₃.tendsto_zero _⟩)
  one_mul f := ext fun m ↦ congrArg (·.coeff m) (one_mul (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _))
  mul_one f := ext fun m ↦ congrArg (·.coeff m) (mul_one (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _))
  left_distrib f h₁ h₂ := ext fun m ↦ congrArg (·.coeff m) (left_distrib (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _) ⟨h₁.coeff, h₁.tendsto_zero _⟩ ⟨h₂.coeff, h₂.tendsto_zero _⟩)
  right_distrib f₁ f₂ h := ext fun m ↦ congrArg (·.coeff m) (right_distrib (⟨f₁.coeff, f₁.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _) ⟨f₂.coeff, f₂.tendsto_zero _⟩ ⟨h.coeff, h.tendsto_zero _⟩)
  zero_mul f := ext fun m ↦ congrArg (·.coeff m) (zero_mul (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _))
  mul_zero f := ext fun m ↦ congrArg (·.coeff m) (mul_zero (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _))
  mul_comm f h := ext fun m ↦ congrArg (·.coeff m) (mul_comm (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _) ⟨h.coeff, h.tendsto_zero _⟩)
instance : Algebra K (EntireLaurent K g) where
  algebraMap := { toFun := monomial 0, map_one' := rfl, map_mul' a b := by rw [monomial_mul, add_zero]
                  map_zero' := ext fun m ↦ by simp
                  map_add' a b := ext fun m ↦ by simp only [monomial_coeff, add_coeff]; split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _; smul_def' c f := ext fun m ↦ congrArg (·.coeff m) (Algebra.smul_def c (⟨f.coeff, f.tendsto_zero (PolyannulusRadii.unit g)⟩ : Polyannulus K g _))
@[simp] theorem algebraMap_eq_monomial (c : K) : algebraMap K (EntireLaurent K g) c = monomial 0 c := rfl
/-- Restriction of an entire Laurent series to any closed polyannulus `r`. -/
def toPolyannulus (r : PolyannulusRadii g) : EntireLaurent K g →ₐ[K] Polyannulus K g r where
  toFun f := ⟨f.coeff, f.tendsto_zero r⟩; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
@[simp] theorem toPolyannulus_coeff (r : PolyannulusRadii g) (f : EntireLaurent K g) (m : Fin g → ℤ) : (toPolyannulus r f).coeff m = f.coeff m := rfl
theorem toPolyannulus_injective (r : PolyannulusRadii g) : Function.Injective (toPolyannulus (K := K) r) := fun _ _ H ↦ ext fun m ↦ congrArg (·.coeff m) H
/-- Translation `K`-algebra automorphism `f(X) ↦ f(y · X)` on `EntireLaurent K g`. -/
def translate (y : Fin g → Kˣ) : EntireLaurent K g ≃ₐ[K] EntireLaurent K g where
  toFun f := ⟨fun m ↦ f.coeff m * (evalChar m y).val, fun r ↦ (Polyannulus.translate y r (toPolyannulus (r.scaleUnits y) f)).tendsto_zero⟩
  invFun f := ⟨fun m ↦ f.coeff m * (evalChar m y⁻¹).val, fun r ↦ (Polyannulus.translate y⁻¹ r (toPolyannulus (r.scaleUnits y⁻¹) f)).tendsto_zero⟩
  left_inv f := ext fun m ↦ by simp [mul_assoc, ← Units.val_mul, ← evalChar_mul]
  right_inv f := ext fun m ↦ by simp [mul_assoc, ← Units.val_mul, ← evalChar_mul]
  map_mul' f h := ext fun m ↦ congrArg (·.coeff m) (map_mul (Polyannulus.translate y (PolyannulusRadii.unit g)) (toPolyannulus _ f) (toPolyannulus _ h))
  map_add' _ _ := ext fun _ ↦ add_mul _ _ _; commutes' c := ext fun m ↦ by simp only [algebraMap_eq_monomial, monomial_coeff]; split_ifs with hm <;> simp [hm]
@[simp] theorem translate_coeff (y : Fin g → Kˣ) (f : EntireLaurent K g) (m : Fin g → ℤ) : (translate y f).coeff m = f.coeff m * (evalChar m y).val := rfl
/-- Evaluation `K`-algebra homomorphism `f ↦ ∑_m f_m x^m` at `x : Fin g → Lˣ`. -/
def eval {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] (x : Fin g → Lˣ) : EntireLaurent K g →ₐ[K] L :=
  let r := PolyannulusRadii.sphere (fun i ↦ ‖(x i).val‖) fun i ↦ norm_pos_iff.mpr (x i).ne_zero
  (Polyannulus.eval r x fun _ ↦ ⟨le_rfl, le_rfl⟩).comp (toPolyannulus r)
theorem eval_apply {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] (x : Fin g → Lˣ) (f : EntireLaurent K g) :
    eval x f = ∑' m, algebraMap K L (f.coeff m) * (evalChar m x).val := rfl
@[simp] theorem eval_monomial {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] (x : Fin g → Lˣ) (m : Fin g → ℤ) (a : K) :
    eval x (monomial m a) = algebraMap K L a * (evalChar m x).val :=
  Polyannulus.eval_monomial (PolyannulusRadii.sphere (fun i ↦ ‖(x i).val‖) fun i ↦ norm_pos_iff.mpr (x i).ne_zero) x (fun _ ↦ ⟨le_rfl, le_rfl⟩) m a
/-- **Global units theorem**: an entire Laurent series is a unit iff it is a nonzero monomial. -/
theorem isUnit_entireLaurent_iff (u : EntireLaurent K g) : IsUnit u ↔ ∃ (m₀ : Fin g → ℤ) (c : Kˣ), u = monomial m₀ (c : K) := by
  constructor
  · intro hu
    obtain ⟨m₀, _, hm₀_uniq⟩ := Polyannulus.exists_dominant_of_isUnit (hu.map (toPolyannulus (PolyannulusRadii.unit g)))
    have hdom_all : ∀ ρ : Fin g → ℝ, (∀ i, 0 < ρ i) → u.coeff m₀ ≠ 0 ∧
        ∀ m ≠ m₀, ‖u.coeff m‖ * polyannulusWeight ρ ρ m < ‖u.coeff m₀‖ * polyannulusWeight ρ ρ m₀ := fun ρ hρ ↦ by
      let r : PolyannulusRadii g := ⟨fun i ↦ min 1 (ρ i), fun i ↦ max 1 (ρ i), fun i ↦ lt_min zero_lt_one (hρ i), fun i ↦ min_le_max⟩
      obtain ⟨m_r, hm_r, _⟩ := Polyannulus.exists_dominant_of_isUnit (hu.map (toPolyannulus r))
      have hm_eq : m_r = m₀ := hm₀_uniq m_r ⟨hm_r.1, fun σ hσ m hm ↦ hm_r.2 σ (fun i ↦ ⟨(min_le_left _ _).trans (hσ i).1, (hσ i).2.trans (le_max_left _ _)⟩) m hm⟩
      exact hm_eq ▸ ⟨hm_r.1, hm_r.2 ρ fun i ↦ ⟨min_le_right _ _, le_max_right _ _⟩⟩
    have hne0 : u.coeff m₀ ≠ 0 := (hdom_all (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).1
    have hzero : ∀ m ≠ m₀, u.coeff m = 0 := fun m hm ↦ by
      by_contra hcm; obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
      let a := ‖u.coeff m‖; let b := ‖u.coeff m₀‖; have ha : 0 < a := norm_pos_iff.mpr hcm; have hb : 0 < b := norm_pos_iff.mpr hne0
      let C := b / a + 1; have hC : 1 < C := lt_add_of_pos_left 1 (div_pos hb ha); let k : ℤ := m i - m₀ i; have hk : k ≠ 0 := sub_ne_zero.mpr hi
      let t : ℝ := if 0 < k then C else C⁻¹; have ht : 0 < t := by dsimp [t]; split_ifs; exacts [zero_lt_one.trans hC, inv_pos.mpr (zero_lt_one.trans hC)]
      have htk : C ≤ t ^ k := by
        dsimp [t]; split_ifs with hk0; exacts [(zpow_one C).symm.trans_le (zpow_le_zpow_right₀ hC.le hk0),
          by rw [inv_zpow, ← zpow_neg]; exact (zpow_one C).symm.trans_le (zpow_le_zpow_right₀ hC.le (by omega))]
      let ρ : Fin g → ℝ := fun j ↦ if j = i then t else 1; have hlt := (hdom_all ρ fun j ↦ by dsimp [ρ]; split_ifs; exacts [ht, zero_lt_one]).2 m hm
      have hw : ∀ n : Fin g → ℤ, polyannulusWeight ρ ρ n = t ^ n i := fun n ↦ by simp [polyannulusWeight, ρ]
      rw [hw m, hw m₀] at hlt
      have hmi : t ^ m i = t ^ k * t ^ m₀ i := by rw [← zpow_add₀ ht.ne', show k + m₀ i = m i by dsimp [k]; omega]
      have hCa : b < a * C := by dsimp [C]; rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one]; exact lt_add_of_pos_right b ha
      exact (hlt.trans (by rw [hmi, ← mul_assoc]; exact mul_lt_mul_of_pos_right (hCa.trans_le (mul_le_mul_of_nonneg_left htk ha.le)) (zpow_pos ht _))).false
    refine ⟨m₀, Units.mk0 (u.coeff m₀) hne0, ext fun m ↦ ?_⟩
    rw [monomial_coeff]; split_ifs with hm
    · simp [hm]
    · exact hzero m hm
  · rintro ⟨m₀, c, rfl⟩; exact isUnit_iff_exists_inv.mpr ⟨monomial (-m₀) (c⁻¹ : Kˣ), by rw [monomial_mul, add_neg_cancel, Units.mul_inv, monomial_zero_one]⟩
/-- Classification of units of `EntireLaurent K g` as `Kˣ × Multiplicative (Fin g → ℤ)`. -/
def entireLaurentUnitsEquiv : (EntireLaurent K g)ˣ ≃* Kˣ × Multiplicative (Fin g → ℤ) :=
  MulEquiv.symm
    { toFun p := ⟨monomial p.2.toAdd (p.1 : K), monomial (-p.2.toAdd) ((p.1⁻¹ : Kˣ) : K),
        by rw [monomial_mul, add_neg_cancel, Units.mul_inv, monomial_zero_one], by rw [monomial_mul, neg_add_cancel, Units.inv_mul, monomial_zero_one]⟩
      invFun u := let h := (isUnit_entireLaurent_iff (u : EntireLaurent K g)).mp u.isUnit; (h.choose_spec.choose, Multiplicative.ofAdd h.choose)
      left_inv p := by
        dsimp only; set h := (isUnit_entireLaurent_iff (monomial p.2.toAdd (p.1 : K))).mp ((isUnit_entireLaurent_iff _).mpr ⟨p.2.toAdd, p.1, rfl⟩)
        have hcoeff := congrArg (fun f : EntireLaurent K g ↦ f.coeff p.2.toAdd) h.choose_spec.choose_spec; simp only [monomial_coeff, ↓reduceIte] at hcoeff
        split_ifs at hcoeff with hm
        · exact Prod.ext (Units.ext hcoeff.symm) (Multiplicative.toAdd.injective hm.symm)
        · exact absurd hcoeff p.1.ne_zero
      right_inv u := Units.ext ((isUnit_entireLaurent_iff (u : EntireLaurent K g)).mp u.isUnit).choose_spec.choose_spec.symm
      map_mul' p q := Units.ext <| by simp [monomial_mul] }
@[simp] theorem entireLaurentUnitsEquiv_symm_apply (p : Kˣ × Multiplicative (Fin g → ℤ)) :
    ((entireLaurentUnitsEquiv (K := K) (g := g).symm p : (EntireLaurent K g)ˣ) : EntireLaurent K g) = monomial p.2.toAdd (p.1 : K) := rfl
end Algebra
end EntireLaurent
end Lib.AlgebraicGeometry.Degeneration
