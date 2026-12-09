module

public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-! # Taylor Shift, Gauss Valuation, and Leading-Polynomial Substitution for Bivariate Series -/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

universe u

section BivBoundedAndShift
variable {K : Type u} [Field K]
/-- Uniform lower bound on the `t`-order of all `a^α`-coefficients of `S ∈ K((t))⟦a⟧`. -/
def HasBoundedTOrder (S : PowerSeries (LaurentSeries K)) : Prop := ∃ B : ℤ, ∀ α : ℕ, ∀ β < B, (S.coeff α).coeff β = 0
lemma hasBoundedTOrder_zero : HasBoundedTOrder (0 : PowerSeries (LaurentSeries K)) := ⟨0, fun _ _ _ ↦ by simp⟩
lemma hasBoundedTOrder_C (x : LaurentSeries K) : HasBoundedTOrder (PowerSeries.C x) :=
  ⟨x.order, fun α β hβ ↦ by by_cases hα : α = 0 <;> simp [PowerSeries.coeff_C, hα, HahnSeries.coeff_eq_zero_of_lt_order hβ]⟩
lemma hasBoundedTOrder_one : HasBoundedTOrder (1 : PowerSeries (LaurentSeries K)) := by simpa using hasBoundedTOrder_C (1 : LaurentSeries K)
lemma hasBoundedTOrder_X : HasBoundedTOrder (PowerSeries.X : PowerSeries (LaurentSeries K)) :=
  ⟨0, fun α β hβ ↦ by by_cases hα : α = 1 <;> simp [PowerSeries.coeff_X, HahnSeries.coeff_one, hα, ne_of_lt hβ]⟩
lemma HasBoundedTOrder.add {S₁ S₂ : PowerSeries (LaurentSeries K)} (h₁ : HasBoundedTOrder S₁) (h₂ : HasBoundedTOrder S₂) : HasBoundedTOrder (S₁ + S₂) :=
  let ⟨B₁, hB₁⟩ := h₁; let ⟨B₂, hB₂⟩ := h₂; ⟨min B₁ B₂, fun α β hβ ↦ by simp [hB₁ α β (lt_of_lt_of_le hβ (min_le_left _ _)), hB₂ α β (lt_of_lt_of_le hβ (min_le_right _ _))]⟩
lemma HasBoundedTOrder.neg {S : PowerSeries (LaurentSeries K)} (h : HasBoundedTOrder S) : HasBoundedTOrder (-S) :=
  let ⟨B, hB⟩ := h; ⟨B, fun α β hβ ↦ by simp [hB α β hβ]⟩
lemma coeff_mul_eq_zero_of_lt {S₁ S₂ : PowerSeries (LaurentSeries K)} {B₁ B₂ : ℤ}
    (hB₁ : ∀ α β, β < B₁ → (S₁.coeff α).coeff β = 0) (hB₂ : ∀ α β, β < B₂ → (S₂.coeff α).coeff β = 0)
    (α : ℕ) {β : ℤ} (hβ : β < B₁ + B₂) : ((S₁ * S₂).coeff α).coeff β = 0 := by
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]; refine Finset.sum_eq_zero fun ab _ ↦ ?_; rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_; obtain ⟨hi, hj, hsum⟩ := Finset.mem_antidiagonal.mp hij
  have : B₁ ≤ ij.1 := not_lt.mp fun hlt ↦ hi (hB₁ ab.1 ij.1 hlt); have : B₂ ≤ ij.2 := not_lt.mp fun hlt ↦ hj (hB₂ ab.2 ij.2 hlt); omega
lemma HasBoundedTOrder.mul {S₁ S₂ : PowerSeries (LaurentSeries K)} (h₁ : HasBoundedTOrder S₁) (h₂ : HasBoundedTOrder S₂) : HasBoundedTOrder (S₁ * S₂) :=
  let ⟨B₁, hB₁⟩ := h₁; let ⟨B₂, hB₂⟩ := h₂; ⟨B₁ + B₂, fun α _ hβ ↦ coeff_mul_eq_zero_of_lt hB₁ hB₂ α hβ⟩
lemma HasBoundedTOrder.pow {S : PowerSeries (LaurentSeries K)} (h : HasBoundedTOrder S) (n : ℕ) : HasBoundedTOrder (S ^ n) := by
  induction n with | zero => exact hasBoundedTOrder_one | succ n ih => rw [pow_succ]; exact ih.mul h
/-- The `K`-subalgebra of `K((t))⟦a⟧` consisting of series with uniformly bounded `t`-order. -/
def BivBounded (K : Type u) [Field K] : Subalgebra K (PowerSeries (LaurentSeries K)) where
  carrier := { S | HasBoundedTOrder S }; mul_mem' := HasBoundedTOrder.mul; one_mem' := hasBoundedTOrder_one
  add_mem' := HasBoundedTOrder.add; zero_mem' := hasBoundedTOrder_zero
  algebraMap_mem' c := by rw [PowerSeries.algebraMap_apply]; exact hasBoundedTOrder_C _
/-- Constant embedding `K((t)) →ₐ[K] BivBounded K` sending `x ↦ C x`. -/
def laurentCBounded (K : Type u) [Field K] : LaurentSeries K →ₐ[K] BivBounded K where
  toFun x := ⟨PowerSeries.C x, hasBoundedTOrder_C x⟩; map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _); commutes' _ := Subtype.ext (PowerSeries.algebraMap_apply ..).symm
/-- Coefficient `a^α` of the formal shift `x((1 + a) * t)`. -/
def laurentShiftCoeff (x : LaurentSeries K) (α : ℕ) : LaurentSeries K :=
  ⟨fun n : ℤ ↦ ((Ring.choose n α : ℤ) : K) * x.coeff n, x.isPWO_support'.mono fun _ hn ↦ right_ne_zero_of_mul (Function.mem_support.mp hn)⟩

/-- Formal Taylor/Hasse shift `t ↦ (1 + a) * t` as a `K`-algebra hom `K((t)) →ₐ[K] K((t))⟦a⟧`. -/
def laurentShift (K : Type u) [Field K] : LaurentSeries K →ₐ[K] PowerSeries (LaurentSeries K) where
  toFun x := PowerSeries.mk (laurentShiftCoeff x)
  map_one' := by
    ext α n; rw [PowerSeries.coeff_mk]; change ((Ring.choose n α : ℤ) : K) * (1 : LaurentSeries K).coeff n = _
    by_cases hn : n = 0 <;> by_cases hα : α = 0 <;> simp [hn, hα, HahnSeries.coeff_one, PowerSeries.coeff_one, Ring.choose_zero_ite]
  map_mul' x y := by
    ext α n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    change ((Ring.choose n α : ℤ) : K) * (x * y).coeff n = _; rw [HahnSeries.coeff_mul, Finset.mul_sum]
    have hsub : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal α, (PowerSeries.coeff ab.1 (PowerSeries.mk (laurentShiftCoeff x)) *
          PowerSeries.coeff ab.2 (PowerSeries.mk (laurentShiftCoeff y))).coeff n =
        ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support n, (((Ring.choose ij.1 ab.1 : ℤ) : K) * x.coeff ij.1) * (((Ring.choose ij.2 ab.2 : ℤ) : K) * y.coeff ij.2) := fun ab _ ↦ by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, HahnSeries.coeff_mul]
      refine Finset.sum_subset (fun ij hij ↦ let ⟨h1, h2, hs⟩ := Finset.mem_antidiagonal.mp hij; Finset.mem_antidiagonal.mpr ⟨right_ne_zero_of_mul h1, right_ne_zero_of_mul h2, hs⟩) fun ij hij hnot ↦ ?_
      by_contra hne; exact hnot (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, (Finset.mem_antidiagonal.mp hij).2.2⟩)
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hij).2.2, Ring.add_choose_eq α (Commute.all ij.1 ij.2), Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ab _ ↦ by push_cast; ring
  map_zero' := by ext α n; simp [laurentShiftCoeff]
  map_add' x y := by ext α n; rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]; simp [laurentShiftCoeff, mul_add]
  commutes' c := by
    ext α n; rw [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply]; change ((Ring.choose n α : ℤ) : K) * (algebraMap K (LaurentSeries K) c).coeff n = _
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hn : n = 0 <;> by_cases hα : α = 0 <;> simp [hn, hα, PowerSeries.coeff_C, Ring.choose_zero_ite]

@[simp] theorem laurentShift_coeff (x : LaurentSeries K) (α : ℕ) (n : ℤ) :
    ((laurentShift K x).coeff α).coeff n = ((Ring.choose n α : ℤ) : K) * x.coeff n := by simp [laurentShift, laurentShiftCoeff]
@[simp] theorem laurentShift_constantCoeff (x : LaurentSeries K) : (laurentShift K x).constantCoeff = x := by
  ext n; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, laurentShift_coeff]; simp
theorem laurentShift_single_one : laurentShift K (HahnSeries.single 1 1) = PowerSeries.C (HahnSeries.single 1 1) * (1 + PowerSeries.X) := by
  ext α n; rw [laurentShift_coeff, mul_add, mul_one, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases α with _ | _ | α
  · simp [HahnSeries.coeff_single]
  · by_cases hn : n = 1 <;> simp [hn]
  · have hc : Ring.choose (1 : ℤ) (α + 2) = 0 := by change Ring.choose ((1 : ℕ) : ℤ) (α + 2) = 0; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]; rfl
    by_cases hn : n = 1 <;> simp [hn, hc]
theorem hasBoundedTOrder_laurentShift (x : LaurentSeries K) : HasBoundedTOrder (laurentShift K x) :=
  ⟨x.order, fun α β hβ ↦ by rw [laurentShift_coeff, HahnSeries.coeff_eq_zero_of_lt_order hβ, mul_zero]⟩

/-- `laurentShift` bundled into `BivBounded K`. -/
def laurentShiftBounded (K : Type u) [Field K] : LaurentSeries K →ₐ[K] BivBounded K where
  toFun x := ⟨laurentShift K x, hasBoundedTOrder_laurentShift x⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' _ := Subtype.ext (AlgHom.commutes _ _)

end BivBoundedAndShift

section GaussValuation

variable {K : Type u} [Field K]

lemma exists_minTOrder {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) :
    ∃ β₀ : ℤ, (∃ α : ℕ, (S.coeff α).coeff β₀ ≠ 0) ∧ ∀ α : ℕ, ∀ β < β₀, (S.coeff α).coeff β = 0 := by
  obtain ⟨B, hB⟩ := hS
  have hex : ∃ k : ℕ, ∃ α : ℕ, (S.coeff α).coeff (B + k) ≠ 0 := by
    by_contra! hall; refine h0 ?_; ext α β; simp only [map_zero, HahnSeries.coeff_zero]
    by_cases hlt : β < B; · exact hB α β hlt
    · have : B ≤ β := not_lt.mp hlt; convert hall (β - B).toNat α using 2; omega
  refine ⟨B + Nat.find hex, Nat.find_spec hex, fun α β hβ ↦ ?_⟩
  by_cases hlt : β < B; · exact hB α β hlt
  · have : B ≤ β := not_lt.mp hlt; by_contra hne
    exact Nat.find_min hex (show (β - B).toNat < Nat.find hex by omega) ⟨α, by convert hne using 2; omega⟩

/-- Minimum `t`-order among all nonzero terms of `S ∈ BivBounded K` (or `0` otherwise). -/
def minTOrder (S : PowerSeries (LaurentSeries K)) : ℤ := if h : HasBoundedTOrder S ∧ S ≠ 0 then Classical.choose (exists_minTOrder h.1 h.2) else 0
theorem exists_coeff_minTOrder_ne_zero {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) : ∃ α : ℕ, (S.coeff α).coeff (minTOrder S) ≠ 0 := by
  rw [minTOrder, dite_eq_left ⟨hS, h0⟩]; exact (Classical.choose_spec (exists_minTOrder hS h0)).1
theorem coeff_eq_zero_of_lt_minTOrder {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) (α : ℕ) {β : ℤ} (hβ : β < minTOrder S) : (S.coeff α).coeff β = 0 := by
  rw [minTOrder, dite_eq_left ⟨hS, h0⟩] at hβ; exact (Classical.choose_spec (exists_minTOrder hS h0)).2 α β hβ
theorem minTOrder_le_of_coeff_ne_zero {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) {α : ℕ} {β : ℤ} (h : (S.coeff α).coeff β ≠ 0) : minTOrder S ≤ β :=
  not_lt.mp fun hlt ↦ h (coeff_eq_zero_of_lt_minTOrder hS (fun hS0 ↦ h (by simp [hS0])) α hlt)

/-- Finite candidate set of `(α, β)` pairs achieving `gaussVal S w` on all of `(0, ∞)`. -/
def supportCand (S : PowerSeries (LaurentSeries K)) : Finset (ℕ × ℤ) :=
  if h : HasBoundedTOrder S ∧ S ≠ 0 then ((Finset.range (Nat.find (exists_coeff_minTOrder_ne_zero h.1 h.2) + 1)).filter fun α ↦ S.coeff α ≠ 0).image fun α ↦ (α, (S.coeff α).order) else ∅

theorem supportCand_nonempty {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) : (supportCand S).Nonempty := by
  let α₀ := Nat.find (exists_coeff_minTOrder_ne_zero hS h0); have hα₀ : (S.coeff α₀).coeff (minTOrder S) ≠ 0 := Nat.find_spec (exists_coeff_minTOrder_ne_zero hS h0)
  refine ⟨(α₀, (S.coeff α₀).order), ?_⟩; rw [supportCand, dite_eq_left ⟨hS, h0⟩]
  exact Finset.mem_image.mpr ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), fun h ↦ hα₀ (by simp [h])⟩, rfl⟩

theorem mem_supportCand_coeff_ne_zero {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) {p : ℕ × ℤ} (hp : p ∈ supportCand S) : (S.coeff p.1).coeff p.2 ≠ 0 := by
  rw [supportCand, dite_eq_left ⟨hS, h0⟩] at hp; obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
  exact HahnSeries.coeff_order_eq_zero.not.mpr (Finset.mem_filter.mp hα).2

theorem exists_mem_supportCand_le {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) {w : ℚ} (hw : 0 < w) {α : ℕ} {β : ℤ} (h : (S.coeff α).coeff β ≠ 0) :
    ∃ p ∈ supportCand S, (p.1 : ℚ) * w + (p.2 : ℚ) ≤ (α : ℚ) * w + (β : ℚ) := by
  have h0 : S ≠ 0 := fun hS0 ↦ h (by simp [hS0]); let α₀ := Nat.find (exists_coeff_minTOrder_ne_zero hS h0)
  have hα₀ : (S.coeff α₀).coeff (minTOrder S) ≠ 0 := Nat.find_spec (exists_coeff_minTOrder_ne_zero hS h0)
  by_cases hle : α ≤ α₀
  · refine ⟨(α, (S.coeff α).order), ?_, by dsimp only; gcongr; exact Int.cast_le.mpr (HahnSeries.order_le_of_coeff_ne_zero h)⟩
    rw [supportCand, dite_eq_left ⟨hS, h0⟩]; exact Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), fun h' ↦ h (by simp [h'])⟩, rfl⟩
  · have hord : (S.coeff α₀).order = minTOrder S := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hα₀) (minTOrder_le_of_coeff_ne_zero hS (HahnSeries.coeff_order_eq_zero.not.mpr fun h' ↦ hα₀ (by simp [h'])))
    refine ⟨(α₀, minTOrder S), ?_, ?_⟩
    · rw [supportCand, dite_eq_left ⟨hS, h0⟩]; exact Finset.mem_image.mpr ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), fun h' ↦ hα₀ (by simp [h'])⟩, by rw [hord]⟩
    · dsimp only; have : (α₀ : ℚ) * w ≤ (α : ℚ) * w := by gcongr; exact_mod_cast le_of_not_ge hle
      have : (minTOrder S : ℚ) ≤ β := Int.cast_le.mpr (minTOrder_le_of_coeff_ne_zero hS h); linarith

/-- Gauss valuation of `S ∈ BivBounded K` at positive rational slope `w : ℚ`. -/
def gaussVal (S : PowerSeries (LaurentSeries K)) (w : ℚ) : WithTop ℚ :=
  if h : HasBoundedTOrder S ∧ S ≠ 0 then (((supportCand S).inf' (supportCand_nonempty h.1 h.2) fun p ↦ (p.1 : ℚ) * w + (p.2 : ℚ)) : ℚ) else ⊤

@[simp] theorem gaussVal_zero (w : ℚ) : gaussVal (0 : PowerSeries (LaurentSeries K)) w = ⊤ := by simp [gaussVal]
theorem gaussVal_eq_top_iff {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (w : ℚ) : gaussVal S w = ⊤ ↔ S = 0 := by
  by_cases h0 : S = 0; · simp [h0]
  · rw [gaussVal, dite_eq_left ⟨hS, h0⟩]; exact iff_of_false WithTop.coe_ne_top h0
theorem gaussVal_le_of_coeff_ne_zero {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) {w : ℚ} (hw : 0 < w) {α : ℕ} {β : ℤ} (h : (S.coeff α).coeff β ≠ 0) :
    gaussVal S w ≤ ((α : ℚ) * w + (β : ℚ) : ℚ) := by
  have h0 : S ≠ 0 := fun hS0 ↦ h (by simp [hS0]); obtain ⟨p, hp, hle⟩ := exists_mem_supportCand_le hS hw h
  rw [gaussVal, dite_eq_left ⟨hS, h0⟩, WithTop.coe_le_coe]; exact le_trans (Finset.inf'_le _ hp) hle
theorem exists_coeff_eq_gaussVal {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) (w : ℚ) :
    ∃ α : ℕ, ∃ β : ℤ, (S.coeff α).coeff β ≠ 0 ∧ gaussVal S w = ((α : ℚ) * w + (β : ℚ) : ℚ) := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (supportCand_nonempty hS h0) (fun p ↦ (p.1 : ℚ) * w + (p.2 : ℚ))
  exact ⟨p.1, p.2, mem_supportCand_coeff_ne_zero hS h0 hp, by rw [gaussVal, dite_eq_left ⟨hS, h0⟩, hpeq]⟩
theorem finite_support_weight_le {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) {w : ℚ} (hw : 0 < w) (M : ℚ) :
    { p : ℕ × ℤ | (S.coeff p.1).coeff p.2 ≠ 0 ∧ (p.1 : ℚ) * w + (p.2 : ℚ) ≤ M }.Finite := by
  obtain ⟨B, hB⟩ := hS; refine ((Finset.range (Int.toNat ⌈(M - (B : ℚ)) / w⌉ + 1)) ×ˢ (Finset.Icc B ⌈M⌉)).finite_toSet.subset fun ⟨α, β⟩ ⟨hne, hle⟩ ↦ ?_
  dsimp only at hne hle; have hβB : B ≤ β := not_lt.mp fun hlt ↦ hne (hB α β hlt)
  have hα : (α : ℤ) ≤ ⌈(M - (B : ℚ)) / w⌉ := Int.cast_le (R := ℚ).mp (by simpa using le_trans ((le_div_iff₀ hw).mpr (by linarith [show (B : ℚ) ≤ β from Int.cast_le.mpr hβB])) (Int.le_ceil _))
  have hβU : β ≤ ⌈M⌉ := Int.cast_le (R := ℚ).mp (le_trans (by nlinarith [show (0 : ℚ) ≤ (α : ℚ) * w by positivity]) (Int.le_ceil M))
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hβB, hβU⟩⟩)
theorem gaussVal_add_ge {S₁ S₂ : PowerSeries (LaurentSeries K)} (h₁ : HasBoundedTOrder S₁) (h₂ : HasBoundedTOrder S₂) {w : ℚ} (hw : 0 < w) :
    min (gaussVal S₁ w) (gaussVal S₂ w) ≤ gaussVal (S₁ + S₂) w := by
  by_cases h0 : S₁ + S₂ = 0; · simp [h0]
  · obtain ⟨α, β, hne, heq⟩ := exists_coeff_eq_gaussVal (h₁.add h₂) h0 w; rw [heq]; simp only [map_add, HahnSeries.coeff_add] at hne
    by_cases h1 : (S₁.coeff α).coeff β ≠ 0
    · exact le_trans (min_le_left _ _) (gaussVal_le_of_coeff_ne_zero h₁ hw h1)
    · push Not at h1; rw [h1, zero_add] at hne; exact le_trans (min_le_right _ _) (gaussVal_le_of_coeff_ne_zero h₂ hw hne)
/-- Piecewise-linearity: on `(0, ∞)`, `gaussVal S` is the minimum of finitely many affine functions. -/
theorem gaussVal_eq_finset_inf {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) (h0 : S ≠ 0) :
    ∃ F : Finset (ℕ × ℤ), ∃ hF : F.Nonempty, ∀ w : ℚ, 0 < w → gaussVal S w = ((F.inf' hF fun p ↦ (p.1 : ℚ) * w + (p.2 : ℚ)) : ℚ) :=
  ⟨supportCand S, supportCand_nonempty hS h0, fun w _ ↦ by rw [gaussVal, dite_eq_left ⟨hS, h0⟩]⟩

end GaussValuation

section LeadingPolySubstitution

variable {K : Type u} [Field K]

/-- Weight-`d` polynomial slice `∑_{α r + β s = d} c_{α,β} X^α ∈ K[X]` of `S ∈ BivBounded K`. -/
def weightPoly (S : BivBounded K) (r s : ℕ) (d : ℤ) : Polynomial K :=
  ∑ᶠ α : ℕ, if (s : ℤ) ∣ (d - (α : ℤ) * r) then Polynomial.C ((S.val.coeff α).coeff ((d - (α : ℤ) * r) / s)) * Polynomial.X ^ α else 0

private lemma weightPoly_term_eq_zero_of_gt {S : BivBounded K} {B : ℤ} (hB : ∀ α β, β < B → (S.val.coeff α).coeff β = 0)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {d : ℤ} {α : ℕ} (hα : Int.toNat (d - B * s) < α) (hdvd : (s : ℤ) ∣ (d - (α : ℤ) * r)) :
    (S.val.coeff α).coeff ((d - (α : ℤ) * r) / s) = 0 := by
  obtain ⟨q, hq⟩ := hdvd; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
  have har : (α : ℤ) ≤ (α : ℤ) * r := le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  refine hB α q (lt_of_not_ge fun hge ↦ ?_); have : B * s ≤ s * q := by rw [mul_comm (s : ℤ) q]; exact mul_le_mul_of_nonneg_right hge (by omega)
  omega

lemma weightPoly_eq_sum {S : BivBounded K} {B : ℤ} (hB : ∀ α β, β < B → (S.val.coeff α).coeff β = 0)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (d : ℤ) :
    weightPoly S r s d = ∑ α ∈ Finset.range (Int.toNat (d - B * s) + 1),
      if (s : ℤ) ∣ (d - (α : ℤ) * r) then Polynomial.C ((S.val.coeff α).coeff ((d - (α : ℤ) * r) / s)) * Polynomial.X ^ α else 0 := by
  refine finsum_eq_sum_of_support_subset _ fun α hα ↦ ?_; rw [Function.mem_support] at hα
  refine Finset.mem_coe.mpr (Finset.mem_range.mpr (not_le.mp fun hge ↦ hα ?_))
  split_ifs with hdvd; · rw [weightPoly_term_eq_zero_of_gt hB hr hs (by omega) hdvd, map_zero, zero_mul]
  · rfl

theorem weightPoly_coeff (S : BivBounded K) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (d : ℤ) (α : ℕ) :
    (weightPoly S r s d).coeff α = if (s : ℤ) ∣ (d - (α : ℤ) * r) then (S.val.coeff α).coeff ((d - (α : ℤ) * r) / s) else 0 := by
  obtain ⟨B, hB⟩ := S.property; rw [weightPoly_eq_sum hB hr hs d]; change Polynomial.lcoeff K α (∑ _ ∈ _, _) = _; rw [map_sum]
  by_cases hα : α < Int.toNat (d - B * s) + 1
  · rw [Finset.sum_eq_single α]
    · split_ifs <;> simp [Polynomial.lcoeff_apply]
    · intro k _ hk; split_ifs <;> simp [Polynomial.lcoeff_apply, hk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hα) h
  · rw [Finset.sum_eq_zero fun k hk ↦ by split_ifs <;> simp [Polynomial.lcoeff_apply, show α ≠ k by have := Finset.mem_range.mp hk; omega]]
    split_ifs with hdvd; · exact (weightPoly_term_eq_zero_of_gt hB hr hs (by omega) hdvd).symm
    · rfl

lemma weightPoly_eq_zero_of_lt_bound {S : BivBounded K} {B : ℤ} (hB : ∀ α β, β < B → (S.val.coeff α).coeff β = 0)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {d : ℤ} (hd : d < B * s) : weightPoly S r s d = 0 := by
  ext α; rw [weightPoly_coeff S hr hs d α, Polynomial.coeff_zero]; split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
    have hnn : (0 : ℤ) ≤ (α : ℤ) * r := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    refine hB α q (lt_of_not_ge fun hge ↦ ?_); have : B * s ≤ s * q := by rw [mul_comm (s : ℤ) q]; exact mul_le_mul_of_nonneg_right hge (by omega)
    omega
  · rfl

private lemma hahn_coeff_mul_eq_Icc {R : Type*} [CommRing R] {f g : LaurentSeries R} {B₁ B₂ : ℤ}
    (h₁ : ∀ n < B₁, f.coeff n = 0) (h₂ : ∀ n < B₂, g.coeff n = 0) (m : ℤ) :
    (f * g).coeff m = ∑ i ∈ Finset.Icc B₁ (m - B₂), f.coeff i * g.coeff (m - i) := by
  rw [HahnSeries.coeff_mul, ← Finset.sum_image (g := fun i ↦ (i, m - i)) (f := fun ij ↦ f.coeff ij.1 * g.coeff ij.2) (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  refine Finset.sum_subset (fun ij hij ↦ ?_) fun ij hmem hnot ↦ ?_
  · obtain ⟨hf, hg, hs⟩ := Finset.mem_antidiagonal.mp hij
    exact Finset.mem_image.mpr ⟨ij.1, Finset.mem_Icc.mpr ⟨not_lt.mp fun h ↦ hf (h₁ _ h), by have := not_lt.mp fun h ↦ hg (h₂ _ h); omega⟩, Prod.ext rfl (by omega)⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem; simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, add_sub_cancel, and_true, not_and_or, not_not] at hnot
    rcases hnot with h | h <;> simp [h]

/-- Substitution `t ↦ u^s`, `a ↦ X * u^r` as a `K`-algebra hom `BivBounded K →ₐ[K] (K[X])((u))`. -/
def substLead (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : BivBounded K →ₐ[K] LaurentSeries (Polynomial K) where
  toFun S := HahnSeries.ofSuppBddBelow (fun d ↦ weightPoly S r s d) <|
    let ⟨B, hB⟩ := S.property; ⟨B * s, fun d hd ↦ not_lt.mp fun hlt ↦ hd (weightPoly_eq_zero_of_lt_bound hB hr hs hlt)⟩
  map_one' := by
    ext d α; simp only [HahnSeries.ofSuppBddBelow, weightPoly_coeff _ hr hs]
    by_cases hα : α = 0 <;> by_cases hd : d = 0 <;> simp [hα, hd, PowerSeries.coeff_one, HahnSeries.coeff_one, Polynomial.coeff_one]
    rintro ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]; exact fun h0 ↦ hd (by simp [h0] at hq; exact hq)
  map_mul' S₁ S₂ := by
    have ⟨B₁, hB₁⟩ : HasBoundedTOrder S₁.val := S₁.property; have ⟨B₂, hB₂⟩ : HasBoundedTOrder S₂.val := S₂.property
    ext m α; simp only [HahnSeries.ofSuppBddBelow]
    rw [hahn_coeff_mul_eq_Icc (B₁ := B₁ * s) (B₂ := B₂ * s) (fun _ h ↦ weightPoly_eq_zero_of_lt_bound hB₁ hr hs h) (fun _ h ↦ weightPoly_eq_zero_of_lt_bound hB₂ hr hs h)]
    change (weightPoly (S₁ * S₂) r s m).coeff α = Polynomial.lcoeff K α (∑ _ ∈ _, _); rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_mul, weightPoly_coeff _ hr hs]; rw [Finset.sum_comm]
    by_cases hdvd : (s : ℤ) ∣ (m - (α : ℤ) * r)
    · rw [ite_eq_left hdvd, Subalgebra.coe_mul, PowerSeries.coeff_mul, HahnSeries.coeff_sum]; refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' : ab.1 + ab.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      let q := (m - (α : ℤ) * r) / s; obtain ⟨q0, hq0⟩ := hdvd; have hqs : q * s = m - (α : ℤ) * r := by simp only [q]; rw [hq0, Int.mul_ediv_cancel_left _ (by omega), mul_comm]
      rw [hahn_coeff_mul_eq_Icc (B₁ := B₁) (B₂ := B₂) (fun _ h ↦ hB₁ ab.1 _ h) (fun _ h ↦ hB₂ ab.2 _ h)]
      let F := (Finset.Icc (B₁ * s) (m - B₂ * s)).filter fun i ↦ (s : ℤ) ∣ (i - (ab.1 : ℤ) * r) ∧ B₁ ≤ (i - (ab.1 : ℤ) * r) / s ∧ (i - (ab.1 : ℤ) * r) / s ≤ q - B₂
      have hRF : (∑ i ∈ Finset.Icc (B₁ * s) (m - B₂ * s), (if (s : ℤ) ∣ (i - (ab.1 : ℤ) * r) then (S₁.val.coeff ab.1).coeff ((i - (ab.1 : ℤ) * r) / s) else 0) *
          (if (s : ℤ) ∣ (m - i - (ab.2 : ℤ) * r) then (S₂.val.coeff ab.2).coeff ((m - i - (ab.2 : ℤ) * r) / s) else 0)) =
          ∑ i ∈ F, (S₁.val.coeff ab.1).coeff ((i - (ab.1 : ℤ) * r) / s) * (S₂.val.coeff ab.2).coeff ((m - i - (ab.2 : ℤ) * r) / s) := by
        rw [← Finset.sum_subset (s₁ := F) (fun _ hi ↦ (Finset.mem_filter.mp hi).1)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_; obtain ⟨h1, _, _⟩ := (Finset.mem_filter.mp hi).2
          have h2 : (s : ℤ) ∣ (m - i - (ab.2 : ℤ) * r) := let ⟨k, hk⟩ := h1; ⟨q - k, by push_cast [← hab'] at hqs; linarith⟩
          rw [ite_eq_left h1, ite_eq_left h2]
        · intro i hi hnot; split_ifs with h1 h2
          · by_contra hne; obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
            have hB1' : B₁ ≤ k₁ := not_lt.mp fun hlt ↦ left_ne_zero_of_mul hne (by rw [hk₁, Int.mul_ediv_cancel_left _ (by omega)]; exact hB₁ ab.1 _ hlt)
            have hB2' : B₂ ≤ k₂ := not_lt.mp fun hlt ↦ right_ne_zero_of_mul hne (by rw [hk₂, Int.mul_ediv_cancel_left _ (by omega)]; exact hB₂ ab.2 _ hlt)
            have hqeq : k₁ + k₂ = q := mul_right_cancel₀ (by omega : (s : ℤ) ≠ 0) (by push_cast [← hab'] at hqs; linarith)
            exact hnot (Finset.mem_filter.mpr ⟨hi, ⟨⟨k₁, hk₁⟩, by rw [hk₁, Int.mul_ediv_cancel_left _ (by omega)]; exact hB1', by rw [hk₁, Int.mul_ediv_cancel_left _ (by omega)]; omega⟩⟩)
          all_goals simp
      rw [hRF]; refine Finset.sum_nbij' (fun β₁ ↦ β₁ * s + (ab.1 : ℤ) * r) (fun i ↦ (i - (ab.1 : ℤ) * r) / s) (fun β₁ hβ₁ ↦ ?_) (fun i hi ↦ ?_) (fun β₁ _ ↦ ?_) (fun i hi ↦ ?_) (fun β₁ _ ↦ ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hβ₁
        have hnn1 : (0 : ℤ) ≤ (ab.1 : ℤ) * r := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hnn2 : (0 : ℤ) ≤ (ab.2 : ℤ) * r := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hm1 : B₁ * s ≤ β₁ * s := mul_le_mul_of_nonneg_right h1 (by omega); have hm2 : B₂ * s ≤ (q - β₁) * s := mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hqeq : β₁ * s + (ab.1 : ℤ) * r + (q - β₁) * s + (ab.2 : ℤ) * r = m := by push_cast [← hab'] at hqs; linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨β₁, by ring⟩, ?_, ?_⟩ <;> [rw [add_sub_cancel_right, mul_comm β₁ s, Int.mul_ediv_cancel_left _ (by omega)]; rw [add_sub_cancel_right, mul_comm β₁ s, Int.mul_ediv_cancel_left _ (by omega)]] <;> assumption
      · exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2.2
      · rw [add_sub_cancel_right, mul_comm β₁ s, Int.mul_ediv_cancel_left _ (by omega)]
      · obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2.1; rw [hk, Int.mul_ediv_cancel_left _ (by omega)]; linarith
      · rw [add_sub_cancel_right, mul_comm β₁ s, Int.mul_ediv_cancel_left _ (by omega)]
        congr 2; rw [show m - ((s : ℤ) * β₁ + (ab.1 : ℤ) * r) - (ab.2 : ℤ) * r = (s : ℤ) * (q - β₁) by push_cast [← hab'] at hqs; linarith, Int.mul_ediv_cancel_left _ (by omega)]
    · rw [ite_eq_right hdvd]; symm; refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2; have hab' : ab.1 + ab.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        exact hdvd ⟨k₁ + k₂, by push_cast [← hab']; linarith⟩
      all_goals simp
  map_zero' := by ext d α; simp [HahnSeries.ofSuppBddBelow, weightPoly_coeff _ hr hs]
  map_add' S₁ S₂ := by ext d α; simp only [HahnSeries.ofSuppBddBelow, Subalgebra.coe_add, HahnSeries.coeff_add, Polynomial.coeff_add, weightPoly_coeff _ hr hs]; split_ifs <;> simp
  commutes' k := by
    ext d α; simp only [HahnSeries.ofSuppBddBelow, Subalgebra.coe_algebraMap, weightPoly_coeff _ hr hs]
    rw [PowerSeries.algebraMap_apply, LaurentSeries.algebraMap_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hα : α = 0 <;> by_cases hd : d = 0 <;> simp [hα, hd, PowerSeries.coeff_C, HahnSeries.coeff_single, Polynomial.coeff_C]
    rintro ⟨q, hq⟩ h0; rw [hq, Int.mul_ediv_cancel_left _ (by omega)] at h0; exact absurd (by simp [h0] at hq; exact hq) hd

@[simp] lemma substLead_coeff (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (S : BivBounded K) (d : ℤ) : (substLead r s hr hs S).coeff d = weightPoly S r s d := rfl
theorem substLead_X (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : substLead r s hr hs ⟨PowerSeries.X, hasBoundedTOrder_X (K := K)⟩ = HahnSeries.single (r : ℤ) Polynomial.X := by
  ext d α; rw [substLead_coeff, weightPoly_coeff _ hr hs, HahnSeries.coeff_single]
  by_cases hα : α = 1 <;> by_cases hd : d = r <;> simp [hα, hd, PowerSeries.coeff_X, HahnSeries.coeff_one, Polynomial.coeff_X, eq_comm]
  rintro ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]; exact fun h0 ↦ hd (by simp [h0] at hq; omega)
theorem substLead_single_one (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : substLead r s hr hs (laurentCBounded K (HahnSeries.single 1 1)) = HahnSeries.single (s : ℤ) 1 := by
  ext d α; rw [substLead_coeff, weightPoly_coeff _ hr hs, HahnSeries.coeff_single]
  by_cases hα : α = 0 <;> by_cases hd : d = s <;> simp [hα, hd, laurentCBounded, PowerSeries.coeff_C, HahnSeries.coeff_single, Polynomial.coeff_one]
  · rw [Int.ediv_self (by omega)]
  · rintro ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]; exact fun h1 ↦ hd (by rw [h1, mul_one] at hq; exact hq)

theorem substLead_coeff_eq_zero_of_lt (S : BivBounded K) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {d : ℤ}
    (hd : (((d : ℚ) / (s : ℚ) : ℚ) : WithTop ℚ) ≤ gaussVal S.val ((r : ℚ) / (s : ℚ))) {m : ℤ} (hm : m < d) : (substLead r s hr hs S).coeff m = 0 := by
  ext α; rw [substLead_coeff, weightPoly_coeff _ hr hs, Polynomial.coeff_zero]; split_ifs with hdvd
  · by_contra hne; have hgv := WithTop.coe_le_coe.mp (le_trans hd (gaussVal_le_of_coeff_ne_zero S.property (by positivity) hne))
    obtain ⟨q, hq⟩ := hdvd; rw [hq, Int.mul_ediv_cancel_left _ (by omega)] at hgv
    have hs0 : (s : ℚ) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hgv (show (0 : ℚ) ≤ s by positivity)
    rw [div_mul_cancel₀ _ hs0, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs0] at hmul
    have hm_eq : (m : ℚ) = (α : ℚ) * r + q * s := by exact_mod_cast (by linarith : m = (α : ℤ) * r + q * s)
    linarith [show (m : ℚ) < d from Int.cast_lt.mpr hm]
  · rfl

/-- **Leading-Polynomial Substitution Lemma (`leadingPoly_subst`).** -/
theorem leadingPoly_subst (S : BivBounded K) (h0 : S.val ≠ 0) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {d : ℤ}
    (hd : gaussVal S.val ((r : ℚ) / (s : ℚ)) = (((d : ℚ) / (s : ℚ) : ℚ) : WithTop ℚ)) :
    (substLead r s hr hs S).order = d ∧ weightPoly S r s d ≠ 0 ∧
      ∀ α : ℕ, (weightPoly S r s d).coeff α = if (s : ℤ) ∣ (d - (α : ℤ) * r) then (S.val.coeff α).coeff ((d - (α : ℤ) * r) / s) else 0 := by
  have hd_le := ge_of_eq hd; obtain ⟨α, β, hne, heq⟩ := exists_coeff_eq_gaussVal S.property h0 ((r : ℚ) / s); rw [hd, WithTop.coe_eq_coe] at heq
  have hrel : (α : ℤ) * r + β * s = d := by
    have hs0 : (s : ℚ) ≠ 0 := by positivity
    have hq := congrArg (· * (s : ℚ)) heq
    rw [div_mul_cancel₀ _ hs0, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs0] at hq; exact_mod_cast hq.symm
  have hwp_ne : weightPoly S r s d ≠ 0 := fun hz ↦ hne <| by
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff α) hz
    rw [weightPoly_coeff S hr hs d α, ite_eq_left ⟨β, by linarith⟩, show (d - (α : ℤ) * r) / s = β by rw [show d - (α : ℤ) * r = (s : ℤ) * β by linarith, Int.mul_ediv_cancel_left _ (by omega)]] at hc; exact hc
  exact ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hwp_ne) (not_lt.mp fun hlt ↦ HahnSeries.coeff_order_eq_zero.not.mpr (fun hz ↦ hwp_ne (by simp [← substLead_coeff r s hr hs, hz])) (substLead_coeff_eq_zero_of_lt S hr hs hd_le hlt)),
    hwp_ne, weightPoly_coeff S hr hs d⟩

lemma rat_eq_div_nat {w : ℚ} (hw : 0 < w) : w = (w.num.toNat : ℚ) / (w.den : ℚ) := by
  nth_rw 1 [← Rat.num_div_den w]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hw))).symm

theorem gaussVal_mul {S₁ S₂ : PowerSeries (LaurentSeries K)} (h₁ : HasBoundedTOrder S₁) (h₂ : HasBoundedTOrder S₂) {w : ℚ} (hw : 0 < w) :
    gaussVal (S₁ * S₂) w = gaussVal S₁ w + gaussVal S₂ w := by
  by_cases h10 : S₁ = 0; · simp [h10]
  by_cases h20 : S₂ = 0; · simp [h20]
  have h12 : S₁ * S₂ ≠ 0 := mul_ne_zero h10 h20
  let r := w.num.toNat; let s := w.den; have hr : 0 < r := Int.lt_toNat.mpr (Rat.num_pos.mpr hw); have hs : 0 < s := w.pos; have hw_eq : w = (r : ℚ) / s := rat_eq_div_nat hw
  obtain ⟨α₁, β₁, _, hv₁⟩ := exists_coeff_eq_gaussVal h₁ h10 w; obtain ⟨α₂, β₂, _, hv₂⟩ := exists_coeff_eq_gaussVal h₂ h20 w
  let d₁ : ℤ := (α₁ : ℤ) * r + β₁ * s; let d₂ : ℤ := (α₂ : ℤ) * r + β₂ * s
  have hd₁ : gaussVal S₁ ((r : ℚ) / s) = ((d₁ : ℚ) / s : ℚ) := by rw [← hw_eq, hv₁]; congr 1; rw [hw_eq]; field_simp [show (s : ℚ) ≠ 0 by positivity]; push_cast [d₁]; ring
  have hd₂ : gaussVal S₂ ((r : ℚ) / s) = ((d₂ : ℚ) / s : ℚ) := by rw [← hw_eq, hv₂]; congr 1; rw [hw_eq]; field_simp [show (s : ℚ) ≠ 0 by positivity]; push_cast [d₂]; ring
  have hge : gaussVal S₁ w + gaussVal S₂ w ≤ gaussVal (S₁ * S₂) w := by
    obtain ⟨α, β, hne, heq⟩ := exists_coeff_eq_gaussVal (h₁.mul h₂) h12 w; rw [heq]; rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum] at hne
    obtain ⟨ab, hab, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; rw [HahnSeries.coeff_mul] at hmul; obtain ⟨ij, hij, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
    exact le_trans (add_le_add (gaussVal_le_of_coeff_ne_zero h₁ hw (left_ne_zero_of_mul hp)) (gaussVal_le_of_coeff_ne_zero h₂ hw (right_ne_zero_of_mul hp)))
      (by rw [← WithTop.coe_add, show ((ab.1 : ℚ) * w + ij.1) + ((ab.2 : ℚ) * w + ij.2) = (α : ℚ) * w + β by rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, ← (Finset.mem_antidiagonal.mp hij).2.2]; push_cast; ring])
  refine le_antisymm ?_ hge; let B₁ : BivBounded K := ⟨S₁, h₁⟩; let B₂ : BivBounded K := ⟨S₂, h₂⟩
  have hwp1 := (leadingPoly_subst B₁ h10 hr hs hd₁).2.1; have hwp2 := (leadingPoly_subst B₂ h20 hr hs hd₂).2.1
  have hne12 : weightPoly (B₁ * B₂) r s (d₁ + d₂) ≠ 0 := by
    have hmul_wp : weightPoly (B₁ * B₂) r s (d₁ + d₂) = weightPoly B₁ r s d₁ * weightPoly B₂ r s d₂ := by
      rw [← substLead_coeff r s hr hs, map_mul, HahnSeries.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
      · rfl
      · intro ij hij hne; by_contra hp
        have : d₁ ≤ ij.1 := not_lt.mp fun hlt ↦ left_ne_zero_of_mul hp (substLead_coeff_eq_zero_of_lt B₁ hr hs (ge_of_eq hd₁) hlt)
        have : d₂ ≤ ij.2 := not_lt.mp fun hlt ↦ right_ne_zero_of_mul hp (substLead_coeff_eq_zero_of_lt B₂ hr hs (ge_of_eq hd₂) hlt)
        have := (Finset.mem_antidiagonal.mp hij).2.2; exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr ⟨hwp1, hwp2, rfl⟩) hnot
    rw [hmul_wp]; exact mul_ne_zero hwp1 hwp2
  obtain ⟨α, hα⟩ : ∃ α, (weightPoly (B₁ * B₂) r s (d₁ + d₂)).coeff α ≠ 0 := by by_contra! hall; exact hne12 (by ext α; simp [hall α])
  rw [weightPoly_coeff (B₁ * B₂) hr hs (d₁ + d₂) α] at hα; split_ifs at hα with hdvd
  · have hle := gaussVal_le_of_coeff_ne_zero (h₁.mul h₂) hw hα; rw [hw_eq, hd₁, hd₂, ← WithTop.coe_add]
    refine le_trans (by rwa [hw_eq] at hle) (le_of_eq (congrArg _ ?_)); obtain ⟨q, hq⟩ := hdvd; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
    have : (α : ℚ) * r + q * s = d₁ + d₂ := by exact_mod_cast (by linarith : (α : ℤ) * r + q * s = d₁ + d₂)
    field_simp [show (s : ℚ) ≠ 0 by positivity]; linarith
  · exact absurd rfl hα

theorem gaussVal_pow {S : PowerSeries (LaurentSeries K)} (hS : HasBoundedTOrder S) {w : ℚ} (hw : 0 < w) (n : ℕ) : gaussVal (S ^ n) w = n • gaussVal S w := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; obtain ⟨α, β, hne, heq⟩ := exists_coeff_eq_gaussVal (hasBoundedTOrder_one (K := K)) one_ne_zero w
            obtain rfl : α = 0 := by by_contra h; simp [PowerSeries.coeff_one, h] at hne
            obtain rfl : β = 0 := by by_contra h; simp [PowerSeries.coeff_one, HahnSeries.coeff_one, h] at hne
            simpa using heq
  | succ n ih => rw [pow_succ, gaussVal_mul (hS.pow n) hS hw, ih, succ_nsmul]
end LeadingPolySubstitution
end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
