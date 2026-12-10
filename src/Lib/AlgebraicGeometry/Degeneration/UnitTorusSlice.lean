module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Lib.AlgebraicGeometry.Degeneration.UnitsLaurentTate
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Coordinate Slices and Polynomial Embedding for the Unit Poly-Torus

Sets up the coordinate slice decomposition of `Polyannulus K (g + 1) (PolyannulusRadii.unit (g + 1))`
over `Polyannulus K g (PolyannulusRadii.unit g)`, the Laurent monomial embedding `unitEmbedTerm`,
the polynomial inclusion `unitPolyEmbed : A[X] →+* B`, and the distinguished polynomial set
`unitWeierstrassSet`.

## Main results

* `Lib.AlgebraicGeometry.Degeneration.isDomain_unitPolyannulus`: integral domain instance.
* `Lib.AlgebraicGeometry.Degeneration.unitSlice`, `unitEmbedTerm`, `unitPolyEmbed`: slice,
  monomial embedding, and polynomial inclusion `A[X] →+* B`.
* `Lib.AlgebraicGeometry.Degeneration.unitWeierstrassSet`: monic unit-norm polynomials with unit
  constant term of norm `1`.
-/

@[expose] public section
noncomputable section

open Filter Polynomial
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

lemma norm_sub_le_max_ultra {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] (a b : E) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

section UnitPolyannulusSlice

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "UPoly " g:max => Polyannulus K g (PolyannulusRadii.unit g)

/-- `Polyannulus K g (PolyannulusRadii.unit g)` is an integral domain. -/
instance isDomain_unitPolyannulus (g : ℕ) : IsDomain (UPoly g) := Polyannulus.isDomain_sphere

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma unit_weight {g : ℕ} (m : Fin g → ℤ) :
    polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 :=
  polyannulusWeight_one m

lemma norm_mul_unit {g : ℕ} (f h : UPoly g) : ‖f * h‖ = ‖f‖ * ‖h‖ :=
  Polyannulus.norm_mul_sphere f h

lemma norm_coeff_le_unit {g : ℕ} (f : UPoly g) (m : Fin g → ℤ) : ‖f.coeff m‖ ≤ ‖f‖ := by
  have h := Polyannulus.norm_coeff_mul_weight_le f m; rwa [unit_weight, mul_one] at h

lemma norm_le_iff_unit {g : ℕ} {f : UPoly g} {c : ℝ} : ‖f‖ ≤ c ↔ ∀ m, ‖f.coeff m‖ ≤ c := by
  simpa only [unit_weight, mul_one] using Polyannulus.norm_le_iff (f := f) (c := c)

lemma exists_norm_coeff_eq_norm_unit {g : ℕ} (f : UPoly g) : ∃ m, ‖f.coeff m‖ = ‖f‖ := by
  simpa only [unit_weight, mul_one] using Polyannulus.exists_norm_coeff_mul_weight_eq_norm f

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma tendsto_coeff_zero_unit {g : ℕ} (f : UPoly g) :
    Tendsto (fun m ↦ ‖f.coeff m‖) cofinite (𝓝 0) := by
  simpa only [unit_weight, mul_one] using f.tendsto_zero

lemma norm_inv_eq_one_unit {g : ℕ} (u : (UPoly g)ˣ) (hu : ‖(u : UPoly g)‖ = 1) :
    ‖((u⁻¹ : (UPoly g)ˣ) : UPoly g)‖ = 1 := by
  have h1 : ‖(u : UPoly g)‖ * ‖((u⁻¹ : (UPoly g)ˣ) : UPoly g)‖ = 1 := by
    rw [← norm_mul_unit, Units.mul_inv, norm_one]
  simpa [hu] using h1

section Step
variable {g : ℕ}

/-- Non-dependent `Fin.snoc` on integer multi-indices. -/
def unitSnocZ (m : Fin g → ℤ) (k : ℤ) : Fin (g + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) m k
lemma init_unitSnocZ (m : Fin g → ℤ) (k : ℤ) : Fin.init (unitSnocZ m k) = m :=
  Fin.init_snoc (α := fun _ ↦ ℤ) k m
lemma unitSnocZ_last (m : Fin g → ℤ) (k : ℤ) : unitSnocZ m k (Fin.last g) = k :=
  Fin.snoc_last (α := fun _ ↦ ℤ) k m
lemma unitSnocZ_castSucc (m : Fin g → ℤ) (k : ℤ) (i : Fin g) :
    unitSnocZ m k (Fin.castSucc i) = m i := Fin.snoc_castSucc (α := fun _ ↦ ℤ) k m i
lemma unitSnocZ_init_self (n : Fin (g + 1) → ℤ) :
    unitSnocZ (Fin.init n) (n (Fin.last g)) = n := Fin.snoc_init_self (α := fun _ ↦ ℤ) n

/-- Additive equivalence `(Fin g → ℤ) × ℤ ≃+ (Fin (g + 1) → ℤ)` via `unitSnocZ`. -/
def unitSnocAddEquiv (g : ℕ) : (Fin g → ℤ) × ℤ ≃+ (Fin (g + 1) → ℤ) where
  toFun p := unitSnocZ p.1 p.2
  invFun n := (Fin.init n, n (Fin.last g))
  left_inv p := Prod.ext (init_unitSnocZ p.1 p.2) (unitSnocZ_last p.1 p.2)
  right_inv n := unitSnocZ_init_self n
  map_add' p q := funext fun j ↦
    Fin.lastCases (by simp [unitSnocZ_last]) (fun i ↦ by simp [unitSnocZ_castSucc]) j

/-- Coefficient of `X_last ^ k` in `b : Polyannulus K (g + 1) (unit (g + 1))`. -/
def unitSlice (k : ℤ) : UPoly (g + 1) →+ UPoly g where
  toFun b := ⟨fun m ↦ b.coeff (unitSnocZ m k), by
    have hinj : Function.Injective (fun m : Fin g → ℤ ↦ unitSnocZ m k) :=
      fun m₁ m₂ h ↦ by simpa [init_unitSnocZ] using congrArg Fin.init h
    simpa only [unit_weight, mul_one, Function.comp_def] using
      (tendsto_coeff_zero_unit b).comp hinj.tendsto_cofinite⟩
  map_zero' := Polyannulus.ext fun _ ↦ rfl
  map_add' _ _ := Polyannulus.ext fun _ ↦ rfl

lemma norm_unitSlice_le (b : UPoly (g + 1)) (k : ℤ) : ‖unitSlice k b‖ ≤ ‖b‖ :=
  norm_le_iff_unit.mpr fun m ↦ norm_coeff_le_unit b (unitSnocZ m k)

lemma continuous_unitSlice (k : ℤ) : Continuous (unitSlice (K := K) (g := g) k) :=
  AddMonoidHomClass.continuous_of_bound (unitSlice k) 1 fun b ↦ by simpa using norm_unitSlice_le b k

lemma norm_le_iff_unitSlice {b : UPoly (g + 1)} {c : ℝ} :
    ‖b‖ ≤ c ↔ ∀ k : ℤ, ‖unitSlice k b‖ ≤ c := by
  refine ⟨fun h k ↦ (norm_unitSlice_le b k).trans h, fun h ↦ norm_le_iff_unit.mpr fun n ↦ ?_⟩
  rw [← unitSnocZ_init_self n]
  exact (norm_coeff_le_unit (unitSlice (n (Fin.last g)) b) (Fin.init n)).trans (h _)

lemma exists_norm_unitSlice_eq_norm (b : UPoly (g + 1)) : ∃ k : ℤ, ‖unitSlice k b‖ = ‖b‖ := by
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_norm_unit b
  refine ⟨n (Fin.last g), le_antisymm (norm_unitSlice_le b _) ?_⟩
  have hle := norm_coeff_le_unit (unitSlice (n (Fin.last g)) b) (Fin.init n)
  change ‖b.coeff (unitSnocZ (Fin.init n) (n (Fin.last g)))‖ ≤ _ at hle
  rwa [unitSnocZ_init_self, hn] at hle

lemma tendsto_unitSlice_zero (b : UPoly (g + 1)) :
    Tendsto (fun k : ℤ ↦ ‖unitSlice k b‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hfin : {n : Fin (g + 1) → ℤ | ε / 2 ≤ ‖b.coeff n‖}.Finite := by
    simpa only [unit_weight, mul_one] using b.finite_norm_coeff_mul_weight_ge (half_pos hε)
  have hev : ∀ᶠ k in cofinite, k ∉ (fun n : Fin (g + 1) → ℤ ↦ n (Fin.last g)) ''
      {n | ε / 2 ≤ ‖b.coeff n‖} :=
    eventually_cofinite.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hfin.image _)
  refine hev.mono fun k hk ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (norm_le_iff_unit.mpr fun m ↦ le_of_not_ge fun hge ↦
    hk ⟨unitSnocZ m k, hge, unitSnocZ_last m k⟩).trans_lt (half_lt_self hε)

lemma summable_unitSlice_mul (b₁ b₂ : UPoly (g + 1)) (k : ℤ) :
    Summable fun j : ℤ ↦ unitSlice j b₁ * unitSlice (k - j) b₂ :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (a := fun j ↦ ‖unitSlice j b₁‖ * ‖b₂‖)
      (fun j ↦ by rw [norm_mul_unit]; exact mul_le_mul_of_nonneg_left (norm_unitSlice_le b₂ _) (norm_nonneg _))
      (by simpa using (tendsto_unitSlice_zero b₁).mul_const ‖b₂‖)

lemma unitSlice_mul (b₁ b₂ : UPoly (g + 1)) (k : ℤ) :
    unitSlice k (b₁ * b₂) = ∑' j : ℤ, unitSlice j b₁ * unitSlice (k - j) b₂ := by
  ext m
  let cHom : UPoly g →+ K := { toFun := (·.coeff m), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hc : Continuous cHom :=
    AddMonoidHomClass.continuous_of_bound cHom 1 fun a ↦ by simpa [cHom] using norm_coeff_le_unit a m
  rw [show (∑' j, unitSlice j b₁ * unitSlice (k - j) b₂).coeff m =
      ∑' j, (unitSlice j b₁ * unitSlice (k - j) b₂).coeff m from
    ((summable_unitSlice_mul b₁ b₂ k).hasSum.map cHom hc).tsum_eq.symm]
  let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
    (Equiv.prodComm ℤ (Fin g → ℤ)).trans (unitSnocAddEquiv g).toEquiv
  have he_sub : ∀ p : ℤ × (Fin g → ℤ), unitSnocZ m k - e p = unitSnocZ (m - p.2) (k - p.1) := fun p ↦
    ((unitSnocAddEquiv g).map_sub (m, k) (p.2, p.1)).symm
  have hS : Summable fun p : ℤ × (Fin g → ℤ) ↦ b₁.coeff (e p) * b₂.coeff (unitSnocZ m k - e p) :=
    e.summable_iff.mpr (Polyannulus.summable_mul_coeff b₁ b₂ (unitSnocZ m k))
  change (b₁ * b₂).coeff (unitSnocZ m k) = _
  rw [Polyannulus.mul_coeff, ← e.tsum_eq,
    hS.tsum_prod' fun j ↦ hS.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2]
  exact tsum_congr fun j ↦ tsum_congr fun a ↦ by rw [he_sub (j, a)]; rfl

/-- Embed `a : Polyannulus K g (unit g)` as `a * X_last ^ k` in `Polyannulus K (g + 1) (unit (g + 1))`. -/
def unitEmbedTerm (k : ℤ) : UPoly g →+ UPoly (g + 1) where
  toFun a := ⟨fun n ↦ if n (Fin.last g) = k then a.coeff (Fin.init n) else 0, by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hfin : {m : Fin g → ℤ | ε ≤ ‖a.coeff m‖}.Finite := by
      simpa only [unit_weight, mul_one] using a.finite_norm_coeff_mul_weight_ge hε
    have hev : ∀ᶠ n in cofinite, n ∉ (fun m ↦ unitSnocZ m k) '' {m | ε ≤ ‖a.coeff m‖} :=
      eventually_cofinite.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hfin.image _)
    refine hev.mono fun n hn ↦ ?_
    simp only [unit_weight, mul_one, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    split_ifs with hnk
    · exact lt_of_not_ge fun hge ↦ hn ⟨Fin.init n, hge, by dsimp only; rw [← hnk, unitSnocZ_init_self]⟩
    · simpa using hε⟩
  map_zero' := Polyannulus.ext fun n ↦ by simp
  map_add' _ _ := Polyannulus.ext fun n ↦ by simp only [Polyannulus.add_coeff]; split_ifs <;> simp

lemma unitSlice_embedTerm (k j : ℤ) (a : UPoly g) :
    unitSlice j (unitEmbedTerm k a) = if j = k then a else 0 := by
  ext m
  change (if unitSnocZ m j (Fin.last g) = k then a.coeff (Fin.init (unitSnocZ m j)) else 0) = _
  rw [unitSnocZ_last, init_unitSnocZ]; split_ifs <;> simp

lemma norm_unitEmbedTerm (k : ℤ) (a : UPoly g) : ‖unitEmbedTerm k a‖ = ‖a‖ :=
  le_antisymm (norm_le_iff_unitSlice.mpr fun j ↦ by rw [unitSlice_embedTerm]; split_ifs <;> simp)
    (by simpa [unitSlice_embedTerm] using norm_unitSlice_le (unitEmbedTerm k a) k)

lemma continuous_unitEmbedTerm (k : ℤ) : Continuous (unitEmbedTerm (K := K) (g := g) k) :=
  AddMonoidHomClass.continuous_of_bound (unitEmbedTerm k) 1 fun a ↦ by
    simpa using (norm_unitEmbedTerm k a).le

lemma unitEmbedTerm_mul (k₁ k₂ : ℤ) (a₁ a₂ : UPoly g) :
    unitEmbedTerm k₁ a₁ * unitEmbedTerm k₂ a₂ = unitEmbedTerm (k₁ + k₂) (a₁ * a₂) := by
  refine Polyannulus.ext fun n ↦ ?_; rw [← unitSnocZ_init_self n]
  change (unitSlice (n (Fin.last g)) (unitEmbedTerm k₁ a₁ * unitEmbedTerm k₂ a₂)).coeff (Fin.init n) =
    (unitSlice (n (Fin.last g)) (unitEmbedTerm (k₁ + k₂) (a₁ * a₂))).coeff (Fin.init n)
  congr 1; rw [unitSlice_mul, unitSlice_embedTerm,
    tsum_eq_single k₁ fun j hj ↦ by simp [unitSlice_embedTerm, hj]]
  simp only [unitSlice_embedTerm, ↓reduceIte, sub_eq_iff_eq_add', mul_ite, mul_zero]

lemma unitEmbedTerm_zero_one : unitEmbedTerm (0 : ℤ) (1 : UPoly g) = 1 := by
  ext n; rw [← unitSnocZ_init_self n]
  have h1 : (unitEmbedTerm (0 : ℤ) (1 : UPoly g)).coeff (unitSnocZ (Fin.init n) (n (Fin.last g))) =
      if n (Fin.last g) = 0 then (1 : UPoly g).coeff (Fin.init n) else 0 := by
    change (if unitSnocZ (Fin.init n) (n (Fin.last g)) (Fin.last g) = 0 then
      (1 : UPoly g).coeff (Fin.init (unitSnocZ (Fin.init n) (n (Fin.last g)))) else 0) = _
    rw [unitSnocZ_last, init_unitSnocZ]
  rw [h1, ← Polyannulus.monomial_zero_one, ← Polyannulus.monomial_zero_one,
    Polyannulus.monomial_coeff, Polyannulus.monomial_coeff]
  have hiff : unitSnocZ (Fin.init n) (n (Fin.last g)) = 0 ↔ Fin.init n = 0 ∧ n (Fin.last g) = 0 := by
    rw [unitSnocZ_init_self]
    exact ⟨fun h ↦ ⟨by rw [h]; rfl, by rw [h]; rfl⟩,
      fun ⟨h1, h2⟩ ↦ by rw [← unitSnocZ_init_self n, h1, h2]; exact (unitSnocAddEquiv g).map_zero⟩
  simp only [hiff]
  by_cases h1' : n (Fin.last g) = 0 <;> by_cases h2' : Fin.init n = 0 <;> simp [h1', h2']

lemma unitEmbedTerm_pow_one (n : ℕ) :
    unitEmbedTerm (1 : ℤ) (1 : UPoly g) ^ n = unitEmbedTerm (n : ℤ) 1 := by
  induction n with
  | zero => exact unitEmbedTerm_zero_one.symm
  | succ n ih => rw [pow_succ, ih, unitEmbedTerm_mul, mul_one]; simp

lemma tsum_unitEmbedTerm_slice (b : UPoly (g + 1)) :
    ∑' k : ℤ, unitEmbedTerm k (unitSlice k b) = b := by
  have hsum : Summable fun k : ℤ ↦ unitEmbedTerm k (unitSlice k b) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (tendsto_unitSlice_zero b).congr fun k ↦ (norm_unitEmbedTerm k (unitSlice k b)).symm
  ext n; rw [← unitSnocZ_init_self n]
  change (unitSlice (n (Fin.last g)) (∑' k : ℤ, unitEmbedTerm k (unitSlice k b))).coeff (Fin.init n) =
    (unitSlice (n (Fin.last g)) b).coeff (Fin.init n)
  congr 1; rw [((hsum.hasSum.map (unitSlice _) (continuous_unitSlice _)).tsum_eq).symm,
    tsum_eq_single (n (Fin.last g)) fun k hk ↦ by simp [unitSlice_embedTerm, hk.symm]]
  simp [unitSlice_embedTerm]

/-- Constant-slice ring inclusion `Polyannulus K g (unit g) →+* Polyannulus K (g + 1) (unit (g + 1))`. -/
def unitEmbedA : UPoly g →+* UPoly (g + 1) :=
  { unitEmbedTerm 0 with
    map_one' := unitEmbedTerm_zero_one
    map_mul' := fun a₁ a₂ ↦ by simp [unitEmbedTerm_mul] }

/-- Polynomial embedding `(Polyannulus K g (unit g))[X] →+* Polyannulus K (g + 1) (unit (g + 1))`. -/
def unitPolyEmbed : Polynomial (UPoly g) →+* UPoly (g + 1) :=
  Polynomial.eval₂RingHom unitEmbedA (unitEmbedTerm 1 1)

lemma unitPolyEmbed_C (a : UPoly g) : unitPolyEmbed (C a) = unitEmbedTerm 0 a :=
  Polynomial.eval₂_C _ _

lemma unitPolyEmbed_X : unitPolyEmbed (X : Polynomial (UPoly g)) = unitEmbedTerm 1 1 :=
  Polynomial.eval₂_X _ _

lemma unitPolyEmbed_C_mul_X_pow (a : UPoly g) (n : ℕ) :
    unitPolyEmbed (C a * X ^ n) = unitEmbedTerm n a := by
  rw [map_mul, map_pow, unitPolyEmbed_C, unitPolyEmbed_X, unitEmbedTerm_pow_one,
    unitEmbedTerm_mul, mul_one, zero_add]

lemma unitSlice_polyEmbed (p : Polynomial (UPoly g)) (k : ℤ) :
    unitSlice k (unitPolyEmbed p) = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; split_ifs <;> simp
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, unitPolyEmbed_C_mul_X_pow, unitSlice_embedTerm]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · omega
    · rw [coeff_C_mul_X_pow, ite_eq_right]; omega
    · rfl

lemma unitPolyEmbed_injective : Function.Injective (unitPolyEmbed (K := K) (g := g)) := fun p q h ↦ by
  ext n m; have := congrArg (fun x ↦ (unitSlice n x).coeff m) h; simpa [unitSlice_polyEmbed] using this

lemma norm_coeff_le_unitPolyEmbed (p : Polynomial (UPoly g)) (n : ℕ) :
    ‖p.coeff n‖ ≤ ‖unitPolyEmbed p‖ := by
  simpa [unitSlice_polyEmbed] using norm_unitSlice_le (unitPolyEmbed p) n

lemma norm_unitPolyEmbed_le_iff {p : Polynomial (UPoly g)} {c : ℝ} (hc : 0 ≤ c) :
    ‖unitPolyEmbed p‖ ≤ c ↔ ∀ n : ℕ, ‖p.coeff n‖ ≤ c := by
  rw [norm_le_iff_unitSlice]
  exact ⟨fun h n ↦ by simpa [unitSlice_polyEmbed] using h n,
    fun h k ↦ by rw [unitSlice_polyEmbed]; split_ifs; exacts [h _, by simpa using hc]⟩

/-- Distinguished Laurent-Weierstrass polynomials over `Polyannulus K g (unit g)`. -/
def unitWeierstrassSet : Set (Polynomial (UPoly g)) :=
  {w | w.Monic ∧ (∀ k, ‖w.coeff k‖ ≤ 1) ∧ IsUnit (w.coeff 0) ∧ ‖w.coeff 0‖ = 1}

lemma norm_unitPolyEmbed_eq_one_of_mem {w : Polynomial (UPoly g)} (hw : w ∈ unitWeierstrassSet) :
    ‖unitPolyEmbed w‖ = 1 :=
  le_antisymm ((norm_unitPolyEmbed_le_iff zero_le_one).mpr hw.2.1) <| by
    have h1 := norm_coeff_le_unitPolyEmbed w w.natDegree
    rwa [show w.coeff w.natDegree = 1 from hw.1, norm_one] at h1

end Step
end UnitPolyannulusSlice
end Lib.AlgebraicGeometry.Degeneration
