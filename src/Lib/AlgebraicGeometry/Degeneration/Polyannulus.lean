module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import TauCeti.Topology.Order.OrderClosed

/-!
# Convergent Laurent Series on Closed Polyannuli

Ultrametric Banach `K`-algebra `Polyannulus K g r` = `K⟨X₁^{±1}, …, X_g^{±1}⟩_{[ρ, R]}` over a
complete ultrametric field `K`, with monomials, characters `evalChar`, restriction, translation, and
evaluation.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

/-- Monomial weight `∏ i, (if 0 ≤ m i then R i else ρ i) ^ (m i)` on `{ρ ≤ |X| ≤ R}`. -/
def polyannulusWeight {g : ℕ} (ρ R : Fin g → ℝ) (m : Fin g → ℤ) : ℝ :=
  ∏ i : Fin g, (if 0 ≤ m i then R i else ρ i) ^ (m i)

private lemma zpow_le_factor {ρ R t : ℝ} (hρ : 0 < ρ) (hρt : ρ ≤ t) (htR : t ≤ R) (z : ℤ) :
    t ^ z ≤ (if 0 ≤ z then R else ρ) ^ z := by
  split_ifs with hz
  · lift z to ℕ using hz; simpa using pow_le_pow_left₀ (hρ.le.trans hρt) htR z
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -z = k := ⟨(-z).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [show z = -(k : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hρ k) (pow_le_pow_left₀ hρ.le hρt k)

section Weight
variable {g : ℕ} {ρ R : Fin g → ℝ}
theorem polyannulusWeight_pos (hρ : ∀ i, 0 < ρ i) (hρR : ∀ i, ρ i ≤ R i) (m : Fin g → ℤ) :
    0 < polyannulusWeight ρ R m := Finset.prod_pos fun i _ ↦ zpow_pos (by split_ifs; exacts [(hρ i).trans_le (hρR i), hρ i]) _
@[simp] theorem polyannulusWeight_zero (ρ R : Fin g → ℝ) : polyannulusWeight ρ R 0 = 1 := by simp [polyannulusWeight]
@[simp] theorem polyannulusWeight_one (m : Fin g → ℤ) :
    polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) m = 1 := by simp [polyannulusWeight]
theorem polyannulusWeight_add_le (hρ : ∀ i, 0 < ρ i) (hρR : ∀ i, ρ i ≤ R i) (a b : Fin g → ℤ) :
    polyannulusWeight ρ R (a + b) ≤ polyannulusWeight ρ R a * polyannulusWeight ρ R b := by
  rw [polyannulusWeight, polyannulusWeight, polyannulusWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ (zpow_pos (by split_ifs; exacts [(hρ i).trans_le (hρR i), hρ i]) _).le) fun i _ ↦ ?_
  set t := if 0 ≤ (a + b) i then R i else ρ i
  have ht : ρ i ≤ t ∧ t ≤ R i := by dsimp [t]; split_ifs; exacts [⟨hρR i, le_rfl⟩, ⟨le_rfl, hρR i⟩]
  rw [Pi.add_apply, zpow_add₀ ((hρ i).trans_le ht.1).ne']
  exact mul_le_mul (zpow_le_factor (hρ i) ht.1 ht.2 (a i)) (zpow_le_factor (hρ i) ht.1 ht.2 (b i))
    (zpow_pos ((hρ i).trans_le ht.1) _).le (zpow_pos (by split_ifs; exacts [(hρ i).trans_le (hρR i), hρ i]) _).le
theorem polyannulusWeight_add_eq_of_eq (hρ : ∀ i, 0 < ρ i) (a b : Fin g → ℤ) :
    polyannulusWeight ρ ρ (a + b) = polyannulusWeight ρ ρ a * polyannulusWeight ρ ρ b := by
  simp only [polyannulusWeight, ite_self, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (hρ i).ne' _ _
theorem prod_zpow_le_polyannulusWeight {t : Fin g → ℝ} (hρ : ∀ i, 0 < ρ i)
    (ht : ∀ i, ρ i ≤ t i ∧ t i ≤ R i) (m : Fin g → ℤ) : ∏ i : Fin g, t i ^ m i ≤ polyannulusWeight ρ R m :=
  Finset.prod_le_prod₀ (fun i _ ↦ (zpow_pos ((hρ i).trans_le (ht i).1) _).le) fun i _ ↦ zpow_le_factor (hρ i) (ht i).1 (ht i).2 (m i)
theorem polyannulusWeight_mono {ρ' R' : Fin g → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i ≤ ρ' i)
    (hρ'R' : ∀ i, ρ' i ≤ R' i) (hR' : ∀ i, R' i ≤ R i) (m : Fin g → ℤ) :
    polyannulusWeight ρ' R' m ≤ polyannulusWeight ρ R m :=
  prod_zpow_le_polyannulusWeight hρ (fun i ↦ by split_ifs; exacts [⟨(hρ' i).trans (hρ'R' i), hR' i⟩, ⟨hρ' i, (hρ'R' i).trans (hR' i)⟩]) m
theorem polyannulusWeight_scale (ρ R s : Fin g → ℝ) (m : Fin g → ℤ) :
    polyannulusWeight (fun i ↦ s i * ρ i) (fun i ↦ s i * R i) m = (∏ i : Fin g, s i ^ m i) * polyannulusWeight ρ R m := by
  simp only [polyannulusWeight, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> exact mul_zpow _ _ _
end Weight

/-- Bundled inner and outer radii `0 < ρ i ≤ R i` of a closed polyannulus in `g` variables. -/
structure PolyannulusRadii (g : ℕ) where
  ρ : Fin g → ℝ
  R : Fin g → ℝ
  pos : ∀ i, 0 < ρ i
  le : ∀ i, ρ i ≤ R i
namespace PolyannulusRadii
variable {g : ℕ}
@[ext] theorem ext {r₁ r₂ : PolyannulusRadii g} (hρ : r₁.ρ = r₂.ρ) (hR : r₁.R = r₂.R) : r₁ = r₂ := by cases r₁; cases r₂; congr
def unit (g : ℕ) : PolyannulusRadii g := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl⟩
def sphere (ρ : Fin g → ℝ) (hρ : ∀ i, 0 < ρ i) : PolyannulusRadii g := ⟨ρ, ρ, hρ, fun _ ↦ le_rfl⟩
def scale (r : PolyannulusRadii g) (s : Fin g → ℝ) (hs : ∀ i, 0 < s i) : PolyannulusRadii g :=
  ⟨fun i ↦ s i * r.ρ i, fun i ↦ s i * r.R i, fun i ↦ mul_pos (hs i) (r.pos i), fun i ↦ mul_le_mul_of_nonneg_left (r.le i) (hs i).le⟩
abbrev scaleUnits {K : Type*} [NormedField K] (r : PolyannulusRadii g) (y : Fin g → Kˣ) : PolyannulusRadii g :=
  r.scale (fun i ↦ ‖(y i).val‖) fun i ↦ norm_pos_iff.mpr (y i).ne_zero
instance : PartialOrder (PolyannulusRadii g) where
  le r₁ r₂ := ∀ i, r₂.ρ i ≤ r₁.ρ i ∧ r₁.R i ≤ r₂.R i
  le_refl _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ i := ⟨(h₂₃ i).1.trans (h₁₂ i).1, (h₁₂ i).2.trans (h₂₃ i).2⟩
  le_antisymm _ _ h₁₂ h₂₁ := ext (funext fun i ↦ le_antisymm (h₂₁ i).1 (h₁₂ i).1) (funext fun i ↦ le_antisymm (h₁₂ i).2 (h₂₁ i).2)
end PolyannulusRadii

/-- Multiplicative Laurent character `∏ i, x i ^ m i` on a commutative group. -/
def evalChar {G : Type*} [CommGroup G] {g : ℕ} (m : Fin g → ℤ) (x : Fin g → G) : G := ∏ i : Fin g, x i ^ m i
section EvalChar
variable {G : Type*} [CommGroup G] {g : ℕ}
@[simp] theorem evalChar_zero (x : Fin g → G) : evalChar 0 x = 1 := by simp [evalChar]
@[simp] theorem evalChar_one (m : Fin g → ℤ) : evalChar m (1 : Fin g → G) = 1 := by simp [evalChar]
theorem evalChar_add (m n : Fin g → ℤ) (x : Fin g → G) : evalChar (m + n) x = evalChar m x * evalChar n x := by simp [evalChar, zpow_add, Finset.prod_mul_distrib]
theorem evalChar_neg (m : Fin g → ℤ) (x : Fin g → G) : evalChar (-m) x = (evalChar m x)⁻¹ := by simp [evalChar, Finset.prod_inv_distrib]
theorem evalChar_mul (m : Fin g → ℤ) (x y : Fin g → G) : evalChar m (x * y) = evalChar m x * evalChar m y := by simp [evalChar, mul_zpow, Finset.prod_mul_distrib]
theorem map_evalChar {H : Type*} [CommGroup H] (φ : G →* H) (m : Fin g → ℤ) (x : Fin g → G) : φ (evalChar m x) = evalChar m (φ ∘ x) := by simp [evalChar, map_prod, map_zpow]
theorem norm_coe_evalChar {L : Type*} [NormedField L] (m : Fin g → ℤ) (x : Fin g → Lˣ) :
    ‖(evalChar m x).val‖ = ∏ i : Fin g, ‖(x i).val‖ ^ m i := by change ‖Units.coeHom L (evalChar m x)‖ = _; simp [evalChar, map_prod, map_zpow]
end EvalChar

/-- Convergent Laurent series on the closed polyannulus `r` over a normed field `K`. -/
structure Polyannulus (K : Type*) [NormedField K] (g : ℕ) (r : PolyannulusRadii g) where
  coeff : (Fin g → ℤ) → K
  tendsto_zero : Tendsto (fun m ↦ ‖coeff m‖ * polyannulusWeight r.ρ r.R m) cofinite (𝓝 0)
namespace Polyannulus

section Additive
variable {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
@[ext] theorem ext {f h : Polyannulus K g r} (H : ∀ m, f.coeff m = h.coeff m) : f = h := by cases f; cases h; congr; exact funext H

/-- The monomial `a · X^m` as a convergent Laurent series on `r`. -/
def monomial (r : PolyannulusRadii g) (m : Fin g → ℤ) (a : K) : Polyannulus K g r where
  coeff n := if n = m then a else 0
  tendsto_zero := tendsto_const_nhds.congr' <| by
    have h : ∀ᶠ n in cofinite, n ≠ m := eventually_cofinite.mpr (by simp); filter_upwards [h] with n hn; simp [hn]
@[simp] theorem monomial_coeff (r : PolyannulusRadii g) (m n : Fin g → ℤ) (a : K) : (monomial r m a).coeff n = if n = m then a else 0 := rfl
theorem add_tendsto_zero (f h : Polyannulus K g r) :
    Tendsto (fun m ↦ ‖f.coeff m + h.coeff m‖ * polyannulusWeight r.ρ r.R m) cofinite (𝓝 0) :=
  tendsto_const_nhds.squeeze (by simpa only [add_zero] using f.tendsto_zero.add h.tendsto_zero)
    (fun m ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le m).le) fun m ↦ by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (polyannulusWeight_pos r.pos r.le m).le
instance : Zero (Polyannulus K g r) := ⟨⟨0, by simp [tendsto_const_nhds]⟩⟩
instance : Add (Polyannulus K g r) := ⟨fun f h ↦ ⟨fun m ↦ f.coeff m + h.coeff m, add_tendsto_zero f h⟩⟩
instance : Neg (Polyannulus K g r) := ⟨fun f ↦ ⟨fun m ↦ -f.coeff m, by simpa using f.tendsto_zero⟩⟩
instance : One (Polyannulus K g r) := ⟨monomial r 0 1⟩
instance : AddCommGroup (Polyannulus K g r) where
  sub f h := ⟨fun m ↦ f.coeff m - h.coeff m, by simpa only [sub_eq_add_neg] using add_tendsto_zero f ⟨fun m ↦ -h.coeff m, by simpa using h.tendsto_zero⟩⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec
instance : Module K (Polyannulus K g r) where
  smul c f := ⟨fun m ↦ c * f.coeff m, by simpa only [norm_mul, mul_assoc, mul_zero] using f.tendsto_zero.const_mul ‖c‖⟩
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _
@[simp] theorem zero_coeff (m : Fin g → ℤ) : (0 : Polyannulus K g r).coeff m = 0 := rfl
@[simp] theorem add_coeff (f h : Polyannulus K g r) (m : Fin g → ℤ) : (f + h).coeff m = f.coeff m + h.coeff m := rfl
@[simp] theorem neg_coeff (f : Polyannulus K g r) (m : Fin g → ℤ) : (-f).coeff m = -f.coeff m := rfl
@[simp] theorem sub_coeff (f h : Polyannulus K g r) (m : Fin g → ℤ) : (f - h).coeff m = f.coeff m - h.coeff m := rfl
@[simp] theorem smul_coeff (c : K) (f : Polyannulus K g r) (m : Fin g → ℤ) : (c • f).coeff m = c * f.coeff m := rfl
@[simp] theorem monomial_zero_one (r : PolyannulusRadii g) : monomial r 0 (1 : K) = 1 := rfl

instance : NormedAddCommGroup (Polyannulus K g r) :=
  let w := polyannulusWeight r.ρ r.R; have hw := polyannulusWeight_pos r.pos r.le
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ⨆ m, ‖f.coeff m‖ * w m
      map_zero' := by simp
      add_le' f h := Real.iSup_le (fun m ↦ (mul_le_mul_of_nonneg_right (norm_add_le (f.coeff m) (h.coeff m)) (hw m).le).trans <|
        (add_mul _ _ _).le.trans <| add_le_add (le_ciSup f.tendsto_zero.bddAbove_range_of_cofinite m) (le_ciSup h.tendsto_zero.bddAbove_range_of_cofinite m))
        (add_nonneg (Real.iSup_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (hw m).le) (Real.iSup_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (hw m).le))
      neg' f := by simp
      eq_zero_of_map_eq_zero' f hf := ext fun m ↦ norm_eq_zero.mp <| le_antisymm
        (nonpos_of_mul_nonpos_left ((le_ciSup f.tendsto_zero.bddAbove_range_of_cofinite m).trans_eq hf) (hw m)) (norm_nonneg _) }
theorem norm_def (f : Polyannulus K g r) : ‖f‖ = ⨆ m, ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m := rfl
theorem norm_coeff_mul_weight_le (f : Polyannulus K g r) (m : Fin g → ℤ) :
    ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m ≤ ‖f‖ := le_ciSup f.tendsto_zero.bddAbove_range_of_cofinite m
theorem norm_le_iff {f : Polyannulus K g r} {c : ℝ} : ‖f‖ ≤ c ↔ ∀ m, ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m ≤ c :=
  ⟨fun h m ↦ (norm_coeff_mul_weight_le f m).trans h, fun h ↦ Real.iSup_le h <| (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le 0).le).trans (h 0)⟩
theorem exists_norm_coeff_mul_weight_eq_norm (f : Polyannulus K g r) : ∃ m, ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m = ‖f‖ := by
  obtain ⟨m, hm⟩ := f.tendsto_zero.exists_forall_le_of_le (a := 0) (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le 0).le)
  exact ⟨m, le_antisymm (norm_coeff_mul_weight_le f m) (norm_le_iff.mpr hm)⟩
theorem finite_norm_coeff_mul_weight_ge (f : Polyannulus K g r) {ε : ℝ} (hε : 0 < ε) :
    {m | ε ≤ ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m}.Finite := by simpa [eventually_cofinite, not_lt] using f.tendsto_zero.eventually (gt_mem_nhds hε)
@[simp] theorem norm_monomial (r : PolyannulusRadii g) (m : Fin g → ℤ) (a : K) : ‖monomial r m a‖ = ‖a‖ * polyannulusWeight r.ρ r.R m :=
  le_antisymm (norm_le_iff.mpr fun n ↦ by by_cases h : n = m <;> simp [h, mul_nonneg (norm_nonneg a) (polyannulusWeight_pos r.pos r.le m).le])
    (by simpa using norm_coeff_mul_weight_le (monomial r m a) m)
instance : NormOneClass (Polyannulus K g r) where
  norm_one := by rw [← monomial_zero_one, norm_monomial, norm_one, polyannulusWeight_zero, mul_one]

theorem mul_term_bound (f h : Polyannulus K g r) (m a : Fin g → ℤ) :
    ‖f.coeff a * h.coeff (m - a)‖ * polyannulusWeight r.ρ r.R m ≤
      (‖f.coeff a‖ * polyannulusWeight r.ρ r.R a) * (‖h.coeff (m - a)‖ * polyannulusWeight r.ρ r.R (m - a)) := by
  have hw := polyannulusWeight_add_le r.pos r.le a (m - a); rw [add_sub_cancel] at hw
  have := mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg (f.coeff a)) (norm_nonneg (h.coeff (m - a)))); rw [norm_mul]; linarith
theorem translate_weight_eq (y : Fin g → Kˣ) (r : PolyannulusRadii g) (c : K) (m : Fin g → ℤ) :
    ‖c * (evalChar m y).val‖ * polyannulusWeight r.ρ r.R m = ‖c‖ * polyannulusWeight (r.scaleUnits y).ρ (r.scaleUnits y).R m := by
  change _ = ‖c‖ * polyannulusWeight (fun i ↦ ‖(y i).val‖ * r.ρ i) (fun i ↦ ‖(y i).val‖ * r.R i) m
  rw [polyannulusWeight_scale, norm_mul, norm_coe_evalChar, mul_assoc]
end Additive

section Ultra
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {g : ℕ} {r : PolyannulusRadii g}
instance : IsUltrametricDist (Polyannulus K g r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f h ↦ norm_le_iff.mpr fun m ↦ by
    have hw := (polyannulusWeight_pos r.pos r.le m).le
    exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max (f.coeff m) (h.coeff m)) hw).trans <|
      (max_mul_of_nonneg _ _ hw).le.trans (max_le_max (norm_coeff_mul_weight_le f m) (norm_coeff_mul_weight_le h m))
theorem mul_tendsto_zero (f h : Polyannulus K g r) :
    Tendsto (fun m ↦ ‖∑' a, f.coeff a * h.coeff (m - a)‖ * polyannulusWeight r.ρ r.R m) cofinite (𝓝 0) := by
  let w := polyannulusWeight r.ρ r.R; have hw : ∀ m, 0 < w m := polyannulusWeight_pos r.pos r.le
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hU := eventually_cofinite.mp <| (tendsto_mul_cofinite_nhds_zero f.tendsto_zero h.tendsto_zero).eventually (gt_mem_nhds (half_pos hε))
  have hS : ∀ᶠ m in cofinite, m ∉ (fun p : (Fin g → ℤ) × (Fin g → ℤ) ↦ p.1 + p.2) '' {p | ¬ (‖f.coeff p.1‖ * w p.1) * (‖h.coeff p.2‖ * w p.2) < ε / 2} :=
    eventually_cofinite.mpr <| by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hU.image _
  filter_upwards [hS] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw m).le)]
  exact ((le_div_iff₀ (hw m)).mp <| IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (half_pos hε).le (hw m).le) fun a ↦
    (le_div_iff₀ (hw m)).mpr <| (mul_term_bound f h m a).trans <|
      (Classical.not_not.mp fun ha ↦ hm ⟨(a, m - a), ha, add_sub_cancel a m⟩).le).trans_lt (half_lt_self hε)
instance : Mul (Polyannulus K g r) := ⟨fun f h ↦ ⟨fun m ↦ ∑' a, f.coeff a * h.coeff (m - a), mul_tendsto_zero f h⟩⟩
theorem mul_coeff (f h : Polyannulus K g r) (m : Fin g → ℤ) : (f * h).coeff m = ∑' a : Fin g → ℤ, f.coeff a * h.coeff (m - a) := rfl
theorem monomial_mul (r : PolyannulusRadii g) (m n : Fin g → ℤ) (a b : K) :
    monomial r m a * monomial r n b = monomial r (m + n) (a * b) := by
  ext k; rw [mul_coeff, tsum_eq_single m (fun x hx ↦ by simp [hx])]
  simp only [monomial_coeff, ↓reduceIte, sub_eq_iff_eq_add', mul_ite, mul_zero]
end Ultra

section Complete
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g}
theorem summable_mul_coeff (f h : Polyannulus K g r) (m : Fin g → ℤ) : Summable fun a : Fin g → ℤ ↦ f.coeff a * h.coeff (m - a) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (a := fun a ↦ (‖f.coeff a‖ * polyannulusWeight r.ρ r.R a) * ‖h‖ / polyannulusWeight r.ρ r.R m)
      (fun a ↦ (le_div_iff₀ (polyannulusWeight_pos r.pos r.le m)).mpr <| (mul_term_bound f h m a).trans <|
        mul_le_mul_of_nonneg_left (norm_coeff_mul_weight_le h (m - a)) (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le a).le))
      (by simpa using (f.tendsto_zero.mul_const ‖h‖).div_const (polyannulusWeight r.ρ r.R m))
private def shearEquiv (g : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
  ⟨fun p ↦ (p.2, p.1 - p.2), fun p ↦ (p.1 + p.2, p.1), fun p ↦ Prod.ext (add_sub_cancel p.2 p.1) rfl, fun p ↦ Prod.ext rfl (add_sub_cancel_left p.1 p.2)⟩
private lemma summable_slice {E α β : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {F : α × β → E} (hF : Summable F) (a : α) : Summable fun b ↦ F (a, b) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| hF.tendsto_cofinite_zero.comp (Function.Injective.tendsto_cofinite fun _ _ h ↦ (Prod.mk.inj h).2)

theorem mul_assoc_coeff (f₁ f₂ f₃ : Polyannulus K g r) (m : Fin g → ℤ) : ((f₁ * f₂) * f₃).coeff m = (f₁ * (f₂ * f₃)).coeff m := by
  let w := polyannulusWeight r.ρ r.R; have hw : ∀ n, 0 < w n := polyannulusWeight_pos r.pos r.le
  let Φ : (Fin g → ℤ) × (Fin g → ℤ) → K := fun p ↦ f₁.coeff p.1 * f₂.coeff p.2 * f₃.coeff (m - p.1 - p.2)
  have hΦ : Summable Φ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (a := fun p : (Fin g → ℤ) × (Fin g → ℤ) ↦ (‖f₁.coeff p.1‖ * w p.1) * (‖f₂.coeff p.2‖ * w p.2) * ‖f₃‖ / w m) (fun p ↦ by
      have hw3 := (polyannulusWeight_add_le r.pos r.le (p.1 + p.2) (m - p.1 - p.2)).trans
        (mul_le_mul_of_nonneg_right (polyannulusWeight_add_le r.pos r.le p.1 p.2) (hw _).le)
      rw [show p.1 + p.2 + (m - p.1 - p.2) = m by abel] at hw3; rw [le_div_iff₀ (hw m)]
      calc ‖Φ p‖ * w m ≤ ‖f₁.coeff p.1‖ * ‖f₂.coeff p.2‖ * ‖f₃.coeff (m - p.1 - p.2)‖ * (w p.1 * w p.2 * w (m - p.1 - p.2)) := by
            simp only [Φ, norm_mul]; exact mul_le_mul_of_nonneg_left hw3 (by positivity)
        _ = (‖f₁.coeff p.1‖ * w p.1) * (‖f₂.coeff p.2‖ * w p.2) * (‖f₃.coeff (m - p.1 - p.2)‖ * w (m - p.1 - p.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_coeff_mul_weight_le f₃ _) (mul_nonneg (mul_nonneg (norm_nonneg _) (hw _).le) (mul_nonneg (norm_nonneg _) (hw _).le)))
    (by simpa using ((tendsto_mul_cofinite_nhds_zero f₁.tendsto_zero f₂.tendsto_zero).mul_const ‖f₃‖).div_const (w m))
  have hΦ' : Summable (fun p ↦ Φ (shearEquiv g p)) := (shearEquiv g).summable_iff.mpr hΦ
  calc ((f₁ * f₂) * f₃).coeff m = ∑' s, ∑' a, Φ (shearEquiv g (s, a)) := tsum_congr fun s ↦ by rw [mul_coeff, ← tsum_mul_right]; exact tsum_congr fun a ↦ by simp [Φ, shearEquiv, sub_sub]
    _ = ∑' p, Φ (shearEquiv g p) := (hΦ'.tsum_prod' (summable_slice hΦ')).symm
    _ = ∑' p, Φ p := (shearEquiv g).tsum_eq Φ
    _ = ∑' a, ∑' b, Φ (a, b) := hΦ.tsum_prod' (summable_slice hΦ)
    _ = (f₁ * (f₂ * f₃)).coeff m := tsum_congr fun a ↦ by rw [mul_coeff, ← tsum_mul_left]; exact tsum_congr fun b ↦ by simp [Φ, mul_assoc]

instance : CommRing (Polyannulus K g r) where
  mul_assoc f₁ f₂ f₃ := ext (mul_assoc_coeff f₁ f₂ f₃)
  one_mul f := ext fun m ↦ by rw [mul_coeff, tsum_eq_single (0 : Fin g → ℤ) (fun a ha ↦ by simp [← monomial_zero_one, ha])]; simp [← monomial_zero_one]
  mul_one f := ext fun m ↦ by rw [mul_coeff, tsum_eq_single m (fun a ha ↦ by simp [← monomial_zero_one, sub_eq_zero.not.mpr ha.symm])]; simp [← monomial_zero_one]
  left_distrib f h₁ h₂ := ext fun m ↦ by simp only [mul_coeff, add_coeff, mul_add]; exact (summable_mul_coeff f h₁ m).tsum_add (summable_mul_coeff f h₂ m)
  right_distrib f₁ f₂ h := ext fun m ↦ by simp only [mul_coeff, add_coeff, add_mul]; exact (summable_mul_coeff f₁ h m).tsum_add (summable_mul_coeff f₂ h m)
  zero_mul f := ext fun m ↦ by simp [mul_coeff]
  mul_zero f := ext fun m ↦ by simp [mul_coeff]
  mul_comm f h := ext fun m ↦ by rw [mul_coeff, mul_coeff, ← (Equiv.subLeft m).tsum_eq]; exact tsum_congr fun a ↦ by simp [mul_comm]

instance : Algebra K (Polyannulus K g r) where
  algebraMap :=
    { toFun := monomial r 0
      map_one' := rfl
      map_mul' a b := by rw [monomial_mul, add_zero]
      map_zero' := ext fun m ↦ by simp
      map_add' a b := ext fun m ↦ by simp only [monomial_coeff, add_coeff]; split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext fun m ↦ by
    change c * f.coeff m = ∑' a, (if a = 0 then c else 0) * f.coeff (m - a)
    rw [tsum_eq_single (0 : Fin g → ℤ) (fun a ha ↦ by simp [ha])]; simp
@[simp] theorem algebraMap_eq_monomial (c : K) : algebraMap K (Polyannulus K g r) c = monomial r 0 c := rfl
theorem isUnit_monomial (r : PolyannulusRadii g) (m : Fin g → ℤ) {a : K} (ha : a ≠ 0) : IsUnit (monomial r m a) :=
  isUnit_iff_exists_inv.mpr ⟨monomial r (-m) a⁻¹, by rw [monomial_mul, add_neg_cancel, mul_inv_cancel₀ ha, monomial_zero_one]⟩

instance : NormedCommRing (Polyannulus K g r) where
  __ := (inferInstance : CommRing (Polyannulus K g r))
  __ := (inferInstance : NormedAddCommGroup (Polyannulus K g r))
  norm_mul_le f h := norm_le_iff.mpr fun m ↦ by
    have hw := polyannulusWeight_pos r.pos r.le
    exact (le_div_iff₀ (hw m)).mp <| IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg h)) (hw m).le) fun a ↦ (le_div_iff₀ (hw m)).mpr <|
        (mul_term_bound f h m a).trans <| mul_le_mul (norm_coeff_mul_weight_le f a) (norm_coeff_mul_weight_le h (m - a))
          (mul_nonneg (norm_nonneg _) (hw _).le) (norm_nonneg f)
instance : NormedAlgebra K (Polyannulus K g r) where
  toAlgebra := inferInstance
  norm_smul_le c f := norm_le_iff.mpr fun m ↦ by rw [smul_coeff, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_coeff_mul_weight_le f m) (norm_nonneg c)

instance : CompleteSpace (Polyannulus K g r) := by
  let w := polyannulusWeight r.ρ r.R; have hw := polyannulusWeight_pos r.pos r.le
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  obtain ⟨a, hunif⟩ := TauCeti.MvPowerSeries.exists_weighted_uniform_limit w (fun k ↦ (F k).coeff) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε
    exact ⟨N, fun k hk l hl m ↦ by simpa [sub_coeff] using (norm_coeff_mul_weight_le (F k - F l) m).trans_lt ((dist_eq_norm _ _).symm.trans_lt (hN k hk l hl))⟩
  have ha : Tendsto (fun m ↦ ‖a m‖ * w m) cofinite (𝓝 0) :=
    tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun m ↦ hb.trans_le (mul_nonneg (norm_nonneg _) (hw m).le), fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      filter_upwards [(F N).tendsto_zero.eventually (gt_mem_nhds (half_pos hε))] with m hm
      have := mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub ((F N).coeff m) (a m)) (hw m).le; linarith [hN N le_rfl m]⟩
  refine ⟨⟨a, ha⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  exact ⟨N, fun k hk ↦ by rw [dist_eq_norm]; exact (norm_le_iff.mpr fun m ↦ hN k hk m).trans_lt (half_lt_self hε)⟩

/-- Restriction `K⟨X^{±1}⟩_{r₂} →ₐ[K] K⟨X^{±1}⟩_{r₁}` along `r₁ ≤ r₂`. -/
def restrict {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) : Polyannulus K g r₂ →ₐ[K] Polyannulus K g r₁ where
  toFun f := ⟨f.coeff, tendsto_const_nhds.squeeze f.tendsto_zero (fun m ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r₁.pos r₁.le m).le)
    (fun m ↦ mul_le_mul_of_nonneg_left (polyannulusWeight_mono r₂.pos (fun i ↦ (h i).1) r₁.le (fun i ↦ (h i).2) m) (norm_nonneg _))⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
@[simp] theorem restrict_coeff {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) (f : Polyannulus K g r₂) (m : Fin g → ℤ) : (restrict h f).coeff m = f.coeff m := rfl
theorem restrict_injective {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) : Function.Injective (restrict (K := K) h) := fun _ _ H ↦ ext fun m ↦ congrArg (·.coeff m) H
theorem norm_restrict_le {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) (f : Polyannulus K g r₂) : ‖restrict h f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr fun m ↦ (mul_le_mul_of_nonneg_left (polyannulusWeight_mono r₂.pos (fun i ↦ (h i).1) r₁.le (fun i ↦ (h i).2) m)
    (norm_nonneg _)).trans (norm_coeff_mul_weight_le f m)
@[simp] theorem restrict_id (r : PolyannulusRadii g) : restrict (K := K) (le_refl r) = AlgHom.id K _ := AlgHom.ext fun _ ↦ rfl
theorem restrict_comp {r₁ r₂ r₃ : PolyannulusRadii g} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (restrict (K := K) h₁₂).comp (restrict h₂₃) = restrict (h₁₂.trans h₂₃) := AlgHom.ext fun _ ↦ rfl

/-- Isometric `K`-algebra isomorphism `f(X) ↦ f(y · X)` translating by `y : Fin g → Kˣ`. -/
def translate (y : Fin g → Kˣ) (r : PolyannulusRadii g) : Polyannulus K g (r.scaleUnits y) ≃ₐ[K] Polyannulus K g r where
  toFun f := ⟨fun m ↦ f.coeff m * (evalChar m y).val, f.tendsto_zero.congr fun m ↦ (translate_weight_eq y r _ m).symm⟩
  invFun f := ⟨fun m ↦ f.coeff m * (evalChar m y⁻¹).val, f.tendsto_zero.congr fun m ↦ by
    rw [← translate_weight_eq y r (f.coeff m * (evalChar m y⁻¹).val) m, mul_assoc, ← Units.val_mul, ← evalChar_mul,
      inv_mul_cancel, evalChar_one, Units.val_one, mul_one]⟩
  left_inv f := ext fun m ↦ by simp [mul_assoc, ← Units.val_mul, ← evalChar_mul]
  right_inv f := ext fun m ↦ by simp [mul_assoc, ← Units.val_mul, ← evalChar_mul]
  map_mul' f h := ext fun m ↦ by
    simp only [mul_coeff, ← tsum_mul_right]; refine tsum_congr fun a ↦ ?_
    rw [show (evalChar m y).val = (evalChar a y).val * (evalChar (m - a) y).val by rw [← Units.val_mul, ← evalChar_add, add_sub_cancel]]; ring
  map_add' _ _ := ext fun _ ↦ add_mul _ _ _
  commutes' c := ext fun m ↦ by simp only [algebraMap_eq_monomial, monomial_coeff]; split_ifs with hm <;> simp [hm]
@[simp] theorem translate_coeff (y : Fin g → Kˣ) (r : PolyannulusRadii g) (f : Polyannulus K g (r.scaleUnits y)) (m : Fin g → ℤ) :
    (translate y r f).coeff m = f.coeff m * (evalChar m y).val := rfl
theorem norm_translate (y : Fin g → Kˣ) (r : PolyannulusRadii g) (f : Polyannulus K g (r.scaleUnits y)) :
    ‖translate y r f‖ = ‖f‖ := by simp only [norm_def, translate_coeff]; congr 1; ext m; exact translate_weight_eq y r (f.coeff m) m

section Eval
variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
section EvalFixed
variable (r : PolyannulusRadii g) (x : Fin g → Lˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i)
include hx
omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist L] [CompleteSpace L] in
private lemma norm_evalTerm_le (f : Polyannulus K g r) (m : Fin g → ℤ) :
    ‖algebraMap K L (f.coeff m) * (evalChar m x).val‖ ≤ ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m := by
  rw [norm_mul, norm_algebraMap', norm_coe_evalChar]; exact mul_le_mul_of_nonneg_left (prod_zpow_le_polyannulusWeight r.pos hx m) (norm_nonneg _)
omit [IsUltrametricDist K] [CompleteSpace K] in
theorem summable_evalTerm (f : Polyannulus K g r) : Summable fun m : Fin g → ℤ ↦ algebraMap K L (f.coeff m) * (evalChar m x).val :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (norm_evalTerm_le r x hx f) f.tendsto_zero
theorem eval_mul_aux (f h : Polyannulus K g r) :
    ∑' m, algebraMap K L ((f * h).coeff m) * (evalChar m x).val =
      (∑' a, algebraMap K L (f.coeff a) * (evalChar a x).val) * ∑' b, algebraMap K L (h.coeff b) * (evalChar b x).val := by
  let T (p : Polyannulus K g r) (m : Fin g → ℤ) := algebraMap K L (p.coeff m) * (evalChar m x).val
  have hf := summable_evalTerm r x hx f; have hh := summable_evalTerm r x hx h
  have hprod : Summable fun p : (Fin g → ℤ) × (Fin g → ℤ) ↦ T f (shearEquiv g p).1 * T h (shearEquiv g p).2 :=
    (shearEquiv g).summable_iff.mpr (hf.mul_of_nonarchimedean hh)
  rw [tsum_mul_tsum_of_nonarchimedean hf hh, ← (shearEquiv g).tsum_eq, hprod.tsum_prod' (summable_slice hprod)]
  refine tsum_congr fun m ↦ ?_
  have hmap : ∑' a, algebraMap K L (f.coeff a * h.coeff (m - a)) = algebraMap K L (∑' a, f.coeff a * h.coeff (m - a)) :=
    ((summable_mul_coeff f h m).hasSum.map (algebraMap K L).toAddMonoidHom (continuous_algebraMap K L)).tsum_eq
  rw [mul_coeff, ← hmap, ← tsum_mul_right]; refine tsum_congr fun a ↦ ?_
  simp only [T, shearEquiv, Equiv.coe_fn_mk, map_mul]
  rw [show (evalChar m x).val = (evalChar a x).val * (evalChar (m - a) x).val by rw [← Units.val_mul, ← evalChar_add, add_sub_cancel]]; ring

/-- Contractive `K`-algebra evaluation `f ↦ ∑_m f_m x^m` at `x` in the closed polyannulus `r`. -/
def eval : Polyannulus K g r →ₐ[K] L where
  toFun f := ∑' m, algebraMap K L (f.coeff m) * (evalChar m x).val
  map_one' := by rw [tsum_eq_single (0 : Fin g → ℤ) (fun m hm ↦ by simp [← monomial_zero_one, hm])]; simp [← monomial_zero_one]
  map_mul' := eval_mul_aux r x hx; map_zero' := by simp
  map_add' f h := by simp only [add_coeff, map_add, add_mul]; exact (summable_evalTerm r x hx f).tsum_add (summable_evalTerm r x hx h)
  commutes' c := by rw [tsum_eq_single (0 : Fin g → ℤ) (fun m hm ↦ by simp [hm])]; simp
theorem eval_apply (f : Polyannulus K g r) : eval r x hx f = ∑' m, algebraMap K L (f.coeff m) * (evalChar m x).val := rfl
@[simp] theorem eval_monomial (m : Fin g → ℤ) (a : K) : eval r x hx (monomial r m a) = algebraMap K L a * (evalChar m x).val := by
  rw [eval_apply, tsum_eq_single m (fun n hn ↦ by simp [hn])]; simp
theorem norm_eval_le (f : Polyannulus K g r) : ‖eval r x hx f‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun m ↦ (norm_evalTerm_le r x hx f m).trans (norm_coeff_mul_weight_le f m)
end EvalFixed

theorem eval_restrict {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) (x : Fin g → Lˣ)
    (hx : ∀ i, r₁.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r₁.R i) (f : Polyannulus K g r₂) :
    eval r₁ x hx (restrict h f) = eval r₂ x (fun i ↦ ⟨(h i).1.trans (hx i).1, (hx i).2.trans (h i).2⟩) f := rfl
theorem eval_translate (y : Fin g → Kˣ) (r : PolyannulusRadii g) (x : Fin g → Lˣ)
    (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i) (f : Polyannulus K g (r.scaleUnits y)) :
    eval r x hx (translate y r f) = eval (r.scaleUnits y) (fun i ↦ Units.map (algebraMap K L : K →* L) (y i) * x i)
      (fun i ↦ by
        change ‖(y i).val‖ * r.ρ i ≤ _ ∧ _ ≤ ‖(y i).val‖ * r.R i
        simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, norm_mul, norm_algebraMap']
        exact ⟨mul_le_mul_of_nonneg_left (hx i).1 (norm_nonneg _), mul_le_mul_of_nonneg_left (hx i).2 (norm_nonneg _)⟩) f := by
  refine tsum_congr fun m ↦ ?_
  have hchar : (evalChar m (fun i ↦ Units.map (algebraMap K L : K →* L) (y i) * x i)).val = algebraMap K L (evalChar m y).val * (evalChar m x).val := by
    change (evalChar m ((Units.map (algebraMap K L : K →* L) ∘ y) * x)).val = _; rw [evalChar_mul, Units.val_mul, ← map_evalChar]; rfl
  rw [translate_coeff, map_mul, hchar, mul_assoc]
end Eval
end Complete
end Polyannulus
end Lib.AlgebraicGeometry.Degeneration
