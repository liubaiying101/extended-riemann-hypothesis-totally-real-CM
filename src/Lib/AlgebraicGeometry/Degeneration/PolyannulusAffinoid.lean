module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import TauCeti.RingTheory.Affinoid.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Affinoidness and 2-Variable Operations for Polyannuli

* `IsValueGroupRadii` and `isAffinoidAlgebra_polyannulus`: polyannuli with radii in `‖Kˣ‖`
  are `K`-affinoid algebras via `MvPowerSeries.restrictedEval₂`.
* `PolyannulusRadii.append`, `PolyannulusRadii.mul`, `Polyannulus.append`, `Polyannulus.inl`,
  `Polyannulus.inr`, `Polyannulus.diagPullback`, and `exists_polyannulus_mul_of_coboundary`:
  2-variable polyannulus operations and the BL84 Step 4 coboundary coefficient extraction lemma.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

section Radii
@[simp] private lemma append_addNat {α : Type*} {g : ℕ} (u v : Fin g → α) (j : Fin g) :
    Fin.append u v (j.addNat g) = v j := by
  rw [show j.addNat g = Fin.natAdd g j from Fin.ext (Nat.add_comm _ _), Fin.append_right]

/-- Concatenate two polyannulus radii into a polyradius in `g₁ + g₂` variables. -/
def PolyannulusRadii.append {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) :
    PolyannulusRadii (g₁ + g₂) where
  ρ := Fin.append r₁.ρ r₂.ρ; R := Fin.append r₁.R r₂.R
  pos := Fin.addCases (fun i ↦ by simpa [Fin.append_left] using r₁.pos i) (fun j ↦ by simpa [Fin.append_right] using r₂.pos j)
  le := Fin.addCases (fun i ↦ by simpa [Fin.append_left] using r₁.le i) (fun j ↦ by simpa [Fin.append_right] using r₂.le j)

@[simp] theorem PolyannulusRadii.append_ρ_castAdd {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (i : Fin g₁) :
    (r₁.append r₂).ρ (Fin.castAdd g₂ i) = r₁.ρ i := Fin.append_left r₁.ρ r₂.ρ i
@[simp] theorem PolyannulusRadii.append_ρ_natAdd {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (j : Fin g₂) :
    (r₁.append r₂).ρ (Fin.natAdd g₁ j) = r₂.ρ j := Fin.append_right r₁.ρ r₂.ρ j
@[simp] theorem PolyannulusRadii.append_R_castAdd {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (i : Fin g₁) :
    (r₁.append r₂).R (Fin.castAdd g₂ i) = r₁.R i := Fin.append_left r₁.R r₂.R i
@[simp] theorem PolyannulusRadii.append_R_natAdd {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (j : Fin g₂) :
    (r₁.append r₂).R (Fin.natAdd g₁ j) = r₂.R j := Fin.append_right r₁.R r₂.R j

theorem polyannulusWeight_append {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (m : Fin g₁ → ℤ) (n : Fin g₂ → ℤ) :
    polyannulusWeight (r₁.append r₂).ρ (r₁.append r₂).R (Fin.append m n) =
      polyannulusWeight r₁.ρ r₁.R m * polyannulusWeight r₂.ρ r₂.R n := by
  simp only [polyannulusWeight, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [PolyannulusRadii.append_R_castAdd, PolyannulusRadii.append_ρ_castAdd, Fin.append_left]
  · rw [PolyannulusRadii.append_R_natAdd, PolyannulusRadii.append_ρ_natAdd, Fin.append_right]

/-- Pointwise product of two polyannulus radii: `[ρ₁ * ρ₂, R₁ * R₂]`. -/
def PolyannulusRadii.mul {g : ℕ} (r₁ r₂ : PolyannulusRadii g) : PolyannulusRadii g where
  ρ i := r₁.ρ i * r₂.ρ i; R i := r₁.R i * r₂.R i
  pos i := mul_pos (r₁.pos i) (r₂.pos i)
  le i := mul_le_mul (r₁.le i) (r₂.le i) (r₂.pos i).le ((r₁.pos i).le.trans (r₁.le i))

theorem polyannulusWeight_mul_self {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) :
    polyannulusWeight (r.mul r).ρ (r.mul r).R m = polyannulusWeight r.ρ r.R m * polyannulusWeight r.ρ r.R m := by
  simp only [polyannulusWeight, PolyannulusRadii.mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> exact mul_zpow _ _ _

theorem PolyannulusRadii.unit_le_mul {g : ℕ} {r : PolyannulusRadii g} (hr : PolyannulusRadii.unit g ≤ r) :
    PolyannulusRadii.unit g ≤ r.mul r := fun i ↦
  ⟨(mul_le_mul (hr i).1 (hr i).1 (r.pos i).le zero_le_one).trans_eq (mul_one _),
   by simpa [PolyannulusRadii.unit, PolyannulusRadii.mul] using one_le_mul_of_one_le_of_one_le (hr i).2 (hr i).2⟩

/-- Value-group radii condition: every inner and outer radius is the norm of a unit in `Kˣ`. -/
def IsValueGroupRadii (K : Type*) [NormedField K] {g : ℕ} (r : PolyannulusRadii g) : Prop :=
  ∀ i, (∃ a : Kˣ, r.ρ i = ‖(a : K)‖) ∧ (∃ b : Kˣ, r.R i = ‖(b : K)‖)

theorem isValueGroupRadii_unit (K : Type*) [NormedField K] (g : ℕ) : IsValueGroupRadii K (PolyannulusRadii.unit g) :=
  fun _ ↦ ⟨⟨1, by simp [PolyannulusRadii.unit]⟩, ⟨1, by simp [PolyannulusRadii.unit]⟩⟩

theorem isValueGroupRadii_pow {K : Type*} [NormedField K] {g : ℕ} (r : PolyannulusRadii g)
    {ϖ : K} (hϖ : ϖ ≠ 0) (k : ℤ) (hρ : ∀ i, r.ρ i = ‖ϖ‖ ^ k) (hR : ∀ i, r.R i = ‖ϖ‖ ^ (-k)) : IsValueGroupRadii K r := fun i ↦
  ⟨⟨Units.mk0 ϖ hϖ ^ k, by rw [hρ, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow]⟩,
   ⟨Units.mk0 ϖ hϖ ^ (-k), by rw [hR, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow]⟩⟩

theorem isValueGroupRadii_append {K : Type*} [NormedField K] {g₁ g₂ : ℕ} {r₁ : PolyannulusRadii g₁}
    {r₂ : PolyannulusRadii g₂} (h₁ : IsValueGroupRadii K r₁) (h₂ : IsValueGroupRadii K r₂) : IsValueGroupRadii K (r₁.append r₂) :=
  Fin.addCases (fun i ↦ by simpa [Fin.append_left, PolyannulusRadii.append] using h₁ i) (fun j ↦ by simpa [PolyannulusRadii.append] using h₂ j)

theorem isValueGroupRadii_mul {K : Type*} [NormedField K] {g : ℕ} {r₁ r₂ : PolyannulusRadii g}
    (h₁ : IsValueGroupRadii K r₁) (h₂ : IsValueGroupRadii K r₂) : IsValueGroupRadii K (r₁.mul r₂) := fun i ↦ by
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := h₁ i; obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := h₂ i
  exact ⟨⟨a₁ * a₂, by simp [PolyannulusRadii.mul, ha₁, ha₂]⟩, ⟨b₁ * b₂, by simp [PolyannulusRadii.mul, hb₁, hb₂]⟩⟩
end Radii

section Affinoid
private def toExp {g : ℕ} (m : Fin g → ℤ) : Fin (g + g) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.append (fun i ↦ (m i).toNat) (fun i ↦ (-m i).toNat))
private def fromExp {g : ℕ} (t : Fin (g + g) →₀ ℕ) : Fin g → ℤ :=
  fun i ↦ (t (Fin.castAdd g i) : ℤ) - (t (Fin.natAdd g i) : ℤ)
private def isReducedExp {g : ℕ} (t : Fin (g + g) →₀ ℕ) : Prop := ∀ i : Fin g, t (Fin.castAdd g i) = 0 ∨ t (Fin.natAdd g i) = 0
private lemma toExp_castAdd {g : ℕ} (m : Fin g → ℤ) (i : Fin g) : toExp m (Fin.castAdd g i) = (m i).toNat := by
  dsimp [toExp]; exact Fin.append_left _ _ i
private lemma toExp_natAdd {g : ℕ} (m : Fin g → ℤ) (i : Fin g) : toExp m (Fin.natAdd g i) = (-m i).toNat := by
  dsimp [toExp]; exact Fin.append_right _ _ i
private lemma toExp_fromExp {g : ℕ} {t : Fin (g + g) →₀ ℕ} (ht : isReducedExp t) : toExp (fromExp t) = t := by
  ext j; refine Fin.addCases (motive := fun j ↦ toExp (fromExp t) j = t j) (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [toExp_castAdd, fromExp]; rcases ht i with h | h <;> simp only [h, Nat.cast_zero, sub_zero, zero_sub] <;> omega
  · rw [toExp_natAdd, fromExp]; rcases ht i with h | h <;> simp only [h, Nat.cast_zero, sub_zero, zero_sub] <;> omega
private lemma monomial_pow {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) (a : K) (k : ℕ) : Polyannulus.monomial r m a ^ k = Polyannulus.monomial r (k • m) (a ^ k) := by
  induction k with | zero => simp [Polyannulus.monomial_zero_one] | succ k ih => rw [pow_succ, ih, Polyannulus.monomial_mul, succ_nsmul, pow_succ]
private lemma monomial_prod {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (r : PolyannulusRadii g) {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → Fin g → ℤ) (c : ι → K) :
    ∏ i ∈ s, Polyannulus.monomial r (m i) (c i) = Polyannulus.monomial r (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp [Polyannulus.monomial_zero_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, ih, Polyannulus.monomial_mul, Finset.sum_insert ha, Finset.prod_insert ha]

/-- A closed polyannulus with radii in the value group `‖Kˣ‖` is a `K`-affinoid algebra. -/
theorem isAffinoidAlgebra_polyannulus {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g}
    (hr : IsValueGroupRadii K r) : TauCeti.IsAffinoidAlgebra K (Polyannulus K g r) := by
  classical
  rw [TauCeti.isAffinoidAlgebra_iff]
  choose a ha using fun i ↦ (hr i).1; choose b hb using fun i ↦ (hr i).2
  have hw_single (i : Fin g) (z : ℤ) : polyannulusWeight r.ρ r.R (Pi.single i z) = (if 0 ≤ z then r.R i else r.ρ i) ^ z :=
    (Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans (by simp)
  let gen : Fin (g + g) → Polyannulus K g r :=
    Fin.append (fun i ↦ Polyannulus.monomial r (Pi.single i 1) ((b i)⁻¹ : K)) (fun i ↦ Polyannulus.monomial r (Pi.single i (-1)) (a i : K))
  have hgen : ∀ j : Fin (g + g), ‖gen j‖ ≤ (1 : ℝ) :=
    Fin.addCases (fun i ↦ by simp [gen, Fin.append_left, Polyannulus.norm_monomial, hw_single, hb i, norm_ne_zero_iff.mpr (b i).ne_zero])
      (fun i ↦ by simp [gen, Polyannulus.norm_monomial, hw_single, ha i, norm_ne_zero_iff.mpr (a i).ne_zero])
  let π : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ 1) →ₐ[K] Polyannulus K g r :=
    { toRingHom := _root_.MvPowerSeries.restrictedEval₂ (algebraMap K (Polyannulus K g r)) gen (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial]) hgen
      commutes' c := _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ c }
  refine ⟨g + g, π, fun f ↦ ?_⟩
  let scaleCoeff (m : Fin g → ℤ) : K := ∏ i : Fin g, if 0 ≤ m i then (b i : K) ^ (m i).toNat else ((a i)⁻¹ : K) ^ (-m i).toNat
  let F : _root_.MvPowerSeries (Fin (g + g)) K := fun t ↦ if isReducedExp t then f.coeff (fromExp t) * scaleCoeff (fromExp t) else 0
  have hfrom (m : Fin g → ℤ) : fromExp (toExp m) = m := by ext i; rw [fromExp, toExp_castAdd, toExp_natAdd]; omega
  have hred_m (m : Fin g → ℤ) : isReducedExp (toExp m) := fun i ↦ by rw [toExp_castAdd, toExp_natAdd]; omega
  have hFcoeff (m : Fin g → ℤ) : _root_.MvPowerSeries.coeff (toExp m) F = f.coeff m * scaleCoeff m := by
    change (if isReducedExp (toExp m) then _ else 0) = _; simp [hred_m m, hfrom]
  have hFnorm (m : Fin g → ℤ) : ‖_root_.MvPowerSeries.coeff (toExp m) F‖ = ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m := by
    rw [hFcoeff, norm_mul, polyannulusWeight]; congr 1; simp only [scaleCoeff, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hm
    · rw [norm_pow, ← hb i, ← zpow_natCast, Int.toNat_of_nonneg hm]
    · rw [norm_pow, norm_inv, ← ha i, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  have hF : _root_.MvPowerSeries.IsRestricted (fun _ : Fin (g + g) ↦ (1 : ℝ)) F := by
    rw [_root_.MvPowerSeries.IsRestricted, Metric.tendsto_nhds]; intro ε hε
    have hf := f.tendsto_zero.eventually (gt_mem_nhds hε); rw [eventually_cofinite] at hf ⊢
    refine (hf.image toExp).subset fun t ht ↦ ?_
    have hprod : (t.prod fun _ e ↦ (1 : ℝ) ^ e) = 1 := by simp [Finsupp.prod]
    have hprod_nonneg : 0 ≤ t.prod fun _ e ↦ (1 : ℝ) ^ e := by rw [hprod]; exact zero_le_one
    simp only [Set.mem_ofPred_eq, not_lt, dist_zero_right] at ht
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hprod_nonneg, hprod, mul_one] at ht
    by_cases hred : isReducedExp t
    · refine ⟨fromExp t, ?_, toExp_fromExp hred⟩; simpa only [Set.mem_ofPred_eq, not_lt, ← hFnorm (fromExp t), toExp_fromExp hred] using ht
    · exfalso; have h0 : _root_.MvPowerSeries.coeff t F = 0 := by change (if isReducedExp t then _ else 0) = 0; simp [hred]
      rw [h0, norm_zero] at ht; exact not_lt.mpr ht hε
  refine ⟨⟨F, hF⟩, Polyannulus.ext fun n ↦ ?_⟩
  let coeffHom : Polyannulus K g r →+ K := { toFun := (·.coeff n), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous coeffHom := AddMonoidHomClass.continuous_of_bound coeffHom (polyannulusWeight r.ρ r.R n)⁻¹ fun g ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ (polyannulusWeight_pos r.pos r.le n)]; exact Polyannulus.norm_coeff_mul_weight_le g n
  have hsum := (_root_.MvPowerSeries.hasSum_restrictedEval₂ (algebraMap K (Polyannulus K g r)) gen
    (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial]) hgen ⟨F, hF⟩).map coeffHom hcont
  have hterm (m : Fin g → ℤ) : TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g r)) gen F (toExp m) = Polyannulus.monomial r m (f.coeff m) := by
    rw [TauCeti.Huber.weightedEvalTerm_def, hFcoeff, Polyannulus.algebraMap_eq_monomial, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
    have hpair (i : Fin g) : gen (Fin.castAdd g i) ^ (toExp m (Fin.castAdd g i)) * gen (Fin.natAdd g i) ^ (toExp m (Fin.natAdd g i)) =
        Polyannulus.monomial r (Pi.single i (m i)) ((((b i)⁻¹ : K) ^ (m i).toNat) * ((a i : K) ^ (-m i).toNat)) := by
      simp only [gen, toExp_castAdd, toExp_natAdd, Fin.append_left, Fin.append_right, monomial_pow, Polyannulus.monomial_mul]
      congr 1; ext j; by_cases hj : j = i <;> simp [hj]; omega
    simp_rw [hpair, monomial_prod, Polyannulus.monomial_mul, zero_add]
    have hprod_cancel : scaleCoeff m * ∏ i : Fin g, (((b i)⁻¹ : K) ^ (m i).toNat * (a i : K) ^ (-m i).toNat) = 1 := by
      simp only [scaleCoeff, ← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun i _ ↦ ?_
      split_ifs with hm
      · rw [Int.toNat_of_nonpos (by omega : -m i ≤ 0), pow_zero, mul_one, ← mul_pow, mul_inv_cancel₀ (b i).ne_zero, one_pow]
      · rw [Int.toNat_of_nonpos (by omega : m i ≤ 0), pow_zero, one_mul, ← mul_pow, inv_mul_cancel₀ (a i).ne_zero, one_pow]
    rw [show (∑ i : Fin g, Pi.single i (m i)) = m from funext fun j ↦ by simp, mul_assoc, hprod_cancel, mul_one]
  have hres : coeffHom (π ⟨F, hF⟩) = coeffHom (TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g r)) gen F (toExp n)) :=
    hsum.unique (hasSum_single (toExp n) fun t ht ↦ by
      change coeffHom (TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g r)) gen F t) = 0
      by_cases hred : isReducedExp t
      · have hne : fromExp t ≠ n := fun h ↦ ht (by rw [← h, toExp_fromExp hred])
        rw [← toExp_fromExp hred, hterm]; simp [coeffHom, hne.symm]
      · have h0 : _root_.MvPowerSeries.coeff t F = 0 := by change (if isReducedExp t then _ else 0) = 0; simp [hred]
        rw [TauCeti.Huber.weightedEvalTerm_def, h0, map_zero, zero_mul, map_zero])
  rw [hterm n] at hres; simpa [coeffHom, Polyannulus.monomial_coeff] using hres
end Affinoid

section TwoVar
variable {K : Type*} [NormedField K]

private def appendIntEquiv {g₁ g₂ : ℕ} : (Fin g₁ → ℤ) × (Fin g₂ → ℤ) ≃+ (Fin (g₁ + g₂) → ℤ) where
  toFun p := Fin.append p.1 p.2
  invFun k := (fun i ↦ k (Fin.castAdd g₂ i), fun j ↦ k (Fin.natAdd g₁ j))
  left_inv p := Prod.ext (funext fun i ↦ Fin.append_left _ _ i) (funext fun j ↦ Fin.append_right _ _ j)
  right_inv k := funext fun j ↦ by
    obtain hj | hj := lt_or_ge (j : ℕ) g₁
    · rw [show j = Fin.castAdd g₂ ⟨j, hj⟩ from Fin.ext rfl]; exact Fin.append_left _ _ _
    · rw [show j = Fin.natAdd g₁ ⟨j - g₁, by omega⟩ from Fin.ext (by simp; omega)]; exact Fin.append_right _ _ _
  map_add' p q := funext fun j ↦ by
    obtain hj | hj := lt_or_ge (j : ℕ) g₁
    · rw [show j = Fin.castAdd g₂ ⟨j, hj⟩ from Fin.ext rfl]
      simp only [Pi.add_apply, Fin.append_left]; rfl
    · rw [show j = Fin.natAdd g₁ ⟨j - g₁, by omega⟩ from Fin.ext (by simp; omega)]
      simp only [Pi.add_apply, Fin.append_right]; rfl

theorem append_eq_zero_iff {g₁ g₂ : ℕ} (m : Fin g₁ → ℤ) (n : Fin g₂ → ℤ) : Fin.append m n = 0 ↔ m = 0 ∧ n = 0 :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa [Fin.append_left] using congrFun h (Fin.castAdd g₂ i),
    funext fun j ↦ by simpa [Fin.append_right] using congrFun h (Fin.natAdd g₁ j)⟩,
   fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; exact (appendIntEquiv (g₁ := g₁) (g₂ := g₂)).map_zero⟩

theorem append_tendsto_zero {g₁ g₂ : ℕ} {r₁ : PolyannulusRadii g₁} {r₂ : PolyannulusRadii g₂}
    (f₁ : Polyannulus K g₁ r₁) (f₂ : Polyannulus K g₂ r₂) :
    Tendsto (fun k ↦ ‖f₁.coeff (fun i ↦ k (Fin.castAdd g₂ i)) * f₂.coeff (fun j ↦ k (Fin.natAdd g₁ j))‖ *
      polyannulusWeight (r₁.append r₂).ρ (r₁.append r₂).R k) cofinite (𝓝 0) :=
  ((tendsto_mul_cofinite_nhds_zero f₁.tendsto_zero f₂.tendsto_zero).comp
    (appendIntEquiv (g₁ := g₁) (g₂ := g₂)).symm.injective.tendsto_cofinite).congr fun k ↦ by
      have hk : k = Fin.append (fun i ↦ k (Fin.castAdd g₂ i)) (fun j ↦ k (Fin.natAdd g₁ j)) := (appendIntEquiv.apply_symm_apply k).symm
      have h1 : ((appendIntEquiv (g₁ := g₁) (g₂ := g₂)).symm k).1 = fun i ↦ k (Fin.castAdd g₂ i) := rfl
      have h2 : ((appendIntEquiv (g₁ := g₁) (g₂ := g₂)).symm k).2 = fun j ↦ k (Fin.natAdd g₁ j) := rfl
      conv_rhs => rw [hk, polyannulusWeight_append]
      simp only [Function.comp_apply, h1, h2, norm_mul]; simp_rw [Fin.append_left, Fin.append_right]; ring

/-- External product `(f₁, f₂) ↦ f₁(x) * f₂(y)` in `Polyannulus K (g₁ + g₂) (r₁.append r₂)`. -/
def Polyannulus.append {g₁ g₂ : ℕ} {r₁ : PolyannulusRadii g₁} {r₂ : PolyannulusRadii g₂}
    (f₁ : Polyannulus K g₁ r₁) (f₂ : Polyannulus K g₂ r₂) : Polyannulus K (g₁ + g₂) (r₁.append r₂) :=
  ⟨fun k ↦ f₁.coeff (fun i ↦ k (Fin.castAdd g₂ i)) * f₂.coeff (fun j ↦ k (Fin.natAdd g₁ j)), append_tendsto_zero f₁ f₂⟩

@[simp] theorem Polyannulus.append_coeff {g₁ g₂ : ℕ} {r₁ : PolyannulusRadii g₁} {r₂ : PolyannulusRadii g₂}
    (f₁ : Polyannulus K g₁ r₁) (f₂ : Polyannulus K g₂ r₂) (m : Fin g₁ → ℤ) (n : Fin g₂ → ℤ) :
    (f₁.append f₂).coeff (Fin.append m n) = f₁.coeff m * f₂.coeff n := by
  change f₁.coeff _ * f₂.coeff _ = _; simp_rw [Fin.append_left, Fin.append_right]

section AlgTwoVar
variable [IsUltrametricDist K]

theorem diag_tendsto_zero {g : ℕ} (r : PolyannulusRadii g) (F : Polyannulus K (g + g) (r.append r)) :
    Tendsto (fun k ↦ ‖∑' m : Fin g → ℤ, F.coeff (Fin.append m (k - m))‖ * polyannulusWeight r.ρ r.R k) cofinite (𝓝 0) := by
  let w := polyannulusWeight r.ρ r.R; have hw := polyannulusWeight_pos r.pos r.le
  rw [Metric.tendsto_nhds]; intro ε hε
  have hF := F.tendsto_zero.eventually (gt_mem_nhds (half_pos hε)); rw [eventually_cofinite] at hF ⊢
  let sumMap (p : Fin (g + g) → ℤ) : Fin g → ℤ := (fun i ↦ p (Fin.castAdd g i)) + (fun i ↦ p (Fin.natAdd g i))
  refine (hF.image sumMap).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw k).le)] at hk
  by_contra hmem
  have hle : ∀ m : Fin g → ℤ, ‖F.coeff (Fin.append m (k - m))‖ ≤ (ε / 2) / w k := fun m ↦ by
    have hm : Fin.append m (k - m) ∉ {p | ¬ ‖F.coeff p‖ * polyannulusWeight (r.append r).ρ (r.append r).R p < ε / 2} :=
      fun hp ↦ hmem ⟨Fin.append m (k - m), hp, funext fun i ↦ by simp [sumMap, Fin.append_left]⟩
    simp only [Set.mem_ofPred_eq, not_not, polyannulusWeight_append] at hm; rw [le_div_iff₀ (hw k)]
    exact (mul_le_mul_of_nonneg_left (by simpa [add_sub_cancel] using polyannulusWeight_add_le r.pos r.le m (k - m)) (norm_nonneg _)).trans hm.le
  exact hk (((le_div_iff₀ (hw k)).mp <| IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (half_pos hε).le (hw k).le) hle).trans_lt (half_lt_self hε))

variable [CompleteSpace K]

theorem append_mul {g₁ g₂ : ℕ} {r₁ : PolyannulusRadii g₁} {r₂ : PolyannulusRadii g₂}
    (f₁ h₁ : Polyannulus K g₁ r₁) (f₂ h₂ : Polyannulus K g₂ r₂) : (f₁ * h₁).append (f₂ * h₂) = f₁.append f₂ * h₁.append h₂ := by
  ext k; obtain ⟨⟨m, n⟩, rfl⟩ := appendIntEquiv.surjective k
  change ((f₁ * h₁).append (f₂ * h₂)).coeff (Fin.append m n) = (f₁.append f₂ * h₁.append h₂).coeff (Fin.append m n)
  rw [Polyannulus.append_coeff, Polyannulus.mul_coeff, Polyannulus.mul_coeff, Polyannulus.mul_coeff,
    tsum_mul_tsum_of_nonarchimedean (Polyannulus.summable_mul_coeff f₁ h₁ m) (Polyannulus.summable_mul_coeff f₂ h₂ n),
    ← (appendIntEquiv (g₁ := g₁) (g₂ := g₂)).toEquiv.tsum_eq (fun p ↦ (f₁.append f₂).coeff p * (h₁.append h₂).coeff (Fin.append m n - p))]
  refine tsum_congr fun p ↦ ?_
  have happ : appendIntEquiv.toEquiv p = Fin.append p.1 p.2 := rfl
  have hsub : Fin.append m n - Fin.append p.1 p.2 = Fin.append (m - p.1) (n - p.2) := ((appendIntEquiv (g₁ := g₁) (g₂ := g₂)).map_sub (m, n) p).symm
  rw [happ, hsub, Polyannulus.append_coeff, Polyannulus.append_coeff]; ring

theorem append_one_left {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (c : K) :
    (algebraMap K (Polyannulus K g₁ r₁) c).append (1 : Polyannulus K g₂ r₂) = algebraMap K _ c := by
  ext k; obtain ⟨⟨m, n⟩, rfl⟩ := appendIntEquiv.surjective k
  rw [← Polyannulus.monomial_zero_one (r := r₂)]
  simp only [Polyannulus.algebraMap_eq_monomial, appendIntEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Polyannulus.append_coeff, Polyannulus.monomial_coeff, append_eq_zero_iff]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

theorem append_one_right {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (c : K) :
    (1 : Polyannulus K g₁ r₁).append (algebraMap K (Polyannulus K g₂ r₂) c) = algebraMap K _ c := by
  ext k; obtain ⟨⟨m, n⟩, rfl⟩ := appendIntEquiv.surjective k
  rw [← Polyannulus.monomial_zero_one (r := r₁)]
  simp only [Polyannulus.algebraMap_eq_monomial, appendIntEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Polyannulus.append_coeff, Polyannulus.monomial_coeff, append_eq_zero_iff]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

/-- First-factor embedding `f(x) ↦ f(x)` into `Polyannulus K (g₁ + g₂) (r₁.append r₂)`. -/
def Polyannulus.inl {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) :
    Polyannulus K g₁ r₁ →ₐ[K] Polyannulus K (g₁ + g₂) (r₁.append r₂) where
  toFun f := f.append 1
  map_one' := by rw [← map_one (algebraMap K (Polyannulus K g₁ r₁)), append_one_left, map_one]
  map_mul' f h := by simpa only [mul_one] using append_mul f h (1 : Polyannulus K g₂ r₂) 1
  map_zero' := by ext k; simp [Polyannulus.append]
  map_add' f h := by ext k; simp [Polyannulus.append, add_mul]
  commutes' := append_one_left r₁ r₂

/-- Second-factor embedding `f(y) ↦ f(y)` into `Polyannulus K (g₁ + g₂) (r₁.append r₂)`. -/
def Polyannulus.inr {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) :
    Polyannulus K g₂ r₂ →ₐ[K] Polyannulus K (g₁ + g₂) (r₁.append r₂) where
  toFun f := (1 : Polyannulus K g₁ r₁).append f
  map_one' := by rw [← map_one (algebraMap K (Polyannulus K g₂ r₂)), append_one_right, map_one]
  map_mul' f h := by simpa only [one_mul] using append_mul (1 : Polyannulus K g₁ r₁) 1 f h
  map_zero' := by ext k; simp [Polyannulus.append]
  map_add' f h := by ext k; simp [Polyannulus.append, mul_add]
  commutes' := append_one_right r₁ r₂

theorem summable_diag {g : ℕ} (r : PolyannulusRadii g) (F : Polyannulus K (g + g) (r.append r)) (k : Fin g → ℤ) :
    Summable fun m : Fin g → ℤ ↦ F.coeff (Fin.append m (k - m)) := by
  let w := polyannulusWeight r.ρ r.R; have hw := polyannulusWeight_pos r.pos r.le
  have hinj : Function.Injective (fun m : Fin g → ℤ ↦ Fin.append m (k - m)) := fun _ _ h ↦
    funext fun i ↦ by simpa [Fin.append_left] using congrFun h (Fin.castAdd g i)
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm
    (a := fun m ↦ (‖F.coeff (Fin.append m (k - m))‖ * polyannulusWeight (r.append r).ρ (r.append r).R (Fin.append m (k - m))) / w k)
    (fun m ↦ by rw [le_div_iff₀ (hw k), polyannulusWeight_append]; exact mul_le_mul_of_nonneg_left (by simpa [add_sub_cancel] using polyannulusWeight_add_le r.pos r.le m (k - m)) (norm_nonneg _))
    (by simpa using (F.tendsto_zero.comp hinj.tendsto_cofinite).div_const (w k))

/-- Diagonal pullback `F(x, y) ↦ F(x, x)` from `Polyannulus K (g + g) (r.append r)` to `Polyannulus K g r`. -/
def Polyannulus.diagPullback {g : ℕ} (r : PolyannulusRadii g) :
    Polyannulus K (g + g) (r.append r) →ₐ[K] Polyannulus K g r where
  toFun F := ⟨fun k ↦ ∑' m : Fin g → ℤ, F.coeff (Fin.append m (k - m)), diag_tendsto_zero r F⟩
  map_one' := by
    ext k; change ∑' m, (Polyannulus.monomial (r.append r) 0 (1 : K)).coeff (Fin.append m (k - m)) = (Polyannulus.monomial r 0 (1 : K)).coeff k
    rw [tsum_eq_single (0 : Fin g → ℤ)]
    · by_cases hk : k = 0 <;> simp only [Polyannulus.monomial_coeff, append_eq_zero_iff, hk] <;> simp [hk]
    · intro m hm; simp only [Polyannulus.monomial_coeff, append_eq_zero_iff]; simp [hm]
  map_mul' F₁ F₂ := by
    ext k; simp only [Polyannulus.mul_coeff]
    let w := polyannulusWeight r.ρ r.R; let W := polyannulusWeight (r.append r).ρ (r.append r).R; have hw := polyannulusWeight_pos r.pos r.le
    let Φ : (Fin g → ℤ) × (Fin g → ℤ) × (Fin g → ℤ) → K := fun t ↦ F₁.coeff (Fin.append t.1 t.2.1) * F₂.coeff (Fin.append t.2.2 (k - t.1 - t.2.1 - t.2.2))
    let emb : (Fin g → ℤ) × (Fin g → ℤ) × (Fin g → ℤ) → (Fin (g + g) → ℤ) × (Fin (g + g) → ℤ) := fun t ↦ (Fin.append t.1 t.2.1, Fin.append t.2.2 (k - t.1 - t.2.1 - t.2.2))
    have hemb : Function.Injective emb := fun t₁ t₂ h ↦ Prod.ext
      (funext fun i ↦ by simpa [emb, Fin.append_left] using congrFun (Prod.mk.inj h).1 (Fin.castAdd g i))
      (Prod.ext (funext fun j ↦ by simpa [emb] using congrFun (Prod.mk.inj h).1 (Fin.natAdd g j))
        (funext fun i ↦ by simpa [emb, Fin.append_left] using congrFun (Prod.mk.inj h).2 (Fin.castAdd g i)))
    have hΦ : Summable Φ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm
      (a := fun t ↦ (‖F₁.coeff (emb t).1‖ * W (emb t).1) * (‖F₂.coeff (emb t).2‖ * W (emb t).2) / w k)
      (fun t ↦ by
        have hw2 := (polyannulusWeight_add_le r.pos r.le (t.1 + t.2.1) (k - t.1 - t.2.1)).trans
          (mul_le_mul (polyannulusWeight_add_le r.pos r.le t.1 t.2.1) (by simpa [add_sub_cancel] using polyannulusWeight_add_le r.pos r.le t.2.2 (k - t.1 - t.2.1 - t.2.2)) (hw _).le (mul_pos (hw _) (hw _)).le)
        rw [show t.1 + t.2.1 + (k - t.1 - t.2.1) = k by abel] at hw2; rw [le_div_iff₀ (hw k)]
        calc ‖Φ t‖ * w k ≤ (‖F₁.coeff (emb t).1‖ * ‖F₂.coeff (emb t).2‖) * ((w t.1 * w t.2.1) * (w t.2.2 * w (k - t.1 - t.2.1 - t.2.2))) := by
              simp only [Φ, emb, norm_mul]; exact mul_le_mul_of_nonneg_left hw2 (by positivity)
          _ = _ := by simp only [emb, W, polyannulusWeight_append]; ring)
      (by simpa using ((tendsto_mul_cofinite_nhds_zero F₁.tendsto_zero F₂.tendsto_zero).comp hemb.tendsto_cofinite).div_const (w k))
    let eL : (Fin g → ℤ) × (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) × (Fin g → ℤ) :=
      ⟨fun t ↦ (t.2.1, t.2.2, t.1 - t.2.1), fun t ↦ (t.1 + t.2.2, t.1, t.2.1),
       fun t ↦ Prod.ext (add_sub_cancel _ _) (Prod.ext rfl rfl), fun t ↦ Prod.ext rfl (Prod.ext rfl (add_sub_cancel_left _ _))⟩
    let eR : (Fin g → ℤ) × (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) × (Fin g → ℤ) :=
      ⟨fun t ↦ (t.2.1, t.1 - t.2.1, t.2.2), fun t ↦ (t.1 + t.2.1, t.1, t.2.2),
       fun t ↦ Prod.ext (add_sub_cancel _ _) (Prod.ext rfl rfl), fun t ↦ Prod.ext rfl (Prod.ext (add_sub_cancel_left _ _) rfl)⟩
    have hL : (∑' m : Fin g → ℤ, ∑' p : Fin (g + g) → ℤ, F₁.coeff p * F₂.coeff (Fin.append m (k - m) - p)) = ∑' t, Φ t := by
      have hΦL : Summable fun t ↦ Φ (eL t) := eL.summable_iff.mpr hΦ
      rw [← eL.tsum_eq Φ, hΦL.tsum_prod' (fun m ↦ hΦL.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)]
      refine tsum_congr fun m ↦ ?_
      have hΦLm : Summable fun p : (Fin g → ℤ) × (Fin g → ℤ) ↦ Φ (eL (m, p)) := hΦL.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
      have hsub (p : (Fin g → ℤ) × (Fin g → ℤ)) : Φ (eL (m, p)) = F₁.coeff (appendIntEquiv.toEquiv p) * F₂.coeff (Fin.append m (k - m) - appendIntEquiv.toEquiv p) := by
        simp only [Φ, eL, appendIntEquiv, AddEquiv.toEquiv_eq_coe, Equiv.coe_fn_mk]; congr 2; ext j
        refine Fin.addCases (motive := fun j ↦ Fin.append (m - p.1) (k - p.1 - p.2 - (m - p.1)) j = (Fin.append m (k - m) - Fin.append p.1 p.2) j)
          (fun i ↦ by simp [Fin.append_left]) (fun i ↦ by simp [append_addNat]; abel) j
      rw [← (appendIntEquiv (g₁ := g) (g₂ := g)).toEquiv.tsum_eq (fun p ↦ F₁.coeff p * F₂.coeff (Fin.append m (k - m) - p)),
        tsum_congr fun p ↦ (hsub p).symm]
    have hR : (∑' a : Fin g → ℤ, (∑' m₁, F₁.coeff (Fin.append m₁ (a - m₁))) * (∑' m₂, F₂.coeff (Fin.append m₂ (k - a - m₂)))) = ∑' t, Φ t := by
      have hΦR : Summable fun t ↦ Φ (eR t) := eR.summable_iff.mpr hΦ
      rw [← eR.tsum_eq Φ, hΦR.tsum_prod' (fun a ↦ hΦR.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)]
      refine tsum_congr fun a ↦ ?_
      have hsub (p : (Fin g → ℤ) × (Fin g → ℤ)) : Φ (eR (a, p)) = F₁.coeff (Fin.append p.1 (a - p.1)) * F₂.coeff (Fin.append p.2 (k - a - p.2)) := by
        simp only [Φ, eR, Equiv.coe_fn_mk]; congr 3; abel
      rw [tsum_mul_tsum_of_nonarchimedean (summable_diag r F₁ a) (summable_diag r F₂ (k - a))]
      exact tsum_congr fun p ↦ (hsub p).symm
    exact hL.trans hR.symm
  map_zero' := by ext k; simp
  map_add' F₁ F₂ := by ext k; exact (summable_diag r F₁ k).tsum_add (summable_diag r F₂ k)
  commutes' c := by
    ext k; change ∑' m, (Polyannulus.monomial (r.append r) 0 c).coeff (Fin.append m (k - m)) = (Polyannulus.monomial r 0 c).coeff k
    rw [tsum_eq_single (0 : Fin g → ℤ)]
    · by_cases hk : k = 0 <;> simp only [Polyannulus.monomial_coeff, append_eq_zero_iff, hk] <;> simp [hk]
    · intro m hm; simp only [Polyannulus.monomial_coeff, append_eq_zero_iff]; simp [hm]
end AlgTwoVar

/-- **2-variable coboundary coefficient extraction lemma (BL84 Step 4)**:
if `F : Polyannulus K (g + g) (r.append r)` and `h : Polyannulus K g (unit g)` satisfy the
coboundary identity `F(x, y) = -h(x * y) + h(x) + h(y)` on coefficients, then `h` converges
on the squared polyannulus `r.mul r`. -/
theorem exists_polyannulus_mul_of_coboundary {g : ℕ} {r : PolyannulusRadii g}
    (F : Polyannulus K (g + g) (r.append r)) (h : Polyannulus K g (PolyannulusRadii.unit g))
    (hF : ∀ m n : Fin g → ℤ, F.coeff (Fin.append m n) =
      -(if m = n then h.coeff m else 0) + (if n = 0 then h.coeff m else 0) + (if m = 0 then h.coeff n else 0)) :
    ∃ h' : Polyannulus K g (r.mul r), ∀ m, h'.coeff m = h.coeff m := by
  have hconv : Tendsto (fun m ↦ ‖h.coeff m‖ * polyannulusWeight (r.mul r).ρ (r.mul r).R m) cofinite (𝓝 0) := by
    have hinj : Function.Injective (fun m : Fin g → ℤ ↦ Fin.append m m) := fun m₁ m₂ hm ↦
      funext fun i ↦ by simpa [Fin.append_left] using congrFun hm (Fin.castAdd g i)
    refine (F.tendsto_zero.comp hinj.tendsto_cofinite).congr' ?_
    filter_upwards [eventually_cofinite.mpr (by simp : {m : Fin g → ℤ | ¬ m ≠ 0}.Finite)] with m hm
    have hc : F.coeff (Fin.append m m) = -h.coeff m := by simpa [hm] using hF m m
    simp only [Function.comp_apply, hc, norm_neg, polyannulusWeight_append, polyannulusWeight_mul_self]
  exact ⟨⟨h.coeff, hconv⟩, fun _ ↦ rfl⟩
end TwoVar
end Lib.AlgebraicGeometry.Degeneration
