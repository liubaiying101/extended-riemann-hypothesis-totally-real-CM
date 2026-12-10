module

public import Lib.AlgebraicGeometry.Degeneration.UnitsLaurentTate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Factors of Automorphy on Analytic Tori

Develops `logNorm`, `IsPeriodLattice`, `EntireAutomorphyFactor` on `(𝔾_m^g)^an`, canonical
monomial decomposition via `entireLaurentUnitsEquiv`, `valBilin` / `valQuad`, and strict positive
definiteness of `valBilin` when a nonzero equivariant entire section exists.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

/-! ### Log-norm homomorphism and period lattices -/

section LogNorm
variable {K : Type*} [NormedField K] {g : ℕ}

/-- Coordinatewise negative log-norm `y ↦ (i ↦ -log ‖y i‖)` on `(Kˣ)^g`. -/
def logNorm (y : Fin g → Kˣ) (i : Fin g) : ℝ := -Real.log ‖(y i : K)‖

@[simp] theorem logNorm_apply (y : Fin g → Kˣ) (i : Fin g) : logNorm y i = -Real.log ‖(y i : K)‖ := rfl
@[simp] theorem logNorm_one : logNorm (K := K) (1 : Fin g → Kˣ) = 0 := by ext i; simp [logNorm]
@[simp] theorem logNorm_mul (y₁ y₂ : Fin g → Kˣ) : logNorm (y₁ * y₂) = logNorm y₁ + logNorm y₂ := by
  ext i; simp only [logNorm, Pi.mul_apply, Units.val_mul, norm_mul, Pi.add_apply]
  rw [Real.log_mul (norm_ne_zero_iff.mpr (y₁ i).ne_zero) (norm_ne_zero_iff.mpr (y₂ i).ne_zero)]; ring
@[simp] theorem logNorm_inv (y : Fin g → Kˣ) : logNorm y⁻¹ = -logNorm y := by ext i; simp [logNorm]
@[simp] theorem logNorm_zpow (y : Fin g → Kˣ) (n : ℤ) : logNorm (y ^ n) = (n : ℝ) • logNorm y := by
  ext i; simp only [logNorm, Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow, Pi.smul_apply, smul_eq_mul]; ring
open Classical in
theorem logNorm_prod {ι : Type*} (s : Finset ι) (f : ι → Fin g → Kˣ) : logNorm (∏ i ∈ s, f i) = ∑ i ∈ s, logNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, logNorm_mul, ih]

/-- Bundled multiplicative homomorphism version of `logNorm`. -/
def logNormHom : (Fin g → Kˣ) →* Multiplicative (Fin g → ℝ) where
  toFun y := Multiplicative.ofAdd (logNorm y)
  map_one' := by rw [logNorm_one]; rfl
  map_mul' _ _ := by rw [logNorm_mul]; rfl

theorem neg_log_norm_evalChar (χ : Fin g → ℤ) (y : Fin g → Kˣ) :
    -Real.log ‖(evalChar χ y).val‖ = ∑ i : Fin g, (χ i : ℝ) * logNorm y i := by
  rw [norm_coe_evalChar, Real.log_prod fun i _ ↦ (zpow_pos (norm_pos_iff.mpr (y i).ne_zero) (χ i)).ne']
  simp only [Real.log_zpow, logNorm, mul_neg, Finset.sum_neg_distrib]

/-- A subgroup `Y ≤ (Kˣ)^g` is a period lattice if `logNorm` is injective on `Y` and maps a
`ℤ`-basis of `Y` to an `ℝ`-linearly independent family in `ℝ^g`. -/
structure IsPeriodLattice (Y : Subgroup (Fin g → Kˣ)) : Prop where
  inj : ∀ y ∈ Y, logNorm y = 0 → y = 1
  exists_basis : ∃ b : Fin g → Y,
    LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)) ∧ Subgroup.closure (Set.range fun j ↦ (b j : Fin g → Kˣ)) = Y

private lemma logNormMatrix_det_ne_zero {Y : Subgroup (Fin g → Kˣ)} {b : Fin g → Y}
    (hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ))) :
    (Matrix.of (fun i j : Fin g ↦ logNorm (b j : Fin g → Kˣ) i)).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet; apply hv0; ext j
  refine Fintype.linearIndependent_iff.mp hlin v ?_ j; ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i

theorem IsPeriodLattice.exists_coords {Y : Subgroup (Fin g → Kˣ)} {b : Fin g → Y}
    (hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)))
    (hgen : Subgroup.closure (Set.range fun j ↦ (b j : Fin g → Kˣ)) = Y) (y : Y) :
    ∃! n : Fin g → ℤ, y.1 = ∏ j : Fin g, (b j : Fin g → Kˣ) ^ n j := by
  let S : Subgroup (Fin g → Kˣ) :=
    { carrier := {z | ∃ n : Fin g → ℤ, z = ∏ j : Fin g, (b j : Fin g → Kˣ) ^ n j}
      mul_mem' := by rintro _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩; exact ⟨n₁ + n₂, by simp [zpow_add, Finset.prod_mul_distrib]⟩
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by rintro _ ⟨n, rfl⟩; exact ⟨-n, by simp [Finset.prod_inv_distrib]⟩ }
  have hYS : Y ≤ S := by
    rw [← hgen, Subgroup.closure_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by rw [Finset.prod_eq_single j] <;> simp +contextual [Pi.single_eq_of_ne]⟩
  obtain ⟨n, hn⟩ := hYS y.2; refine ⟨n, hn, fun m hm ↦ ?_⟩
  have hlog : ∑ j : Fin g, ((m j - n j : ℤ) : ℝ) • logNorm (b j : Fin g → Kˣ) = 0 := by
    have heq : ∏ j : Fin g, (b j : Fin g → Kˣ) ^ (m j - n j) = 1 := by
      simp only [zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← hm, ← hn, mul_inv_cancel]
    simpa [logNorm_prod, logNorm_zpow] using congrArg (logNorm (K := K)) heq
  ext j; exact sub_eq_zero.mp (Int.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp hlin _ hlog j))

theorem IsPeriodLattice.exists_norm_le_logNorm {Y : Subgroup (Fin g → Kˣ)} {b : Fin g → Y}
    (hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ))) :
    ∃ C > 0, ∀ n : Fin g → ℤ, ∀ j : Fin g, |(n j : ℝ)| ≤ C * ∑ i : Fin g, |logNorm (∏ k, (b k : Fin g → Kˣ) ^ n k) i| := by
  let L : Matrix (Fin g) (Fin g) ℝ := Matrix.of (fun i j ↦ logNorm (b j : Fin g → Kˣ) i)
  let C : ℝ := (∑ j : Fin g, ∑ i : Fin g, |L⁻¹ j i|) + 1
  refine ⟨C, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one, fun n j ↦ ?_⟩
  have hL : L *ᵥ (fun k ↦ (n k : ℝ)) = logNorm (∏ k, (b k : Fin g → Kˣ) ^ n k) := by
    ext i; rw [Matrix.mulVec, dotProduct, logNorm_prod]; simp [L, logNorm_zpow, mul_comm]
  have hn : (n j : ℝ) = (L⁻¹ *ᵥ logNorm (∏ k, (b k : Fin g → Kˣ) ^ n k)) j := by
    rw [← hL, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L (logNormMatrix_det_ne_zero hlin).isUnit, Matrix.one_mulVec]
  rw [hn, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_); rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := Finset.single_le_sum (f := fun i' ↦ |L⁻¹ j i'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun j' ↦ ∑ i', |L⁻¹ j' i'|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  linarith

theorem IsPeriodLattice.finite_logNorm_ball {Y : Subgroup (Fin g → Kˣ)} (hY : IsPeriodLattice Y) (C : ℝ) :
    {y : Y | ∀ i : Fin g, |logNorm y.1 i| ≤ C}.Finite := by
  obtain ⟨b, hlin, hgen⟩ := hY.exists_basis; obtain ⟨K₀, hK₀, hbound⟩ := IsPeriodLattice.exists_norm_le_logNorm hlin
  let B : ℤ := ⌈K₀ * ((g : ℝ) * max C 0)⌉
  refine ((Set.Finite.pi fun _ : Fin g ↦ Set.finite_Icc (-B) B).image (fun n : Fin g → ℤ ↦
    (⟨∏ j, (b j : Fin g → Kˣ) ^ n j, Subgroup.prod_mem Y fun j _ ↦ Subgroup.zpow_mem Y (b j).2 _⟩ : Y))).subset ?_
  rintro y hy; obtain ⟨n, hn, -⟩ := IsPeriodLattice.exists_coords hlin hgen y
  refine ⟨n, fun j _ ↦ Set.mem_Icc.mpr ?_, Subtype.ext hn.symm⟩
  have hsum : ∑ i : Fin g, |logNorm y.1 i| ≤ (g : ℝ) * max C 0 :=
    (Finset.sum_le_sum fun i _ ↦ (hy i).trans (le_max_left _ _)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hhn : |(n j : ℝ)| ≤ (B : ℝ) := (hbound n j).trans (by rw [← hn]; exact (mul_le_mul_of_nonneg_left hsum hK₀.le).trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast (abs_le.mp hhn).1, by exact_mod_cast (abs_le.mp hhn).2⟩
end LogNorm

/-! ### Entire automorphy factors and canonical decomposition -/

section AutomorphyFactor
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

private lemma evalChar_zpow {G : Type*} [CommGroup G] (m : Fin g → ℤ) (x : Fin g → G) (k : ℤ) : evalChar m (x ^ k) = evalChar m x ^ k := by
  simp only [evalChar, Pi.pow_apply]; rw [← Finset.prod_zpow]; exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_mul, mul_comm, zpow_mul]

private lemma evalChar_zsmul {G : Type*} [CommGroup G] (k : ℤ) (m : Fin g → ℤ) (x : Fin g → G) : evalChar (k • m) x = evalChar m x ^ k := by
  simp only [evalChar, Pi.smul_apply, smul_eq_mul]; simp_rw [mul_comm k, zpow_mul]; rw [← Finset.prod_zpow]

@[simp] theorem EntireLaurent.translate_monomial (z : Fin g → Kˣ) (m : Fin g → ℤ) (c : K) :
    EntireLaurent.translate z (EntireLaurent.monomial m c) = EntireLaurent.monomial m (c * (evalChar m z).val) := by
  ext n; simp only [EntireLaurent.translate_coeff, EntireLaurent.monomial_coeff]; split_ifs with h <;> simp [h]

/-- An entire automorphy factor for `Y ≤ (Kˣ)^g` on `(𝔾_m^g)^an`. -/
structure EntireAutomorphyFactor (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (g : ℕ) (Y : Subgroup (Fin g → Kˣ)) where
  factor : Y → (EntireLaurent K g)ˣ
  factor_one : factor 1 = 1
  factor_mul : ∀ y₁ y₂ : Y, (factor (y₁ * y₂) : EntireLaurent K g) =
    EntireLaurent.translate y₂.1 (factor y₁ : EntireLaurent K g) * (factor y₂ : EntireLaurent K g)

namespace EntireAutomorphyFactor
variable {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)

/-- Polarization character `φ y : Fin g → ℤ` extracted from `factor y`. -/
def φ (y : Y) : Fin g → ℤ := -(EntireLaurent.entireLaurentUnitsEquiv (a.factor y)).2.toAdd

/-- Constant unit factor `d y : Kˣ` extracted from `factor y`. -/
def d (y : Y) : Kˣ := ((EntireLaurent.entireLaurentUnitsEquiv (a.factor y)).1)⁻¹

theorem factor_eq_monomial (y : Y) : (a.factor y : EntireLaurent K g) = EntireLaurent.monomial (-(a.φ y)) ((a.d y : K)⁻¹) := by
  have hp : ((EntireLaurent.entireLaurentUnitsEquiv (K := K) (g := g).symm
      (EntireLaurent.entireLaurentUnitsEquiv (a.factor y)) : (EntireLaurent K g)ˣ) : EntireLaurent K g) = (a.factor y : EntireLaurent K g) :=
    congrArg Units.val (EntireLaurent.entireLaurentUnitsEquiv.symm_apply_apply (a.factor y))
  rw [← hp, EntireLaurent.entireLaurentUnitsEquiv_symm_apply]; simp [φ, d]

@[simp] theorem φ_one : a.φ 1 = 0 := by simp [φ, a.factor_one]
@[simp] theorem d_one : a.d 1 = 1 := by simp [d, a.factor_one]

private lemma factor_mul_aux (y₁ y₂ : Y) :
    a.φ (y₁ * y₂) = a.φ y₁ + a.φ y₂ ∧ a.d (y₁ * y₂) = a.d y₁ * a.d y₂ * evalChar (a.φ y₁) y₂.1 := by
  have hm := a.factor_mul y₁ y₂
  rw [a.factor_eq_monomial (y₁ * y₂), a.factor_eq_monomial y₁, a.factor_eq_monomial y₂, EntireLaurent.translate_monomial, EntireLaurent.monomial_mul] at hm
  have hc := congrArg (fun f : EntireLaurent K g ↦ f.coeff (-(a.φ y₁) + -(a.φ y₂))) hm
  simp only [EntireLaurent.monomial_coeff, ↓reduceIte] at hc
  split_ifs at hc with hφ
  · refine ⟨neg_inj.mp (by simpa [neg_add_rev, add_comm] using hφ.symm), Units.ext ?_⟩
    rw [evalChar_neg, Units.val_inv_eq_inv_val] at hc
    exact inv_inj.mp <| by simpa [Units.val_mul, mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc
  · exact absurd hc.symm (by simp [Units.ne_zero])

@[simp] theorem φ_mul (y₁ y₂ : Y) : a.φ (y₁ * y₂) = a.φ y₁ + a.φ y₂ := (a.factor_mul_aux y₁ y₂).1
@[simp] theorem φ_inv (y : Y) : a.φ y⁻¹ = -a.φ y := eq_neg_of_add_eq_zero_left <| by rw [← a.φ_mul, inv_mul_cancel, a.φ_one]

/-- Polarization homomorphism `Y →* Multiplicative (Fin g → ℤ)`. -/
def polHom : Y →* Multiplicative (Fin g → ℤ) where
  toFun y := Multiplicative.ofAdd (a.φ y)
  map_one' := by rw [φ_one]; rfl
  map_mul' _ _ := by rw [φ_mul]; rfl

@[simp] theorem φ_zpow (y : Y) (n : ℤ) : a.φ (y ^ n) = n • a.φ y := by
  simpa [polHom, toAdd_zpow] using congrArg Multiplicative.toAdd (a.polHom.map_zpow y n)
open Classical in
theorem φ_prod {ι : Type*} (s : Finset ι) (f : ι → Y) : a.φ (∏ i ∈ s, f i) = ∑ i ∈ s, a.φ (f i) := by
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, a.φ_mul, ih]
theorem d_mul (y₁ y₂ : Y) : a.d (y₁ * y₂) = a.d y₁ * a.d y₂ * evalChar (a.φ y₁) y₂.1 := (a.factor_mul_aux y₁ y₂).2
theorem pairing_symm (y₁ y₂ : Y) : evalChar (a.φ y₁) y₂.1 = evalChar (a.φ y₂) y₁.1 := by
  have h1 := a.d_mul y₁ y₂; have h2 := a.d_mul y₂ y₁; rw [mul_comm y₁ y₂] at h1
  rw [h1, mul_comm (a.d y₂) (a.d y₁)] at h2; exact mul_left_cancel h2
theorem d_inv (y : Y) : a.d y⁻¹ = (a.d y)⁻¹ * evalChar (a.φ y) y.1 := by
  have h := a.d_mul y y⁻¹; rw [mul_inv_cancel, a.d_one] at h
  have hev : evalChar (a.φ y) (y⁻¹).1 = (evalChar (a.φ y) y.1)⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr <| by rw [Subgroup.coe_inv, ← evalChar_mul, inv_mul_cancel, evalChar_one]
  rw [hev] at h; calc a.d y⁻¹ = (a.d y)⁻¹ * (a.d y * a.d y⁻¹ * (evalChar (a.φ y) y.1)⁻¹) * evalChar (a.φ y) y.1 := by group
    _ = (a.d y)⁻¹ * evalChar (a.φ y) y.1 := by rw [← h]; group

private lemma d_pow (y : Y) (m : ℕ) : a.d (y ^ (m : ℤ)) = (a.d y) ^ (m : ℤ) * (evalChar (a.φ y) y.1) ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk : (m : ℤ) * ((m : ℤ) - 1) / 2 + (m : ℤ) = ((m : ℤ) + 1) * (((m : ℤ) + 1) - 1) / 2 :=
      Int.eq_ediv_of_mul_eq_right two_ne_zero (by rw [mul_add, Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd]; ring)
    rw [Nat.cast_succ, zpow_add_one, a.d_mul, ih, a.φ_zpow, evalChar_zsmul, ← hk]; simp only [zpow_add, zpow_one]; ac_rfl

theorem d_zpow (y : Y) (n : ℤ) : a.d (y ^ n) = (a.d y) ^ n * (evalChar (a.φ y) y.1) ^ (n * (n - 1) / 2) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact a.d_pow y m
  · have hev : evalChar (a.φ (y ^ (m : ℤ))) (y ^ (m : ℤ)).1 = (evalChar (a.φ y) y.1) ^ ((m : ℤ) * (m : ℤ)) := by
      rw [a.φ_zpow, Subgroup.coe_zpow]; change evalChar ((m : ℤ) • a.φ y) (y.1 ^ (m : ℤ)) = _; rw [evalChar_zpow, evalChar_zsmul, ← zpow_mul]
    have hk : -((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * (m : ℤ) = (-(m : ℤ)) * (-(m : ℤ) - 1) / 2 :=
      Int.eq_ediv_of_mul_eq_right two_ne_zero (by rw [mul_add, mul_neg, Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd]; ring)
    rw [zpow_neg, a.d_inv, a.d_pow, hev, mul_inv, ← zpow_neg, ← zpow_neg, ← hk]; simp only [zpow_add, mul_assoc]

/-! ### Valuation bilinear/quadratic forms and equivariant sections -/

/-- Symmetric valuation bilinear form `valBilin y₁ y₂ = -log ‖evalChar (φ y₁) y₂‖`. -/
def valBilin (y₁ y₂ : Y) : ℝ := -Real.log ‖(evalChar (a.φ y₁) y₂.1).val‖

/-- Valuation quadratic form `valQuad y = -log ‖d y‖`. -/
def valQuad (y : Y) : ℝ := -Real.log ‖(a.d y : K)‖

theorem valBilin_eq_sum (y₁ y₂ : Y) : a.valBilin y₁ y₂ = ∑ i : Fin g, (a.φ y₁ i : ℝ) * logNorm y₂.1 i := neg_log_norm_evalChar (a.φ y₁) y₂.1
theorem valBilin_symm (y₁ y₂ : Y) : a.valBilin y₁ y₂ = a.valBilin y₂ y₁ := by simp only [valBilin, a.pairing_symm]
@[simp] theorem valBilin_one_left (y : Y) : a.valBilin 1 y = 0 := by simp [valBilin]
@[simp] theorem valBilin_one_right (y : Y) : a.valBilin y 1 = 0 := by rw [valBilin_symm, valBilin_one_left]
theorem valBilin_mul_left (y₁ y₂ y₃ : Y) : a.valBilin (y₁ * y₂) y₃ = a.valBilin y₁ y₃ + a.valBilin y₂ y₃ := by
  rw [valBilin_eq_sum, valBilin_eq_sum, valBilin_eq_sum]; simp only [φ_mul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem valBilin_mul_right (y₁ y₂ y₃ : Y) : a.valBilin y₁ (y₂ * y₃) = a.valBilin y₁ y₂ + a.valBilin y₁ y₃ := by
  rw [a.valBilin_symm, a.valBilin_mul_left, a.valBilin_symm y₂, a.valBilin_symm y₃]
@[simp] theorem valBilin_zpow_left (y₁ y₂ : Y) (n : ℤ) : a.valBilin (y₁ ^ n) y₂ = (n : ℝ) * a.valBilin y₁ y₂ := by
  rw [valBilin_eq_sum, valBilin_eq_sum]; simp [mul_assoc, ← Finset.mul_sum]
@[simp] theorem valBilin_zpow_right (y₁ y₂ : Y) (n : ℤ) : a.valBilin y₁ (y₂ ^ n) = (n : ℝ) * a.valBilin y₁ y₂ := by
  rw [valBilin_symm, valBilin_zpow_left, valBilin_symm]
open Classical in
theorem valBilin_prod_left {ι : Type*} (s : Finset ι) (f : ι → Y) (y : Y) : a.valBilin (∏ i ∈ s, f i) y = ∑ i ∈ s, a.valBilin (f i) y := by
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, valBilin_mul_left, ih]
theorem valBilin_prod_right {ι : Type*} (s : Finset ι) (y : Y) (f : ι → Y) : a.valBilin y (∏ i ∈ s, f i) = ∑ i ∈ s, a.valBilin y (f i) := by
  rw [valBilin_symm, valBilin_prod_left]; exact Finset.sum_congr rfl fun i _ ↦ a.valBilin_symm _ _
@[simp] theorem valQuad_one : a.valQuad 1 = 0 := by simp [valQuad]
theorem valQuad_mul (y₁ y₂ : Y) : a.valQuad (y₁ * y₂) = a.valQuad y₁ + a.valQuad y₂ + a.valBilin y₁ y₂ := by
  simp only [valQuad, valBilin, a.d_mul, Units.val_mul, norm_mul]
  rw [Real.log_mul (mul_pos (norm_pos_iff.mpr (a.d y₁).ne_zero) (norm_pos_iff.mpr (a.d y₂).ne_zero)).ne' (norm_pos_iff.mpr (evalChar (a.φ y₁) y₂.1).ne_zero).ne',
    Real.log_mul (norm_pos_iff.mpr (a.d y₁).ne_zero).ne' (norm_pos_iff.mpr (a.d y₂).ne_zero).ne']; ring
theorem valQuad_inv (y : Y) : a.valQuad y⁻¹ = -a.valQuad y + a.valBilin y y := by
  have h := a.valQuad_mul y y⁻¹; rw [mul_inv_cancel, a.valQuad_one, show a.valBilin y y⁻¹ = -a.valBilin y y from by simpa using a.valBilin_zpow_right y y (-1)] at h; linarith
theorem valQuad_zpow (y : Y) (n : ℤ) : a.valQuad (y ^ n) = (n : ℝ) * a.valQuad y + ((n : ℝ) * ((n : ℝ) - 1) / 2) * a.valBilin y y := by
  simp only [valQuad, valBilin, a.d_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow]
  rw [Real.log_mul (zpow_pos (norm_pos_iff.mpr (a.d y).ne_zero) _).ne' (zpow_pos (norm_pos_iff.mpr (evalChar (a.φ y) y.1).ne_zero) _).ne',
    Real.log_zpow, Real.log_zpow, show ((n * (n - 1) / 2 : ℤ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 from
      eq_div_of_mul_eq two_ne_zero (by norm_cast; rw [Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd])]; ring

/-- `f : EntireLaurent K g` is `Y`-equivariant for `a` if `f(y · z) = a_y(z) · f(z)` for all `y ∈ Y`. -/
def IsEquivariant (f : EntireLaurent K g) : Prop := ∀ y : Y, EntireLaurent.translate y.1 f = (a.factor y : EntireLaurent K g) * f

theorem isEquivariant_iff_coeff (f : EntireLaurent K g) :
    a.IsEquivariant f ↔ ∀ (y : Y) (χ : Fin g → ℤ), f.coeff (χ + a.φ y) = (a.d y : K) * (evalChar χ y.1).val * f.coeff χ := by
  have hcoeff : ∀ (y : Y) (χ : Fin g → ℤ), ((a.factor y : EntireLaurent K g) * f).coeff χ = ((a.d y : K)⁻¹) * f.coeff (χ + a.φ y) := fun y χ ↦ by
    rw [a.factor_eq_monomial, EntireLaurent.mul_coeff, tsum_eq_single (-(a.φ y))] <;> simp +contextual [sub_neg_eq_add]
  refine ⟨fun ha y χ ↦ ?_, fun h y ↦ EntireLaurent.ext fun χ ↦ ?_⟩
  · have h := congrArg (fun h : EntireLaurent K g ↦ h.coeff χ) (ha y); rw [EntireLaurent.translate_coeff, hcoeff] at h
    calc f.coeff (χ + a.φ y) = (a.d y : K) * ((a.d y : K)⁻¹ * f.coeff (χ + a.φ y)) := by rw [← mul_assoc, mul_inv_cancel₀ (a.d y).ne_zero, one_mul]
      _ = (a.d y : K) * (evalChar χ y.1).val * f.coeff χ := by rw [← h]; ring
  · rw [EntireLaurent.translate_coeff, hcoeff, h y χ, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (a.d y).ne_zero, one_mul, mul_comm]

/-! ### Positivity theorem from nonzero equivariant sections -/

theorem valBilin_self_pos_of_isEquivariant {f : EntireLaurent K g} (hf : f ≠ 0) (ha : a.IsEquivariant f) {y : Y} (hy : a.φ y ≠ 0) :
    0 < a.valBilin y y := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin g → ℤ, f.coeff χ ≠ 0 := by by_contra! h; exact hf (EntireLaurent.ext fun χ ↦ by simpa using h χ)
  have hinj : Function.Injective (fun k : ℤ ↦ χ + k • a.φ y) := fun k₁ k₂ hk ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy; exact mul_right_cancel₀ hi (by simpa using congrFun (add_left_cancel hk) i)
  have htend : Tendsto (fun k : ℤ ↦ ‖f.coeff (χ + k • a.φ y)‖) cofinite (𝓝 0) :=
    (show Tendsto (fun m ↦ ‖f.coeff m‖) cofinite (𝓝 0) from by
      simpa [PolyannulusRadii.unit, polyannulusWeight_one] using f.tendsto_zero (PolyannulusRadii.unit g)).comp hinj.tendsto_cofinite
  have hev_pos := Nat.cofinite_eq_atTop ▸ (htend.comp Nat.cast_injective.tendsto_cofinite).eventually (gt_mem_nhds (norm_pos_iff.mpr hχ))
  have hev_neg := Nat.cofinite_eq_atTop ▸ (htend.comp (neg_injective.comp Nat.cast_injective).tendsto_cofinite).eventually (gt_mem_nhds (norm_pos_iff.mpr hχ))
  obtain ⟨N, hN1, hNp, hNn⟩ := ((eventually_ge_atTop 1).and (hev_pos.and hev_neg)).exists
  have hlog : ∀ k : ℤ, ‖f.coeff (χ + k • a.φ y)‖ < ‖f.coeff χ‖ →
      0 < (k : ℝ) * (a.valQuad y - Real.log ‖(evalChar χ y.1).val‖) + ((k : ℝ) * ((k : ℝ) - 1) / 2) * a.valBilin y y := fun k hk ↦ by
    have hrec : f.coeff (χ + k • a.φ y) = (a.d (y ^ k) : K) * (evalChar χ (y ^ k).1).val * f.coeff χ := by
      simpa [a.φ_zpow] using (a.isEquivariant_iff_coeff f).mp ha (y ^ k) χ
    have hne : f.coeff (χ + k • a.φ y) ≠ 0 := by rw [hrec]; exact mul_ne_zero (mul_ne_zero (a.d _).ne_zero (evalChar χ (y ^ k).1).ne_zero) hχ
    have hlog_lt := Real.log_lt_log (norm_pos_iff.mpr hne) hk
    have hev : ‖(evalChar χ (y ^ k).1).val‖ = ‖(evalChar χ y.1).val‖ ^ k := by
      rw [Subgroup.coe_zpow]; change ‖(evalChar χ (y.1 ^ k)).val‖ = _; rw [evalChar_zpow, Units.val_zpow_eq_zpow_val, norm_zpow]
    rw [hrec, norm_mul, norm_mul, hev, Real.log_mul (mul_pos (norm_pos_iff.mpr (a.d (y ^ k)).ne_zero)
          (zpow_pos (norm_pos_iff.mpr (evalChar χ y.1).ne_zero) _)).ne' (norm_pos_iff.mpr hχ).ne',
      Real.log_mul (norm_pos_iff.mpr (a.d (y ^ k)).ne_zero).ne' (zpow_pos (norm_pos_iff.mpr (evalChar χ y.1).ne_zero) _).ne', Real.log_zpow] at hlog_lt
    have hq : -Real.log ‖(a.d (y ^ k) : K)‖ = (k : ℝ) * a.valQuad y + ((k : ℝ) * ((k : ℝ) - 1) / 2) * a.valBilin y y := a.valQuad_zpow y k
    linarith
  have h1 := hlog (N : ℤ) hNp; have h2 := hlog (-(N : ℤ)) hNn; push_cast at h1 h2
  exact (mul_pos_iff_of_pos_left (pow_pos (Nat.cast_pos.mpr hN1) 2)).mp (by linarith)

theorem valBilin_self_nonneg_of_isEquivariant {f : EntireLaurent K g} (hf : f ≠ 0) (ha : a.IsEquivariant f) (y : Y) : 0 ≤ a.valBilin y y := by
  by_cases hy : a.φ y = 0; · simp [valBilin, hy]
  exact (a.valBilin_self_pos_of_isEquivariant hf ha hy).le

theorem valBilinMatrix_isSymm (b : Fin g → Y) : (Matrix.of (fun i j : Fin g ↦ a.valBilin (b i) (b j))).IsSymm := by
  ext i j; exact a.valBilin_symm (b j) (b i)

private lemma valBilinMatrix_posSemidef (b : Fin g → Y) (heq : ∃ f : EntireLaurent K g, f ≠ 0 ∧ a.IsEquivariant f) :
    (Matrix.of (fun i j : Fin g ↦ a.valBilin (b i) (b j))).PosSemidef := by
  obtain ⟨f, hf, ha⟩ := heq; let M : Matrix (Fin g) (Fin g) ℝ := Matrix.of (fun i j ↦ a.valBilin (b i) (b j))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr (a.valBilinMatrix_isSymm b)) fun t ↦ ?_
  have hrat : ∀ q : Fin g → ℚ, 0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ M *ᵥ (fun i ↦ (q i : ℝ)) := fun q ↦ by
    let D : ℕ := ∏ i : Fin g, (q i).den; have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).pos
    let n : Fin g → ℤ := fun i ↦ (q i).num * ↑(D / (q i).den)
    have hn : ∀ i, (n i : ℝ) = (D : ℝ) * (q i : ℝ) := fun i ↦ by
      have hdiv : ((D / (q i).den : ℕ) : ℝ) = (D : ℝ) / ((q i).den : ℝ) :=
        Nat.cast_div (Finset.dvd_prod_of_mem (fun j : Fin g ↦ (q j).den) (Finset.mem_univ i)) (Nat.cast_ne_zero.mpr (q i).den_nz)
      simp only [n, Int.cast_mul, Int.cast_natCast, hdiv, Rat.cast_def]; ring
    have hnn := a.valBilin_self_nonneg_of_isEquivariant hf ha (∏ i : Fin g, b i ^ n i)
    rw [a.valBilin_prod_left] at hnn; simp_rw [a.valBilin_prod_right, a.valBilin_zpow_left, a.valBilin_zpow_right, hn] at hnn
    have hsum : ∑ i : Fin g, ∑ j : Fin g, ((D : ℝ) * q i) * ((D : ℝ) * q j * a.valBilin (b i) (b j)) =
        (D : ℝ) ^ 2 * ((fun i ↦ (q i : ℝ)) ⬝ᵥ M *ᵥ (fun i ↦ (q i : ℝ))) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, M, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact nonneg_of_mul_nonneg_right (hsum ▸ hnn) (pow_pos (Nat.cast_pos.mpr hD) 2)
  have hcont : Continuous fun t : Fin g → ℝ ↦ star t ⬝ᵥ M *ᵥ t := by simp only [star_trivial, dotProduct, Matrix.mulVec]; fun_prop
  have hsub : closure (Set.range (Pi.map fun (_ : Fin g) ↦ (Rat.cast : ℚ → ℝ))) ⊆ {x : Fin g → ℝ | 0 ≤ star x ⬝ᵥ M *ᵥ x} :=
    (isClosed_le continuous_const hcont).closure_subset_iff.mpr fun _ ⟨q, hq⟩ ↦ hq ▸ hrat q
  rw [(DenseRange.piMap (fun _ : Fin g ↦ (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))).closure_range] at hsub; exact hsub (Set.mem_univ t)

private lemma phiMatrix_det_ne_zero {b : Fin g → Y} (hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)))
    (hφ : Function.Injective a.φ) : (Matrix.of (fun i k : Fin g ↦ (a.φ (b i) k : ℝ))).det ≠ 0 := by
  let ΦZ : Matrix (Fin g) (Fin g) ℤ := Matrix.of (fun i k ↦ a.φ (b i) k)
  change ((Int.castRingHom ℝ).mapMatrix ΦZ).det ≠ 0; rw [← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]
  intro hdet; obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet; apply hn0
  have hφ0 : a.φ (∏ i : Fin g, b i ^ n i) = a.φ 1 := by
    rw [a.φ_prod, a.φ_one]; ext k; simpa [a.φ_zpow, ΦZ, Matrix.vecMul, dotProduct] using congrFun hn k
  have hlog : ∑ i : Fin g, (n i : ℝ) • logNorm (b i : Fin g → Kˣ) = 0 := by
    simpa [logNorm_prod, logNorm_zpow] using congrArg (logNorm (K := K)) (congrArg Subtype.val (hφ hφ0))
  ext i; exact Int.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp hlin _ hlog i)

theorem valBilinMatrix_posDef {b : Fin g → Y} (hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)))
    (hφ : Function.Injective a.φ) (heq : ∃ f : EntireLaurent K g, f ≠ 0 ∧ a.IsEquivariant f) :
    (Matrix.of (fun i j : Fin g ↦ a.valBilin (b i) (b j))).PosDef := by
  let M : Matrix (Fin g) (Fin g) ℝ := Matrix.of (fun i j ↦ a.valBilin (b i) (b j))
  have hM_eq : M = Matrix.of (fun i k ↦ (a.φ (b i) k : ℝ)) * Matrix.of (fun k j ↦ logNorm (b j : Fin g → Kˣ) k) := by
    ext i j; simp [M, Matrix.mul_apply, a.valBilin_eq_sum]
  exact (a.valBilinMatrix_posSemidef b heq).posDef_iff_det_ne_zero.mpr <| by
    change M.det ≠ 0; rw [hM_eq, Matrix.det_mul]; exact mul_ne_zero (a.phiMatrix_det_ne_zero hlin hφ) (logNormMatrix_det_ne_zero hlin)

theorem exists_pos_quadratic_lower_bound_of_posDef {M : Matrix (Fin g) (Fin g) ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ t : Fin g → ℝ, c * (∑ i : Fin g, (t i) ^ 2) ≤ ∑ i : Fin g, ∑ j : Fin g, t i * M i j * t j := by
  cases g with
  | zero => exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  | succ g' =>
    let S : Set (Fin (g' + 1) → ℝ) := {t | ∑ i, (t i) ^ 2 = 1}
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin (g' + 1) → ℝ) 1).of_isClosed_subset
      (isClosed_singleton.preimage (by fun_prop)) fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun i ↦ (sq_le_one_iff_abs_le_one _).mp ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (t j)) (Finset.mem_univ i)).trans_eq ht)
    let Q : (Fin (g' + 1) → ℝ) → ℝ := fun t ↦ ∑ i, ∑ j, t i * M i j * t j
    obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_compact.exists_isMinOn ⟨Pi.single 0 1, by simp [S, Pi.single_apply]⟩ (by fun_prop : Continuous Q).continuousOn
    refine ⟨Q t₀, by simpa [Q, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hM.dotProduct_mulVec_pos fun h ↦ by simp [S, h] at ht₀S, fun t ↦ ?_⟩
    by_cases ht : t = 0; · simp [ht]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
    have hss : 0 < ∑ j, (t j) ^ 2 := Finset.sum_pos' (fun j _ ↦ sq_nonneg (t j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    let r : ℝ := Real.sqrt (∑ j, (t j) ^ 2); let u : Fin (g' + 1) → ℝ := r⁻¹ • t
    have huS : u ∈ S := by simp only [S, Set.mem_ofPred_eq, u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, r, Real.sq_sqrt hss.le, inv_mul_cancel₀ hss.ne']
    have hQu : Q u = (∑ j, (t j) ^ 2)⁻¹ * Q t := by
      simp only [Q, u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hsq : r⁻¹ * r⁻¹ = (∑ j, (t j) ^ 2)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hss.le]
      calc (r⁻¹ * t c) * M c d * (r⁻¹ * t d) = (r⁻¹ * r⁻¹) * (t c * M c d * t d) := by ring
        _ = _ := by rw [hsq]
    have hmin : Q t₀ ≤ Q u := ht₀_min huS; rw [hQu] at hmin; rw [mul_comm]; exact (le_inv_mul_iff₀ hss).mp hmin

theorem exists_pos_quadratic_lower_bound_basis {b : Fin g → Y}
    (hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)))
    (hφ : Function.Injective a.φ) (heq : ∃ f : EntireLaurent K g, f ≠ 0 ∧ a.IsEquivariant f) :
    ∃ c > 0, (∀ t : Fin g → ℝ, c * (∑ i : Fin g, (t i) ^ 2) ≤ ∑ i : Fin g, ∑ j : Fin g, t i * a.valBilin (b i) (b j) * t j) ∧
      (∀ n : Fin g → ℤ, c * (∑ i : Fin g, (n i : ℝ) ^ 2) ≤ a.valBilin (∏ i, b i ^ n i) (∏ i, b i ^ n i)) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_quadratic_lower_bound_of_posDef (a.valBilinMatrix_posDef hlin hφ heq)
  refine ⟨c, hc, by simpa [Matrix.of_apply] using hbound, fun n ↦ ?_⟩
  have hquad := hbound (fun i ↦ (n i : ℝ)); simp only [Matrix.of_apply] at hquad; refine hquad.trans_eq (Eq.symm ?_)
  rw [a.valBilin_prod_left]; simp_rw [a.valBilin_prod_right, a.valBilin_zpow_left, a.valBilin_zpow_right]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem exists_pos_quadratic_lower_bound (hY : IsPeriodLattice Y) (hφ : Function.Injective a.φ)
    (heq : ∃ f : EntireLaurent K g, f ≠ 0 ∧ a.IsEquivariant f) :
    ∃ (b : Fin g → Y) (c : ℝ), 0 < c ∧ LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)) ∧
      Subgroup.closure (Set.range fun j ↦ (b j : Fin g → Kˣ)) = Y ∧
      (∀ t : Fin g → ℝ, c * (∑ i : Fin g, (t i) ^ 2) ≤ ∑ i : Fin g, ∑ j : Fin g, t i * a.valBilin (b i) (b j) * t j) ∧
      (∀ n : Fin g → ℤ, c * (∑ i : Fin g, (n i : ℝ) ^ 2) ≤ a.valBilin (∏ i, b i ^ n i) (∏ i, b i ^ n i)) := by
  obtain ⟨b, hlin, hgen⟩ := hY.exists_basis; obtain ⟨c, hc, h1, h2⟩ := a.exists_pos_quadratic_lower_bound_basis hlin hφ heq
  exact ⟨b, c, hc, hlin, hgen, h1, h2⟩

end EntireAutomorphyFactor
end AutomorphyFactor
end Lib.AlgebraicGeometry.Degeneration
