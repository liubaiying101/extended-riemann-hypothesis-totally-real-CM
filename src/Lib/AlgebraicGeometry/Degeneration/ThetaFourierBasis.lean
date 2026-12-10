module

public import Lib.AlgebraicGeometry.Degeneration.FactorOfAutomorphy
import Mathlib.Tactic.TypeStar

/-!
# Canonical Fourier Basis for Theta Spaces

Develops the linear part `valLin` of `valQuad`, the polarization lattice `polRange` with its
finite quotient, the ampleness predicate `IsAmple`, and the space `ThetaSpace a` of equivariant
entire Laurent series together with its canonical Fourier basis `thetaBasis` / `thetaSpaceBasis`
and dimension formula `finrank_thetaSpace`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

namespace EntireAutomorphyFactor
section LinearAndPolRange
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  (a : EntireAutomorphyFactor K g Y)

/-- Linear part of `valQuad`: `valLin y = valQuad y - (1 / 2) * valBilin y y`. -/
def valLin (y : Y) : ℝ := a.valQuad y - (1 / 2 : ℝ) * a.valBilin y y

@[simp] theorem valLin_one : a.valLin 1 = 0 := by simp [valLin]

theorem valLin_mul (y₁ y₂ : Y) : a.valLin (y₁ * y₂) = a.valLin y₁ + a.valLin y₂ := by
  simp only [valLin, a.valQuad_mul, a.valBilin_mul_left, a.valBilin_mul_right, a.valBilin_symm y₂ y₁]; ring

theorem valLin_zpow (y : Y) (n : ℤ) : a.valLin (y ^ n) = (n : ℝ) * a.valLin y := by
  simp only [valLin, a.valQuad_zpow, a.valBilin_zpow_left, a.valBilin_zpow_right]; ring

open Classical in
theorem valLin_prod {ι : Type*} (s : Finset ι) (f : ι → Y) : a.valLin (∏ i ∈ s, f i) = ∑ i ∈ s, a.valLin (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, a.valLin_mul, ih]

theorem valQuad_eq_valLin_add_half_valBilin (y : Y) : a.valQuad y = a.valLin y + (1 / 2 : ℝ) * a.valBilin y y := by
  simp only [valLin]; ring

/-- Polarization image `φ(Y) ≤ ℤ^g` as an additive subgroup. -/
def polRange : AddSubgroup (Fin g → ℤ) where
  carrier := Set.range a.φ
  zero_mem' := ⟨1, a.φ_one⟩
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, a.φ_mul y₁ y₂⟩
  neg_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨y⁻¹, a.φ_inv y⟩

@[simp] theorem mem_polRange {χ : Fin g → ℤ} : χ ∈ a.polRange ↔ ∃ y : Y, a.φ y = χ := Iff.rfl

theorem finite_quotient_polRange (hY : IsPeriodLattice Y) (hφ : Function.Injective a.φ) :
    Finite ((Fin g → ℤ) ⧸ a.polRange) := by
  obtain ⟨b, hlin, _⟩ := hY.exists_basis
  let ΦZ : Matrix (Fin g) (Fin g) ℤ := Matrix.of (fun i k ↦ a.φ (b i) k)
  have hdet : ΦZ.det ≠ 0 := by
    intro hd; obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd; apply hn0
    have hφ0 : a.φ (∏ i : Fin g, b i ^ n i) = a.φ 1 := by
      rw [a.φ_prod, a.φ_one]; ext k; simpa [a.φ_zpow, ΦZ, Matrix.vecMul, dotProduct] using congrFun hn k
    have hlog : ∑ i : Fin g, (n i : ℝ) • logNorm (b i : Fin g → Kˣ) = 0 := by
      simpa [logNorm_prod, logNorm_zpow] using congrArg (logNorm (K := K)) (congrArg Subtype.val (hφ hφ0))
    ext i; exact Int.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp hlin _ hlog i)
  have hsmul : ∀ χ : Fin g → ℤ, (ΦZ.det.natAbs : ℤ) • χ ∈ a.polRange := fun χ ↦ by
    let n : Fin g → ℤ := χ ᵥ* ΦZ.adjugate
    have hφn : a.φ (∏ i : Fin g, b i ^ n i) = ΦZ.det • χ := by
      rw [a.φ_prod]; ext k
      have hvm : ((χ ᵥ* ΦZ.adjugate) ᵥ* ΦZ) k = (ΦZ.det • χ) k := by
        rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul]; simp [mul_comm]
      simpa [a.φ_zpow, ΦZ, Matrix.vecMul, dotProduct, n] using hvm
    rcases Int.natAbs_eq ΦZ.det with h | h
    · exact ⟨∏ i : Fin g, b i ^ n i, by rw [hφn, ← h]⟩
    · exact ⟨(∏ i : Fin g, b i ^ n i)⁻¹, by rw [a.φ_inv, hφn, ← neg_smul, show -ΦZ.det = (ΦZ.det.natAbs : ℤ) by omega]⟩
  have : NeZero ΦZ.det.natAbs := ⟨Int.natAbs_ne_zero.mpr hdet⟩
  refine Finite.of_surjective (fun z : Fin g → ZMod ΦZ.det.natAbs ↦ QuotientAddGroup.mk (fun k ↦ (z k).val)) fun q ↦ ?_
  obtain ⟨χ, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨fun k ↦ (χ k : ZMod ΦZ.det.natAbs), QuotientAddGroup.eq.mpr ?_⟩
  have hdvd : ∀ k : Fin g, (ΦZ.det.natAbs : ℤ) ∣ (χ k - ((χ k : ZMod ΦZ.det.natAbs).val : ℤ)) := fun k ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp)
  have hdiff : -(fun k ↦ ((χ k : ZMod ΦZ.det.natAbs).val : ℤ)) + χ = (ΦZ.det.natAbs : ℤ) • fun k ↦ (hdvd k).choose := by
    ext k; change -((χ k : ZMod ΦZ.det.natAbs).val : ℤ) + χ k = (ΦZ.det.natAbs : ℤ) * (hdvd k).choose
    linarith [(hdvd k).choose_spec]
  have hmem := hsmul fun k ↦ (hdvd k).choose
  rw [← hdiff] at hmem
  exact hmem
end LinearAndPolRange

section Ample
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  (a : EntireAutomorphyFactor K g Y)

/-- `a` is ample if `Y` is a period lattice, `φ` is injective, and `valBilin` is strictly positive
definite on a `ℤ`-basis of `Y`. -/
def IsAmple : Prop :=
  IsPeriodLattice Y ∧ Function.Injective a.φ ∧ ∃ (b : Fin g → Y) (c : ℝ),
    0 < c ∧ LinearIndependent ℝ (fun j ↦ logNorm (b j : Fin g → Kˣ)) ∧
    Subgroup.closure (Set.range fun j ↦ (b j : Fin g → Kˣ)) = Y ∧
    ∀ n : Fin g → ℤ, c * (∑ i : Fin g, (n i : ℝ) ^ 2) ≤ a.valBilin (∏ i, b i ^ n i) (∏ i, b i ^ n i)

theorem isAmple_of_exists_equivariant (hY : IsPeriodLattice Y) (hφ : Function.Injective a.φ)
    (heq : ∃ f : EntireLaurent K g, f ≠ 0 ∧ a.IsEquivariant f) : a.IsAmple :=
  let ⟨b, c, hc, hlin, hgen, _, hquad⟩ := a.exists_pos_quadratic_lower_bound hY hφ heq
  ⟨hY, hφ, b, c, hc, hlin, hgen, hquad⟩
end Ample
end EntireAutomorphyFactor

/-- `K`-vector space of `Y`-equivariant entire Laurent series for `a`. -/
def ThetaSpace {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
    {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y) : Submodule K (EntireLaurent K g) where
  carrier := {f | a.IsEquivariant f}
  zero_mem' y := by simp
  add_mem' hf hh y := by simp only [Set.mem_ofPred_eq, EntireAutomorphyFactor.IsEquivariant, map_add] at hf hh ⊢; rw [hf y, hh y, mul_add]
  smul_mem' c f hf y := by simp only [Set.mem_ofPred_eq, EntireAutomorphyFactor.IsEquivariant, map_smul] at hf ⊢; rw [hf y, Algebra.mul_smul_comm]

@[simp] theorem mem_thetaSpace_iff {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
    {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y) {f : EntireLaurent K g} :
    f ∈ ThetaSpace a ↔ a.IsEquivariant f := Iff.rfl

namespace EntireAutomorphyFactor
section ThetaBasis
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y}

open Classical in
theorem thetaBasis_tendsto_zero (ha : a.IsAmple) (χ : Fin g → ℤ) (r : PolyannulusRadii g) :
    Tendsto (fun m ↦ ‖if h : m - χ ∈ a.polRange then (a.d h.choose : K) * (evalChar χ h.choose.1).val else 0‖ *
      polyannulusWeight r.ρ r.R m) cofinite (𝓝 0) := by
  obtain ⟨b, c, hc, hlin, hgen, hquad⟩ := ha.2.2
  have hw_pos : ∀ m, 0 < polyannulusWeight r.ρ r.R m := polyannulusWeight_pos r.pos r.le
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  let L : Fin g → ℝ := fun k ↦ max |Real.log (r.R k)| |Real.log (r.ρ k)|
  let A : Fin g → ℝ := fun i ↦ |a.valLin (b i)| + (∑ k : Fin g, |(χ k : ℝ)| * |logNorm (b i).1 k|) +
    ∑ k : Fin g, |(a.φ (b i) k : ℝ)| * L k
  let C₀ : ℝ := ∑ k : Fin g, |(χ k : ℝ)| * L k
  let M : ℝ := ∑ i : Fin g, A i
  let B₀ : ℝ := max 0 ((C₀ + (g : ℝ) * (M ^ 2 / c) - Real.log ε) / (c / 4))
  let B : ℤ := ⌈B₀⌉
  let F : (Fin g → ℤ) → (Fin g → ℤ) := fun n ↦ χ + a.φ (∏ i : Fin g, b i ^ n i)
  refine ((Set.Finite.pi fun _ : Fin g ↦ Set.finite_Icc (-B) B).image F).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw_pos m).le)] at hm
  have hmem : m - χ ∈ a.polRange := by
    by_contra hnot; simp only [hnot, ↓reduceDIte, norm_zero, zero_mul] at hm; exact hε.not_ge hm
  set y : Y := hmem.choose
  have hym : χ + a.φ y = m := by rw [hmem.choose_spec, add_sub_cancel]
  obtain ⟨n, hn1, -⟩ := IsPeriodLattice.exists_coords hlin hgen y
  have hyn : y = ∏ i : Fin g, b i ^ n i := Subtype.ext <| by simpa [Subgroup.coe_prod, Subgroup.coe_zpow] using hn1
  have hlog_ge : Real.log ε ≤ Real.log (‖(a.d y : K) * (evalChar χ y.1).val‖ * polyannulusWeight r.ρ r.R m) := by
    refine Real.log_le_log hε ?_; simpa only [hmem, ↓reduceDIte] using hm
  have hlog_eq : Real.log (‖(a.d y : K) * (evalChar χ y.1).val‖ * polyannulusWeight r.ρ r.R m) =
      -a.valLin y - (1 / 2 : ℝ) * a.valBilin y y - (∑ k : Fin g, (χ k : ℝ) * logNorm y.1 k) +
      ∑ k : Fin g, (m k : ℝ) * Real.log (if 0 ≤ m k then r.R k else r.ρ k) := by
    rw [Real.log_mul (norm_pos_iff.mpr (mul_ne_zero (a.d y).ne_zero (evalChar χ y.1).ne_zero)).ne' (hw_pos m).ne',
      norm_mul, Real.log_mul (norm_pos_iff.mpr (a.d y).ne_zero).ne' (norm_pos_iff.mpr (evalChar χ y.1).ne_zero).ne',
      show Real.log ‖(a.d y : K)‖ = -a.valQuad y from (neg_neg _).symm.trans (congrArg Neg.neg rfl),
      a.valQuad_eq_valLin_add_half_valBilin,
      show Real.log ‖(evalChar χ y.1).val‖ = -(∑ k : Fin g, (χ k : ℝ) * logNorm y.1 k) from
        (neg_neg _).symm.trans (congrArg Neg.neg (neg_log_norm_evalChar χ y.1)),
      polyannulusWeight, Real.log_prod fun k _ ↦ (zpow_pos (by split_ifs; exacts [(r.pos k).trans_le (r.le k), r.pos k]) _).ne']
    simp only [Real.log_zpow]; ring
  have hlin_le : -a.valLin y - (∑ k : Fin g, (χ k : ℝ) * logNorm y.1 k) +
      ∑ k : Fin g, (m k : ℝ) * Real.log (if 0 ≤ m k then r.R k else r.ρ k) ≤ C₀ + ∑ i : Fin g, A i * |(n i : ℝ)| := by
    have h1 : -a.valLin y ≤ ∑ i : Fin g, |(n i : ℝ)| * |a.valLin (b i)| := by
      rw [hyn, a.valLin_prod]; simp_rw [a.valLin_zpow, ← Finset.sum_neg_distrib]
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      rw [abs_neg, abs_mul]
    have h2 : -(∑ k : Fin g, (χ k : ℝ) * logNorm y.1 k) ≤ ∑ i : Fin g, |(n i : ℝ)| * ∑ k : Fin g, |(χ k : ℝ)| * |logNorm (b i).1 k| := by
      rw [hn1, logNorm_prod]; simp_rw [logNorm_zpow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      rw [abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul]; exact Finset.sum_le_sum fun k _ ↦ le_of_eq (by ring)
    have h3 : ∑ k : Fin g, (m k : ℝ) * Real.log (if 0 ≤ m k then r.R k else r.ρ k) ≤
        C₀ + ∑ i : Fin g, |(n i : ℝ)| * ∑ k : Fin g, |(a.φ (b i) k : ℝ)| * L k := by
      have hL : ∀ k : Fin g, |Real.log (if 0 ≤ m k then r.R k else r.ρ k)| ≤ L k := fun k ↦ by
        dsimp [L]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]
      have hm_le : ∀ k : Fin g, (m k : ℝ) * Real.log (if 0 ≤ m k then r.R k else r.ρ k) ≤
          |(χ k : ℝ)| * L k + ∑ i : Fin g, |(n i : ℝ)| * (|(a.φ (b i) k : ℝ)| * L k) := fun k ↦ by
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        have hm_eq : (m k : ℝ) = (χ k : ℝ) + ∑ i : Fin g, (n i : ℝ) * (a.φ (b i) k : ℝ) := by
          rw [← hym, hyn, a.φ_prod]; simp [a.φ_zpow]
        have hmk : |(m k : ℝ)| ≤ |(χ k : ℝ)| + ∑ i : Fin g, |(n i : ℝ)| * |(a.φ (b i) k : ℝ)| := by
          rw [hm_eq]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_); rw [abs_mul]
        have hnn : 0 ≤ |(χ k : ℝ)| + ∑ i : Fin g, |(n i : ℝ)| * |(a.φ (b i) k : ℝ)| :=
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        calc |(m k : ℝ)| * |Real.log (if 0 ≤ m k then r.R k else r.ρ k)|
            ≤ (|(χ k : ℝ)| + ∑ i : Fin g, |(n i : ℝ)| * |(a.φ (b i) k : ℝ)|) * L k := mul_le_mul hmk (hL k) (abs_nonneg _) hnn
          _ = |(χ k : ℝ)| * L k + ∑ i : Fin g, |(n i : ℝ)| * (|(a.φ (b i) k : ℝ)| * L k) := by
              rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      calc ∑ k : Fin g, (m k : ℝ) * Real.log (if 0 ≤ m k then r.R k else r.ρ k)
          ≤ ∑ k : Fin g, (|(χ k : ℝ)| * L k + ∑ i : Fin g, |(n i : ℝ)| * (|(a.φ (b i) k : ℝ)| * L k)) := Finset.sum_le_sum fun k _ ↦ hm_le k
        _ = C₀ + ∑ i : Fin g, |(n i : ℝ)| * ∑ k : Fin g, |(a.φ (b i) k : ℝ)| * L k := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]; simp only [C₀, Finset.mul_sum]
    calc -a.valLin y - (∑ k : Fin g, (χ k : ℝ) * logNorm y.1 k) + ∑ k : Fin g, (m k : ℝ) * Real.log (if 0 ≤ m k then r.R k else r.ρ k)
        ≤ (∑ i : Fin g, |(n i : ℝ)| * |a.valLin (b i)|) + ((∑ i : Fin g, |(n i : ℝ)| * ∑ k : Fin g, |(χ k : ℝ)| * |logNorm (b i).1 k|) +
            (C₀ + ∑ i : Fin g, |(n i : ℝ)| * ∑ k : Fin g, |(a.φ (b i) k : ℝ)| * L k)) := by linarith
      _ = C₀ + ∑ i : Fin g, A i * |(n i : ℝ)| := by
          rw [add_comm C₀, ← add_assoc, ← add_assoc, add_comm _ C₀]
          congr 1; simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [A]; ring
  have hquad_y : (c / 2) * ∑ i : Fin g, (n i : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * a.valBilin y y := by
    rw [hyn]; linarith [hquad n]
  have hquad_i : ∀ i : Fin g, A i * |(n i : ℝ)| - (c / 2) * (n i : ℝ) ^ 2 ≤ M ^ 2 / c - (c / 4) * (n i : ℝ) ^ 2 := fun i ↦ by
    have hAi : A i ≤ M := Finset.single_le_sum (f := A) (fun j _ ↦ add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _)))) (Finset.mem_univ i)
    have hsq : 0 ≤ (c * |(n i : ℝ)| - 2 * M) ^ 2 := sq_nonneg _
    have hAM : A i * |(n i : ℝ)| ≤ M * |(n i : ℝ)| := mul_le_mul_of_nonneg_right hAi (abs_nonneg _)
    have hMM : M * |(n i : ℝ)| ≤ (c / 4) * (n i : ℝ) ^ 2 + M ^ 2 / c := by
      have : 4 * c * (M * |(n i : ℝ)|) ≤ 4 * c * ((c / 4) * (n i : ℝ) ^ 2 + M ^ 2 / c) := by
        have hc0 : c ≠ 0 := hc.ne'
        calc 4 * c * (M * |(n i : ℝ)|) = 4 * M * c * |(n i : ℝ)| := by ring
          _ ≤ c ^ 2 * (n i : ℝ) ^ 2 + 4 * M ^ 2 := by nlinarith [sq_abs (n i : ℝ)]
          _ = 4 * c * ((c / 4) * (n i : ℝ) ^ 2 + M ^ 2 / c) := by field_simp
      exact le_of_mul_le_mul_left this (by positivity)
    linarith
  have hsum_bound : Real.log ε ≤ C₀ + (g : ℝ) * (M ^ 2 / c) - (c / 4) * ∑ i : Fin g, (n i : ℝ) ^ 2 := by
    calc Real.log ε ≤ C₀ + (∑ i : Fin g, A i * |(n i : ℝ)|) - (c / 2) * ∑ i : Fin g, (n i : ℝ) ^ 2 := by linarith
      _ = C₀ + ∑ i : Fin g, (A i * |(n i : ℝ)| - (c / 2) * (n i : ℝ) ^ 2) := by
          rw [add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ C₀ + ∑ _i : Fin g, (M ^ 2 / c - (c / 4) * (n _i : ℝ) ^ 2) := by
          rw [add_le_add_iff_left]; exact Finset.sum_le_sum fun i _ ↦ hquad_i i
      _ = C₀ + (g : ℝ) * (M ^ 2 / c) - (c / 4) * ∑ i : Fin g, (n i : ℝ) ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  refine ⟨n, fun j _ ↦ Set.mem_Icc.mpr ?_, by simpa [F, hyn] using hym⟩
  have hnj_sq : (n j : ℝ) ^ 2 ≤ B₀ := by
    have h1 : (c / 4) * (n j : ℝ) ^ 2 ≤ (c / 4) * ∑ i : Fin g, (n i : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ ↦ sq_nonneg (n i : ℝ)) (Finset.mem_univ j)) (by positivity)
    exact ((le_div_iff₀ (by positivity : 0 < c / 4)).mpr (by linarith)).trans (le_max_right _ _)
  have habs_sq : |(n j : ℝ)| ≤ (n j : ℝ) ^ 2 := by
    rcases eq_or_ne (n j) 0 with h0 | hne; · simp [h0]
    calc |(n j : ℝ)| = |(n j : ℝ)| * 1 := (mul_one _).symm
      _ ≤ |(n j : ℝ)| * |(n j : ℝ)| := mul_le_mul_of_nonneg_left (by exact_mod_cast Int.one_le_abs hne) (abs_nonneg _)
      _ = (n j : ℝ) ^ 2 := by rw [← sq, sq_abs]
  have hleB : |(n j : ℝ)| ≤ (B : ℝ) := (habs_sq.trans hnj_sq).trans (Int.le_ceil _)
  exact ⟨by exact_mod_cast (abs_le.mp hleB).1, by exact_mod_cast (abs_le.mp hleB).2⟩

open Classical in
/-- Canonical Fourier basis element `θ_χ` associated to `χ : Fin g → ℤ` for an ample automorphy factor `a`. -/
def thetaBasis (ha : a.IsAmple) (χ : Fin g → ℤ) : EntireLaurent K g where
  coeff m := if h : m - χ ∈ a.polRange then (a.d h.choose : K) * (evalChar χ h.choose.1).val else 0
  tendsto_zero := thetaBasis_tendsto_zero ha χ

theorem thetaBasis_coeff_add_φ (ha : a.IsAmple) (χ : Fin g → ℤ) (y : Y) :
    (a.thetaBasis ha χ).coeff (χ + a.φ y) = (a.d y : K) * (evalChar χ y.1).val := by
  classical
  have hmem : (χ + a.φ y) - χ ∈ a.polRange := ⟨y, by simp⟩
  simp only [thetaBasis, hmem, ↓reduceDIte]
  have hy : hmem.choose = y := ha.2.1 (by simpa using hmem.choose_spec)
  rw [hy]

theorem thetaBasis_coeff_self (ha : a.IsAmple) (χ : Fin g → ℤ) : (a.thetaBasis ha χ).coeff χ = 1 := by
  simpa using a.thetaBasis_coeff_add_φ ha χ 1

theorem thetaBasis_coeff_eq_zero (ha : a.IsAmple) {χ m : Fin g → ℤ} (hm : m - χ ∉ a.polRange) :
    (a.thetaBasis ha χ).coeff m = 0 := by
  classical simp only [thetaBasis, hm, ↓reduceDIte]

theorem thetaBasis_mem_thetaSpace (ha : a.IsAmple) (χ : Fin g → ℤ) : a.thetaBasis ha χ ∈ ThetaSpace a := by
  rw [mem_thetaSpace_iff, a.isEquivariant_iff_coeff]
  intro y m
  by_cases hm : m - χ ∈ a.polRange
  · obtain ⟨z, hz⟩ := hm
    have hm_eq : m = χ + a.φ z := by rw [hz, add_sub_cancel]
    rw [hm_eq, add_assoc, ← a.φ_mul, a.thetaBasis_coeff_add_φ, a.thetaBasis_coeff_add_φ, a.d_mul,
      Subgroup.coe_mul, evalChar_mul, evalChar_add]
    simp only [Units.val_mul]; ring
  · have hm' : (m + a.φ y) - χ ∉ a.polRange := fun h ↦ hm <| by
      have : (m + a.φ y) - χ - a.φ y ∈ a.polRange := a.polRange.sub_mem h ⟨y, rfl⟩
      simpa [add_sub_right_comm] using this
    rw [a.thetaBasis_coeff_eq_zero ha hm, a.thetaBasis_coeff_eq_zero ha hm', mul_zero]

theorem thetaBasis_add_φ (ha : a.IsAmple) (χ : Fin g → ℤ) (y : Y) :
    a.thetaBasis ha (χ + a.φ y) = ((a.d y : K) * (evalChar χ y.1).val)⁻¹ • a.thetaBasis ha χ := by
  ext m
  rw [EntireLaurent.smul_coeff]
  by_cases hm : m - (χ + a.φ y) ∈ a.polRange
  · obtain ⟨z, hz⟩ := hm
    have hm1 : m = (χ + a.φ y) + a.φ z := by rw [hz, add_sub_cancel]
    have hm2 : m = χ + a.φ (y * z) := by rw [hm1, a.φ_mul, add_assoc]
    rw [hm1, a.thetaBasis_coeff_add_φ, ← hm1, hm2, a.thetaBasis_coeff_add_φ, a.d_mul, Subgroup.coe_mul,
      evalChar_mul, evalChar_add]
    simp only [Units.val_mul]
    have hdy : (a.d y : K) ≠ 0 := (a.d y).ne_zero
    have hev : (evalChar χ y.1).val ≠ 0 := (evalChar χ y.1).ne_zero
    field_simp
  · have hm' : m - χ ∉ a.polRange := fun h ↦ hm <| by
      have : m - χ - a.φ y ∈ a.polRange := a.polRange.sub_mem h ⟨y, rfl⟩
      simpa [sub_add_eq_sub_sub] using this
    rw [a.thetaBasis_coeff_eq_zero ha hm, a.thetaBasis_coeff_eq_zero ha hm', mul_zero]

theorem neg_log_norm_thetaBasis_coeff (ha : a.IsAmple) (χ : Fin g → ℤ) (y : Y) :
    -Real.log ‖(a.thetaBasis ha χ).coeff (χ + a.φ y)‖ = a.valQuad y + ∑ i : Fin g, (χ i : ℝ) * logNorm y.1 i := by
  rw [a.thetaBasis_coeff_add_φ, norm_mul,
    Real.log_mul (norm_pos_iff.mpr (a.d y).ne_zero).ne' (norm_pos_iff.mpr (evalChar χ y.1).ne_zero).ne',
    neg_add, ← neg_log_norm_evalChar]; rfl

/-- Canonical `K`-basis of `ThetaSpace a` indexed by `(Fin g → ℤ) ⧸ a.polRange`. -/
def thetaSpaceBasis (ha : a.IsAmple) : Module.Basis ((Fin g → ℤ) ⧸ a.polRange) K (ThetaSpace a) :=
  have : Finite ((Fin g → ℤ) ⧸ a.polRange) := a.finite_quotient_polRange ha.1 ha.2.1
  haveI := Fintype.ofFinite ((Fin g → ℤ) ⧸ a.polRange)
  Module.Basis.mk
    (v := fun q : (Fin g → ℤ) ⧸ a.polRange ↦ ⟨a.thetaBasis ha q.out, a.thetaBasis_mem_thetaSpace ha q.out⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc q₀
      have hcoeff : (∑ q : (Fin g → ℤ) ⧸ a.polRange, c q • a.thetaBasis ha q.out).coeff q₀.out = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, EntireLaurent.zero_coeff] using
          congrArg (fun f : ThetaSpace a ↦ f.1.coeff q₀.out) hc
      let coeffLM : EntireLaurent K g →ₗ[K] K :=
        { toFun := fun f ↦ f.coeff q₀.out, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      change coeffLM (∑ q, c q • a.thetaBasis ha q.out) = 0 at hcoeff
      rw [map_sum] at hcoeff
      have hterm : ∀ q ≠ q₀, coeffLM (c q • a.thetaBasis ha q.out) = 0 := fun q hq ↦ by
        have hnot : q₀.out - q.out ∉ a.polRange := fun hmem ↦ hq <| by
          have hdiff : -(q.out) + q₀.out ∈ a.polRange := by rwa [← sub_eq_neg_add]
          simpa [Quotient.out_eq'] using QuotientAddGroup.eq.mpr hdiff
        simp [coeffLM, a.thetaBasis_coeff_eq_zero ha hnot]
      rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ hterm q hq) (fun h ↦ absurd (Finset.mem_univ _) h)] at hcoeff
      simpa [coeffLM, a.thetaBasis_coeff_self] using hcoeff)
    (by
      rintro ⟨f, hf⟩ _; rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun q ↦ f.coeff q.out, Subtype.ext ?_⟩
      ext m
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      let coeffLM : EntireLaurent K g →ₗ[K] K :=
        { toFun := fun h ↦ h.coeff m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      change coeffLM (∑ q : (Fin g → ℤ) ⧸ a.polRange, f.coeff q.out • a.thetaBasis ha q.out) = f.coeff m
      rw [map_sum]
      let q₀ : (Fin g → ℤ) ⧸ a.polRange := QuotientAddGroup.mk m
      have hmem : m - q₀.out ∈ a.polRange := by
        have h0 := QuotientAddGroup.eq.mp (Quotient.out_eq' q₀)
        rwa [← sub_eq_neg_add] at h0
      obtain ⟨y, hy⟩ := hmem
      have hm_eq : m = q₀.out + a.φ y := by rw [hy, add_sub_cancel]
      have hterm : ∀ q ≠ q₀, coeffLM (f.coeff q.out • a.thetaBasis ha q.out) = 0 := fun q hq ↦ by
        have hnot : m - q.out ∉ a.polRange := fun h ↦ hq <| by
          have hdiff : -(q.out) + m ∈ a.polRange := by rwa [← sub_eq_neg_add]
          simpa [q₀, Quotient.out_eq'] using QuotientAddGroup.eq.mpr hdiff
        simp [coeffLM, a.thetaBasis_coeff_eq_zero ha hnot]
      rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ hterm q hq) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [coeffLM, LinearMap.coe_mk, AddHom.coe_mk, EntireLaurent.smul_coeff]
      rw [hm_eq, a.thetaBasis_coeff_add_φ, (a.isEquivariant_iff_coeff f).mp hf y q₀.out]; ring)

theorem finrank_thetaSpace (ha : a.IsAmple) :
    Module.finrank K (ThetaSpace a) = Nat.card ((Fin g → ℤ) ⧸ a.polRange) := by
  have : Finite ((Fin g → ℤ) ⧸ a.polRange) := a.finite_quotient_polRange ha.1 ha.2.1
  have := Fintype.ofFinite ((Fin g → ℤ) ⧸ a.polRange)
  rw [Module.finrank_eq_card_basis (a.thetaSpaceBasis ha), Nat.card_eq_fintype_card]
end ThetaBasis
end EntireAutomorphyFactor

end Lib.AlgebraicGeometry.Degeneration
