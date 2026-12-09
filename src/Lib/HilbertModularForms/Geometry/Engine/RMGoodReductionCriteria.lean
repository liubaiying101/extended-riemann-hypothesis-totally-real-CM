module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaTori
public import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Mathlib.Tactic.TypeStar

/-!
# RM Good-Reduction Criteria, Integral Normal Generation, and Peak-Coordinate Scaling

Connects the complex RM theta spaces `(rmLattice P τ, rmAutomorphyForm e n τ, rmMultiplier e n τ)`
to `Lib.Shimura.GoodReduction.TorsionSizes.HasGoodReduction` and
`Lib.Shimura.ThetaNormality.NormalGeneration` (`normBall_pow_pow`, `finrank_reduction_eq`,
`IsIntegralCoords`), plus peak-valuation scaling for `RMHasPeakCharts`.
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_coprime_dualLattice_kill (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : Nat.Coprime n (2 * p))
    (τ : HilbertHalfSpace F) :
    ∃ N : ℕ, Nat.Coprime N (2 * p) ∧ N ≠ 0 ∧
      ∀ a ∈ rmDualLattice P e n τ, N • a ∈ rmLattice P τ := by
  refine ⟨Nat.card (rmDualTorsion P e n τ), rmDualTorsion_card_coprime P he hn τ, ?_, ?_⟩
  · intro hN
    have hcop := rmDualTorsion_card_coprime P he hn τ
    rw [hN, Nat.coprime_zero_left] at hcop
    omega
  · intro a ha
    have hq : Nat.card (rmDualTorsion P e n τ) •
        (QuotientAddGroup.mk ⟨a, ha⟩ : rmDualTorsion P e n τ) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    exact hq

theorem rmHasGoodReduction_of_multiplicativeNorm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n r : ℕ} (hn : Nat.Coprime n (2 * p))
    (hr : 1 < r) (τ : HilbertHalfSpace F) (v : Valuation ℂ ℝ≥0)
    (hv_cop : ∀ k : ℕ, Nat.Coprime k (2 * p) → v k = 1) (hvr : v r = 1)
    (hmult : HasMultiplicativeNorm v (rmLattice P τ)) :
    HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e n τ) (rmMultiplier e n τ) v r := by
  have hn0 : n ≠ 0 := fun h ↦ by rw [h, Nat.coprime_zero_left] at hn; omega
  obtain ⟨N, hN_cop, -, hN_kill⟩ := exists_coprime_dualLattice_kill P he hn τ
  exact {
    toIsAmpleType := rmIsAmpleType P he.1 he.2.1 hn0 τ
    dual_torsion := ⟨N, hv_cop N hN_cop, hN_kill⟩
    val_eq_one := hvr
    one_lt := hr
    hasMultiplicativeNorm := hmult }

theorem rmTheta_normBall_pow_pow (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n r : ℕ} (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e n τ) (rmMultiplier e n τ) v r)
    {f : RMComplexSpace F → ℂ} (hf : f ∈ rmThetaSpace P e n τ)
    {L₀ : Submodule ℤ (RMComplexSpace F)} [IsFullRankLattice L₀] {ζ : RMComplexSpace F → ℂ}
    (hAH : IsAppellHumbert (L := L₀) (rmAutomorphyForm e n τ) ζ)
    (hf_L₀ : f ∈ (rmAutomorphyForm e n τ).thetaSpace (L := L₀) ζ)
    (h_div : ∀ u : RMComplexSpace F, r • u ∈ rmLattice P τ → u ∈ L₀) (j : ℕ) :
    haveI := rmLattice_discrete P τ
    haveI := rmLattice_isZLattice P τ
    HasGoodReduction.normBall (L := rmLattice P τ) (rmAutomorphyForm e n τ)
        (rmMultiplier e n τ) v f ^ r ^ j =
      HasGoodReduction.normBall (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e n τ)
        (rmMultiplier e n τ ^ r ^ j) v (f ^ r ^ j) := by
  have _ := he
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  exact G.normBall_pow_pow hf hAH hf_L₀ h_div j

theorem rmTheta_finrank_reduction_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n r : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e n τ) (rmMultiplier e n τ) v r)
    {f : RMComplexSpace F → ℂ} (hf : f ∈ rmThetaSpace P e n τ) (hf_ne : f ≠ 0)
    {W : Type} [AddCommGroup W] [Module v.valuationSubring W] [Module.Finite v.valuationSubring W]
    {ballMap : W →ₗ[v.valuationSubring] RMComplexSpace F → ℂ}
    (h_range : ballMap.range =
      HasGoodReduction.normBall (L := rmLattice P τ) (rmAutomorphyForm e n τ)
        (rmMultiplier e n τ) v f)
    {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q]
    {φ : v.valuationSubring →+* k} (hφ : Function.Surjective φ) {reduction : W →ₛₗ[φ] Q}
    (h_zero : ∀ w : W, reduction w = 0 ↔
      LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e n τ) v (ballMap w) <
        LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e n τ) v f) :
    Module.finrank k (Submodule.span k (Set.range reduction)) =
      n ^ Module.finrank ℚ F * polDegree P e := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  exact (G.finrank_reduction_eq hf hf_ne h_range hφ h_zero).trans (rmThetaSpace_finrank P he hn τ)

theorem exists_peak_coord_valuation {J : Type*} [Finite J] [Nonempty J]
    (v : Valuation ℂ ℝ≥0) {w : J → ℂ} (hw : ∃ j : J, w j ≠ 0) :
    ∃ o : J, w o ≠ 0 ∧ ∀ j : J, v (w j / w o) ≤ 1 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨o, -, ho_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v (w j))
    Finset.univ_nonempty
  obtain ⟨j₀, hj₀⟩ := hw
  have ho_ne : w o ≠ 0 := by
    intro ho0
    have hle : v (w j₀) ≤ v (w o) := ho_max j₀ (Finset.mem_univ j₀)
    rw [ho0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hle
    exact hj₀ hle
  refine ⟨o, ho_ne, fun j ↦ ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (ho_max j (Finset.mem_univ j)) zero_le

theorem exists_isIntegralCoords_of_ne_zero {J : Type} [Finite J] [Nonempty J]
    (v : Valuation ℂ ℝ≥0) {w : J → ℂ} (hw : ∃ j : J, w j ≠ 0) :
    ∃ scaled : J → v.valuationSubring, IsIntegralCoords (v := v) w scaled := by
  obtain ⟨o, ho_ne, ho_le⟩ := exists_peak_coord_valuation v hw
  refine ⟨fun j ↦ ⟨w j / w o, ho_le j⟩, w o, fun _ ↦ rfl, o, ?_⟩
  simp [div_self ho_ne]

end Lib.HilbertModularForms.Geometry.Engine
