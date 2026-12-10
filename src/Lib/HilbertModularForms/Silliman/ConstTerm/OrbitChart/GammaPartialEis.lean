module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.PartialEisZero
public import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# `Gamma P 𝔫 c₀`-invariant partial Eisenstein series

Constructs `gammaPartialEis P 𝔫 c₀ hg₁ m ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) (2 * m)` for
`2 ≤ m` by averaging `partialEis (2 * m) (eisUnits 𝔫 4) L₁ L₂ (-g₁ 1 0) (g₁ 0 0) · 0` over
the finite quotient `Gamma P 𝔫 c₀ ⧸ GammaPrincipal P 𝔫 c₀`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section GammaPartialEis

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Right multiplication of a row vector `p = (u, v) ∈ F × F` by a matrix `g ∈ GL₂(F)`. -/
def mulRow (g : GL (Fin 2) F) (p : F × F) : F × F :=
  (p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 0,
   p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 1)

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma mulRow_assoc (g₁ g₂ : GL (Fin 2) F) (p : F × F) :
    mulRow g₂ (mulRow g₁ p) = mulRow (g₁ * g₂) p := by
  ext <;> simp [mulRow, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma mulRow_one (p : F × F) : mulRow 1 p = p := by ext <;> simp [mulRow]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma mulRow_smul (g : GL (Fin 2) F) (c : F) (p : F × F) :
    mulRow g (c * p.1, c * p.2) = (c * (mulRow g p).1, c * (mulRow g p).2) := by
  ext <;> dsimp [mulRow] <;> ring

omit [NumberField.IsTotallyReal F] in
lemma norm_unit_even_zpow (ε : (𝓞 F)ˣ) (m : ℕ) :
    (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ ((2 * m : ℕ) : ℤ) = 1 := by
  have h1 : Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 ∨ Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := by
    rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h
    · left; rw [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), h]; norm_num
    · right; rw [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), h]; norm_num
  rw [zpow_natCast, pow_mul]
  rcases h1 with h | h <;> simp [h]

omit [NumberField.IsTotallyReal F] in
lemma detNormFactor_even (m : ℕ) (g : GL (Fin 2) F) :
    detNormFactor ((2 * m : ℕ) : ℤ) g = ((|(Algebra.norm ℚ (g.det : F) : ℝ)| ^ m : ℝ) : ℂ) := by
  simp only [detNormFactor, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [show (2 * (m : ℝ)) / 2 = (m : ℝ) by ring, Real.rpow_natCast]

omit [NumberField.IsTotallyReal F] in
lemma detNormFactor_eq_one_of_mem_gamma {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c₀) (m : ℕ) :
    detNormFactor ((2 * m : ℕ) : ℤ) γ = 1 := by
  obtain ⟨u, hu⟩ := ((mem_Gamma_iff P 𝔫 c₀).mp hγ).2.2.2.2.2.2
  have hdet : (γ.det : F) = ((u : 𝓞 F) : F) := (congrArg Units.val hu).symm
  have hnorm : |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1 := by
    rw [hdet]
    rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h <;>
      simp [← Algebra.coe_norm_int (K := F) (u : 𝓞 F), h]
  rw [detNormFactor_even, hnorm, one_pow, Complex.ofReal_one]

omit [NumberField.IsTotallyReal F] in
lemma inCosetPair_gamma_iff {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c₀)
    (u₀ v₀ : F) (p : F × F) :
    inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟)
        (FractionalIdeal.mk0 F 𝔫 * 𝔟) u₀ v₀ p ↔
      inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟)
        (FractionalIdeal.mk0 F 𝔫 * 𝔟)
        (mulRow γ (u₀, v₀)).1 (mulRow γ (u₀, v₀)).2 (mulRow γ p) := by
  let L₁ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟
  let L₂ := FractionalIdeal.mk0 F 𝔫 * 𝔟
  have hfwd {h : GL (Fin 2) F} (hh : h ∈ Gamma P 𝔫 c₀) {a b : F} {q : F × F}
      (hq : inCosetPair L₁ L₂ a b q) :
      inCosetPair L₁ L₂ (mulRow h (a, b)).1 (mulRow h (a, b)).2 (mulRow h q) := by
    obtain ⟨-, h00, h01, h10, h11, -, -⟩ := (mem_Gamma_iff P 𝔫 c₀).mp hh
    have h10' : (h : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((periodIdeal P c₀)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have := mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
        (FractionalIdeal.zero_le ((periodIdeal P c₀)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
      rw [mul_one] at this; exact this h10
    have hL1 : (L₁ : FractionalIdeal (𝓞 F)⁰ F) =
        (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (L₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      simp only [L₁, L₂, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc]
    have hL2 : (L₂ : FractionalIdeal (𝓞 F)⁰ F) =
        (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F) * (L₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hL1, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
    constructor
    · rw [show (mulRow h q).1 - (mulRow h (a, b)).1 =
          (q.1 - a) * (h : Matrix (Fin 2) (Fin 2) F) 0 0 +
            (q.2 - b) * (h : Matrix (Fin 2) (Fin 2) F) 1 0 by dsimp [mulRow]; ring]
      refine Submodule.add_mem _ ?_ ?_
      · have hm := FractionalIdeal.mul_mem_mul hq.1 h00; rwa [mul_one] at hm
      · rw [mul_comm]; have hm := FractionalIdeal.mul_mem_mul h10' hq.2; rwa [← hL1] at hm
    · rw [show (mulRow h q).2 - (mulRow h (a, b)).2 =
          (q.1 - a) * (h : Matrix (Fin 2) (Fin 2) F) 0 1 +
            (q.2 - b) * (h : Matrix (Fin 2) (Fin 2) F) 1 1 by dsimp [mulRow]; ring]
      refine Submodule.add_mem _ ?_ ?_
      · rw [mul_comm]; have hm := FractionalIdeal.mul_mem_mul h01 hq.1; rwa [← hL2] at hm
      · have hm := FractionalIdeal.mul_mem_mul hq.2 h11; rwa [mul_one] at hm
  refine ⟨hfwd hγ, fun h ↦ ?_⟩
  have hb := hfwd ((Gamma P 𝔫 c₀).inv_mem hγ) h
  rw [Prod.mk.eta, mulRow_assoc, mulRow_assoc, mul_inv_cancel, mulRow_one, mulRow_one] at hb
  exact hb

omit [NumberField.IsTotallyReal F] in
lemma mulRow_mem_of_mem_gamma {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c₀)
    {u₀ v₀ : F} (hu₀ : u₀ ∈ ((periodIdeal P c₀)⁻¹ * 𝔟 : FractionalIdeal (𝓞 F)⁰ F))
    (hv₀ : v₀ ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
    (mulRow γ (u₀, v₀)).1 ∈ ((periodIdeal P c₀)⁻¹ * 𝔟 : FractionalIdeal (𝓞 F)⁰ F) ∧
    (mulRow γ (u₀, v₀)).2 ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨-, h00, h01, h10, h11, -, -⟩ := (mem_Gamma_iff P 𝔫 c₀).mp hγ
  have hu₀' : u₀ ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [Units.val_inv_eq_inv_val] at hu₀
  have h10' : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have := mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
      (FractionalIdeal.zero_le (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    rw [mul_one] at this; exact this h10
  constructor
  · dsimp only [mulRow]
    refine Submodule.add_mem _ ?_ ?_
    · have hm := FractionalIdeal.mul_mem_mul hu₀ h00; rwa [mul_one] at hm
    · rw [mul_comm v₀, Units.val_inv_eq_inv_val]; exact FractionalIdeal.mul_mem_mul h10' hv₀
  · dsimp only [mulRow]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_comm u₀]
      have hm := FractionalIdeal.mul_mem_mul h01 hu₀'
      rwa [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul] at hm
    · have hm := FractionalIdeal.mul_mem_mul hv₀ h11; rwa [mul_one] at hm

omit [NumberField.IsTotallyReal F] in
lemma mulRow_sub_mem_of_mem_gammaPrincipal {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GammaPrincipal P 𝔫 c₀)
    {u₀ v₀ : F} (hu₀ : u₀ ∈ ((periodIdeal P c₀)⁻¹ * 𝔟 : FractionalIdeal (𝓞 F)⁰ F))
    (hv₀ : v₀ ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
    (mulRow γ (u₀, v₀)).1 - u₀ ∈ (((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ∧
    (mulRow γ (u₀, v₀)).2 - v₀ ∈ ((FractionalIdeal.mk0 F 𝔫 * 𝔟 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨-, -, h00s, h01, h10, -, h11s, -⟩ := (mem_GammaPrincipal_iff P 𝔫 c₀).mp hγ
  have hu₀' : u₀ ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [Units.val_inv_eq_inv_val] at hu₀
  have hL1 : (((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟 :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) *
        (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0]
  have hL2 : ((FractionalIdeal.mk0 F 𝔫 * 𝔟 :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [Units.val_mul, FractionalIdeal.coe_mk0]
  constructor
  · rw [show (mulRow γ (u₀, v₀)).1 - u₀ =
        u₀ * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) + v₀ * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 by
      dsimp [mulRow]; ring, hL1]
    refine Submodule.add_mem _ ?_ ?_
    · have hm := FractionalIdeal.mul_mem_mul hu₀' h00s
      rwa [mul_right_comm] at hm
    · rw [mul_comm v₀]; exact FractionalIdeal.mul_mem_mul h10 hv₀
  · rw [show (mulRow γ (u₀, v₀)).2 - v₀ =
        u₀ * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + v₀ * ((γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) by
      dsimp [mulRow]; ring, hL2]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_comm u₀]
      have hm := FractionalIdeal.mul_mem_mul h01 hu₀'
      rwa [mul_comm (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F), mul_assoc,
        ← mul_assoc (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F),
        mul_inv_cancel₀ (Units.ne_zero _), one_mul] at hm
    · rw [mul_comm v₀]; exact FractionalIdeal.mul_mem_mul h11s hv₀

omit [NumberField.IsTotallyReal F] in
lemma unit_sub_one_mul_mem {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hu₀ : u₀ ∈ ((periodIdeal P c₀)⁻¹ * 𝔟 : FractionalIdeal (𝓞 F)⁰ F))
    (hv₀ : v₀ ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
    (∀ ε ∈ eisUnits 𝔫 4, (((ε : 𝓞 F) : F) - 1) * u₀ ∈
      (((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) ∧
    (∀ ε ∈ eisUnits 𝔫 4, (((ε : 𝓞 F) : F) - 1) * v₀ ∈
      ((FractionalIdeal.mk0 F 𝔫 * 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) := by
  have hmem (ε : (𝓞 F)ˣ) (hε : ε ∈ eisUnits 𝔫 4) :
      (((ε : 𝓞 F) : F) - 1) ∈ (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hm := FractionalIdeal.mul_mem_mul (hmem ε hε) hu₀
    have hEq : (((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) *
        (((periodIdeal P c₀)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) := by
      simp only [Units.val_mul]; ring
    rw [hEq]; exact hm
  · exact FractionalIdeal.mul_mem_mul (hmem ε hε) hv₀

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma inCosetPair_unit_smul_of {U : Subgroup (𝓞 F)ˣ} {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (ε : (𝓞 F)ˣ) (hε : ε ∈ U) (p : F × F) (hp : inCosetPair L₁ L₂ u₀ v₀ p) :
    inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2) :=
  ⟨by rw [show ((ε : 𝓞 F) : F) * p.1 - u₀ = ((ε : 𝓞 F) : F) * (p.1 - u₀) + (((ε : 𝓞 F) : F) - 1) * u₀ by ring]
      exact (L₁.1 : Submodule (𝓞 F) F).add_mem
        (by simpa [Algebra.smul_def] using (L₁.1 : Submodule (𝓞 F) F).smul_mem (ε : 𝓞 F) hp.1) (hU1 ε hε),
   by rw [show ((ε : 𝓞 F) : F) * p.2 - v₀ = ((ε : 𝓞 F) : F) * (p.2 - v₀) + (((ε : 𝓞 F) : F) - 1) * v₀ by ring]
      exact (L₂.1 : Submodule (𝓞 F) F).add_mem
        (by simpa [Algebra.smul_def] using (L₂.1 : Submodule (𝓞 F) F).smul_mem (ε : 𝓞 F) hp.2) (hU2 ε hε)⟩

/-- Finite-index subgroup `GammaPrincipal P 𝔫 c₀` inside `Gamma P 𝔫 c₀`. -/
def gammaPrincipalInGamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    Subgroup (Gamma P 𝔫 c₀) :=
  (GammaPrincipal P 𝔫 c₀).subgroupOf (Gamma P 𝔫 c₀)

omit [NumberField.IsTotallyReal F] in
instance finiteIndex_gammaPrincipalInGamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : (gammaPrincipalInGamma P 𝔫 c₀).FiniteIndex := by
  have _ := finiteIndex_gammaPrincipal_in_one P 𝔫 c₀
  change (((GammaPrincipal P 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).comap
    (Subgroup.inclusion (gamma_le_gammaPrincipal_one P 𝔫 c₀))).FiniteIndex
  infer_instance

omit [NumberField.IsTotallyReal F] in
instance finiteIndex_gamma_in_one (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ((Gamma P 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex := by
  have _ := finiteIndex_gammaPrincipal_in_one P 𝔫 c₀
  exact Subgroup.finiteIndex_of_le (H := (GammaPrincipal P 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀))
    (fun _ h ↦ gammaPrincipal_le_gamma P le_rfl c₀ h)

omit [NumberField.IsTotallyReal F] in
instance instFintypeGammaQuot (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Fintype (Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀) :=
  Fintype.ofFinite _

/-- `Gamma P 𝔫 c₀`-averaged partial Eisenstein series of even weight `2 * m` associated to `g₁`. -/
def gammaPartialEis (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g₁ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (m : ℕ) (z : HilbertHalfSpace F) : ℂ :=
  let 𝔟₁ := cuspB P ⟨g₁, hg₁, c₀⟩
  let L₁ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let L₂ := FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
    let p := mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
    partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4) L₁ L₂ p.1 p.2 z 0

omit [NumberField.IsTotallyReal F] in
lemma row_g_mem_cuspB {P : PolarizationData F} {c₀ : NarrowClassGroup F}
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    -(g : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        ((periodIdeal P c₀)⁻¹ * cuspB P ⟨g, hg, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) ∧
      (g : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (cuspB P ⟨g, hg, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
  refine ⟨?_, Submodule.mem_sup_left (FractionalIdeal.mem_spanSingleton_self _ _)⟩
  have h1 : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      ((periodIdeal P c₀)⁻¹ * cuspB P ⟨g, hg, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F) ≤
        (cuspB P ⟨g, hg, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
    have hle' := mul_le_mul_of_nonneg_left hle
      (FractionalIdeal.zero_le ((periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
    rw [mul_left_comm, inv_mul_cancel₀ (Units.ne_zero _), mul_one] at hle'
    rw [Units.val_inv_eq_inv_val]; exact hle' (FractionalIdeal.mem_spanSingleton_self _ _)
  exact Submodule.neg_mem _ h1

omit [NumberField.IsTotallyReal F] in
private lemma isHolomorphic_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → HilbertHalfSpace F → ℂ) (hf : ∀ i ∈ s, IsHolomorphic (f i)) :
    IsHolomorphic (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHolomorphic_zero
  | @insert a s has ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a s, f i z) = (fun z ↦ f a z + ∑ i ∈ s, f i z) :=
      funext fun z ↦ Finset.sum_insert has
    rw [h1]
    exact IsHolomorphic.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `gammaPartialEis P 𝔫 c₀ hg₁ m` lies in `ClassicalSubgroupForms (Gamma P 𝔫 c₀) (2 * m)`. -/
theorem gammaPartialEis_mem (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g₁ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) {m : ℕ} (hm : 2 ≤ m) :
    gammaPartialEis P 𝔫 c₀ hg₁ m ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((2 * m : ℕ) : ℤ) := by
  let 𝔟₁ := cuspB P ⟨g₁, hg₁, c₀⟩
  let L₁ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let L₂ := FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let p₀ : F × F := (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
  have hp₀ := row_g_mem_cuspB (P := P) (c₀ := c₀) hg₁
  have hUk : ∀ ε ∈ eisUnits 𝔫 4, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ ((2 * m : ℕ) : ℤ) = 1 :=
    fun ε _ ↦ norm_unit_even_zpow ε m
  have hU_fin : (eisUnits 𝔫 4).FiniteIndex := eisUnits_finiteIndex 𝔫 4
  have hhol : IsHolomorphic (gammaPartialEis P 𝔫 c₀ hg₁ m) := by
    unfold gammaPartialEis
    refine isHolomorphic_finset_sum Finset.univ _ fun r _ ↦ ?_
    have hr := mulRow_mem_of_mem_gamma (Quotient.out r).2 hp₀.1 hp₀.2
    have hUr := unit_sub_one_mul_mem (𝔫 := 𝔫) hr.1 hr.2
    exact isHolomorphic_partialEis_zero (by omega) hU_fin hUk hUr.1 hUr.2
  have hinv : ∀ γ ∈ Gamma P 𝔫 c₀,
      slash ((2 * m : ℕ) : ℤ) γ (gammaPartialEis P 𝔫 c₀ hg₁ m) = gammaPartialEis P 𝔫 c₀ hg₁ m := by
    intro γ hγ; ext z
    let γg : Gamma P 𝔫 c₀ := ⟨γ, hγ⟩
    have hadd : slash ((2 * m : ℕ) : ℤ) γ (gammaPartialEis P 𝔫 c₀ hg₁ m) z =
        ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
          slash ((2 * m : ℕ) : ℤ) γ (fun w ↦
            partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4) L₁ L₂
              (mulRow (Quotient.out r).1 p₀).1 (mulRow (Quotient.out r).1 p₀).2 w 0) z := by
      simp only [gammaPartialEis, slash, Finset.mul_sum]; rfl
    rw [hadd]
    let e : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀ ≃
        Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀ :=
      { toFun := Quotient.map (· * γg) fun a b hab ↦ by
          have hab' : (a⁻¹ * b : Gamma P 𝔫 c₀).1 ∈ GammaPrincipal P 𝔫 c₀ :=
            (QuotientGroup.leftRel_apply (s := gammaPrincipalInGamma P 𝔫 c₀)).mp hab
          refine (QuotientGroup.leftRel_apply (s := gammaPrincipalInGamma P 𝔫 c₀)).mpr ?_
          change ((a * γg)⁻¹ * (b * γg) : Gamma P 𝔫 c₀).1 ∈ GammaPrincipal P 𝔫 c₀
          have h1 : ((a * γg)⁻¹ * (b * γg) : Gamma P 𝔫 c₀).1 = γ⁻¹ * ((a⁻¹ * b : Gamma P 𝔫 c₀).1 * γ) := by
            simp [γg, mul_assoc]
          rw [h1]
          have hconj := conj_mem_gammaPrincipal P 𝔫 c₀
            (gamma_le_gammaPrincipal_one P 𝔫 c₀ ((Gamma P 𝔫 c₀).inv_mem hγ)) hab'
          simpa [mul_assoc] using hconj
        invFun := Quotient.map (· * γg⁻¹) fun a b hab ↦ by
          have hab' : (a⁻¹ * b : Gamma P 𝔫 c₀).1 ∈ GammaPrincipal P 𝔫 c₀ :=
            (QuotientGroup.leftRel_apply (s := gammaPrincipalInGamma P 𝔫 c₀)).mp hab
          refine (QuotientGroup.leftRel_apply (s := gammaPrincipalInGamma P 𝔫 c₀)).mpr ?_
          change ((a * γg⁻¹)⁻¹ * (b * γg⁻¹) : Gamma P 𝔫 c₀).1 ∈ GammaPrincipal P 𝔫 c₀
          have hconj := conj_mem_gammaPrincipal P 𝔫 c₀ (gamma_le_gammaPrincipal_one P 𝔫 c₀ hγ) hab'
          simpa [γg, mul_assoc] using hconj
        left_inv := Quotient.ind fun a ↦ congrArg QuotientGroup.mk (by simp [mul_assoc])
        right_inv := Quotient.ind fun a ↦ congrArg QuotientGroup.mk (by simp [mul_assoc]) }
    refine (Fintype.sum_equiv e _ (fun r ↦ partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4) L₁ L₂
        (mulRow (Quotient.out r).1 p₀).1 (mulRow (Quotient.out r).1 p₀).2 z 0) fun r ↦ ?_)
    have hr := mulRow_mem_of_mem_gamma (Quotient.out r).2 hp₀.1 hp₀.2
    have hr' := mulRow_mem_of_mem_gamma (Quotient.out (e r)).2 hp₀.1 hp₀.2
    have hUr := unit_sub_one_mul_mem (𝔫 := 𝔫) hr.1 hr.2
    have hUr' := unit_sub_one_mul_mem (𝔫 := 𝔫) hr'.1 hr'.2
    have hrel : (Quotient.out r * γg)⁻¹ * Quotient.out (e r) ∈ gammaPrincipalInGamma P 𝔫 c₀ := by
      refine (QuotientGroup.leftRel_apply (s := gammaPrincipalInGamma P 𝔫 c₀)).mp
        (Quotient.exact (s := QuotientGroup.leftRel _) ?_)
      have h1 : (⟦Quotient.out r * γg⟧ : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀) = e r := by
        have hmk : e ⟦Quotient.out r⟧ = ⟦Quotient.out r * γg⟧ := rfl
        rw [← hmk, Quotient.out_eq]
      exact h1.trans (Quotient.out_eq (e r)).symm
    have hcos_eq : ∀ q : F × F,
        inCosetPair L₁ L₂ (mulRow (Quotient.out r).1 p₀).1 (mulRow (Quotient.out r).1 p₀).2 q ↔
        inCosetPair L₁ L₂ (mulRow (Quotient.out (e r)).1 p₀).1 (mulRow (Quotient.out (e r)).1 p₀).2
          (mulRow γ q) := fun q ↦ by
      rw [inCosetPair_gamma_iff hγ]
      have hmul : mulRow γ (mulRow (Quotient.out r).1 p₀) = mulRow (Quotient.out r * γg).1 p₀ :=
        mulRow_assoc _ _ _
      have hdiff := mulRow_sub_mem_of_mem_gammaPrincipal (𝔟 := 𝔟₁) hrel
        (mulRow_mem_of_mem_gamma (Quotient.out r * γg).2 hp₀.1 hp₀.2).1
        (mulRow_mem_of_mem_gamma (Quotient.out r * γg).2 hp₀.1 hp₀.2).2
      have hmul2 : mulRow ((Quotient.out r * γg)⁻¹ * Quotient.out (e r)).1
          (mulRow (Quotient.out r * γg).1 p₀) = mulRow (Quotient.out (e r)).1 p₀ := by
        rw [mulRow_assoc]; congr 1; simp [mul_assoc]
      change (mulRow ((Quotient.out r * γg)⁻¹ * Quotient.out (e r)).1
            (mulRow (Quotient.out r * γg).1 p₀)).1 - (mulRow (Quotient.out r * γg).1 p₀).1 ∈ _ ∧
          (mulRow ((Quotient.out r * γg)⁻¹ * Quotient.out (e r)).1
            (mulRow (Quotient.out r * γg).1 p₀)).2 - (mulRow (Quotient.out r * γg).1 p₀).2 ∈ _ at hdiff
      rw [hmul2] at hdiff; rw [Prod.mk.eta, hmul]
      have hsub (I : Submodule (𝓞 F) F) {x a b : F} (hab : b - a ∈ I) : x - a ∈ I ↔ x - b ∈ I :=
        ⟨fun h ↦ by convert I.sub_mem h hab using 1; ring,
         fun h ↦ by convert I.add_mem h hab using 1; ring⟩
      exact and_congr (hsub L₁.1 hdiff.1) (hsub L₂.1 hdiff.2)
    rw [slash_partialEis_zero (by omega) hU_fin hUk hγ.1
      (fun ε hε q hq ↦ inCosetPair_unit_smul_of hUr.1 hUr.2 ε hε q hq)
      (fun ε hε q hq ↦ inCosetPair_unit_smul_of hUr'.1 hUr'.2 ε hε q hq) hcos_eq z,
      detNormFactor_eq_one_of_mem_gamma hγ m, one_mul]
  exact koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀
    (gamma_le_gammaPrincipal_one P 𝔫 c₀) (finiteIndex_gamma_in_one P 𝔫 c₀) hhol hinv

end GammaPartialEis

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
