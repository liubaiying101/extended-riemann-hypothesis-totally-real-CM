module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordParity
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Lemma

/-!
# Half-Lattice 2-Torsion Shifts and Symmetric Theta Coordinates

Defines the finite 2-torsion index group `RMTwoTorsionIndex P` of cardinality `2 ^ (2 * [F : ℚ])`,
lifts `δ : RMTwoTorsionIndex P` to half-lattice vectors `rmTwoTorsionLift P τ δ ∈ (1/2) rmLattice`,
and introduces the shifted symmetric theta coordinates `rmShiftedThetaCoord` together with their
Appell–Humbert multiplier `rmShiftedMultiplier`, parity, and nonvanishing properties.
-/

@[expose] public section

noncomputable section

open Complex NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Half-lattice `ℤ`-submodule `2⁻¹ · 𝓞_F` inside `F`. -/
def rmHalfIdeal0 (F : Type) [Field F] [NumberField F] : Submodule ℤ F :=
  ((((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).restrictScalars ℤ)

/-- Half-lattice `ℤ`-submodule `2⁻¹ · P` inside `F`. -/
def rmHalfIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ F :=
  ((((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) :
    FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)

/-- Finite 2-torsion index group `(2⁻¹ 𝓞_F / 𝓞_F) × (2⁻¹ P / P)` of cardinality `2 ^ (2 * g)`. -/
abbrev RMTwoTorsionIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Type :=
  (rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) ×
    (rmHalfIdeal1 P ⧸ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P))

omit [NumberField.IsTotallyReal F] in
private theorem relIndex_fractionalIdeal {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ I) :
    ((J : Submodule (𝓞 F) F).toAddSubgroup.relIndex (I : Submodule (𝓞 F) F).toAddSubgroup : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let e (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := (integralBasis F).indexEquiv (basisOfFractionalIdeal F L)
  let b (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := (basisOfFractionalIdeal F L).reindex (e L).symm
  have closure_eq (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      (L : Submodule (𝓞 F) F).toAddSubgroup = AddSubgroup.closure (Set.range (b L)) := by
    ext x; simp [b, ← Submodule.span_int_eq_addSubgroupClosure, mem_span_basisOfFractionalIdeal]
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hJI (b J) (b I) (closure_eq J) (closure_eq I),
    ← det_basisOfFractionalIdeal_eq_absNorm F I (e I),
    ← det_basisOfFractionalIdeal_eq_absNorm F J (e J), ← (integralBasis F).det_mul_det (b I) (b J),
    abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr ((integralBasis F).isUnit_det _).ne_zero)]

omit [NumberField.IsTotallyReal F] in
private theorem card_halfIdeal_quot {J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≠ 0)
    (S L : Submodule ℤ F)
    (hS : S.toAddSubgroup = ((((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * J :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ).toAddSubgroup)
    (hL : L.toAddSubgroup = ((J : Submodule (𝓞 F) F).restrictScalars ℤ).toAddSubgroup) :
    Nat.card (S ⧸ L.submoduleOf S) = 2 ^ Module.finrank ℚ F := by
  let u : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero)
  let Jᵤ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 J hJ
  let Iᵤ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := u⁻¹ * Jᵤ
  have hJI : (Jᵤ : FractionalIdeal (𝓞 F)⁰ F) ≤ Iᵤ := by
    simp only [Iᵤ, Jᵤ, u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    calc J = 1 * J := (one_mul _).symm
      _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * J := by
          rw [inv_mul_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero)]
      _ ≤ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) * J := by
          gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr
            ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2, rfl⟩)
      _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * J := by rw [mul_one]
  have hI_eq : (Iᵤ : Submodule (𝓞 F) F).toAddSubgroup = S.toAddSubgroup := by
    rw [hS]; ext x; simp [Iᵤ, Jᵤ, u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hJ_eq : (Jᵤ : Submodule (𝓞 F) F).toAddSubgroup = L.toAddSubgroup := hL.symm
  have hcard : Nat.card (S ⧸ L.submoduleOf S) =
      (Jᵤ : Submodule (𝓞 F) F).toAddSubgroup.relIndex (Iᵤ : Submodule (𝓞 F) F).toAddSubgroup := by
    rw [hI_eq, hJ_eq]; rfl
  have hq : (Nat.card (S ⧸ L.submoduleOf S) : ℚ) = ((2 ^ Module.finrank ℚ F : ℕ) : ℚ) := by
    rw [hcard, relIndex_fractionalIdeal hJI]
    have hJ0 : FractionalIdeal.absNorm (Jᵤ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr Jᵤ.ne_zero
    have h2_norm : |Algebra.norm ℚ (2 : F)| = (2 : ℚ) ^ Module.finrank ℚ F := by
      rw [← map_ofNat (algebraMap ℚ F) 2, Algebra.norm_algebraMap, abs_of_nonneg (pow_nonneg (by norm_num) _)]
    simp only [Iᵤ, u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀,
      FractionalIdeal.absNorm_span_singleton, h2_norm, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hJ0]
  exact Nat.cast_injective hq

theorem finite_rmTwoTorsionIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Finite (RMTwoTorsionIndex P) := by
  have _ := ‹NumberField.IsTotallyReal F›
  refine Nat.finite_of_card_ne_zero ?_
  rw [Nat.card_prod, card_halfIdeal_quot one_ne_zero (rmHalfIdeal0 F) rmLatIdeal0 rfl rfl,
    card_halfIdeal_quot (TauCeti.HilbertModular.polarizationCoordinateIdeal P).ne_zero
      (rmHalfIdeal1 P) (rmLatIdeal1 P) rfl rfl]
  positivity

theorem card_rmTwoTorsionIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Nat.card (RMTwoTorsionIndex P) = 2 ^ (2 * Module.finrank ℚ F) := by
  have _ := ‹NumberField.IsTotallyReal F›
  rw [Nat.card_prod, card_halfIdeal_quot one_ne_zero (rmHalfIdeal0 F) rmLatIdeal0 rfl rfl,
    card_halfIdeal_quot (TauCeti.HilbertModular.polarizationCoordinateIdeal P).ne_zero
      (rmHalfIdeal1 P) (rmLatIdeal1 P) rfl rfl, ← pow_add, two_mul]

/-- Chosen representative in `RMComplexSpace F` of `δ : RMTwoTorsionIndex P` at `τ`, with `0 ↦ 0`. -/
def rmTwoTorsionLift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) : RMComplexSpace F :=
  letI := Classical.decEq (RMTwoTorsionIndex P)
  if δ = 0 then 0 else rmPeriodMap τ ![(Quotient.out δ.1 : rmHalfIdeal0 F).1,
    (Quotient.out δ.2 : rmHalfIdeal1 P).1]

theorem rmTwoTorsionLift_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F) :
    rmTwoTorsionLift P τ 0 = 0 := by simp [rmTwoTorsionLift]

theorem two_smul_rmTwoTorsionLift_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) : (2 : ℕ) • rmTwoTorsionLift P τ δ ∈ rmLattice P τ := by
  classical
  dsimp only [rmTwoTorsionLift]; split_ifs
  · rw [smul_zero]; exact zero_mem _
  · rw [← map_nsmul]
    have hmul {M : FractionalIdeal (𝓞 F)⁰ F} {x : F}
        (hx : x ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * M :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) : (2 : ℕ) • x ∈ M := by
      rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rwa [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨hmul (Quotient.out δ.1 : rmHalfIdeal0 F).2,
      TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ hmul (Quotient.out δ.2 : rmHalfIdeal1 P).2⟩, rfl⟩

private lemma rmTwoTorsionLift_sub_periodMap_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) :
    rmTwoTorsionLift P τ δ - rmPeriodMap τ ![(Quotient.out δ.1 : rmHalfIdeal0 F).1,
      (Quotient.out δ.2 : rmHalfIdeal1 P).1] ∈ rmLattice P τ := by
  classical
  dsimp only [rmTwoTorsionLift]; split_ifs with h
  · rw [zero_sub, neg_mem_iff]
    exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
      ⟨(Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F))).mp
        ((Quotient.out_eq δ.1).trans (congrArg Prod.fst h)),
      TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸
        (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P))).mp
          ((Quotient.out_eq δ.2).trans (congrArg Prod.snd h))⟩, rfl⟩
  · rw [sub_self]; exact zero_mem _

private lemma rmPeriodMap_sub_rmTwoTorsionLift_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (τ : HilbertHalfSpace F) {x : Fin 2 → F} (hx0 : x 0 ∈ rmHalfIdeal0 F) (hx1 : x 1 ∈ rmHalfIdeal1 P) :
    rmPeriodMap τ x - rmTwoTorsionLift P τ (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩) ∈
      rmLattice P τ := by
  let δ : RMTwoTorsionIndex P := (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
  have hpm : rmPeriodMap τ x - rmPeriodMap τ ![(Quotient.out δ.1 : rmHalfIdeal0 F).1,
      (Quotient.out δ.2 : rmHalfIdeal1 P).1] ∈ rmLattice P τ := by
    rw [← map_sub]
    exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
      ⟨(Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F))).mp (Quotient.out_eq δ.1).symm,
      TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸
        (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P))).mp (Quotient.out_eq δ.2).symm⟩, rfl⟩
  simpa using sub_mem hpm (rmTwoTorsionLift_sub_periodMap_mem P τ δ)

theorem rmTwoTorsionLift_add_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F)
    (δ₁ δ₂ : RMTwoTorsionIndex P) :
    rmTwoTorsionLift P τ δ₁ + rmTwoTorsionLift P τ δ₂ - rmTwoTorsionLift P τ (δ₁ + δ₂) ∈
      rmLattice P τ := by
  let x₁ : Fin 2 → F := ![(Quotient.out δ₁.1 : rmHalfIdeal0 F).1, (Quotient.out δ₁.2 : rmHalfIdeal1 P).1]
  let x₂ : Fin 2 → F := ![(Quotient.out δ₂.1 : rmHalfIdeal0 F).1, (Quotient.out δ₂.2 : rmHalfIdeal1 P).1]
  have hx0 : (x₁ + x₂) 0 ∈ rmHalfIdeal0 F := add_mem (Quotient.out δ₁.1).2 (Quotient.out δ₂.1).2
  have hx1 : (x₁ + x₂) 1 ∈ rmHalfIdeal1 P := add_mem (Quotient.out δ₁.2).2 (Quotient.out δ₂.2).2
  have hmk : (Submodule.Quotient.mk ⟨(x₁ + x₂) 0, hx0⟩, Submodule.Quotient.mk ⟨(x₁ + x₂) 1, hx1⟩) = δ₁ + δ₂ := by
    ext
    · change Submodule.Quotient.mk (Quotient.out δ₁.1 + Quotient.out δ₂.1) = δ₁.1 + δ₂.1
      rw [Submodule.Quotient.mk_add]; exact congrArg₂ (· + ·) (Quotient.out_eq δ₁.1) (Quotient.out_eq δ₂.1)
    · change Submodule.Quotient.mk (Quotient.out δ₁.2 + Quotient.out δ₂.2) = δ₁.2 + δ₂.2
      rw [Submodule.Quotient.mk_add]; exact congrArg₂ (· + ·) (Quotient.out_eq δ₁.2) (Quotient.out_eq δ₂.2)
  have hp := hmk ▸ rmPeriodMap_sub_rmTwoTorsionLift_mem P τ hx0 hx1
  rw [map_add] at hp
  rw [show rmTwoTorsionLift P τ δ₁ + rmTwoTorsionLift P τ δ₂ - rmTwoTorsionLift P τ (δ₁ + δ₂) =
      (rmTwoTorsionLift P τ δ₁ - rmPeriodMap τ x₁) + (rmTwoTorsionLift P τ δ₂ - rmPeriodMap τ x₂) +
        (rmPeriodMap τ x₁ + rmPeriodMap τ x₂ - rmTwoTorsionLift P τ (δ₁ + δ₂)) by abel]
  exact add_mem (add_mem (rmTwoTorsionLift_sub_periodMap_mem P τ δ₁) (rmTwoTorsionLift_sub_periodMap_mem P τ δ₂)) hp

theorem rmTwoTorsionLift_sub_mem_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F)
    (δ₁ δ₂ : RMTwoTorsionIndex P) :
    rmTwoTorsionLift P τ δ₁ - rmTwoTorsionLift P τ δ₂ ∈ rmLattice P τ ↔ δ₁ = δ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by rw [sub_self]; exact zero_mem _⟩
  let x₁ : Fin 2 → F := ![(Quotient.out δ₁.1 : rmHalfIdeal0 F).1, (Quotient.out δ₁.2 : rmHalfIdeal1 P).1]
  let x₂ : Fin 2 → F := ![(Quotient.out δ₂.1 : rmHalfIdeal0 F).1, (Quotient.out δ₂.2 : rmHalfIdeal1 P).1]
  have hpm : rmPeriodMap τ (x₁ - x₂) ∈ rmLattice P τ := by
    rw [map_sub]
    have h2 := add_mem (sub_mem h (rmTwoTorsionLift_sub_periodMap_mem P τ δ₁)) (rmTwoTorsionLift_sub_periodMap_mem P τ δ₂)
    rwa [show rmTwoTorsionLift P τ δ₁ - rmTwoTorsionLift P τ δ₂ - (rmTwoTorsionLift P τ δ₁ - rmPeriodMap τ x₁) +
        (rmTwoTorsionLift P τ δ₂ - rmPeriodMap τ x₂) = rmPeriodMap τ x₁ - rmPeriodMap τ x₂ by abel] at h2
  rcases hpm with ⟨y, hy, hy_eq⟩
  have hpol := TauCeti.HilbertModular.mem_polarizationLattice.mp (rmPeriodMap_injective τ hy_eq.symm ▸ hy)
  ext
  · exact (Quotient.out_eq δ₁.1).symm.trans <|
      ((Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F))).mpr hpol.1).trans (Quotient.out_eq δ₂.1)
  · have h2 : (Quotient.out δ₁.2 - Quotient.out δ₂.2 : rmHalfIdeal1 P) ∈ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P) := by
      change (x₁ - x₂) 1 ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F)
      rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P]; exact hpol.2
    exact (Quotient.out_eq δ₁.2).symm.trans <|
      ((Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P))).mpr h2).trans (Quotient.out_eq δ₂.2)

/-- Shifted multiplier `χ_δ(l) = rmMultiplier e (r² n) τ l · riemannPhase l δ`. -/
def rmShiftedMultiplier (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) (l : RMComplexSpace F) : ℂ :=
  rmMultiplier e (r * r * n) τ l *
    (rmAutomorphyForm e (r * r * n) τ).riemannPhase l (rmTwoTorsionLift P τ δ)

/-- Shifted level-`r² n` theta coordinate `f_s(z) = exp(-B(δ, z)) · θ_s(z + δ)`. -/
def rmShiftedThetaCoord (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P)
    (s : RMLevelIndex P e (r * r * n)) (z : RMComplexSpace F) : ℂ :=
  Complex.exp (-rmAutomorphyForm e (r * r * n) τ (rmTwoTorsionLift P τ δ) z) *
    rmLevelThetaCoord P e n r τ s (z + rmTwoTorsionLift P τ δ)

theorem rmShiftedThetaCoord_zero_shift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (z : RMComplexSpace F) :
    rmShiftedThetaCoord P e n r τ 0 s z = rmLevelThetaCoord P e n r τ s z := by
  simp [rmShiftedThetaCoord, rmTwoTorsionLift_zero]

theorem rmShiftedIsAppellHumbert (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) :
    IsAppellHumbert (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmShiftedMultiplier P e n r τ δ) :=
  let _ := hn; let _ := hr
  (rmIsAppellHumbert P he.1 (r * r * n) τ).mul_riemannPhase (rmTwoTorsionLift P τ δ)

theorem rmShiftedThetaCoord_mem_thetaSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) (s : RMLevelIndex P e (r * r * n)) :
    rmShiftedThetaCoord P e n r τ δ s ∈
      (rmAutomorphyForm e (r * r * n) τ).thetaSpace (L := rmLattice P τ)
        (rmShiftedMultiplier P e n r τ δ) := by
  let B := rmAutomorphyForm e (r * r * n) τ; let a := rmTwoTorsionLift P τ δ
  have hmem := (rmIsAppellHumbert P he.1 (r * r * n) τ).thetaShift_mem
    (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s) a
  rw [show rmShiftedThetaCoord P e n r τ δ s = Complex.exp (B a a / 2) • B.thetaShift a (rmLevelThetaCoord P e n r τ s) from by
    ext z; simp only [rmShiftedThetaCoord, Pi.smul_apply, smul_eq_mul, thetaShift_apply_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring]
  exact Submodule.smul_mem _ _ hmem

theorem exists_rmShiftedThetaCoord_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) (z : RMComplexSpace F) :
    ∃ s : RMLevelIndex P e (r * r * n), rmShiftedThetaCoord P e n r τ δ s z ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1 (z + rmTwoTorsionLift P τ δ)
  exact ⟨s, mul_ne_zero (Complex.exp_ne_zero _) hs⟩

private lemma rmLevelThetaCoord_neg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) (w : RMComplexSpace F) :
    rmLevelThetaCoord P e n r τ (-s) (-w) = rmLevelThetaCoord P e n r τ s w := by
  let N := r * r * n; have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let B := rmAutomorphyForm e N τ; let χ := rmMultiplier e N τ; let M := Nat.card (RMLevelIndex P e N)
  let u := rmLevelLift P e N τ s; let u' := rmLevelLift P e N τ (-s); let l := u' + u
  have hl : l ∈ rmLattice P τ := rmLevelLift_neg_add_mem P e N τ s
  have hu : u ∈ rmDualLattice P e N τ := rmLevelLift_mem_rmDualLattice P he hN0 τ s
  have hM_odd : Odd M := by
    change Odd (Nat.card (RMLevelIndex P e N)); rw [card_rmLevelIndex P he hN0]
    exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hMF : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hmult_neg (v : RMComplexSpace F) : χ (-v) = χ v := by
    simp only [χ, rmMultiplier]; congr 2; refine Finset.sum_congr rfl fun v' _ ↦ ?_
    have hx : rmCoordX τ v' (-v) = -rmCoordX τ v' v := by simp [rmCoordX, neg_div]
    have hy : rmCoordY τ v' (-v) = -rmCoordY τ v' v := by simp [rmCoordY, hx]; ring
    rw [hx, hy]; ring_nf
  have hres_add : rmRescaledMult P e n r τ (-u + l) = rmRescaledMult P e n r τ u * χ l *
      Complex.exp (Real.pi * Complex.I * (M : ℂ) * (B.riemannForm (-u) l : ℂ)) := by
    have ⟨x, hx, hx_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ (neg_mem hu)
    have ⟨y, hy, hy_eq⟩ := hl; let x' : Fin 2 → F := (M : F)⁻¹ • x
    have hux' : rmPeriodMap τ x' = -u := (smul_right_inj (M := RMComplexSpace F) hMR).mp <| by
      rw [Nat.cast_smul_eq_nsmul ℝ M (-u), ← hx_eq, Nat.cast_smul_eq_nsmul ℝ M, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul F M, smul_smul, mul_inv_cancel₀ hMF, one_smul]
    obtain ⟨k, hk⟩ := TauCeti.HilbertModular.exists_traceWedgeForm_eq_intCast he.1
      (TauCeti.HilbertModular.mem_polarizationLattice (x := ![x 0, 0]).mpr
        ⟨(TauCeti.HilbertModular.mem_polarizationLattice.mp hx).1, Submodule.zero_mem _⟩)
      (TauCeti.HilbertModular.mem_polarizationLattice (x := ![0, y 1]).mpr
        ⟨Submodule.zero_mem _, (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).2⟩)
    have htr : (M : ℂ) * ∑ v : InfinitePlace F, (realEmb v (e * x' 0 * y 1) : ℂ) = k := by
      have htr0 : Algebra.trace ℚ F (e * (x 0 * y 1)) = k := by simpa [TauCeti.traceWedgeForm_apply] using hk
      have hx'0 : ∀ v, (M : ℝ) * realEmb v (x' 0) = realEmb v (x 0) := fun v ↦ by simp [x', mul_inv_cancel_left₀ hMR]
      have hsumR : (M : ℝ) * ∑ v : InfinitePlace F, realEmb v (e * x' 0 * y 1) = k := by
        rw [Finset.mul_sum]; simp_rw [map_mul, show ∀ v, (M : ℝ) * (realEmb v e * realEmb v (x' 0) * realEmb v (y 1)) =
            realEmb v e * ((M : ℝ) * realEmb v (x' 0)) * realEmb v (y 1) from fun _ ↦ by ring, hx'0]
        simp_rw [← map_mul]; rw [sum_realEmb_eq_trace, mul_assoc, htr0, Rat.cast_intCast]
      exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hsumR
    have hm_pm (z : Fin 2 → F) : ∑ v : InfinitePlace F, ((((r * r * n : ℕ) : ℝ) * realEmb v e *
          rmCoordX τ v (rmPeriodMap τ z) * rmCoordY τ v (rmPeriodMap τ z) : ℝ) : ℂ) =
        (N : ℂ) * ∑ v : InfinitePlace F, (realEmb v (e * z 0 * z 1) : ℂ) := by
      simp_rw [(rmCoord_rmPeriodMap τ z _).1, (rmCoord_rmPeriodMap τ z _).2, map_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [N]; ring
    have hE : (B.riemannForm (-u) l : ℂ) = (N : ℂ) * (∑ v : InfinitePlace F, (realEmb v (e * x' 1 * y 0) : ℂ) -
        ∑ v : InfinitePlace F, (realEmb v (e * x' 0 * y 1) : ℂ)) := by
      rw [← hux', ← hy_eq, rmAutomorphyForm_riemannForm_periodMap]
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ratCast,
        mul_sub, map_sub, map_mul, Complex.ofReal_sub, Finset.sum_sub_distrib, mul_assoc] using
        congrArg (fun a : ℝ ↦ (a : ℂ)) (congrArg ((N : ℝ) * ·) (sum_realEmb_eq_trace (e * (x' 1 * y 0 - x' 0 * y 1))).symm)
    have hM_eq : M = 2 * (M / 2) + 1 := by have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; omega
    have hχl : rmRescaledMult P e n r τ l = χ l := by
      change rmMultiplier e (r * r * n) τ l ^ M = χ l
      rw [hM_eq, pow_add, pow_mul, pow_one, rmMultiplier_sq_eq_one P he.1 N τ l hl, one_pow, one_mul]
    have hres_neg : rmRescaledMult P e n r τ (-u) = rmRescaledMult P e n r τ u := by
      dsimp only [rmRescaledMult]; congr 1; exact hmult_neg u
    rw [← hres_neg, ← hχl]
    simp only [rmRescaledMult, ← hux', ← hy_eq, ← map_add, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    rw [hm_pm (x' + y), hm_pm x', hm_pm y, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hsplit : ∑ v : InfinitePlace F, (realEmb v (e * (x' + y) 0 * (x' + y) 1) : ℂ) =
        ∑ v, (realEmb v (e * x' 0 * x' 1) : ℂ) + ∑ v, (realEmb v (e * y 0 * y 1) : ℂ) +
        ∑ v, (realEmb v (e * x' 1 * y 0) : ℂ) + ∑ v, (realEmb v (e * x' 0 * y 1) : ℂ) := by
      simp only [Pi.add_apply, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hux', hy_eq, hsplit, hE]
    have hexp : (Nat.card (RMLevelIndex P e N) : ℂ) * (Real.pi * Complex.I * ((N : ℂ) * (∑ v, (realEmb v (e * x' 0 * x' 1) : ℂ) +
        ∑ v, (realEmb v (e * y 0 * y 1) : ℂ) + ∑ v, (realEmb v (e * x' 1 * y 0) : ℂ) +
        ∑ v, (realEmb v (e * x' 0 * y 1) : ℂ)))) -
        ((Nat.card (RMLevelIndex P e N) : ℂ) * (Real.pi * Complex.I * ((N : ℂ) * ∑ v, (realEmb v (e * x' 0 * x' 1) : ℂ))) +
         (Nat.card (RMLevelIndex P e N) : ℂ) * (Real.pi * Complex.I * ((N : ℂ) * ∑ v, (realEmb v (e * y 0 * y 1) : ℂ))) +
         Real.pi * Complex.I * (M : ℂ) * ((N : ℂ) * (∑ v, (realEmb v (e * x' 1 * y 0) : ℂ) -
           ∑ v, (realEmb v (e * x' 0 * y 1) : ℂ)))) = ((N : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
      change (M : ℂ) * _ - (_ + _ + _) = _; simp only [Int.cast_mul, Int.cast_natCast]
      linear_combination (2 * Real.pi * Complex.I * (N : ℂ)) * htr
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hθ₀ : rmLagTheta0 P e n r τ ∈ rmThetaSpace P e N τ := rmLagTheta0_mem_rmThetaSpace P he hn hr τ
  have hu'_eq : u' = -u + l := by dsimp [l]; abel
  have hshift_u' : B.thetaShift u' (rmLagTheta0 P e n r τ) =
      (Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (-u) l : ℂ))) * χ l) • B.thetaShift (-u) (rmLagTheta0 P e n r τ) :=
    hu'_eq ▸ (rmIsAppellHumbert P he.1 N τ).thetaShift_add_eq_smul_of_mem hθ₀ (-u) hl
  have hshift_neg : B.thetaShift (-u) (rmLagTheta0 P e n r τ) (-w) = B.thetaShift u (rmLagTheta0 P e n r τ) w := by
    simp only [thetaShift_apply_apply, map_neg, neg_apply, neg_neg]
    rw [show -w + -u = -(w + u) by abel, rmLagTheta0_neg P he hn.pos.ne' r τ (w + u)]
  obtain ⟨k₁, hk₁⟩ := (neg_mem hu) l hl
  have hexp_eq : Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (-u) l : ℂ))) =
      Complex.exp (Real.pi * Complex.I * (M : ℂ) * (B.riemannForm (-u) l : ℂ)) := by
    rw [eq_comm, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hM_eq : (M : ℂ) + 1 = 2 * ((M / 2 : ℕ) : ℂ) + 2 := by
      have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; exact_mod_cast (by omega : M + 1 = 2 * (M / 2) + 2)
    have h1 : Real.pi * Complex.I * (M : ℂ) * (B.riemannForm (-u) l : ℂ) - -(Real.pi * Complex.I * (B.riemannForm (-u) l : ℂ)) =
        (((M / 2 : ℕ) : ℤ) * k₁ + k₁ : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [hk₁]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; linear_combination (Real.pi * Complex.I * (k₁ : ℂ)) * hM_eq
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hne : rmRescaledMult P e n r τ u ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hχl_ne : χ l ≠ 0 := (rmIsAppellHumbert P he.1 N τ).ne_zero hl
  change (rmRescaledMult P e n r τ u')⁻¹ * B.thetaShift u' (rmLagTheta0 P e n r τ) (-w) =
    (rmRescaledMult P e n r τ u)⁻¹ * B.thetaShift u (rmLagTheta0 P e n r τ) w
  rw [hshift_u', Pi.smul_apply, smul_eq_mul, hshift_neg, hu'_eq, hres_add, ← hexp_eq]; field_simp [hne, hχl_ne]

theorem rmShiftedThetaCoord_neg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ (s : RMLevelIndex P e (r * r * n)) (z : RMComplexSpace F),
      rmShiftedThetaCoord P e n r τ δ (-s) (-z) = ε * rmShiftedThetaCoord P e n r τ δ s z := by
  let N := r * r * n; let B := rmAutomorphyForm e N τ; let a := rmTwoTorsionLift P τ δ; let l₀ := (2 : ℕ) • a
  have hl₀ : -l₀ ∈ rmLattice P τ := neg_mem (two_smul_rmTwoTorsionLift_mem P τ δ)
  refine ⟨rmMultiplier e N τ (-l₀), rmMultiplier_sq_eq_one P he.1 N τ (-l₀) hl₀, fun s z ↦ ?_⟩
  have hθ := (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s).2 (-l₀) hl₀ (z + a)
  have hsub : z + a + -l₀ = z - a := by dsimp [l₀]; rw [two_smul]; abel
  have hneg : -z + a = -(z - a) := by abel
  have hexp_arg : B a z + (B (-l₀) (z + a) + B (-l₀) (-l₀) / 2) = -B a z := by
    have h1 : B (-l₀) (z + a) = -((2 : ℂ) * (B a z + B a a)) := by
      dsimp [l₀]; rw [map_neg, neg_apply, map_nsmul, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, map_add]
      norm_num
    have h2 : B (-l₀) (-l₀) = (4 : ℂ) * B a a := by
      have hneg_l₀ : B (-l₀) (-l₀) = B l₀ l₀ := by rw [map_neg, map_neg, neg_apply, neg_neg]
      have hmul_a : B (2 • a) = 2 • B a := map_nsmul B 2 a
      rw [hneg_l₀]; dsimp [l₀]
      rw [hmul_a, FunLike.coe_smul, Pi.smul_apply, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [h1, h2]; ring
  calc rmShiftedThetaCoord P e n r τ δ (-s) (-z)
      = Complex.exp (B a z) * rmLevelThetaCoord P e n r τ s (z - a) := by
        change Complex.exp (-B a (-z)) * rmLevelThetaCoord P e n r τ (-s) (-z + a) = _
        rw [map_neg, neg_neg, hneg, rmLevelThetaCoord_neg P he hn hr τ s (z - a)]
    _ = rmMultiplier e N τ (-l₀) * ((Complex.exp (B a z) *
          Complex.exp (B (-l₀) (z + a) + B (-l₀) (-l₀) / 2)) * rmLevelThetaCoord P e n r τ s (z + a)) := by
        rw [← hsub, hθ]; ring
    _ = rmMultiplier e N τ (-l₀) * rmShiftedThetaCoord P e n r τ δ s z := by
        rw [← Complex.exp_add, hexp_arg]; rfl

end Lib.HilbertModularForms.Geometry.Engine
