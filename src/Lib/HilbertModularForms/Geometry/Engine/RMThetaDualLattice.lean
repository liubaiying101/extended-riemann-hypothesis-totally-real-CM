module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspUnipotentLattice
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Trace-Dual `ℤ`-Lattices and Theta Exponent Membership

Defines:
- `traceDualLat L`: the `ℚ`-trace dual `ℤ`-lattice of `L : Submodule ℤ F`.
- `rmThetaBaseIdeal`, `rmThetaUnipLat`, `rmThetaDualLat`: the sharp quadratic theta unipotent
  stabilizer and its trace-dual `ℤ`-lattice `M_θ = N_θ^∨`.
- Sandwich inclusions relating `rmThetaUnipLat` / `rmThetaDualLat` to `rmThetaCongLattice` /
  `rmThetaCongDualLat` and `2 * M_odd * P⁻¹ * 𝔡⁻¹`, stability under squared integer units
  `(v : (𝓞 F)ˣ) ^ 2`, and `rmLevelQuadExp_mem_rmThetaDualLat`.
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TraceDualLat

variable {F : Type} [Field F] [NumberField F]

/-- Trace-dual `ℤ`-lattice `L^∨ = {ν ∈ F | ∀ b ∈ L, Tr_{F/ℚ}(b * ν) ∈ ℤ}`. -/
def traceDualLat (L : Submodule ℤ F) : Submodule ℤ F where
  carrier := {ν : F | ∀ b ∈ L, ∃ k : ℤ, Algebra.trace ℚ F (b * ν) = (k : ℚ)}
  zero_mem' := fun _ _ ↦ ⟨0, by simp⟩
  add_mem' {x y} hx hy b hb := by
    obtain ⟨kx, hkx⟩ := hx b hb
    obtain ⟨ky, hky⟩ := hy b hb
    refine ⟨kx + ky, ?_⟩
    rw [mul_add, map_add, hkx, hky, Int.cast_add]
  smul_mem' c {x} hx b hb := by
    obtain ⟨kx, hkx⟩ := hx b hb
    refine ⟨c * kx, ?_⟩
    rw [zsmul_eq_mul, show b * ((c : F) * x) = (c : ℤ) • (b * x) by rw [zsmul_eq_mul]; ring,
      map_zsmul, zsmul_eq_mul, hkx, Int.cast_mul]

@[simp]
theorem mem_traceDualLat_iff {L : Submodule ℤ F} {ν : F} :
    ν ∈ traceDualLat L ↔ ∀ b ∈ L, ∃ k : ℤ, Algebra.trace ℚ F (b * ν) = (k : ℚ) :=
  Iff.rfl

theorem traceDualLat_antitone {L₁ L₂ : Submodule ℤ F} (h : L₁ ≤ L₂) :
    traceDualLat L₂ ≤ traceDualLat L₁ := fun _ hν b hb ↦ hν b (h hb)

theorem mem_traceDualLat_fracIdeal_iff {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {ν : F} :
    ν ∈ traceDualLat ((I : Submodule (𝓞 F) F).restrictScalars ℤ) ↔
      ν ∈ FractionalIdeal.dual ℤ ℚ I := by
  rw [mem_traceDualLat_iff, FractionalIdeal.mem_dual hI]
  constructor
  · intro h b hb
    obtain ⟨k, hk⟩ := h b hb
    refine ⟨k, ?_⟩
    simpa [Algebra.traceForm_apply, mul_comm] using hk.symm
  · intro h b hb
    obtain ⟨k, hk⟩ := h b hb
    refine ⟨k, ?_⟩
    simpa [Algebra.traceForm_apply, mul_comm] using hk.symm

/-- Base fractional ideal `r^2 * n * polDegree P e * P⁻¹ * 𝔡⁻¹` before imposing the
mod-2 quadratic trace condition on `Tr(b * n * e * x^2)`. -/
def rmThetaBaseIdeal (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) :
    FractionalIdeal (𝓞 F)⁰ F :=
  (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r * r * n * polDegree P e : ℕ) : F)) *
    ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)

theorem rmThetaBaseIdeal_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    rmThetaBaseIdeal P e n r ≠ 0 := by
  have hM : ((r * r * n * polDegree P e : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hr hr) hn) hd)
  exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hM)
    (mul_ne_zero (inv_ne_zero (Units.ne_zero P))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero))

/-- Sharp quadratic theta unipotent stabilizer `ℤ`-lattice at `∞`:
`{b ∈ M_odd * P⁻¹ * 𝔡⁻¹ | ∀ x ∈ 𝓞_F, Tr_{F/ℚ}(b * n * e * x^2) ∈ 2 ℤ}`. -/
def rmThetaUnipLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) : Submodule ℤ F where
  carrier := {b : F | b ∈ rmThetaBaseIdeal P e n r ∧
    ∀ x : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F (b * (n : F) * e * (x : F) ^ 2) = (2 * k : ℚ)}
  zero_mem' := ⟨(rmThetaBaseIdeal P e n r).zero_mem, fun _ ↦ ⟨0, by simp⟩⟩
  add_mem' {b₁ b₂} hb₁ hb₂ := ⟨Submodule.add_mem _ hb₁.1 hb₂.1, fun x ↦ by
    obtain ⟨k₁, hk₁⟩ := hb₁.2 x
    obtain ⟨k₂, hk₂⟩ := hb₂.2 x
    refine ⟨k₁ + k₂, ?_⟩
    rw [show (b₁ + b₂) * (n : F) * e * (x : F) ^ 2 =
      b₁ * (n : F) * e * (x : F) ^ 2 + b₂ * (n : F) * e * (x : F) ^ 2 by ring,
      map_add, hk₁, hk₂]; push_cast; ring⟩
  smul_mem' c {b} hb := ⟨by
      change (c : ℤ) • b ∈ (rmThetaBaseIdeal P e n r : Submodule (𝓞 F) F).restrictScalars ℤ
      exact Submodule.smul_mem _ c hb.1,
    fun x ↦ by
      obtain ⟨k, hk⟩ := hb.2 x
      refine ⟨c * k, ?_⟩
      rw [zsmul_eq_mul, show (c : F) * b * (n : F) * e * (x : F) ^ 2 =
        c • (b * (n : F) * e * (x : F) ^ 2) by rw [zsmul_eq_mul]; ring,
        map_zsmul, zsmul_eq_mul, hk]; push_cast; ring⟩

/-- True dual `ℤ`-lattice `M_θ := (rmThetaUnipLat P e n r)^∨` for the augmented theta cusp. -/
def rmThetaDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) : Submodule ℤ F :=
  traceDualLat (rmThetaUnipLat P e n r)

theorem rmThetaTwoBase_le_rmThetaUnipLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (heP : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (n r : ℕ) :
    (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) ≤
      rmThetaUnipLat P e n r := by
  intro b hb
  change b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r :
    FractionalIdeal (𝓞 F)⁰ F) at hb
  let b₀ : F := (2 : F)⁻¹ * b
  have hb₀ : b₀ ∈ rmThetaBaseIdeal P e n r := by
    have h2inv : (2 : F)⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
      exact ⟨1, by simp⟩
    have hmul := FractionalIdeal.mul_mem_mul h2inv hb
    rwa [← mul_assoc, FractionalIdeal.spanSingleton_inv,
      ← FractionalIdeal.spanSingleton_inv,
      inv_mul_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero),
      one_mul] at hmul
  have hb_eq : b = 2 * b₀ := by dsimp [b₀]; field_simp
  have hb_base : b ∈ rmThetaBaseIdeal P e n r := by
    rw [hb_eq, show (2 : F) * b₀ = (2 : 𝓞 F) • b₀ by rw [Algebra.smul_def, map_ofNat]]
    exact Submodule.smul_mem _ _ hb₀
  refine ⟨hb_base, fun x ↦ ?_⟩
  have hMle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r * r * n * polDegree P e : ℕ) : F) ≤ 1 := by
    intro y hy
    rw [FractionalIdeal.mem_spanSingleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨c * (r * r * n * polDegree P e : ℕ), by rw [Algebra.smul_def]; push_cast; ring⟩
  have hbase_le : rmThetaBaseIdeal P e n r ≤
      (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    calc rmThetaBaseIdeal P e n r
        ≤ 1 * ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) :=
          mul_le_mul_left hMle _
      _ = _ := one_mul _
  have hb₀_in : b₀ ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 :=
    hbase_le hb₀
  have hmul_dual : (b₀ * e) * (((n : 𝓞 F) * x ^ 2 : 𝓞 F) : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hprod : b₀ * e ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.dual ℤ ℚ 1 := by
      have hPP : ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) *
          (P : FractionalIdeal (𝓞 F)⁰ F) =
          1 * FractionalIdeal.dual ℤ ℚ 1 := by
        rw [mul_right_comm, inv_mul_cancel₀ (Units.ne_zero P)]
      rw [← hPP]
      exact FractionalIdeal.mul_mem_mul hb₀_in heP
    rw [one_mul] at hprod
    rw [mul_comm (b₀ * e), ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hprod
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hmul_dual 1 (by simp)
  refine ⟨k, ?_⟩
  have htr : b * (n : F) * e * (x : F) ^ 2 =
      (2 : ℤ) • (1 * ((b₀ * e) * (((n : 𝓞 F) * x ^ 2 : 𝓞 F) : F))) := by
    rw [hb_eq, zsmul_eq_mul]; push_cast; ring
  rw [htr, map_zsmul, zsmul_eq_mul]
  have hk' : Algebra.trace ℚ F (1 * ((b₀ * e) * (((n : 𝓞 F) * x ^ 2 : 𝓞 F) : F))) =
      (k : ℚ) := by
    simpa [Algebra.traceForm_apply, mul_comm] using hk.symm
  rw [hk']; push_cast; ring

theorem rmThetaCongLattice_le_rmThetaUnipLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (heP : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (n r : ℕ) :
    ((rmThetaCongLattice P e n r : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ ≤
      rmThetaUnipLat P e n r := by
  intro b hb
  apply rmThetaTwoBase_le_rmThetaUnipLat P heP n r
  change b ∈ rmThetaCongLattice P e n r at hb
  change b ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r
  have h8 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r * r * n * polDegree P e : ℕ) : F)) := by
    rw [← map_mul, ← map_mul]
    congr 1; push_cast; ring
  have h4le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (4 : F) ≤ 1 := by
    intro y hy; rw [FractionalIdeal.mem_spanSingleton] at hy; rcases hy with ⟨c, rfl⟩
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨c * 4, by rw [Algebra.smul_def, map_mul, map_ofNat]⟩
  dsimp [rmThetaCongLattice] at hb
  rw [h8, mul_assoc] at hb
  have hsub := mul_le_mul_left h4le
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r)
  rw [one_mul] at hsub
  exact hsub (by simpa [rmThetaBaseIdeal, mul_assoc] using hb)

theorem rmThetaUnipLat_le_rmThetaBaseIdeal (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n r : ℕ) :
    rmThetaUnipLat P e n r ≤
      ((rmThetaBaseIdeal P e n r : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ :=
  fun _ hb ↦ hb.1

theorem rmThetaDualLat_le_rmThetaCongDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (heP : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    rmThetaDualLat P e n r ≤
      ((rmThetaCongDualLat P hn hr hd : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ := by
  intro ν hν
  change ν ∈ (rmThetaCongDualLat P hn hr hd : FractionalIdeal (𝓞 F)⁰ F)
  rw [← dual_rmThetaCongLattice P hn hr hd,
    ← mem_traceDualLat_fracIdeal_iff (rmThetaCongLattice_ne_zero P hn hr hd)]
  exact traceDualLat_antitone (rmThetaCongLattice_le_rmThetaUnipLat P heP n r) hν

theorem rmThetaBaseDual_le_rmThetaDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    ((FractionalIdeal.dual ℤ ℚ (rmThetaBaseIdeal P e n r) : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ ≤
      rmThetaDualLat P e n r := by
  intro ν hν
  change ν ∈ FractionalIdeal.dual ℤ ℚ (rmThetaBaseIdeal P e n r) at hν
  rw [← mem_traceDualLat_fracIdeal_iff (rmThetaBaseIdeal_ne_zero P hn hr hd)] at hν
  exact traceDualLat_antitone (rmThetaUnipLat_le_rmThetaBaseIdeal P e n r) hν

theorem rmThetaDualLat_le_rmThetaTwoBaseDual (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (heP : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    rmThetaDualLat P e n r ≤
      ((FractionalIdeal.dual ℤ ℚ
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r) :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  have h2ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero)
      (rmThetaBaseIdeal_ne_zero P hn hr hd)
  intro ν hν
  change ν ∈ FractionalIdeal.dual ℤ ℚ
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r)
  rw [← mem_traceDualLat_fracIdeal_iff h2ne]
  exact traceDualLat_antitone (rmThetaTwoBase_le_rmThetaUnipLat P heP n r) hν

theorem sq_unit_mul_mem_rmThetaUnipLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (v : (𝓞 F)ˣ) {b : F} (hb : b ∈ rmThetaUnipLat P e n r) :
    ((v ^ 2 : (𝓞 F)ˣ) : F) * b ∈ rmThetaUnipLat P e n r := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show ((v ^ 2 : (𝓞 F)ˣ) : F) * b = (v ^ 2 : (𝓞 F)ˣ).1 • b from
      (Algebra.smul_def _ _).symm]
    exact Submodule.smul_mem _ _ hb.1
  · obtain ⟨k, hk⟩ := hb.2 (v * x)
    refine ⟨k, ?_⟩
    rw [show (((v ^ 2 : (𝓞 F)ˣ) : F) * b) * (n : F) * e * (x : F) ^ 2 =
      b * (n : F) * e * ((v * x : 𝓞 F) : F) ^ 2 by push_cast; ring]
    exact hk

theorem sq_unit_mul_mem_rmThetaDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (v : (𝓞 F)ˣ) {ν : F} (hν : ν ∈ rmThetaDualLat P e n r) :
    ((v ^ 2 : (𝓞 F)ˣ) : F) * ν ∈ rmThetaDualLat P e n r := by
  intro b hb
  have hvb : b * ((v ^ 2 : (𝓞 F)ˣ) : F) = ((v ^ 2 : (𝓞 F)ˣ) : F) * b := mul_comm _ _
  rw [← mul_assoc, hvb]
  exact hν _ (sq_unit_mul_mem_rmThetaUnipLat P e n r v hb)

theorem mul_polDegree_mem_spanSingleton_e (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    {w : F} (hw : w ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ z : 𝓞 F, ((polDegree P e : ℕ) : F) * w = (z : F) * e := by
  have hd_mem : ((polDegree P e : ℕ) : 𝓞 F) ∈ polIndexIdeal P e := by
    simpa [polDegree] using Ideal.absNorm_mem (polIndexIdeal P e)
  have hd_frac : ((polDegree P e : ℕ) : F) ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    dsimp [polIndexIdeal] at hd_mem
    exact Submodule.mem_comap.mp hd_mem
  have hmul : ((polDegree P e : ℕ) : F) * w ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ e := by
    have hPinv : (FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
        (P : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ e := by
      rw [mul_assoc, inv_mul_cancel₀ (Units.ne_zero P), mul_one]
    rw [← hPinv]
    exact FractionalIdeal.mul_mem_mul hd_frac hw
  rw [FractionalIdeal.mem_spanSingleton] at hmul
  obtain ⟨z, hz⟩ := hmul
  exact ⟨z, by simpa [Algebra.smul_def] using hz.symm⟩

end TraceDualLat

end Lib.HilbertModularForms.Geometry.Engine
