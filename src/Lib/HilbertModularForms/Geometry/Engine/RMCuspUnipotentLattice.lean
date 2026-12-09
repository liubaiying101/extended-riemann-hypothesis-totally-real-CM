module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Exact Unipotent Stabilizers for Theta Congruence Subgroups

Defines:
- `unipotentStabGroup Γ α`: conjugated unipotent stabilizer
  `{b ∈ F | α * [[1, b], [0, 1]] * α⁻¹ ∈ Γ}` at an arbitrary cusp `α ∈ GL₂(F)`.
- `rmThetaCongLattice` & `rmThetaCongDualLat`: the exact unipotent stabilizer fractional ideal
  at `∞` for `rmThetaCongSubgroup P e n r` (`8 * r^2 * n * polDegree P e * P⁻¹ * 𝔡⁻¹`) and
  its exact dual fractional ideal `(8 * r^2 * n * polDegree P e)⁻¹ * P`.
- `exists_sandwich_unipotentStabGroup_rmThetaCongSubgroup`: full-rank fractional-ideal upper and
  lower bounds on `unipotentStabGroup (rmThetaCongSubgroup P e n r) α` at arbitrary cusps `α`.
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Matrix

namespace Lib.HilbertModularForms.Geometry.Engine

section UnipotentStab

variable {F : Type} [Field F] [NumberField F]

/-- Conjugated unipotent stabilizer `{b ∈ F | α * [[1, b], [0, 1]] * α⁻¹ ∈ Γ}` of `Γ` at the
cusp `α • ∞`. -/
def unipotentStabGroup (Γ : Subgroup (GL (Fin 2) F)) (α : GL (Fin 2) F) : AddSubgroup F where
  carrier := {b : F | α * unipotentAdd (Multiplicative.ofAdd b) * α⁻¹ ∈ Γ}
  zero_mem' := by simp [one_mem]
  add_mem' {b₁ b₂} hb₁ hb₂ := by
    have hmul : α * unipotentAdd (Multiplicative.ofAdd (b₁ + b₂)) * α⁻¹ =
        (α * unipotentAdd (Multiplicative.ofAdd b₁) * α⁻¹) *
          (α * unipotentAdd (Multiplicative.ofAdd b₂) * α⁻¹) := by
      rw [ofAdd_add, map_mul]
      group
    change α * unipotentAdd (Multiplicative.ofAdd (b₁ + b₂)) * α⁻¹ ∈ Γ
    rw [hmul]
    exact Γ.mul_mem hb₁ hb₂
  neg_mem' {b} hb := by
    have hinv : α * unipotentAdd (Multiplicative.ofAdd (-b)) * α⁻¹ =
        (α * unipotentAdd (Multiplicative.ofAdd b) * α⁻¹)⁻¹ := by
      rw [ofAdd_neg, map_inv]
      group
    change α * unipotentAdd (Multiplicative.ofAdd (-b)) * α⁻¹ ∈ Γ
    rw [hinv]
    exact Γ.inv_mem hb

omit [NumberField F] in
@[simp]
theorem mem_unipotentStabGroup_iff {Γ : Subgroup (GL (Fin 2) F)} {α : GL (Fin 2) F} {b : F} :
    b ∈ unipotentStabGroup Γ α ↔ α * unipotentAdd (Multiplicative.ofAdd b) * α⁻¹ ∈ Γ :=
  Iff.rfl

omit [NumberField F] in
@[simp]
theorem mem_unipotentStabGroup_one_iff {Γ : Subgroup (GL (Fin 2) F)} {b : F} :
    b ∈ unipotentStabGroup Γ 1 ↔ unipotentAdd (Multiplicative.ofAdd b) ∈ Γ := by
  simp [unipotentStabGroup]

theorem cast_thetaCongLevel_ne_zero {n r d : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hd : d ≠ 0) :
    ((8 * (r * r * n) * d : ℕ) : F) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num)
    (Nat.mul_ne_zero (Nat.mul_ne_zero hr hr) hn)) hd)

/-- Unipotent stabilizer fractional ideal at `∞` for `IsThetaCongruence P e n r`:
`8 * r^2 * n * polDegree P e * P⁻¹ * 𝔡⁻¹`. -/
def rmThetaCongLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) :
    FractionalIdeal (𝓞 F)⁰ F :=
  (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F)) *
    ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)

theorem rmThetaCongLattice_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    rmThetaCongLattice P e n r ≠ 0 :=
  mul_ne_zero
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (cast_thetaCongLevel_ne_zero hn hr hd))
    (mul_ne_zero (inv_ne_zero (Units.ne_zero P))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero))

/-- Exact dual fractional ideal of `rmThetaCongLattice P e n r`:
`(8 * r^2 * n * polDegree P e)⁻¹ * P`. -/
def rmThetaCongDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    ((FractionalIdeal.spanSingleton (𝓞 F)⁰
      ((8 * (r * r * n) * polDegree P e : ℕ) : F))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (mul_ne_zero
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
        (cast_thetaCongLevel_ne_zero hn hr hd)))
      (Units.ne_zero P))

theorem dual_rmThetaCongLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    FractionalIdeal.dual ℤ ℚ (rmThetaCongLattice P e n r) =
      (rmThetaCongDualLat P hn hr hd : FractionalIdeal (𝓞 F)⁰ F) := by
  have hL0 := rmThetaCongLattice_ne_zero P hn hr hd
  have hD0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  change FractionalIdeal.dual ℤ ℚ (rmThetaCongLattice P e n r) =
    (FractionalIdeal.spanSingleton (𝓞 F)⁰
      ((8 * (r * r * n) * polDegree P e : ℕ) : F))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F)
  rw [FractionalIdeal.dual_eq_mul_inv]
  dsimp [rmThetaCongLattice]
  rw [mul_inv, mul_inv, inv_inv]
  rw [show FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F))⁻¹ *
        ((P : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F)) by ring]
  rw [mul_inv_cancel₀ hD0, one_mul]

theorem coe_unipotentStabGroup_rmThetaCongSubgroup_one
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (b : F) :
    b ∈ unipotentStabGroup (rmThetaCongSubgroup P e n r) 1 ↔ b ∈ rmThetaCongLattice P e n r := by
  rw [mem_unipotentStabGroup_one_iff]
  change IsThetaCongruence P e n r (unipotentAdd (Multiplicative.ofAdd b)) ↔ _
  constructor
  · rintro ⟨v, -, -, h01, -⟩
    simpa [unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply, rmThetaCongLattice] using
      h01
  · intro hb
    refine ⟨1, ?_, ⟨0, 0, ?_, ?_⟩, ?_, ?_⟩
    · simp [unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply]
    · simp [unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply]
    · simp [unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply]
    · simpa [unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply, rmThetaCongLattice] using
        hb
    · change (0 : F) ∈ _
      exact FractionalIdeal.zero_mem _

omit [NumberField F] in
private lemma gl_inv_entries (α : GL (Fin 2) F) :
    let d := (α.det : F)⁻¹
    ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      ![![α 1 1 * d, -(α 0 1 * d)], ![-(α 1 0 * d), α 0 0 * d]] := by
  let d := (α.det : F)⁻¹
  let B : Matrix (Fin 2) (Fin 2) F :=
    ![![α 1 1 * d, -(α 0 1 * d)], ![-(α 1 0 * d), α 0 0 * d]]
  have hdet : α 0 0 * α 1 1 - α 0 1 * α 1 0 = (α.det : F) := by
    simp [Matrix.det_fin_two]
  have hd : (α.det : F) * d = 1 := mul_inv_cancel₀ (Units.ne_zero α.det)
  have hAB : (α : Matrix (Fin 2) (Fin 2) F) * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
    · change α 0 0 * (α 1 1 * d) + α 0 1 * -(α 1 0 * d) = 1
      linear_combination (d * hdet) + hd
    · change α 0 0 * -(α 0 1 * d) + α 0 1 * (α 0 0 * d) = 0
      ring
    · change α 1 0 * (α 1 1 * d) + α 1 1 * -(α 1 0 * d) = 0
      ring
    · change α 1 0 * -(α 0 1 * d) + α 1 1 * (α 0 0 * d) = 1
      linear_combination (d * hdet) + hd
  have hmul : ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      ((α : Matrix (Fin 2) (Fin 2) F) * B) = ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
    rw [hAB, Matrix.mul_one]
  have hL : ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      (α : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [← Matrix.mul_assoc, hL, Matrix.one_mul] at hmul
  exact hmul.symm

omit [NumberField F] in
private lemma conj_unipotentAdd_entries (α : GL (Fin 2) F) (x : F) :
    let d := (α.det : F)⁻¹
    let a := α 0 0
    let c := α 1 0
    (α * unipotentAdd (Multiplicative.ofAdd x) * α⁻¹) 0 0 = 1 - a * c * d * x ∧
      (α * unipotentAdd (Multiplicative.ofAdd x) * α⁻¹) 0 1 = a ^ 2 * d * x ∧
      (α * unipotentAdd (Multiplicative.ofAdd x) * α⁻¹) 1 0 = -(c ^ 2 * d * x) ∧
      (α * unipotentAdd (Multiplicative.ofAdd x) * α⁻¹) 1 1 = 1 + a * c * d * x := by
  have hdet : α 0 0 * α 1 1 - α 0 1 * α 1 0 = (α.det : F) := by
    simp [Matrix.det_fin_two]
  have hd : (α.det : F) * (α.det : F)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero α.det)
  have hαinv := gl_inv_entries α
  let U : Matrix (Fin 2) (Fin 2) F :=
    ((unipotentAdd (Multiplicative.ofAdd x) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  let B : Matrix (Fin 2) (Fin 2) F :=
    ![![α 1 1 * (α.det : F)⁻¹, -(α 0 1 * (α.det : F)⁻¹)],
      ![-(α 1 0 * (α.det : F)⁻¹), α 0 0 * (α.det : F)⁻¹]]
  let U₀ : Matrix (Fin 2) (Fin 2) F := ![![1, x], ![0, 1]]
  have hU : U = U₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U₀, unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply]
  have hentry (i j : Fin 2) :
      (α * unipotentAdd (Multiplicative.ofAdd x) * α⁻¹) i j =
        ((α : Matrix (Fin 2) (Fin 2) F) * U * B) i j := by
    change ((α : Matrix (Fin 2) (Fin 2) F) * U *
        ((α⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) i j = _
    rw [hαinv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [hentry, hU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [U₀, B]
    first
    | (change (α 0 0 * 1 + α 0 1 * 0) * (α 1 1 * (α.det : F)⁻¹) +
          (α 0 0 * x + α 0 1 * 1) * -(α 1 0 * (α.det : F)⁻¹) = _;
        linear_combination ((α.det : F)⁻¹ * hdet) + hd)
    | (change (α 0 0 * 1 + α 0 1 * 0) * -(α 0 1 * (α.det : F)⁻¹) +
          (α 0 0 * x + α 0 1 * 1) * (α 0 0 * (α.det : F)⁻¹) = _; ring)
    | (change (α 1 0 * 1 + α 1 1 * 0) * (α 1 1 * (α.det : F)⁻¹) +
          (α 1 0 * x + α 1 1 * 1) * -(α 1 0 * (α.det : F)⁻¹) = _; ring)
    | (change (α 1 0 * 1 + α 1 1 * 0) * -(α 0 1 * (α.det : F)⁻¹) +
          (α 1 0 * x + α 1 1 * 1) * (α 0 0 * (α.det : F)⁻¹) = _;
        linear_combination ((α.det : F)⁻¹ * hdet) + hd)

theorem exists_sandwich_unipotentStabGroup_rmThetaCongSubgroup
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) (α : GL (Fin 2) F) :
    ∃ J₁ J₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      (∀ b ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F),
        b ∈ unipotentStabGroup (rmThetaCongSubgroup P e n r) α) ∧
      (∀ b ∈ unipotentStabGroup (rmThetaCongSubgroup P e n r) α,
        b ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F)) := by
  let M : ℕ := 8 * (r * r * n) * polDegree P e
  have hMF : (M : F) ≠ 0 := cast_thetaCongLevel_ne_zero hn hr hd
  let d := (α.det : F)⁻¹
  have hd0 : d ≠ 0 := inv_ne_zero (Units.ne_zero α.det)
  let I01 := (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F)) *
    ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)
  let I10 := (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F)) *
    ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)
  have hI01 : I01 ≠ 0 := rmThetaCongLattice_ne_zero P hn hr hd
  have hI10 : I10 ≠ 0 := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hMF)
    (mul_ne_zero (Units.ne_zero P) (inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)))
  obtain ⟨u₁, hu₁0, hu₁mem⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI01
  obtain ⟨u₂, hu₂0, hu₂mem⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI10
  obtain ⟨m₁, hm₁⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (α 0 0 * α 1 0 * d)
  obtain ⟨m₂, hm₂⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (α 0 0 ^ 2 * d)
  obtain ⟨m₃, hm₃⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (α 1 0 ^ 2 * d)
  let c : 𝓞 F := (M : 𝓞 F) * u₁ * u₂ * (m₁ : 𝓞 F) * (m₂ : 𝓞 F) * (m₃ : 𝓞 F)
  have hc0 : (c : F) ≠ 0 := by
    have hm10 : ((m₁ : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero m₁.2
    have hm20 : ((m₂ : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero m₂.2
    have hm30 : ((m₃ : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero m₃.2
    have hu1F : (u₁ : F) ≠ 0 := by exact_mod_cast hu₁0
    have hu2F : (u₂ : F) ≠ 0 := by exact_mod_cast hu₂0
    dsimp [c]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hMF hu1F) hu2F)
      hm10) hm20) hm30
  let J₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0)
  have hnz : α 0 0 ≠ 0 ∨ α 1 0 ≠ 0 := by
    by_contra! h
    have hdet : α 0 0 * α 1 1 - α 0 1 * α 1 0 = (α.det : F) := by simp [Matrix.det_fin_two]
    rw [h.1, h.2, zero_mul, mul_zero, sub_zero] at hdet
    exact Units.ne_zero α.det hdet.symm
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ b ∈ unipotentStabGroup (rmThetaCongSubgroup P e n r) α,
        b ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    rcases hnz with ha0 | hc10
    · refine ⟨Units.mk0 ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (α 0 0 ^ 2 * d))⁻¹ * I01)
          (mul_ne_zero (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
            (mul_ne_zero (pow_ne_zero 2 ha0) hd0))) hI01), fun b hb ↦ ?_⟩
      rw [mem_unipotentStabGroup_iff] at hb
      rcases hb with ⟨_, _, _, h01, _⟩
      have h01' : α 0 0 ^ 2 * d * b ∈ I01 := by
        rwa [← (conj_unipotentAdd_entries α b).2.1]
      rw [Units.val_mk0]
      have hinv_mem : (α 0 0 ^ 2 * d)⁻¹ ∈
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α 0 0 ^ 2 * d))⁻¹ := by
        rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
        exact ⟨1, by simp⟩
      have hprod := FractionalIdeal.mul_mem_mul hinv_mem h01'
      rw [show (α 0 0 ^ 2 * d)⁻¹ * (α 0 0 ^ 2 * d * b) = b by field_simp [ha0, hd0]] at hprod
      exact hprod
    · refine ⟨Units.mk0 ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (α 1 0 ^ 2 * d))⁻¹ * I10)
          (mul_ne_zero (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
            (mul_ne_zero (pow_ne_zero 2 hc10) hd0))) hI10), fun b hb ↦ ?_⟩
      rw [mem_unipotentStabGroup_iff] at hb
      rcases hb with ⟨_, _, _, _, h10⟩
      have h10' : α 1 0 ^ 2 * d * b ∈ I10 := by
        have hneg := Submodule.neg_mem _ h10
        rwa [← neg_neg (α 1 0 ^ 2 * d * b), ← (conj_unipotentAdd_entries α b).2.2.1]
      rw [Units.val_mk0]
      have hinv_mem : (α 1 0 ^ 2 * d)⁻¹ ∈
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α 1 0 ^ 2 * d))⁻¹ := by
        rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
        exact ⟨1, by simp⟩
      have hprod := FractionalIdeal.mul_mem_mul hinv_mem h10'
      rw [show (α 1 0 ^ 2 * d)⁻¹ * (α 1 0 ^ 2 * d * b) = b by field_simp [hc10, hd0]] at hprod
      exact hprod
  refine ⟨J₁, J₂, fun b hb ↦ ?_, hJ₂⟩
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hb
  rcases hb with ⟨y, rfl⟩
  rw [mem_unipotentStabGroup_iff]
  change IsThetaCongruence P e n r _
  have ⟨h00, h01, h10, h11⟩ := conj_unipotentAdd_entries α (y • (c : F))
  obtain ⟨r₁, hr₁⟩ := hm₁
  obtain ⟨r₂, hr₂⟩ := hm₂
  obtain ⟨r₃, hr₃⟩ := hm₃
  have h1' : ((m₁ : 𝓞 F) : F) * (α 0 0 * α 1 0 * d) = (r₁ : F) := by
    simpa [Algebra.smul_def] using hr₁.symm
  have h2' : ((m₂ : 𝓞 F) : F) * (α 0 0 ^ 2 * d) = (r₂ : F) := by
    simpa [Algebra.smul_def] using hr₂.symm
  have h3' : ((m₃ : 𝓞 F) : F) * (α 1 0 ^ 2 * d) = (r₃ : F) := by
    simpa [Algebra.smul_def] using hr₃.symm
  let k00 : 𝓞 F := u₁ * u₂ * (m₂ : 𝓞 F) * (m₃ : 𝓞 F) * r₁ * y
  have hk00 : α 0 0 * α 1 0 * d * (y • (c : F)) = (M : F) * (k00 : F) := by
    rw [Algebra.smul_def]; dsimp [c, k00]; push_cast
    linear_combination (u₁ : F) * (u₂ : F) * ((m₂ : 𝓞 F) : F) * ((m₃ : 𝓞 F) : F) *
      (y : F) * (M : F) * h1'
  refine ⟨1, ?_, ⟨-k00, k00, ?_, ?_⟩, ?_, ?_⟩
  · have hdetU : (unipotentAdd (Multiplicative.ofAdd (y • (c : F)))).det = 1 :=
      Units.ext (by simp [unipotentAdd, Matrix.GeneralLinearGroup.upperRightHom_apply,
        Matrix.det_fin_two])
    simp [map_mul, hdetU]
  · rw [h00, hk00]; dsimp [M]; push_cast; ring
  · rw [h11, hk00]; dsimp [M]; push_cast; ring
  · rw [h01, Algebra.smul_def]
    have hmul : α 0 0 ^ 2 * d * ((y : F) * (c : F)) =
        (((M : 𝓞 F) * u₂ * (m₁ : 𝓞 F) * (m₃ : 𝓞 F) * r₂ * y : 𝓞 F) : F) * (u₁ : F) := by
      dsimp [c]; push_cast
      linear_combination (M : F) * (u₂ : F) * ((m₁ : 𝓞 F) : F) * ((m₃ : 𝓞 F) : F) *
        (y : F) * (u₁ : F) * h2'
    rw [hmul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hu₁mem
  · rw [h10, Algebra.smul_def]
    have hmul : -(α 1 0 ^ 2 * d * ((y : F) * (c : F))) =
        (-(((M : 𝓞 F) * u₁ * (m₁ : 𝓞 F) * (m₂ : 𝓞 F) * r₃ * y : 𝓞 F)) : 𝓞 F) • (u₂ : F) := by
      rw [Algebra.smul_def]; dsimp [c]; push_cast
      linear_combination -((M : F) * (u₁ : F) * ((m₁ : 𝓞 F) : F) * ((m₂ : 𝓞 F) : F) *
        (y : F) * (u₂ : F)) * h3'
    rw [hmul]
    exact Submodule.smul_mem _ _ hu₂mem

end UnipotentStab

end Lib.HilbertModularForms.Geometry.Engine
