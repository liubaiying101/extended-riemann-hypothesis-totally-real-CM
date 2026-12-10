module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralAFourier
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalCancel
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GammaWhitehead
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylExt
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylReciprocity
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.Coherent.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Bruhat Factorization, Bézout `E₂₁` Congruence, and Universal `D` Moduli (`GeneralABruhatMod`)

1. `conjDiagCσ`: conjugation `diag(1, c_σ)⁻¹ * A * diag(1, c_σ)` and its formulas on `E₁₂`, `E₂₁`, `diagGLF`.
2. `bruhat_rightDiag_eq`: right-`diag(a⁻¹, a/δ)` Bruhat factorization `A = E₂₁(c/a) * E₁₂(ab/δ) * diag(a, δ/a)`.
3. `exists_E21_left_mul_gcd`: Bézout lift choosing `r ∈ (periodIdeal P cl)⁻¹ * 𝔫` with
   `r + c/a = c_σ * (u * (c/a))`.
4. `GeneralAModSpec` & `exists_generalA_modSpec`: chooses `D` BEFORE `τ : ℂ ≃+* ℂ` for ANY `A ∈ GL2Plus F`
   and `N_extra > 0`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section BruhatAndBezout

variable {F : Type} [Field F]

/-- Conjugation by `diag(1, c_σ)`: `diag(1, c_σ)⁻¹ * A * diag(1, c_σ) = !![a, c_σ b; c_σ⁻¹ c, d]`. -/
def conjDiagCσ [CharZero F] (c_σ : ℕ) (hc : c_σ ≠ 0) (A : GL (Fin 2) F) : GL (Fin 2) F :=
  (diagGLF 1 (Units.mk0 (c_σ : F) (Nat.cast_ne_zero.mpr hc)))⁻¹ * A *
    diagGLF 1 (Units.mk0 (c_σ : F) (Nat.cast_ne_zero.mpr hc))

lemma conjDiagCσ_det [CharZero F] (c_σ : ℕ) (hc : c_σ ≠ 0) (A : GL (Fin 2) F) :
    (conjDiagCσ c_σ hc A).det = A.det := by
  dsimp only [conjDiagCσ]; simp only [map_mul, map_inv]; rw [mul_assoc, mul_comm A.det, ← mul_assoc, inv_mul_cancel, one_mul]

lemma conjDiagCσ_entry (c_σ : ℕ) (hc : c_σ ≠ 0) (A : GL (Fin 2) F) [CharZero F] :
    ((conjDiagCσ c_σ hc A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 0 0) ∧
    ((conjDiagCσ c_σ hc A : Matrix (Fin 2) (Fin 2) F) 0 1 = (c_σ : F) * (A : Matrix (Fin 2) (Fin 2) F) 0 1) ∧
    ((conjDiagCσ c_σ hc A : Matrix (Fin 2) (Fin 2) F) 1 0 = (c_σ : F)⁻¹ * (A : Matrix (Fin 2) (Fin 2) F) 1 0) ∧
    ((conjDiagCσ c_σ hc A : Matrix (Fin 2) (Fin 2) F) 1 1 = (A : Matrix (Fin 2) (Fin 2) F) 1 1) := by
  have hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hinv_gl : (diagGLF (1 : Fˣ) (Units.mk0 (c_σ : F) hcF))⁻¹ =
      diagGLF (1 : Fˣ) (Units.mk0 (c_σ : F)⁻¹ (inv_ne_zero hcF)) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, hcF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [conjDiagCσ]; rw [hinv_gl]; simp [Units.val_mul, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp only [conjDiagCσ]; rw [hinv_gl]; simp [Units.val_mul, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · dsimp only [conjDiagCσ]; rw [hinv_gl]; simp [Units.val_mul, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp only [conjDiagCσ]; rw [hinv_gl]; simp [Units.val_mul, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_assoc, mul_comm _ (c_σ : F), ← mul_assoc, inv_mul_cancel₀ hcF, one_mul]

lemma conjDiagCσ_mul [CharZero F] (c_σ : ℕ) (hc : c_σ ≠ 0) (A B : GL (Fin 2) F) :
    conjDiagCσ c_σ hc (A * B) = conjDiagCσ c_σ hc A * conjDiagCσ c_σ hc B := by
  dsimp only [conjDiagCσ]; group

lemma conjDiagCσ_E12 [NumberField F] (c_σ : ℕ) (hc : c_σ ≠ 0) (t : F) :
    conjDiagCσ c_σ hc (E12 t) = E12 ((c_σ : F) * t) := by
  have hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc
  obtain ⟨h00, h01, h10, h11⟩ := conjDiagCσ_entry c_σ hc (E12 t)
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  · simpa [E12_coe] using h00
  · simpa [E12_coe] using h01
  · simpa [E12_coe] using h10
  · simpa [E12_coe] using h11

lemma conjDiagCσ_E21 [NumberField F] (c_σ : ℕ) (hc : c_σ ≠ 0) (c : F) :
    conjDiagCσ c_σ hc (E21 c) = E21 ((c_σ : F)⁻¹ * c) := by
  obtain ⟨h00, h01, h10, h11⟩ := conjDiagCσ_entry c_σ hc (E21 c)
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  · simpa [E21_coe] using h00
  · simpa [E21_coe] using h01
  · simpa [E21_coe] using h10
  · simpa [E21_coe] using h11

lemma conjDiagCσ_diagGLF [CharZero F] (c_σ : ℕ) (hc : c_σ ≠ 0) (a d : Fˣ) :
    conjDiagCσ c_σ hc (diagGLF a d) = diagGLF a d := by
  obtain ⟨h00, h01, h10, h11⟩ := conjDiagCσ_entry c_σ hc (diagGLF a d)
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  · simpa [diagGLF] using h00
  · simpa [diagGLF] using h01
  · simpa [diagGLF] using h10
  · simpa [diagGLF] using h11

lemma E12_zero [NumberField F] : E12 (0 : F) = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe]

lemma E21_zero [NumberField F] : E21 (0 : F) = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [E21_coe]

lemma E21_add [NumberField F] (x y : F) : E21 x * E21 y = E21 (x + y) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [E21_coe, Matrix.mul_apply, Fin.sum_univ_two]

lemma bruhat_rightDiag_eq [NumberField F] (A : GL (Fin 2) F)
    (ha : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) :
    let a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
    let δ := (A.det : F)
    A = E21 (c / a) * (E12 (a * b / δ) *
      diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) (div_ne_zero A.det.ne_zero ha))) := by
  intro a b c δ
  have hδ : δ ≠ 0 := A.det.ne_zero
  have hdet_eq : a * (A : Matrix (Fin 2) (Fin 2) F) 1 1 - b * c = δ := by
    change a * (A : Matrix (Fin 2) (Fin 2) F) 1 1 - b * c = (A : Matrix (Fin 2) (Fin 2) F).det
    rw [Matrix.det_fin_two]
  have ha' : a ≠ 0 := ha
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  · simp [E21_coe, E12_coe, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal]; rfl
  · simp [E21_coe, E12_coe, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal]
    change b = a * b / δ * (δ / a); field_simp [ha', hδ]
  · simp [E21_coe, E12_coe, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal, ha']; rfl
  · simp [E21_coe, E12_coe, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal]
    change (A : Matrix (Fin 2) (Fin 2) F) 1 1 = c / a * (a * b / δ * (δ / a)) + δ / a
    field_simp [ha', hδ]; linear_combination hdet_eq

lemma upper_rightDiag_eq [NumberField F] (A : GL (Fin 2) F)
    (ha : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (hc : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    let a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
    let δ := (A.det : F)
    A = E12 (a * b / δ) *
      diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) (div_ne_zero A.det.ne_zero ha)) := by
  have h := bruhat_rightDiag_eq A ha
  simpa [hc, zero_div, E21_zero, one_mul] using h

lemma exists_pos_nat_mul_mem_frac [NumberField F] (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F) :
    ∃ m : ℕ, 0 < m ∧ (m : F) * x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨y₀, hy₀I, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≠ ⊥ from fun h ↦
      Units.ne_zero I (FractionalIdeal.ext fun u ↦ by simpa using Submodule.ext_iff.mp h u))
  obtain ⟨p, q, hq0, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (x * y₀⁻¹)
  let qI : (Ideal (𝓞 F))⁰ :=
    ⟨Ideal.span {q}, mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact nonZeroDivisors.ne_zero hq0)⟩
  let m : ℕ := Ideal.absNorm qI.1
  have hm_pos : 0 < m := Ideal.absNorm_pos_of_nonZeroDivisors qI
  have hm_mem : (m : 𝓞 F) ∈ Ideal.span {q} := Ideal.absNorm_mem qI.1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm_mem
  refine ⟨m, hm_pos, ?_⟩
  have hmx : (m : F) * x = ((t * p : 𝓞 F) : F) * y₀ := by
    have hqF : (q : F) ≠ 0 := (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (nonZeroDivisors.ne_zero hq0)
    have hmF : (m : F) = (t : F) * (q : F) := by
      have hm' : (m : F) = (q : F) * (t : F) := by exact_mod_cast ht
      rw [hm', mul_comm]
    have hz : (q : F) * (x * y₀⁻¹) = (p : F) := by
      rw [← hdiv]; exact mul_div_cancel₀ _ hqF
    calc (m : F) * x = (t : F) * ((q : F) * (x * y₀⁻¹)) * y₀ := by
          rw [hmF]; field_simp [hy₀_ne]
      _ = ((t * p : 𝓞 F) : F) * y₀ := by rw [hz]; push_cast; ring
  rw [hmx, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hy₀I

lemma exists_E21_left_mul_gcd [NumberField F] (I_per : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F)
    {m₀ : ℕ} (_hm0 : 0 < m₀) (hm : (m₀ : F) * x ∈ (I_per : FractionalIdeal (𝓞 F)⁰ F))
    {c_σ : ℕ} (hcop : Nat.Coprime c_σ m₀) :
    ∃ (u : ℤ) (r : F), r ∈ (I_per : FractionalIdeal (𝓞 F)⁰ F) ∧
      r + x = (c_σ : F) * ((u : F) * x) := by
  let u : ℤ := Nat.gcdA c_σ m₀
  let v : ℤ := Nat.gcdB c_σ m₀
  have hbez : (c_σ : ℤ) * u + (m₀ : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab c_σ m₀
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  refine ⟨u, (-v : F) * ((m₀ : F) * x), ?_, ?_⟩
  · rw [show (-v : F) * ((m₀ : F) * x) = ((-v : ℤ) : 𝓞 F) • ((m₀ : F) * x) by
      simp [Algebra.smul_def, mul_comm, mul_left_comm]]
    exact Submodule.smul_mem _ _ hm
  · have hbezF : (c_σ : F) * (u : F) + (m₀ : F) * (v : F) = 1 := by exact_mod_cast hbez
    linear_combination (-x) * hbezF

end BruhatAndBezout

section UniversalModSpec

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Pre-`τ` moduli package for `A ∈ GL2Plus F` and auxiliary coprime integer `N_extra`:
produces `D` before choosing `τ : ℂ ≃+* ℂ`. -/
structure GeneralAModSpec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (A : GL (Fin 2) F) (N_extra D : ℕ) : Prop where
  hD_pos : 0 < D
  hEven : Even D
  hmD : m_glob P 𝔫 ∣ D
  hND : N_extra ∣ D
  exists_shift : ∃ s : F, s ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ∧
    let A₀ := E12 s * A
    ∃ _ha : (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0,
    let a := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0
    let b := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 1
    let c := (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0
    let δ := (A₀.det : F)
    let t := a * b / δ
    (c = 0 → ∃ M_t : ℕ, 0 < M_t ∧ M_t ∣ D ∧
      (M_t : F) * t ∈ FractionalIdeal.dual ℤ ℚ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) ∧
    (c ≠ 0 → ∃ M₀ M_W m₀ M_t : ℕ,
      let ep := ep_fn P 𝔫 cl
      0 < M₀ ∧ 0 < M_W ∧ 0 < m₀ ∧ 0 < M_t ∧
      M_W ∣ (D / 2) ∧ M₀ * M_W ∣ D ∧ m₀ ∣ D ∧ M_t ∣ D ∧
      (∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ),
        (M₀ : F) * ((n : F) * ep.e * b') ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ a' ∈ extAllAFam ep, (M_W : F) * a' ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ n ∈ ({1, 4} : Finset ℕ),
        (M_W : F) ^ 2 * (c / a) * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) ∧
      (∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
        ((r₀ : F) - (n : F) * ep.e * b') * (M_W : F) * (c / a) * ((n : F) * ep.e)⁻¹ ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) ∧
      (∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
        ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 / ((n : F) * ep.e) * (c / a)) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (m₀ : F) * (c / a) ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (M_t : F) * t ∈ FractionalIdeal.dual ℤ ℚ (extE21Lattice ep M_W : FractionalIdeal (𝓞 F)⁰ F))

theorem exists_generalA_modSpec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (A : GL (Fin 2) F) (N_extra : ℕ) (hN : 0 < N_extra) :
    ∃ D : ℕ, GeneralAModSpec P 𝔫 d_glob cl A N_extra D := by
  let I_per_unit := periodIdeal P cl
  obtain ⟨s_per, hs_per, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ((I_per_unit : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≠ ⊥ from fun h ↦
      Units.ne_zero I_per_unit (FractionalIdeal.ext fun u ↦ by simpa using Submodule.ext_iff.mp h u))
  let s : F := if (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 then s_per else 0
  have hs : s ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [s]; split_ifs; exacts [hs_per, Submodule.zero_mem _]
  let A₀ := E12 s * A
  have ha : (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
    by_cases h0 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 0
    · have h10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := fun hc0 ↦ A.det.ne_zero <| by
        change (A : Matrix (Fin 2) (Fin 2) F).det = 0; rw [Matrix.det_fin_two, h0, hc0]; ring
      have ha_eq : (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 = s_per * (A : Matrix (Fin 2) (Fin 2) F) 1 0 := by
        simp [A₀, s, h0, E12_coe, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ha_eq]; exact mul_ne_zero hs_ne h10
    · have hs0 : s = 0 := ite_eq_right_iff.mpr fun hc0 ↦ (h0 hc0).elim
      dsimp only [A₀]; rw [hs0, E12_zero, one_mul]; exact h0
  let a := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0
  let δ := (A₀.det : F)
  let t := a * b / δ
  let ep := ep_fn P 𝔫 cl
  obtain ⟨M₀, M_W, D_mod, hM0, hMW, hD_mod, hEven, h2mD, hMW_D, hM0W_D, hb, ha_fam, hc1, hcross, hD_quad⟩ :=
    exists_universal_e21_moduli ep (c / a)
  let I_gamma : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
      (mul_ne_zero (inv_ne_zero (Units.ne_zero _))
        (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫.2)))
  obtain ⟨m₀, hm0_pos, hm0⟩ := exists_pos_nat_mul_mem_frac I_gamma (c / a)
  obtain ⟨M_t0, hMt0_pos, hMt0⟩ := exists_pos_nat_mul_mem_frac (dualFracUnit (P.t cl)) t
  obtain ⟨M_t1, hMt1_pos, hMt1⟩ := exists_pos_nat_mul_mem_frac (dualFracUnit (extE21Lattice ep M_W)) t
  let D : ℕ := D_mod * m₀ * M_t0 * M_t1 * N_extra
  have hD_pos : 0 < D :=
    mul_pos (mul_pos (mul_pos (mul_pos hD_mod hm0_pos) hMt0_pos) hMt1_pos) hN
  have hEvenD : Even D := by
    obtain ⟨k, hk⟩ := hEven; refine ⟨k * m₀ * M_t0 * M_t1 * N_extra, ?_⟩; dsimp [D]; rw [hk]; ring
  have hD_div2 : D_mod / 2 ∣ D / 2 := by
    obtain ⟨k, hk⟩ := hEven
    have hk' : D_mod = 2 * k := by omega
    refine ⟨m₀ * M_t0 * M_t1 * N_extra, ?_⟩
    rw [show D = 2 * (k * m₀ * M_t0 * M_t1 * N_extra) by dsimp [D]; rw [hk']; ring,
      hk', Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
    ring
  have hmD : m_glob P 𝔫 ∣ D :=
    dvd_trans (dvd_trans (dvd_mul_left _ 2) h2mD) ⟨m₀ * M_t0 * M_t1 * N_extra, by dsimp [D]; ring⟩
  refine ⟨D, hD_pos, hEvenD, hmD, ⟨D_mod * m₀ * M_t0 * M_t1, by dsimp [D]; ring⟩, s, hs, ha, ?_, ?_⟩
  · intro _
    exact ⟨M_t0, hMt0_pos, ⟨D_mod * m₀ * M_t1 * N_extra, by dsimp [D]; ring⟩, hMt0⟩
  · intro _
    refine ⟨M₀, M_W, m₀, M_t1, hM0, hMW, hm0_pos, hMt1_pos,
      dvd_trans hMW_D hD_div2,
      dvd_trans hM0W_D ⟨m₀ * M_t0 * M_t1 * N_extra, by dsimp [D]; ring⟩,
      ⟨D_mod * M_t0 * M_t1 * N_extra, by dsimp [D]; ring⟩,
      ⟨D_mod * m₀ * M_t0 * N_extra, by dsimp [D]; ring⟩,
      hb, ha_fam, hc1, hcross, ?_, hm0, hMt1⟩
    intro b' hb' n hn r₀
    obtain ⟨q, hq⟩ := hD_div2
    rw [show ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 / ((n : F) * ep.e) * (c / a)) =
        (q : 𝓞 F) • (((D_mod / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 /
          ((n : F) * ep.e) * (c / a))) by
      rw [Algebra.smul_def, map_natCast, hq]; push_cast; ring]
    exact Submodule.smul_mem _ _ (hD_quad b' hb' n hn r₀)

end UniversalModSpec

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
