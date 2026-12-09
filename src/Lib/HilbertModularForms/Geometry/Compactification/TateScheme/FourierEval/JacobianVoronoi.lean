module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianQSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Voronoi Witness Realization for `rmThetaRawJacDet`

Realizes every Voronoi tuple `c` as a level-index minor `voronoiLevelIndex P he hn hr c`
satisfying the leading-term and support hypotheses of `exists_rmJacobian_det_not_mem_span`.
-/

@[expose] public section

noncomputable section

open Matrix NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section VoronoiWitness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Realize a tuple `c : Fin g → invMulP P he` inside `RMLevelIndex P e (r * r * n)` as `(a_k, 0)`
with `r * rmLevelU0(a_k) ≡ (r * n)⁻¹ c_k (mod 𝓞_F)`. -/
def voronoiLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (c : Fin (Module.finrank ℚ F) →
      ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) :
    Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n) :=
  fun k ↦ (Submodule.Quotient.mk ⟨((r * r * n : ℕ) : F)⁻¹ * (c k : F), by
    have he0 := ne_zero_of_isTotallyPositive he.2.1
    have hN0 : ((r * r * n : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    have hcP : e * (c k : F) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmem : (c k : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) := (c k).2
      rw [FractionalIdeal.mem_singleton_mul] at hmem
      obtain ⟨p, hp, hy⟩ := hmem; rwa [hy, mul_inv_cancel_left₀ he0]
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨e * (c k : F), hcP, by field_simp [hN0, he0]⟩⟩, 0)

theorem rmLevelU0_voronoiLevelIndex_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (c : Fin (Module.finrank ℚ F) →
      ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (k : Fin (Module.finrank ℚ F)) :
    (r : F) * rmLevelU0 P e (r * r * n) (voronoiLevelIndex P he hn hr c k) -
        ((r * n : ℕ) : ℚ)⁻¹ • (c k : F) ∈
      ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  classical
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  have hmul : (r : F) * (((r * r * n : ℕ) : F)⁻¹ * (c k : F)) =
      ((r * n : ℕ) : ℚ)⁻¹ • (c k : F) := by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]; push_cast; field_simp [hr0, hn0]
  have hmem_dual : ((r * r * n : ℕ) : F)⁻¹ * (c k : F) ∈ rmDualIdeal0 P e (r * r * n) := by
    have he0 := ne_zero_of_isTotallyPositive he.2.1
    have hN0 : ((r * r * n : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    have hcP : e * (c k : F) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmem : (c k : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) := (c k).2
      rw [FractionalIdeal.mem_singleton_mul] at hmem
      obtain ⟨p, hp, hy⟩ := hmem; rwa [hy, mul_inv_cancel_left₀ he0]
    dsimp only [rmDualIdeal0]
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨e * (c k : F), hcP, by field_simp [hN0, he0]⟩
  by_cases ha : (voronoiLevelIndex P he hn hr c k).1 = 0
  · have hmem : ((r * r * n : ℕ) : F)⁻¹ * (c k : F) ∈
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
      have ha' : Submodule.Quotient.mk (p := (rmLatIdeal0 (F := F)).submoduleOf _)
          ⟨((r * r * n : ℕ) : F)⁻¹ * (c k : F), hmem_dual⟩ = 0 := ha
      have hm : (⟨((r * r * n : ℕ) : F)⁻¹ * (c k : F), hmem_dual⟩ : rmDualIdeal0 P e (r * r * n)) ∈
          (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r * r * n)) :=
        (Submodule.Quotient.mk_eq_zero _).mp ha'
      exact hm
    have hu0 : rmLevelU0 P e (r * r * n) (voronoiLevelIndex P he hn hr c k) = 0 := by
      simp [rmLevelU0, ha]
    change (r : F) * rmLevelU0 P e (r * r * n) (voronoiLevelIndex P he hn hr c k) -
        ((r * n : ℕ) : ℚ)⁻¹ • (c k : F) ∈ _
    rw [hu0, mul_zero, zero_sub, ← hmul, ← neg_mul]
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
      (-(r : 𝓞 F)) hmem
    simpa [Algebra.smul_def] using hsm
  · have hu0 : rmLevelU0 P e (r * r * n) (voronoiLevelIndex P he hn hr c k) =
        rmThetaLift P e (r * r * n) (voronoiLevelIndex P he hn hr c k).1 := by
      simp [rmLevelU0, ha]
    have hq : Submodule.Quotient.mk (p := (rmLatIdeal0 (F := F)).submoduleOf _)
        ⟨rmThetaLift P e (r * r * n) (voronoiLevelIndex P he hn hr c k).1,
          (Quotient.out (voronoiLevelIndex P he hn hr c k).1).2⟩ =
        Submodule.Quotient.mk ⟨((r * r * n : ℕ) : F)⁻¹ * (c k : F), hmem_dual⟩ :=
      Quotient.out_eq _
    have hdiff : rmThetaLift P e (r * r * n) (voronoiLevelIndex P he hn hr c k).1 -
        ((r * r * n : ℕ) : F)⁻¹ * (c k : F) ∈
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
      have hm : (⟨rmThetaLift P e (r * r * n) (voronoiLevelIndex P he hn hr c k).1,
            (Quotient.out (voronoiLevelIndex P he hn hr c k).1).2⟩ -
          ⟨((r * r * n : ℕ) : F)⁻¹ * (c k : F), hmem_dual⟩ : rmDualIdeal0 P e (r * r * n)) ∈
          (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r * r * n)) :=
        (Submodule.Quotient.eq _).mp hq
      exact hm
    change (r : F) * rmLevelU0 P e (r * r * n) (voronoiLevelIndex P he hn hr c k) -
        ((r * n : ℕ) : ℚ)⁻¹ • (c k : F) ∈ _
    rw [hu0, ← hmul, ← mul_sub]
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
      (r : 𝓞 F) hdiff
    simpa [Algebra.smul_def] using hsm

/-- **Voronoi `hP5` realization for `rmThetaRawJacDet`:** every Voronoi tuple `c` is realized by
`m_c = voronoiLevelIndex P he hn hr c`, matching `P5`'s `A`, `ν`, `u = 1`, `u_det = 1`! -/
theorem rmThetaRawJacDet_voronoi_hP5 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_hi : M_hi = rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))
    {O_unr : Type} [CommRing O_unr] (ζ : O_unrˣ)
    (c : Fin (Module.finrank ℚ F) →
      ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hc : ∀ k, (c k : F) ∈ voronoiSet
      (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (traceForm e) (r * n : ℕ)) :
    let m_c := voronoiLevelIndex P he hn hr c
    ∃ (A : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F))
        (FormalQSeries F M_hi O_unr))
      (ν : Fin (Module.finrank ℚ F) → PosSupport M_hi)
      (u : Fin (Module.finrank ℚ F) → O_unr)
      (u_det : O_unr),
      IsUnit u_det ∧
      (∀ k, (ν k).1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F)) ^ 2) ∧
      (∀ k l (μ : PosSupport M_hi), (A k l).coeff μ ≠ 0 →
        ∃ x ∈ (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
          μ.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F) + x) ^ 2) ∧
      (∀ k, IsUnit (u k)) ∧
      (∀ k l, (A k l).coeff (ν k) =
        u k * ((pairingMatrix (invMulP_pairing P he) c (invMulP_dualBasis P he)).map
          (Int.castRingHom O_unr)) k l) ∧
      (∀ μ : PosSupport M_hi, (A.det).coeff μ =
        (hM_hi ▸ rmThetaRawJacDet P he hn hr m_c ζ).coeff μ) := by
  subst hM_hi
  let m_c := voronoiLevelIndex P he hn hr c
  have hν_mem (k : Fin (Module.finrank ℚ F)) :
      ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F)) ^ 2 ∈
        (rmThetaQLattice P he.2.1
          (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') :
            FractionalIdeal (𝓞 F)⁰ F) ∧
      (((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F)) ^ 2 = 0 ∨
        NumberField.IsTotallyPositive
          (((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F)) ^ 2)) := by
    have h0 := rmLevelQuadExp_mem_posSupport P he hn hr (m_c k) 0
    have hdiff := rmLevelU0_voronoiLevelIndex_sub_mem P he hn hr c k
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (Submodule.neg_mem _ hdiff)
    have hq := rmLevelQuadExp_mem_posSupport P he hn hr (m_c k) x₀
    have heq : rmLevelQuadExp P e n r (m_c k) x₀ =
        ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F)) ^ 2 := by
      have hx₀' : (x₀ : F) = ((r * n : ℕ) : ℚ)⁻¹ • (c k : F) -
          (r : F) * rmLevelU0 P e (r * r * n) (m_c k) := by
        have h := hx₀; change ((x₀ : 𝓞 F) : F) = _ at h; rw [h]; ring
      rw [rmLevelQuadExp, hx₀']; simp only [Rat.smul_def]
      push_cast; ring
    rwa [heq] at hq
  refine ⟨rmThetaRawJacMatrix P he hn hr m_c ζ, fun k ↦ ⟨_, hν_mem k⟩, fun _ ↦ 1, 1, isUnit_one,
    fun _ ↦ rfl, fun k l μ hμ ↦ ?_, fun _ ↦ isUnit_one, fun k l ↦ ?_, fun _ ↦ rfl⟩
  · exact rmLevelThetaZDerivQSeries_voronoi_support P he hn hr (c k) _ ζ (m_c k)
      (rmLevelU0_voronoiLevelIndex_sub_mem P he hn hr c k) hμ
  · rw [one_mul, rmThetaRawJacMatrix, Matrix.of_apply]
    exact rmLevelThetaZDerivQSeries_voronoi_coeff P he hn hr (c k) (hc k)
      (invMulP_dualBasis P he l) ζ (m_c k) rfl
      (rmLevelU0_voronoiLevelIndex_sub_mem P he hn hr c k) _ rfl

end VoronoiWitness

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
