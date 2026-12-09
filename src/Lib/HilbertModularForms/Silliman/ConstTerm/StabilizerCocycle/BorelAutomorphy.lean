module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitCoreEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitKernel
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelSignCocycle
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Borel Automorphy Factors for `diamondOrbitSubgroup`

Proves for `b ∈ BorelPlus F`:
1. `borel_diag_ratio_mem_totallyPositiveIntegerUnits`: whenever `g₀ * scalarGL z = diagEmb b⁻¹ * g₀ * u`
   with `u ∈ K1 𝔫`, the diagonal ratio `b 0 0 / b 1 1` lies in `totallyPositiveIntegerUnits`.
2. `automorphyFactor_borel_eq_borelSign`: when `b 0 0 / b 1 1 = (ε : F)` for `ε : (𝓞 F)ˣ`,
   `automorphyFactor k b τ = borelSign k ℂ b` for all `k : ℤ` and `τ : HilbertHalfSpace F`.
3. Specializations to `b = g_q⁻¹ * γ * g_q ∈ BorelPlus F` for `γ : diamondOrbitSubgroup P 𝔫 c₀`
   (including `ker (diamondOrbitProj P 𝔫 c₀)` and `Gamma P 𝔫 c₀`), connecting `automorphyFactor`
   and `borelSign` directly to `cuspDiaRaySign` / `cuspDiaBorelSign` under `HPosProp F p 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section RatioUnit

variable {F : Type} [Field F] [NumberField F]

private lemma scalarGL_mul_matrix_trace (z : 𝔸ᶠ[𝓞 F, F]ˣ)
    (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Matrix.trace ((↑(scalarGL z) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * M) =
      (z : 𝔸ᶠ[𝓞 F, F]) * Matrix.trace M := by
  simp [scalarGL, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, mul_add]

private lemma scalarGL_matrix_det (z : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (↑(scalarGL z) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det = (z : 𝔸ᶠ[𝓞 F, F]) ^ 2 := by
  simp [scalarGL, sq]

private lemma det_mem_integralAdeles_of_mem_K1 {𝔫 : (Ideal (𝓞 F))⁰}
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) :
    (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det ∈ integralAdeles (𝓞 F) F := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem ((mem_level1_iff.mp hu).1 0 0) ((mem_level1_iff.mp hu).1 1 1))
    (mul_mem ((mem_level1_iff.mp hu).1 0 1) ((mem_level1_iff.mp hu).1 1 0))

/-- If `g₀ * scalarGL z = diagEmb b⁻¹ * g₀ * u` with `b ∈ BorelPlus F` and `u ∈ K1 𝔫`, then
the diagonal ratio `b 0 0 / b 1 1` is a totally positive integer unit in `(𝓞 F)ˣ`. -/
theorem borel_diag_ratio_mem_totallyPositiveIntegerUnits {𝔫 : (Ideal (𝓞 F))⁰}
    {g₀ u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {z : 𝔸ᶠ[𝓞 F, F]ˣ} {b : GL (Fin 2) F}
    (hb : b ∈ BorelPlus F) (hu : u ∈ K1 𝔫)
    (heq : g₀ * scalarGL z = diagEmb b⁻¹ * g₀ * u) :
    ∃ ε : (𝓞 F)ˣ, ε ∈ NumberField.totallyPositiveIntegerUnits (K := F) ∧
      ((ε : 𝓞 F) : F) =
        (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  have hα0 : (b : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := (borel_diag_entries_ne_zero hb).1
  have hδ0 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := (borel_diag_entries_ne_zero hb).2
  set α := (b : Matrix (Fin 2) (Fin 2) F) 0 0
  set δ := (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have hconj_inv : diagEmb b⁻¹ = g₀ * (scalarGL z * u⁻¹) * g₀⁻¹ := by
    calc diagEmb b⁻¹ = (diagEmb b⁻¹ * g₀ * u) * u⁻¹ * g₀⁻¹ := by simp [mul_assoc]
      _ = (g₀ * scalarGL z) * u⁻¹ * g₀⁻¹ := by rw [← heq]
      _ = g₀ * (scalarGL z * u⁻¹) * g₀⁻¹ := by simp only [mul_assoc]
  have hconj_mat : (↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (g₀ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) *
        ((↑(scalarGL z) : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) * (↑u⁻¹ : Matrix _ _ 𝔸ᶠ[𝓞 F, F])) *
        (↑g₀⁻¹ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) := by
    rw [hconj_inv]; rfl
  have htr_inv : algebraMap F 𝔸ᶠ[𝓞 F, F] (Matrix.trace (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
      (z : 𝔸ᶠ[𝓞 F, F]) * Matrix.trace (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    have h1 : ∀ M : GL (Fin 2) F,
        algebraMap F 𝔸ᶠ[𝓞 F, F] (Matrix.trace (M : Matrix (Fin 2) (Fin 2) F)) =
          Matrix.trace (↑(diagEmb M) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := fun M ↦ by
      simp [Matrix.trace, Matrix.diag, diagEmb]
    rw [h1 b⁻¹, hconj_mat, Matrix.trace_mul_cycle]
    have hgg : (↑g₀⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (g₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1 := by simp
    rw [hgg, one_mul, scalarGL_mul_matrix_trace]
  have hdet_inv : algebraMap F 𝔸ᶠ[𝓞 F, F] ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F).det) =
      (z : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det := by
    have h1 : ∀ M : GL (Fin 2) F,
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((M : Matrix (Fin 2) (Fin 2) F).det) =
          (↑(diagEmb M) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det := fun M ↦ by
      simp [Matrix.det_fin_two, diagEmb]
    rw [h1 b⁻¹, hconj_mat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
    have hgg : (g₀ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (↑g₀⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1 := by simp
    rw [hgg, Matrix.det_one, one_mul, Matrix.det_mul, scalarGL_matrix_det]
  have hdet_b : algebraMap F 𝔸ᶠ[𝓞 F, F] ((b : Matrix (Fin 2) (Fin 2) F).det) =
      ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det := by
    have hmul_b : algebraMap F 𝔸ᶠ[𝓞 F, F] ((b : Matrix (Fin 2) (Fin 2) F).det) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F).det) = 1 := by
      rw [← map_mul, ← Matrix.det_mul]
      have hbb : (b : Matrix (Fin 2) (Fin 2) F) * (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by simp
      rw [hbb, Matrix.det_one, map_one]
    have hmul_rhs :
        ((z : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det) *
          (((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det) =
        1 := by
      have hzz : (z : 𝔸ᶠ[𝓞 F, F]) * ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have huu : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det *
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det = 1 := by
        rw [← Matrix.det_mul]
        have h : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
            (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1 := by simp
        rw [h, Matrix.det_one]
      calc (z : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det *
            (((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det)
          = ((z : 𝔸ᶠ[𝓞 F, F]) * ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) ^ 2 *
              ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det *
                (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det) := by ring
        _ = 1 := by rw [hzz, huu, one_pow, one_mul]
    rw [hdet_inv] at hmul_b
    set A := algebraMap F 𝔸ᶠ[𝓞 F, F] ((b : Matrix (Fin 2) (Fin 2) F).det)
    set B := (z : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det
    set C := ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det
    calc A = A * (B * C) := by rw [hmul_rhs, mul_one]
      _ = (A * B) * C := by rw [← mul_assoc]
      _ = C := by rw [hmul_b, one_mul]
  have hinv00 : (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 = α⁻¹ := by
    have hm : (b : Matrix (Fin 2) (Fin 2) F) * (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by simp
    have h00 := congrFun (congrFun hm 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, (inv_mem hb).2, mul_zero, add_zero,
      Matrix.one_apply_eq] at h00
    exact eq_inv_of_mul_eq_one_right h00
  have hinv11 : (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 = δ⁻¹ := by
    have hm : (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) * (b : Matrix (Fin 2) (Fin 2) F) = 1 := by simp
    have h11 := congrFun (congrFun hm 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, (inv_mem hb).2, zero_mul, zero_add,
      Matrix.one_apply_eq] at h11
    exact eq_inv_of_mul_eq_one_left h11
  have hsum_id : α / δ + δ / α =
      (Matrix.trace (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F)) ^ 2 *
        (b : Matrix (Fin 2) (Fin 2) F).det - 2 := by
    rw [Matrix.trace_fin_two, hinv00, hinv11, Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
    field_simp [hα0, hδ0]
    ring
  have hsum_mem : α / δ + δ / α ∈ (algebraMap (𝓞 F) F).range := by
    rw [← algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (K := F), hsum_id, map_sub, map_mul,
      map_pow, map_ofNat, htr_inv, hdet_b]
    have hzz : (z : 𝔸ᶠ[𝓞 F, F]) * ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hsimp :
        ((z : 𝔸ᶠ[𝓞 F, F]) * Matrix.trace (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ^ 2 *
          (((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det) =
        (Matrix.trace (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ^ 2 *
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det := by
      calc _ = ((z : 𝔸ᶠ[𝓞 F, F]) * ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) ^ 2 *
              ((Matrix.trace (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ^ 2 *
                (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det) := by ring
        _ = _ := by rw [hzz, one_pow, one_mul]
    rw [hsimp]
    have huinv := inv_mem hu
    have htr_u : Matrix.trace (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) ∈
        integralAdeles (𝓞 F) F := by
      rw [Matrix.trace_fin_two]
      exact add_mem ((mem_level1_iff.mp huinv).1 0 0) ((mem_level1_iff.mp huinv).1 1 1)
    exact sub_mem (mul_mem (pow_mem htr_u 2) (det_mem_integralAdeles_of_mem_K1 hu))
      (ofNat_mem _ 2)
  obtain ⟨s₀, hs₀⟩ := hsum_mem
  have hint1 : IsIntegral (𝓞 F) (α / δ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C s₀ * Polynomial.X + 1, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_one, hs₀]
    field_simp [hα0, hδ0]; ring
  have hint2 : IsIntegral (𝓞 F) (δ / α) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C s₀ * Polynomial.X + 1, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_one, hs₀]
    field_simp [hα0, hδ0]; ring
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint1
  obtain ⟨a', ha'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint2
  have haa' : a * a' = 1 := IsFractionRing.injective (𝓞 F) F <| by
    rw [map_mul, map_one, ha, ha']; field_simp [hα0, hδ0]
  let ε : (𝓞 F)ˣ := Units.mk a a' haa' (mul_comm a a' ▸ haa')
  refine ⟨ε, ?_, ha⟩
  rw [NumberField.mem_totallyPositiveIntegerUnits]
  change NumberField.IsTotallyPositive (algebraMap (𝓞 F) F a)
  rw [ha]
  have hdet_pos : NumberField.IsTotallyPositive (α * δ) := by
    have hd := mem_GL2Plus_iff.mp hb.1
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero,
      sub_zero] at hd
  rw [NumberField.isTotallyPositive_iff]
  intro w hw
  have h1 : 0 < w.embedding_of_isReal hw (α * δ) :=
    NumberField.isTotallyPositive_iff.mp hdet_pos w hw
  have h2 : w.embedding_of_isReal hw (α / δ) =
      w.embedding_of_isReal hw (α * δ) / (w.embedding_of_isReal hw δ) ^ 2 := by
    rw [map_div₀, map_mul, sq, mul_div_mul_right _ _ (map_ne_zero _ |>.mpr hδ0)]
  rw [h2]
  exact div_pos h1 (sq_pos_of_ne_zero (map_ne_zero _ |>.mpr hδ0))

end RatioUnit

section Automorphy

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma abs_norm_unit_eq_one (ε : (𝓞 F)ˣ) :
    |(Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ)| = 1 := by
  have hnorm_eq : Algebra.norm ℚ ((ε : 𝓞 F) : F) = (Algebra.norm ℤ (ε : 𝓞 F) : ℚ) :=
    (Algebra.coe_norm_int (ε : 𝓞 F)).symm
  have hunit : IsUnit (Algebra.norm ℤ (ε : 𝓞 F)) :=
    isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
  rcases Int.isUnit_iff.mp hunit with h | h <;> simp [hnorm_eq, h]

/-- For any `b ∈ BorelPlus F` whose diagonal ratio `b 0 0 / b 1 1` is an integer unit `ε : (𝓞 F)ˣ`,
the weight-`k` automorphy factor `automorphyFactor k b τ` equals `borelSign k ℂ b`. -/
theorem automorphyFactor_borel_eq_borelSign (k : ℤ) {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {ε : (𝓞 F)ˣ}
    (hε : ((ε : 𝓞 F) : F) =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
    (τ : HilbertHalfSpace F) :
    automorphyFactor k b τ = borelSign k ℂ b := by
  set α := (b : Matrix (Fin 2) (Fin 2) F) 0 0
  set δ := (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have hδ0 : δ ≠ 0 := (borel_diag_entries_ne_zero hb).2
  have hα_eq : α = ((ε : 𝓞 F) : F) * δ := by
    rw [hε, div_mul_cancel₀ _ hδ0]
  have hdet_eq : (b.det : F) = ((ε : 𝓞 F) : F) * δ ^ 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
    change α * δ = ((ε : 𝓞 F) : F) * δ ^ 2
    rw [hα_eq, sq, mul_assoc]
  set nδ : ℝ := (Algebra.norm ℚ δ : ℝ)
  have hnδ_ne : nδ ≠ 0 := by
    dsimp only [nδ]
    exact_mod_cast Algebra.norm_ne_zero_iff.mpr hδ0
  have habs_det : |(Algebra.norm ℚ (b.det : F) : ℝ)| = |nδ| ^ 2 := by
    rw [hdet_eq, map_mul, map_pow, Rat.cast_mul, Rat.cast_pow, abs_mul, abs_pow,
      abs_norm_unit_eq_one ε, one_mul]
  have hdet_fac : detNormFactor k b = (((|nδ| : ℝ) : ℂ)) ^ k := by
    unfold detNormFactor
    rw [habs_det, ← Real.rpow_natCast |nδ| 2, ← Real.rpow_mul (abs_nonneg nδ)]
    have hexp : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast, Complex.ofReal_zpow]
  have hden_prod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w b) (τ w)) ^ (-k) =
      ((nδ : ℂ)⁻¹) ^ k := by
    have hden_w (w : InfinitePlace F) :
        UpperHalfPlane.denom (toGLReal w b) (τ w) = (realEmb w δ : ℂ) := by
      simp [toGLReal, UpperHalfPlane.denom, hb.2, δ]
    calc ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w b) (τ w)) ^ (-k)
        = ∏ w : InfinitePlace F, ((realEmb w δ : ℂ)) ^ (-k) :=
          Finset.prod_congr rfl fun w _ ↦ by rw [hden_w w]
      _ = (∏ w : InfinitePlace F, (realEmb w δ : ℂ)) ^ (-k) := by
          rw [Finset.prod_zpow]
      _ = ((nδ : ℂ)) ^ (-k) := by
          rw [← Complex.ofReal_prod, prod_realEmb_eq_norm δ]
      _ = ((nδ : ℂ)⁻¹) ^ k := by rw [zpow_neg, inv_zpow]
  have hprod_eq : automorphyFactor k b τ = ((|nδ| / nδ : ℝ) : ℂ) ^ k := by
    unfold automorphyFactor
    rw [hdet_fac, hden_prod, ← mul_zpow, ← div_eq_mul_inv, Complex.ofReal_div]
  rw [hprod_eq]
  unfold borelSign
  by_cases hpos : 0 < Algebra.norm ℚ δ
  · have hn_pos : 0 < nδ := Rat.cast_pos.mpr hpos
    rw [abs_of_pos hn_pos, div_self hn_pos.ne', Complex.ofReal_one, one_zpow]
    simp [hpos, δ]
  · have hn_neg : nδ < 0 :=
      lt_of_le_of_ne (Rat.cast_nonpos.mpr (not_lt.mp hpos)) hnδ_ne
    rw [abs_of_neg hn_neg, neg_div, div_self hn_neg.ne, Complex.ofReal_neg, Complex.ofReal_one]
    by_cases hk : Even k
    · simp only [hk, true_or, ↓reduceIte]
      rcases hk with ⟨m, rfl⟩
      rw [← two_mul, zpow_mul]; simp
    · simp only [hk, hpos, or_self, ↓reduceIte, δ]
      have hodd : Odd k := Int.not_even_iff_odd.mp hk
      rcases hodd with ⟨m, rfl⟩
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; simp

omit [NumberField.IsTotallyReal F] in
/-- Double-coset equation at cusp `g₀ = diagEmb g_q⁻¹ * componentRep P c₀` for
`γ : diamondOrbitSubgroup P 𝔫 c₀` and `b = g_q⁻¹ * γ * g_q`. -/
lemma diamondOrbit_cusp_double_coset {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} (g_q : GL (Fin 2) F) (γ : diamondOrbitSubgroup P 𝔫 c₀) :
    let g₀ := diagEmb g_q⁻¹ * componentRep P c₀
    let b := g_q⁻¹ * (γ : GL (Fin 2) F) * g_q
    ∃ u ∈ K1 𝔫,
      g₀ * scalarGL (primeToIdele 𝔫 (diamondOrbitIdeal P 𝔫 c₀ γ)) = diagEmb b⁻¹ * g₀ * u := by
  intro g₀ b
  obtain ⟨u, hu, heq⟩ := Classical.choose_spec γ.2.2
  have hid : diamondOrbitIdeal P 𝔫 c₀ γ = Classical.choose γ.2.2 := rfl
  refine ⟨u, hu, ?_⟩
  rw [hid]
  dsimp only [g₀, b]
  calc diagEmb g_q⁻¹ * componentRep P c₀ * scalarGL (primeToIdele 𝔫 (Classical.choose γ.2.2))
      = diagEmb g_q⁻¹ * (componentRep P c₀ * scalarGL (primeToIdele 𝔫 (Classical.choose γ.2.2))) := by
          rw [mul_assoc]
    _ = diagEmb g_q⁻¹ * (diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u) := by rw [heq]
    _ = diagEmb (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q)⁻¹ * (diagEmb g_q⁻¹ * componentRep P c₀) * u := by
          have hbinv : (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q)⁻¹ =
              g_q⁻¹ * (γ : GL (Fin 2) F)⁻¹ * g_q := by group
          rw [hbinv]
          simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

omit [NumberField.IsTotallyReal F] in
/-- For `γ : diamondOrbitSubgroup P 𝔫 c₀` and any `g_q : GL (Fin 2) F` such that
`b = g_q⁻¹ * γ * g_q ∈ BorelPlus F`, the diagonal ratio `b 0 0 / b 1 1` lies in
`totallyPositiveIntegerUnits`. -/
theorem borel_of_diamondOrbitSubgroup_ratio_unit {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} (g_q : GL (Fin 2) F) (γ : diamondOrbitSubgroup P 𝔫 c₀)
    (hb : g_q⁻¹ * (γ : GL (Fin 2) F) * g_q ∈ BorelPlus F) :
    ∃ ε : (𝓞 F)ˣ, ε ∈ NumberField.totallyPositiveIntegerUnits (K := F) ∧
      ((ε : 𝓞 F) : F) =
        ((g_q⁻¹ * (γ : GL (Fin 2) F) * g_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 /
        ((g_q⁻¹ * (γ : GL (Fin 2) F) * g_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  obtain ⟨u, hu, heq⟩ := diamondOrbit_cusp_double_coset g_q γ
  exact borel_diag_ratio_mem_totallyPositiveIntegerUnits hb hu heq

/-- For `γ : diamondOrbitSubgroup P 𝔫 c₀` with `b = g_q⁻¹ * γ * g_q ∈ BorelPlus F`,
`automorphyFactor k b τ = borelSign k ℂ b`. -/
theorem automorphyFactor_of_diamondOrbitSubgroup_borel (k : ℤ) {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} (g_q : GL (Fin 2) F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) (hb : g_q⁻¹ * (γ : GL (Fin 2) F) * g_q ∈ BorelPlus F)
    (τ : HilbertHalfSpace F) :
    automorphyFactor k (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) τ =
      borelSign k ℂ (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) := by
  obtain ⟨ε, -, hε⟩ := borel_of_diamondOrbitSubgroup_ratio_unit g_q γ hb
  exact automorphyFactor_borel_eq_borelSign k hb hε τ

omit [NumberField.IsTotallyReal F] in
theorem borelSign_eq_cuspDiaRaySign_of_diamondOrbit {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    (hpos : HPosProp F p 𝔫) {g_q : GL (Fin 2) F} {c : CuspPUnramFin p 𝔫}
    (hc : mkAdelicCusp 𝔫 (diagEmb g_q⁻¹ * componentRep P c₀) = c.1)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) (hb : g_q⁻¹ * (γ : GL (Fin 2) F) * g_q ∈ BorelPlus F) :
    borelSign k O (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) =
      cuspDiaRaySign (O := O) p k (diamondOrbitProj P 𝔫 c₀ γ).1 c := by
  obtain ⟨u, hu, heq⟩ := diamondOrbit_cusp_double_coset g_q γ
  have hstab := (cuspDiaBorelSign_stab_eq (O := O) k hpos
    (diamondOrbitIdeal P 𝔫 c₀ γ) c hc (inv_mem hb) hu heq).2
  rw [borelSign_inv_eq _ hb] at hstab
  change borelSign k O _ =
    cuspDiaRaySign (O := O) p k (rayClassMk (narrowRayModulus 𝔫) (diamondOrbitIdeal P 𝔫 c₀ γ)) c
  rw [cuspDiaRaySign_rayClassMk k hpos, hstab]

omit [NumberField.IsTotallyReal F] in
theorem borelSign_eq_one_of_mem_ker_diamondOrbitProj {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    (hpos : HPosProp F p 𝔫) {g_q : GL (Fin 2) F}
    (hmem : mkAdelicCusp 𝔫 (diagEmb g_q⁻¹ * componentRep P c₀) ∈ CuspPUnram p 𝔫)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) (hker : γ ∈ (diamondOrbitProj P 𝔫 c₀).ker)
    (hb : g_q⁻¹ * (γ : GL (Fin 2) F) * g_q ∈ BorelPlus F) :
    borelSign k O (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) = 1 := by
  have h1 := borelSign_eq_cuspDiaRaySign_of_diamondOrbit (O := O) k hpos
    (c := ⟨_, hmem⟩) rfl γ hb
  have hd : (diamondOrbitProj P 𝔫 c₀ γ).1 = 1 := congrArg Subtype.val hker
  rw [h1, hd, cuspDiaRaySign_one k hpos]

omit [NumberField.IsTotallyReal F] in
theorem borelSign_eq_one_of_mem_Gamma {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    (hpos : HPosProp F p 𝔫) {g_q : GL (Fin 2) F}
    (hmem : mkAdelicCusp 𝔫 (diagEmb g_q⁻¹ * componentRep P c₀) ∈ CuspPUnram p 𝔫)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c₀)
    (hb : g_q⁻¹ * γ * g_q ∈ BorelPlus F) :
    borelSign k O (g_q⁻¹ * γ * g_q) = 1 := by
  let γ' : diamondOrbitSubgroup P 𝔫 c₀ := ⟨γ, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hγ⟩
  have hker : γ' ∈ (diamondOrbitProj P 𝔫 c₀).ker :=
    (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ γ').mpr ⟨1, one_mem _, γ, hγ, (one_mul γ).symm⟩
  exact borelSign_eq_one_of_mem_ker_diamondOrbitProj k hpos hmem γ' hker hb

/-- Cusp-conjugated weight-1 automorphy factor identity: for `g_q ∈ GL2Plus F` and
`γ : diamondOrbitSubgroup P 𝔫 c₀` with `b = g_q⁻¹ * γ * g_q ∈ BorelPlus F`,
`automorphyFactor 1 γ (g_q • τ) * automorphyFactor 1 g_q τ =
  automorphyFactor 1 g_q (b • τ) * borelSign 1 ℂ b`. -/
theorem automorphyFactor_one_cusp_conj {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) (hb : g_q⁻¹ * (γ : GL (Fin 2) F) * g_q ∈ BorelPlus F)
    (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (γ : GL (Fin 2) F) (g_q • τ) * automorphyFactor 1 g_q τ =
      automorphyFactor 1 g_q ((g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) • τ) *
        borelSign 1 ℂ (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) := by
  have hmul : (γ : GL (Fin 2) F) * g_q = g_q * (g_q⁻¹ * (γ : GL (Fin 2) F) * g_q) := by group
  rw [← automorphyFactor_one_mul γ.2.1 hg_q τ, hmul, automorphyFactor_one_mul hg_q hb.1 τ,
    automorphyFactor_of_diamondOrbitSubgroup_borel 1 g_q γ hb τ]

end Automorphy

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
