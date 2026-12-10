module

public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiag
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.Speed
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Twisted stabilizer structure, log-ratio injectivity, and fundamental domain

For a split-hyperbolic `y : QuadTwistedQuot F d 𝔫` and a twisted `SL₂(F₀)`-diagonalisation
`σ(σ_d) * y.out * σ_d⁻¹ = diag(a₁, a₂)` with `σ(aᵢ) aᵢ = μᵢ ∈ Fˣ` (`μ₁ ≠ μ₂`):
* `quadStab_diag_spec`: `σ_d * s.1.out.1 * σ_d⁻¹ = diag(u₁, u₂)` with `u₁/u₂ ∈ (𝓞 F)ˣ_+`.
* `quadStab_log_inj`: injectivity of the log-ratio map `S → ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ)`.
* `exists_quadStab_fundDomain`: measurable fundamental domain `D'` with `0 < volume D' < ⊤`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField ENNReal

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

/-- Every element of `stabilizer (projGamma P₀ 𝔫₀ c) y` commutes with `N' = σ(y) * y`,
diagonalises under `σ_d`, and has eigenvalue ratio in `(𝓞 F)ˣ_+`. -/
theorem quadStab_diag_spec (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    {y : QuadTwistedQuot F d 𝔫} {σ_d : GL (Fin 2) (quadExtField F d)} {a₁ a₂ : (quadExtField F d)ˣ} {μ₁ μ₂ : Fˣ}
    (hμ_ne : μ₁ ≠ μ₂) (hdiag : quadSigmaGL2 F d σ_d * (QuadTwistedQuot.out F y).1 * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂])
    (ha₁ : algebraMap F (quadExtField F d) μ₁ = quadExtGalAut F d a₁ * a₁)
    (ha₂ : algebraMap F (quadExtField F d) μ₂ = quadExtGalAut F d a₂ * a₂)
    (s : MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y) :
    let D := σ_d * s.1.out.1 * σ_d⁻¹
    let N' := quadSigmaGL2 F d (QuadTwistedQuot.out F y).1 * (QuadTwistedQuot.out F y).1
    s.1.out.1 * N' * s.1.out.1⁻¹ = N' ∧ D.1 0 1 = 0 ∧ D.1 1 0 = 0 ∧
      ∃ ε : NumberField.totallyPositiveIntegerUnits (K := F),
        algebraMap F (quadExtField F d) ((ε.1 : 𝓞 F) : F) = D.1 0 0 / D.1 1 1 := by
  let F₀ := quadExtField F d; let γ := (QuadTwistedQuot.out F y).1; let δ := s.1.out.1
  let D := σ_d * δ * σ_d⁻¹; let N' := quadSigmaGL2 F d γ * γ
  have hs_eq : (QuotientGroup.mk s.1.out : projGamma P₀ (quadExtLevel F d 𝔫) c) •
      QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) = QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) := by
    rw [QuotientGroup.out_eq', QuadTwistedQuot.mk_out]; exact MulAction.mem_stabilizer_iff.mp s.2
  rw [quadTwisted_mk_smul] at hs_eq
  obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hs_eq.symm)
  have hα_eq : quadSigmaGL2 F d δ * γ * δ⁻¹ = γ * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have h1 : γ⁻¹ * (quadSigmaGL2 F d δ * γ * δ⁻¹) = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    rw [← h1, mul_inv_cancel_left]
  let β : F₀ˣ := Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α * α
  have hδN : δ * N' * δ⁻¹ = N' * Matrix.GeneralLinearGroup.scalar (Fin 2) β := by
    have h1 : δ * quadSigmaGL2 F d γ * (quadSigmaGL2 F d δ)⁻¹ = quadSigmaGL2 F d (quadSigmaGL2 F d δ * γ * δ⁻¹) := by
      rw [map_mul, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
    have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α) * γ =
        γ * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α) := by
      apply Units.ext; apply Matrix.ext; intro i j; simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    rw [show δ * N' * δ⁻¹ = (δ * quadSigmaGL2 F d γ * (quadSigmaGL2 F d δ)⁻¹) *
        (quadSigmaGL2 F d δ * γ * δ⁻¹) from by dsimp [N']; group, h1, hα_eq, map_mul, quadSigmaGL2_scalar,
      mul_assoc (quadSigmaGL2 F d γ), ← mul_assoc _ γ, hcomm, mul_assoc γ]; simp only [N', β, map_mul]; group
  let μ₁' : F₀ˣ := Units.map (algebraMap F F₀).toMonoidHom μ₁
  let μ₂' : F₀ˣ := Units.map (algebraMap F F₀).toMonoidHom μ₂
  have hN_diag : σ_d * N' * σ_d⁻¹ = TauCeti.diagGL ![μ₁', μ₂'] := by
    have h1 : σ_d * quadSigmaGL2 F d γ * (quadSigmaGL2 F d σ_d)⁻¹ = quadSigmaGL2 F d (TauCeti.diagGL ![a₁, a₂]) := by
      rw [← hdiag, map_mul, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
    rw [show σ_d * N' * σ_d⁻¹ = quadSigmaGL2 F d (TauCeti.diagGL ![a₁, a₂]) * TauCeti.diagGL ![a₁, a₂] from by
      rw [← h1, ← hdiag]; dsimp [N', γ]; group]
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [quadSigmaGL2, Matrix.mul_apply, Fin.sum_univ_two, μ₁', μ₂', F₀, ← ha₁, ← ha₂]
  have htr_conj (g : GL (Fin 2) F₀) : Matrix.trace (g * N' * g⁻¹).1 = Matrix.trace N'.1 := by
    change Matrix.trace (g.1 * N'.1 * g⁻¹.1) = Matrix.trace N'.1
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  have hN_pos : N' ∈ GL2Plus F₀ := mul_mem (quadSigmaGL2_mem_GL2Plus F (QuadTwistedQuot.out F y).2) (QuadTwistedQuot.out F y).2
  have hμ_sum_ne : (μ₁ : F) + (μ₂ : F) ≠ 0 := fun h0 ↦ by
    have hμ₂_eq : (μ₂ : F) = -(μ₁ : F) := eq_neg_of_add_eq_zero_right h0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
    have hdetN : (N'.det : F₀) = algebraMap F F₀ ((μ₁ : F) * (μ₂ : F)) := by
      simpa [TauCeti.det_diagGL, Fin.prod_univ_two, mul_inv_cancel_comm, μ₁', μ₂'] using congrArg (fun g : GL (Fin 2) F₀ ↦ (g.det : F₀)) hN_diag
    have hw_pos : 0 < realEmb w (N'.det : F₀) := NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hN_pos) w (IsTotallyReal.isReal w)
    rw [hdetN, hμ₂_eq, mul_neg, map_neg, map_mul, ← sq, map_neg, map_pow] at hw_pos; linarith [sq_nonneg (realEmb w (algebraMap F F₀ (μ₁ : F)))]
  have htrN : Matrix.trace N'.1 = algebraMap F F₀ ((μ₁ : F) + (μ₂ : F)) := by
    rw [← htr_conj σ_d, hN_diag, Matrix.trace_fin_two]; simp [μ₁', μ₂']
  have hβ_eq : (β : F₀) = 1 := by
    have htr := congrArg (fun g : GL (Fin 2) F₀ ↦ Matrix.trace g.1) hδN
    have htrR : Matrix.trace (N' * Matrix.GeneralLinearGroup.scalar (Fin 2) β).1 = (β : F₀) * Matrix.trace N'.1 := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [htr_conj δ, htrR] at htr
    have htrN_ne : Matrix.trace N'.1 ≠ 0 := by rw [htrN, ne_eq, map_eq_zero]; exact hμ_sum_ne
    exact mul_left_cancel₀ htrN_ne (by rw [mul_one, mul_comm]; exact htr.symm)
  have hδ_comm : δ * N' * δ⁻¹ = N' := by
    rw [hδN, show Matrix.GeneralLinearGroup.scalar (Fin 2) β = 1 from by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hβ_eq], mul_one]
  have hD_comm : D.1 * (TauCeti.diagGL ![μ₁', μ₂']).1 = (TauCeti.diagGL ![μ₁', μ₂']).1 * D.1 :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (by
      rw [show D * TauCeti.diagGL ![μ₁', μ₂'] * D⁻¹ = σ_d * (δ * N' * δ⁻¹) * σ_d⁻¹ by simp only [D, ← hN_diag]; group, hδ_comm, hN_diag]))
  have hμ'_ne : (μ₁' : F₀) ≠ (μ₂' : F₀) := fun h ↦ hμ_ne (Units.ext ((algebraMap F F₀).injective h))
  have hD01 : D.1 0 1 = 0 := by
    have h01 := congrFun (congrFun hD_comm 0) 1
    simp only [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h01
    exact (mul_eq_zero.mp (by linear_combination h01 : D.1 0 1 * ((μ₂' : F₀) - (μ₁' : F₀)) = 0)).resolve_right (sub_ne_zero.mpr hμ'_ne.symm)
  have hD10 : D.1 1 0 = 0 := by
    have h10 := congrFun (congrFun hD_comm 1) 0
    simp only [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h10
    exact (mul_eq_zero.mp (by linear_combination h10 : D.1 1 0 * ((μ₁' : F₀) - (μ₂' : F₀)) = 0)).resolve_right (sub_ne_zero.mpr hμ'_ne)
  refine ⟨hδ_comm, hD01, hD10, ?_⟩
  have hD_twist : quadSigmaGL2 F d D * TauCeti.diagGL ![a₁, a₂] * D⁻¹ = TauCeti.diagGL ![a₁, a₂] * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    rw [show quadSigmaGL2 F d D * TauCeti.diagGL ![a₁, a₂] * D⁻¹ = quadSigmaGL2 F d σ_d * (quadSigmaGL2 F d δ * γ * δ⁻¹) * σ_d⁻¹ from by
        dsimp [D, γ]; simp only [map_mul, map_inv, ← hdiag]; group, hα_eq,
      show quadSigmaGL2 F d σ_d * (γ * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * σ_d⁻¹ =
        (quadSigmaGL2 F d σ_d * γ) * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ_d⁻¹) from by group, ← scalar_inv_comm_qths F σ_d α, ← mul_assoc, hdiag]
  have hD_diag_mul := congrArg (fun g : GL (Fin 2) F₀ ↦ g.1) (mul_inv_eq_iff_eq_mul.mp hD_twist)
  have hD00_ne : D.1 0 0 ≠ 0 := fun h0 ↦ D.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, hD01]; ring)
  have hD11_ne : D.1 1 1 ≠ 0 := fun h0 ↦ D.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hD10, h0]; ring)
  have hσD00 : quadExtGalAut F d (D.1 0 0) = (α : F₀) * D.1 0 0 := by
    have h00 := congrFun (congrFun hD_diag_mul 0) 0
    simp only [Matrix.GeneralLinearGroup.coe_mul, TauCeti.diagGL_coe, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, Matrix.cons_val_zero, Matrix.scalar_apply, mul_zero, zero_mul, add_zero] at h00
    change quadExtGalAut F d (D.1 0 0) * (a₁ : F₀) = (a₁ : F₀) * (α : F₀) * D.1 0 0 at h00; exact mul_right_cancel₀ a₁.ne_zero (by linear_combination h00)
  have hσD11 : quadExtGalAut F d (D.1 1 1) = (α : F₀) * D.1 1 1 := by
    have h11 := congrFun (congrFun hD_diag_mul 1) 1
    simp only [Matrix.GeneralLinearGroup.coe_mul, TauCeti.diagGL_coe, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.scalar_apply, mul_zero, zero_mul, zero_add] at h11
    change quadExtGalAut F d (D.1 1 1) * (a₂ : F₀) = (a₂ : F₀) * (α : F₀) * D.1 1 1 at h11; exact mul_right_cancel₀ a₂.ne_zero (by linear_combination h11)
  obtain ⟨e, he⟩ := exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ
    (show quadExtGalAut F d (D.1 0 0 / D.1 1 1) = D.1 0 0 / D.1 1 1 by rw [map_div₀, hσD00, hσD11, mul_div_mul_left _ _ α.ne_zero])
  obtain ⟨hs_plus, h00, _, _, h11, _, ⟨du, hdu⟩⟩ := (mem_Gamma_iff P₀ (quadExtLevel F d 𝔫) c).mp s.1.out.2
  have htr_mem : D.1 0 0 + D.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F₀)⁰ F₀) := by
    have h1 : Matrix.trace D.1 = Matrix.trace δ.1 := by
      change Matrix.trace (σ_d.1 * δ.1 * σ_d⁻¹.1) = Matrix.trace δ.1
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
    rw [← Matrix.trace_fin_two, h1, Matrix.trace_fin_two]; exact Submodule.add_mem _ h00 h11
  obtain ⟨t_int, ht_int⟩ := (FractionalIdeal.mem_one_iff (S := (𝓞 F₀)⁰)).mp htr_mem
  have hdet_eq : D.1 0 0 * D.1 1 1 = ((du : 𝓞 F₀) : F₀) := by
    have hd_det : (D.det : F₀) = (δ.det : F₀) := by simp [D, mul_inv_cancel_comm]
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hD01, hD10, mul_zero, sub_zero] at hd_det; exact hd_det.trans (congrArg Units.val hdu).symm
  have hint : ∀ x : F₀, x ^ 2 - (t_int : F₀) * x + ((du : 𝓞 F₀) : F₀) = 0 → ∃ a : 𝓞 F₀, (a : F₀) = x := fun x hx ↦ by
    have hdeg1 : (Polynomial.C t_int * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial (𝓞 F₀)).degree := by
      rw [Polynomial.degree_X_pow]; exact (Polynomial.degree_C_mul_X_le t_int).trans_lt (WithBot.coe_lt_coe.mpr (by norm_num))
    have hdeg2 : (Polynomial.C (du : 𝓞 F₀)).degree < (Polynomial.X ^ 2 - Polynomial.C t_int * Polynomial.X).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]; exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by norm_num))
    exact (IsIntegrallyClosed.isIntegral_iff).mp ⟨Polynomial.X ^ 2 - Polynomial.C t_int * Polynomial.X + Polynomial.C (du : 𝓞 F₀),
      ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg2, by simpa using hx⟩
  obtain ⟨u₁₀, hu₁₀⟩ := hint (D.1 0 0) (by rw [show (t_int : F₀) = D.1 0 0 + D.1 1 1 from ht_int, ← hdet_eq]; ring)
  obtain ⟨u₂₀, hu₂₀⟩ := hint (D.1 1 1) (by rw [show (t_int : F₀) = D.1 0 0 + D.1 1 1 from ht_int, ← hdet_eq]; ring)
  have hprod : u₁₀ * u₂₀ = du := IsFractionRing.injective (𝓞 F₀) F₀ (by
    change ((u₁₀ * u₂₀ : 𝓞 F₀) : F₀) = ((du : 𝓞 F₀) : F₀); rw [show ((u₁₀ * u₂₀ : 𝓞 F₀) : F₀) = (u₁₀ : F₀) * (u₂₀ : F₀) from rfl, hu₁₀, hu₂₀, hdet_eq])
  let u₁ : (𝓞 F₀)ˣ := ⟨u₁₀, u₂₀ * ((du⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀), by rw [← mul_assoc, hprod]; simp, by rw [mul_comm _ u₁₀, ← mul_assoc, hprod]; simp⟩
  let u₂ : (𝓞 F₀)ˣ := ⟨u₂₀, u₁₀ * ((du⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀), by rw [← mul_assoc, mul_comm u₂₀ u₁₀, hprod]; simp, by rw [mul_comm _ u₂₀, ← mul_assoc, mul_comm u₂₀ u₁₀, hprod]; simp⟩
  have hu_div : (((u₁ / u₂ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) = D.1 0 0 / D.1 1 1 := (eq_div_iff hD11_ne).mpr (by
    rw [← hu₁₀, ← hu₂₀, ← map_mul]; change (algebraMap (𝓞 F₀) F₀) (((u₁ / u₂ : (𝓞 F₀)ˣ) : 𝓞 F₀) * (u₂ : 𝓞 F₀)) = (u₁₀ : F₀); rw [← Units.val_mul, div_mul_cancel])
  have hint_of_map : ∀ (x : F) (u : (𝓞 F₀)ˣ), algebraMap F F₀ x = ((u : 𝓞 F₀) : F₀) → ∃ a : 𝓞 F, (a : F) = x := fun x u hxu ↦ by
    obtain ⟨p, hp_monic, hp_eval⟩ := NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 F₀)
    exact ⟨⟨x, ⟨p, hp_monic, (algebraMap F F₀).injective (by
      rw [Polynomial.hom_eval₂, Subsingleton.elim ((algebraMap F F₀).comp (algebraMap ℤ F)) (algebraMap ℤ F₀), map_zero, hxu]; exact hp_eval)⟩⟩, rfl⟩
  obtain ⟨a_e, ha_e⟩ := hint_of_map e (u₁ / u₂) (he.trans hu_div.symm)
  obtain ⟨b_e, hb_e⟩ := hint_of_map e⁻¹ (u₂ / u₁) (by
    rw [map_inv₀, he, ← hu_div]
    exact (eq_inv_of_mul_eq_one_left (by
      change (((u₂ / u₁ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) * (((u₁ / u₂ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) = 1
      rw [← map_mul, ← Units.val_mul, ← inv_div u₁ u₂, inv_mul_cancel, Units.val_one, map_one])).symm)
  have he_ne : e ≠ 0 := fun h ↦ by rw [h, map_zero] at he; exact hD00_ne ((div_eq_zero_iff.mp he.symm).resolve_right hD11_ne)
  let ε : (𝓞 F)ˣ := ⟨a_e, b_e, IsFractionRing.injective (𝓞 F) F (by simp [ha_e, hb_e, he_ne]), IsFractionRing.injective (𝓞 F) F (by simp [ha_e, hb_e, he_ne])⟩
  refine ⟨⟨ε, NumberField.mem_totallyPositiveIntegerUnits.mpr ?_⟩, by rw [show ((ε : 𝓞 F) : F) = e from ha_e, he]⟩
  rw [NumberField.isTotallyPositive_iff]; intro τ _; let w := quadPlaceSection F d τ
  have hw_pos : 0 < realEmb w (D.1 0 0 * D.1 1 1) := by
    rw [hdet_eq, show ((du : 𝓞 F₀) : F₀) = (δ.det : F₀) from congrArg Units.val hdu]
    exact NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hs_plus) w (IsTotallyReal.isReal w)
  have hD11_r_ne : realEmb w (D.1 1 1) ≠ 0 := (map_ne_zero (realEmb w)).mpr hD11_ne
  change 0 < realEmb τ ((ε : 𝓞 F) : F)
  rw [← comap_quadPlaceSection F d τ, ← realEmb_algebraMap_comap_qths F w, show ((ε : 𝓞 F) : F) = e from ha_e, he, map_div₀,
    show realEmb w (D.1 0 0) / realEmb w (D.1 1 1) = realEmb w (D.1 0 0 * D.1 1 1) / (realEmb w (D.1 1 1)) ^ 2 by rw [map_mul]; field_simp [hD11_r_ne]]
  exact div_pos hw_pos (sq_pos_of_ne_zero hD11_r_ne)

/-- Injectivity of the log-ratio map on the twisted stabilizer `S` at split-hyperbolic `y`. -/
theorem quadStab_log_inj (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    {y : QuadTwistedQuot F d 𝔫} {σ_d : GL (Fin 2) (quadExtField F d)} {a₁ a₂ : (quadExtField F d)ˣ} {μ₁ μ₂ : Fˣ}
    (hμ_ne : μ₁ ≠ μ₂) (hdiag : quadSigmaGL2 F d σ_d * (QuadTwistedQuot.out F y).1 * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂])
    (ha₁ : algebraMap F (quadExtField F d) μ₁ = quadExtGalAut F d a₁ * a₁)
    (ha₂ : algebraMap F (quadExtField F d) μ₂ = quadExtGalAut F d a₂ * a₂) (τ₀ : InfinitePlace F) :
    Function.Injective (fun s : MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y ↦
      fun τ' : {τ : InfinitePlace F // τ ≠ τ₀} ↦ Real.log (realEmb (quadPlaceSection F d τ'.1)
        ((σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1))) := by
  let hom := fun s ↦ (quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s).2.2.2.choose
  have hspec (s) : algebraMap F (quadExtField F d) ((hom s).1 : F) = (σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1 :=
    (quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s).2.2.2.choose_spec
  have hval_emb (s) (τ : InfinitePlace F) : realEmb (quadPlaceSection F d τ) ((σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1) =
      realEmb τ ((hom s).1 : F) := by rw [← hspec s, realEmb_algebraMap_comap_qths, comap_quadPlaceSection]
  intro s₁ s₂ h
  have hs12 : hom s₁ = hom s₂ := by
    have hprod_eq (s) : Real.log (realEmb τ₀ (((hom s).1 : 𝓞 F) : F)) =
        -∑ τ' : {τ // τ ≠ τ₀}, Real.log (realEmb (quadPlaceSection F d τ'.1) ((σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1)) := by
      have hs0 := sum_log_tpUnit_qths F (hom s); rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀] at hs0; simp_rw [hval_emb]; linarith
    ext1; apply Units.ext; apply IsFractionRing.injective (𝓞 F) F; apply (realEmb τ₀).injective
    rw [← Real.exp_log (tp_pos_qths F (hom s₁) τ₀), ← Real.exp_log (tp_pos_qths F (hom s₂) τ₀), hprod_eq s₁, hprod_eq s₂, congrArg (fun f ↦ -∑ τ', f τ') h]
  have hratio : (σ_d * s₁.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s₁.1.out.1 * σ_d⁻¹).1 1 1 =
      (σ_d * s₂.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s₂.1.out.1 * σ_d⁻¹).1 1 1 := by rw [← hspec s₁, ← hspec s₂, hs12]
  have hd1 := quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s₁
  have hd2 := quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s₂
  have h11_ne (s : MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y) : (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1 ≠ 0 := fun h0 ↦ by
    have h' := hspec s; rw [h0, div_zero, map_eq_zero] at h'; exact (hom s).1.ne_zero (IsFractionRing.injective (𝓞 F) F (by simp at h'))
  let α : (quadExtField F d)ˣ := Units.mk0 ((σ_d * s₁.1.out.1 * σ_d⁻¹).1 1 1 / (σ_d * s₂.1.out.1 * σ_d⁻¹).1 1 1) (div_ne_zero (h11_ne s₁) (h11_ne s₂))
  have hds : σ_d * s₁.1.out.1 * σ_d⁻¹ = (σ_d * s₂.1.out.1 * σ_d⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    set d₁ := σ_d * s₁.1.out.1 * σ_d⁻¹; set d₂ := σ_d * s₂.1.out.1 * σ_d⁻¹
    have hmul (i j : Fin 2) : (d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 i j = d₂.1 i j * (α : quadExtField F d) := by
      rw [Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.diagonal_apply_eq]
    apply Units.ext; apply Matrix.ext; intro i j; rw [hmul i j]; revert i j
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · dsimp only [d₁, d₂, α, Units.val_mk0]; rw [mul_div_assoc', eq_div_iff (h11_ne s₂)]; exact (div_eq_div_iff (h11_ne s₁) (h11_ne s₂)).mp hratio
    · rw [show d₁.1 0 1 = 0 from hd1.2.1, show d₂.1 0 1 = 0 from hd2.2.1, zero_mul]
    · rw [show d₁.1 1 0 = 0 from hd1.2.2.1, show d₂.1 1 0 = 0 from hd2.2.2.1, zero_mul]
    · dsimp only [d₁, d₂, α, Units.val_mk0]; rw [mul_div_cancel₀ _ (h11_ne s₂)]
  have hs_sc : s₂.1.out.1⁻¹ * s₁.1.out.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    rw [show s₂.1.out.1⁻¹ * s₁.1.out.1 = σ_d⁻¹ * ((σ_d * s₂.1.out.1 * σ_d⁻¹)⁻¹ * (σ_d * s₁.1.out.1 * σ_d⁻¹)) * σ_d by group, hds,
      show σ_d⁻¹ * ((σ_d * s₂.1.out.1 * σ_d⁻¹)⁻¹ * ((σ_d * s₂.1.out.1 * σ_d⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α)) * σ_d =
        σ_d⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ_d by group, scalar_inv_comm_qths F σ_d α, mul_assoc, inv_mul_cancel, mul_one]
  have hmem : s₂.1.out.1⁻¹ * s₁.1.out.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := by
    refine ⟨⟨α, hs_sc.symm⟩, ?_⟩; obtain ⟨_, u₁, hu₁, hu₁_eq⟩ := s₁.1.out.2; obtain ⟨_, u₂, hu₂, hu₂_eq⟩ := s₂.1.out.2
    have hcomm : componentRep P₀ c * diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) = diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) * componentRep P₀ c := by
      rw [hs_sc]; apply Units.ext; apply Matrix.ext; intro i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    have hconj : componentRep P₀ c * (u₂⁻¹ * u₁) * (componentRep P₀ c)⁻¹ = diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) := by
      simp only [map_mul, map_inv, ← hu₁_eq, ← hu₂_eq, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; group
    have hdu := mul_left_cancel (a := componentRep P₀ c) (hcomm.trans (by
      rw [← hconj, show componentRep P₀ c * (u₂⁻¹ * u₁) * (componentRep P₀ c)⁻¹ * componentRep P₀ c = componentRep P₀ c * (u₂⁻¹ * u₁) by group]))
    show diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) ∈ K1 (quadExtLevel F d 𝔫); rw [hdu]; exact (K1 (quadExtLevel F d 𝔫)).mul_mem ((K1 _).inv_mem hu₂) hu₁
  apply Subtype.ext; rw [← QuotientGroup.out_eq' s₁.1, ← QuotientGroup.out_eq' s₂.1]
  exact (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hmem)).symm

/-- Measurable fundamental domain `D' ⊆ ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ)` for the twisted
stabilizer `S` with `0 < volume D' < ⊤` and exact multiplicity-1 tiling under the log-ratio map. -/
theorem exists_quadStab_fundDomain (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    {y : QuadTwistedQuot F d 𝔫} {σ_d : GL (Fin 2) (quadExtField F d)} {a₁ a₂ : (quadExtField F d)ˣ} {μ₁ μ₂ : Fˣ}
    (hμ_ne : μ₁ ≠ μ₂) (hdiag : quadSigmaGL2 F d σ_d * (QuadTwistedQuot.out F y).1 * σ_d⁻¹ = TauCeti.diagGL ![a₁, a₂])
    (ha₁ : algebraMap F (quadExtField F d) μ₁ = quadExtGalAut F d a₁ * a₁)
    (ha₂ : algebraMap F (quadExtField F d) μ₂ = quadExtGalAut F d a₂ * a₂) (τ₀ : InfinitePlace F) :
    let S := MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y
    let V' := {τ : InfinitePlace F // τ ≠ τ₀} → ℝ
    let l : S → V' := fun s τ' ↦ Real.log (realEmb (quadPlaceSection F d τ'.1)
      ((σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1))
    ∃ D' : Set V', MeasurableSet D' ∧ 0 < volume D' ∧ volume D' < ⊤ ∧
      ∀ x : V', ∑' s : S, D'.indicator (1 : V' → ℝ≥0∞) (x + l s) = 1 := by
  classical
  intro S V' l; let hom := fun s ↦ (quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s).2.2.2.choose
  have hspec (s) : algebraMap F (quadExtField F d) ((hom s).1 : F) = (σ_d * s.1.out.1 * σ_d⁻¹).1 0 0 / (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1 :=
    (quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s).2.2.2.choose_spec
  have hl_eq (s) (τ') : l s τ' = Real.log (realEmb τ'.1 ((hom s).1 : F)) := by dsimp only [l]; rw [← hspec s, realEmb_algebraMap_comap_qths, comap_quadPlaceSection]
  have hl_add (s₁ s₂ : S) : l (s₁ * s₂) = l s₁ + l s₂ := by
    have hq : QuotientGroup.mk (s := (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (Gamma P₀ (quadExtLevel F d 𝔫) c)) (s₁.1.out * s₂.1.out) = (s₁ * s₂).1 := by
      change QuotientGroup.mk (s := _) s₁.1.out * QuotientGroup.mk (s := _) s₂.1.out = s₁.1 * s₂.1; rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (Gamma P₀ (quadExtLevel F d 𝔫) c)) (s₁.1.out * s₂.1.out)
    rw [hq] at ha; obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp a.2
    let d₁ := σ_d * s₁.1.out.1 * σ_d⁻¹; let d₂ := σ_d * s₂.1.out.1 * σ_d⁻¹
    have hd_mul : σ_d * (s₁ * s₂).1.out.1 * σ_d⁻¹ = d₁ * d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
      rw [show (s₁ * s₂).1.out.1 = s₁.1.out.1 * s₂.1.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α from by
          simpa [← hα] using congrArg (fun x : Gamma P₀ (quadExtLevel F d 𝔫) c ↦ x.1) ha,
        show σ_d * (s₁.1.out.1 * s₂.1.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * σ_d⁻¹ =
          σ_d * s₁.1.out.1 * s₂.1.out.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ_d⁻¹) by simp only [mul_assoc], ← scalar_inv_comm_qths F σ_d α]
      dsimp [d₁, d₂]; group
    have h1 := quadStab_diag_spec F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ s₁
    have h11_ne (s : S) : (σ_d * s.1.out.1 * σ_d⁻¹).1 1 1 ≠ 0 := fun h0 ↦ by
      have h' := hspec s; rw [h0, div_zero, map_eq_zero] at h'; exact (hom s).1.ne_zero (IsFractionRing.injective (𝓞 F) F (by simp at h'))
    have h00 : (d₁ * d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 0 0 = d₁.1 0 0 * d₂.1 0 0 * α := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, show d₁.1 0 1 = 0 from h1.2.1, Matrix.GeneralLinearGroup.coe_scalar]
    have h11 : (d₁ * d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 1 1 = d₁.1 1 1 * d₂.1 1 1 * α := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, show d₁.1 1 0 = 0 from h1.2.2.1, Matrix.GeneralLinearGroup.coe_scalar]
    have hhom_mul : ((hom (s₁ * s₂)).1 : F) = ((hom s₁).1 : F) * ((hom s₂).1 : F) := (algebraMap F (quadExtField F d)).injective (by
      rw [map_mul, hspec, hspec, hspec, hd_mul, h00, h11]; dsimp only [d₁, d₂]; field_simp [α.ne_zero, h11_ne s₁, h11_ne s₂])
    ext τ'; rw [Pi.add_apply, hl_eq, hl_eq, hl_eq, hhom_mul, map_mul, Real.log_mul (tp_pos_qths F _ _).ne' (tp_pos_qths F _ _).ne']
  obtain ⟨M, hM_ne, hM_sub⟩ := exists_ideal_subset_range_quadStab F P₀ 𝔫 c hdiag
  have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM_ne
  let qMap : NumberField.totallyPositiveIntegerUnits (K := F) → 𝓞 F ⧸ M := fun ε ↦ Ideal.Quotient.mk M (ε.1 : 𝓞 F)
  have : Fintype (Set.range qMap) := Fintype.ofFinite _; choose rep hrep using fun q : Set.range qMap ↦ q.2
  obtain ⟨c_box, hc_pos, hc_le, hfund⟩ := exists_totallyPositiveUnit_compact_fundDomain (F := F); let g := Fintype.card (InfinitePlace F)
  let R_box : ℝ := -((g - 1 : ℕ) : ℝ) * Real.log c_box + |Real.log c_box| +
    Finset.univ.sup' Finset.univ_nonempty (fun q : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q).1 : F))|)
  have hg_nonneg : 0 ≤ -((g - 1 : ℕ) : ℝ) * Real.log c_box := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.log_nonpos hc_pos.le hc_le)
  have hR0 : 0 ≤ R_box := by
    have h2' : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun q : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q).1 : F))|) :=
      (Finset.le_sup' _ (Finset.mem_univ ⟨qMap 1, Set.mem_range_self 1⟩)).trans' (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith [abs_nonneg (Real.log c_box)]
  let K_V : Set V' := Set.univ.pi fun _ ↦ Set.Icc (-R_box) R_box; have hK_closed : IsClosed K_V := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hK_vol : volume K_V < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hcover : ∀ x : V', ∃ s : S, x + l s ∈ K_V := fun x ↦ by
    let yv : InfinitePlace F → ℝ := fun τ ↦ Real.exp (if h : τ = τ₀ then -∑ τ' : {τ // τ ≠ τ₀}, x τ' else x ⟨τ, h⟩)
    obtain ⟨ε, hε, hε_box⟩ := hfund yv (fun _ ↦ Real.exp_pos _) (by
      rw [← Real.exp_sum, Real.exp_eq_one_iff, Fintype.sum_eq_add_sum_subtype_ne _ τ₀, dite_eq_left rfl, Finset.sum_congr rfl fun (τ' : {τ // τ ≠ τ₀}) _ ↦ dite_eq_right τ'.2]; ring)
    let q : Set.range qMap := ⟨qMap ⟨ε, hε⟩, Set.mem_range_self _⟩; let η := rep q; let δ : NumberField.totallyPositiveIntegerUnits (K := F) := ⟨ε, hε⟩ * η⁻¹
    have hsub : (δ.1 : 𝓞 F) - 1 ∈ M := (by simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, sub_mul]; rw [← Units.val_mul, Units.mul_inv] :
      (δ.1 : 𝓞 F) - 1 = ((ε : 𝓞 F) - (η.1 : 𝓞 F)) * ((η.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) ▸ M.mul_mem_right _ (Ideal.Quotient.eq.mp (hrep q).symm)
    obtain ⟨s, hs⟩ := hM_sub δ hsub; refine ⟨s, fun τ' _ ↦ ?_⟩; have hpos_η := tp_pos_qths F η τ'.1; have hpos_ε := tp_pos_qths F ⟨ε, hε⟩ τ'.1
    have hlog_eq : x τ' + l s τ' = Real.log (realEmb τ'.1 (ε : F) * yv τ'.1) - Real.log (realEmb τ'.1 ((η.1 : 𝓞 F) : F)) := by
      dsimp only [l]; rw [hs, realEmb_algebraMap_comap_qths, comap_quadPlaceSection]
      rw [show ((δ.1 : 𝓞 F) : F) = (ε : F) * ((η.1 : 𝓞 F) : F)⁻¹ from by simp [δ], map_mul, map_inv₀,
        Real.log_mul hpos_ε.ne' (inv_ne_zero hpos_η.ne'), Real.log_inv, Real.log_mul hpos_ε.ne' (Real.exp_pos _).ne']; simp [τ'.2]; ring
    have hlog_hi : Real.log (realEmb τ'.1 (ε : F) * yv τ'.1) ≤ -((g - 1 : ℕ) : ℝ) * Real.log c_box :=
      (Real.log_le_log (mul_pos hpos_ε (Real.exp_pos _)) (hε_box τ'.1).2).trans_eq (by
        rw [Real.log_zpow, Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one])
    have hη_le : |Real.log (realEmb τ'.1 ((η.1 : 𝓞 F) : F))| ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun q' : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q').1 : F))|) :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ τ'.1)).trans (Finset.le_sup' (fun q' : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q').1 : F))|) (Finset.mem_univ q))
    change (x τ' + l s τ') ∈ Set.Icc (-R_box) R_box; rw [hlog_eq, Set.mem_Icc]; dsimp only [R_box]
    constructor <;> linarith [hg_nonneg, Real.log_le_log hc_pos (hε_box τ'.1).1, neg_le_abs (Real.log c_box), le_abs_self (Real.log c_box), abs_le.mp hη_le, Real.log_nonpos hc_pos.le hc_le]
  have hfin : ∀ x : V', {s : S | x + l s ∈ K_V}.Finite := fun x ↦ by
    let B : ℝ := (Fintype.card {τ // τ ≠ τ₀} : ℝ) * R_box + R_box + ∑ τ', |x τ'|
    have hinj : Function.Injective (fun s : S ↦ ((hom s).1 : F)) := fun s₁ s₂ h ↦
      quadStab_log_inj F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ τ₀ (funext fun τ' ↦ by change l s₁ τ' = l s₂ τ'; dsimp only at h; rw [hl_eq, hl_eq, h])
    refine ((NumberField.Embeddings.finite_of_norm_le F ℂ (Real.exp B)).preimage hinj.injOn).subset fun s hs ↦ ⟨NumberField.RingOfIntegers.isIntegral_coe _, fun φ ↦ ?_⟩
    let τ := InfinitePlace.mk φ; have hpos := tp_pos_qths F (hom s) τ
    have hφ_eq : φ ((hom s).1 : F) = (realEmb τ ((hom s).1 : F) : ℂ) := by
      simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using (congrFun (congrArg DFunLike.coe (InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ))) ((hom s).1 : F)).symm
    rw [hφ_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le]; refine (Real.exp_le_exp.mpr ?_).trans_eq' (Real.exp_log hpos)
    have hsub (τ' : {τ // τ ≠ τ₀}) : |l s τ'| ≤ R_box + |x τ'| := by
      rw [show l s τ' = (x + l s) τ' - x τ' from (add_sub_cancel_left (x τ') (l s τ')).symm]; exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hs τ' trivial)) le_rfl)
    by_cases hτ : τ = τ₀
    · have hsum_log := sum_log_tpUnit_qths F (hom s); rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀] at hsum_log
      rw [show Real.log (realEmb τ ((hom s).1 : F)) = -∑ τ' : {τ // τ ≠ τ₀}, l s τ' by rw [hτ]; simp_rw [hl_eq]; linarith]
      refine le_trans ((neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)) ((Finset.sum_le_sum fun τ' _ ↦ hsub τ').trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [B]; linarith
    · rw [← hl_eq s ⟨τ, hτ⟩]; exact (le_abs_self _).trans ((hsub ⟨τ, hτ⟩).trans (by
        linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card {τ // τ ≠ τ₀})) hR0, Finset.single_le_sum (fun τ' _ ↦ abs_nonneg (x τ')) (Finset.mem_univ ⟨τ, hτ⟩)]))
  let e' := Fintype.equivFin {τ : InfinitePlace F // τ ≠ τ₀}; let D' : Set V' := K_V ∩ ⋂ s : {s : S // posLex_qths e' (-l s)}, {v : V' | v + l s.1 ∉ K_V}
  have hl_inj : Function.Injective l := quadStab_log_inj F h2 hσ P₀ 𝔫 c hμ_ne hdiag ha₁ ha₂ τ₀
  have hS_cnt : Countable S := have : Countable (PGammaAt (K1 (quadExtLevel F d 𝔫)) (componentRep P₀ c)) := countable_PGammaAt _ _
    Function.Injective.countable ((projGammaEquivPGammaAt P₀ (quadExtLevel F d 𝔫) c).injective.comp Subtype.coe_injective)
  have hD'_meas : MeasurableSet D' := hK_closed.measurableSet.inter (MeasurableSet.iInter fun s ↦ (hK_closed.preimage (continuous_id.add continuous_const)).isOpen_compl.measurableSet)
  have hcov : ∀ x : V', ∑' s : S, D'.indicator (1 : V' → ℝ≥0∞) (x + l s) = 1 := fun x ↦ by
    have hmin : ∀ (T : Finset V'), T.Nonempty → ∃ v₀ ∈ T, ∀ v ∈ T, v ≠ v₀ → posLex_qths e' (v - v₀) := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; simp at h
      | @insert a T ha ih =>
        intro _; rcases T.eq_empty_or_nonempty with rfl | hT; · exact ⟨a, Finset.mem_singleton_self a, fun v hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne⟩
        obtain ⟨b, hbT, hb_min⟩ := ih hT; rcases posLex_trichotomy_qths e' (a - b) with ⟨h0, _⟩ | ⟨hab, _⟩ | ⟨hba, _, _⟩
        · exact absurd (sub_eq_zero.mp h0) (fun h ↦ ha (h ▸ hbT))
        · exact ⟨b, Finset.mem_insert_of_mem hbT, fun v hv hvb ↦ (Finset.mem_insert.mp hv).elim (· ▸ hab) (hb_min v · hvb)⟩
        · refine ⟨a, Finset.mem_insert_self a T, fun v hv hva ↦ ?_⟩; rcases Finset.mem_insert.mp hv with rfl | hvT; · exact absurd rfl hva
          rcases eq_or_ne v b with rfl | hvb; · simpa [neg_sub] using hba
          · exact (sub_add_sub_cancel v b a) ▸ posLex_add_qths e' (hb_min v hvT hvb) (by simpa [neg_sub] using hba)
    obtain ⟨v₀, hv₀, hv₀_min⟩ := hmin ((hfin x).toFinset.image fun s ↦ x + l s) (let ⟨s, hs⟩ := hcover x; ⟨x + l s, Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.mpr hs)⟩)
    obtain ⟨s₀, hs₀_mem, rfl⟩ := Finset.mem_image.mp hv₀; have hs₀K : x + l s₀ ∈ K_V := (hfin x).mem_toFinset.mp hs₀_mem
    have hs_diff (s₁ s₂ : S) : l s₁ - l s₂ = l (s₂⁻¹ * s₁) := by symm; rw [eq_sub_iff_add_eq', ← hl_add, mul_inv_cancel_left]
    have hl1 : l 1 = 0 := by ext τ'; have h1 := congrFun (hl_add 1 1) τ'; rw [mul_one] at h1; change l 1 τ' = l 1 τ' + l 1 τ' at h1; change l 1 τ' = (0 : ℝ); linarith
    have hs₀D : x + l s₀ ∈ D' := ⟨hs₀K, Set.mem_iInter.mpr fun ⟨s, hs⟩ hK ↦ by
      have hmem : x + l (s₀ * s) ∈ K_V := by simpa [hl_add, add_assoc] using hK
      have hne1 : s ≠ 1 := fun h1 ↦ by rw [h1, hl1, neg_zero] at hs; obtain ⟨i, _, hi⟩ := hs; exact lt_irrefl (0 : ℝ) hi
      have hpos := hv₀_min _ (Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.mpr hmem)) fun heq ↦ hne1 (mul_left_cancel (a := s₀) (by rw [mul_one]; exact hl_inj (add_left_cancel heq)))
      rw [show (x + l (s₀ * s)) - (x + l s₀) = l s by rw [hl_add]; abel] at hpos
      exact (posLex_trichotomy_qths e' (l s)).elim (fun h ↦ hne1 (hl_inj (h.1.trans hl1.symm))) (·.elim (·.2.1 hs) (·.2.1 hpos))⟩
    rw [tsum_eq_single s₀]; · simp [hs₀D]
    · intro s₁ hs₁; rw [Set.indicator_of_notMem]; intro hs₁D
      have hpos := hv₀_min (x + l s₁) (Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.mpr hs₁D.1)) fun h ↦ hs₁ (hl_inj (add_left_cancel h))
      rw [show (x + l s₁) - (x + l s₀) = -l (s₁⁻¹ * s₀) by rw [← hs_diff s₀ s₁]; abel] at hpos
      exact (Set.mem_iInter.mp hs₁D.2 ⟨s₁⁻¹ * s₀, hpos⟩) (by simpa [← hl_add, mul_inv_cancel_left, add_assoc] using hs₀K)
  have hD'_pos : 0 < volume D' := by
    by_contra h0; have hvol0 : volume D' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have h1 : (∫⁻ _ : V', (1 : ℝ≥0∞)) = 0 := by
      calc (∫⁻ x : V', (1 : ℝ≥0∞)) = ∫⁻ x : V', ∑' s : S, D'.indicator (1 : V' → ℝ≥0∞) (x + l s) := lintegral_congr fun x ↦ (hcov x).symm
        _ = ∑' s : S, ∫⁻ x : V', D'.indicator (1 : V' → ℝ≥0∞) (x + l s) := lintegral_tsum fun s ↦ ((measurable_one.indicator hD'_meas).comp (measurable_id.add_const (l s))).aemeasurable
        _ = ∑' _ : S, volume D' := tsum_congr fun s ↦ by rw [lintegral_add_right_eq_self (fun t ↦ D'.indicator (1 : V' → ℝ≥0∞) t) (l s), lintegral_indicator_one hD'_meas]
        _ = 0 := by simp [hvol0]
    have hpos : 0 < ∫⁻ _ : V', (1 : ℝ≥0∞) := by rw [lintegral_one]; exact isOpen_univ.measure_pos volume Set.univ_nonempty
    exact hpos.ne' h1
  exact ⟨D', hD'_meas, hD'_pos, (measure_mono Set.inter_subset_left).trans_lt hK_vol, hcov⟩

end Lib.HilbertGalois
