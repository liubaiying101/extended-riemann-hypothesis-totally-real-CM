module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.NumberTheory.HilbertModular.PolarizationLattice
import Lib.Shimura.ComplexTheta.AppellHumbertData
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Complex RM period lattices `L_{P, τ} = 𝓞_F τ + P⁻¹ 𝔡⁻¹`

Constructs the ambient complex space `V_F = (InfinitePlace F → ℂ)`, period map `rmPeriodMap τ`,
RM lattice `rmLattice P τ`, and proves injectivity, discreteness, and full-rank `ℤ`-lattice
structure (`IsZLattice ℝ`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.RMModuli

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Ambient finite-dimensional complex space `V_F := (InfinitePlace F → ℂ) ≃ F ⊗_ℚ ℂ`. -/
abbrev RMComplexSpace (F : Type) [Field F] [NumberField F] : Type :=
  InfinitePlace F → ℂ

/-- Period map `(x, y) ↦ (realEmb w x · τ_w + realEmb w y)_w` from `F²` into `V_F`. -/
def rmPeriodMap (τ : HilbertHalfSpace F) : (Fin 2 → F) →ₗ[ℤ] RMComplexSpace F where
  toFun v w := (realEmb w (v 0) : ℂ) * (τ w : ℂ) + (realEmb w (v 1) : ℂ)
  map_add' u v := by
    ext w
    simp only [Pi.add_apply, map_add, Complex.ofReal_add]
    ring
  map_smul' n v := by
    ext w
    simp only [Pi.smul_apply, zsmul_eq_mul, RingHom.id_apply, map_mul, map_intCast,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    ring

/-- The complex RM period lattice `L_{P, τ} = 𝓞_F τ + P⁻¹ 𝔡⁻¹ ⊆ V_F`. -/
def rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F) :
    Submodule ℤ (RMComplexSpace F) :=
  Submodule.map (rmPeriodMap τ)
    ((polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ)

/-- First real coordinate `x_w(z) = Im(z_w) / Im(τ_w)` along the basis `{τ_w, 1}` of `ℂ`. -/
def rmCoordX (τ : HilbertHalfSpace F) (w : InfinitePlace F) (z : RMComplexSpace F) : ℝ :=
  (z w).im / (τ w).im

/-- Second real coordinate `y_w(z) = Re(z_w) - x_w(z) Re(τ_w)` along `{τ_w, 1}`. -/
def rmCoordY (τ : HilbertHalfSpace F) (w : InfinitePlace F) (z : RMComplexSpace F) : ℝ :=
  (z w).re - rmCoordX τ w z * (τ w).re

/-- Abstract level-`N` torsion group `L_P / N L_P` (independent of `τ ∈ ℍ^F`). -/
abbrev rmLevelTorsion (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (N : ℕ) : Type :=
  polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F) ⧸
    (N • (⊤ : Submodule ℤ (polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F))))

/-- Sum of real embeddings equals the rational trace for a totally real number field. -/
theorem sum_realEmb_eq_trace (x : F) :
    ∑ w : InfinitePlace F, realEmb w x = (Algebra.trace ℚ F x : ℝ) := by
  have h : ((∑ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.trace ℚ F x : ℚ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F x),
      trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x),
      ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.sum_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

private theorem prod_realEmb_eq_norm (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x),
      Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

private theorem eq_zero_of_isIntegral_norm_lt_one {x : F} (hx : IsIntegral ℤ x)
    (h_lt : ∀ w : InfinitePlace F, |realEmb w x| < 1) : x = 0 := by
  classical
  by_contra hx0
  let x' : 𝓞 F := ⟨x, hx⟩
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
    have hne : Algebra.norm ℤ x' ≠ 0 :=
      (Algebra.norm_ne_zero_iff_of_basis (RingOfIntegers.basis F)).mpr fun h ↦
        hx0 (congrArg Subtype.val h)
    have hq : Algebra.norm ℚ x = (Algebra.norm ℤ x' : ℚ) := (Algebra.coe_norm_int x').symm
    rw [hq, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hle_nn : ∏ w ∈ Finset.univ.erase w₀, ‖realEmb w x‖₊ ≤ 1 :=
    Finset.prod_le_one fun w _ ↦ NNReal.coe_le_one.mp (by simpa [Real.norm_eq_abs] using (h_lt w).le)
  have hle : ∏ w ∈ Finset.univ.erase w₀, |realEmb w x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle_nn
  have hnn : 0 ≤ ∏ w ∈ Finset.univ.erase w₀, |realEmb w x| :=
    Finset.prod_nonneg fun w _ ↦ abs_nonneg _
  have hprod : |(Algebra.norm ℚ x : ℝ)| < 1 := by
    rw [← prod_realEmb_eq_norm, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    nlinarith [h_lt w₀, abs_nonneg (realEmb w₀ x)]
  linarith

/-- On period vectors `rmPeriodMap τ v`, `rmCoordX` and `rmCoordY` recover `v 0` and `v 1`. -/
theorem rmCoord_rmPeriodMap (τ : HilbertHalfSpace F) (v : Fin 2 → F) (w : InfinitePlace F) :
    rmCoordX τ w (rmPeriodMap τ v) = realEmb w (v 0) ∧
      rmCoordY τ w (rmPeriodMap τ v) = realEmb w (v 1) := by
  have him : (τ w).im ≠ 0 := (τ w).im_pos.ne'
  exact ⟨by simp [rmCoordX, rmPeriodMap, mul_div_cancel_right₀ _ him],
    by simp [rmCoordY, rmCoordX, rmPeriodMap, mul_div_cancel_right₀ _ him]⟩

/-- For a totally real field `F`, `rmPeriodMap τ` is injective. -/
theorem rmPeriodMap_injective (τ : HilbertHalfSpace F) :
    Function.Injective (rmPeriodMap τ) := by
  intro u v h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h0 := (rmCoord_rmPeriodMap τ u w).1.symm.trans
    ((congrArg (rmCoordX τ w) h).trans (rmCoord_rmPeriodMap τ v w).1)
  have h1 := (rmCoord_rmPeriodMap τ u w).2.symm.trans
    ((congrArg (rmCoordY τ w) h).trans (rmCoord_rmPeriodMap τ v w).2)
  ext i; fin_cases i <;> exact (realEmb w).injective (by assumption)

/-- `rmLattice P τ` is discrete in `V_F`. -/
theorem rmLattice_discrete (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F) :
    DiscreteTopology (rmLattice P τ) := by
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ?_
  obtain ⟨a, ha0, ha⟩ :=
    ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1).isFractional
  let M : ℝ := 1 + ∑ w : InfinitePlace F, |realEmb w (a : F)|
  have hM : 0 < M := by positivity
  let U : Set (RMComplexSpace F) := ⋂ w : InfinitePlace F,
    {z | |rmCoordX τ w z| < 1} ∩ {z | |rmCoordY τ w z| < M⁻¹}
  have hX (w) : Continuous (rmCoordX τ w) :=
    (Complex.continuous_im.comp (continuous_apply w)).div_const _
  have hY (w) : Continuous (rmCoordY τ w) :=
    (Complex.continuous_re.comp (continuous_apply w)).sub ((hX w).mul continuous_const)
  refine ⟨U, isOpen_iInter_of_finite fun w ↦ (isOpen_lt (hX w).abs continuous_const).inter
    (isOpen_lt (hY w).abs continuous_const), ?_⟩
  ext ⟨z, hz⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
  refine ⟨fun hzU ↦ ?_, fun h0 ↦ h0 ▸ Set.mem_iInter.mpr fun w ↦ by simp [rmCoordX, rmCoordY, hM]⟩
  obtain ⟨v, hv, rfl⟩ := hz
  have hmem := Set.mem_iInter.mp hzU
  have hv0 : v 0 = 0 := eq_zero_of_isIntegral_norm_lt_one
    (by obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (mem_polarizationLattice.mp hv).1
        exact hb ▸ b.2)
    fun w ↦ by simpa [(rmCoord_rmPeriodMap τ v w).1] using (hmem w).1
  have hav1 : (a : F) * v 1 = 0 := by
    obtain ⟨b, hb⟩ := ha _ (mem_polarizationLattice.mp hv).2
    have hb' : IsIntegral ℤ ((a : F) * v 1) := by
      rw [← Algebra.smul_def, ← hb]; exact b.2
    refine eq_zero_of_isIntegral_norm_lt_one hb' fun w ↦ ?_
    have hle : |realEmb w (a : F)| ≤ M := by
      have := Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (a : F))) (Finset.mem_univ w)
      linarith
    have hy : |realEmb w (v 1)| < M⁻¹ := by
      simpa [(rmCoord_rmPeriodMap τ v w).2] using (hmem w).2
    rw [map_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hy hM).trans_eq (mul_inv_cancel₀ hM.ne'))
  have haF : (a : F) ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff (R := 𝓞 F) (A := F)).not.mpr (nonZeroDivisors.ne_zero ha0)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hav1).resolve_left haF
  have hv0' : v = 0 := by ext i; fin_cases i <;> assumption
  simp [hv0']

/-- `rmLattice P τ` is a full-rank `ℤ`-lattice (`IsZLattice ℝ`) in `V_F`. -/
theorem rmLattice_isZLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F) :
    haveI := rmLattice_discrete P τ; IsZLattice ℝ (rmLattice P τ) := by
  have := rmLattice_discrete P τ
  refine ⟨Submodule.eq_top_of_finrank_eq ?_⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ (rmLattice P τ : Set (RMComplexSpace F))) =
      Module.finrank ℤ (rmLattice P τ) := by
    have hs := Real.finrank_eq_int_finrank_of_discrete (E := RMComplexSpace F)
      (s := (rmLattice P τ : Set (RMComplexSpace F)))
      (by rw [Submodule.span_eq]; exact rmLattice_discrete P τ)
    rwa [Set.finrank, Set.finrank,
      (LinearEquiv.ofEq _ _ (Submodule.span_eq (rmLattice P τ))).finrank_eq] at hs
  have heq : (polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ ≃ₗ[ℤ]
      rmLattice P τ :=
    Submodule.equivMapOfInjective (rmPeriodMap τ) (rmPeriodMap_injective τ) _
  have h2 : Module.finrank ℤ (rmLattice P τ) = 2 * Module.finrank ℚ F := by
    rw [← heq.finrank_eq]; exact finrank_int_polarizationLattice P.ne_zero
  have h3 : Module.finrank ℝ (RMComplexSpace F) = 2 * Module.finrank ℚ F := by
    classical
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm, NumberField.IsTotallyReal.finrank, nrRealPlaces]
    have hc : Fintype.card (InfinitePlace F) = Fintype.card {w : InfinitePlace F // w.IsReal} :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun w ↦ IsTotallyReal.isReal w).symm
    convert congrArg (2 * ·) hc
  rw [h1, h2, h3]

end Lib.HilbertModularForms.Geometry.RMModuli
