module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.FiniteDim.Sturm
import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Siegel-domain Hecke coefficient bound `‖c(𝔪, f)‖ ≤ C · (N 𝔪)^{k/2}`

Direct corollary of `exists_finite_siegel_cover`, `exists_global_weightedNorm_bound` (`Sturm.lean`),
and `norm_fourierCoeff_le_of_weightedNorm_le` at `s = 1` (`Bound.lean`), establishing
`HilbertNewformProp.siegel_coeff_bound` (`Interface/HilbertNewforms.lean`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every cusp form `f ∈ S_k(K₁(𝔫))` has vanishing constant Fourier coefficient at every cusp
representative `h ∈ GL₂(𝔸ᶠ)`. -/
theorem fourierCoeff_zero_eq_zero_of_mem_CuspForms {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    fourierCoeff (cuspPeriodIdeal 𝔫 h) (fun z ↦ f z h) 0 = 0 := by
  classical
  have hfM : f ∈ ModularForms k (K1 𝔫) := CuspForms_le_ModularForms k (K1 𝔫) hf
  have hhol : IsHolomorphic (fun z ↦ f z h) := hfM.1.2 h
  have hper : IsPeriodic (cuspPeriodIdeal 𝔫 h) (fun z ↦ f z h) := isPeriodic_at_cusp hfM h
  have ht : Filter.Tendsto (fun z ↦ f z h) atImInfty (nhds 0) := hf.2 h
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨S, hS, hSε⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp ht ε hε)
  obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
  choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
  let y : InfinitePlace F → ℝ := fun _ ↦ max 1 (Finset.univ.sup' Finset.univ_nonempty m)
  have hy : ∀ w, 0 < y w := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [fourierCoeff_eq_integral_shift hhol hper (Submodule.zero_mem _) y hy]
  simp_rw [show ∀ t, eF (0 : F) (realLinCombAt (cuspPeriodIdeal 𝔫 h) y hy t) = 1 from
    fun t ↦ by simp [eF], inv_one, mul_one]
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    fun t _ ↦ (by simpa using hSε (hTS fun w _ ↦ hm w _
      (by simp only [realLinCombAt_im, y]
          exact (Finset.le_sup' m (Finset.mem_univ w)).trans (le_max_right _ _))) :
      ‖f (realLinCombAt (cuspPeriodIdeal 𝔫 h) y hy t) h‖ < ε).le
  rw [MeasureTheory.Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle
  linarith

/-- Siegel-domain coefficient bound on all of `S_k(K₁(𝔫))`: `‖(qExp P k f).coeff 𝔪‖ ≤ C · (N 𝔪)^{k/2}`. -/
theorem siegel_coeff_bound_cuspForms (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      ‖(qExp P k f).coeff 𝔪‖ ≤ C * (Ideal.absNorm 𝔪.1 : ℝ) ^ ((k : ℝ) / 2) := by
  let _ := hk
  have hfM : f ∈ ModularForms k (K1 𝔫) := CuspForms_le_ModularForms k (K1 𝔫) hf
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover P 𝔫
  obtain ⟨M, hM0, hM⟩ := exists_global_weightedNorm_bound hy₀ hcov hfM
    (Or.inr fun h _ ↦ fourierCoeff_zero_eq_zero_of_mem_CuspForms hf h)
  refine ⟨M * Real.exp (2 * Real.pi * (Fintype.card (InfinitePlace F) : ℝ)),
    mul_nonneg hM0 (Real.exp_pos _).le, fun 𝔪 ↦ ?_⟩
  set c : NarrowClassGroup F := posGeneratorClass 𝔪
  set b : F := posGenerator P 𝔪
  have hb : NumberField.IsTotallyPositive b := (posGenerator_spec P 𝔪).1
  have hper : IsPeriodic (periodIdeal P c) (component P c f) := fun β hβ z ↦ by
    have h := component_slash_eq P hfM ((unipotentAdd_mem_Gamma_iff P 𝔫 c β).mpr hβ)
    change slash k (Matrix.GeneralLinearGroup.upperRightHom β) (component P c f) = _ at h
    exact (slash_upperRightHom k β (component P c f) z).symm.trans (congrFun h z)
  have hbd := norm_fourierCoeff_le_of_weightedNorm_le (component_isHolomorphic P c hfM) hper
    hM0 (fun z ↦ hM z (componentRep P c)) hb (s := 1) zero_lt_one
  simp only [Real.one_rpow, mul_one] at hbd
  have hnormT_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t c))))
  have hnorm_b_pos : (0 : ℝ) < (Algebra.norm ℚ b : ℝ) := by
    rw [← prod_realEmb_eq_norm]
    exact Finset.prod_pos fun w _ ↦ NumberField.isTotallyPositive_iff.mp hb w (IsTotallyReal.isReal w)
  have hnorm_eq : ∏ w : InfinitePlace F, realEmb w b =
      (Ideal.absNorm 𝔪.1 : ℝ) * (FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    rw [prod_realEmb_eq_norm]
    have hsp := congrArg FractionalIdeal.absNorm (posGenerator_spec P 𝔪).2
    rw [FractionalIdeal.absNorm_span_singleton, map_mul, FractionalIdeal.coeIdeal_absNorm] at hsp
    have hspR : |(Algebra.norm ℚ b : ℝ)| =
        (Ideal.absNorm 𝔪.1 : ℝ) * (FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
      exact_mod_cast hsp
    rwa [abs_of_pos hnorm_b_pos] at hspR
  have hnf_norm : ‖normFactor P k c‖ =
      (FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [normFactor, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnormT_pos.le _)]
  have hcancel : (∏ w : InfinitePlace F, realEmb w b) ^ ((k : ℝ) / 2) * ‖normFactor P k c‖ =
      (Ideal.absNorm 𝔪.1 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [hnorm_eq, hnf_norm, Real.mul_rpow (Nat.cast_nonneg _) hnormT_pos.le, mul_assoc,
      ← Real.rpow_add hnormT_pos, neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
  change ‖fourierCoeff (periodIdeal P c) (component P c f) b * normFactor P k c‖ ≤ _
  rw [norm_mul]
  calc ‖fourierCoeff (periodIdeal P c) (component P c f) b‖ * ‖normFactor P k c‖
      ≤ (M * (∏ w : InfinitePlace F, realEmb w b) ^ ((k : ℝ) / 2) *
          Real.exp (2 * Real.pi * (Fintype.card (InfinitePlace F) : ℝ))) * ‖normFactor P k c‖ :=
        mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    _ = M * Real.exp (2 * Real.pi * (Fintype.card (InfinitePlace F) : ℝ)) *
          ((∏ w : InfinitePlace F, realEmb w b) ^ ((k : ℝ) / 2) * ‖normFactor P k c‖) := by ring
    _ = M * Real.exp (2 * Real.pi * (Fintype.card (InfinitePlace F) : ℝ)) *
          (Ideal.absNorm 𝔪.1 : ℝ) ^ ((k : ℝ) / 2) := by rw [hcancel]

/-- **Siegel-domain Hecke bound** matching `HilbertNewformProp.siegel_coeff_bound` in frozen
Wave 0 seam `S-#5` (`Interface/HilbertNewforms.lean`). -/
theorem siegel_coeff_bound (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (f : AdelicFn F) (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      ‖(qExp P k f).coeff 𝔪‖ ≤ C * (Ideal.absNorm 𝔪.1 : ℝ) ^ ((k : ℝ) / 2) :=
  siegel_coeff_bound_cuspForms P hk (CuspFormsChar_le_CuspForms k 𝔫 χ hf)

end Lib.HilbertModularForms
