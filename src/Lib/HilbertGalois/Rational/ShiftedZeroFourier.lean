module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelGaussSum
import Lib.HilbertGalois.Rational.KernelMajorant
import Lib.HilbertGalois.Rational.KernelTorusUnfold
import Lib.HilbertGalois.Rational.KernelWeightInvariance
import Lib.HilbertGalois.Rational.KernelZeroFourier
import Lib.HilbertGalois.Rational.LipschitzWeight
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.ShiftedLatticeAction
import Lib.HilbertGalois.Rational.ShiftedPeriodCovolume
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# `a = 0` Fourier coefficient of `ω_{m, 𝔟}^{(0)}`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory Module NumberField Lib.HilbertModularForms
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- The trace-dual of `shiftedPeriod d 𝔟 = 𝔟 (𝔟')⁻¹ 𝔡⁻¹` is `shiftedIdeal d 𝔟 = 𝔟⁻¹ 𝔟'`. -/
theorem dual_shiftedPeriod_eq {d : ℕ} (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    FractionalIdeal.dual ℤ ℚ
        (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) =
      (shiftedIdeal d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) :=
  dual_shiftedPeriod_eq_aux 𝔟

/-- The covolume of `shiftedPeriod d 𝔟` equals `(Real.sqrt d)⁻¹` (independent of `𝔟`). -/
theorem abs_det_basisEmb_shiftedPeriod {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (eι : Fin 2 ≃ Free.ChooseBasisIndex ℤ
      (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))
    (eW : Fin 2 ≃ InfinitePlace (realQuadField d))
    (heW0 : eW 0 = realQuadPosPlace d) (heW1 : eW 1 = realQuadNegPlace d) :
    |(Matrix.of fun i j : Fin 2 ↦
        realEmb (eW i) (basisOfFractionalIdeal (realQuadField d) (shiftedPeriod d 𝔟) (eι j))).det| =
      (Real.sqrt d)⁻¹ :=
  abs_det_basisEmb_shiftedPeriod_aux hd hd8 𝔟 eι eW heW0 heW1

private lemma integral_pi_haarAddCircle_prod_fourier {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (n : ℕ) (g : Fin n → ℤ), ∫ x : Fin n → UnitAddCircle, (∏ i, fourier (g i) (x i)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun n g ↦ by
    induction n with
    | zero => have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := inferInstance; simp [Finset.univ_eq_empty, measureReal_def]
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ), integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (ν := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) : (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) = ∏ i, fourier (k (e i)) (x i) := (Fintype.prod_equiv e _ _ fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]; split_ifs with hk; · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

private lemma fourierCoeff_eF_of_mem_dual {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)] {I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ}
    {a b : realQuadField d} (ha : a ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))
    (hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) : fourierCoeff I (eF a) b = if a = b then 1 else 0 := by
  rw [fourierCoeff_of_mem_dual _ hb]; let c : {x : realQuadField d // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} := ⟨a - b, Submodule.sub_mem _ ha hb⟩
  have hint (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) : eF a (realLinComb I t) * (eF b (realLinComb I t))⁻¹ = (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w c.1 * 1) : ℂ) * ∏ j, fourier (dualEquiv I c j) (t j : UnitAddCircle) := by
    have heq : eF a (realLinComb I t) * (eF b (realLinComb I t))⁻¹ = eF c.1 (realLinCombAt I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t) := by
      rw [realLinCombAt_one]; unfold eF; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1
      have hsum : ∑ w, (realEmb w a : ℂ) * (realLinComb I t w : ℂ) - ∑ w, (realEmb w b : ℂ) * (realLinComb I t w : ℂ) = ∑ w, (realEmb w c.1 : ℂ) * (realLinComb I t w : ℂ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by have hc_eq : c.1 = a - b := rfl; rw [hc_eq, map_sub, Complex.ofReal_sub, sub_mul]
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hsum
    rw [heq, eF_realLinCombAt_eq]
  simp_rw [hint, integral_const_mul]; rw [unitCube, integral_piIcc_eq_torus (g := fun x ↦ ∏ j, fourier (dualEquiv I c j) (x j)) (by fun_prop), integral_pi_haarAddCircle_prod_fourier]
  have hzero : dualEquiv I ⟨0, Submodule.zero_mem _⟩ = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by simp [dualEquiv_apply]
  have hiff : dualEquiv I c = 0 ↔ a = b := ⟨fun h ↦ sub_eq_zero.mp (congrArg Subtype.val ((dualEquiv I).injective (h.trans hzero.symm))), fun h ↦ by subst h; rw [show c = ⟨0, Submodule.zero_mem _⟩ from Subtype.ext (by simp [c]), hzero]⟩
  by_cases hab : a = b
  · have hc0 : c.1 = 0 := (show a - b = 0 by simp [hab]); simp [hiff.mpr hab, hab, hc0]
  · simp [mt hiff.mp hab, hab]

private lemma mem_dual_shiftedPeriod_div {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {x : 𝓞 (realQuadField d)} (hx : x ∈ shiftedSqConjIdeal d 𝔟) :
    (x : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d) ∈ FractionalIdeal.dual ℤ ℚ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
  have : Fact d.Prime := ⟨hd⟩; have hB_ne : (Ideal.absNorm 𝔟.1 : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hmul : (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) * FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d) := by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul, mul_conjIdeal_eq_span_absNorm hd8 𝔟, FractionalIdeal.coeIdeal_span_singleton]; rfl
  have hinv : ((FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))⁻¹ = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d)⁻¹ * FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) := inv_eq_of_mul_eq_one_right (by rw [mul_left_comm, hmul, ← map_mul, inv_mul_cancel₀ hB_ne, map_one])
  rw [dual_shiftedPeriod_eq, shiftedIdeal, Units.val_mul, Units.val_inv_eq_inv_val, hinv, mul_assoc, FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul, ← sq, div_eq_inv_mul]
  exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩)

private lemma not_dvd_absNorm_squareClassIdeal {d : ℕ} [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) : ¬ d ∣ Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 := by
  have hd : d.Prime := Fact.out; let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
  have hsup := (TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff_sup_eq_top.mp (TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mp (absNorm_mem_integralIdealsPrimeTo d (dLevel d 𝔫) (squareClassIdeal_mem_primeTo d (liftLevel d (dLevel d 𝔫)) hsurj c)))).2
  rw [narrowRayModulus_finitePart] at hsup; intro hdB
  have hd_dLevel : (dLevel d 𝔫).1 ≤ Ideal.span {(d : 𝓞 ℚ)} := by unfold dLevel; split_ifs with h; exact absurd h hd.ne_zero; rw [Submonoid.coe_mul]; exact Ideal.mul_le_right
  have hd_B : Ideal.span {(Ideal.absNorm 𝔟.1 : 𝓞 ℚ)} ≤ Ideal.span {(d : 𝓞 ℚ)} := Ideal.span_singleton_le_span_singleton.mpr (by obtain ⟨k, hk⟩ := hdB; change Ideal.absNorm 𝔟.1 = d * k at hk; exact ⟨(k : 𝓞 ℚ), by rw [hk]; push_cast; ring⟩)
  have hu : IsUnit (Rat.ringOfIntegersEquiv (d : 𝓞 ℚ)) := (Ideal.span_singleton_eq_top.mp (top_le_iff.mp (hsup ▸ sup_le hd_B hd_dLevel))).map Rat.ringOfIntegersEquiv
  rw [map_natCast] at hu; rcases Int.isUnit_iff.mp hu with h1 | h1 <;> exact hd.ne_one (by omega)

private lemma int_dvd_of_quadInt_dvd {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) {m n : ℤ} (h : (m : 𝓞 (realQuadField d)) ∣ (n : 𝓞 (realQuadField d))) : m ∣ n := by
  obtain ⟨x, hx⟩ := h; obtain ⟨⟨u, v⟩, rfl, -⟩ := exists_unique_int_omega hd hd8 x
  have h1 : (n : 𝓞 (realQuadField d)) + (0 : ℤ) * realQuadOmega d hd8 = ((m * u : ℤ) : 𝓞 (realQuadField d)) + ((m * v : ℤ) : 𝓞 (realQuadField d)) * realQuadOmega d hd8 := by rw [hx]; push_cast; ring
  have hu := (exists_unique_int_omega hd hd8 ((n : 𝓞 (realQuadField d)) + (0 : ℤ) * realQuadOmega d hd8)).choose_spec.2
  exact ⟨u, (Prod.mk.inj ((hu (n, 0) rfl).trans (hu (m * u, m * v) h1).symm)).1⟩

private lemma sq_absNorm_dvd_realQuadNorm_of_mem {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {y : 𝓞 (realQuadField d)} (hy : y ∈ shiftedSqConjIdeal d 𝔟) : (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 ∣ realQuadNorm d y := by
  have hd : d.Prime := Fact.out
  have hconj : realQuadConj d y ∈ 𝔟.1 ^ 2 := by
    change y ∈ Ideal.map (realQuadConj d) 𝔟.1 ^ 2 at hy; rw [← Ideal.map_pow] at hy
    have h : realQuadConj d y ∈ Ideal.map (realQuadConj d) (Ideal.map (realQuadConj d) (𝔟.1 ^ 2)) := Ideal.mem_map_of_mem _ hy
    rwa [Ideal.map_map, show (realQuadConj d).comp (realQuadConj d) = RingHom.id _ from RingHom.ext (realQuadConj_involutive hd), Ideal.map_id] at h
  have hsp : 𝔟.1 ^ 2 * (conjIdeal d 𝔟).1 ^ 2 = Ideal.span {(((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d))} := by rw [← mul_pow, mul_conjIdeal_eq_span_absNorm hd8 𝔟, Ideal.span_singleton_pow]; norm_cast
  refine int_dvd_of_quadInt_dvd hd hd8 ?_; rw [← realQuadConj_mul_self hd hd8 y, mul_comm]; exact Ideal.mem_span_singleton.mp (hsp ▸ Ideal.mul_mem_mul hconj hy)

private lemma mem_shiftedSqConj_of_sqrt_mul {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (hdB : ¬ d ∣ Ideal.absNorm 𝔟.1)
    {y μ₀ : 𝓞 (realQuadField d)} (hy_mem : y ∈ shiftedSqConjIdeal d 𝔟) (hy : y = realQuadSqrtInt d * μ₀) : μ₀ ∈ shiftedSqConjIdeal d 𝔟 := by
  have hd : d.Prime := Fact.out; have hB_mem : (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ∈ (conjIdeal d 𝔟).1 := Ideal.mul_le_right (by rw [mul_conjIdeal_eq_span_absNorm hd8 𝔟]; exact Ideal.subset_span rfl)
  have hB2_mem : (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ^ 2 ∈ shiftedSqConjIdeal d 𝔟 := Ideal.pow_mem_pow hB_mem 2
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_nat_coprime.mpr (by simpa using (hd.coprime_iff_not_dvd.mpr hdB).pow_right 2 : (Int.natAbs (d : ℤ)).Coprime (Int.natAbs ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2)))
  have huv_O : (u : 𝓞 (realQuadField d)) * (d : 𝓞 (realQuadField d)) + (v : 𝓞 (realQuadField d)) * (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ^ 2 = 1 := by exact_mod_cast huv
  have hsq : realQuadSqrtInt d ^ 2 = (d : 𝓞 (realQuadField d)) := Subtype.ext (Subtype.ext (realQuadSqrt_sq d))
  have hμ₀ : μ₀ = ((u : 𝓞 (realQuadField d)) * realQuadSqrtInt d) * y + ((v : 𝓞 (realQuadField d)) * μ₀) * (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ^ 2 := by rw [hy]; linear_combination -μ₀ * huv_O - μ₀ * (u : 𝓞 (realQuadField d)) * hsq
  exact hμ₀ ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy_mem) (Ideal.mul_mem_left _ _ hB2_mem)

private lemma mem_span_singleton_mul_iff {R : Type*} [CommRing R] (a : R) (J : Ideal R) (x : R) : x ∈ Ideal.span {a} * J ↔ ∃ y ∈ J, a * y = x :=
  ⟨fun hx ↦ Submodule.mul_induction_on hx (fun u hu v hv ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu; exact ⟨c * v, J.mul_mem_left c hv, by ring⟩)
    (fun _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦ ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by rw [mul_add, h₁, h₂]⟩), fun ⟨y, hy, hyx⟩ ↦ hyx ▸ Ideal.mul_mem_mul (Ideal.subset_span rfl) hy⟩

private abbrev ShiftedPosMu (d : ℕ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m : ℕ) :=
  { μB : 𝓞 (realQuadField d) // μB ∈ shiftedSqConjIdeal d 𝔟 ∧ NumberField.IsTotallyPositive (μB : realQuadField d) ∧ realQuadNorm d μB = (m : ℤ) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 }

private lemma realQuadNorm_neg' {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (x : 𝓞 (realQuadField d)) : realQuadNorm d (-x) = realQuadNorm d x := by
  apply Int.cast_injective (α := 𝓞 (realQuadField d)); rw [← realQuadConj_mul_self hd hd8 (-x), ← realQuadConj_mul_self hd hd8 x, map_neg]; ring

private lemma realQuadNorm_natCast' {d : ℕ} (hd : d.Prime) (n : ℕ) : realQuadNorm d (n : 𝓞 (realQuadField d)) = (n : ℤ) ^ 2 := by
  rw [realQuadNorm, show (n : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) (n : ℤ) by simp, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd]

private lemma isTotallyPositive_realQuad' {d : ℕ} (hd : d.Prime) [NumberField.IsTotallyReal (realQuadField d)]
    (x : 𝓞 (realQuadField d)) (h1 : 0 < realEmb (realQuadPosPlace d) (x : realQuadField d)) (h2 : 0 < realEmb (realQuadNegPlace d) (x : realQuadField d)) : NumberField.IsTotallyPositive (x : realQuadField d) := by
  obtain ⟨_, huniv⟩ := realQuad_places_univ hd; refine NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_; change 0 < realEmb w (x : realQuadField d)
  rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ w) with rfl | hw'
  · exact h1
  · rwa [Finset.mem_singleton.mp hw']

private lemma shiftedTerm_neg' {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (X : KernelVec d) (w : HilbertHalfSpace (realQuadField d)) : shiftedTerm d k 𝔫 ψ 𝔟 (-X) w = shiftedTerm d k 𝔫 ψ 𝔟 X w := by
  have hM : shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (-X) = -shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X := by ext i j; fin_cases i <;> fin_cases j <;> simp [shiftedMatrix, map_neg] <;> ring
  have hP : kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (-X)) w = -kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X) w := by
    rw [hM]; simp only [kernelPolyMatrix, Matrix.neg_apply, map_neg, Complex.ofReal_neg]; ring
  simp only [shiftedTerm]; rw [kernelWeight_neg hd8 𝔫 ψ X, hodd, map_neg, map_one, hP, zpow_neg, zpow_natCast, hk.neg_pow, inv_neg, ← zpow_natCast, ← zpow_neg]; ring

private lemma shiftedTerm_zero_sqrt {d k : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (μB : 𝓞 (realQuadField d)) (c : ℤ) (w : HilbertHalfSpace (realQuadField d)) (z' : UpperHalfPlane)
    (hz' : (z' : ℂ) = realEmb (realQuadPosPlace d) ((μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * (w (realQuadPosPlace d) : ℂ) + realEmb (realQuadNegPlace d) ((μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * (w (realQuadNegPlace d) : ℂ)) :
    shiftedTerm d k 𝔫 ψ 𝔟 ⟨0, realQuadSqrtInt d * μB, c⟩ w = kernelLevelWeight 𝔫 ψ c * (legendreSym d c : ℂ) * (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) * (z' : ℂ) + (c : ℂ)) ^ (-(k : ℤ)) := by
  have hd : d.Prime := Fact.out; have hdvd : realQuadSqrtInt d ∣ realQuadSqrtInt d * μB := ⟨μB, rfl⟩
  have hgen : kernelGenusChar d (kernelCofactor 𝔫 ψ) ⟨0, realQuadSqrtInt d * μB, c⟩ = legendreSym d c := by
    unfold kernelGenusChar; simp only [dvd_zero, not_true_eq_false, ↓reduceIte, hdvd]
    by_cases hc : (d : ℤ) ∣ c
    · simp only [true_and, hc, not_true_eq_false, ↓reduceIte]; exact ((legendreSym.eq_zero_iff d c).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd c d).mpr hc)).symm
    · simp [hc]
  have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
  let M := shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) ⟨0, realQuadSqrtInt d * μB, c⟩
  have hM00 : M 0 0 = 0 := by simp [M, shiftedMatrix]
  have hM11 : M 1 1 = (c : realQuadField d) := by simp [M, shiftedMatrix]
  have hM01 : M 0 1 = (kernelModulus 𝔫 ψ : realQuadField d) * (d : realQuadField d) * ((μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) := by
    simp only [M, shiftedMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (kernelModulus 𝔫 ψ : realQuadField d) * realQuadSqrtMem d * ((realQuadSqrtMem d * (μB : realQuadField d)) / (Ideal.absNorm 𝔟.1 : realQuadField d)) = _
    linear_combination (kernelModulus 𝔫 ψ : realQuadField d) * ((μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * hsq
  have hM10 : M 1 0 = (kernelModulus 𝔫 ψ : realQuadField d) * (d : realQuadField d) * quadGalAut d ((μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) := by
    simp only [M, shiftedMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (kernelModulus 𝔫 ψ : realQuadField d) * (-realQuadSqrtMem d) * (quadGalAut d (realQuadSqrtMem d * (μB : realQuadField d)) / (Ideal.absNorm 𝔟.1 : realQuadField d)) = _
    rw [map_mul, quadGalAut_sqrt hd, map_div₀, map_natCast]; linear_combination (kernelModulus 𝔫 ψ : realQuadField d) * (quadGalAut d (μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * hsq
  have hpoly : kernelPolyMatrix d M w = ((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) * (z' : ℂ) + (c : ℂ) := by
    simp only [kernelPolyMatrix, hM00, hM01, hM10, hM11, map_zero, Complex.ofReal_zero, zero_mul, zero_add, map_mul, map_natCast, map_intCast, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast, ← realEmb_negPlace_eq_posPlace_conj hd ((μB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)), hz']
    push_cast; ring
  simp [shiftedTerm, kernelWeight, hgen, hpoly, M]

private noncomputable def shiftedZeroFiberEquiv (d : ℕ) [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (hdB : ¬ d ∣ Ideal.absNorm 𝔟.1) {m : ℕ} (hm : 1 ≤ m) :
    (ShiftedPosMu d 𝔟 m × ℤ) ⊕ (ShiftedPosMu d 𝔟 m × ℤ) ≃ { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a = 0 } :=
  have hd : d.Prime := Fact.out; have hns : realQuadNorm d (realQuadSqrtInt d) = -(d : ℤ) := (realQuadNorm_trace_sqrtInt hd hd8).1; have hB0 : (Ideal.absNorm 𝔟.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hmul_s (μ : 𝓞 (realQuadField d)) : realQuadNorm d (realQuadSqrtInt d * μ) = -(d : ℤ) * realQuadNorm d μ := by rw [realQuadNorm, map_mul, ← realQuadNorm, ← realQuadNorm, hns]
  have hs0 : realQuadSqrtInt d ≠ 0 := fun h ↦ by have h1 : realQuadNorm d (realQuadSqrtInt d) = realQuadNorm d 0 := congrArg (realQuadNorm d) h; rw [hns, realQuadNorm, Algebra.norm_zero] at h1; exact hd.ne_zero (Int.ofNat.inj (neg_eq_zero.mp h1))
  have hne_neg (μ₁ μ₂ : ShiftedPosMu d 𝔟 m) : μ₁.1 ≠ -μ₂.1 := fun h ↦ by
    have h1 : 0 < realEmb (realQuadPosPlace d) (μ₁.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μ₁.2.2.1 _ (NumberField.IsTotallyReal.isReal _); have h2 : 0 < realEmb (realQuadPosPlace d) (μ₂.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μ₂.2.2.1 _ (NumberField.IsTotallyReal.isReal _)
    have heq := congrArg (fun x : 𝓞 (realQuadField d) ↦ realEmb (realQuadPosPlace d) (x : realQuadField d)) h; rw [show ((-μ₂.1 : 𝓞 (realQuadField d)) : realQuadField d) = -(μ₂.1 : realQuadField d) from rfl, map_neg] at heq; linarith
  let toF : (ShiftedPosMu d 𝔟 m × ℤ) ⊕ (ShiftedPosMu d 𝔟 m × ℤ) → { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a = 0 }
    | Sum.inl (μ, c) => ⟨⟨⟨0, realQuadSqrtInt d * μ.1, c⟩, Ideal.mul_mem_left _ _ μ.2.1, by simp only [shiftedQuadLat, mul_zero, zero_mul, zero_add, hmul_s, μ.2.2.2]; rw [show -(d : ℤ) * ((m : ℤ) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2) = -((d : ℤ) * (m : ℤ)) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 by ring, Int.mul_ediv_cancel _ (pow_ne_zero 2 hB0), neg_neg]⟩, rfl⟩
    | Sum.inr (μ, c) => ⟨⟨-⟨0, realQuadSqrtInt d * μ.1, c⟩, Submodule.neg_mem _ (Ideal.mul_mem_left _ _ μ.2.1), by simp only [KernelVec.neg_a, neg_zero, KernelVec.neg_y, KernelVec.neg_c, shiftedQuadLat, mul_zero, zero_mul, zero_add, realQuadNorm_neg' hd hd8, hmul_s, μ.2.2.2]; rw [show -(d : ℤ) * ((m : ℤ) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2) = -((d : ℤ) * (m : ℤ)) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 by ring, Int.mul_ediv_cancel _ (pow_ne_zero 2 hB0), neg_neg]⟩, rfl⟩
  Equiv.ofBijective toF ⟨fun s₁ s₂ h ↦ by
    have hvec := congrArg (fun X ↦ X.1.1) h; rcases s₁ with ⟨μ₁, c₁⟩ | ⟨μ₁, c₁⟩ <;> rcases s₂ with ⟨μ₂, c₂⟩ | ⟨μ₂, c₂⟩
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext (mul_left_cancel₀ hs0 (congrArg KernelVec.y hvec))) (congrArg KernelVec.c hvec))
    · exact absurd (mul_left_cancel₀ hs0 (by simpa [toF, mul_neg] using congrArg KernelVec.y hvec)) (hne_neg μ₁ μ₂)
    · exact absurd (mul_left_cancel₀ hs0 (by simpa [toF, mul_neg] using congrArg KernelVec.y hvec)).symm (hne_neg μ₂ μ₁)
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext (mul_left_cancel₀ hs0 (neg_inj.mp (congrArg KernelVec.y hvec)))) (neg_inj.mp (congrArg KernelVec.c hvec))),
  by
    rintro ⟨⟨⟨a, y, c⟩, hy_mem, hq⟩, ha⟩; dsimp only at ha; subst ha; simp only [shiftedQuadLat, mul_zero, zero_mul, zero_add] at hq
    have hny : realQuadNorm d y = -((d : ℤ) * (m : ℤ) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2) := by have hc := Int.mul_ediv_cancel' (sq_absNorm_dvd_realQuadNorm_of_mem hd8 𝔟 hy_mem); linear_combination hc.symm + (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 * (-hq)
    have hy0 : realQuadModD hd hd8 y = 0 := by apply sq_eq_zero_iff.mp; rw [← (realQuadModD_conj_norm_trace hd hd8 y).2.1, hny]; push_cast; simp [ZMod.natCast_self]
    obtain ⟨μ₀, hμ₀_eq⟩ := (realQuadModD_eq_zero_iff hd hd8 y).mp hy0; have hμ₀_mem := mem_shiftedSqConj_of_sqrt_mul hd8 𝔟 hdB hy_mem hμ₀_eq
    have hnorm_μ₀ : realQuadNorm d μ₀ = (m : ℤ) * (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 := mul_left_cancel₀ (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hd.ne_zero)) (by rw [← hmul_s μ₀, ← hμ₀_eq, hny]; ring)
    have hmul_emb : realEmb (realQuadPosPlace d) (μ₀ : realQuadField d) * realEmb (realQuadNegPlace d) (μ₀ : realQuadField d) = (m : ℝ) * (Ideal.absNorm 𝔟.1 : ℝ) ^ 2 := by rw [← realQuad_norm_eq_mul_embs hd (μ₀ : realQuadField d), ← Algebra.coe_norm_int]; exact_mod_cast hnorm_μ₀
    have hm_pos : (0 : ℝ) < (m : ℝ) * (Ideal.absNorm 𝔟.1 : ℝ) ^ 2 := mul_pos (Nat.cast_pos.mpr hm) (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_quadIdeal_ne_zero 𝔟))) 2)
    by_cases hpos : 0 < realEmb (realQuadPosPlace d) (μ₀ : realQuadField d)
    · exact ⟨Sum.inl (⟨μ₀, hμ₀_mem, isTotallyPositive_realQuad' hd μ₀ hpos (by nlinarith), hnorm_μ₀⟩, c), Subtype.ext (Subtype.ext (by ext <;> simp [toF, hμ₀_eq]))⟩
    · have hne : realEmb (realQuadPosPlace d) (μ₀ : realQuadField d) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul_emb; linarith
      have hneg1 := lt_of_le_of_ne (not_lt.mp hpos) hne; have hneg2 : realEmb (realQuadNegPlace d) (μ₀ : realQuadField d) < 0 := by nlinarith
      exact ⟨Sum.inr (⟨-μ₀, Submodule.neg_mem _ hμ₀_mem, isTotallyPositive_realQuad' hd (-μ₀) (by simp [hneg1]) (by simp [hneg2]), (realQuadNorm_neg' hd hd8 μ₀).trans hnorm_μ₀⟩, -c), Subtype.ext (Subtype.ext (by ext <;> simp [toF, hμ₀_eq]))⟩⟩

private lemma shiftedOmegaMZero_eq_qseries {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1) (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) {m : ℕ} (hm : 1 ≤ m) (w : HilbertHalfSpace (realQuadField d)) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; let B := Ideal.absNorm 𝔟.1
    shiftedOmegaMZero d k 𝔫 ψ 𝔟 m w = kernelFourierConst d k 𝔫 ψ * ∑' μB : ShiftedPosMu d 𝔟 m, ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μB.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) w := by
  have hd : d.Prime := Fact.out; let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; let B := Ideal.absNorm 𝔟.1
  let e := shiftedZeroFiberEquiv d hd8 𝔫 ψ 𝔟 (not_dvd_absNorm_squareClassIdeal 𝔫 hsurj c) hm
  have hs_sum : Summable (fun s ↦ shiftedTerm d k 𝔫 ψ 𝔟 (e s).1.1 w) := ((shiftedOmegaM_summable_and_fold (k := k) hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm w).1.comp_injective Subtype.val_injective).of_norm.comp_injective e.injective
  have he_inl (p : ShiftedPosMu d 𝔟 m × ℤ) : (e (Sum.inl p)).1.1 = ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ := rfl
  have he_inr (p : ShiftedPosMu d 𝔟 m × ℤ) : (e (Sum.inr p)).1.1 = -⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ := rfl
  have hs_inl : Summable (fun p : ShiftedPosMu d 𝔟 m × ℤ ↦ shiftedTerm d k 𝔫 ψ 𝔟 ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ w) := (hs_sum.comp_injective Sum.inl_injective).congr fun p ↦ by dsimp only [Function.comp_def]; rw [he_inl]
  have hfold : shiftedOmegaMZero d k 𝔫 ψ 𝔟 m w = 2 * ∑' p : ShiftedPosMu d 𝔟 m × ℤ, shiftedTerm d k 𝔫 ψ 𝔟 ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ w := by
    have heq1 : (∑' p : ShiftedPosMu d 𝔟 m × ℤ, shiftedTerm d k 𝔫 ψ 𝔟 (e (Sum.inl p)).1.1 w) = ∑' p : ShiftedPosMu d 𝔟 m × ℤ, shiftedTerm d k 𝔫 ψ 𝔟 ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ w := tsum_congr fun p ↦ by rw [he_inl]
    have heq2 : (∑' p : ShiftedPosMu d 𝔟 m × ℤ, shiftedTerm d k 𝔫 ψ 𝔟 (e (Sum.inr p)).1.1 w) = ∑' p : ShiftedPosMu d 𝔟 m × ℤ, shiftedTerm d k 𝔫 ψ 𝔟 ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ w := tsum_congr fun p ↦ by rw [he_inr]; exact shiftedTerm_neg' hd8 hk 𝔫 ψ hodd 𝔟 _ w
    rw [show shiftedOmegaMZero d k 𝔫 ψ 𝔟 m w = ∑' s, shiftedTerm d k 𝔫 ψ 𝔟 (e s).1.1 w from (e.tsum_eq _).symm, (hs_sum.comp_injective Sum.inl_injective).tsum_sum (hs_sum.comp_injective Sum.inr_injective), heq1, heq2]; ring
  let zOf (μB : ShiftedPosMu d 𝔟 m) : UpperHalfPlane := ⟨realEmb (realQuadPosPlace d) ((μB.1 : realQuadField d) / (B : realQuadField d)) * (w (realQuadPosPlace d) : ℂ) + realEmb (realQuadNegPlace d) ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * (w (realQuadNegPlace d) : ℂ), by
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_quadIdeal_ne_zero 𝔟)); have h1 : 0 < realEmb (realQuadPosPlace d) (μB.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μB.2.2.1 _ (NumberField.IsTotallyReal.isReal _)
    have h2 : 0 < realEmb (realQuadNegPlace d) (μB.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μB.2.2.1 _ (NumberField.IsTotallyReal.isReal _); have hi1 : 0 < (w (realQuadPosPlace d) : ℂ).im := (w (realQuadPosPlace d)).im_pos; have hi2 : 0 < (w (realQuadNegPlace d) : ℂ).im := (w (realQuadNegPlace d)).im_pos
    simp only [map_div₀, map_natCast, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; positivity⟩
  let C_lip : ℂ := (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * kernelGaussSum d 𝔫 ψ 1
  have hC_ne : C_lip ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (mul_ne_zero (kernelModulus_mul_cofactor 𝔫 ψ).2.1 hd.ne_zero))) (div_ne_zero (pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) (kernelGaussSum_one_ne_zero hd8 𝔫 hdN ψ)
  have hlip (μB : ShiftedPosMu d 𝔟 m) : (∑' c₀ : ℤ, shiftedTerm d k 𝔫 ψ 𝔟 ⟨0, realQuadSqrtInt d * μB.1, c₀⟩ w) = C_lip * ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μB.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) w := by
    have heF (r : ℕ) : Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (zOf μB : ℂ)) = eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μB.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) w := by
      obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; unfold eF; congr 1
      have hsum : ∑ v : InfinitePlace (realQuadField d), (realEmb v ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μB.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) : ℂ) * (w v : ℂ) = ((r + 1 : ℕ) : ℂ) * (zOf μB : ℂ) := by
        rw [show (∑ v : InfinitePlace (realQuadField d), _) = ∑ v ∈ Finset.univ, _ from rfl, huniv, Finset.sum_pair hne]; simp only [map_div₀, map_mul, map_natCast, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, zOf]; ring
      rw [hsum]; ring
    simp_rw [fun c₀ ↦ shiftedTerm_zero_sqrt (k := k) 𝔫 ψ 𝔟 μB.1 c₀ w (zOf μB) rfl]; rw [tsum_lipschitz_weight hd8 hk3 𝔫 hdN ψ (zOf μB)]; simp_rw [heF]; rfl
  have hmu : Summable fun μB : ShiftedPosMu d 𝔟 m ↦ C_lip * ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μB.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) w := hs_inl.prod.congr hlip
  have hs_rhs : Summable fun μB : ShiftedPosMu d 𝔟 m ↦ ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μB.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) w := by simpa [hC_ne] using hmu.mul_left C_lip⁻¹
  dsimp only; rw [hfold, hs_inl.tsum_prod]; simp_rw [hlip]; rw [hs_rhs.tsum_mul_left C_lip, show kernelFourierConst d k 𝔫 ψ = 2 * C_lip by unfold kernelFourierConst; dsimp only [C_lip]; ring]; ring

private lemma summable_exp_neg_two_pi_sum_realEmb_shifted {d m : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)] (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    Summable (fun μB : ShiftedPosMu d 𝔟 m ↦ Real.exp (-2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)))) := by
  classical
  have hd : d.Prime := Fact.out; let I := shiftedPeriod d 𝔟; let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  have hB_ne : (Ideal.absNorm 𝔟.1 : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  let toDual : ShiftedPosMu d 𝔟 m → (ι → ℤ) := fun μB ↦ dualEquiv I ⟨(μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d), mem_dual_shiftedPeriod_div hd hd8 𝔟 μB.2.1⟩
  have hinj : Function.Injective toDual := fun _ _ h ↦ Subtype.ext (Subtype.coe_injective ((div_left_inj₀ hB_ne).mp (congrArg Subtype.val ((dualEquiv I).injective h))))
  let e := basisOfFractionalIdeal (realQuadField d) I; let K₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace (realQuadField d) ↦ ∑ j, |realEmb w (e j)|)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _); have hc_pos : 0 < 2 * Real.pi / K₀ := by positivity
  let f : ℤ → ℝ := fun n ↦ Real.exp (-(2 * Real.pi / K₀) * |(n : ℝ)|); have hfn := summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm], hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  have hpi : Summable (fun n : ι → ℤ ↦ Real.exp (-(2 * Real.pi / K₀) * ∑ j, |(n j : ℝ)|)) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]; refine summable_of_sum_le (c := (∑' n, f n) ^ Fintype.card ι) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
    let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j); exact ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ n ↦ f n), Finset.prod_const, Finset.card_univ])).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)
  refine (hpi.comp_injective hinj).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun μB ↦ Real.exp_le_exp.mpr ?_
  have hnn (w : InfinitePlace (realQuadField d)) : 0 ≤ realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) := by rw [map_div₀, map_natCast]; exact div_nonneg (NumberField.isTotallyPositive_iff.mp μB.2.2.1 w (NumberField.IsTotallyReal.isReal w)).le (Nat.cast_nonneg _)
  have htr (j) : ((toDual μB j : ℤ) : ℝ) = ∑ w : InfinitePlace (realQuadField d), realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * realEmb w (e j) := by
    exact_mod_cast (show ((toDual μB j : ℤ) : ℂ) = ((∑ w, realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * realEmb w (e j) : ℝ) : ℂ) by rw [← Rat.cast_intCast, dualEquiv_apply, trace_eq_sum_realEmb, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  have hle : ∑ j, |(toDual μB j : ℝ)| ≤ K₀ * ∑ w, realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) := by
    calc ∑ j, |(toDual μB j : ℝ)| = ∑ j, |∑ w, realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ by rw [htr]
      _ ≤ ∑ j, ∑ w, realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)])
      _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ K₀ * ∑ w, realEmb w ((μB.1 : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ((Finset.le_sup' (fun w' ↦ ∑ j, |realEmb w' (e j)|) (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)
  have h1 := mul_le_mul_of_nonneg_left hle hc_pos.le; rw [← mul_assoc, div_mul_cancel₀ _ hK₀.ne'] at h1; linarith

/-- Exact `a = 0` Fourier coefficient of `shiftedOmegaMZero` at `νB / B` (`νB ∈ (𝔟')²`, `νB ≫ 0`). -/
theorem fourierCoeff_shiftedOmegaMZero {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) {m : ℕ} (hm : 1 ≤ m)
    (νB : 𝓞 (realQuadField d))
    (hνB_mem : νB ∈ shiftedSqConjIdeal d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c))
    (hνB_pos : NumberField.IsTotallyPositive (νB : realQuadField d)) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
    let B := Ideal.absNorm 𝔟.1
    let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
    fourierCoeff (shiftedPeriod d 𝔟) (shiftedOmegaMZero d k 𝔫 ψ 𝔟 m)
        ((νB : realQuadField d) / (B : realQuadField d)) =
      kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ (Nat.divisors N𝔪).filter
            (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
          if N𝔪 / r ^ 2 = m then kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) else 0 := by
  have hd : d.Prime := Fact.out; let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; let B := Ideal.absNorm 𝔟.1; let I := shiftedPeriod d 𝔟; let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
  have hB_pos_nat : 0 < B := Nat.pos_of_ne_zero (absNorm_quadIdeal_ne_zero 𝔟); have hB_ne : (B : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos_nat.ne'
  have : Countable (ShiftedPosMu d 𝔟 m) := Function.Injective.countable (f := fun μB : ShiftedPosMu d 𝔟 m ↦ dualEquiv I ⟨(μB.1 : realQuadField d) / (B : realQuadField d), mem_dual_shiftedPeriod_div hd hd8 𝔟 μB.2.1⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.coe_injective ((div_left_inj₀ hB_ne).mp (congrArg Subtype.val ((dualEquiv I).injective h))))
  let term : ShiftedPosMu d 𝔟 m × ℕ → (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) → ℂ := fun p t ↦
    ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (eF ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) (realLinComb I t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹)
  let bound : ShiftedPosMu d 𝔟 m × ℕ → ℝ := fun p ↦ (((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * (p.2 : ℝ))) * Real.exp (-2 * Real.pi * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d))) * Real.exp (2 * Real.pi * ∑ w, realEmb w ((νB : realQuadField d) / (B : realQuadField d)))
  have hbc (n : ℕ) : ‖kernelBCChar d 𝔫 ψ n‖ ≤ 1 := by
    have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
    have h1 : ‖(legendreSym d (n : ℤ) : ℂ)‖ ≤ 1 := by rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;> simp [legendreSym, h]
    have h2 : ‖ratDirichletChar 𝔫 ψ (n : ZMod (Ideal.absNorm 𝔫.1))‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod (Ideal.absNorm 𝔫.1))
      · have hk1 : (ratDirichletChar 𝔫 ψ (hu.unit : ZMod (Ideal.absNorm 𝔫.1))) ^ Fintype.card (ZMod (Ideal.absNorm 𝔫.1))ˣ = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        rw [← hu.unit_spec]; exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hk1, norm_one])).le
      · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
    unfold kernelBCChar; rw [norm_mul]; simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  have hbound (p : ShiftedPosMu d 𝔟 m × ℕ) (t) : ‖term p t‖ ≤ bound p := by
    have heF1 : ‖eF ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) (realLinComb I t)‖ = Real.exp (-2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d))) := by
      rw [← realLinCombAt_one, norm_eF_realLinCombAt]; congr 1
      have hs : ∑ w, realEmb w ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) * 1 = ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d)) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [map_div₀, map_mul, map_natCast]; ring
      rw [hs]; ring
    have heF2 : ‖(eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹‖ = Real.exp (2 * Real.pi * ∑ w, realEmb w ((νB : realQuadField d) / (B : realQuadField d))) := by rw [norm_inv, ← realLinCombAt_one, norm_eF_realLinCombAt, ← Real.exp_neg]; congr 1; simp [Finset.mul_sum]
    have hS2 : 2 ≤ ∑ w : InfinitePlace (realQuadField d), realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d)) := by
      obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; rw [show (∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d))) = ∑ w ∈ Finset.univ, _ from rfl, huniv, Finset.sum_pair hne]; have hB_r : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos_nat
      have h1 : 0 < realEmb (realQuadPosPlace d) ((p.1.1 : realQuadField d) / (B : realQuadField d)) := by rw [map_div₀, map_natCast]; exact div_pos (NumberField.isTotallyPositive_iff.mp p.1.2.2.1 _ (NumberField.IsTotallyReal.isReal _)) hB_r
      have h2 : 0 < realEmb (realQuadNegPlace d) ((p.1.1 : realQuadField d) / (B : realQuadField d)) := by rw [map_div₀, map_natCast]; exact div_pos (NumberField.isTotallyPositive_iff.mp p.1.2.2.1 _ (NumberField.IsTotallyReal.isReal _)) hB_r
      have hprod : realEmb (realQuadPosPlace d) ((p.1.1 : realQuadField d) / (B : realQuadField d)) * realEmb (realQuadNegPlace d) ((p.1.1 : realQuadField d) / (B : realQuadField d)) = (m : ℝ) := by
        have hnr : realEmb (realQuadPosPlace d) (p.1.1 : realQuadField d) * realEmb (realQuadNegPlace d) (p.1.1 : realQuadField d) = (m : ℝ) * (B : ℝ) ^ 2 := by rw [← realQuad_norm_eq_mul_embs hd, ← Algebra.coe_norm_int]; exact_mod_cast p.1.2.2.2
        simp only [map_div₀, map_natCast]; field_simp [hB_r.ne']; linarith
      have hm1 : (1 : ℝ) ≤ m := (by exact_mod_cast hm); nlinarith [sq_nonneg (realEmb (realQuadPosPlace d) ((p.1.1 : realQuadField d) / (B : realQuadField d)) - realEmb (realQuadNegPlace d) ((p.1.1 : realQuadField d) / (B : realQuadField d)))]
    have hexp : Real.exp (-2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d))) ≤ Real.exp (-2 * Real.pi * (p.2 : ℝ)) * Real.exp (-2 * Real.pi * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; have : (p.2 : ℝ) ≤ (p.2 : ℝ) * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d)) := by nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
      rw [Nat.cast_add, Nat.cast_one]; nlinarith [Real.pi_pos]
    dsimp only [term, bound]; rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, heF1, heF2]; have hle1 : ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * ‖kernelBCChar d 𝔫 ψ (p.2 + 1)‖ ≤ ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) := mul_le_of_le_one_right (by positivity) (hbc _)
    calc ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * ‖kernelBCChar d 𝔫 ψ (p.2 + 1)‖ * (Real.exp (-2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d))) * Real.exp (2 * Real.pi * ∑ w, realEmb w ((νB : realQuadField d) / (B : realQuadField d)))) ≤ ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * ((Real.exp (-2 * Real.pi * (p.2 : ℝ)) * Real.exp (-2 * Real.pi * ∑ w, realEmb w ((p.1.1 : realQuadField d) / (B : realQuadField d)))) * Real.exp (2 * Real.pi * ∑ w, realEmb w ((νB : realQuadField d) / (B : realQuadField d)))) := by gcongr
      _ = _ := by ring
  have hs_bound : Summable bound := by
    let r : ℝ := Real.exp (-2 * Real.pi); have hr_pos : 0 < r := Real.exp_pos _; have hr_lt : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr_pos.le, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hsum_r : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * (n : ℝ))) := (((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (k - 1) hr_lt)).mul_left r⁻¹).congr fun n ↦ by rw [pow_succ', ← mul_assoc]; field_simp [hr_pos.ne']; rw [← Real.exp_natCast_mul]; ring_nf
    exact (((summable_exp_neg_two_pi_sum_realEmb_shifted (m := m) hd8 𝔟).mul_of_nonneg hsum_r (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)).congr fun p ↦ by ring).mul_right _
  have hcoeff_eq : fourierCoeff I (shiftedOmegaMZero d k 𝔫 ψ 𝔟 m) ((νB : realQuadField d) / (B : realQuadField d)) = kernelFourierConst d k 𝔫 ψ * ∑' p : ShiftedPosMu d 𝔟 m × ℕ, ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = νB then 1 else 0) := by
    rw [fourierCoeff_of_mem_dual _ (mem_dual_shiftedPeriod_div hd hd8 𝔟 hνB_mem)]
    have hint_eq (t) : shiftedOmegaMZero d k 𝔫 ψ 𝔟 m (realLinComb I t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ = kernelFourierConst d k 𝔫 ψ * ∑' p : ShiftedPosMu d 𝔟 m × ℕ, term p t := by
      rw [shiftedOmegaMZero_eq_qseries hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm (realLinComb I t)]
      have hsf : Summable (fun p : ShiftedPosMu d 𝔟 m × ℕ ↦ ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * eF ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) / (B : realQuadField d)) (realLinComb I t)) := ((hs_bound.of_norm_bounded (fun p ↦ hbound p t)).mul_right _).congr fun p ↦ by dsimp only [term]; rw [mul_assoc, mul_assoc, inv_mul_cancel_right₀ (by unfold eF; exact Complex.exp_ne_zero _)]; ring
      rw [← hsf.tsum_prod, mul_assoc, ← hsf.tsum_mul_right]; exact congrArg _ (tsum_congr fun p ↦ by simp only [term]; ring)
    have hint_p (p : ShiftedPosMu d 𝔟 m × ℕ) : Integrable (term p) (volume.restrict (unitCube I)) := (integrableOn_fourierIntegrand I (isHolomorphic_eF _) _).const_mul _
    have hnorm_sum : Summable (fun p : ShiftedPosMu d 𝔟 m × ℕ ↦ ∫ t in unitCube I, ‖term p t‖) := hs_bound.of_nonneg_of_le (fun p ↦ setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ norm_nonneg _) fun p ↦ by
      have : IsFiniteMeasure (volume.restrict (unitCube I)) := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
      have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (bound p) : Integrable _ (volume.restrict (unitCube I))) (ae_of_all _ fun t ↦ hbound p t)
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1; exact h1
    have hterm_int (p : ShiftedPosMu d 𝔟 m × ℕ) : (∫ t in unitCube I, term p t) = ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = νB then 1 else 0) := by
      dsimp only [term]; rw [integral_const_mul, ← fourierCoeff_of_mem_dual _ (mem_dual_shiftedPeriod_div hd hd8 𝔟 hνB_mem), fourierCoeff_eF_of_mem_dual (mem_dual_shiftedPeriod_div hd hd8 𝔟 (Ideal.mul_mem_left _ _ p.1.2.1)) (mem_dual_shiftedPeriod_div hd hd8 𝔟 hνB_mem)]
      congr 1; exact if_congr (by rw [div_left_inj₀ hB_ne]; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg _ h⟩) rfl rfl
    rw [setIntegral_congr_fun (show MeasurableSet (unitCube I) from MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ hint_eq t, integral_const_mul, ← integral_tsum_of_summable_integral_norm hint_p hnorm_sum, tsum_congr hterm_int]
  dsimp only; rw [hcoeff_eq]; congr 1
  have hνB_B2 : B ^ 2 * N𝔪 = (realQuadNorm d νB).natAbs := Nat.mul_div_cancel' (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (sq_absNorm_dvd_realQuadNorm_of_mem hd8 𝔟 hνB_mem))
  let S := ((Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)).filter (fun r ↦ N𝔪 / r ^ 2 = m)
  have hμ_ex : ∀ r ∈ S, ∃ μB : ShiftedPosMu d 𝔟 m, ((r : ℕ) : 𝓞 (realQuadField d)) * μB.1 = νB := fun r hr ↦ by
    have hr1 := Finset.mem_filter.mp hr; have hr2 := Finset.mem_filter.mp hr1.1; have hr_pos := Nat.pos_of_mem_divisors hr2.1; obtain ⟨μ, hμ_mem, hμ⟩ := (mem_span_singleton_mul_iff _ _ _).mp hr2.2
    have hμ_pos : NumberField.IsTotallyPositive (μ : realQuadField d) := NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
      change 0 < realEmb w (μ : realQuadField d); have hw : 0 < realEmb w (νB : realQuadField d) := NumberField.isTotallyPositive_iff.mp hνB_pos w (NumberField.IsTotallyReal.isReal w)
      have heq : realEmb w (νB : realQuadField d) = (r : ℝ) * realEmb w (μ : realQuadField d) := by rw [← hμ]; simp
      have hr_r : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos; nlinarith
    have hμ_norm : realQuadNorm d μ = (m : ℤ) * (B : ℤ) ^ 2 := by
      have hn_eq : realQuadNorm d νB = (r : ℤ) ^ 2 * realQuadNorm d μ := by rw [← hμ, realQuadNorm, map_mul, ← realQuadNorm, ← realQuadNorm, realQuadNorm_natCast' hd r]
      have hnat : (realQuadNorm d νB).natAbs = r ^ 2 * (realQuadNorm d μ).natAbs := by simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hn_eq
      have hμ_nn : 0 ≤ realQuadNorm d μ := by have hq : (0 : ℚ) < Algebra.norm ℚ (μ : realQuadField d) := (by rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, realQuad_norm_eq_mul_embs hd]; exact mul_pos (NumberField.isTotallyPositive_iff.mp hμ_pos _ (NumberField.IsTotallyReal.isReal _)) (NumberField.isTotallyPositive_iff.mp hμ_pos _ (NumberField.IsTotallyReal.isReal _))); rw [← Algebra.coe_norm_int] at hq; exact (Int.cast_pos.mp hq).le
      obtain ⟨kμ, hkμ⟩ : B ^ 2 ∣ (realQuadNorm d μ).natAbs := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (sq_absNorm_dvd_realQuadNorm_of_mem hd8 𝔟 hμ_mem)
      have hN𝔪_eq : N𝔪 = r ^ 2 * kμ := mul_left_cancel₀ (pow_ne_zero 2 hB_pos_nat.ne') (by rw [hνB_B2, hnat, hkμ]; ring)
      have hkμ_m : kμ = m := by rw [hN𝔪_eq, Nat.mul_div_cancel_left _ (pow_pos hr_pos 2)] at hr1; exact hr1.2
      have hnat_μ : (realQuadNorm d μ).natAbs = m * B ^ 2 := by rw [hkμ, hkμ_m, mul_comm]
      rw [← Int.natAbs_of_nonneg hμ_nn, hnat_μ]; push_cast; rfl
    exact ⟨⟨μ, hμ_mem, hμ_pos, hμ_norm⟩, hμ⟩
  choose μOf hμOf using hμ_ex; let T : Finset (ShiftedPosMu d 𝔟 m × ℕ) := S.attach.image fun x ↦ (μOf x.1 x.2, x.1 - 1)
  have htsum_eq : (∑' p : ShiftedPosMu d 𝔟 m × ℕ, ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = νB then 1 else 0)) = ∑ p ∈ T, ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = νB then 1 else 0) := by
    refine tsum_eq_sum fun p hp ↦ ?_; split_ifs with heq
    · exfalso; apply hp; simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      have hn_eq : realQuadNorm d νB = ((p.2 + 1 : ℕ) : ℤ) ^ 2 * ((m : ℤ) * (B : ℤ) ^ 2) := by rw [← heq, realQuadNorm, map_mul, ← realQuadNorm, ← realQuadNorm, realQuadNorm_natCast' hd (p.2 + 1), p.1.2.2.2]
      have hnat : (realQuadNorm d νB).natAbs = (p.2 + 1) ^ 2 * m * B ^ 2 := by have hna := congrArg Int.natAbs hn_eq; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at hna; linarith
      have hN𝔪_eq : N𝔪 = (p.2 + 1) ^ 2 * m := mul_left_cancel₀ (pow_ne_zero 2 hB_pos_nat.ne') (by rw [hνB_B2, hnat]; ring)
      have hpS : p.2 + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨(p.2 + 1) * m, by rw [hN𝔪_eq]; ring⟩, by rw [hN𝔪_eq]; exact mul_ne_zero (pow_ne_zero 2 (Nat.succ_ne_zero _)) (by omega)⟩, (mem_span_singleton_mul_iff _ _ _).mpr ⟨p.1.1, p.1.2.1, heq⟩⟩, by rw [hN𝔪_eq, Nat.mul_div_cancel_left _ (pow_pos (Nat.succ_pos _) 2)]⟩
      exact ⟨p.2 + 1, hpS, Prod.ext (Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (by rw [hμOf (p.2 + 1) hpS, heq]))) (Nat.succ_sub_one p.2)⟩
    · simp
  rw [htsum_eq, Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext (by have h := congrArg Prod.snd hxy; dsimp only at h; have := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1; have := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).1; omega))]
  have hcongr : ∀ x ∈ S.attach, ((x.1 - 1 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (x.1 - 1 + 1) * (if ((x.1 - 1 + 1 : ℕ) : 𝓞 (realQuadField d)) * (μOf x.1 x.2).1 = νB then 1 else 0) = kernelBCChar d 𝔫 ψ x.1 * (x.1 : ℂ) ^ (k - 1) := fun x _ ↦ by have hr1 : 1 ≤ x.1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1; simp only [Nat.sub_add_cancel hr1, hμOf x.1 x.2, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_attach S fun r ↦ kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1), Finset.sum_filter]

end Lib.HilbertGalois.Rational
