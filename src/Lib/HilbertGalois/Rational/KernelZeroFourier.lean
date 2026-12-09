module

public import Lib.ClassField.Places.ProfiniteGalois
public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
public import Lib.HilbertGalois.Rational.KernelFourierDefs
public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGaussSum
import Lib.HilbertGalois.Rational.KernelOmegaMAutomorphy
import Lib.HilbertGalois.Rational.KernelWeightInvariance
import Lib.HilbertGalois.Rational.LipschitzWeight
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

/-!
# Fourier coefficients of the `a = 0` sub-sum `ω_m^{(0)}(z)`

* `mem_dual_periodIdeal_one`: every `ν ∈ 𝓞 K_d` lies in `(periodIdeal P' 1)^∨` when `P'.t 1 = 1`.
* `fourierCoeff_eF_periodIdeal_one`: orthogonality `fourierCoeff (periodIdeal P' 1) (eF μ) ν = δ_{μ, ν}`.
* `kernelOmegaMZero_eq_qseries`: `±X` folding + `tsum_lipschitz_weight` on `y = √d μ` (`μ ≫ 0`).
* `fourierCoeff_kernelOmegaMZero`: term-by-term Fourier integration of `ω_m^{(0)}` yielding
  `C₀ · ∑_{r ∣ ν, N(ν)/r² = m} ε(r) r^{k - 1}` for `ν ≫ 0` and `0` otherwise.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- When `P'.t 1 = 1`, every algebraic integer `ν ∈ 𝓞 K_d` belongs to `(periodIdeal P' 1)^∨`. -/
theorem mem_dual_periodIdeal_one {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (ν : 𝓞 (realQuadField d)) :
    (ν : realQuadField d) ∈
      FractionalIdeal.dual ℤ ℚ
        (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
  have _ := hd8
  have hper : (periodIdeal P' 1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
    rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, ht1, Units.val_one, inv_one, one_mul]
  rw [hper, FractionalIdeal.mem_dual (by rw [← hper]; exact Units.ne_zero (periodIdeal P' 1))]
  intro y hy; rw [FractionalIdeal.mem_dual one_ne_zero] at hy
  obtain ⟨m, hm⟩ := hy (ν : realQuadField d) ((FractionalIdeal.mem_one_iff _).mpr ⟨ν, rfl⟩)
  exact ⟨m, by simpa [Algebra.traceForm_apply, mul_comm] using hm⟩

private theorem integral_pi_haarAddCircle_prod_fourier {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
    simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (n : ℕ) (g : Fin n → ℤ), ∫ x : Fin n → UnitAddCircle, (∏ i, fourier (g i) (x i))
      ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun n g ↦ by
    induction n with
    | zero => have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := inferInstance; simp [Finset.univ_eq_empty, measureReal_def]
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ), integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
        (ν := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) : (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) = ∏ i, fourier (k (e i)) (x i) :=
    (Fintype.prod_equiv e _ _ fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Orthogonality of exponential characters `eF μ` against `fourierCoeff (periodIdeal P' 1)`. -/
theorem fourierCoeff_eF_periodIdeal_one {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (μ ν : 𝓞 (realQuadField d)) :
    fourierCoeff (periodIdeal P' 1) (eF (μ : realQuadField d)) (ν : realQuadField d) =
      if μ = ν then 1 else 0 := by
  rw [fourierCoeff_of_mem_dual _ (mem_dual_periodIdeal_one hd8 P' ht1 ν)]; set I := periodIdeal P' 1
  let b : {x : realQuadField d // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} :=
    ⟨((μ - ν : 𝓞 (realQuadField d)) : realQuadField d), mem_dual_periodIdeal_one hd8 P' ht1 (μ - ν)⟩
  have hint (t : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) :
      eF (μ : realQuadField d) (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ =
        (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w b.1 * 1) : ℂ) * ∏ j, fourier (dualEquiv I b j) (t j : UnitAddCircle) := by
    have heq : eF (μ : realQuadField d) (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ = eF b.1 (realLinCombAt I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t) := by
      rw [realLinCombAt_one]; unfold eF; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1
      have hsum : ∑ w, (realEmb w (μ : realQuadField d) : ℂ) * (realLinComb I t w : ℂ) - ∑ w, (realEmb w (ν : realQuadField d) : ℂ) * (realLinComb I t w : ℂ) =
          ∑ w, (realEmb w b.1 : ℂ) * (realLinComb I t w : ℂ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by have hb_eq : b.1 = (μ : realQuadField d) - (ν : realQuadField d) := rfl; rw [hb_eq, map_sub, Complex.ofReal_sub, sub_mul]
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hsum
    rw [heq, eF_realLinCombAt_eq]
  simp_rw [hint, integral_const_mul]
  rw [unitCube, integral_piIcc_eq_torus (g := fun x ↦ ∏ j, fourier (dualEquiv I b j) (x j)) (by fun_prop),
    integral_pi_haarAddCircle_prod_fourier]
  have hzero : dualEquiv I ⟨0, Submodule.zero_mem _⟩ = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by simp [dualEquiv_apply]
  have hiff : dualEquiv I b = 0 ↔ μ = ν :=
    ⟨fun h ↦ sub_eq_zero.mp (Subtype.coe_injective (congrArg (fun x : {x : realQuadField d // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦ x.1)
        ((dualEquiv I).injective (h.trans hzero.symm)))),
      fun h ↦ by subst h; rw [show b = ⟨0, Submodule.zero_mem _⟩ from Subtype.ext (by simp [b]), hzero]⟩
  by_cases hμν : μ = ν
  · have hb0 : b.1 = 0 := by show ((μ - ν : 𝓞 (realQuadField d)) : realQuadField d) = 0; simp [hμν]
    simp [hiff.mpr hμν, hμν, hb0]
  · simp [mt hiff.mp hμν, hμν]

private abbrev PosMu (d m : ℕ) :=
  { μ : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (μ : realQuadField d) ∧ realQuadNorm d μ = (m : ℤ) }

private lemma realQuadNorm_neg {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (x : 𝓞 (realQuadField d)) : realQuadNorm d (-x) = realQuadNorm d x := by
  apply Int.cast_injective (α := 𝓞 (realQuadField d)); rw [← realQuadConj_mul_self hd hd8 (-x), ← realQuadConj_mul_self hd hd8 x, map_neg]; ring

private lemma realQuadNorm_natCast {d : ℕ} (hd : d.Prime) (n : ℕ) : realQuadNorm d (n : 𝓞 (realQuadField d)) = (n : ℤ) ^ 2 := by
  rw [realQuadNorm, show (n : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) (n : ℤ) by simp, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd]

private lemma isTotallyPositive_realQuad {d : ℕ} (hd : d.Prime) [NumberField.IsTotallyReal (realQuadField d)]
    (x : 𝓞 (realQuadField d)) (h1 : 0 < realEmb (realQuadPosPlace d) (x : realQuadField d)) (h2 : 0 < realEmb (realQuadNegPlace d) (x : realQuadField d)) :
    NumberField.IsTotallyPositive (x : realQuadField d) := by
  obtain ⟨_, huniv⟩ := realQuad_places_univ hd; refine NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_; change 0 < realEmb w (x : realQuadField d)
  rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ w) with rfl | hw'
  · exact h1
  · rwa [Finset.mem_singleton.mp hw']

private lemma kernelTerm_zero_sqrt {d k : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (μ : 𝓞 (realQuadField d)) (c : ℤ) (z : HilbertHalfSpace (realQuadField d)) (z' : UpperHalfPlane)
    (hz' : (z' : ℂ) = (realEmb (realQuadPosPlace d) (μ : realQuadField d) : ℂ) * (z (realQuadPosPlace d) : ℂ) + (realEmb (realQuadNegPlace d) (μ : realQuadField d) : ℂ) * (z (realQuadNegPlace d) : ℂ)) :
    kernelTerm d k 𝔫 ψ ⟨0, realQuadSqrtInt d * μ, c⟩ z = kernelLevelWeight 𝔫 ψ c * (legendreSym d c : ℂ) * (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) * (z' : ℂ) + (c : ℂ)) ^ (-(k : ℤ)) := by
  have hd : d.Prime := Fact.out; have hdvd : realQuadSqrtInt d ∣ realQuadSqrtInt d * μ := ⟨μ, rfl⟩
  have hgen : kernelGenusChar d (kernelCofactor 𝔫 ψ) ⟨0, realQuadSqrtInt d * μ, c⟩ = legendreSym d c := by
    unfold kernelGenusChar; simp only [dvd_zero, not_true_eq_false, ↓reduceIte, hdvd]
    by_cases hc : (d : ℤ) ∣ c
    · simp only [true_and, hc, not_true_eq_false, ↓reduceIte]; exact ((legendreSym.eq_zero_iff d c).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd c d).mpr hc)).symm
    · simp [hc]
  have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
  have hM01 : kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) ⟨0, realQuadSqrtInt d * μ, c⟩ 0 1 = (kernelModulus 𝔫 ψ : realQuadField d) * (d : realQuadField d) * (μ : realQuadField d) := by
    simp only [kernelMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (kernelModulus 𝔫 ψ : realQuadField d) * realQuadSqrtMem d * (realQuadSqrtMem d * (μ : realQuadField d)) = _; linear_combination (kernelModulus 𝔫 ψ : realQuadField d) * (μ : realQuadField d) * hsq
  have hM10 : kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) ⟨0, realQuadSqrtInt d * μ, c⟩ 1 0 = (kernelModulus 𝔫 ψ : realQuadField d) * (d : realQuadField d) * quadGalAut d (μ : realQuadField d) := by
    simp only [kernelMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (kernelModulus 𝔫 ψ : realQuadField d) * (-realQuadSqrtMem d) * quadGalAut d (realQuadSqrtMem d * (μ : realQuadField d)) = _
    rw [map_mul, quadGalAut_sqrt hd]; linear_combination (kernelModulus 𝔫 ψ : realQuadField d) * quadGalAut d (μ : realQuadField d) * hsq
  have hM00 : kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) ⟨0, realQuadSqrtInt d * μ, c⟩ 0 0 = 0 := by simp [kernelMatrix]
  have hM11 : kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) ⟨0, realQuadSqrtInt d * μ, c⟩ 1 1 = (c : realQuadField d) := by simp [kernelMatrix]
  have hpoly : kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) ⟨0, realQuadSqrtInt d * μ, c⟩ z = ((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) * (z' : ℂ) + (c : ℂ) := by
    simp only [kernelPoly, kernelPolyMatrix, hM00, hM01, hM10, hM11, map_zero, Complex.ofReal_zero, zero_mul, zero_add, map_mul, map_natCast, map_intCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast, ← realEmb_negPlace_eq_posPlace_conj hd (μ : realQuadField d), hz']; push_cast; ring
  simp [kernelTerm, kernelWeight, hgen, hpoly]

private noncomputable def zeroFiberEquiv (d : ℕ) [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) : (PosMu d m × ℤ) ⊕ (PosMu d m × ℤ) ≃ { X : kernelFiber d 𝔫 ψ m // X.1.a = 0 } :=
  have hd : d.Prime := Fact.out; have hns : realQuadNorm d (realQuadSqrtInt d) = -(d : ℤ) := (realQuadNorm_trace_sqrtInt hd hd8).1
  have hmul_s (μ : 𝓞 (realQuadField d)) : realQuadNorm d (realQuadSqrtInt d * μ) = -(d : ℤ) * realQuadNorm d μ := by rw [realQuadNorm, map_mul, ← realQuadNorm, ← realQuadNorm, hns]
  have hs0 : realQuadSqrtInt d ≠ 0 := fun h ↦ by
    have h1 : realQuadNorm d (realQuadSqrtInt d) = realQuadNorm d 0 := congrArg (realQuadNorm d) h
    rw [hns, realQuadNorm, Algebra.norm_zero] at h1; exact hd.ne_zero (Int.ofNat.inj (neg_eq_zero.mp h1))
  have hne_neg (μ₁ μ₂ : PosMu d m) : μ₁.1 ≠ -μ₂.1 := fun h ↦ by
    have h1 : 0 < realEmb (realQuadPosPlace d) (μ₁.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μ₁.2.1 _ (NumberField.IsTotallyReal.isReal _)
    have h2 : 0 < realEmb (realQuadPosPlace d) (μ₂.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μ₂.2.1 _ (NumberField.IsTotallyReal.isReal _)
    have heq := congrArg (fun x : 𝓞 (realQuadField d) ↦ realEmb (realQuadPosPlace d) (x : realQuadField d)) h
    rw [show ((-μ₂.1 : 𝓞 (realQuadField d)) : realQuadField d) = -(μ₂.1 : realQuadField d) from rfl, map_neg] at heq; linarith
  let toF : (PosMu d m × ℤ) ⊕ (PosMu d m × ℤ) → { X : kernelFiber d 𝔫 ψ m // X.1.a = 0 }
    | Sum.inl (μ, c) => ⟨⟨⟨0, realQuadSqrtInt d * μ.1, c⟩, by simp only [kernelQuadLat, mul_zero, zero_mul, zero_add, hmul_s, μ.2.2]; ring⟩, rfl⟩
    | Sum.inr (μ, c) => ⟨⟨-⟨0, realQuadSqrtInt d * μ.1, c⟩, by simp only [KernelVec.neg_a, neg_zero, KernelVec.neg_y, KernelVec.neg_c, kernelQuadLat, mul_zero, zero_mul, zero_add, realQuadNorm_neg hd hd8, hmul_s, μ.2.2]; ring⟩, rfl⟩
  Equiv.ofBijective toF ⟨fun s₁ s₂ h ↦ by
    have hvec := congrArg (fun X ↦ X.1.1) h; rcases s₁ with ⟨μ₁, c₁⟩ | ⟨μ₁, c₁⟩ <;> rcases s₂ with ⟨μ₂, c₂⟩ | ⟨μ₂, c₂⟩
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext (mul_left_cancel₀ hs0 (congrArg KernelVec.y hvec))) (congrArg KernelVec.c hvec))
    · exact absurd (mul_left_cancel₀ hs0 (by simpa [toF, mul_neg] using congrArg KernelVec.y hvec)) (hne_neg μ₁ μ₂)
    · exact absurd (mul_left_cancel₀ hs0 (by simpa [toF, mul_neg] using congrArg KernelVec.y hvec)).symm (hne_neg μ₂ μ₁)
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext (mul_left_cancel₀ hs0 (neg_inj.mp (congrArg KernelVec.y hvec)))) (neg_inj.mp (congrArg KernelVec.c hvec))),
  by
    rintro ⟨⟨⟨a, y, c⟩, hq⟩, ha⟩; dsimp only at ha; subst ha; simp only [kernelQuadLat, mul_zero, zero_mul, zero_add] at hq
    have hny : realQuadNorm d y = -((d : ℤ) * (m : ℤ)) := by linarith
    have hy0 : realQuadModD hd hd8 y = 0 := by apply sq_eq_zero_iff.mp; rw [← (realQuadModD_conj_norm_trace hd hd8 y).2.1, hny]; push_cast; simp [ZMod.natCast_self]
    obtain ⟨μ₀, rfl⟩ := (realQuadModD_eq_zero_iff hd hd8 y).mp hy0
    have hnorm_μ₀ : realQuadNorm d μ₀ = (m : ℤ) := mul_left_cancel₀ (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hd.ne_zero)) (by linear_combination (hmul_s μ₀).symm.trans hny)
    have hmul_emb : realEmb (realQuadPosPlace d) (μ₀ : realQuadField d) * realEmb (realQuadNegPlace d) (μ₀ : realQuadField d) = (m : ℝ) := by
      rw [← realQuad_norm_eq_mul_embs hd (μ₀ : realQuadField d), ← Algebra.coe_norm_int]; exact_mod_cast hnorm_μ₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hpos : 0 < realEmb (realQuadPosPlace d) (μ₀ : realQuadField d)
    · exact ⟨Sum.inl (⟨μ₀, isTotallyPositive_realQuad hd μ₀ hpos (by nlinarith), hnorm_μ₀⟩, c), Subtype.ext (Subtype.ext rfl)⟩
    · have hne : realEmb (realQuadPosPlace d) (μ₀ : realQuadField d) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul_emb; linarith
      have hneg1 := lt_of_le_of_ne (not_lt.mp hpos) hne; have hneg2 : realEmb (realQuadNegPlace d) (μ₀ : realQuadField d) < 0 := by nlinarith
      exact ⟨Sum.inr (⟨-μ₀, isTotallyPositive_realQuad hd (-μ₀) (by simp [hneg1]) (by simp [hneg2]), (realQuadNorm_neg hd hd8 μ₀).trans hnorm_μ₀⟩, -c), Subtype.ext (Subtype.ext (by ext <;> simp [toF]))⟩⟩

/-- Explicit `q`-series expansion of `ω_m^{(0)}(z)` via `tsum_lipschitz_weight` and `±X` folding. -/
theorem kernelOmegaMZero_eq_qseries {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    {m : ℕ} (hm : 1 ≤ m) (z : HilbertHalfSpace (realQuadField d)) :
    kernelOmegaMZero d k 𝔫 ψ m z =
      kernelFourierConst d k 𝔫 ψ *
        ∑' μ : { μ : 𝓞 (realQuadField d) //
            NumberField.IsTotallyPositive (μ : realQuadField d) ∧ realQuadNorm d μ = (m : ℤ) },
          ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) *
            eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μ.1 : 𝓞 (realQuadField d)) :
              realQuadField d) z := by
  have hd : d.Prime := Fact.out; let e := zeroFiberEquiv d hd8 𝔫 ψ hm
  have hs_sum : Summable (fun s ↦ kernelTerm d k 𝔫 ψ (e s).1.1 z) := (summable_norm_kernelOmegaMZero hd8 hk3 𝔫 ψ hm z).of_norm.comp_injective e.injective
  have he_inl (p : PosMu d m × ℤ) : (e (Sum.inl p)).1.1 = ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ := rfl
  have he_inr (p : PosMu d m × ℤ) : (e (Sum.inr p)).1.1 = -⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ := rfl
  have hs_inl : Summable (fun p : PosMu d m × ℤ ↦ kernelTerm d k 𝔫 ψ ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ z) :=
    (hs_sum.comp_injective Sum.inl_injective).congr fun p ↦ by dsimp only [Function.comp_def]; rw [he_inl]
  have hfold : kernelOmegaMZero d k 𝔫 ψ m z = 2 * ∑' p : PosMu d m × ℤ, kernelTerm d k 𝔫 ψ ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ z := by
    have heq1 : (∑' p : PosMu d m × ℤ, kernelTerm d k 𝔫 ψ (e (Sum.inl p)).1.1 z) = ∑' p : PosMu d m × ℤ, kernelTerm d k 𝔫 ψ ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ z := tsum_congr fun p ↦ by rw [he_inl]
    have heq2 : (∑' p : PosMu d m × ℤ, kernelTerm d k 𝔫 ψ (e (Sum.inr p)).1.1 z) = ∑' p : PosMu d m × ℤ, kernelTerm d k 𝔫 ψ ⟨0, realQuadSqrtInt d * p.1.1, p.2⟩ z := tsum_congr fun p ↦ by rw [he_inr]; exact kernelTerm_neg hd8 hk 𝔫 ψ hodd _ z
    rw [show kernelOmegaMZero d k 𝔫 ψ m z = ∑' s, kernelTerm d k 𝔫 ψ (e s).1.1 z from (e.tsum_eq _).symm, (hs_sum.comp_injective Sum.inl_injective).tsum_sum (hs_sum.comp_injective Sum.inr_injective), heq1, heq2]; ring
  let zOf (μ : PosMu d m) : UpperHalfPlane :=
    ⟨(realEmb (realQuadPosPlace d) (μ.1 : realQuadField d) : ℂ) * (z (realQuadPosPlace d) : ℂ) + (realEmb (realQuadNegPlace d) (μ.1 : realQuadField d) : ℂ) * (z (realQuadNegPlace d) : ℂ), by
      have h1 : 0 < realEmb (realQuadPosPlace d) (μ.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μ.2.1 _ (NumberField.IsTotallyReal.isReal _)
      have h2 : 0 < realEmb (realQuadNegPlace d) (μ.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp μ.2.1 _ (NumberField.IsTotallyReal.isReal _)
      have hi1 : 0 < (z (realQuadPosPlace d) : ℂ).im := (z (realQuadPosPlace d)).im_pos; have hi2 : 0 < (z (realQuadNegPlace d) : ℂ).im := (z (realQuadNegPlace d)).im_pos
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; positivity⟩
  let C_lip : ℂ := (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * kernelGaussSum d 𝔫 ψ 1
  have hC_ne : C_lip ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (mul_ne_zero (kernelModulus_mul_cofactor 𝔫 ψ).2.1 hd.ne_zero)))
    (div_ne_zero (pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) (kernelGaussSum_one_ne_zero hd8 𝔫 hdN ψ)
  have hlip (μ : PosMu d m) : (∑' c : ℤ, kernelTerm d k 𝔫 ψ ⟨0, realQuadSqrtInt d * μ.1, c⟩ z) =
      C_lip * ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μ.1 : 𝓞 (realQuadField d)) : realQuadField d) z := by
    have heF (r : ℕ) : Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (zOf μ : ℂ)) = eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μ.1 : 𝓞 (realQuadField d)) : realQuadField d) z := by
      obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; unfold eF; congr 1
      have hsum : ∑ w : InfinitePlace (realQuadField d), (realEmb w ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μ.1 : 𝓞 (realQuadField d)) : realQuadField d) : ℂ) * (z w : ℂ) = ((r + 1 : ℕ) : ℂ) * (zOf μ : ℂ) := by
        rw [show (∑ w : InfinitePlace (realQuadField d), _) = ∑ w ∈ Finset.univ, _ from rfl, huniv, Finset.sum_pair hne]; simp only [map_natCast, map_mul, Complex.ofReal_mul, Complex.ofReal_natCast, zOf]; ring
      rw [hsum]; ring
    simp_rw [fun c ↦ kernelTerm_zero_sqrt (k := k) 𝔫 ψ μ.1 c z (zOf μ) rfl]; rw [tsum_lipschitz_weight hd8 hk3 𝔫 hdN ψ (zOf μ)]; simp_rw [heF]; rfl
  have hmu : Summable fun μ : PosMu d m ↦ C_lip * ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μ.1 : 𝓞 (realQuadField d)) : realQuadField d) z := hs_inl.prod.congr hlip
  have hs_rhs : Summable fun μ : PosMu d m ↦ ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) * eF ((((r + 1 : ℕ) : 𝓞 (realQuadField d)) * μ.1 : 𝓞 (realQuadField d)) : realQuadField d) z := by simpa [hC_ne] using hmu.mul_left C_lip⁻¹
  rw [hfold, hs_inl.tsum_prod]; simp_rw [hlip]; rw [hs_rhs.tsum_mul_left C_lip, show kernelFourierConst d k 𝔫 ψ = 2 * C_lip by unfold kernelFourierConst; dsimp only [C_lip]; ring]; ring

private lemma summable_exp_neg_two_pi_sum_realEmb {d m : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) :
    Summable (fun μ : PosMu d m ↦ Real.exp (-2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w (μ.1 : realQuadField d))) := by
  classical
  let I := periodIdeal P' 1; let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  let toDual : PosMu d m → (ι → ℤ) := fun μ ↦ dualEquiv I ⟨(μ.1 : realQuadField d), mem_dual_periodIdeal_one hd8 P' ht1 μ.1⟩
  have hinj : Function.Injective toDual := fun _ _ h ↦ Subtype.ext (Subtype.coe_injective (congrArg (fun x : {x : realQuadField d // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦ x.1) ((dualEquiv I).injective h)))
  let e := basisOfFractionalIdeal (realQuadField d) I
  let K₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace (realQuadField d) ↦ ∑ j, |realEmb w (e j)|)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _); have hc_pos : 0 < 2 * Real.pi / K₀ := by positivity
  let f : ℤ → ℝ := fun n ↦ Real.exp (-(2 * Real.pi / K₀) * |(n : ℝ)|)
  have hfn := summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm], hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  have hpi : Summable (fun n : ι → ℤ ↦ Real.exp (-(2 * Real.pi / K₀) * ∑ j, |(n j : ℝ)|)) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]; refine summable_of_sum_le (c := (∑' n, f n) ^ Fintype.card ι) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
    let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ n ↦ f n), Finset.prod_const, Finset.card_univ])).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)
  refine (hpi.comp_injective hinj).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun μ ↦ Real.exp_le_exp.mpr ?_
  have hnn (w : InfinitePlace (realQuadField d)) : 0 ≤ realEmb w (μ.1 : realQuadField d) := (NumberField.isTotallyPositive_iff.mp μ.2.1 w (NumberField.IsTotallyReal.isReal w)).le
  have htr (j) : ((toDual μ j : ℤ) : ℝ) = ∑ w : InfinitePlace (realQuadField d), realEmb w (μ.1 : realQuadField d) * realEmb w (e j) := by
    exact_mod_cast (show ((toDual μ j : ℤ) : ℂ) = ((∑ w, realEmb w (μ.1 : realQuadField d) * realEmb w (e j) : ℝ) : ℂ) by
      rw [← Rat.cast_intCast, dualEquiv_apply, trace_eq_sum_realEmb, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  have hle : ∑ j, |(toDual μ j : ℝ)| ≤ K₀ * ∑ w, realEmb w (μ.1 : realQuadField d) := calc
    ∑ j, |(toDual μ j : ℝ)| = ∑ j, |∑ w, realEmb w (μ.1 : realQuadField d) * realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ by rw [htr]
    _ ≤ ∑ j, ∑ w, realEmb w (μ.1 : realQuadField d) * |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)])
    _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w (μ.1 : realQuadField d) := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ K₀ * ∑ w, realEmb w (μ.1 : realQuadField d) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ((Finset.le_sup' (fun w' ↦ ∑ j, |realEmb w' (e j)|) (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)
  have h1 := mul_le_mul_of_nonneg_left hle hc_pos.le; rw [← mul_assoc, div_mul_cancel₀ _ hK₀.ne'] at h1; linarith

/-- Exact Fourier coefficients of `ω_m^{(0)}(z)` at every `ν ∈ 𝓞 K_d`. -/
theorem fourierCoeff_kernelOmegaMZero {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {m : ℕ} (hm : 1 ≤ m) (ν : 𝓞 (realQuadField d)) :
    fourierCoeff (periodIdeal P' 1) (kernelOmegaMZero d k 𝔫 ψ m) (ν : realQuadField d) =
      if NumberField.IsTotallyPositive (ν : realQuadField d) then
        kernelFourierConst d k 𝔫 ψ *
          ∑ r ∈ (kernelDivisors d ν).filter (fun r ↦ (realQuadNorm d ν).natAbs / r ^ 2 = m),
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1)
      else 0 := by
  have hd : d.Prime := Fact.out; set I := periodIdeal P' 1
  have : Countable (PosMu d m) := Function.Injective.countable (f := fun μ : PosMu d m ↦ dualEquiv I ⟨(μ.1 : realQuadField d), mem_dual_periodIdeal_one hd8 P' ht1 μ.1⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.coe_injective (congrArg (fun x : {x : realQuadField d // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))} ↦ x.1) ((dualEquiv I).injective h)))
  let term : PosMu d m × ℕ → (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) → ℂ := fun p t ↦
    ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (eF ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) : realQuadField d) (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹)
  let bound : PosMu d m × ℕ → ℝ := fun p ↦ (((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * (p.2 : ℝ))) *
    Real.exp (-2 * Real.pi * ∑ w, realEmb w (p.1.1 : realQuadField d)) * Real.exp (2 * Real.pi * ∑ w, realEmb w (ν : realQuadField d))
  have hbc (n : ℕ) : ‖kernelBCChar d 𝔫 ψ n‖ ≤ 1 := by
    have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
    have h1 : ‖(legendreSym d (n : ℤ) : ℂ)‖ ≤ 1 := by rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;> simp [legendreSym, h]
    have h2 : ‖ratDirichletChar 𝔫 ψ (n : ZMod (Ideal.absNorm 𝔫.1))‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod (Ideal.absNorm 𝔫.1))
      · have hk1 : (ratDirichletChar 𝔫 ψ (hu.unit : ZMod (Ideal.absNorm 𝔫.1))) ^ Fintype.card (ZMod (Ideal.absNorm 𝔫.1))ˣ = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        rw [← hu.unit_spec]; exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hk1, norm_one])).le
      · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
    unfold kernelBCChar; rw [norm_mul]; simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  have hbound (p : PosMu d m × ℕ) (t) : ‖term p t‖ ≤ bound p := by
    have heF1 : ‖eF ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) : realQuadField d) (realLinComb I t)‖ = Real.exp (-2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w (p.1.1 : realQuadField d)) := by
      rw [← realLinCombAt_one, norm_eF_realLinCombAt]; congr 1
      have hs : ∑ w, realEmb w ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) : realQuadField d) * 1 = ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w (p.1.1 : realQuadField d) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp
      rw [hs]; ring
    have heF2 : ‖(eF (ν : realQuadField d) (realLinComb I t))⁻¹‖ = Real.exp (2 * Real.pi * ∑ w, realEmb w (ν : realQuadField d)) := by
      rw [norm_inv, ← realLinCombAt_one, norm_eF_realLinCombAt, ← Real.exp_neg]; congr 1; simp [Finset.mul_sum]
    have hS2 : 2 ≤ ∑ w : InfinitePlace (realQuadField d), realEmb w (p.1.1 : realQuadField d) := by
      obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; rw [show (∑ w, realEmb w (p.1.1 : realQuadField d)) = ∑ w ∈ Finset.univ, _ from rfl, huniv, Finset.sum_pair hne]
      have h1 : 0 < realEmb (realQuadPosPlace d) (p.1.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp p.1.2.1 _ (NumberField.IsTotallyReal.isReal _)
      have h2 : 0 < realEmb (realQuadNegPlace d) (p.1.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp p.1.2.1 _ (NumberField.IsTotallyReal.isReal _)
      have hprod : realEmb (realQuadPosPlace d) (p.1.1 : realQuadField d) * realEmb (realQuadNegPlace d) (p.1.1 : realQuadField d) = (m : ℝ) := by rw [← realQuad_norm_eq_mul_embs hd, ← Algebra.coe_norm_int]; exact_mod_cast p.1.2.2
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [sq_nonneg (realEmb (realQuadPosPlace d) (p.1.1 : realQuadField d) - realEmb (realQuadNegPlace d) (p.1.1 : realQuadField d))]
    have hexp : Real.exp (-2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w (p.1.1 : realQuadField d)) ≤ Real.exp (-2 * Real.pi * (p.2 : ℝ)) * Real.exp (-2 * Real.pi * ∑ w, realEmb w (p.1.1 : realQuadField d)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; have : (p.2 : ℝ) ≤ (p.2 : ℝ) * ∑ w, realEmb w (p.1.1 : realQuadField d) := by nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
      rw [Nat.cast_add, Nat.cast_one]; nlinarith [Real.pi_pos]
    dsimp only [term, bound]; rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, heF1, heF2]
    have hle1 : ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * ‖kernelBCChar d 𝔫 ψ (p.2 + 1)‖ ≤ ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) := mul_le_of_le_one_right (by positivity) (hbc _)
    calc ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * ‖kernelBCChar d 𝔫 ψ (p.2 + 1)‖ * (Real.exp (-2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ∑ w, realEmb w (p.1.1 : realQuadField d)) * Real.exp (2 * Real.pi * ∑ w, realEmb w (ν : realQuadField d)))
        ≤ ((p.2 + 1 : ℕ) : ℝ) ^ (k - 1) * ((Real.exp (-2 * Real.pi * (p.2 : ℝ)) * Real.exp (-2 * Real.pi * ∑ w, realEmb w (p.1.1 : realQuadField d))) * Real.exp (2 * Real.pi * ∑ w, realEmb w (ν : realQuadField d))) := by gcongr
      _ = _ := by ring
  have hs_bound : Summable bound := by
    let r : ℝ := Real.exp (-2 * Real.pi); have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr_pos.le, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hsum_r : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * (n : ℝ))) :=
      (((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (k - 1) hr_lt)).mul_left r⁻¹).congr
        fun n ↦ by rw [pow_succ', ← mul_assoc]; field_simp [hr_pos.ne']; rw [← Real.exp_natCast_mul]; ring_nf
    exact (((summable_exp_neg_two_pi_sum_realEmb (m := m) hd8 P' ht1).mul_of_nonneg hsum_r (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)).congr fun p ↦ by ring).mul_right _
  have hcoeff_eq : fourierCoeff I (kernelOmegaMZero d k 𝔫 ψ m) (ν : realQuadField d) = kernelFourierConst d k 𝔫 ψ * ∑' p : PosMu d m × ℕ,
      ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = ν then 1 else 0) := by
    change fourierCoeff (periodIdeal P' 1) _ _ = _; rw [fourierCoeff_of_mem_dual _ (mem_dual_periodIdeal_one hd8 P' ht1 ν)]
    have hint_eq (t) : kernelOmegaMZero d k 𝔫 ψ m (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ = kernelFourierConst d k 𝔫 ψ * ∑' p : PosMu d m × ℕ, term p t := by
      rw [kernelOmegaMZero_eq_qseries hd8 hk hk3 𝔫 hdN ψ hodd hm (realLinComb I t)]
      have hsf : Summable (fun p : PosMu d m × ℕ ↦ ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) *
          eF ((((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 : 𝓞 (realQuadField d)) : realQuadField d) (realLinComb I t)) :=
        ((hs_bound.of_norm_bounded (fun p ↦ hbound p t)).mul_right _).congr fun p ↦ by dsimp only [term]; rw [mul_assoc, mul_assoc, inv_mul_cancel_right₀ (by unfold eF; exact Complex.exp_ne_zero _)]; ring
      rw [← hsf.tsum_prod, mul_assoc, ← hsf.tsum_mul_right]; exact congrArg _ (tsum_congr fun p ↦ by simp only [term]; ring)
    have hint_p (p : PosMu d m × ℕ) : Integrable (term p) (volume.restrict (unitCube I)) := (integrableOn_fourierIntegrand I (isHolomorphic_eF _) _).const_mul _
    have hnorm_sum : Summable (fun p : PosMu d m × ℕ ↦ ∫ t in unitCube I, ‖term p t‖) :=
      hs_bound.of_nonneg_of_le (fun p ↦ setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ norm_nonneg _) fun p ↦ by
        have : IsFiniteMeasure (volume.restrict (unitCube I)) := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
        have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (bound p) : Integrable _ (volume.restrict (unitCube I))) (ae_of_all _ fun t ↦ hbound p t)
        simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1; exact h1
    have hterm_int (p : PosMu d m × ℕ) : (∫ t in unitCube I, term p t) = ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = ν then 1 else 0) := by
      dsimp only [term]; rw [integral_const_mul, ← fourierCoeff_of_mem_dual _ (mem_dual_periodIdeal_one hd8 P' ht1 ν), fourierCoeff_eF_periodIdeal_one hd8 P' ht1]
    rw [setIntegral_congr_fun (show MeasurableSet (unitCube I) from MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ hint_eq t,
      integral_const_mul, ← integral_tsum_of_summable_integral_norm hint_p hnorm_sum, tsum_congr hterm_int]
  rw [hcoeff_eq]; split_ifs with hν_pos
  · have hnorm_ν_pos : 0 < realQuadNorm d ν := by
      have h1 : 0 < realEmb (realQuadPosPlace d) (ν : realQuadField d) := NumberField.isTotallyPositive_iff.mp hν_pos _ (NumberField.IsTotallyReal.isReal _)
      have h2 : 0 < realEmb (realQuadNegPlace d) (ν : realQuadField d) := NumberField.isTotallyPositive_iff.mp hν_pos _ (NumberField.IsTotallyReal.isReal _)
      have hq : (0 : ℚ) < Algebra.norm ℚ (ν : realQuadField d) := by rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, realQuad_norm_eq_mul_embs hd]; exact mul_pos h1 h2
      rw [realQuadNorm]; exact_mod_cast (by rwa [← Algebra.coe_norm_int] at hq : ((0 : ℤ) : ℚ) < ((Algebra.norm ℤ ν : ℤ) : ℚ))
    let S := (kernelDivisors d ν).filter (fun r ↦ (realQuadNorm d ν).natAbs / r ^ 2 = m)
    have hμ_ex : ∀ r ∈ S, ∃ μ : PosMu d m, ((r : ℕ) : 𝓞 (realQuadField d)) * μ.1 = ν := fun r hr ↦ by
      have hr_mem := Finset.mem_filter.mp hr; have hr_pos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr_mem.1).1; obtain ⟨μ, hμ⟩ := (Finset.mem_filter.mp hr_mem.1).2
      have hμ_pos : NumberField.IsTotallyPositive (μ : realQuadField d) := NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
        change 0 < realEmb w (μ : realQuadField d); have hw : 0 < realEmb w (ν : realQuadField d) := NumberField.isTotallyPositive_iff.mp hν_pos w (NumberField.IsTotallyReal.isReal w)
        have heq : realEmb w (ν : realQuadField d) = (r : ℝ) * realEmb w (μ : realQuadField d) := by rw [hμ]; simp
        have hr_r : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos; nlinarith
      have hμ_norm : realQuadNorm d μ = (m : ℤ) := by
        have hn_eq : realQuadNorm d ν = (r : ℤ) ^ 2 * realQuadNorm d μ := by rw [hμ, realQuadNorm, map_mul, ← realQuadNorm, ← realQuadNorm, realQuadNorm_natCast hd r]
        have hnat : (realQuadNorm d ν).natAbs = r ^ 2 * (realQuadNorm d μ).natAbs := by simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hn_eq
        have hμ_nn : 0 ≤ realQuadNorm d μ := by have : (0 : ℤ) < (r : ℤ) ^ 2 := pow_pos (Int.natCast_pos.mpr hr_pos) 2; nlinarith
        have hdiv : (realQuadNorm d ν).natAbs / r ^ 2 = (realQuadNorm d μ).natAbs := by rw [hnat, Nat.mul_div_cancel_left _ (pow_pos hr_pos 2)]
        omega
      exact ⟨⟨μ, hμ_pos, hμ_norm⟩, hμ.symm⟩
    choose μOf hμOf using hμ_ex; let T : Finset (PosMu d m × ℕ) := S.attach.image fun x ↦ (μOf x.1 x.2, x.1 - 1)
    have htsum_eq : (∑' p : PosMu d m × ℕ, ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = ν then 1 else 0)) =
        ∑ p ∈ T, ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = ν then 1 else 0) := by
      refine tsum_eq_sum fun p hp ↦ ?_; split_ifs with heq
      · exfalso; apply hp; simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        have hn_eq : realQuadNorm d ν = ((p.2 + 1 : ℕ) : ℤ) ^ 2 * (m : ℤ) := by rw [← heq, realQuadNorm, map_mul, ← realQuadNorm, ← realQuadNorm, realQuadNorm_natCast hd (p.2 + 1), p.1.2.2]
        have hnat : (realQuadNorm d ν).natAbs = (p.2 + 1) ^ 2 * m := by have hna := congrArg Int.natAbs hn_eq; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at hna; exact hna
        have hpS : p.2 + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨(p.2 + 1) * m, by rw [hnat]; ring⟩, by positivity⟩, ⟨p.1.1, heq.symm⟩⟩,
          by rw [hnat, Nat.mul_div_cancel_left _ (pow_pos (Nat.succ_pos _) 2)]⟩
        refine ⟨p.2 + 1, hpS, Prod.ext (Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (by rw [hμOf (p.2 + 1) hpS, heq]))) (Nat.succ_sub_one p.2)⟩
      · simp
    rw [htsum_eq]
    have hinj_T : Set.InjOn (fun x : {r // r ∈ S} ↦ (μOf x.1 x.2, x.1 - 1)) ↑S.attach := fun x _ y _ hxy ↦ by
      have hr1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1; have hr2 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).1
      have hs := congrArg Prod.snd hxy; dsimp only at hs; exact Subtype.ext (by omega)
    rw [Finset.sum_image hinj_T]
    have hcongr : ∀ x ∈ S.attach, ((x.1 - 1 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (x.1 - 1 + 1) *
        (if ((x.1 - 1 + 1 : ℕ) : 𝓞 (realQuadField d)) * (μOf x.1 x.2).1 = ν then 1 else 0) = kernelBCChar d 𝔫 ψ x.1 * (x.1 : ℂ) ^ (k - 1) := fun x _ ↦ by
      have hr1 : 1 ≤ x.1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1; simp only [Nat.sub_add_cancel hr1, hμOf x.1 x.2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_attach S fun r ↦ kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1)]
  · have hzero : ∀ p : PosMu d m × ℕ, ((p.2 + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (p.2 + 1) * (if ((p.2 + 1 : ℕ) : 𝓞 (realQuadField d)) * p.1.1 = ν then 1 else 0) = 0 := fun p ↦ by
      split_ifs with heq
      · exfalso; apply hν_pos; refine NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_; change 0 < realEmb w (ν : realQuadField d)
        have h1 : 0 < realEmb w (p.1.1 : realQuadField d) := NumberField.isTotallyPositive_iff.mp p.1.2.1 w (NumberField.IsTotallyReal.isReal w)
        have h2 : realEmb w (ν : realQuadField d) = ((p.2 + 1 : ℕ) : ℝ) * realEmb w (p.1.1 : realQuadField d) := by rw [← heq]; simp only [map_mul, map_natCast]
        rw [h2]; positivity
      · simp
    rw [tsum_congr hzero, tsum_zero, mul_zero]

end Lib.HilbertGalois.Rational
