module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelMajorant
import Lib.HilbertGalois.Rational.KernelTorusUnfold
import Lib.HilbertGalois.Rational.ResidueIntegral
import Lib.HilbertGalois.Rational.ShiftedBasis
import Lib.HilbertGalois.Rational.ShiftedKloostermanCongr
import Lib.HilbertGalois.Rational.ShiftedLatticeAction
import Lib.HilbertGalois.Rational.ShiftedPeriodCovolume
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Shifted torus unfolding of `shiftedOmegaMPos`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory Module NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma mem_dual_shiftedPeriod_div {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {νB : 𝓞 (realQuadField d)} (hνB : νB ∈ shiftedSqConjIdeal d 𝔟) :
    (νB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d) ∈ FractionalIdeal.dual ℤ ℚ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
  have : Fact d.Prime := ⟨hd⟩; have hB_ne := absNorm_quadIdeal_ne_zero 𝔟; have hB0 : (Ideal.absNorm 𝔟.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne; have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  rw [FractionalIdeal.mem_dual (Units.ne_zero (shiftedPeriod d 𝔟))]; intro y hy; obtain ⟨Y, hY, hYy⟩ := (mem_shiftedPeriod_iff hd hd8 𝔟 y).mp hy; obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have htr_gal : ∀ x : realQuadField d, Algebra.trace ℚ (realQuadField d) (quadGalAut d x) = Algebra.trace ℚ (realQuadField d) x := fun x ↦ by
    apply Rat.cast_injective (α := ℂ); have h1 := trace_eq_sum_realEmb (quadGalAut d x); have h2 := trace_eq_sum_realEmb x
    rw [huniv, Finset.sum_pair hne, ← realEmb_negPlace_eq_posPlace_conj hd, realEmb_negPlace_eq_posPlace_conj hd (quadGalAut d x), quadGalAut_sq hd, add_comm] at h1; rw [huniv, Finset.sum_pair hne] at h2; exact h1.trans h2.symm
  have hgal_prod : quadGalAut d (((νB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) * y) =
      (algebraMap ℚ (realQuadField d) ((Ideal.absNorm 𝔟.1 : ℚ) ^ 2 * (d : ℚ)))⁻¹ * ((realQuadConj d νB * Y * realQuadSqrtInt d : 𝓞 (realQuadField d)) : realQuadField d) := by
    have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := (realQuadSqrtMem_sq_and_ne hd).1
    have h2 : quadGalAut d y = (Y : realQuadField d) / ((Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d) := eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr hB_ne) (realQuadSqrtMem_sq_and_ne hd).2) (by rw [mul_comm, hYy])
    rw [map_mul, map_div₀, map_natCast, h2]; push_cast; change (realQuadConj d νB : realQuadField d) / _ * _ = _ * ((realQuadConj d νB : realQuadField d) * (Y : realQuadField d) * realQuadSqrtMem d)
    field_simp [Nat.cast_ne_zero.mpr hB_ne, (realQuadSqrtMem_sq_and_ne hd).2, Nat.cast_ne_zero.mpr hd.ne_zero]; rw [hsq]
  have htr_eq : Algebra.trace ℚ (realQuadField d) (((realQuadConj d νB * Y * realQuadSqrtInt d : 𝓞 (realQuadField d)) : realQuadField d)) = (realQuadTrace d (realQuadConj d νB * Y * realQuadSqrtInt d) : ℚ) := by rw [← Algebra.coe_trace_int]; rfl
  obtain ⟨s, hs⟩ := realQuadTrace_mul_sqrt_dvd_d hd hd8 νB Y; obtain ⟨q, hq⟩ := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hνB hY).2.2
  have hs_q : realQuadTrace d (realQuadConj d νB * Y * realQuadSqrtInt d) = (d : ℤ) * ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 * q) := by rw [hs, show s = realQuadSymp d νB Y by rw [realQuadSymp, hs, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero)], hq]
  refine ⟨q, ?_⟩; rw [Algebra.traceForm_apply, ← htr_gal, hgal_prod, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, htr_eq, hs_q]; push_cast; field_simp [hB0, hd0]; rfl

private lemma integrable_and_integral_basisEmb_shifted {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {f : (InfinitePlace (realQuadField d) → ℝ) → ℂ} (hf : Integrable (fun p : ℝ × ℝ ↦ f (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2))) :
    Integrable (fun t : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ ↦ f (basisEmbRealEquiv (shiftedPeriod d 𝔟) t)) ∧
    ∫ t : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ, f (basisEmbRealEquiv (shiftedPeriod d 𝔟) t) =
      (Real.sqrt d : ℂ) * ∫ x₁ : ℝ, ∫ x₂ : ℝ, f (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂) := by
  let I := shiftedPeriod d 𝔟; let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)); obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have hcard : Fintype.card ι = 2 := by rw [card_chooseBasis_eq_card_infinitePlace I, ← Finset.card_univ (α := InfinitePlace (realQuadField d)), huniv, Finset.card_pair hne]
  let eι : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let eW : Fin 2 ≃ InfinitePlace (realQuadField d) := ⟨fun i ↦ if i = 0 then realQuadPosPlace d else realQuadNegPlace d, fun w ↦ if w = realQuadPosPlace d then 0 else 1, fun i ↦ by fin_cases i <;> simp [hne.symm], fun w ↦ by rcases (by simpa [huniv] using Finset.mem_univ w : w = realQuadPosPlace d ∨ w = realQuadNegPlace d) with rfl | rfl <;> simp [hne.symm]⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ realEmb (eW i) (basisOfFractionalIdeal (realQuadField d) I (eι j))
  have hM_abs : |M.det| = (Real.sqrt d)⁻¹ := abs_det_basisEmb_shiftedPeriod_aux hd hd8 𝔟 eι eW rfl rfl
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos); have hM_det : M.det ≠ 0 := fun h ↦ by rw [h, abs_zero] at hM_abs; exact (inv_pos.mpr hsqrt_pos).ne' hM_abs.symm
  let g : (Fin 2 → ℝ) → ℂ := fun p ↦ f (fun w ↦ if w = realQuadPosPlace d then p 0 else p 1); have hg_int : Integrable g := ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr hf; let Φ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) eι
  have hcomp_eq : (fun u : Fin 2 → ℝ ↦ f (basisEmbRealEquiv I (Φ u))) = fun u ↦ g (Matrix.toLin' M u) := by
    ext u; dsimp only [g]; congr 1; ext w
    have hlin : ∀ i : Fin 2, (Matrix.toLin' M u) i = basisEmbRealEquiv I (Φ u) (eW i) := fun i ↦ by rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisEmbRealEquiv_apply, ← eι.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp [M, Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, mul_comm]
    rcases (by simpa [huniv] using Finset.mem_univ w : w = realQuadPosPlace d ∨ w = realQuadNegPlace d) with rfl | rfl <;> simp [hne.symm, hlin 0, hlin 1] <;> rfl
  have hME : MeasurableEmbedding (Matrix.toLin' M) := ((Matrix.toLin' M).equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hM_det)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hgM_int : Integrable (fun u : Fin 2 → ℝ ↦ g (Matrix.toLin' M u)) := by rw [show (fun u ↦ g (Matrix.toLin' M u)) = g ∘ Matrix.toLin' M from rfl, ← hME.integrable_map_iff, Real.map_matrix_volume_pi_eq_smul_volume_pi hM_det]; exact hg_int.smul_measure ENNReal.ofReal_lt_top.ne
  refine ⟨by rw [← (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) eι).integrable_comp_emb Φ.measurableEmbedding]; change Integrable (fun u : Fin 2 → ℝ ↦ f (basisEmbRealEquiv I (Φ u))); rwa [hcomp_eq], ?_⟩
  have hRHS : ∫ x₁ : ℝ, ∫ x₂ : ℝ, f (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂) = ∫ p : Fin 2 → ℝ, g p := by rw [← integral_prod _ hf, show (volume.prod volume : Measure (ℝ × ℝ)) = volume from rfl, ← (volume_preserving_finTwoArrow ℝ).integral_comp' (g := fun p : ℝ × ℝ ↦ f (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2))]; rfl
  have hLHS : ∫ t : ι → ℝ, f (basisEmbRealEquiv I t) = ∫ u : Fin 2 → ℝ, g (Matrix.toLin' M u) := by rw [← (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) eι).integral_comp']; exact integral_congr_ae (ae_of_all _ fun u ↦ congrFun hcomp_eq u)
  rw [hLHS, hRHS, ← hME.integral_map g, Real.map_matrix_volume_pi_eq_smul_volume_pi hM_det, integral_smul_measure, abs_inv, hM_abs, inv_inv, ENNReal.toReal_ofReal hsqrt_pos.le, Complex.real_smul]

private lemma integral_add_tsum_unitCube {ι : Type*} [Fintype ι] [DecidableEq ι] {h : (ι → ℝ) → ℂ} (hh : Integrable h) (t₀ : ι → ℝ) :
    (∑' n : ι → ℤ, ∫ t in Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1), h (t + t₀ + fun i ↦ (n i : ℝ))) = ∫ t : ι → ℝ, h t := by
  let D : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1; let S : (ι → ℤ) → Set (ι → ℝ) := fun n ↦ Set.pi Set.univ fun i ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun m n hmn ↦ Set.disjoint_left.mpr fun x hm hn ↦ hmn <| funext fun i ↦ (Int.floor_eq_iff.mpr (hm i (Set.mem_univ i))).symm.trans (Int.floor_eq_iff.mpr (hn i (Set.mem_univ i)))
  have hSuniv : ⋃ n : ι → ℤ, S n = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨fun i ↦ ⌊x i⌋, fun i _ ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩
  have hS_eq : ∀ n : ι → ℤ, ∫ t in S n, h (t + t₀) = ∫ t in Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1), h (t + t₀ + fun i ↦ (n i : ℝ)) := fun n ↦ by
    let a : ι → ℝ := fun i ↦ (n i : ℝ)
    have him : (fun t ↦ t + a) '' D = S n := by ext x; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, S, D]; exact ⟨fun ⟨t, ht, htx⟩ i ↦ by rw [← htx]; exact ⟨by simp [a]; linarith [ht i], by simp [a]; linarith [ht i]⟩, fun hx ↦ ⟨x - a, fun i ↦ ⟨by simp [a]; linarith [hx i], by simp [a]; linarith [hx i]⟩, sub_add_cancel x a⟩⟩
    rw [← him, (measurePreserving_add_right volume a).setIntegral_image_emb (measurableEmbedding_addRight a) _ D]; exact (setIntegral_congr_set (by rw [volume_pi]; exact Measure.pi_Ico_ae_eq_pi_Icc : D =ᵐ[volume] Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1)).trans (setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ by dsimp [a]; ring_nf)
  simp_rw [← hS_eq]; rw [← integral_iUnion (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hSdisj (by rw [hSuniv]; exact (hh.comp_add_right t₀).integrableOn), hSuniv, setIntegral_univ]; exact integral_add_right_eq_self h t₀

private lemma norm_div_sq_add_mul {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    {Y₀ W : 𝓞 (realQuadField d)} (hY₀ : Y₀ ∈ shiftedSqConjIdeal d 𝔟) (hW : W ∈ shiftedSqConjIdeal d 𝔟) (M : ℤ) :
    let B : ℤ := Ideal.absNorm 𝔟.1; realQuadNorm d (Y₀ + (M : 𝓞 (realQuadField d)) * W) / B ^ 2 = realQuadNorm d Y₀ / B ^ 2 + M * (realQuadTrace d (realQuadConj d Y₀ * W) / B ^ 2) + M ^ 2 * (realQuadNorm d W / B ^ 2) := by
  dsimp only; have hB0 : (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟))
  obtain ⟨q₁, hq₁⟩ := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hY₀ hW).1; obtain ⟨q₂, hq₂⟩ := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hY₀ hW).2.1; obtain ⟨q₃, hq₃⟩ := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hW hW).1
  rw [realQuadNorm_add_mul_int Fact.out hd8 M Y₀ W, hq₁, hq₂, hq₃, show (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 * q₁ + M * ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 * q₂) + M ^ 2 * ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 * q₃) = (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 * (q₁ + M * q₂ + M ^ 2 * q₃) by ring,
    Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0]

private lemma shiftedPoly_normSq_im_one {d N f' N₁' B : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (hN : f' * N₁' = N) (hB : B ≠ 0) {X : KernelVec d} (hB_dvd : (B : ℤ) ^ 2 ∣ realQuadNorm d X.y) (w : HilbertHalfSpace (realQuadField d)) (him₁ : (w (realQuadPosPlace d)).im = 1) (him₂ : (w (realQuadNegPlace d)).im = 1) :
    let M := shiftedMatrix d N f' B X; let A : ℝ := realEmb (realQuadPosPlace d) (M 0 0); let B₁ : ℝ := realEmb (realQuadPosPlace d) (M 0 1); let B₂ : ℝ := realEmb (realQuadPosPlace d) (M 1 0); let C : ℝ := realEmb (realQuadPosPlace d) (M 1 1)
    let x₁ : ℝ := (w (realQuadPosPlace d)).re; let x₂ : ℝ := (w (realQuadNegPlace d)).re
    ‖kernelPolyMatrix d M w‖ ^ 2 = A ^ 2 + (A * x₂ + B₁) ^ 2 + (A * x₁ + B₂) ^ 2 + (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 + 2 * ((f' : ℝ) ^ 2 * (d : ℝ) * (shiftedQuadLat d N₁' B X : ℝ)) := by
  dsimp only; have hB0 : (B : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hmul : (X.y : realQuadField d) * quadGalAut d (X.y : realQuadField d) = (realQuadNorm d X.y : realQuadField d) := by simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (realQuadConj_mul_self hd hd8 X.y)
  have hdiv : ((B : realQuadField d) ^ 2) * ((realQuadNorm d X.y / (B : ℤ) ^ 2 : ℤ) : realQuadField d) = (realQuadNorm d X.y : realQuadField d) := by exact_mod_cast Int.mul_ediv_cancel' hB_dvd
  have hN' : (N : realQuadField d) = (f' : realQuadField d) * (N₁' : realQuadField d) := by exact_mod_cast hN.symm
  have hdet_K : (shiftedMatrix d N f' B X).det = -(((f' : realQuadField d) ^ 2 * (d : realQuadField d)) * (shiftedQuadLat d N₁' B X : realQuadField d)) := by
    simp only [shiftedMatrix, shiftedQuadLat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; rw [hN']; field_simp [hB0]; rw [mul_assoc _ (X.y : realQuadField d), hmul, ← hdiv, (realQuadSqrtMem_sq_and_ne hd).1]; ring
  have hdet := congrArg (realEmb (realQuadPosPlace d)) hdet_K; rw [Matrix.det_fin_two] at hdet; simp only [map_sub, map_mul, map_neg, map_pow, map_natCast, map_intCast] at hdet
  rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [kernelPolyMatrix]
  rw [show (w (realQuadPosPlace d) : ℂ) = ((w (realQuadPosPlace d)).re : ℂ) + Complex.I by apply Complex.ext <;> simp [him₁], show (w (realQuadNegPlace d) : ℂ) = ((w (realQuadNegPlace d)).re : ℂ) + Complex.I by apply Complex.ext <;> simp [him₂]]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]; linear_combination -2 * hdet

private lemma shiftedTerm_unitCube_bound {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ (∀ (X : shiftedFiber d 𝔫 ψ 𝔟 m) (t : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ),
        kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X.1) (realLinComb (shiftedPeriod d 𝔟) t) ≠ 0) ∧
      (∀ (X : shiftedFiber d 𝔫 ψ 𝔟 m), ∀ t ∈ unitCube (shiftedPeriod d 𝔟),
        ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1 (realLinComb (shiftedPeriod d 𝔟) t)‖ ≤ K₀ * ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1 (fun _ ↦ UpperHalfPlane.I)‖) := by
  have hd : d.Prime := Fact.out; obtain ⟨hN, hf', -, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ; have hB_ne : Ideal.absNorm 𝔟.1 ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟
  have hf'p : (0 : ℝ) < kernelModulus 𝔫 ψ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf'); have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos; have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ι := Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  have hc : Continuous (fun t : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace (realQuadField d) ↦ |(realLinComb (shiftedPeriod d 𝔟) t w : ℂ).re|) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun w _ ↦ by simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hc.continuousOn
  let R : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace (realQuadField d) ↦ |(realLinComb (shiftedPeriod d 𝔟) t₀ w : ℂ).re|) 1
  let K_sq : ℝ := 1 + 2 * (2 + 2 * R ^ 2) + (4 + 4 * R ^ 4 + 8 * R ^ 2 * (2 + 2 * R ^ 2)) + 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _); have hK_sq_pos : 0 < K_sq := by dsimp [K_sq]; positivity
  refine ⟨K_sq ^ ((k : ℝ) / 2), Real.rpow_pos_of_pos hK_sq_pos _, fun X t ↦ ?_, fun X t ht ↦ ?_⟩
  · have hnorm := shiftedPoly_normSq_im_one hd hd8 hN hB_ne (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 X.2.1 X.2.1).1 (realLinComb (shiftedPeriod d 𝔟) t) (by simp [realLinComb]) (by simp [realLinComb])
    rw [X.2.2] at hnorm; push_cast at hnorm; have hpos : 0 < ‖kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X.1) (realLinComb (shiftedPeriod d 𝔟) t)‖ ^ 2 := by rw [hnorm]; positivity
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
  · let M := shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X.1; let w := realLinComb (shiftedPeriod d 𝔟) t; let w₀ : HilbertHalfSpace (realQuadField d) := fun _ ↦ UpperHalfPlane.I
    have hB_dvd := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 X.2.1 X.2.1).1; have hw_sq := shiftedPoly_normSq_im_one hd hd8 hN hB_ne hB_dvd w (by simp [w, realLinComb]) (by simp [w, realLinComb])
    have hw₀_sq := shiftedPoly_normSq_im_one hd hd8 hN hB_ne hB_dvd w₀ rfl rfl; have hIre : (UpperHalfPlane.I).re = 0 := by simp
    dsimp only [w₀] at hw₀_sq; simp only [hIre, mul_zero, add_zero, zero_add] at hw₀_sq
    set A : ℝ := realEmb (realQuadPosPlace d) (M 0 0); set B₁ : ℝ := realEmb (realQuadPosPlace d) (M 0 1); set B₂ : ℝ := realEmb (realQuadPosPlace d) (M 1 0); set C : ℝ := realEmb (realQuadPosPlace d) (M 1 1)
    set x₁ : ℝ := (w (realQuadPosPlace d)).re; set x₂ : ℝ := (w (realQuadNegPlace d)).re; set S : ℝ := ‖kernelPolyMatrix d M w‖ ^ 2
    have hxr : ∀ v : InfinitePlace (realQuadField d), (w v).re ^ 2 ≤ R ^ 2 := fun v ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((le_trans (Finset.le_sup' (fun u : InfinitePlace (realQuadField d) ↦ |(realLinComb (shiftedPeriod d 𝔟) t u : ℂ).re|) (Finset.mem_univ v)) (ht₀ ht)).trans (le_max_left _ _)) 2
    have hlat_nn : 0 ≤ 2 * ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) * (shiftedQuadLat d (kernelCofactor 𝔫 ψ) (Ideal.absNorm 𝔟.1) X.1 : ℝ)) := by rw [X.2.2]; positivity
    have hA_le : A ^ 2 ≤ S := by dsimp [S]; rw [hw_sq]; linarith [sq_nonneg (A * x₂ + B₁), sq_nonneg (A * x₁ + B₂), sq_nonneg (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C)]
    have hT2 : (A * x₂ + B₁) ^ 2 ≤ S := by dsimp [S]; rw [hw_sq]; linarith [sq_nonneg A, sq_nonneg (A * x₁ + B₂), sq_nonneg (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C)]
    have hT3 : (A * x₁ + B₂) ^ 2 ≤ S := by dsimp [S]; rw [hw_sq]; linarith [sq_nonneg A, sq_nonneg (A * x₂ + B₁), sq_nonneg (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C)]
    have hT4 : (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 ≤ S := by dsimp [S]; rw [hw_sq]; linarith [sq_nonneg A, sq_nonneg (A * x₂ + B₁), sq_nonneg (A * x₁ + B₂)]
    have hT5 : 2 * ((kernelModulus 𝔫 ψ : ℝ) ^ 2 * (d : ℝ) * (shiftedQuadLat d (kernelCofactor 𝔫 ψ) (Ideal.absNorm 𝔟.1) X.1 : ℝ)) ≤ S := by dsimp [S]; rw [hw_sq]; linarith [sq_nonneg A, sq_nonneg (A * x₂ + B₁), sq_nonneg (A * x₁ + B₂), sq_nonneg (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C)]
    have hB_le : ∀ u v : ℝ, (A * v + u) ^ 2 ≤ S → v ^ 2 ≤ R ^ 2 → u ^ 2 ≤ (2 + 2 * R ^ 2) * S := fun u v huv hv ↦ by
      have h1 : u ^ 2 ≤ 2 * (A * v + u) ^ 2 + 2 * (A * v) ^ 2 := by nlinarith [sq_nonneg (A * v + u + A * v)]
      have h2 : (A * v) ^ 2 ≤ R ^ 2 * S := by rw [mul_pow, mul_comm (R ^ 2) S]; exact mul_le_mul hA_le hv (sq_nonneg _) (by positivity)
      linarith
    have hB₁_le := hB_le B₁ x₂ hT2 (hxr _); have hB₂_le := hB_le B₂ x₁ hT3 (hxr _)
    have hC_le : C ^ 2 ≤ (4 + 4 * R ^ 4 + 8 * R ^ 2 * (2 + 2 * R ^ 2)) * S := by
      set t₁ := A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C
      have h1 : C ^ 2 ≤ 4 * (t₁ ^ 2 + (A * x₁ * x₂) ^ 2 + (B₁ * x₁) ^ 2 + (B₂ * x₂) ^ 2) := by rw [show C = t₁ - A * x₁ * x₂ - B₁ * x₁ - B₂ * x₂ by dsimp [t₁]; ring]; nlinarith [sq_nonneg (t₁ + A * x₁ * x₂), sq_nonneg (t₁ + B₁ * x₁), sq_nonneg (t₁ + B₂ * x₂), sq_nonneg (A * x₁ * x₂ - B₁ * x₁), sq_nonneg (A * x₁ * x₂ - B₂ * x₂), sq_nonneg (B₁ * x₁ - B₂ * x₂)]
      have hAx : (A * x₁ * x₂) ^ 2 ≤ R ^ 4 * S := by rw [mul_pow, mul_pow, mul_assoc (A ^ 2), show R ^ 4 * S = S * (R ^ 2 * R ^ 2) by ring]; exact mul_le_mul hA_le (mul_le_mul (hxr _) (hxr _) (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)
      have hBx1 : (B₁ * x₁) ^ 2 ≤ (2 + 2 * R ^ 2) * R ^ 2 * S := by rw [mul_pow, show (2 + 2 * R ^ 2) * R ^ 2 * S = ((2 + 2 * R ^ 2) * S) * R ^ 2 by ring]; exact mul_le_mul hB₁_le (hxr _) (sq_nonneg _) (by positivity)
      have hBx2 : (B₂ * x₂) ^ 2 ≤ (2 + 2 * R ^ 2) * R ^ 2 * S := by rw [mul_pow, show (2 + 2 * R ^ 2) * R ^ 2 * S = ((2 + 2 * R ^ 2) * S) * R ^ 2 by ring]; exact mul_le_mul hB₂_le (hxr _) (sq_nonneg _) (by positivity)
      linarith
    have hS₀_le : ‖kernelPolyMatrix d M w₀‖ ^ 2 ≤ K_sq * S := by rw [hw₀_sq]; dsimp [K_sq]; linarith
    have hS_pos : 0 < S := by dsimp [S]; rw [hw_sq, X.2.2]; push_cast; positivity
    have hS₀_pos : 0 < ‖kernelPolyMatrix d M w₀‖ ^ 2 := by rw [hw₀_sq, X.2.2]; push_cast; positivity
    have hpow_le : ‖kernelPolyMatrix d M w‖ ^ (-(k : ℤ)) ≤ K_sq ^ ((k : ℝ) / 2) * ‖kernelPolyMatrix d M w₀‖ ^ (-(k : ℤ)) := by
      have h1 : (K_sq⁻¹ * ‖kernelPolyMatrix d M w₀‖ ^ 2) ≤ S := by rw [inv_mul_le_iff₀ hK_sq_pos]; exact hS₀_le
      have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hK_sq_pos) hS₀_pos) h1 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_two)
      rw [Real.mul_rpow (inv_pos.mpr hK_sq_pos).le hS₀_pos.le, Real.inv_rpow hK_sq_pos.le, ← Real.rpow_neg hK_sq_pos.le, show -(-(k : ℝ) / 2) = (k : ℝ) / 2 by ring] at h2
      have hpow_eq : ∀ z : HilbertHalfSpace (realQuadField d), ‖kernelPolyMatrix d M z‖ ^ (-(k : ℤ)) = (‖kernelPolyMatrix d M z‖ ^ 2) ^ (-(k : ℝ) / 2) := fun z ↦ by rw [← Real.rpow_intCast _ (-(k : ℤ)), ← Real.rpow_natCast (‖kernelPolyMatrix d M z‖) 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      rw [hpow_eq w, hpow_eq w₀]; exact h2
    simp only [shiftedTerm, norm_mul, norm_zpow]; exact (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)).trans_eq (by ring)

private noncomputable def basisY₀ {d : ℕ} (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {M : ℕ} (f : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin M) : 𝓞 (realQuadField d) := ∑ j, ((f j : ℕ) : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j
private noncomputable def basisW {d : ℕ} (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (n : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ) : 𝓞 (realQuadField d) := ∑ j, (n j : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j

private lemma posShiftedFiber_toFun_mem {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m a : ℕ)
    (f : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin (Ideal.absNorm 𝔫.1 * (a + 1)))
    (hdvd : ((kernelCofactor 𝔫 ψ * (a + 1) : ℕ) : ℤ) ∣ realQuadNorm d (basisY₀ 𝔟 f) / ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) (n : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ) :
    let Y := basisY₀ 𝔟 f + ((Ideal.absNorm 𝔫.1 * (a + 1) : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 n; let D : ℤ := ((kernelCofactor 𝔫 ψ * (a + 1) : ℕ) : ℤ)
    Y ∈ shiftedSqConjIdeal d 𝔟 ∧ shiftedQuadLat d (kernelCofactor 𝔫 ψ) (Ideal.absNorm 𝔟.1) ⟨(a + 1 : ℤ), Y, -((realQuadNorm d Y / (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / D)⟩ = (d : ℤ) * (m : ℤ) := by
  let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let B := Ideal.absNorm 𝔟.1; let M := N * (a + 1); let D : ℤ := ((N₁' * (a + 1) : ℕ) : ℤ)
  have hb_mem : ∀ j, shiftedBasisElem d 𝔟 j ∈ shiftedSqConjIdeal d 𝔟 := fun j ↦ ((shiftedBasisElem_spec hd8 𝔟).1 j).2
  have hY₀ : basisY₀ 𝔟 f ∈ shiftedSqConjIdeal d 𝔟 := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j); have hW : basisW 𝔟 n ∈ shiftedSqConjIdeal d 𝔟 := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j)
  have hMD : D ∣ (M : ℤ) := ⟨(kernelModulus 𝔫 ψ : ℤ), by dsimp [D, M, N, N₁']; rw [← (kernelModulus_mul_cofactor 𝔫 ψ).1]; push_cast; ring⟩
  have hdvd_Y : D ∣ realQuadNorm d (basisY₀ 𝔟 f + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 n) / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) := by
    rw [show basisY₀ 𝔟 f + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 n = basisY₀ 𝔟 f + ((M : ℤ) : 𝓞 (realQuadField d)) * basisW 𝔟 n by simp, norm_div_sq_add_mul hd8 𝔟 hY₀ hW (M : ℤ),
      show realQuadNorm d (basisY₀ 𝔟 f) / (B : ℤ) ^ 2 + (M : ℤ) * (realQuadTrace d (realQuadConj d (basisY₀ 𝔟 f) * basisW 𝔟 n) / (B : ℤ) ^ 2) + (M : ℤ) ^ 2 * (realQuadNorm d (basisW 𝔟 n) / (B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ) =
        (realQuadNorm d (basisY₀ 𝔟 f) / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) + (M : ℤ) * (realQuadTrace d (realQuadConj d (basisY₀ 𝔟 f) * basisW 𝔟 n) / (B : ℤ) ^ 2 + (M : ℤ) * (realQuadNorm d (basisW 𝔟 n) / (B : ℤ) ^ 2)) by ring]
    exact hdvd.add (dvd_trans hMD (dvd_mul_right (M : ℤ) _))
  refine ⟨Ideal.add_mem _ hY₀ (Ideal.mul_mem_left _ _ hW), ?_⟩; dsimp only [shiftedQuadLat]
  have hcD : D * (-((realQuadNorm d (basisY₀ 𝔟 f + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 n) / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / D)) = -(realQuadNorm d (basisY₀ 𝔟 f + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 n) / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) := by rw [mul_neg, Int.mul_ediv_cancel' hdvd_Y]
  have hD_eq : (kernelCofactor 𝔫 ψ : ℤ) * ((a : ℤ) + 1) = D := by simp [D, N₁']
  rw [hD_eq, hcD]; ring

private def posShiftedFiberAtEquiv {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m a : ℕ) :
    ({ f : (Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin (Ideal.absNorm 𝔫.1 * (a + 1))) //
        ((kernelCofactor 𝔫 ψ * (a + 1) : ℕ) : ℤ) ∣ realQuadNorm d (basisY₀ 𝔟 f) / ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2) + (d : ℤ) * (m : ℤ) } ×
      (Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ)) ≃ { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a = (a + 1 : ℤ) } :=
  let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let B := Ideal.absNorm 𝔟.1; let M := N * (a + 1); let D : ℤ := ((N₁' * (a + 1) : ℕ) : ℤ)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) (Nat.succ_pos a); have hM_posZ : 0 < (M : ℤ) := Int.natCast_pos.mpr hM_pos
  have hMD : D ∣ (M : ℤ) := ⟨(kernelModulus 𝔫 ψ : ℤ), by dsimp [D, M, N, N₁']; rw [← (kernelModulus_mul_cofactor 𝔫 ψ).1]; push_cast; ring⟩
  have hb_mem : ∀ j, shiftedBasisElem d 𝔟 j ∈ shiftedSqConjIdeal d 𝔟 := fun j ↦ ((shiftedBasisElem_spec hd8 𝔟).1 j).2
  { toFun := fun p ↦ ⟨⟨⟨((a + 1 : ℕ) : ℤ), basisY₀ 𝔟 p.1.1 + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 p.2, -((realQuadNorm d (basisY₀ 𝔟 p.1.1 + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 p.2) / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / D)⟩, posShiftedFiber_toFun_mem hd8 𝔫 ψ 𝔟 m a p.1.1 p.1.2 p.2⟩, rfl⟩
    invFun := fun X ↦
      let hEx := ((shiftedBasisElem_spec hd8 𝔟).2 X.1.1.y).mp X.1.2.1; let c := Classical.choose hEx; let f := fun j ↦ finMod (c j) M hM_pos; let n := fun j ↦ c j / (M : ℤ); let Y₀ := basisY₀ 𝔟 f; let W := basisW 𝔟 n
      have hY₀ : Y₀ ∈ shiftedSqConjIdeal d 𝔟 := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j); have hW : W ∈ shiftedSqConjIdeal d 𝔟 := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j)
      have hy_eq : X.1.1.y = Y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * W := by rw [(Classical.choose_spec hEx).1]; dsimp only [Y₀, W, basisY₀, basisW]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [show (c j : 𝓞 (realQuadField d)) = ((f j : ℕ) : 𝓞 (realQuadField d)) + (M : 𝓞 (realQuadField d)) * (n j : 𝓞 (realQuadField d)) from by exact_mod_cast finMod_spec (c j) M hM_pos]; ring
      have hdvd_Y : D ∣ realQuadNorm d X.1.1.y / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) := ⟨-X.1.1.c, by have h2 := X.1.2.2; dsimp only [shiftedQuadLat] at h2; rw [X.2] at h2; dsimp [D]; linarith⟩
      have hdvd₀ : D ∣ realQuadNorm d Y₀ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) := by
        rw [hy_eq, show Y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * W = Y₀ + ((M : ℤ) : 𝓞 (realQuadField d)) * W by simp, norm_div_sq_add_mul hd8 𝔟 hY₀ hW (M : ℤ),
          show realQuadNorm d Y₀ / (B : ℤ) ^ 2 + (M : ℤ) * (realQuadTrace d (realQuadConj d Y₀ * W) / (B : ℤ) ^ 2) + (M : ℤ) ^ 2 * (realQuadNorm d W / (B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ) = (realQuadNorm d Y₀ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) + (M : ℤ) * (realQuadTrace d (realQuadConj d Y₀ * W) / (B : ℤ) ^ 2 + (M : ℤ) * (realQuadNorm d W / (B : ℤ) ^ 2)) by ring] at hdvd_Y
        exact (dvd_add_left (dvd_trans hMD (dvd_mul_right (M : ℤ) _))).mp hdvd_Y
      ⟨⟨f, hdvd₀⟩, n⟩
    left_inv := fun ⟨⟨f, hdvd⟩, n⟩ ↦ by
      let Y := basisY₀ 𝔟 f + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 n
      have hY_rep : Y = ∑ j, ((((f j : ℕ) : ℤ) + (M : ℤ) * n j : ℤ) : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j := by dsimp only [Y, basisY₀, basisW]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      have hEx := ((shiftedBasisElem_spec hd8 𝔟).2 Y).mp (Ideal.add_mem _ (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j)) (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j))))
      have hc_eq : Classical.choose hEx = fun j ↦ ((f j : ℕ) : ℤ) + (M : ℤ) * n j := funext fun j ↦ (congr_fun ((Classical.choose_spec hEx).2 _ hY_rep) j).symm
      refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (funext fun j ↦ ?_)
      · dsimp only [finMod]; rw [hc_eq]; apply Fin.ext; dsimp only; rw [add_comm, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (f j).isLt)]; exact Int.toNat_natCast (f j : ℕ)
      · dsimp only; rw [hc_eq]; dsimp only; rw [add_comm ((f j : ℕ) : ℤ), Int.mul_add_ediv_left _ _ hM_posZ.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (f j).isLt), add_zero]
    right_inv := fun X ↦ by
      let hEx := ((shiftedBasisElem_spec hd8 𝔟).2 X.1.1.y).mp X.1.2.1; let c := Classical.choose hEx
      have hy : basisY₀ 𝔟 (fun j ↦ finMod (c j) M hM_pos) + ((M : ℕ) : 𝓞 (realQuadField d)) * basisW 𝔟 (fun j ↦ c j / (M : ℤ)) = X.1.1.y := by rw [(Classical.choose_spec hEx).1]; dsimp only [basisY₀, basisW]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [show (c j : 𝓞 (realQuadField d)) = ((finMod (c j) M hM_pos : ℕ) : 𝓞 (realQuadField d)) + (M : 𝓞 (realQuadField d)) * ((c j / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) from by exact_mod_cast finMod_spec (c j) M hM_pos]; ring
      have hc_val : -((realQuadNorm d X.1.1.y / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / D) = X.1.1.c := by have h2 := X.1.2.2; dsimp only [shiftedQuadLat] at h2; rw [X.2] at h2; have hD_ne : D ≠ 0 := by { dsimp [D]; exact_mod_cast mul_ne_zero (kernelModulus_mul_cofactor 𝔫 ψ).2.2.1 (Nat.succ_ne_zero a) }; rw [show realQuadNorm d X.1.1.y / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) = D * (-X.1.1.c) by { dsimp [D]; linarith }, Int.mul_ediv_cancel_left _ hD_ne, neg_neg]
      dsimp only [c] at hy; exact Subtype.ext (Subtype.ext (KernelVec.ext X.2.symm hy (by change -((realQuadNorm d _ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / D) = X.1.1.c; rw [hy]; exact hc_val))) }

private lemma unfold_shifted_summand_eq {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (h𝔟_d : ¬ d ∣ Ideal.absNorm 𝔟.1) (m a : ℕ)
    (νB : 𝓞 (realQuadField d)) (hνB : νB ∈ shiftedSqConjIdeal d 𝔟)
    (f : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin (Ideal.absNorm 𝔫.1 * (a + 1)))
    (hdvd : ((kernelCofactor 𝔫 ψ * (a + 1) : ℕ) : ℤ) ∣ realQuadNorm d (basisY₀ 𝔟 f) / ((Ideal.absNorm 𝔟.1 : ℤ) ^ 2) + (d : ℤ) * (m : ℤ))
    (n : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ) (t : Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℝ) :
    let I := shiftedPeriod d 𝔟; let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ; let B := Ideal.absNorm 𝔟.1; let a₁ := a + 1; let M := N * a₁
    let Y₀ := basisY₀ 𝔟 f; let W := basisW 𝔟 n; let Y := Y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * W; let D : ℤ := ((N₁' * a₁ : ℕ) : ℤ)
    let c := -((realQuadNorm d Y / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / D); let c₀ := -((realQuadNorm d Y₀ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / D)
    let w₁ := realQuadPosPlace d; let w₂ := realQuadNegPlace d
    let v₀ : InfinitePlace (realQuadField d) → ℝ := fun w ↦ if w = w₁ then -realEmb w₂ (Y₀ : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d) else realEmb w₁ (Y₀ : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d)
    let v := basisEmbRealEquiv I (t + (basisEmbRealEquiv I).symm v₀ + fun j ↦ (n j : ℝ)); let A : ℝ := ((N * f' * d * a₁ : ℕ) : ℝ); let R : ℝ := (m : ℝ) / ((M : ℕ) : ℝ) ^ 2
    let ν₁ := realEmb w₁ ((νB : realQuadField d) / (B : realQuadField d)); let ν₂ := realEmb w₂ ((νB : realQuadField d) / (B : realQuadField d))
    shiftedTerm d k 𝔫 ψ 𝔟 ⟨(a₁ : ℤ), Y, c⟩ (realLinComb I t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ =
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₀, c₀⟩ * Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB Y₀ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ))) *
        (((A : ℂ) * ((v w₁ : ℂ) + Complex.I) * ((v w₂ : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((v w₁ : ℂ) + Complex.I) + (ν₂ : ℂ) * ((v w₂ : ℂ) + Complex.I)))) := by
  have hd : d.Prime := Fact.out; obtain ⟨hN, hf', hN₁', _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  let I := shiftedPeriod d 𝔟; let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let N₁' := kernelCofactor 𝔫 ψ; let B := Ideal.absNorm 𝔟.1; let a₁ := a + 1; let M := N * a₁; let Y₀ := basisY₀ 𝔟 f; let W := basisW 𝔟 n
  let Y := Y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * W; let D : ℤ := ((N₁' * a₁ : ℕ) : ℤ); let c := -((realQuadNorm d Y / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / D); let c₀ := -((realQuadNorm d Y₀ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / D)
  let v₀ : InfinitePlace (realQuadField d) → ℝ := fun w ↦ if w = realQuadPosPlace d then -realEmb (realQuadNegPlace d) (Y₀ : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d) else realEmb (realQuadPosPlace d) (Y₀ : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d)
  let v := basisEmbRealEquiv I (t + (basisEmbRealEquiv I).symm v₀ + fun j ↦ (n j : ℝ)); let A : ℝ := ((N * f' * d * a₁ : ℕ) : ℝ); let R : ℝ := (m : ℝ) / ((M : ℕ) : ℝ) ^ 2
  have hB_ne : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟; have hB0 : (B : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne; have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB_ne)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) (Nat.succ_pos a)); have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  have hs_ne := (realQuadSqrtMem_sq_and_ne hd).2; obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; obtain ⟨hp_s, hn_s⟩ := realEmb_pos_neg_sqrt hd
  have hb_mem : ∀ j, shiftedBasisElem d 𝔟 j ∈ shiftedSqConjIdeal d 𝔟 := fun j ↦ ((shiftedBasisElem_spec hd8 𝔟).1 j).2
  have hY₀_mem : Y₀ ∈ shiftedSqConjIdeal d 𝔟 := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j); have hW_mem : W ∈ shiftedSqConjIdeal d 𝔟 := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_mem j); have hY_mem : Y ∈ shiftedSqConjIdeal d 𝔟 := Ideal.add_mem _ hY₀_mem (Ideal.mul_mem_left _ _ hW_mem)
  let β : realQuadField d := -quadGalAut d (W : realQuadField d) * ((B : realQuadField d) * realQuadSqrtMem d)⁻¹
  have hW_sum : ∑ j, (n j : realQuadField d) * basisOfFractionalIdeal (realQuadField d) I j = β := by
    let e := basisOfFractionalIdeal (realQuadField d) I
    have h1 : (W : realQuadField d) = (B : realQuadField d) * realQuadSqrtMem d * quadGalAut d (∑ j, (n j : realQuadField d) * e j) := by dsimp only [W, basisW]; simp only [map_sum, map_mul, map_intCast, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; change (n j : realQuadField d) * (shiftedBasisElem d 𝔟 j : realQuadField d) = _; rw [((shiftedBasisElem_spec hd8 𝔟).1 j).1]; ring
    have h2 := congrArg (quadGalAut d) h1; rw [map_mul, map_mul, map_natCast, quadGalAut_sqrt hd, quadGalAut_sq hd] at h2; dsimp only [β, e] at h2 ⊢; rw [h2]; field_simp [hB0, hs_ne]
  have hβ_emb : ∀ w, basisEmbRealEquiv I (fun j ↦ (n j : ℝ)) w = realEmb w β := fun w ↦ by rw [basisEmbRealEquiv_apply, ← congrArg (realEmb w) hW_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, map_intCast]
  have hv_apply : ∀ w, v w = basisEmbRealEquiv I t w + v₀ w + realEmb w β := fun w ↦ by simp only [v, map_add, Pi.add_apply]; rw [hβ_emb w, congr_fun ((basisEmbRealEquiv I).apply_symm_apply v₀) w]
  have hβ1 : realEmb (realQuadPosPlace d) β = -realEmb (realQuadNegPlace d) (W : realQuadField d) / ((B : ℝ) * Real.sqrt d) := by have h1 := (realEmb_negPlace_eq_posPlace_conj hd (W : realQuadField d)).symm; dsimp only [β]; rw [map_mul, map_neg, map_inv₀, map_mul, map_natCast, hp_s, h1, div_eq_mul_inv]
  have hβ2 : realEmb (realQuadNegPlace d) β = realEmb (realQuadPosPlace d) (W : realQuadField d) / ((B : ℝ) * Real.sqrt d) := by have h2 : realEmb (realQuadNegPlace d) (quadGalAut d (W : realQuadField d)) = realEmb (realQuadPosPlace d) (W : realQuadField d) := by { rw [realEmb_negPlace_eq_posPlace_conj hd, quadGalAut_sq hd] }; dsimp only [β]; rw [map_mul, map_neg, map_inv₀, map_mul, map_natCast, hn_s, h2]; ring
  have hv1 : v (realQuadPosPlace d) = basisEmbRealEquiv I t (realQuadPosPlace d) - realEmb (realQuadNegPlace d) (Y : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d) := by rw [hv_apply]; simp only [v₀, ↓reduceIte, hβ1, show realEmb (realQuadNegPlace d) (Y : realQuadField d) = realEmb (realQuadNegPlace d) (Y₀ : realQuadField d) + (M : ℝ) * realEmb (realQuadNegPlace d) (W : realQuadField d) by simp [Y]]; field_simp [hB_pos.ne', hM_pos.ne', hsqrt_pos.ne']; ring
  have hv2 : v (realQuadNegPlace d) = basisEmbRealEquiv I t (realQuadNegPlace d) + realEmb (realQuadPosPlace d) (Y : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d) := by rw [hv_apply]; simp only [v₀, hne.symm, ↓reduceIte, hβ2, show realEmb (realQuadPosPlace d) (Y : realQuadField d) = realEmb (realQuadPosPlace d) (Y₀ : realQuadField d) + (M : ℝ) * realEmb (realQuadPosPlace d) (W : realQuadField d) by simp [Y]]; field_simp [hB_pos.ne', hM_pos.ne', hsqrt_pos.ne']; ring
  have hz1 : (realLinComb I t (realQuadPosPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + Complex.I := by simp [realLinComb, UpperHalfPlane.coe_vadd]
  have hz2 : (realLinComb I t (realQuadNegPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + Complex.I := by simp [realLinComb, UpperHalfPlane.coe_vadd]
  have hM_eq : ((M : ℕ) : ℤ) = (f' : ℤ) * D := by dsimp [M, N, f', N₁', D]; rw [← hN]; push_cast; ring
  have hnorm_diff := norm_div_sq_add_mul hd8 𝔟 hY₀_mem hW_mem (M : ℤ)
  have hdvd_Y : D ∣ realQuadNorm d Y / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) := by
    rw [show realQuadNorm d Y / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) = (realQuadNorm d Y₀ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) + D * ((f' : ℤ) * (realQuadTrace d (realQuadConj d Y₀ * W) / (B : ℤ) ^ 2) + (f' : ℤ) ^ 2 * D * (realQuadNorm d W / (B : ℤ) ^ 2)) by rw [show Y = Y₀ + ((M : ℤ) : 𝓞 (realQuadField d)) * W by simp [Y], hnorm_diff, hM_eq]; ring]
    exact hdvd.add (dvd_mul_right D _)
  have hc_real : (c : ℝ) = -(realEmb (realQuadPosPlace d) (Y : realQuadField d) * realEmb (realQuadNegPlace d) (Y : realQuadField d) / (B : ℝ) ^ 2 + (d : ℝ) * (m : ℝ)) / (D : ℝ) := by
    have hD_pos : (0 : ℝ) < D := by positivity [Nat.pos_of_ne_zero hN₁']
    have hnorm : (realQuadNorm d Y : ℝ) = realEmb (realQuadPosPlace d) (Y : realQuadField d) * realEmb (realQuadNegPlace d) (Y : realQuadField d) := by
      have h1 := congrArg (realEmb (realQuadPosPlace d)) (show ((Y * realQuadConj d Y : 𝓞 (realQuadField d)) : realQuadField d) = (realQuadNorm d Y : realQuadField d) by exact_mod_cast congrArg Subtype.val (realQuadConj_mul_self hd hd8 Y))
      have h2 : ((Y * realQuadConj d Y : 𝓞 (realQuadField d)) : realQuadField d) = (Y : realQuadField d) * quadGalAut d (Y : realQuadField d) := rfl; rw [h2, map_mul, ← realEmb_negPlace_eq_posPlace_conj hd] at h1; simpa using h1.symm
    have hdivB : ((realQuadNorm d Y / (B : ℤ) ^ 2 : ℤ) : ℝ) = (realQuadNorm d Y : ℝ) / (B : ℝ) ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hB_pos.ne')]; exact_mod_cast Int.ediv_mul_cancel (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hY_mem hY_mem).1
    have h' : (D : ℝ) * (c : ℝ) = -(((realQuadNorm d Y / (B : ℤ) ^ 2 : ℤ) : ℝ) + (d : ℝ) * (m : ℝ)) := by exact_mod_cast (show D * c = -(realQuadNorm d Y / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) by dsimp only [c]; rw [mul_neg, Int.mul_ediv_cancel' hdvd_Y])
    rw [hdivB, hnorm] at h'; exact eq_div_of_mul_eq hD_pos.ne' (by linarith)
  have hpoly : kernelPolyMatrix d (shiftedMatrix d N f' B ⟨(a₁ : ℤ), Y, c⟩) (realLinComb I t) = (A : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) * ((v (realQuadNegPlace d) : ℂ) + Complex.I) - (A * R : ℂ) := by
    have ht1_eq : (basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) = (v (realQuadPosPlace d) : ℂ) + (realEmb (realQuadNegPlace d) (Y : realQuadField d) : ℂ) / ((B : ℂ) * (M : ℂ) * (Real.sqrt d : ℂ)) := mod_cast (by linarith [hv1] : basisEmbRealEquiv I t (realQuadPosPlace d) = v (realQuadPosPlace d) + realEmb (realQuadNegPlace d) (Y : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d))
    have ht2_eq : (basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) = (v (realQuadNegPlace d) : ℂ) - (realEmb (realQuadPosPlace d) (Y : realQuadField d) : ℂ) / ((B : ℂ) * (M : ℂ) * (Real.sqrt d : ℂ)) := mod_cast (by linarith [hv2] : basisEmbRealEquiv I t (realQuadNegPlace d) = v (realQuadNegPlace d) - realEmb (realQuadPosPlace d) (Y : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d))
    have hconj_y : realEmb (realQuadPosPlace d) (quadGalAut d (Y : realQuadField d)) = realEmb (realQuadNegPlace d) (Y : realQuadField d) := (realEmb_negPlace_eq_posPlace_conj hd _).symm
    have hN_C : (N : ℂ) = (f' : ℂ) * (N₁' : ℂ) := mod_cast hN.symm; have hd_C : (d : ℂ) = (Real.sqrt d : ℂ) ^ 2 := mod_cast (Real.sq_sqrt (Nat.cast_nonneg d)).symm
    have hf'_C : (f' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf'; have hN₁'_C : (N₁' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁'; have ha₁_C : (a₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a); have hB_C : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne; have hs_C : (Real.sqrt d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    simp only [kernelPolyMatrix, shiftedMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, hz1, hz2, ht1_eq, ht2_eq, map_div₀, map_mul, map_neg, map_natCast, map_intCast, hconj_y, hp_s, hc_real]
    dsimp only [A, R, M, D]; push_cast; rw [hN_C, hd_C]; field_simp [hf'_C, hN₁'_C, ha₁_C, hB_C, hs_C]; ring
  have hwt : kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y, c⟩ = kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₀, c₀⟩ := by
    have hcongr := shiftedSummand_congr hd8 𝔫 ψ 𝔟 h𝔟_d (m := m) (Nat.succ_pos a) 0 (Submodule.zero_mem _) hY₀_mem hW_mem (rfl : Y = Y₀ + ((M : ℕ) : 𝓞 (realQuadField d)) * W)
    have hsymp0 : ∀ z : 𝓞 (realQuadField d), realQuadSymp d 0 z = 0 := fun z ↦ by simp [realQuadSymp, realQuadTrace]
    have hif0 : D ∣ realQuadNorm d Y₀ / (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) := hdvd; have hif1 : D ∣ realQuadNorm d Y / (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) := hdvd_Y
    dsimp only at hcongr; rw [show ((kernelCofactor 𝔫 ψ * a.succ : ℕ) : ℤ) = D from rfl] at hcongr; simp only [hsymp0, Int.zero_ediv, Int.cast_zero, zero_div, mul_zero, Complex.exp_zero, mul_one, hif0, hif1, ↓reduceIte] at hcongr; dsimp only [c, c₀, B, a₁]; simpa [Nat.cast_add, Nat.cast_one] using hcongr
  have hβ_mem : β ∈ (I : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by change β ∈ (I : Set (realQuadField d)); rw [← hW_sum, ← mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)]; exact Submodule.sum_mem _ fun j _ ↦ by simpa [← Int.cast_smul_eq_zsmul (realQuadField d)] using Submodule.smul_mem (Submodule.span ℤ (Set.range (basisOfFractionalIdeal (realQuadField d) I))) (n j) (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨m_int, hm_int⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mp (mem_dual_shiftedPeriod_div hd hd8 𝔟 hνB) β hβ_mem
  have htr_β : (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (realEmb (realQuadPosPlace d) β : ℂ) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (realEmb (realQuadNegPlace d) β : ℂ) = (m_int : ℂ) := by
    have h1 : (∑ w : InfinitePlace (realQuadField d), (realEmb w (((νB : realQuadField d) / (B : realQuadField d)) * β) : ℂ)) = (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (realEmb (realQuadPosPlace d) β : ℂ) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (realEmb (realQuadNegPlace d) β : ℂ) := by rw [huniv, Finset.sum_pair hne]; simp [map_mul]
    rw [← h1, ← trace_eq_sum_realEmb (((νB : realQuadField d) / (B : realQuadField d)) * β)]; change ((Algebra.traceForm ℚ (realQuadField d) ((νB : realQuadField d) / (B : realQuadField d)) β : ℚ) : ℂ) = (m_int : ℂ); rw [← hm_int]; simp
  have hsymp_real : (realQuadSymp d νB Y₀ : ℝ) = (-realEmb (realQuadPosPlace d) (νB : realQuadField d) * realEmb (realQuadNegPlace d) (Y₀ : realQuadField d) + realEmb (realQuadNegPlace d) (νB : realQuadField d) * realEmb (realQuadPosPlace d) (Y₀ : realQuadField d)) / Real.sqrt d := by
    let z := realQuadConj d νB * Y₀ * realQuadSqrtInt d; obtain ⟨s, hs⟩ := realQuadTrace_mul_sqrt_dvd_d hd hd8 νB Y₀; have hsymp_eq : realQuadSymp d νB Y₀ = s := by rw [realQuadSymp, hs, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero)]
    have htrR : (realQuadTrace d z : ℝ) = realEmb (realQuadPosPlace d) (z : realQuadField d) + realEmb (realQuadNegPlace d) (z : realQuadField d) := by
      have h1 := congrArg (realEmb (realQuadPosPlace d)) (show ((realQuadTrace d z : ℤ) : realQuadField d) = (z : realQuadField d) + ((realQuadConj d z : 𝓞 (realQuadField d)) : realQuadField d) by exact_mod_cast congrArg Subtype.val (realQuadConj_add_self hd hd8 z).symm)
      rwa [map_intCast, map_add, show ((realQuadConj d z : 𝓞 (realQuadField d)) : realQuadField d) = quadGalAut d (z : realQuadField d) from rfl, ← realEmb_negPlace_eq_posPlace_conj hd] at h1
    have hcoe : (z : realQuadField d) = quadGalAut d (νB : realQuadField d) * (Y₀ : realQuadField d) * realQuadSqrtMem d := rfl
    have hz1 : realEmb (realQuadPosPlace d) (z : realQuadField d) = realEmb (realQuadNegPlace d) (νB : realQuadField d) * realEmb (realQuadPosPlace d) (Y₀ : realQuadField d) * Real.sqrt d := by rw [hcoe, map_mul, map_mul, ← realEmb_negPlace_eq_posPlace_conj hd, hp_s]
    have hz2 : realEmb (realQuadNegPlace d) (z : realQuadField d) = realEmb (realQuadPosPlace d) (νB : realQuadField d) * realEmb (realQuadNegPlace d) (Y₀ : realQuadField d) * (-Real.sqrt d) := by rw [hcoe, map_mul, map_mul, realEmb_negPlace_eq_posPlace_conj hd (quadGalAut d _), quadGalAut_sq hd, hn_s]
    have htrR' : (realQuadSymp d νB Y₀ : ℝ) * (d : ℝ) = (-realEmb (realQuadPosPlace d) (νB : realQuadField d) * realEmb (realQuadNegPlace d) (Y₀ : realQuadField d) + realEmb (realQuadNegPlace d) (νB : realQuadField d) * realEmb (realQuadPosPlace d) (Y₀ : realQuadField d)) * Real.sqrt d := by rw [hsymp_eq, ← show (realQuadTrace d z : ℝ) = (s : ℝ) * (d : ℝ) by exact_mod_cast (by rw [hs]; ring : realQuadTrace d z = s * d), htrR, hz1, hz2]; ring
    rw [eq_div_iff hsqrt_pos.ne']; apply mul_right_cancel₀ hsqrt_pos.ne'; linear_combination htrR' + (realQuadSymp d νB Y₀ : ℝ) * Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hsympC : (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (v₀ (realQuadPosPlace d) : ℂ) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (v₀ (realQuadNegPlace d) : ℂ) = (((realQuadSymp d νB Y₀ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ)) := by
    have hdivB : ((realQuadSymp d νB Y₀ / (B : ℤ) ^ 2 : ℤ) : ℝ) = (realQuadSymp d νB Y₀ : ℝ) / (B : ℝ) ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hB_pos.ne')]; exact_mod_cast Int.ediv_mul_cancel (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hνB hY₀_mem).2.2
    have hemb : ∀ w, realEmb w ((νB : realQuadField d) / (B : realQuadField d)) = realEmb w (νB : realQuadField d) / (B : ℝ) := fun w ↦ by simp
    exact_mod_cast (by simp only [hemb, v₀, ↓reduceIte, hne.symm, hdivB, hsymp_real]; field_simp [hB_pos.ne', hM_pos.ne', hsqrt_pos.ne'] : realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) * v₀ (realQuadPosPlace d) + realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) * v₀ (realQuadNegPlace d) = ((realQuadSymp d νB Y₀ / (B : ℤ) ^ 2 : ℤ) : ℝ) / (M : ℝ))
  have heF_eq : (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ = Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB Y₀ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ))) * Complex.exp (-2 * Real.pi * Complex.I * ((realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((v (realQuadNegPlace d) : ℂ) + Complex.I))) := by
    have heF_sum : ∑ w : InfinitePlace (realQuadField d), (realEmb w ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * (realLinComb I t w : ℂ) = (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + Complex.I) := by rw [huniv, Finset.sum_pair hne, hz1, hz2]
    rw [eF, heF_sum, ← Complex.exp_neg, ← Complex.exp_add]
    have hv1' : (v (realQuadPosPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + (v₀ (realQuadPosPlace d) : ℂ) + (realEmb (realQuadPosPlace d) β : ℂ) := mod_cast hv_apply (realQuadPosPlace d)
    have hv2' : (v (realQuadNegPlace d) : ℂ) = (basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + (v₀ (realQuadNegPlace d) : ℂ) + (realEmb (realQuadNegPlace d) β : ℂ) := mod_cast hv_apply (realQuadNegPlace d)
    have hexp_eq : -(2 * Real.pi * Complex.I * ((realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((basisEmbRealEquiv I t (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((basisEmbRealEquiv I t (realQuadNegPlace d) : ℂ) + Complex.I))) = 2 * Real.pi * Complex.I * (((realQuadSymp d νB Y₀ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ)) + -2 * Real.pi * Complex.I * ((realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) + (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)) : ℂ) * ((v (realQuadNegPlace d) : ℂ) + Complex.I)) + (m_int : ℂ) * (2 * Real.pi * Complex.I) := by rw [hv1', hv2']; linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hsympC + (2 * (Real.pi : ℂ) * Complex.I) * htr_β
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [shiftedTerm]; rw [hwt, hpoly, heF_eq]; ring

/-- Torus unfolding of `shiftedOmegaMPos` on `unitCube (shiftedPeriod d 𝔟_c)`. -/
theorem fourierCoeff_shiftedOmegaMPos {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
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
    let N := Ideal.absNorm 𝔫.1
    let f' := kernelModulus 𝔫 ψ
    fourierCoeff (shiftedPeriod d 𝔟) (shiftedOmegaMPos d k 𝔫 ψ 𝔟 m)
        ((νB : realQuadField d) / (B : realQuadField d)) =
      ∑' a : ℕ,
        (Real.sqrt d : ℂ) *
          shiftedKernelKloosterman d 𝔫 ψ 𝔟 m (a + 1) νB *
          kernelArchIntegral k ((N * f' * d * (a + 1) : ℕ) : ℝ)
            ((m : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)
            (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)))
            (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d))) := by
  let _ := hνB_pos; have hd : d.Prime := Fact.out; obtain ⟨hN, hf', hN₁', _⟩ := kernelModulus_mul_cofactor 𝔫 ψ; have hN0 : Ideal.absNorm 𝔫.1 ≠ 0 := absNorm_ne_zero_of_mem 𝔫; dsimp only
  set 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; set B := Ideal.absNorm 𝔟.1; set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set N₁' := kernelCofactor 𝔫 ψ
  let ι := Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  have h𝔟_d : ¬ d ∣ B := (charOnIdeal_liftNebentypus_squareClass 𝔫 ψ hsurj c).2.2.1
  rw [fourierCoeff_of_mem_dual _ (mem_dual_shiftedPeriod_div hd hd8 𝔟 hνB_mem)]
  let F_int : { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a } → (ι → ℝ) → ℂ := fun X t ↦ shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 (realLinComb (shiftedPeriod d 𝔟) t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb (shiftedPeriod d 𝔟) t))⁻¹
  have h_summ_pos : ∀ t : ι → ℝ, Summable fun X : { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a } ↦ shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 (realLinComb (shiftedPeriod d 𝔟) t) := fun t ↦ ((shiftedOmegaM_summable_and_fold hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm (realLinComb (shiftedPeriod d 𝔟) t)).1.comp_injective Subtype.val_injective).of_norm
  have h_eq_tsum : ∀ t : ι → ℝ, shiftedOmegaMPos d k 𝔫 ψ 𝔟 m (realLinComb (shiftedPeriod d 𝔟) t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb (shiftedPeriod d 𝔟) t))⁻¹ = ∑' X, F_int X t := fun t ↦ ((h_summ_pos t).tsum_mul_right _).symm
  rw [show (∫ t in unitCube (shiftedPeriod d 𝔟), shiftedOmegaMPos d k 𝔫 ψ 𝔟 m (realLinComb (shiftedPeriod d 𝔟) t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb (shiftedPeriod d 𝔟) t))⁻¹) = ∫ t in unitCube (shiftedPeriod d 𝔟), ∑' X, F_int X t from setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ h_eq_tsum t]
  obtain ⟨K₀, hK₀_pos, hpoly_ne, hterm_bd⟩ := shiftedTerm_unitCube_bound (k := k) hd8 𝔫 ψ 𝔟 hm
  have hF_int : ∀ X, Integrable (F_int X) (volume.restrict (unitCube (shiftedPeriod d 𝔟))) := fun X ↦ ((Continuous.mul continuous_const (Continuous.zpow₀ (by simp only [kernelPolyMatrix, shiftedMatrix, realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop) _ fun t ↦ Or.inl (hpoly_ne X.1 t))).mul (Continuous.inv₀ (by simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop) fun _ ↦ Complex.exp_ne_zero _)).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let Ce : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w ((νB : realQuadField d) / (B : realQuadField d))); let w₀ : HilbertHalfSpace (realQuadField d) := fun _ ↦ UpperHalfPlane.I
  have h_w₀_sum : Summable fun X : shiftedFiber d 𝔫 ψ 𝔟 m ↦ ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1 w₀‖ := (shiftedOmegaM_summable_and_fold hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm w₀).1
  have hF_sum : Summable fun X : { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a } ↦ ∫ t in unitCube (shiftedPeriod d 𝔟), ‖F_int X t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun X ↦ ?_) ((h_w₀_sum.mul_left (Ce * K₀)).comp_injective Subtype.val_injective)
    have hle : ∀ t ∈ unitCube (shiftedPeriod d 𝔟), ‖F_int X t‖ ≤ Ce * K₀ * ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 w₀‖ := fun t ht ↦ by
      have he : ‖(eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb (shiftedPeriod d 𝔟) t))⁻¹‖ = Ce := by rw [norm_inv, ← realLinCombAt_one (shiftedPeriod d 𝔟) t, norm_eF_realLinCombAt]; simp [Ce, Real.exp_neg, neg_mul]
      rw [show ‖F_int X t‖ = ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 (realLinComb (shiftedPeriod d 𝔟) t)‖ * Ce by { simp only [F_int, norm_mul, he] }, show Ce * K₀ * ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 w₀‖ = K₀ * ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 w₀‖ * Ce by ring]; exact mul_le_mul_of_nonneg_right (hterm_bd X.1 t ht) (by positivity)
    exact (setIntegral_mono_on (hF_int X).norm (integrableOn_const (hs := by rw [volume_unitCube]; simp)) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hle).trans_eq (by rw [setIntegral_const, Measure.real_def, volume_unitCube]; simp)
  have hKV_cnt : Countable (KernelVec d) := Function.Injective.countable (f := fun X : KernelVec d ↦ (X.a, (exists_unique_int_omega hd hd8 X.y).choose, X.c)) fun ⟨a1, y1, c1⟩ ⟨a2, y2, c2⟩ h ↦ by rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨hyc, rfl⟩; congr 1; exact (exists_unique_int_omega hd hd8 y1).choose_spec.1.trans (by rw [hyc]; exact (exists_unique_int_omega hd hd8 y2).choose_spec.1.symm)
  have : Countable { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a } := @Function.Injective.countable _ _ hKV_cnt (fun X ↦ X.1.1) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext h)
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hSumX : Summable fun X : { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a } ↦ ∫ t in unitCube (shiftedPeriod d 𝔟), F_int X t := hF_sum.of_norm_bounded fun X ↦ norm_integral_le_integral_norm _
  let eSplit : (Σ a : ℕ, { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a = (a + 1 : ℤ) }) ≃ { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a } := ⟨fun ⟨_, X⟩ ↦ ⟨X.1, by rw [X.2]; positivity⟩, fun X ↦ ⟨(X.1.1.a - 1).toNat, ⟨X.1, by omega⟩⟩, fun ⟨a, X⟩ ↦ by rcases X with ⟨X, hX⟩; exact (show ∀ (k : ℕ) (hk : k = a) (p : X.1.a = (k + 1 : ℤ)), (⟨k, ⟨X, p⟩⟩ : Σ b : ℕ, { Y : shiftedFiber d 𝔫 ψ 𝔟 m // Y.1.a = (b + 1 : ℤ) }) = ⟨a, ⟨X, hX⟩⟩ by rintro k rfl p; rfl) _ (by dsimp only; omega) _, fun _ ↦ Subtype.ext rfl⟩
  have hSum_split : Summable fun p ↦ ∫ t in unitCube (shiftedPeriod d 𝔟), F_int (eSplit p) t := hSumX.comp_injective eSplit.injective
  rw [← eSplit.tsum_eq, hSum_split.tsum_sigma]; refine tsum_congr fun a ↦ ?_
  let eAt := posShiftedFiberAtEquiv hd8 𝔫 ψ 𝔟 m a; have hSum_at : Summable fun p ↦ ∫ t in unitCube (shiftedPeriod d 𝔟), F_int (eSplit ⟨a, eAt p⟩) t := (hSum_split.sigma_factor a).comp_injective eAt.injective
  rw [← eAt.tsum_eq, hSum_at.tsum_prod, tsum_fintype]
  let a₁ := a + 1; let M := N * a₁; let A : ℝ := ((N * f' * d * a₁ : ℕ) : ℝ); let R : ℝ := (m : ℝ) / ((M : ℕ) : ℝ) ^ 2; let ν₁ := realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)); let ν₂ := realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d))
  let h_arch : (InfinitePlace (realQuadField d) → ℝ) → ℂ := fun v ↦ ((A : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) * ((v (realQuadNegPlace d) : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((v (realQuadPosPlace d) : ℂ) + Complex.I) + (ν₂ : ℂ) * ((v (realQuadNegPlace d) : ℂ) + Complex.I)))
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ h_arch (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2)) := by rw [show (fun p : ℝ × ℝ ↦ h_arch (fun w ↦ if w = realQuadPosPlace d then p.1 else p.2)) = fun p : ℝ × ℝ ↦ ((A : ℂ) * ((p.1 : ℂ) + Complex.I) * ((p.2 : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((p.1 : ℂ) + Complex.I) + (ν₂ : ℂ) * ((p.2 : ℂ) + Complex.I))) by ext p; simp [h_arch, (realQuad_places_univ hd).1.symm]]; exact integrable_kernelArch_prod (by omega) (by positivity [Nat.pos_of_ne_zero hN0, Nat.pos_of_ne_zero hf', hd.pos]) (by positivity [hm, Nat.pos_of_ne_zero hN0]) ν₁ ν₂
  obtain ⟨h_arch_int, h_arch_eq⟩ := integrable_and_integral_basisEmb_shifted hd hd8 𝔟 h_prod_int
  have h_each : ∀ fh : { f : ι → Fin M // ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (basisY₀ 𝔟 f) / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ) }, (∑' n : ι → ℤ, ∫ t in unitCube (shiftedPeriod d 𝔟), F_int (eSplit ⟨a, eAt (fh, n)⟩) t) = kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), basisY₀ 𝔟 fh.1, -((realQuadNorm d (basisY₀ 𝔟 fh.1) / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ * Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB (basisY₀ 𝔟 fh.1) / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ))) * ((Real.sqrt d : ℂ) * kernelArchIntegral k A R ν₁ ν₂) := fun ⟨f, hdvd⟩ ↦ by
    let Y₀ := basisY₀ 𝔟 f; let v₀ : InfinitePlace (realQuadField d) → ℝ := fun w ↦ if w = realQuadPosPlace d then -realEmb (realQuadNegPlace d) (Y₀ : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d) else realEmb (realQuadPosPlace d) (Y₀ : realQuadField d) / ((B : ℝ) * (M : ℝ) * Real.sqrt d)
    have hfun : ∀ n : ι → ℤ, (∫ t in unitCube (shiftedPeriod d 𝔟), F_int (eSplit ⟨a, eAt (⟨f, hdvd⟩, n)⟩) t) = (kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₀, -((realQuadNorm d Y₀ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ * Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB Y₀ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ)))) * ∫ t in unitCube (shiftedPeriod d 𝔟), h_arch (basisEmbRealEquiv (shiftedPeriod d 𝔟) (t + (basisEmbRealEquiv (shiftedPeriod d 𝔟)).symm v₀ + fun j ↦ (n j : ℝ))) := fun n ↦ by rw [← integral_const_mul]; exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ unfold_shifted_summand_eq hd8 𝔫 ψ 𝔟 h𝔟_d m a νB hνB_mem f hdvd n t
    simp_rw [hfun]; rw [tsum_mul_left]; simp_rw [unitCube]; rw [integral_add_tsum_unitCube h_arch_int ((basisEmbRealEquiv (shiftedPeriod d 𝔟)).symm v₀), h_arch_eq, show (∫ x₁ : ℝ, ∫ x₂ : ℝ, h_arch (fun w ↦ if w = realQuadPosPlace d then x₁ else x₂)) = kernelArchIntegral k A R ν₁ ν₂ by simp [h_arch, (realQuad_places_univ hd).1.symm, kernelArchIntegral]]
  rw [Finset.sum_congr rfl fun fh _ ↦ h_each fh, ← Finset.sum_mul]
  let Q : (ι → Fin M) → Prop := fun f ↦ ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (basisY₀ 𝔟 f) / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ); let Wf : (ι → Fin M) → ℂ := fun f ↦ kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), basisY₀ 𝔟 f, -((realQuadNorm d (basisY₀ 𝔟 f) / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ * Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB (basisY₀ 𝔟 f) / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ)))
  have hKlo : (∑ fh : { f : ι → Fin M // Q f }, Wf fh.1) = shiftedKernelKloosterman d 𝔫 ψ 𝔟 m (a + 1) νB := by rw [← Finset.sum_subtype (Finset.univ.filter Q) (fun _ ↦ by simp) Wf, Finset.sum_filter]; unfold shiftedKernelKloosterman; exact Finset.sum_congr rfl fun f _ ↦ by dsimp only [Q, Wf, basisY₀, N, N₁', B, a₁, M]; rfl
  change (∑ fh : { f : ι → Fin M // Q f }, Wf fh.1) * ((Real.sqrt d : ℂ) * kernelArchIntegral k A R ν₁ ν₂) = _; rw [hKlo]; ring

end Lib.HilbertGalois.Rational
