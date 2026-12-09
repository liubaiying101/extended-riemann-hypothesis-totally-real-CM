module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.BesselIntegralProps
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelMajorant
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.KernelOmegaFourier
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.PoincareFourier
import Lib.HilbertGalois.Rational.PoincareProps
import Lib.HilbertGalois.Rational.QuadGaussSumSign
import Lib.HilbertGalois.Rational.ResidueIntegral
import Lib.HilbertGalois.Rational.ShiftedKloostermanCongr
import Lib.HilbertGalois.Rational.ShiftedKloostermanReduce
import Lib.HilbertGalois.Rational.ShiftedLatticeAction
import Lib.HilbertGalois.Rational.ShiftedPeriodCovolume
import Lib.HilbertGalois.Rational.ShiftedTorusUnfold
import Lib.HilbertGalois.Rational.ShiftedZeroFourier
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative

/-!
# Poincaré-series Fourier expansion of `ω_{m, 𝔟_c}` and `Ω_𝔟^c`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory Module NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma isTotallyPositive_iff_pos_neg {d : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)] (ν : realQuadField d) :
    NumberField.IsTotallyPositive ν ↔ 0 < realEmb (realQuadPosPlace d) ν ∧ 0 < realEmb (realQuadNegPlace d) ν := by
  rw [NumberField.isTotallyPositive_iff]; refine ⟨fun h ↦ ⟨h _ (IsTotallyReal.isReal _), h _ (IsTotallyReal.isReal _)⟩, fun ⟨hp, hn⟩ w _ ↦ ?_⟩
  have hw : w ∈ ({realQuadPosPlace d, realQuadNegPlace d} : Finset (InfinitePlace (realQuadField d))) := (realQuad_places_univ (Fact.out : d.Prime)).2 ▸ Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption

private lemma realQuadNorm_coe_eq_mul_embs {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)] (ν : 𝓞 (realQuadField d)) :
    (realQuadNorm d ν : ℝ) = realEmb (realQuadPosPlace d) (ν : realQuadField d) * realEmb (realQuadNegPlace d) (ν : realQuadField d) := by
  have hmul : (ν : realQuadField d) * quadGalAut d (ν : realQuadField d) = (realQuadNorm d ν : realQuadField d) := by simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (realQuadConj_mul_self Fact.out hd8 ν)
  rw [realEmb_negPlace_eq_posPlace_conj Fact.out, ← map_mul, hmul]; simp

private lemma mem_span_nat_mul_ideal {d : ℕ} (r : ℕ) (I : Ideal (𝓞 (realQuadField d))) {x : 𝓞 (realQuadField d)}
    (hx : x ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * I) : ∃ μ ∈ I, x = ((r : ℕ) : 𝓞 (realQuadField d)) * μ := by
  let K : Ideal (𝓞 (realQuadField d)) := { carrier := { y | ∃ μ ∈ I, y = ((r : ℕ) : 𝓞 (realQuadField d)) * μ }, zero_mem' := ⟨0, I.zero_mem, (mul_zero _).symm⟩, add_mem' := fun ⟨_, h₁, e₁⟩ ⟨_, h₂, e₂⟩ ↦ ⟨_, I.add_mem h₁ h₂, by rw [e₁, e₂, mul_add]⟩, smul_mem' := fun c _ ⟨_, hμ, e⟩ ↦ ⟨c * _, I.mul_mem_left c hμ, by rw [smul_eq_mul, e]; ring⟩ }
  exact (Ideal.mul_le.mpr fun a ha b hb ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha; exact ⟨c * b, I.mul_mem_left c hb, by ring⟩ : Ideal.span _ * I ≤ K) hx

private lemma shiftedDivisors_props {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {νB : 𝓞 (realQuadField d)} (hνB_mem : νB ∈ shiftedSqConjIdeal d 𝔟)
    (hνB_pos : NumberField.IsTotallyPositive (νB : realQuadField d)) :
    let B := Ideal.absNorm 𝔟.1; let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
    let S := (Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)
    0 < realQuadNorm d νB ∧ (B : ℤ) ^ 2 ∣ realQuadNorm d νB ∧ realQuadNorm d νB / (B : ℤ) ^ 2 = (N𝔪 : ℤ) ∧
      1 ≤ N𝔪 ∧ (∀ r ∈ S, 1 ≤ r ∧ r ^ 2 ∣ N𝔪 ∧ 1 ≤ N𝔪 / r ^ 2) ∧
      (∀ a₁ r : ℕ, 1 ≤ a₁ → r ∈ Nat.divisors a₁ → νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟 → r ∈ S) := by
  dsimp only; set B := Ideal.absNorm 𝔟.1; set N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2; have hpos := (isTotallyPositive_iff_pos_neg _).mp hνB_pos
  have hnorm_pos : 0 < realQuadNorm d νB := Int.cast_pos.mp (by rw [realQuadNorm_coe_eq_mul_embs hd8]; exact mul_pos hpos.1 hpos.2)
  have hB0 : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟; have hB2_dvd : (B : ℤ) ^ 2 ∣ realQuadNorm d νB := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hνB_mem hνB_mem).1
  have hB2_nat : B ^ 2 ∣ (realQuadNorm d νB).natAbs := Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg hnorm_pos.le] using hB2_dvd)
  have hN𝔪_eq : realQuadNorm d νB / (B : ℤ) ^ 2 = (N𝔪 : ℤ) := by dsimp only [N𝔪]; rw [← Int.natAbs_of_nonneg hnorm_pos.le]; exact_mod_cast (Int.natCast_ediv (realQuadNorm d νB).natAbs (B ^ 2)).symm
  have hN𝔪_pos : 1 ≤ N𝔪 := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hnorm_pos.ne') hB2_nat) (pow_pos (Nat.pos_of_ne_zero hB0) 2)
  have hdvd_sq : ∀ r : ℕ, νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟 → r ^ 2 ∣ N𝔪 := fun r hr ↦ by
    obtain ⟨μ, hμ, hν_eq⟩ := mem_span_nat_mul_ideal r (shiftedSqConjIdeal d 𝔟) hr
    have hmul : realQuadNorm d νB = (r : ℤ) ^ 2 * realQuadNorm d μ := Int.cast_injective (α := 𝓞 (realQuadField d)) (by rw [hν_eq, ← realQuadConj_mul_self Fact.out hd8, map_mul, map_natCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← realQuadConj_mul_self Fact.out hd8 μ]; ring)
    obtain ⟨q, hq⟩ := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hμ hμ).1
    have hN_q : (N𝔪 : ℤ) = (r : ℤ) ^ 2 * q := by rw [← hN𝔪_eq, hmul, hq, show (r : ℤ) ^ 2 * ((B : ℤ) ^ 2 * q) = (B : ℤ) ^ 2 * ((r : ℤ) ^ 2 * q) by ring]; exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hB0))
    have hnat := congrArg Int.natAbs hN_q; rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hnat; exact ⟨q.natAbs, hnat⟩
  refine ⟨hnorm_pos, hB2_dvd, hN𝔪_eq, hN𝔪_pos, fun r hr ↦ ?_, fun _ r _ _ hmem ↦ Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self r two_ne_zero) (hdvd_sq r hmem), Nat.pos_iff_ne_zero.mp hN𝔪_pos⟩, hmem⟩⟩
  have hrm := Finset.mem_filter.mp hr; have hr1 := Nat.pos_of_mem_divisors hrm.1; have hsq := hdvd_sq r hrm.2; exact ⟨hr1, hsq, Nat.div_pos (Nat.le_of_dvd hN𝔪_pos hsq) (pow_pos hr1 2)⟩

private lemma mem_dual_shiftedPeriod {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {νB : 𝓞 (realQuadField d)} (hνB : νB ∈ shiftedSqConjIdeal d 𝔟) :
    ((νB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) ∈ FractionalIdeal.dual ℤ ℚ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
  have hd : d.Prime := Fact.out; set B := Ideal.absNorm 𝔟.1; set I := shiftedPeriod d 𝔟
  have hB0 : (B : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟); have hd0 : (d : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero; have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
  have hbasis : ∀ j, Algebra.trace ℚ (realQuadField d) (((νB : realQuadField d) / (B : realQuadField d)) * basisOfFractionalIdeal (realQuadField d) I j) ∈ Set.range (Int.cast : ℤ → ℚ) := fun j ↦ by
    obtain ⟨hj_eq, hj_mem⟩ := (shiftedBasisElem_spec hd8 𝔟).1 j; set Y := shiftedBasisElem d 𝔟 j
    have hgal := congrArg (quadGalAut d) hj_eq; rw [map_mul, map_mul, map_natCast, quadGalAut_sqrt hd, quadGalAut_sq hd] at hgal
    have hβ : basisOfFractionalIdeal (realQuadField d) I j = -(quadGalAut d (Y : realQuadField d) * realQuadSqrtMem d) / ((B : realQuadField d) * (d : realQuadField d)) := by
      have h1 : -((B : realQuadField d) * realQuadSqrtMem d) * basisOfFractionalIdeal (realQuadField d) I j = quadGalAut d (Y : realQuadField d) := by rw [hgal]; ring
      rw [eq_div_iff (mul_ne_zero hB0 hd0), ← h1]; linear_combination -(basisOfFractionalIdeal (realQuadField d) I j * (B : realQuadField d)) * hsq
    have htr_rat : ((Algebra.trace ℚ (realQuadField d) (((νB : realQuadField d) / (B : realQuadField d)) * basisOfFractionalIdeal (realQuadField d) I j) : ℚ) : ℂ) = ((realQuadSymp d νB Y / (B : ℤ) ^ 2 : ℤ) : ℂ) := by
      obtain ⟨hne, huniv⟩ := realQuad_places_univ hd; have hsymp_div := Int.mul_ediv_cancel' (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hνB hj_mem).2.2; have hsymp_d := Int.mul_ediv_cancel' (realQuadTrace_mul_sqrt_dvd_d hd hd8 νB Y)
      have htr_z : ((realQuadTrace d (realQuadConj d νB * Y * realQuadSqrtInt d) : ℤ) : realQuadField d) = quadGalAut d (νB : realQuadField d) * (Y : realQuadField d) * realQuadSqrtMem d + (νB : realQuadField d) * quadGalAut d (Y : realQuadField d) * (-realQuadSqrtMem d) := by
        have hcoe_add : ∀ a b : 𝓞 (realQuadField d), ((a + b : 𝓞 (realQuadField d)) : realQuadField d) = (a : realQuadField d) + (b : realQuadField d) := fun _ _ ↦ rfl; have hcoe_mul : ∀ a b : 𝓞 (realQuadField d), ((a * b : 𝓞 (realQuadField d)) : realQuadField d) = (a : realQuadField d) * (b : realQuadField d) := fun _ _ ↦ rfl; have hcoe_int : ∀ n : ℤ, ((n : 𝓞 (realQuadField d)) : realQuadField d) = (n : realQuadField d) := fun _ ↦ rfl
        have hrc : ∀ z : 𝓞 (realQuadField d), ((realQuadConj d z : 𝓞 (realQuadField d)) : realQuadField d) = quadGalAut d (z : realQuadField d) := fun _ ↦ rfl; have hsq_coe : (realQuadSqrtInt d : realQuadField d) = realQuadSqrtMem d := rfl; have h := congrArg (fun x : 𝓞 (realQuadField d) ↦ (x : realQuadField d)) (realQuadConj_add_self hd hd8 (realQuadConj d νB * Y * realQuadSqrtInt d))
        simp only [hcoe_add, hcoe_mul, hcoe_int, hrc, hsq_coe, map_mul, quadGalAut_sqrt hd, quadGalAut_sq hd] at h; exact h.symm.trans (by ring)
      have hsymp_coe : ((B : realQuadField d) ^ 2 * (d : realQuadField d)) * ((realQuadSymp d νB Y / (B : ℤ) ^ 2 : ℤ) : realQuadField d) = quadGalAut d (νB : realQuadField d) * (Y : realQuadField d) * realQuadSqrtMem d - (νB : realQuadField d) * quadGalAut d (Y : realQuadField d) * realQuadSqrtMem d := by
        have h1 : (B : realQuadField d) ^ 2 * ((realQuadSymp d νB Y / (B : ℤ) ^ 2 : ℤ) : realQuadField d) = (realQuadSymp d νB Y : realQuadField d) := by exact_mod_cast hsymp_div
        have h2 : (d : realQuadField d) * ((realQuadTrace d (realQuadConj d νB * Y * realQuadSqrtInt d) / (d : ℤ) : ℤ) : realQuadField d) = (realQuadTrace d (realQuadConj d νB * Y * realQuadSqrtInt d) : realQuadField d) := by exact_mod_cast hsymp_d
        rw [show (B : realQuadField d) ^ 2 * (d : realQuadField d) * ((realQuadSymp d νB Y / (B : ℤ) ^ 2 : ℤ) : realQuadField d) = (d : realQuadField d) * ((B : realQuadField d) ^ 2 * ((realQuadSymp d νB Y / (B : ℤ) ^ 2 : ℤ) : realQuadField d)) by ring, h1, realQuadSymp, h2, htr_z]; ring
      have hsum_K : ((νB : realQuadField d) / (B : realQuadField d)) * basisOfFractionalIdeal (realQuadField d) I j + quadGalAut d (((νB : realQuadField d) / (B : realQuadField d)) * basisOfFractionalIdeal (realQuadField d) I j) = ((realQuadSymp d νB Y / (B : ℤ) ^ 2 : ℤ) : realQuadField d) := by
        rw [hβ, map_mul, map_div₀, map_div₀, map_neg, map_mul, map_mul, map_natCast, map_natCast, quadGalAut_sq hd, quadGalAut_sqrt hd]; apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hB0) hd0); rw [hsymp_coe]; field_simp [hB0, hd0]; ring
      rw [trace_eq_sum_realEmb]; change ∑ w ∈ Finset.univ, _ = _; rw [huniv, Finset.sum_pair hne, realEmb_negPlace_eq_posPlace_conj hd, ← Complex.ofReal_add, ← map_add, hsum_K]; simp
    exact ⟨realQuadSymp d νB Y / (B : ℤ) ^ 2, Rat.cast_injective (α := ℂ) (by simpa using htr_rat.symm)⟩
  refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mpr fun a ha ↦ ?_
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mpr ha)
  rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp only [Algebra.traceForm_apply, ← Int.cast_smul_eq_zsmul ℚ, map_sum, map_smul, smul_eq_mul]
  choose g hg using hbasis; change ∃ z : ℤ, (z : ℚ) = _; refine ⟨∑ j, c j * g j, ?_⟩; push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [← hg j]

private lemma realLinComb_mem_kernelBox {d : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) : ∃ R : ℝ, ∀ t ∈ unitCube I, (fun w ↦ (realLinComb I t w : ℂ)) ∈ kernelBox d R 1 := by
  let e := basisOfFractionalIdeal (realQuadField d) I; let R : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨R, fun t ht w ↦ ⟨?_, by simp [realLinComb, UpperHalfPlane.coe_vadd], by simp [realLinComb, UpperHalfPlane.coe_vadd]; exact le_max_left _ _⟩⟩
  simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
  calc |∑ j, t j * realEmb w (e j)| ≤ ∑ j, |t j| * |realEmb w (e j)| := (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ R := (Finset.sum_le_sum fun j _ ↦ show |t j| * |realEmb w (e j)| ≤ 1 * |realEmb w (e j)| from mul_le_mul_of_nonneg_right ((abs_of_nonneg (ht j (Set.mem_univ j)).1).symm ▸ (ht j (Set.mem_univ j)).2) (abs_nonneg _)).trans (by simpa only [one_mul] using (Finset.le_sup' (fun w ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans (le_max_right (1 : ℝ) _))

private lemma continuous_realLinComb_apply {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)] (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) (w : InfinitePlace (realQuadField d)) :
    Continuous (fun t ↦ (realLinComb I t w : ℂ)) := by simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop

private lemma shifted_unitCube_majorant {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    let I := shiftedPeriod d 𝔟
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {m : ℕ}, 1 ≤ m → ∃ v : shiftedFiber d 𝔫 ψ 𝔟 m → ℝ, Summable v ∧ (∑' X, v X) ≤ C₁ * (m : ℝ) ^ (1 / 4 : ℝ) ∧
      (∀ X : shiftedFiber d 𝔫 ψ 𝔟 m, Continuous (fun t ↦ shiftedTerm d k 𝔫 ψ 𝔟 X.1 (realLinComb I t))) ∧
      (∀ X : shiftedFiber d 𝔫 ψ 𝔟 m, ∀ t ∈ unitCube I, ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1 (realLinComb I t)‖ ≤ v X) := by
  dsimp only; set B := Ideal.absNorm 𝔟.1; set I := shiftedPeriod d 𝔟; set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ
  have hB0 : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟; have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB0; have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1; have hBc0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB0
  obtain ⟨R, hR⟩ := realLinComb_mem_kernelBox I; obtain ⟨c₀, hc₀_pos, hbox⟩ := kernelBox_poly_lower_bound Fact.out hd8 𝔫 ψ (R := R) zero_lt_one; obtain ⟨C₀, _, hmaj⟩ := summable_and_tsum_majorant_le Fact.out hd8 hk3 𝔫 ψ; have hmul := kernelModulus_mul_cofactor 𝔫 ψ
  let K : ℝ := (B : ℝ) ^ k * (kernelUnramRad 𝔫 ψ : ℝ) * c₀ ^ (-(k : ℝ) / 2); have hK_nn : 0 ≤ K := by positivity
  have hc1 := continuous_realLinComb_apply I (realQuadPosPlace d); have hc2 := continuous_realLinComb_apply I (realQuadNegPlace d); refine ⟨K * C₀ * (B : ℝ) ^ (1 / 2 : ℝ), by positivity, fun {m} hm ↦ ?_⟩
  let φ : shiftedFiber d 𝔫 ψ 𝔟 m → kernelFiber d 𝔫 ψ (B ^ 2 * m) := fun X ↦ ⟨⟨(B : ℤ) * X.1.a, X.1.y, (B : ℤ) * X.1.c⟩, by
    have hdvd := (sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 X.2.1 X.2.1).1; have hq := X.2.2; simp only [kernelQuadLat, shiftedQuadLat] at hq ⊢; rw [← Int.mul_ediv_cancel' hdvd]; push_cast; linear_combination (B : ℤ) ^ 2 * hq⟩
  have hφ_inj : Function.Injective φ := fun X₁ X₂ h ↦ Subtype.ext (KernelVec.ext (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hB0) (congrArg (fun Y : kernelFiber d 𝔫 ψ (B ^ 2 * m) ↦ Y.1.a) h))
    (congrArg (fun Y : kernelFiber d 𝔫 ψ (B ^ 2 * m) ↦ Y.1.y) h) (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hB0) (congrArg (fun Y : kernelFiber d 𝔫 ψ (B ^ 2 * m) ↦ Y.1.c) h)))
  have hpoly_rel : ∀ (X : shiftedFiber d 𝔫 ψ 𝔟 m) (w : HilbertHalfSpace (realQuadField d)), kernelPolyMatrix d (shiftedMatrix d N f' B X.1) w = (B : ℂ)⁻¹ * kernelPoly d N f' (φ X).1 w := fun X w ↦ by
    simp only [kernelPoly, kernelPolyMatrix, shiftedMatrix, kernelMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_neg, map_div₀, map_natCast, map_intCast, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast]
    field_simp [hBc0]; dsimp only [φ]; push_cast; ring
  have hm' : 1 ≤ B ^ 2 * m := Nat.mul_pos (pow_pos hB1 2) hm; obtain ⟨hsum_m', htsum_m'⟩ := hmaj hm'; let v : shiftedFiber d 𝔫 ψ 𝔟 m → ℝ := fun X ↦ K * (kernelNormSq d (φ X).1 + ((B ^ 2 * m : ℕ) : ℝ)) ^ (-(k : ℝ) / 2); have hv_sum : Summable v := (hsum_m'.comp_injective hφ_inj).mul_left K
  have hC₁_tsum : (∑' X, v X) ≤ (K * C₀ * (B : ℝ) ^ (1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    refine Real.tsum_le_of_sum_le (fun X ↦ mul_nonneg hK_nn (Real.rpow_nonneg (by unfold kernelNormSq; positivity) _)) fun F ↦ ?_
    have h1 : ∑ X ∈ F, (kernelNormSq d (φ X).1 + ((B ^ 2 * m : ℕ) : ℝ)) ^ (-(k : ℝ) / 2) = ∑ Y ∈ F.image φ, (kernelNormSq d Y.1 + ((B ^ 2 * m : ℕ) : ℝ)) ^ (-(k : ℝ) / 2) := (Finset.sum_image (f := fun Y : kernelFiber d 𝔫 ψ (B ^ 2 * m) ↦ (kernelNormSq d Y.1 + ((B ^ 2 * m : ℕ) : ℝ)) ^ (-(k : ℝ) / 2)) fun _ _ _ _ h ↦ hφ_inj h).symm
    have h2 := (hsum_m'.sum_le_tsum (F.image φ) fun _ _ ↦ Real.rpow_nonneg (by unfold kernelNormSq; positivity) _).trans htsum_m'
    have hB2_r : ((B ^ 2 * m : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by push_cast; rw [Real.mul_rpow (pow_nonneg hB_pos.le 2) (Nat.cast_nonneg m), ← Real.rpow_natCast (B : ℝ) 2, ← Real.rpow_mul hB_pos.le]; norm_num
    calc ∑ X ∈ F, v X = K * ∑ X ∈ F, (kernelNormSq d (φ X).1 + ((B ^ 2 * m : ℕ) : ℝ)) ^ (-(k : ℝ) / 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ K * (C₀ * ((B ^ 2 * m : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 hK_nn
      _ = (K * C₀ * (B : ℝ) ^ (1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by rw [hB2_r]; ring
  have hpoly_cont : ∀ X : shiftedFiber d 𝔫 ψ 𝔟 m, Continuous (fun t ↦ kernelPolyMatrix d (shiftedMatrix d N f' B X.1) (realLinComb I t)) := fun X ↦ by dsimp only [kernelPolyMatrix]; exact (((continuous_const.mul hc1).mul hc2).add (continuous_const.mul hc1)).add (continuous_const.mul hc2) |>.add continuous_const
  refine ⟨v, hv_sum, hC₁_tsum, fun X ↦ continuous_const.mul ((hpoly_cont X).zpow₀ _ fun t ↦ Or.inl (by
    rw [hpoly_rel X (realLinComb I t)]; have hpos : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) (φ X).1 := by rw [(φ X).2]; exact mul_pos (Int.natCast_pos.mpr (Fact.out : d.Prime).pos) (Int.natCast_pos.mpr hm')
    exact mul_ne_zero (inv_ne_zero hBc0) (kernelPoly_ne_zero Fact.out hd8 hmul.1 hmul.2.1 hpos _))), fun X t ht ↦ ?_⟩
  have hlow := hbox (B ^ 2 * m) (φ X) _ (hR t ht); have hm_pos : (0 : ℝ) < kernelNormSq d (φ X).1 + ((B ^ 2 * m : ℕ) : ℝ) := add_pos_of_nonneg_of_pos (by unfold kernelNormSq; positivity) (by exact_mod_cast hm')
  have hpoly_onC : kernelPoly d N f' (φ X).1 (realLinComb I t) = kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ)) := rfl
  have hQ_pos : 0 < ‖kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ))‖ := by nlinarith [norm_nonneg (kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ))), mul_pos hc₀_pos hm_pos]
  have hpow_eq : ‖kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ))‖ ^ (-(k : ℤ)) = (‖kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ))‖ ^ 2) ^ (-(k : ℝ) / 2) := by rw [← Real.rpow_intCast _ (-(k : ℤ)), ← Real.rpow_natCast (‖kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ))‖) 2, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
  have hpow_le : (‖kernelPolyOnC d N f' (φ X).1 (fun w ↦ (realLinComb I t w : ℂ))‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ c₀ ^ (-(k : ℝ) / 2) * (kernelNormSq d (φ X).1 + ((B ^ 2 * m : ℕ) : ℝ)) ^ (-(k : ℝ) / 2) := by have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc₀_pos hm_pos) hlow (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_two); rwa [Real.mul_rpow hc₀_pos.le hm_pos.le] at h1
  rw [shiftedTerm, hpoly_rel X (realLinComb I t), hpoly_onC, mul_zpow, inv_zpow, zpow_neg, inv_inv, norm_mul, norm_mul, norm_zpow, Complex.norm_natCast, norm_zpow, hpow_eq]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (norm_kernelWeight_le 𝔫 ψ X.1) (by positivity))).trans_eq (by dsimp only [v, K]; simp; ring)

private lemma integrableOn_subtype_shiftedTerm {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {m : ℕ} (hm : 1 ≤ m) (p : shiftedFiber d 𝔫 ψ 𝔟 m → Prop) (νB : 𝓞 (realQuadField d)) :
    IntegrableOn (fun t ↦ (∑' X : { X : shiftedFiber d 𝔫 ψ 𝔟 m // p X }, shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 (realLinComb (shiftedPeriod d 𝔟) t)) *
      (eF ((νB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) (realLinComb (shiftedPeriod d 𝔟) t))⁻¹) (unitCube (shiftedPeriod d 𝔟)) := by
  set I := shiftedPeriod d 𝔟; obtain ⟨_, _, hmaj⟩ := shifted_unitCube_majorant (k := k) hd8 hk3 𝔫 ψ 𝔟; obtain ⟨v, hv_sum, _, hcont_term, hbound⟩ := hmaj hm
  have heF_cont : Continuous (fun t ↦ (eF ((νB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) (realLinComb I t))⁻¹) := Continuous.inv₀ (by have hcoe := continuous_realLinComb_apply I; unfold eF; fun_prop) fun _ ↦ Complex.exp_ne_zero _
  exact ((continuousOn_tsum (fun X ↦ (hcont_term X.1).continuousOn) (hv_sum.comp_injective Subtype.coe_injective) fun X t ht ↦ hbound X.1 t ht).mul heF_cont.continuousOn).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma norm_exp_two_pi_I_succ (m : ℕ) (τ : UpperHalfPlane) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖ = Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) := by
  rw [Complex.norm_exp]; congr 1; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]; push_cast; ring

private lemma summable_poincare_qseries {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) (τ : UpperHalfPlane) :
    Summable fun m : ℕ ↦ ‖poincareFourierCoeff k N (⇑χ) n (m + 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖ := by
  obtain ⟨C, _, hC⟩ := norm_poincareFourierCoeff_le hk3 hN χ hn; let r : ℝ := Real.exp (-2 * Real.pi * (τ : ℂ).im); have hτ : 0 < (τ : ℂ).im := τ.im_pos; have hr_pos : 0 < r := Real.exp_pos _
  have hmaj : Summable (fun m : ℕ ↦ C * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * r ^ (m + 1))) := (((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (k - 1) (by rw [Real.norm_of_nonneg hr_pos.le]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])))).mul_left C).congr fun m ↦ by push_cast; ring
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_; rw [norm_mul, norm_exp_two_pi_I_succ, show -2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im = ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * (τ : ℂ).im) by ring, Real.exp_natCast_mul, ← mul_assoc]
  exact mul_le_mul (hC (m + 1) (Nat.succ_pos m)) le_rfl (pow_nonneg hr_pos.le _) (by positivity)

private lemma tsum_dvd_succ (r : ℕ) (hr1 : 1 ≤ r) (g : ℕ → ℂ) (hg : Summable g) :
    Summable (fun a : ℕ ↦ if r ∣ a + 1 then g ((a + 1) / r - 1) else 0) ∧ (∑' a : ℕ, if r ∣ a + 1 then g ((a + 1) / r - 1) else 0) = ∑' b : ℕ, g b := by
  let h : ℕ → ℂ := fun a ↦ if r ∣ a + 1 then g ((a + 1) / r - 1) else 0; let ι : ℕ → ℕ := fun b ↦ r * (b + 1) - 1
  have hinj : Function.Injective ι := fun b₁ b₂ hb ↦ Nat.succ_injective (mul_left_cancel₀ (by omega) ((Nat.sub_add_cancel (Nat.mul_pos hr1 (Nat.succ_pos b₁))).symm.trans ((congrArg (· + 1) hb).trans (Nat.sub_add_cancel (Nat.mul_pos hr1 (Nat.succ_pos b₂))))))
  have himg : Function.support h ⊆ Set.range ι := fun a ha ↦ by by_contra hnot; apply ha; dsimp only [h]; have hdvd : ¬ r ∣ a + 1 := fun ⟨k, hk⟩ ↦ hnot ⟨k - 1, by cases k with | zero => simp at hk | succ b => dsimp [ι]; rw [← hk]; omega⟩; simp [hdvd]
  have hcomp : (fun b ↦ h (ι b)) = g := by ext b; have h1 := Nat.mul_pos hr1 (Nat.succ_pos b); dsimp only [h]; split_ifs with hdvd <;> [rw [show (ι b + 1) / r - 1 = b by dsimp [ι]; rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left _ hr1]; omega]; exact False.elim (hdvd ⟨b + 1, by dsimp [ι]; rw [Nat.sub_add_cancel h1]⟩)]
  exact ⟨(hinj.summable_iff (fun a ha ↦ by_contra fun hne ↦ ha (himg hne))).mp (by rwa [show h ∘ ι = g from hcomp]), by rw [← hinj.tsum_eq himg, hcomp]⟩

private lemma shiftedOmegaMPos_term_eq {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b, b⁻¹ ^ 2 = c) (c : NarrowClassGroup (realQuadField d)) {m : ℕ} (hm : 1 ≤ m)
    {νB : 𝓞 (realQuadField d)} (hνB_mem : νB ∈ shiftedSqConjIdeal d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c))
    (hνB_pos : NumberField.IsTotallyPositive (νB : realQuadField d)) (a : ℕ) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; let B := Ideal.absNorm 𝔟.1; let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ
    let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
    2 * ((m : ℂ) ^ (k - 1)) * ((Real.sqrt d : ℂ) * shiftedKernelKloosterman d 𝔫 ψ 𝔟 m (a + 1) νB *
      kernelArchIntegral k ((N * f' * d * (a + 1) : ℕ) : ℝ) ((m : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)
        (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d))) (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)))) =
      ∑ r ∈ (Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
        if r ∣ a + 1 then kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
          (((N * ((a + 1) / r) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) ((N𝔪 / r ^ 2 : ℕ) : ℤ) (N * ((a + 1) / r)) *
            besselIntegral k (m : ℝ) (((N𝔪 / r ^ 2 : ℕ) : ℝ) / ((N * ((a + 1) / r) : ℕ) : ℝ) ^ 2)) else 0 := by
  dsimp only; set 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; set B := Ideal.absNorm 𝔟.1; set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set χ := ratDirichletChar 𝔫 ψ; set N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
  set ν₁ := realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d)); set ν₂ := realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d))
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); have hf'0 : f' ≠ 0 := (kernelModulus_mul_cofactor 𝔫 ψ).2.1; have hd_pos : 0 < d := (Fact.out : d.Prime).pos
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_quadIdeal_ne_zero 𝔟)); have hpos := (isTotallyPositive_iff_pos_neg _).mp hνB_pos
  have hν1_pos : 0 < ν₁ := by dsimp only [ν₁]; rw [map_div₀, map_natCast]; exact div_pos hpos.1 hB_pos
  have hν2_pos : 0 < ν₂ := by dsimp only [ν₂]; rw [map_div₀, map_natCast]; exact div_pos hpos.2 hB_pos
  obtain ⟨_, hB2_dvd, hN𝔪_eq, _, hr_props, hr_mem⟩ := shiftedDivisors_props hd8 𝔟 hνB_mem hνB_pos
  have hν12_mul : ν₁ * ν₂ = (N𝔪 : ℝ) := by
    dsimp only [ν₁, ν₂]; simp only [map_div₀, map_natCast, div_mul_div_comm]; rw [← sq (B : ℝ), ← realQuadNorm_coe_eq_mul_embs hd8 νB]
    have h1 : (realQuadNorm d νB : ℝ) = (B : ℝ) ^ 2 * (N𝔪 : ℝ) := by exact_mod_cast (hN𝔪_eq ▸ (Int.mul_ediv_cancel' hB2_dvd).symm)
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hB_pos.ne')]
  set a₁ := a + 1; have ha₁ : 1 ≤ a₁ := Nat.succ_pos a; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hA : (0 : ℝ) < (N * f' * d * a₁ : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN1 (Nat.pos_of_ne_zero hf'0)) hd_pos) ha₁
  rw [kernelArchIntegral_eq_bessel hk3 hA (by positivity) ν₁ ν₂, ite_eq_left_of_eq_true _ _ (eq_true hν2_pos)]
  have hscale := besselIntegral_scale hk3 ν₁ (β := ν₂ * ((m : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2)) (mul_nonneg hν2_pos.le (by positivity)) (div_pos hm_pos hν1_pos)
  rw [div_mul_cancel₀ _ hν1_pos.ne', show ν₂ * ((m : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2) / ((m : ℝ) / ν₁) = (N𝔪 : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2 by rw [← hν12_mul]; field_simp [hν1_pos.ne', hm_pos.ne']] at hscale
  have h𝔟_cop : IsCoprime 𝔟.1 (liftLevel d (dLevel d 𝔫)).1 := by
    dsimp only [𝔟]; unfold squareClassIdeal; split_ifs
    · exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
    · exact (NumberField.NarrowClassGroup.exists_mk0_eq_and_isCoprime (hsurj c).choose (liftLevel d (dLevel d 𝔫))).choose_spec.2
  rw [hscale, shiftedKernelKloosterman_eq hd8 𝔫 hdN ψ 𝔟 h𝔟_cop m ha₁ νB hνB_mem]
  have hnorm_pow : ((m : ℂ) ^ (k - 1)) * ((ν₂ : ℂ) ^ (k - 1) * (((m : ℝ) / ν₁ : ℝ) : ℂ) ^ (1 - (k : ℤ))) = (N𝔪 : ℂ) ^ (k - 1) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_pow, inv_div, div_eq_mul_inv,
      show (m : ℂ) ^ (k - 1) * ((ν₂ : ℂ) ^ (k - 1) * ((ν₁ : ℂ) ^ (k - 1) * ((m : ℂ) ^ (k - 1))⁻¹)) = ((m : ℂ) ^ (k - 1) * ((m : ℂ) ^ (k - 1))⁻¹) * ((ν₁ : ℂ) * (ν₂ : ℂ)) ^ (k - 1) by rw [mul_pow]; ring,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))), one_mul]; congr 1; exact_mod_cast hν12_mul
  calc _ = (2 * ((Real.sqrt d : ℂ) * (kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ))) * ((((f' * d : ℕ) : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)))) *
          ((m : ℂ) ^ (k - 1) * ((ν₂ : ℂ) ^ (k - 1) * (((m : ℝ) / ν₁ : ℝ) : ℂ) ^ (1 - (k : ℤ)))) * (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) *
          besselIntegral k (m : ℝ) ((N𝔪 : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2) * ∑ r ∈ (Nat.divisors a₁).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
            (r : ℂ) * kernelBCChar d 𝔫 ψ r * kloostermanSum N (⇑χ⁻¹) (m : ℤ) ((realQuadNorm d νB / (B : ℤ) ^ 2) / (r : ℤ) ^ 2) (N * (a₁ / r)) := by
        rw [show ((((N * f' * d * a₁ : ℕ) : ℝ) : ℂ) ^ (-(k : ℤ))) = (((f' * d : ℕ) : ℂ) ^ (-(k : ℤ))) * (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) by rw [Complex.ofReal_natCast, show N * f' * d * a₁ = (f' * d) * (N * a₁) by ring, Nat.cast_mul, mul_zpow]]; ring
    _ = ∑ r ∈ ((Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)).filter (fun r ↦ r ∣ a₁),
          kernelFourierConst d k 𝔫 ψ * ((r : ℂ) * kernelBCChar d 𝔫 ψ r * (N𝔪 : ℂ) ^ (k - 1) * (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) ((N𝔪 : ℤ) / (r : ℤ) ^ 2) (N * (a₁ / r)) * besselIntegral k (m : ℝ) ((N𝔪 : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2)) := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd_pos))), show 2 * kernelGaussSum d 𝔫 ψ 1 * ((((f' * d : ℕ) : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ))) = kernelFourierConst d k 𝔫 ψ by dsimp only [kernelFourierConst]; ring, hnorm_pow, Finset.mul_sum, hN𝔪_eq]
        refine Finset.sum_congr (Finset.ext fun r ↦ ?_) fun r _ ↦ by ring
        rw [Finset.mem_filter, Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hr_mem a₁ r ha₁ h1 h2, (Nat.mem_divisors.mp h1).1⟩, fun ⟨hrk, hdvd⟩ ↦ ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.succ_ne_zero a⟩, (Finset.mem_filter.mp hrk).2⟩⟩
    _ = _ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r hr ↦ ?_; split_ifs with hdvd
        · obtain ⟨hr1, hsq, _⟩ := hr_props r hr; set nr := N𝔪 / r ^ 2; have hna : N * a₁ = r * (N * (a₁ / r)) := by rw [← mul_left_comm, Nat.mul_div_cancel' hdvd]
          have hN_eq : N𝔪 = r ^ 2 * nr := (Nat.mul_div_cancel' hsq).symm; have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hr_pow : (r : ℂ) * (r : ℂ) ^ (2 * (k - 1)) * (r : ℂ) ^ (-(k : ℤ)) = (r : ℂ) ^ (k - 1) := by
            nth_rw 1 [← zpow_one (r : ℂ)]; rw [← zpow_natCast (r : ℂ) (2 * (k - 1)), ← zpow_add₀ hr0, ← zpow_add₀ hr0, ← zpow_natCast (r : ℂ) (k - 1)]; congr 1; omega
          rw [show (N𝔪 : ℤ) / (r : ℤ) ^ 2 = (nr : ℤ) by exact_mod_cast (Int.natCast_ediv N𝔪 (r ^ 2)).symm, show (N𝔪 : ℂ) ^ (k - 1) = (r : ℂ) ^ (2 * (k - 1)) * (nr : ℂ) ^ (k - 1) by rw [hN_eq]; push_cast; rw [mul_pow, ← pow_mul, mul_comm 2 (k - 1)],
            show (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) = (r : ℂ) ^ (-(k : ℤ)) * (((N * (a₁ / r) : ℕ) : ℂ) ^ (-(k : ℤ))) by rw [hna, Nat.cast_mul, mul_zpow],
            show (N𝔪 : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2 = (nr : ℝ) / ((N * (a₁ / r) : ℕ) : ℝ) ^ 2 by rw [hN_eq, hna]; push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (r : ℝ) ≠ 0)]]
          rw [show kernelFourierConst d k 𝔫 ψ * ((r : ℂ) * kernelBCChar d 𝔫 ψ r * ((r : ℂ) ^ (2 * (k - 1)) * (nr : ℂ) ^ (k - 1)) * ((r : ℂ) ^ (-(k : ℤ)) * (((N * (a₁ / r) : ℕ) : ℂ) ^ (-(k : ℤ)))) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (nr : ℤ) (N * (a₁ / r)) * besselIntegral k (m : ℝ) ((nr : ℝ) / ((N * (a₁ / r) : ℕ) : ℝ) ^ 2)) =
            kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r * ((r : ℂ) * (r : ℂ) ^ (2 * (k - 1)) * (r : ℂ) ^ (-(k : ℤ))) * (nr : ℂ) ^ (k - 1) * (((N * (a₁ / r) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (nr : ℤ) (N * (a₁ / r)) * besselIntegral k (m : ℝ) ((nr : ℝ) / ((N * (a₁ / r) : ℕ) : ℝ) ^ 2)) by ring, hr_pow]
        · rfl

/-- Exact Poincaré-Fourier coefficient identity for `m^{k-1} · fourierCoeff (ω_{m, 𝔟_c}) (νB / B)`. -/
theorem fourierCoeff_shiftedOmegaM {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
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
    let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
    (m : ℂ) ^ (k - 1) *
        fourierCoeff (shiftedPeriod d 𝔟) (shiftedOmegaM d k 𝔫 ψ 𝔟 m)
          ((νB : realQuadField d) / (B : realQuadField d)) =
      kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ (Nat.divisors N𝔪).filter
            (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
          kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
            poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) m := by
  dsimp only; set 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; set B := Ideal.absNorm 𝔟.1; set N := Ideal.absNorm 𝔫.1; set I := shiftedPeriod d 𝔟; set χ := ratDirichletChar 𝔫 ψ; set N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
  have hν_mem := mem_dual_shiftedPeriod hd8 𝔟 hνB_mem
  have hsplit : fourierCoeff I (shiftedOmegaM d k 𝔫 ψ 𝔟 m) ((νB : realQuadField d) / (B : realQuadField d)) =
      fourierCoeff I (shiftedOmegaMZero d k 𝔫 ψ 𝔟 m) ((νB : realQuadField d) / (B : realQuadField d)) + 2 * fourierCoeff I (shiftedOmegaMPos d k 𝔫 ψ 𝔟 m) ((νB : realQuadField d) / (B : realQuadField d)) := by
    rw [fourierCoeff_of_mem_dual _ hν_mem, fourierCoeff_of_mem_dual _ hν_mem, fourierCoeff_of_mem_dual _ hν_mem,
      show (fun t ↦ shiftedOmegaM d k 𝔫 ψ 𝔟 m (realLinComb I t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹) =
        fun t ↦ shiftedOmegaMZero d k 𝔫 ψ 𝔟 m (realLinComb I t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ + (2 : ℂ) * (shiftedOmegaMPos d k 𝔫 ψ 𝔟 m (realLinComb I t) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹) by
        ext t; rw [(shiftedOmegaM_summable_and_fold hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm (realLinComb I t)).2]; ring]
    exact (integral_add (integrableOn_subtype_shiftedTerm hd8 hk3 𝔫 ψ 𝔟 hm (fun X ↦ X.1.a = 0) νB) ((integrableOn_subtype_shiftedTerm hd8 hk3 𝔫 ψ 𝔟 hm (fun X ↦ 0 < X.1.a) νB).const_mul 2)).trans (by rw [integral_const_mul]; rfl)
  rw [hsplit]; have hzero := fourierCoeff_shiftedOmegaMZero hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm νB hνB_mem hνB_pos
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); obtain ⟨_, _, _, _, hr_props, _⟩ := shiftedDivisors_props hd8 𝔟 hνB_mem hνB_pos
  let S := (Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)
  let g : ℕ → ℕ → ℂ := fun r b ↦ kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
    (((N * (b + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) ((N𝔪 / r ^ 2 : ℕ) : ℤ) (N * (b + 1)) * besselIntegral k (m : ℝ) (((N𝔪 / r ^ 2 : ℕ) : ℝ) / ((N * (b + 1) : ℕ) : ℝ) ^ 2))
  let h : ℕ → ℕ → ℂ := fun r a ↦ if r ∣ a + 1 then g r ((a + 1) / r - 1) else 0
  have hh_sum : ∀ r ∈ S, Summable (h r) ∧ ∑' a : ℕ, h r a = ∑' b : ℕ, g r b := fun r hr ↦ tsum_dvd_succ r (hr_props r hr).1 (g r) ((summable_norm_poincareFourierCoeff hk3 hN1 χ⁻¹ (hr_props r hr).2.2 hm).of_norm.mul_left _)
  have hterm : ∀ a : ℕ, 2 * ((m : ℂ) ^ (k - 1)) * ((Real.sqrt d : ℂ) * shiftedKernelKloosterman d 𝔫 ψ 𝔟 m (a + 1) νB * kernelArchIntegral k ((N * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ) ((m : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)
        (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d))) (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)))) = ∑ r ∈ S, h r a := fun a ↦ by
    rw [shiftedOmegaMPos_term_eq hd8 hk3 𝔫 hdN ψ hsurj c hm hνB_mem hνB_pos a]; refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [h, g]
    split_ifs with hdvd <;> [rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos a) hdvd) (Nat.pos_of_ne_zero (by rintro rfl; simp at hdvd)))]; rfl]
  have hpos_sum : Summable (fun a : ℕ ↦ (Real.sqrt d : ℂ) * shiftedKernelKloosterman d 𝔫 ψ 𝔟 m (a + 1) νB * kernelArchIntegral k ((N * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ) ((m : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)
        (realEmb (realQuadPosPlace d) ((νB : realQuadField d) / (B : realQuadField d))) (realEmb (realQuadNegPlace d) ((νB : realQuadField d) / (B : realQuadField d)))) :=
    ((summable_sum fun r hr ↦ (hh_sum r hr).1).mul_left (2 * (m : ℂ) ^ (k - 1))⁻¹).congr fun a ↦ by rw [← hterm a, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))), one_mul]
  have hpos_eval : ((m : ℂ) ^ (k - 1)) * (2 * fourierCoeff I (shiftedOmegaMPos d k 𝔫 ψ 𝔟 m) ((νB : realQuadField d) / (B : realQuadField d))) = ∑ r ∈ S, ∑' b : ℕ, g r b := by
    rw [fourierCoeff_shiftedOmegaMPos hd8 hk hk3 𝔫 hdN ψ hodd hsurj c hm νB hνB_mem hνB_pos, show ((m : ℂ) ^ (k - 1)) * (2 * ∑' a : ℕ, _) = (2 * (m : ℂ) ^ (k - 1)) * ∑' a : ℕ, _ by ring,
      ← hpos_sum.tsum_mul_left]; simp_rw [hterm]; rw [Summable.tsum_finsetSum fun r hr ↦ (hh_sum r hr).1]; exact Finset.sum_congr rfl fun r hr ↦ (hh_sum r hr).2
  have hzero_m : ((m : ℂ) ^ (k - 1)) * (kernelFourierConst d k 𝔫 ψ * ∑ r ∈ S, if N𝔪 / r ^ 2 = m then kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) else 0) =
      ∑ r ∈ S, kernelFourierConst d k 𝔫 ψ * (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * if m = N𝔪 / r ^ 2 then (1 : ℂ) else 0) := by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs with h1 h2 h2 <;> [rw [h1]; omega; omega; simp]; ring
  rw [mul_add, hzero, hzero_m, hpos_eval, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  dsimp only [poincareFourierCoeff, g]; rw [(summable_norm_poincareFourierCoeff hk3 hN1 χ⁻¹ (hr_props r hr).2.2 hm).of_norm.tsum_mul_left]; ring

/-- Exact conjugate-Poincaré expansion of `fourierCoeff (fun w ↦ conj(Ω_𝔟^c(w; τ))) (νB / B)`. -/
theorem fourierCoeff_shiftedOmegaConj_conj {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d))
    (νB : 𝓞 (realQuadField d))
    (hνB_mem : νB ∈ shiftedSqConjIdeal d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c))
    (hνB_pos : NumberField.IsTotallyPositive (νB : realQuadField d))
    (τ : UpperHalfPlane) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
    let B := Ideal.absNorm 𝔟.1
    let N := Ideal.absNorm 𝔫.1
    let N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
    fourierCoeff (shiftedPeriod d 𝔟)
        (fun w ↦ starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 w τ))
        ((νB : realQuadField d) / (B : realQuadField d)) =
      kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ (Nat.divisors N𝔪).filter
            (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
          kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
            starRingEnd ℂ (poincareSeries k N (⇑(ratDirichletChar 𝔫 ψ)) (N𝔪 / r ^ 2) τ) := by
  dsimp only; set 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c; set B := Ideal.absNorm 𝔟.1; set N := Ideal.absNorm 𝔫.1; set I := shiftedPeriod d 𝔟; set N𝔪 := (realQuadNorm d νB).natAbs / B ^ 2
  let τ' : UpperHalfPlane := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩
  let e : ℕ → ℂ := fun m ↦ starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))); let cc : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) ^ (k - 1) * e m
  have he_eq : ∀ m : ℕ, e m = Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)) := fun m ↦ by dsimp only [e, τ']; rw [← Complex.exp_conj]; congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
  have he_norm : ∀ m : ℕ, ‖e m‖ = Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) := fun m ↦ by dsimp only [e]; rw [Complex.norm_conj, norm_exp_two_pi_I_succ]
  have hφ : (fun w ↦ starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 w τ)) = fun w ↦ ∑' m : ℕ, cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) w := by
    ext w; dsimp only [shiftedOmegaConj]; rw [starRingEnd_self_apply]; change shiftedOmega d k 𝔫 ψ 𝔟 w τ' = _; unfold shiftedOmega; refine tsum_congr fun m ↦ ?_; dsimp only [cc]; rw [he_eq m]; ring
  have hν_mem := mem_dual_shiftedPeriod hd8 𝔟 hνB_mem; rw [hφ, fourierCoeff_of_mem_dual _ hν_mem]
  have heF_cont : Continuous (fun t ↦ (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹) := by refine Continuous.inv₀ ?_ fun _ ↦ Complex.exp_ne_zero _; have hcoe := continuous_realLinComb_apply I; unfold eF; fun_prop
  obtain ⟨C₁, _, hmaj⟩ := shifted_unitCube_majorant (k := k) hd8 hk3 𝔫 ψ 𝔟; choose v_arr hv_sum hv_tsum hcont_term hv_bd using fun m : ℕ ↦ hmaj (Nat.succ_pos m)
  let r : ℝ := Real.exp (-2 * Real.pi * (τ : ℂ).im); have hτ : 0 < (τ : ℂ).im := τ.im_pos; have hr_pos : 0 < r := Real.exp_pos _
  let Mν : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w ((νB : realQuadField d) / (B : realQuadField d)) * 1)
  have hinv : ∀ t, ‖(eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹‖ = Mν := fun t ↦ by rw [norm_inv, ← realLinCombAt_one I t, norm_eF_realLinCombAt, ← Real.exp_neg]; congr 1; ring
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (fun t ↦ (cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹) (volume.restrict (unitCube I)) := fun m ↦
    ((continuousOn_const.mul (continuousOn_tsum (fun X ↦ (hcont_term m X).continuousOn) (hv_sum m) fun X t ht ↦ hv_bd m X t ht)).mul heF_cont.continuousOn).aestronglyMeasurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have homega_bd : ∀ m : ℕ, ∀ t ∈ unitCube I, ‖shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)‖ ≤ C₁ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := fun m t ht ↦
    (norm_tsum_le_tsum_norm ((hv_sum m).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun X ↦ hv_bd m X t ht)).trans
      (((hv_sum m).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun X ↦ hv_bd m X t ht).tsum_le_tsum (fun X ↦ hv_bd m X t ht) (hv_sum m) |>.trans (hv_tsum m))
  let u : ℕ → ℝ := fun m ↦ (Mν * C₁) * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1))
  have hu_sum : Summable u := ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg hr_pos.le]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])))).mul_left (Mν * C₁)
  have hbound : ∀ m : ℕ, ∀ t ∈ unitCube I, ‖(cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹‖ ≤ u m := fun m t ht ↦ by
    rw [norm_mul, norm_mul, hinv, show ‖cc m‖ = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * r ^ (m + 1) by dsimp only [cc, r]; rw [norm_mul, norm_pow, Complex.norm_natCast, he_norm, ← Real.exp_natCast_mul]; congr 2; ring]
    have hq : ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hpow : ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)])
    calc _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * r ^ (m + 1) * (C₁ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * Mν := by gcongr; exact homega_bd m t ht
      _ = (Mν * C₁) * ((((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * r ^ (m + 1)) := by ring
      _ ≤ u m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hr_pos.le _)) (by positivity)
  have hlint : ∑' m : ℕ, ∫⁻ t in unitCube I, ‖(cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hu_sum]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun m ↦ (setLIntegral_mono_ae' (g := fun _ ↦ ENNReal.ofReal (u m)) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (ae_of_all _ fun t ht ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound m t ht))).trans_eq
        (by rw [setLIntegral_const, show (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) = unitCube I from rfl, volume_unitCube, mul_one]))
  have hswap : ∀ t ∈ unitCube I, (∑' m : ℕ, cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ =
      ∑' m : ℕ, (cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ := fun t ht ↦ by
    have hMν_pos : 0 < Mν := Real.exp_pos _
    exact (((hu_sum.mul_left Mν⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      have hb := hbound m t ht; rw [norm_mul, hinv] at hb
      calc ‖cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)‖ = Mν⁻¹ * (‖cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)‖ * Mν) := by field_simp [hMν_pos.ne']
        _ ≤ Mν⁻¹ * u m := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hMν_pos.le)).of_norm.tsum_mul_right _).symm
  rw [show (∫ t in unitCube (shiftedPeriod d 𝔟), (∑' m : ℕ, cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb (shiftedPeriod d 𝔟) t)) *
        (eF ((νB : realQuadField d) / (Ideal.absNorm 𝔟.1 : realQuadField d)) (realLinComb (shiftedPeriod d 𝔟) t))⁻¹) =
      ∫ t in unitCube I, ∑' m : ℕ, (cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹ from
    MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hswap, MeasureTheory.integral_tsum hmeas hlint]
  let S := (Nat.divisors N𝔪).filter (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)
  rw [show (∑' m : ℕ, ∫ t in unitCube I, (cc m * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (realLinComb I t)) * (eF ((νB : realQuadField d) / (B : realQuadField d)) (realLinComb I t))⁻¹) =
      ∑' m : ℕ, e m * (kernelFourierConst d k 𝔫 ψ * ∑ r ∈ S, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1)) from
    tsum_congr fun m ↦ by simp_rw [mul_assoc]; rw [integral_const_mul, ← fourierCoeff_of_mem_dual _ hν_mem, show cc m = e m * ((m + 1 : ℕ) : ℂ) ^ (k - 1) by dsimp only [cc]; ring, mul_assoc, fourierCoeff_shiftedOmegaM hd8 hk hk3 𝔫 hdN ψ hodd hsurj c (Nat.succ_pos m) νB hνB_mem hνB_pos]; dsimp only [S, N𝔪, B, N, 𝔟]; simp only [Nat.succ_eq_add_one, mul_assoc]]
  let f : ℕ → ℕ → ℂ := fun r m ↦ kernelFourierConst d k 𝔫 ψ * (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * (e m * poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1)))
  have hrew : ∀ m : ℕ, e m * (kernelFourierConst d k 𝔫 ψ * ∑ r ∈ S, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ((N𝔪 / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
      poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1)) = ∑ r ∈ S, f r m := fun m ↦ by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [f]; ring
  obtain ⟨_, _, _, _, hr_props, _⟩ := shiftedDivisors_props hd8 𝔟 hνB_mem hνB_pos; have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)
  have hP_sum : ∀ r ∈ S, Summable (fun m : ℕ ↦ e m * poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1)) ∧
      (∑' m : ℕ, e m * poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1)) = starRingEnd ℂ (poincareSeries k N (⇑(ratDirichletChar 𝔫 ψ)) (N𝔪 / r ^ 2) τ) := fun r hr ↦ by
    have hnr := (hr_props r hr).2.2
    have hrew_r : ∀ m : ℕ, e m * poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1) =
        starRingEnd ℂ (poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)) (N𝔪 / r ^ 2) (m + 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) := fun m ↦ by
      have hconj := conj_poincareFourierCoeff hk hk3 hN1 (ratDirichletChar 𝔫 ψ) hodd hnr (Nat.succ_pos m)
      dsimp only [e]; rw [show poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (N𝔪 / r ^ 2) (m + 1) = starRingEnd ℂ (poincareFourierCoeff k N (⇑(ratDirichletChar 𝔫 ψ)) (N𝔪 / r ^ 2) (m + 1)) by rw [← hconj, Complex.conj_conj], map_mul]; ring
    simp_rw [hrew_r]; refine ⟨(summable_poincare_qseries hk3 hN1 (ratDirichletChar 𝔫 ψ) hnr τ).of_norm.star, ?_⟩; rw [← Complex.conj_tsum, ← poincareSeries_eq_tsum_fourier hk3 hN1 (ratDirichletChar 𝔫 ψ) hnr τ]
  simp_rw [hrew]; rw [Summable.tsum_finsetSum (fun r hr ↦ ((hP_sum r hr).1.mul_left _).mul_left _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [((hP_sum r hr).1.mul_left _).tsum_mul_left, (hP_sum r hr).1.tsum_mul_left, (hP_sum r hr).2]

end Lib.HilbertGalois.Rational
