module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertGalois.Rational.Gamma0UnfoldingDomain
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelOmegaTauProps
import Lib.HilbertGalois.Rational.PoincareCuspBound
import Lib.HilbertGalois.Rational.PoincareUnfolding
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertGalois.Rational.RatClassicalBounds
import Lib.Speed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Integrability and exact `q`-series expansion of the Saito–Shintani lift `I(g)(z)`

* `integrableOn_petersson_kernelOmegaConj`: integrability of `petersson k (Ω^c(z; ·)) g_cl`
  over `gamma0FundDom N`.
* `summable_norm_kernelLift_qseries`: uniform Weierstrass M-test majorant on `{Im z_w ≥ δ}` for
  the Saito–Shintani `q`-series `∑_{ν ≫ 0} (C₁ ∑_{r ∣ ν} ε(r) r^{k-1} c(N(ν)/r², g)) e_K(ν z)`.
* `hasSum_kernelLiftFun`: exact `q`-expansion of `kernelLiftFun d k 𝔫 ψ g z` on all of `ℍ²`,
  obtained by integrating `hasSum_conj_kernelOmegaConj_poincare` term-by-term over `gamma0FundDom N`
  and evaluating each term via `peterssonGamma0_poincareSeries`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.Rational

private lemma exists_im_pos_le {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (z : HilbertHalfSpace (realQuadField d)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : InfinitePlace (realQuadField d), δ ≤ (z w).im :=
  ⟨_, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos, fun w ↦ Finset.inf'_le _ (Finset.mem_univ w)⟩

private lemma realQuadTrace_eq_sum_realEmb {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (ν : 𝓞 (realQuadField d)) :
    (realQuadTrace d ν : ℝ) = ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) := by
  have hd : d.Prime := Fact.out; obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have hadd : (ν : realQuadField d) + quadGalAut d (ν : realQuadField d) = (realQuadTrace d ν : realQuadField d) := by
    simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (realQuadConj_add_self hd hd8 ν)
  rw [show (∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d)) =
      ∑ w ∈ Finset.univ, realEmb w (ν : realQuadField d) from rfl,
    huniv, Finset.sum_pair hne, realEmb_negPlace_eq_posPlace_conj hd, ← map_add, hadd]; simp

private lemma kernelDivisors_props {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] {ν : 𝓞 (realQuadField d)}
    (hν : NumberField.IsTotallyPositive (ν : realQuadField d)) :
    0 < (realQuadTrace d ν : ℝ) ∧ ((realQuadNorm d ν).natAbs : ℝ) ≤ (realQuadTrace d ν : ℝ) ^ 2 ∧
      (kernelDivisors d ν).card ≤ (realQuadNorm d ν).natAbs ∧ ∀ r ∈ kernelDivisors d ν,
        1 ≤ r ∧ r ^ 2 ∣ (realQuadNorm d ν).natAbs ∧ 1 ≤ (realQuadNorm d ν).natAbs / r ^ 2 := by
  classical
  have hd : d.Prime := Fact.out; obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have hpos := NumberField.isTotallyPositive_iff.mp hν
  have hp1 : 0 < realEmb (realQuadPosPlace d) (ν : realQuadField d) := hpos _ (IsTotallyReal.isReal _)
  have hp2 : 0 < realEmb (realQuadNegPlace d) (ν : realQuadField d) := hpos _ (IsTotallyReal.isReal _)
  have hnorm_coe : (realQuadNorm d ν : ℝ) =
      realEmb (realQuadPosPlace d) (ν : realQuadField d) * realEmb (realQuadNegPlace d) (ν : realQuadField d) := by
    have hmul : (ν : realQuadField d) * quadGalAut d (ν : realQuadField d) = (realQuadNorm d ν : realQuadField d) := by
      simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (realQuadConj_mul_self hd hd8 ν)
    rw [realEmb_negPlace_eq_posPlace_conj hd, ← map_mul, hmul]; simp
  have hnorm_pos : 0 < realQuadNorm d ν := Int.cast_pos.mp (hnorm_coe ▸ mul_pos hp1 hp2)
  have hnat_pos : 0 < (realQuadNorm d ν).natAbs := Int.natAbs_pos.mpr hnorm_pos.ne'
  have htr : (realQuadTrace d ν : ℝ) =
      realEmb (realQuadPosPlace d) (ν : realQuadField d) + realEmb (realQuadNegPlace d) (ν : realQuadField d) := by
    rw [realQuadTrace_eq_sum_realEmb hd8 ν, show (∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d)) =
      ∑ w ∈ Finset.univ, realEmb w (ν : realQuadField d) from rfl, huniv, Finset.sum_pair hne]
  have hnat_le_tr : ((realQuadNorm d ν).natAbs : ℝ) ≤ (realQuadTrace d ν : ℝ) ^ 2 := by
    have hcoe : ((realQuadNorm d ν).natAbs : ℝ) = (realQuadNorm d ν : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hnorm_pos.le]
    rw [hcoe, hnorm_coe, htr]; nlinarith [hp1, hp2]
  have hcard : (kernelDivisors d ν).card ≤ (realQuadNorm d ν).natAbs :=
    (Finset.card_le_card fun r hr ↦ Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr).1,
      Nat.le_of_dvd hnat_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)⟩).trans_eq (by rw [Nat.card_Ioc, Nat.sub_zero])
  have hdvd_sq : ∀ r : ℕ, ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν → r ^ 2 ∣ (realQuadNorm d ν).natAbs := by
    rintro r ⟨μ, rfl⟩
    have hmul : realQuadNorm d (((r : ℕ) : 𝓞 (realQuadField d)) * μ) = (r : ℤ) ^ 2 * realQuadNorm d μ := by
      apply Int.cast_injective (α := 𝓞 (realQuadField d))
      rw [← realQuadConj_mul_self hd hd8, map_mul, map_natCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← realQuadConj_mul_self hd hd8 μ]; ring
    have hn := congrArg Int.natAbs hmul; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn; exact ⟨_, hn⟩
  refine ⟨htr ▸ add_pos hp1 hp2, hnat_le_tr, hcard, fun r hr ↦ ?_⟩
  have hrm := Finset.mem_filter.mp hr; have h1 := Nat.pos_of_mem_divisors hrm.1; have hsq := hdvd_sq r hrm.2
  exact ⟨h1, hsq, Nat.div_pos (Nat.le_of_dvd hnat_pos hsq) (pow_pos h1 2)⟩

private lemma norm_kernelBCChar_le_one {d : ℕ} [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (r : ℕ) : ‖kernelBCChar d 𝔫 ψ r‖ ≤ 1 := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  unfold kernelBCChar; rw [norm_mul, Complex.norm_intCast]
  have hleg : ∀ z : ℤ, |(legendreSym d z : ℝ)| ≤ 1 := fun z ↦ by
    rcases quadraticChar_isQuadratic (ZMod d) (z : ZMod d) with h | h | h <;> simp [legendreSym, h]
  have hchi : ‖ratDirichletChar 𝔫 ψ (r : ZMod (Ideal.absNorm 𝔫.1))‖ ≤ 1 := by
    by_cases hu : IsUnit (r : ZMod (Ideal.absNorm 𝔫.1))
    · have hpow : (ratDirichletChar 𝔫 ψ (r : ZMod (Ideal.absNorm 𝔫.1))) ^ Fintype.card (ZMod (Ideal.absNorm 𝔫.1))ˣ = 1 := by
        rw [← hu.unit_spec, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hpow, norm_one])).le
    · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
  exact (mul_le_mul (by exact_mod_cast hleg (r : ℤ)) hchi (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma norm_sum_kernelDivisors_le {d : ℕ} (k : ℕ) [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {ν : 𝓞 (realQuadField d)} (hν : NumberField.IsTotallyPositive (ν : realQuadField d))
    (p : ℕ) (hp : k - 1 ≤ 2 * p) {C : ℝ} (hC : 0 ≤ C) {a : ℕ → ℂ}
    (ha : ∀ r ∈ kernelDivisors d ν, ‖a r‖ ≤ C * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) ^ p) :
    ‖∑ r ∈ kernelDivisors d ν, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * a r‖ ≤
      C * (realQuadTrace d ν : ℝ) ^ (2 * (p + 1)) := by
  obtain ⟨_, hnat_le_tr, hcard, hr_props⟩ := kernelDivisors_props hd8 hν
  have hterm : ∀ r ∈ kernelDivisors d ν, ‖kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * a r‖ ≤
      C * ((realQuadNorm d ν).natAbs : ℝ) ^ p := fun r hr ↦ by
    obtain ⟨hr1, hsq, _⟩ := hr_props r hr; rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hr_le : (r : ℝ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) ^ p ≤ ((realQuadNorm d ν).natAbs : ℝ) ^ p := by
      calc (r : ℝ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) ^ p
          ≤ (r : ℝ) ^ (2 * p) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hr1) hp) (by positivity)
        _ = ((r ^ 2 * ((realQuadNorm d ν).natAbs / r ^ 2) : ℕ) : ℝ) ^ p := by rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
        _ = ((realQuadNorm d ν).natAbs : ℝ) ^ p := by rw [Nat.mul_div_cancel' hsq]
    calc ‖kernelBCChar d 𝔫 ψ r‖ * (r : ℝ) ^ (k - 1) * ‖a r‖
        ≤ 1 * (r : ℝ) ^ (k - 1) * (C * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) ^ p) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_kernelBCChar_le_one 𝔫 ψ r) (by positivity)) (ha r hr) (norm_nonneg _) (by positivity)
      _ = C * ((r : ℝ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) ^ p) := by ring
      _ ≤ C * ((realQuadNorm d ν).natAbs : ℝ) ^ p := mul_le_mul_of_nonneg_left hr_le hC
  have hpow_tr : ((realQuadNorm d ν).natAbs : ℝ) ^ (p + 1) ≤ (realQuadTrace d ν : ℝ) ^ (2 * (p + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hnat_le_tr (p + 1)
  calc ‖∑ r ∈ kernelDivisors d ν, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * a r‖
      ≤ ∑ r ∈ kernelDivisors d ν, ‖kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * a r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ kernelDivisors d ν, C * ((realQuadNorm d ν).natAbs : ℝ) ^ p := Finset.sum_le_sum hterm
    _ = ((kernelDivisors d ν).card : ℝ) * (C * ((realQuadNorm d ν).natAbs : ℝ) ^ p) := by simp
    _ ≤ ((realQuadNorm d ν).natAbs : ℝ) * (C * ((realQuadNorm d ν).natAbs : ℝ) ^ p) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = C * ((realQuadNorm d ν).natAbs : ℝ) ^ (p + 1) := by rw [pow_succ']; ring
    _ ≤ C * (realQuadTrace d ν : ℝ) ^ (2 * (p + 1)) := mul_le_mul_of_nonneg_left hpow_tr hC

private lemma norm_eF_le_of_isTotallyPositive {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] {ν : 𝓞 (realQuadField d)}
    (hν : NumberField.IsTotallyPositive (ν : realQuadField d)) {z : HilbertHalfSpace (realQuadField d)}
    {δ : ℝ} (hz : ∀ w : InfinitePlace (realQuadField d), δ ≤ (z w).im) :
    ‖eF (ν : realQuadField d) z‖ ≤ Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν : ℝ)) := by
  have hnn : ∀ w : InfinitePlace (realQuadField d), 0 ≤ realEmb w (ν : realQuadField d) := fun w ↦
    (NumberField.isTotallyPositive_iff.mp hν w (IsTotallyReal.isReal w)).le
  rw [eF, Complex.norm_exp, Real.exp_le_exp]
  have hre : (2 * Real.pi * Complex.I * ∑ w : InfinitePlace (realQuadField d), (realEmb w (ν : realQuadField d) : ℂ) * (z w : ℂ)).re =
      -2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) * (z w).im := by simp [Complex.mul_re, Complex.mul_im]
  have hsum : δ * (realQuadTrace d ν : ℝ) ≤ ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) * (z w).im := by
    rw [realQuadTrace_eq_sum_realEmb hd8 ν, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hz w) (hnn w)
  rw [hre]; nlinarith [Real.pi_pos]

private lemma norm_petersson_sl_smul_fdo_le {k : ℕ} (hk3 : 3 ≤ k)
    {f g : UpperHalfPlane → ℂ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) {γ : SL(2, ℤ)} {τ : UpperHalfPlane}
    (hτ : τ ∈ ModularGroup.fdo)
    (hf : ‖(((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) * f (γ • τ)‖ ≤ C * τ.im ^ (1 - (k : ℝ)))
    (hg : ‖g (γ • τ)‖ * (γ • τ).im ^ ((k : ℝ) / 2) ≤ M) :
    ‖UpperHalfPlane.petersson (k : ℤ) f g (γ • τ)‖ ≤ C * M * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2) := by
  set j : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hj0 : j ≠ 0 := by simpa [j, UpperHalfPlane.denom, algebraMap_int_eq] using UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hj_pos : 0 < ‖j‖ := norm_pos_iff.mpr hj0
  have him : (γ • τ).im = τ.im / ‖j‖ ^ 2 := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    change (γ • τ).im = _; rw [MulAction.compHom_smul_def, h1]; simp [j, UpperHalfPlane.denom, algebraMap_int_eq, Complex.normSq_eq_norm_sq]
  have hf_le : ‖f (γ • τ)‖ ≤ ‖j‖ ^ (k : ℝ) * C * τ.im ^ (1 - (k : ℝ)) := by
    have hmul : f (γ • τ) = j ^ (k : ℤ) * (j ^ (-(k : ℤ)) * f (γ • τ)) := by rw [← mul_assoc, ← zpow_add₀ hj0, add_neg_cancel, zpow_zero, one_mul]
    rw [hmul, norm_mul, norm_zpow, ← Real.rpow_intCast ‖j‖ (k : ℤ), Int.cast_natCast, mul_assoc]; exact mul_le_mul_of_nonneg_left hf (by positivity)
  have hg_im : ‖g (γ • τ)‖ * (γ • τ).im ^ (k : ℝ) ≤ M * (γ • τ).im ^ ((k : ℝ) / 2) := by
    rw [show (γ • τ).im ^ (k : ℝ) = (γ • τ).im ^ ((k : ℝ) / 2) * (γ • τ).im ^ ((k : ℝ) / 2) by
      rw [← Real.rpow_add (γ • τ).im_pos]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (γ • τ).im_pos.le _)
  have him_pow : ‖j‖ ^ (k : ℝ) * (γ • τ).im ^ ((k : ℝ) / 2) = τ.im ^ ((k : ℝ) / 2) := by
    rw [him, Real.div_rpow τ.im_pos.le (sq_nonneg ‖j‖), ← Real.rpow_natCast ‖j‖ 2, ← Real.rpow_mul hj_pos.le,
      show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hj_pos _).ne']
  have hτ_im_ge : Real.sqrt 3 / 2 ≤ τ.im := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (ModularGroup.fdo_subset_fd hτ)
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ τ.im ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num; linarith
    exact (abs_le_of_sq_le_sq' hsq τ.im_pos.le).2
  have hτ_pow : τ.im ^ (1 - (k : ℝ) / 2) ≤ (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hτ_im_ge (by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk3; linarith)
  rw [UpperHalfPlane.petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (γ • τ).im_pos.le, ← Real.rpow_intCast, Int.cast_natCast, mul_assoc]
  calc ‖f (γ • τ)‖ * (‖g (γ • τ)‖ * (γ • τ).im ^ (k : ℝ))
      ≤ (‖j‖ ^ (k : ℝ) * C * τ.im ^ (1 - (k : ℝ))) * (M * (γ • τ).im ^ ((k : ℝ) / 2)) := mul_le_mul hf_le hg_im (by positivity) (by positivity)
    _ = C * M * ((‖j‖ ^ (k : ℝ) * (γ • τ).im ^ ((k : ℝ) / 2)) * τ.im ^ (1 - (k : ℝ))) := by ring
    _ = C * M * (τ.im ^ ((k : ℝ) / 2) * τ.im ^ (1 - (k : ℝ))) := by rw [him_pow]
    _ = C * M * τ.im ^ (1 - (k : ℝ) / 2) := by rw [← Real.rpow_add τ.im_pos]; congr 2; ring
    _ ≤ C * M * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2) := mul_le_mul_of_nonneg_left hτ_pow (mul_nonneg hC hM)

/-- Integrability of the Petersson integrand defining `kernelLiftFun d k 𝔫 ψ g z`. -/
theorem integrableOn_petersson_kernelOmegaConj {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (z : HilbertHalfSpace (realQuadField d)) :
    IntegrableOn (UpperHalfPlane.petersson (k : ℤ) (kernelOmegaConj d k 𝔫 ψ z) (ratClassical g))
      (gamma0FundDom (Ideal.absNorm 𝔫.1)) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  let N := Ideal.absNorm 𝔫.1
  let f : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N → SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter :=
    Quotient.map' id fun _ _ hab ↦ QuotientGroup.leftRel_apply.mpr
      ((CongruenceSubgroup.Gamma0 N).le_withCenter (QuotientGroup.leftRel_apply.mp hab))
  have hfin : Finite (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter) :=
    Finite.of_surjective f fun q ↦ ⟨QuotientGroup.mk q.out, Quotient.out_eq q⟩
  rw [gamma0FundDom, integrableOn_finite_iUnion]; intro q; set γ : SL(2, ℤ) := (q.out : SL(2, ℤ))⁻¹
  rw [ModularGroup.sl_smul_set, ← Set.image_smul, (measurePreserving_smul (γ : GL (Fin 2) ℝ) volume).integrableOn_image
      (measurableEmbedding_const_smul (γ : GL (Fin 2) ℝ))]
  obtain ⟨δ, hδ, hz⟩ := exists_im_pos_le z
  obtain ⟨C, hC, hslash⟩ := exists_kernelOmegaConj_slash_bound hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hδ
  obtain ⟨M, hM, hbd⟩ := exists_bound_ratClassical hg
  have hvol : (volume : Measure UpperHalfPlane) ModularGroup.fdo < ⊤ :=
    (measure_mono ModularGroup.fdo_subset_fd).trans_lt ModularGroup.volume_fd_lt_top
  have hg_cont : Continuous (ratClassical g) :=
    continuous_ratClassical (ModularFormsChar_le (k : ℤ) 𝔫 ψ (CuspFormsChar_le_ModularFormsChar _ _ _ hg))
  have hsmul_cont : Continuous (fun τ : UpperHalfPlane ↦ γ • τ) := by
    simp only [MulAction.compHom_smul_def]; exact continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ)
  have hcoe_cont : Continuous (fun τ : UpperHalfPlane ↦ ((γ • τ : UpperHalfPlane) : ℂ)) := UpperHalfPlane.continuous_coe.comp hsmul_cont
  have hker_meas : AEStronglyMeasurable (fun τ : UpperHalfPlane ↦ kernelOmegaConj d k 𝔫 ψ z (γ • τ)) (volume.restrict ModularGroup.fdo) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n ↦ (Continuous.measurable (by fun_prop : Continuous fun τ : UpperHalfPlane ↦
        ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * starRingEnd ℂ (kernelOmegaM d k 𝔫 ψ (m + 1) z) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ)))).aestronglyMeasurable)
      (ae_of_all _ fun τ ↦ ((summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ z (γ • τ)).2.of_norm).hasSum.tendsto_sum_nat)
  have him_cont : Continuous (fun τ : UpperHalfPlane ↦ ((γ • τ).im : ℂ) ^ (k : ℤ)) :=
    (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp hsmul_cont)).zpow₀ (k : ℤ)
      fun τ ↦ Or.inl (Complex.ofReal_ne_zero.mpr (γ • τ).im_pos.ne')
  have hmeas : AEStronglyMeasurable (fun τ : UpperHalfPlane ↦ UpperHalfPlane.petersson (k : ℤ)
      (kernelOmegaConj d k 𝔫 ψ z) (ratClassical g) ((γ : GL (Fin 2) ℝ) • τ)) (volume.restrict ModularGroup.fdo) := by
    change AEStronglyMeasurable (fun τ ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z (γ • τ)) * ratClassical g (γ • τ) * ((γ • τ).im : ℂ) ^ (k : ℤ)) _
    exact ((continuous_star.comp_aestronglyMeasurable hker_meas).mul (hg_cont.comp hsmul_cont).aestronglyMeasurable).mul him_cont.aestronglyMeasurable
  refine IntegrableOn.of_bound hvol hmeas (C * M * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2)) ?_
  filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
  exact norm_petersson_sl_smul_fdo_le hk3 hC.le hM hτ (hslash z hz γ τ hτ) (hbd (γ • τ))

/-- Uniform Weierstrass M-test majorant on `{Im z_w ≥ δ}` for the lift `q`-series. -/
theorem summable_norm_kernelLift_qseries {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (P : PolarizationData ℚ)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } → ℝ,
      Summable M ∧
        ∀ (z : HilbertHalfSpace (realQuadField d)), (∀ w, δ ≤ (z w).im) →
          ∀ ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) },
            ‖(kernelLiftConst d k 𝔫 ψ *
                ∑ r ∈ kernelDivisors d ν.1,
                  kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
                    ratCoeff P (k : ℤ) g ((realQuadNorm d ν.1).natAbs / r ^ 2)) *
              eF (ν.1 : realQuadField d) z‖ ≤ M ν := by
  obtain ⟨C, hC, hcoeff⟩ := exists_norm_ratCoeff_le P hg; let A : ℝ := ‖kernelLiftConst d k 𝔫 ψ‖ * C
  refine ⟨fun ν ↦ A * (realQuadTrace d ν.1 : ℝ) ^ (2 * (k + 1)) *
      Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)), ?_, fun z hz ν ↦ ?_⟩
  · simpa only [mul_assoc] using (summable_totallyPositive_poly_exp hd8 (2 * (k + 1)) hδ).mul_left A
  · obtain ⟨htr_pos, _, _, hr_props⟩ := kernelDivisors_props hd8 ν.2
    have hsum := norm_sum_kernelDivisors_le k hd8 𝔫 ψ ν.2 k (by omega) hC.le fun r hr ↦ hcoeff _ (hr_props r hr).2.2
    rw [norm_mul, norm_mul]
    calc ‖kernelLiftConst d k 𝔫 ψ‖ * _ * ‖eF (ν.1 : realQuadField d) z‖
        ≤ ‖kernelLiftConst d k 𝔫 ψ‖ * (C * (realQuadTrace d ν.1 : ℝ) ^ (2 * (k + 1))) *
            Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)) (norm_eF_le_of_isTotallyPositive hd8 ν.2 hz)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hC.le (pow_nonneg htr_pos.le _)))
      _ = A * (realQuadTrace d ν.1 : ℝ) ^ (2 * (k + 1)) * Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)) := by
          dsimp only [A]; ring

private def liftTerm {d k : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (g : AdelicFn ℚ)
    (z : HilbertHalfSpace (realQuadField d)) (ν : 𝓞 (realQuadField d)) (τ : UpperHalfPlane) : ℂ :=
  (kernelFourierConst d k 𝔫 ψ * eF (ν : realQuadField d) z) *
    ∑ r ∈ kernelDivisors d ν, (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1)) *
      ((((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * UpperHalfPlane.petersson (k : ℤ)
        (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν).natAbs / r ^ 2)) (ratClassical g) τ)

private lemma hasSum_liftTerm {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (g : AdelicFn ℚ)
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) :
    HasSum (fun ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } ↦
        liftTerm (k := k) 𝔫 ψ g z ν.1 τ)
      (UpperHalfPlane.petersson (k : ℤ) (kernelOmegaConj d k 𝔫 ψ z) (ratClassical g) τ) := by
  have h := (hasSum_conj_kernelOmegaConj_poincare hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 z τ).mul_right
    (ratClassical g τ * ((τ.im : ℂ) ^ (k : ℤ)))
  have hlim_eq : starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ) * (ratClassical g τ * ((τ.im : ℂ) ^ (k : ℤ))) =
      UpperHalfPlane.petersson (k : ℤ) (kernelOmegaConj d k 𝔫 ψ z) (ratClassical g) τ := by
    simp [UpperHalfPlane.petersson, mul_assoc]
  rw [hlim_eq] at h; refine h.congr_fun fun ν ↦ ?_
  simp only [liftTerm, UpperHalfPlane.petersson, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma liftTerm_integral_eq {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P : PolarizationData ℚ) {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ)
    (z : HilbertHalfSpace (realQuadField d)) {ν : 𝓞 (realQuadField d)}
    (hν : NumberField.IsTotallyPositive (ν : realQuadField d))
    (hP_int : ∀ {n : ℕ}, 1 ≤ n → IntegrableOn (UpperHalfPlane.petersson (k : ℤ)
      (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) n) (ratClassical g))
      (gamma0FundDom (Ideal.absNorm 𝔫.1)) volume) :
    ∫ τ in gamma0FundDom (Ideal.absNorm 𝔫.1), liftTerm (k := k) 𝔫 ψ g z ν τ =
      (kernelLiftConst d k 𝔫 ψ * ∑ r ∈ kernelDivisors d ν, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
        ratCoeff P (k : ℤ) g ((realQuadNorm d ν).natAbs / r ^ 2)) * eF (ν : realQuadField d) z := by
  obtain ⟨_, _, _, hr_props⟩ := kernelDivisors_props hd8 hν
  have hint_r : ∀ r ∈ kernelDivisors d ν, IntegrableOn (fun τ ↦ (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1)) *
      ((((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * UpperHalfPlane.petersson (k : ℤ)
        (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν).natAbs / r ^ 2))
        (ratClassical g) τ)) (gamma0FundDom (Ideal.absNorm 𝔫.1)) volume :=
    fun r hr ↦ Integrable.const_mul (Integrable.const_mul (hP_int (hr_props r hr).2.2) _) _
  dsimp only [liftTerm]; rw [integral_const_mul, integral_finsetSum _ hint_r]; simp_rw [integral_const_mul]
  have hterm : ∀ r ∈ kernelDivisors d ν, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
      ((((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * ∫ τ in gamma0FundDom (Ideal.absNorm 𝔫.1),
        UpperHalfPlane.petersson (k : ℤ) (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
          ((realQuadNorm d ν).natAbs / r ^ 2)) (ratClassical g) τ) =
      ((Nat.factorial (k - 2) : ℂ) / ((4 * Real.pi : ℝ) : ℂ) ^ (k - 1)) *
        (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * ratCoeff P (k : ℤ) g ((realQuadNorm d ν).natAbs / r ^ 2)) :=
    fun r hr ↦ by
      let nr := (realQuadNorm d ν).natAbs / r ^ 2
      have hpet := peterssonGamma0_poincareSeries hk3 (hr_props r hr).2.2 𝔫 ψ P hg
      rw [peterssonGamma0, UpperHalfPlane.peterssonInner_def] at hpet
      have hnr_ne : (nr : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hr_props r hr).2.2; omega)
      have hpi_ne : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hpow_eq : ((4 * Real.pi * (nr : ℝ) : ℝ) : ℂ) ^ (k - 1) =
          ((4 * Real.pi : ℝ) : ℂ) ^ (k - 1) * (nr : ℂ) ^ (k - 1) := by push_cast; rw [mul_pow]
      dsimp only [nr] at hnr_ne hpow_eq; rw [hpet, hpow_eq]; field_simp [hnr_ne, hpi_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; dsimp only [kernelLiftConst]; ring

/-- Exact convergent `q`-expansion of `kernelLiftFun d k 𝔫 ψ g z` on `ℍ²`. -/
theorem hasSum_kernelLiftFun {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P : PolarizationData ℚ) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (z : HilbertHalfSpace (realQuadField d)) :
    HasSum
      (fun ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } ↦
        (kernelLiftConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν.1,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              ratCoeff P (k : ℤ) g ((realQuadNorm d ν.1).natAbs / r ^ 2)) *
          eF (ν.1 : realQuadField d) z)
      (kernelLiftFun d k 𝔫 ψ g z) := by
  let N := Ideal.absNorm 𝔫.1; have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)
  let D := gamma0FundDom N; let μ : Measure UpperHalfPlane := (volume : Measure UpperHalfPlane).restrict D
  obtain ⟨δ, hδ, hz⟩ := exists_im_pos_le z; obtain ⟨C_P, hC_P, hP_bd⟩ := exists_poincareSeries_slash_bound hk3 hN1
  obtain ⟨M_g, hM_g, hg_bd⟩ := exists_bound_ratClassical hg
  have hg_cont : Continuous (ratClassical g) :=
    continuous_ratClassical (ModularFormsChar_le (k : ℤ) 𝔫 ψ (CuspFormsChar_le_ModularFormsChar _ _ _ hg))
  have hP_int : ∀ {n : ℕ}, 1 ≤ n → IntegrableOn (UpperHalfPlane.petersson (k : ℤ)
      (poincareSeries k N (⇑(ratDirichletChar 𝔫 ψ)) n) (ratClassical g)) D volume := fun hn ↦
    integrableOn_petersson_poincare_gamma0FundDom hk3 hN1 _ hn hg_cont ⟨M_g, hM_g, hg_bd⟩
  have hF_meas : ∀ ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) },
      AEStronglyMeasurable (liftTerm (k := k) 𝔫 ψ g z ν.1) μ := fun ν ↦ by
    unfold liftTerm
    exact (Integrable.const_mul (integrable_finsetSum _ fun r hr ↦ Integrable.const_mul
      (Integrable.const_mul (hP_int ((kernelDivisors_props hd8 ν.2).2.2.2 r hr).2.2) _) _) _).1
  have hD_meas : MeasurableSet D := (isOpen_iUnion fun q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter ↦
      ModularGroup.isOpen_smul_fdo ((q.out : SL(2, ℤ)))⁻¹).measurableSet
  let C_unif : ℝ := C_P * M_g * (Real.sqrt 3 / 2) ^ (1 - (k : ℝ) / 2)
  let c : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } → ℝ := fun ν ↦
    (‖kernelFourierConst d k 𝔫 ψ‖ * C_unif) * (realQuadTrace d ν.1 : ℝ) ^ (2 * k) * Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ))
  have hbound_sum : Summable c := by
    simpa only [c, mul_assoc] using ((summable_totallyPositive_poly_exp hd8 (2 * k) hδ).mul_left C_unif).mul_left _
  have hF_bd : ∀ ν, ∀ᵐ τ ∂μ, ‖liftTerm (k := k) 𝔫 ψ g z ν.1 τ‖ ≤ c ν := fun ν ↦ by
    filter_upwards [ae_restrict_mem hD_meas] with τ hτ
    rcases Set.mem_iUnion.mp hτ with ⟨q, τ₀, hτ₀, rfl⟩
    obtain ⟨_, _, _, hr_props⟩ := kernelDivisors_props hd8 ν.2
    have hsum := norm_sum_kernelDivisors_le k hd8 𝔫 ψ ν.2 (k - 1) (by omega) (by positivity) (C := C_unif)
      (a := fun r ↦ (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * UpperHalfPlane.petersson (k : ℤ)
        (poincareSeries k N (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν.1).natAbs / r ^ 2)) (ratClassical g) (((q.out : SL(2, ℤ)))⁻¹ • τ₀))
      fun r hr ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_petersson_sl_smul_fdo_le hk3 hC_P.le hM_g hτ₀
          (hP_bd (ratDirichletChar 𝔫 ψ) _ (hr_props r hr).2.2 ((q.out : SL(2, ℤ)))⁻¹ τ₀ hτ₀) (hg_bd _)) (by positivity)
    rw [show 2 * (k - 1 + 1) = 2 * k by omega] at hsum; dsimp only [liftTerm]; rw [norm_mul, norm_mul]
    calc ‖kernelFourierConst d k 𝔫 ψ‖ * ‖eF (ν.1 : realQuadField d) z‖ * _
        ≤ ‖kernelFourierConst d k 𝔫 ψ‖ * Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)) *
            (C_unif * (realQuadTrace d ν.1 : ℝ) ^ (2 * k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_eF_le_of_isTotallyPositive hd8 ν.2 hz) (norm_nonneg _))
            hsum (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      _ = c ν := by dsimp only [c]; ring
  have hbound_int : Integrable (fun _ : UpperHalfPlane ↦ ∑' ν, c ν) μ := by
    have : IsFiniteMeasure μ := ⟨by simpa [μ, D, Set.univ_inter] using volume_gamma0FundDom_lt_top hN1⟩
    exact integrable_const (∑' ν, c ν)
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := μ) (fun ν _ ↦ c ν) hF_meas hF_bd
    (ae_of_all _ fun _ ↦ hbound_sum) hbound_int (ae_of_all _ fun τ ↦ hasSum_liftTerm hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 g z τ)
  rw [kernelLiftFun, peterssonGamma0, UpperHalfPlane.peterssonInner_def]
  exact hdom.congr_fun fun ν ↦ (liftTerm_integral_eq hd8 hk3 𝔫 ψ P hg z ν.2 hP_int).symm

end Lib.HilbertGalois.Rational
