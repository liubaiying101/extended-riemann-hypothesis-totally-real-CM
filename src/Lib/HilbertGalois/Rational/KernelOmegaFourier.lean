module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
public import Lib.HilbertGalois.Rational.KernelFourierDefs
public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertGalois.Rational.BesselIntegralProps
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelKloostermanDvd
import Lib.HilbertGalois.Rational.KernelOmegaMAutomorphy
import Lib.HilbertGalois.Rational.KernelOmegaMHolomorphic
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.KernelTorusUnfold
import Lib.HilbertGalois.Rational.KernelZeroFourier
import Lib.HilbertGalois.Rational.PoincareFourier
import Lib.HilbertGalois.Rational.PoincareProps
import Lib.HilbertGalois.Rational.ResidueIntegral
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Exact Poincaré-series Fourier expansion of `ω_m(z)`, `Ω(z; τ)`, and `conj(Ω^c(z; τ))`

* `fourierCoeff_kernelOmegaM`: combines `KernelZeroFourier` + `KernelTorusUnfold` +
  `KernelKloostermanDvd` + `ResidueIntegral` + `BesselIntegralProps` to identify
  `m^{k - 1} · fourierCoeff (ω_m) ν` with `C₀ · ∑_{r ∣ ν} ε(r) r^{k - 1} n_r^{k - 1} c_{n_r, m}(ψ̄)`.
* `fourierCoeff_kernelOmega`: sums over `m ≥ 1` via `PoincareFourier` to identify
  `fourierCoeff (Ω(·; τ)) ν` with `C₀ · ∑_{r ∣ ν} ε(r) r^{k - 1} n_r^{k - 1} P_{n_r, N, ψ̄}(τ)`.
* `fourierCoeff_kernelOmega_zero`: vanishing of the `ν = 0` Fourier coefficient of `Ω(·; τ)`.
* `fourierCoeff_kernelOmegaConj_conj`: exact conjugate-Poincaré expansion of
  `z ↦ conj(Ω^c(z; τ))` matching `P_{n_r, N, ψ}(τ)` for the Petersson pairing.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma isTotallyPositive_iff_pos_neg {d : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)] (ν : realQuadField d) :
    NumberField.IsTotallyPositive ν ↔ 0 < realEmb (realQuadPosPlace d) ν ∧ 0 < realEmb (realQuadNegPlace d) ν := by
  rw [NumberField.isTotallyPositive_iff]
  refine ⟨fun h ↦ ⟨h _ (IsTotallyReal.isReal _), h _ (IsTotallyReal.isReal _)⟩, fun ⟨hp, hn⟩ w _ ↦ ?_⟩
  have hw : w ∈ ({realQuadPosPlace d, realQuadNegPlace d} : Finset (InfinitePlace (realQuadField d))) := (realQuad_places_univ (Fact.out : d.Prime)).2 ▸ Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption

private lemma realQuadNorm_coe_eq_mul_embs {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)] (ν : 𝓞 (realQuadField d)) :
    (realQuadNorm d ν : ℝ) = realEmb (realQuadPosPlace d) (ν : realQuadField d) * realEmb (realQuadNegPlace d) (ν : realQuadField d) := by
  have hmul : (ν : realQuadField d) * quadGalAut d (ν : realQuadField d) = (realQuadNorm d ν : realQuadField d) := by
    simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (realQuadConj_mul_self (Fact.out : d.Prime) hd8 ν)
  rw [realEmb_negPlace_eq_posPlace_conj Fact.out, ← map_mul, hmul]; simp

private lemma kernelDivisors_props {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) [NumberField.IsTotallyReal (realQuadField d)]
    {ν : 𝓞 (realQuadField d)} (hν : NumberField.IsTotallyPositive (ν : realQuadField d)) :
    0 < realQuadNorm d ν ∧ (∀ r ∈ kernelDivisors d ν, 1 ≤ r ∧ r ^ 2 ∣ (realQuadNorm d ν).natAbs ∧ 1 ≤ (realQuadNorm d ν).natAbs / r ^ 2) ∧
    (∀ a₁ r : ℕ, 1 ≤ a₁ → r ∈ Nat.divisors a₁ → ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν → r ∈ kernelDivisors d ν) := by
  have hpos := (isTotallyPositive_iff_pos_neg _).mp hν
  have hnorm_pos : 0 < realQuadNorm d ν := Int.cast_pos.mp (by rw [realQuadNorm_coe_eq_mul_embs hd8]; exact mul_pos hpos.1 hpos.2)
  have hnat_ne : (realQuadNorm d ν).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnorm_pos.ne'
  have hdvd_sq : ∀ r : ℕ, ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν → r ^ 2 ∣ (realQuadNorm d ν).natAbs := by
    rintro r ⟨μ, rfl⟩
    have hmul : realQuadNorm d (((r : ℕ) : 𝓞 (realQuadField d)) * μ) = (r : ℤ) ^ 2 * realQuadNorm d μ := by
      apply Int.cast_injective (α := 𝓞 (realQuadField d)); rw [← realQuadConj_mul_self Fact.out hd8, map_mul, map_natCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← realQuadConj_mul_self Fact.out hd8 μ]; ring
    have hn := congrArg Int.natAbs hmul; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn; exact ⟨(realQuadNorm d μ).natAbs, hn⟩
  refine ⟨hnorm_pos, fun r hr ↦ ?_, fun _ r _ _ hdv ↦ ?_⟩
  · have hrm := Finset.mem_filter.mp hr; have h1 := Nat.pos_of_mem_divisors hrm.1; have hsq := hdvd_sq r hrm.2; exact ⟨h1, hsq, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnat_ne) hsq) (pow_pos h1 2)⟩
  · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self r two_ne_zero) (hdvd_sq r hdv), hnat_ne⟩, hdv⟩

private lemma realLinComb_mem_kernelBox {d : ℕ} [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) : ∃ R : ℝ, ∀ t ∈ unitCube I, (fun w ↦ (realLinComb I t w : ℂ)) ∈ kernelBox d R 1 := by
  let e := basisOfFractionalIdeal (realQuadField d) I; let R : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨R, fun t ht w ↦ ⟨?_, by simp [realLinComb, UpperHalfPlane.coe_vadd], by simp [realLinComb, UpperHalfPlane.coe_vadd]; exact le_max_left _ _⟩⟩
  simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
  calc |∑ j, t j * realEmb w (e j)| ≤ ∑ j, |t j * realEmb w (e j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |t j| * |realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, 1 * |realEmb w (e j)| := by gcongr with j _; rw [abs_of_nonneg (ht j (Set.mem_univ j)).1]; exact (ht j (Set.mem_univ j)).2
    _ = ∑ j, |realEmb w (e j)| := by simp
    _ ≤ R := (Finset.le_sup' (fun w ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans (le_max_right _ _)

private lemma continuous_realLinComb_apply {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (I : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ) (w : InfinitePlace (realQuadField d)) :
    Continuous (fun t ↦ (realLinComb I t w : ℂ)) := by simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]; fun_prop

private lemma integrableOn_subtype_kernelTerm {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) {m : ℕ} (hm : 1 ≤ m) (p : kernelFiber d 𝔫 ψ m → Prop) (ν : 𝓞 (realQuadField d)) :
    IntegrableOn (fun t ↦ (∑' X : { X : kernelFiber d 𝔫 ψ m // p X }, kernelTerm d k 𝔫 ψ X.1.1 (realLinComb (periodIdeal P' 1) t)) *
        (eF (ν : realQuadField d) (realLinComb (periodIdeal P' 1) t))⁻¹) (unitCube (periodIdeal P' 1)) := by
  set I := periodIdeal P' 1; obtain ⟨R, hR⟩ := realLinComb_mem_kernelBox I
  obtain ⟨u, hu_sum, _, _, hu_bd⟩ := (exists_box_majorant_kernelTermOnC (d := d) (k := k) hd8 hk3 𝔫 ψ (R := R) zero_lt_one).choose_spec.2 hm
  have hmul := kernelModulus_mul_cofactor 𝔫 ψ; have hc1 := continuous_realLinComb_apply I (realQuadPosPlace d); have hc2 := continuous_realLinComb_apply I (realQuadNegPlace d)
  have hcont_term : ∀ X : { X : kernelFiber d 𝔫 ψ m // p X }, Continuous (fun t ↦ kernelTerm d k 𝔫 ψ X.1.1 (realLinComb I t)) := fun X ↦ by
    have hpos : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1.1 := by rw [X.1.2]; exact mul_pos (Int.natCast_pos.mpr (Fact.out : d.Prime).pos) (Int.natCast_pos.mpr hm)
    have hpoly : Continuous (fun t ↦ kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1.1 (realLinComb I t)) := by
      dsimp only [kernelPoly, kernelPolyMatrix]; exact (((continuous_const.mul hc1).mul hc2).add (continuous_const.mul hc1)).add (continuous_const.mul hc2) |>.add continuous_const
    exact continuous_const.mul (hpoly.zpow₀ _ fun t ↦ Or.inl (kernelPoly_ne_zero Fact.out hd8 hmul.1 hmul.2.1 hpos (realLinComb I t)))
  have heF_cont : Continuous (fun t ↦ (eF (ν : realQuadField d) (realLinComb I t))⁻¹) := by refine Continuous.inv₀ ?_ fun _ ↦ Complex.exp_ne_zero _; have hcoe := continuous_realLinComb_apply I; unfold eF; fun_prop
  exact ((continuousOn_tsum (fun X ↦ (hcont_term X).continuousOn) (hu_sum.comp_injective Subtype.coe_injective)
    fun X t ht ↦ hu_bd X.1 _ (hR t ht)).mul heF_cont.continuousOn).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma norm_exp_two_pi_I_succ (m : ℕ) (τ : UpperHalfPlane) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖ = Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) := by
  rw [Complex.norm_exp]; congr 1; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]; push_cast; ring

private lemma summable_poincare_qseries {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) (τ : UpperHalfPlane) :
    Summable fun m : ℕ ↦ ‖poincareFourierCoeff k N (⇑χ) n (m + 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))‖ := by
  obtain ⟨C, _, hC⟩ := norm_poincareFourierCoeff_le hk3 hN χ hn; let r : ℝ := Real.exp (-2 * Real.pi * (τ : ℂ).im); have hτ : 0 < (τ : ℂ).im := τ.im_pos; have hr_pos : 0 < r := Real.exp_pos _
  have hmaj : Summable (fun m : ℕ ↦ C * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * r ^ (m + 1))) :=
    (((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (k - 1)
      (by rw [Real.norm_of_nonneg hr_pos.le]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])))).mul_left C).congr fun m ↦ by push_cast; ring
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_succ, show -2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im = ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * (τ : ℂ).im) by ring, Real.exp_natCast_mul, ← mul_assoc]
  exact mul_le_mul (hC (m + 1) (Nat.succ_pos m)) le_rfl (pow_nonneg hr_pos.le _) (by positivity)

private lemma fourierCoeff_kernelOmega_integrand_tsum {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) (ν : 𝓞 (realQuadField d)) (τ : UpperHalfPlane) (c : ℕ → ℂ)
    (hc : ∀ m : ℕ, ‖c m‖ = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)) :
    fourierCoeff (periodIdeal P' 1) (fun z ↦ ∑' m : ℕ, c m * kernelOmegaM d k 𝔫 ψ (m + 1) z) (ν : realQuadField d) =
      ∑' m : ℕ, c m * fourierCoeff (periodIdeal P' 1) (kernelOmegaM d k 𝔫 ψ (m + 1)) (ν : realQuadField d) := by
  have hν_mem := mem_dual_periodIdeal_one hd8 P' ht1 ν; rw [fourierCoeff_of_mem_dual _ hν_mem]
  set I := periodIdeal P' 1; obtain ⟨R, hR⟩ := realLinComb_mem_kernelBox I
  obtain ⟨C₀, _, hbox⟩ := (summable_kernelTerm_and_box_bound (k := k) hd8 hk3 𝔫 ψ).2 (R := R) zero_lt_one
  let Mν : ℝ := Real.exp (2 * Real.pi * ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) * 1)
  have hinv : ∀ t, ‖(eF (ν : realQuadField d) (realLinComb I t))⁻¹‖ = Mν := fun t ↦ by rw [norm_inv, ← realLinCombAt_one I t, norm_eF_realLinCombAt, ← Real.exp_neg]; congr 1; ring
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (fun t ↦ (c m * kernelOmegaM d k 𝔫 ψ (m + 1) (realLinComb I t)) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹) (volume.restrict (unitCube I)) := fun m ↦ by
    have hct : Continuous (fun t ↦ (c m * kernelOmegaM d k 𝔫 ψ (m + 1) (realLinComb I t)) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹) := by
      refine (continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_kernelOmegaM hd8 hk3 𝔫 ψ (Nat.succ_pos m)))).mul (Continuous.inv₀ ?_ fun _ ↦ Complex.exp_ne_zero _)
      have hcoe := continuous_realLinComb_apply I; unfold eF; fun_prop
    exact hct.aestronglyMeasurable
  let r : ℝ := Real.exp (-2 * Real.pi * (τ : ℂ).im); have hτ : 0 < (τ : ℂ).im := τ.im_pos; have hr_pos : 0 < r := Real.exp_pos _
  let u : ℕ → ℝ := fun m ↦ (Mν * C₀) * (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1))
  have hu_sum : Summable u := ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one k
    (by rw [Real.norm_of_nonneg hr_pos.le]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])))).mul_left (Mν * C₀)
  have hbound : ∀ m : ℕ, ∀ t ∈ unitCube I, ‖(c m * kernelOmegaM d k 𝔫 ψ (m + 1) (realLinComb I t)) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹‖ ≤ u m := fun m t ht ↦ by
    rw [norm_mul, norm_mul, hinv, hc m]
    have hq : ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hexp : Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) = r ^ (m + 1) := by dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
    have hpow : ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)])
    calc _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * r ^ (m + 1) * (C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * Mν := by rw [hexp]; gcongr; exact hbox (Nat.succ_pos m) _ (hR t ht)
      _ = (Mν * C₀) * ((((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * r ^ (m + 1)) := by ring
      _ ≤ u m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hr_pos.le _)) (by positivity)
  have hlint : ∑' m : ℕ, ∫⁻ t in unitCube I, ‖(c m * kernelOmegaM d k 𝔫 ψ (m + 1) (realLinComb I t)) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hu_sum]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun m ↦ (setLIntegral_mono_ae' (g := fun _ ↦ ENNReal.ofReal (u m)) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        (ae_of_all _ fun t ht ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound m t ht))).trans_eq
        (by rw [setLIntegral_const, show (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) = unitCube I from rfl, volume_unitCube, mul_one]))
  have hswap : ∀ t, (∑' m : ℕ, c m * kernelOmegaM d k 𝔫 ψ (m + 1) (realLinComb I t)) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ =
      ∑' m : ℕ, (c m * kernelOmegaM d k 𝔫 ψ (m + 1) (realLinComb I t)) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ := fun t ↦
    (((summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ (realLinComb I t) τ).1.congr fun m ↦ by rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, hc m, norm_exp_two_pi_I_succ]; ring).of_norm.tsum_mul_right _).symm
  simp_rw [hswap]; rw [MeasureTheory.integral_tsum hmeas hlint]; refine tsum_congr fun m ↦ ?_; rw [fourierCoeff_of_mem_dual _ hν_mem]; simp_rw [mul_assoc]; exact integral_const_mul _ _

private lemma tsum_dvd_succ (r : ℕ) (hr1 : 1 ≤ r) (g : ℕ → ℂ) (hg : Summable g) :
    Summable (fun a : ℕ ↦ if r ∣ a + 1 then g ((a + 1) / r - 1) else 0) ∧ (∑' a : ℕ, if r ∣ a + 1 then g ((a + 1) / r - 1) else 0) = ∑' b : ℕ, g b := by
  let h : ℕ → ℂ := fun a ↦ if r ∣ a + 1 then g ((a + 1) / r - 1) else 0; let ι : ℕ → ℕ := fun b ↦ r * (b + 1) - 1
  have hinj : Function.Injective ι := fun b₁ b₂ hb ↦ Nat.succ_injective (mul_left_cancel₀ (by omega)
    ((Nat.sub_add_cancel (Nat.mul_pos hr1 (Nat.succ_pos b₁))).symm.trans ((congrArg (· + 1) hb).trans (Nat.sub_add_cancel (Nat.mul_pos hr1 (Nat.succ_pos b₂))))))
  have himg : Function.support h ⊆ Set.range ι := fun a ha ↦ by
    by_contra hnot; apply ha; dsimp only [h]; split_ifs with hdvd
    · obtain ⟨_ | b, hb⟩ := hdvd; · simp at hb
      · exact False.elim (hnot ⟨b, by dsimp [ι]; rw [← hb]; omega⟩)
    · rfl
  have hcomp : (fun b ↦ h (ι b)) = g := by ext b; have h1 := Nat.mul_pos hr1 (Nat.succ_pos b); dsimp only [h]; split_ifs with hdvd <;> [rw [show (ι b + 1) / r - 1 = b by dsimp [ι]; rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left _ hr1]; omega]; exact False.elim (hdvd ⟨b + 1, by dsimp [ι]; rw [Nat.sub_add_cancel h1]⟩)]
  exact ⟨(hinj.summable_iff (fun a ha ↦ by_contra fun hne ↦ ha (himg hne))).mp (by rwa [show h ∘ ι = g from hcomp]), by rw [← hinj.tsum_eq himg, hcomp]⟩

private lemma kernelOmegaMPos_term_eq {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) {ν : 𝓞 (realQuadField d)}
    (hν : NumberField.IsTotallyPositive (ν : realQuadField d)) (a : ℕ) :
    2 * ((m : ℂ) ^ (k - 1)) * ((Real.sqrt d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (a + 1) ν *
      kernelArchIntegral k ((Ideal.absNorm 𝔫.1 * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ) ((m : ℝ) / ((Ideal.absNorm 𝔫.1 * (a + 1) : ℕ) : ℝ) ^ 2)
        (realEmb (realQuadPosPlace d) (ν : realQuadField d)) (realEmb (realQuadNegPlace d) (ν : realQuadField d))) =
      ∑ r ∈ kernelDivisors d ν, if r ∣ a + 1 then kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * (((Ideal.absNorm 𝔫.1 * ((a + 1) / r) : ℕ) : ℂ) ^ (-(k : ℤ)) *
            kloostermanSum (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℤ) (Ideal.absNorm 𝔫.1 * ((a + 1) / r)) *
            besselIntegral k (m : ℝ) ((((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) / ((Ideal.absNorm 𝔫.1 * ((a + 1) / r) : ℕ) : ℝ) ^ 2)) else 0 := by
  set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set χ := ratDirichletChar 𝔫 ψ
  set ν₁ := realEmb (realQuadPosPlace d) (ν : realQuadField d); set ν₂ := realEmb (realQuadNegPlace d) (ν : realQuadField d)
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); have hf'0 : f' ≠ 0 := (kernelModulus_mul_cofactor 𝔫 ψ).2.1
  have hd_pos : 0 < d := (Fact.out : d.Prime).pos; have hν12 := (isTotallyPositive_iff_pos_neg _).mp hν
  obtain ⟨hnorm_pos, hr_props, hr_mem⟩ := kernelDivisors_props hd8 hν; set a₁ := a + 1; have ha₁ : 1 ≤ a₁ := Nat.succ_pos a; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hA : (0 : ℝ) < (N * f' * d * a₁ : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN1 (Nat.pos_of_ne_zero hf'0)) hd_pos) ha₁
  rw [kernelArchIntegral_eq_bessel hk3 hA (by positivity) ν₁ ν₂, ite_eq_left_of_eq_true _ _ (eq_true hν12.2)]
  have hscale := besselIntegral_scale hk3 ν₁ (β := ν₂ * ((m : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2)) (mul_nonneg hν12.2.le (by positivity)) (div_pos hm_pos hν12.1)
  rw [div_mul_cancel₀ _ hν12.1.ne', show ν₂ * ((m : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2) / ((m : ℝ) / ν₁) = (realQuadNorm d ν : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2 by
    rw [realQuadNorm_coe_eq_mul_embs hd8]; dsimp only [ν₁, ν₂]; field_simp [hν12.1.ne', hm_pos.ne']] at hscale
  rw [hscale, kernelKloosterman_eq hd8 𝔫 hdN ψ m ha₁ ν]
  have hnorm_pow : ((m : ℂ) ^ (k - 1)) * ((ν₂ : ℂ) ^ (k - 1) * (((m : ℝ) / ν₁ : ℝ) : ℂ) ^ (1 - (k : ℤ))) = (realQuadNorm d ν : ℂ) ^ (k - 1) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
    rw [show (m : ℂ) ^ (k - 1) * ((ν₂ : ℂ) ^ (k - 1) * ((ν₁ : ℂ) ^ (k - 1) * ((m : ℂ) ^ (k - 1))⁻¹)) = ((m : ℂ) ^ (k - 1) * ((m : ℂ) ^ (k - 1))⁻¹) * ((ν₁ : ℂ) * (ν₂ : ℂ)) ^ (k - 1) by rw [mul_pow]; ring,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))), one_mul]; congr 1; exact_mod_cast (realQuadNorm_coe_eq_mul_embs hd8 ν).symm
  calc _ = (2 * ((Real.sqrt d : ℂ) * (kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ))) * ((((f' * d : ℕ) : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)))) *
          ((m : ℂ) ^ (k - 1) * ((ν₂ : ℂ) ^ (k - 1) * (((m : ℝ) / ν₁ : ℝ) : ℂ) ^ (1 - (k : ℤ)))) * (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) *
          besselIntegral k (m : ℝ) ((realQuadNorm d ν : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2) * ∑ r ∈ (Nat.divisors a₁).filter (fun r ↦ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν), (r : ℂ) * kernelBCChar d 𝔫 ψ r *
            kloostermanSum N (⇑χ⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (a₁ / r)) := by
        rw [show ((((N * f' * d * a₁ : ℕ) : ℝ) : ℂ) ^ (-(k : ℤ))) = (((f' * d : ℕ) : ℂ) ^ (-(k : ℤ))) * (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) by
          rw [Complex.ofReal_natCast, show N * f' * d * a₁ = (f' * d) * (N * a₁) by ring, Nat.cast_mul, mul_zpow]]; ring
    _ = ∑ r ∈ (kernelDivisors d ν).filter (fun r ↦ r ∣ a₁), kernelFourierConst d k 𝔫 ψ * ((r : ℂ) * kernelBCChar d 𝔫 ψ r * (realQuadNorm d ν : ℂ) ^ (k - 1) *
          (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (a₁ / r)) * besselIntegral k (m : ℝ) ((realQuadNorm d ν : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2)) := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd_pos))),
          show 2 * kernelGaussSum d 𝔫 ψ 1 * ((((f' * d : ℕ) : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ))) = kernelFourierConst d k 𝔫 ψ by dsimp only [kernelFourierConst]; ring,
          hnorm_pow, Finset.mul_sum]
        refine Finset.sum_congr (by ext r; simp only [Finset.mem_filter, Nat.mem_divisors]; exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨hr_mem a₁ r ha₁ (Nat.mem_divisors.mpr ⟨h1, Nat.succ_ne_zero a⟩) h2, h1⟩, fun ⟨hrk, hdvd⟩ ↦ ⟨⟨hdvd, Nat.succ_ne_zero a⟩, (Finset.mem_filter.mp hrk).2⟩⟩) fun r _ ↦ by ring
    _ = _ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r hr ↦ ?_; split_ifs with hdvd
        · obtain ⟨hr1, hsq, _⟩ := hr_props r hr; set nr := (realQuadNorm d ν).natAbs / r ^ 2
          have hna : N * a₁ = r * (N * (a₁ / r)) := by rw [← mul_left_comm, Nat.mul_div_cancel' hdvd]
          have hnorm_z : realQuadNorm d ν = ((r ^ 2 * nr : ℕ) : ℤ) := by rw [Nat.mul_div_cancel' hsq, Int.natAbs_of_nonneg hnorm_pos.le]
          have hr_pow : (r : ℂ) * (r : ℂ) ^ (2 * (k - 1)) * (r : ℂ) ^ (-(k : ℤ)) = (r : ℂ) ^ (k - 1) := by
            have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            nth_rw 1 [← zpow_one (r : ℂ)]; rw [← zpow_natCast (r : ℂ) (2 * (k - 1)), ← zpow_add₀ hr0, ← zpow_add₀ hr0, ← zpow_natCast (r : ℂ) (k - 1)]; congr 1; omega
          rw [show realQuadNorm d ν / (r : ℤ) ^ 2 = (nr : ℤ) by rw [hnorm_z]; push_cast; exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))),
            show (realQuadNorm d ν : ℂ) ^ (k - 1) = (r : ℂ) ^ (2 * (k - 1)) * (nr : ℂ) ^ (k - 1) by rw [hnorm_z]; push_cast; rw [mul_pow, ← pow_mul, mul_comm 2 (k - 1)],
            show (((N * a₁ : ℕ) : ℂ) ^ (-(k : ℤ))) = (r : ℂ) ^ (-(k : ℤ)) * (((N * (a₁ / r) : ℕ) : ℂ) ^ (-(k : ℤ))) by rw [hna, Nat.cast_mul, mul_zpow],
            show (realQuadNorm d ν : ℝ) / ((N * a₁ : ℕ) : ℝ) ^ 2 = (nr : ℝ) / ((N * (a₁ / r) : ℕ) : ℝ) ^ 2 by rw [hnorm_z, hna]; push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (r : ℝ) ≠ 0)]]
          rw [show kernelFourierConst d k 𝔫 ψ * ((r : ℂ) * kernelBCChar d 𝔫 ψ r * ((r : ℂ) ^ (2 * (k - 1)) * (nr : ℂ) ^ (k - 1)) * ((r : ℂ) ^ (-(k : ℤ)) * (((N * (a₁ / r) : ℕ) : ℂ) ^ (-(k : ℤ)))) *
            kloostermanSum N (⇑χ⁻¹) (m : ℤ) (nr : ℤ) (N * (a₁ / r)) * besselIntegral k (m : ℝ) ((nr : ℝ) / ((N * (a₁ / r) : ℕ) : ℝ) ^ 2)) = kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r *
            ((r : ℂ) * (r : ℂ) ^ (2 * (k - 1)) * (r : ℂ) ^ (-(k : ℤ))) * (nr : ℂ) ^ (k - 1) * (((N * (a₁ / r) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (nr : ℤ) (N * (a₁ / r)) *
            besselIntegral k (m : ℝ) ((nr : ℝ) / ((N * (a₁ / r) : ℕ) : ℝ) ^ 2)) by ring, hr_pow]
        · rfl

/-- Exact `ν`-th Fourier coefficient of `m^{k - 1} · ω_m(z)` in terms of `poincareFourierCoeff`. -/
theorem fourierCoeff_kernelOmegaM {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {m : ℕ} (hm : 1 ≤ m) (ν : 𝓞 (realQuadField d)) :
    ((m : ℂ) ^ (k - 1)) *
        fourierCoeff (periodIdeal P' 1) (kernelOmegaM d k 𝔫 ψ m) (ν : realQuadField d) =
      if NumberField.IsTotallyPositive (ν : realQuadField d) then
        kernelFourierConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
              poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹)
                ((realQuadNorm d ν).natAbs / r ^ 2) m
      else 0 := by
  set I := periodIdeal P' 1; have hν_mem := mem_dual_periodIdeal_one hd8 P' ht1 ν; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsplit : fourierCoeff I (kernelOmegaM d k 𝔫 ψ m) (ν : realQuadField d) =
      fourierCoeff I (kernelOmegaMZero d k 𝔫 ψ m) (ν : realQuadField d) + 2 * fourierCoeff I (kernelOmegaMPos d k 𝔫 ψ m) (ν : realQuadField d) := by
    rw [fourierCoeff_of_mem_dual _ hν_mem, fourierCoeff_of_mem_dual _ hν_mem, fourierCoeff_of_mem_dual _ hν_mem,
      show (fun t ↦ kernelOmegaM d k 𝔫 ψ m (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹) =
        fun t ↦ kernelOmegaMZero d k 𝔫 ψ m (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹ + (2 : ℂ) * (kernelOmegaMPos d k 𝔫 ψ m (realLinComb I t) * (eF (ν : realQuadField d) (realLinComb I t))⁻¹) by
        ext t; rw [kernelOmegaM_eq_zero_add_two_pos hd8 hk hk3 𝔫 ψ hodd hm]; ring]
    exact (integral_add (integrableOn_subtype_kernelTerm hd8 hk3 𝔫 ψ P' hm (fun X ↦ X.1.a = 0) ν)
      ((integrableOn_subtype_kernelTerm hd8 hk3 𝔫 ψ P' hm (fun X ↦ 0 < X.1.a) ν).const_mul 2)).trans (by rw [integral_const_mul]; rfl)
  rw [hsplit]; by_cases hν : NumberField.IsTotallyPositive (ν : realQuadField d)
  · simp only [hν, ↓reduceIte]; have hzero := fourierCoeff_kernelOmegaMZero hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hm ν; simp only [hν, ↓reduceIte] at hzero
    set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); obtain ⟨_, hr_props, _⟩ := kernelDivisors_props hd8 hν
    let g : ℕ → ℕ → ℂ := fun r b ↦ kernelFourierConst d k 𝔫 ψ * kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
      (((N * (b + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℤ) (N * (b + 1)) *
        besselIntegral k (m : ℝ) ((((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℝ) / ((N * (b + 1) : ℕ) : ℝ) ^ 2))
    let h : ℕ → ℕ → ℂ := fun r a ↦ if r ∣ a + 1 then g r ((a + 1) / r - 1) else 0
    have hh_sum : ∀ r ∈ kernelDivisors d ν, Summable (h r) ∧ ∑' a : ℕ, h r a = ∑' b : ℕ, g r b := fun r hr ↦
      tsum_dvd_succ r (hr_props r hr).1 (g r) ((summable_norm_poincareFourierCoeff hk3 hN1 χ⁻¹ (hr_props r hr).2.2 hm).of_norm.mul_left _)
    have hterm : ∀ a : ℕ, 2 * ((m : ℂ) ^ (k - 1)) * ((Real.sqrt d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (a + 1) ν *
        kernelArchIntegral k ((N * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ) ((m : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)
          (realEmb (realQuadPosPlace d) (ν : realQuadField d)) (realEmb (realQuadNegPlace d) (ν : realQuadField d))) = ∑ r ∈ kernelDivisors d ν, h r a := fun a ↦ by
      rw [kernelOmegaMPos_term_eq hd8 hk3 𝔫 hdN ψ hm hν a]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [h, g]; split_ifs with hdvd; · rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos a) hdvd) (Nat.pos_of_ne_zero (by rintro rfl; simp at hdvd)))]
      · rfl
    have hpos_sum : Summable (fun a : ℕ ↦ (Real.sqrt d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (a + 1) ν * kernelArchIntegral k ((N * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ)
        ((m : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2) (realEmb (realQuadPosPlace d) (ν : realQuadField d)) (realEmb (realQuadNegPlace d) (ν : realQuadField d))) :=
      ((summable_sum fun r hr ↦ (hh_sum r hr).1).mul_left (2 * (m : ℂ) ^ (k - 1))⁻¹).congr fun a ↦ by
        rw [← hterm a, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))), one_mul]
    have hpos_eval : ((m : ℂ) ^ (k - 1)) * (2 * fourierCoeff I (kernelOmegaMPos d k 𝔫 ψ m) (ν : realQuadField d)) = ∑ r ∈ kernelDivisors d ν, ∑' b : ℕ, g r b := by
      rw [fourierCoeff_kernelOmegaMPos hd8 hk3 𝔫 ψ P' ht1 hm ν, show ((m : ℂ) ^ (k - 1)) * (2 * ∑' a : ℕ, _) = (2 * (m : ℂ) ^ (k - 1)) * ∑' a : ℕ, _ by ring,
        ← hpos_sum.tsum_mul_left]; simp_rw [hterm]; rw [Summable.tsum_finsetSum fun r hr ↦ (hh_sum r hr).1]; exact Finset.sum_congr rfl fun r hr ↦ (hh_sum r hr).2
    have hzero_m : ((m : ℂ) ^ (k - 1)) * (kernelFourierConst d k 𝔫 ψ * ∑ r ∈ (kernelDivisors d ν).filter (fun r ↦ (realQuadNorm d ν).natAbs / r ^ 2 = m), kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1)) =
        ∑ r ∈ kernelDivisors d ν, kernelFourierConst d k 𝔫 ψ * (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
          if m = (realQuadNorm d ν).natAbs / r ^ 2 then (1 : ℂ) else 0) := by
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h1 h2 h2; · rw [h1]; ring
      · omega
      · omega
      · simp
    rw [mul_add, hzero, hzero_m, hpos_eval, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    dsimp only [poincareFourierCoeff, g]; rw [(summable_norm_poincareFourierCoeff hk3 hN1 χ⁻¹ (hr_props r hr).2.2 hm).of_norm.tsum_mul_left]; ring
  · simp only [hν, ↓reduceIte]; have hzero := fourierCoeff_kernelOmegaMZero hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hm ν; simp only [hν, ↓reduceIte] at hzero
    have hnot_pos : ¬ (0 < realEmb (realQuadPosPlace d) (ν : realQuadField d) ∧ 0 < realEmb (realQuadNegPlace d) (ν : realQuadField d)) := by rwa [← isTotallyPositive_iff_pos_neg]
    have hpos_zero : fourierCoeff I (kernelOmegaMPos d k 𝔫 ψ m) (ν : realQuadField d) = 0 := by
      rw [fourierCoeff_kernelOmegaMPos hd8 hk3 𝔫 ψ P' ht1 hm ν]
      have h0 : ∀ a : ℕ, (Real.sqrt d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (a + 1) ν * kernelArchIntegral k ((Ideal.absNorm 𝔫.1 * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) : ℝ)
          ((m : ℝ) / ((Ideal.absNorm 𝔫.1 * (a + 1) : ℕ) : ℝ) ^ 2) (realEmb (realQuadPosPlace d) (ν : realQuadField d)) (realEmb (realQuadNegPlace d) (ν : realQuadField d)) = 0 := fun a ↦ by
        have hA : (0 : ℝ) < (Ideal.absNorm 𝔫.1 * kernelModulus 𝔫 ψ * d * (a + 1) : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) (Nat.pos_of_ne_zero (kernelModulus_mul_cofactor 𝔫 ψ).2.1)) (Fact.out : d.Prime).pos) (Nat.succ_pos a)
        have hR : (0 : ℝ) < (m : ℝ) / ((Ideal.absNorm 𝔫.1 * (a + 1) : ℕ) : ℝ) ^ 2 := div_pos hm_pos (pow_pos (by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) (Nat.succ_pos a)) 2)
        rw [kernelArchIntegral_eq_bessel hk3 hA hR]; split_ifs with h2
        · rw [besselIntegral_eq_zero_of_nonpos hk3 (by by_contra hlt; exact hnot_pos ⟨not_le.mp hlt, h2⟩) (mul_nonneg h2.le hR.le), mul_zero, mul_zero]
        · simp
      simp_rw [h0, tsum_zero]
    rw [hzero, hpos_zero, mul_zero, add_zero, mul_zero]

private lemma tsum_omega_fourierCoeff {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (τ : UpperHalfPlane) (ν : 𝓞 (realQuadField d)) (e : ℕ → ℂ) (he_norm : ∀ m : ℕ, ‖e m‖ = Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im))
    (φ : HilbertHalfSpace (realQuadField d) → ℂ) (hφ : φ = fun z ↦ ∑' m : ℕ, (((m + 1 : ℕ) : ℂ) ^ (k - 1) * e m) * kernelOmegaM d k 𝔫 ψ (m + 1) z) (P_val : ℕ → ℂ)
    (hP_sum : ∀ r ∈ kernelDivisors d ν, NumberField.IsTotallyPositive (ν : realQuadField d) →
      Summable (fun m : ℕ ↦ e m * poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1)) ∧
      (∑' m : ℕ, e m * poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1)) = P_val r) :
    fourierCoeff (periodIdeal P' 1) φ (ν : realQuadField d) = if NumberField.IsTotallyPositive (ν : realQuadField d) then
        kernelFourierConst d k 𝔫 ψ * ∑ r ∈ kernelDivisors d ν, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) * P_val r else 0 := by
  let c : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) ^ (k - 1) * e m
  rw [hφ, fourierCoeff_kernelOmega_integrand_tsum hd8 hk3 𝔫 ψ P' ht1 ν τ c (fun m ↦ by dsimp only [c]; rw [norm_mul, norm_pow, Complex.norm_natCast, he_norm m])]
  simp_rw [show ∀ m : ℕ, c m * fourierCoeff (periodIdeal P' 1) (kernelOmegaM d k 𝔫 ψ (m + 1)) (ν : realQuadField d) =
      e m * (((m + 1 : ℕ) : ℂ) ^ (k - 1) * fourierCoeff (periodIdeal P' 1) (kernelOmegaM d k 𝔫 ψ (m + 1)) (ν : realQuadField d)) from fun m ↦ by dsimp only [c]; ring,
    fourierCoeff_kernelOmegaM hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 (Nat.succ_pos _) ν]
  by_cases hν : NumberField.IsTotallyPositive (ν : realQuadField d)
  · simp only [hν, ↓reduceIte]
    let f : ℕ → ℕ → ℂ := fun r m ↦ kernelFourierConst d k 𝔫 ψ * (kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
      (e m * poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1)))
    have hrew : ∀ m : ℕ, e m * (kernelFourierConst d k 𝔫 ψ * ∑ r ∈ kernelDivisors d ν, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) * (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
        poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1)) = ∑ r ∈ kernelDivisors d ν, f r m :=
      fun m ↦ by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [f]; ring
    simp_rw [hrew]; rw [Summable.tsum_finsetSum (fun r hr ↦ ((hP_sum r hr hν).1.mul_left _).mul_left _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [((hP_sum r hr hν).1.mul_left _).tsum_mul_left, (hP_sum r hr hν).1.tsum_mul_left, (hP_sum r hr hν).2]
  · simp only [hν, ↓reduceIte, mul_zero, tsum_zero]

/-- Exact Poincaré-series expansion of the `ν`-th Fourier coefficient of `z ↦ Ω(z; τ)`. -/
theorem fourierCoeff_kernelOmega {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (τ : UpperHalfPlane) (ν : 𝓞 (realQuadField d)) :
    fourierCoeff (periodIdeal P' 1) (fun z ↦ kernelOmega d k 𝔫 ψ z τ) (ν : realQuadField d) =
      if NumberField.IsTotallyPositive (ν : realQuadField d) then
        kernelFourierConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
              poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹)
                ((realQuadNorm d ν).natAbs / r ^ 2) τ
      else 0 := by
  let e : ℕ → ℂ := fun m ↦ Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))
  refine tsum_omega_fourierCoeff hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 τ ν e (fun m ↦ norm_exp_two_pi_I_succ m τ) (fun z ↦ kernelOmega d k 𝔫 ψ z τ)
    (by ext z; refine tsum_congr fun m ↦ by dsimp only [e]; ring)
    (fun r ↦ poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) τ) fun r hr hν ↦ ?_
  have hN1 : 1 ≤ Ideal.absNorm 𝔫.1 := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); have hnr : 1 ≤ (realQuadNorm d ν).natAbs / r ^ 2 := ((kernelDivisors_props hd8 hν).2.1 r hr).2.2
  refine ⟨(summable_poincare_qseries hk3 hN1 (ratDirichletChar 𝔫 ψ)⁻¹ hnr τ).of_norm.congr fun m ↦ by dsimp only [e]; ring, ?_⟩
  rw [poincareSeries_eq_tsum_fourier hk3 hN1 (ratDirichletChar 𝔫 ψ)⁻¹ hnr τ]; exact tsum_congr fun m ↦ by dsimp only [e]; ring

/-- Vanishing of the constant (`ν = 0`) Fourier coefficient of `z ↦ Ω(z; τ)`. -/
theorem fourierCoeff_kernelOmega_zero {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (τ : UpperHalfPlane) :
    fourierCoeff (periodIdeal P' 1) (fun z ↦ kernelOmega d k 𝔫 ψ z τ) 0 = 0 := by
  have h0 : ¬ NumberField.IsTotallyPositive ((0 : 𝓞 (realQuadField d)) : realQuadField d) := by rw [isTotallyPositive_iff_pos_neg]; simp [map_zero]
  have h := fourierCoeff_kernelOmega hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 τ 0; simp only [h0, ↓reduceIte] at h; exact h

/-- Exact conjugate-Poincaré expansion of `z ↦ conj(Ω^c(z; τ))` for the Wave 2f Petersson pairing. -/
theorem fourierCoeff_kernelOmegaConj_conj {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (τ : UpperHalfPlane) (ν : 𝓞 (realQuadField d)) :
    fourierCoeff (periodIdeal P' 1)
        (fun z ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ)) (ν : realQuadField d) =
      if NumberField.IsTotallyPositive (ν : realQuadField d) then
        kernelFourierConst d k 𝔫 ψ *
          ∑ r ∈ kernelDivisors d ν,
            kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
              (((realQuadNorm d ν).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
              starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
                ((realQuadNorm d ν).natAbs / r ^ 2) τ)
      else 0 := by
  let e : ℕ → ℂ := fun m ↦ starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)))
  have hφ : (fun z ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z τ)) = fun z ↦ ∑' m : ℕ, (((m + 1 : ℕ) : ℂ) ^ (k - 1) * e m) * kernelOmegaM d k 𝔫 ψ (m + 1) z := by
    ext z; change starRingEnd ℂ (∑' m : ℕ, _) = _; rw [Complex.conj_tsum]
    exact tsum_congr fun m ↦ by simp only [map_mul, map_pow, map_natCast, RingHomCompTriple.comp_apply, RingHom.id_apply, e]; ring
  refine tsum_omega_fourierCoeff hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 τ ν e (fun m ↦ by dsimp only [e]; rw [Complex.norm_conj, norm_exp_two_pi_I_succ])
    _ hφ (fun r ↦ starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν).natAbs / r ^ 2) τ)) fun r hr hν ↦ ?_
  have hN1 : 1 ≤ Ideal.absNorm 𝔫.1 := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫); have hnr : 1 ≤ (realQuadNorm d ν).natAbs / r ^ 2 := ((kernelDivisors_props hd8 hν).2.1 r hr).2.2
  have hrew : ∀ m : ℕ, e m * poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1) =
      starRingEnd ℂ (poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) := fun m ↦ by
    have hconj := conj_poincareFourierCoeff hk hk3 hN1 (ratDirichletChar 𝔫 ψ) hodd hnr (Nat.succ_pos m)
    dsimp only [e]; rw [show poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1) =
      starRingEnd ℂ (poincareFourierCoeff k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν).natAbs / r ^ 2) (m + 1)) by rw [← hconj, Complex.conj_conj], map_mul]; ring
  simp_rw [hrew]; refine ⟨(summable_poincare_qseries hk3 hN1 (ratDirichletChar 𝔫 ψ) hnr τ).of_norm.star, ?_⟩
  rw [← Complex.conj_tsum, ← poincareSeries_eq_tsum_fourier hk3 hN1 (ratDirichletChar 𝔫 ψ) hnr τ]

end Lib.HilbertGalois.Rational
