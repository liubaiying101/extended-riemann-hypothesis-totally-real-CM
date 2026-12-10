module

public import Lib.HilbertGalois.Rational.KernelCharDefs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGaussSum
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Twisted Lipschitz formula for the `a = 0` kernel weight

* `summable_lipschitz_weight_qseries`: absolute summability of the twisted `q`-series
  `∑' r : ℕ, (r + 1)^{k - 1} ε(r + 1) e((r + 1) z)` on `ℍ`.
* `tsum_lipschitz_weight`: splitting `c = s + f' d n` (`s < f' d`, `n : ℤ`) and applying
  Mathlib's `EisensteinSeries.qExpansion_identity` together with `kernelGaussSum_eq_mul_bcChar`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private lemma norm_mulChar_le_one {M : ℕ} [NeZero M] (η : MulChar (ZMod M) ℂ) (a : ZMod M) :
    ‖η a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    have hk : (η (ha.unit : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
      (by rw [← norm_pow, hk, norm_one])).le
  · simp [MulChar.map_nonunit η ha]

private lemma norm_legendreSym_le_one (d : ℕ) [Fact d.Prime] (c : ℤ) :
    ‖(legendreSym d c : ℂ)‖ ≤ 1 := by
  rw [legendreSym]
  rcases (quadraticChar_isQuadratic (ZMod d)) (c : ZMod d) with h | h | h <;> simp [h]

private lemma norm_kernelBCChar_le_one {d : ℕ} [Fact d.Prime]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ) :
    ‖kernelBCChar d 𝔫 ψ n‖ ≤ 1 := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  rw [kernelBCChar, norm_mul]
  calc ‖(legendreSym d (n : ℤ) : ℂ)‖ *
        ‖ratDirichletChar 𝔫 ψ (n : ZMod (Ideal.absNorm 𝔫.1))‖
      ≤ 1 * 1 := mul_le_mul (norm_legendreSym_le_one d n)
        (@norm_mulChar_le_one _ ⟨absNorm_ne_zero_of_mem 𝔫⟩ _ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma norm_kernelLevelWeight_le (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (c₀ : ℤ) :
    ‖kernelLevelWeight 𝔫 ψ c₀‖ ≤
      ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
        (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor), (p : ℝ) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  have : NeZero (ratDirichletChar 𝔫 ψ).conductor := ⟨DirichletCharacter.conductor_ne_zero _⟩
  unfold kernelLevelWeight
  rw [norm_mul, Complex.norm_conj]
  calc ‖(ratDirichletChar 𝔫 ψ).primitiveCharacter (c₀ : ZMod (ratDirichletChar 𝔫 ψ).conductor)‖ *
        ‖∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
          (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
          if (p : ℤ) ∣ c₀ then ((p : ℂ) - 1) else -1‖
      ≤ 1 * ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
          (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor), (p : ℝ) := by
        refine mul_le_mul (norm_mulChar_le_one _ _) ?_ (norm_nonneg _) zero_le_one
        rw [Complex.norm_prod]
        gcongr with p hp
        have hp1 : (1 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
        split_ifs
        · rw [show ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        · simpa using hp1
    _ = _ := one_mul _

private lemma summable_norm_pow_cexp_succ (k : ℕ) (z : UpperHalfPlane) :
    Summable fun r : ℕ ↦
      ‖((r + 1 : ℕ) : ℂ) ^ (k - 1) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (r + 1)‖ := by
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (k - 1)
    (UpperHalfPlane.norm_exp_two_pi_I_lt_one z)
  exact (summable_nat_add_iff 1).mpr hs

/-- Absolute summability of the twisted Lipschitz `q`-series on `ℍ`. -/
theorem summable_lipschitz_weight_qseries {d k : ℕ} [Fact d.Prime] (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (z : UpperHalfPlane) :
    Summable fun r : ℕ ↦
      ‖((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ))‖ := by
  have _ := hk3
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (summable_norm_pow_cexp_succ k z)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (r + 1) := by
    rw [← Complex.exp_natCast_mul]; congr 1; ring
  rw [hexp, mul_right_comm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_kernelBCChar_le_one 𝔫 ψ (r + 1))

/-- Twisted Lipschitz formula for `∑' c : ℤ, w_N(c) (c / d) (f' d z + c)^{-k}` (`k ≥ 3`). -/
theorem tsum_lipschitz_weight {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : UpperHalfPlane) :
    ∑' c : ℤ, kernelLevelWeight 𝔫 ψ c * (legendreSym d c : ℂ) *
        (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) * (z : ℂ) + (c : ℂ)) ^ (-(k : ℤ)) =
      (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) ^ (-(k : ℤ))) *
        ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) *
        kernelGaussSum d 𝔫 ψ 1 *
        ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) := by
  obtain ⟨_, hf'_ne, _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hd_ne : d ≠ 0 := (Fact.out : d.Prime).ne_zero
  set M := kernelModulus 𝔫 ψ * d
  have hM_ne : M ≠ 0 := mul_ne_zero hf'_ne hd_ne
  have : NeZero M := ⟨hM_ne⟩
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne
  let f : ℤ → ℂ := fun c ↦ kernelLevelWeight 𝔫 ψ c * (legendreSym d c : ℂ) *
    ((M : ℂ) * (z : ℂ) + (c : ℂ)) ^ (-(k : ℤ))
  have hsum_lin : Summable fun c : ℤ ↦ ‖((M : ℂ) * (z : ℂ) + (c : ℂ)) ^ (-(k : ℤ))‖ := by
    have hs := (EisensteinSeries.linear_right_summable ((M : ℂ) * (z : ℂ)) 1
      (by omega : (2 : ℤ) ≤ k)).norm
    exact hs.congr fun c ↦ by simp [zpow_neg]
  let C : ℝ := ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
    (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor), (p : ℝ)
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (hsum_lin.mul_left C) fun c ↦ ?_
    dsimp only [f]
    rw [norm_mul, norm_mul]
    calc ‖kernelLevelWeight 𝔫 ψ c‖ * ‖(legendreSym d c : ℂ)‖ * ‖((M : ℂ) * (z : ℂ) + (c : ℂ)) ^ (-(k : ℤ))‖
        ≤ (C * 1) * ‖((M : ℂ) * (z : ℂ) + (c : ℂ)) ^ (-(k : ℤ))‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul (norm_kernelLevelWeight_le 𝔫 ψ c) (norm_legendreSym_le_one d c)
            (norm_nonneg _) (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p)
      _ = C * ‖((M : ℂ) * (z : ℂ) + (c : ℂ)) ^ (-(k : ℤ))‖ := by rw [mul_one]
  change ∑' c : ℤ, f c = _
  rw [TauCeti.tsum_int_eq_sum_fin_tsum hf_sum M]
  let zs : Fin M → UpperHalfPlane := fun s ↦
    ⟨(z : ℂ) + ((s : ℕ) : ℂ) / (M : ℂ), by
      have him : (((s : ℕ) : ℂ) / (M : ℂ)).im = 0 := by
        rw [show ((s : ℕ) : ℂ) / (M : ℂ) = (((((s : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_im]
      simpa [Complex.add_im, him] using z.im_pos⟩
  have hgs_sum : ∀ s : Fin M, Summable fun r : ℕ ↦
      ((r + 1 : ℕ) : ℂ) ^ (k - 1) * Complex.exp (2 * Real.pi * Complex.I * (zs s : ℂ)) ^ (r + 1) :=
    fun s ↦ (summable_norm_pow_cexp_succ k (zs s)).of_norm
  have hterm : ∀ s : Fin M,
      ∑' q : ℤ, f (q * M + s) =
        ((M : ℂ) ^ (-(k : ℤ))) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) *
          ∑' r : ℕ, kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
            ((r + 1 : ℕ) : ℂ) ^ (k - 1) *
            Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) := by
    intro s
    have hq_eq : ∀ q : ℤ, f (q * M + s) =
        kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) * ((M : ℂ) ^ (-(k : ℤ))) *
          (1 / ((zs s : ℂ) + (q : ℂ)) ^ ((k - 1) + 1)) := fun q ↦ by
      have hw : kernelLevelWeight 𝔫 ψ (q * M + s) = kernelLevelWeight 𝔫 ψ (s : ℤ) := by
        have hdvd : (kernelModulus 𝔫 ψ : ℤ) ∣ (q * M + s) - 1 * (s : ℤ) :=
          ⟨q * d, by dsimp [M]; ring⟩
        simpa using kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left hdvd
      have hleg : (legendreSym d (q * M + s : ℤ) : ℂ) = (legendreSym d (s : ℤ) : ℂ) := by
        simp only [legendreSym]
        congr 2
        push_cast [M]
        simp [ZMod.natCast_self]
      have hpow : ((M : ℂ) * (z : ℂ) + ((q * M + s : ℤ) : ℂ)) ^ (-(k : ℤ)) =
          ((M : ℂ) ^ (-(k : ℤ))) * (1 / ((zs s : ℂ) + (q : ℂ)) ^ ((k - 1) + 1)) := by
        have hlin : (M : ℂ) * (z : ℂ) + ((q * M + s : ℤ) : ℂ) =
            (M : ℂ) * ((zs s : ℂ) + (q : ℂ)) := by
          dsimp [zs]; push_cast; field_simp; ring
        rw [hlin, mul_zpow]
        simp_rw [zpow_neg, zpow_natCast, one_div]
        rw [show k - 1 + 1 = k by omega]
      dsimp only [f]
      rw [hw, hleg, hpow]
      ring
    simp_rw [hq_eq, tsum_mul_left,
      EisensteinSeries.qExpansion_identity (k := k - 1) (by omega) (zs s),
      show k - 1 + 1 = k by omega]
    have hs_all : Summable fun n : ℕ ↦
        (n : ℂ) ^ (k - 1) * Complex.exp (2 * Real.pi * Complex.I * (zs s : ℂ)) ^ n :=
      (summable_nat_add_iff 1).mp (hgs_sum s)
    rw [hs_all.tsum_eq_zero_add, Nat.cast_zero, zero_pow (by omega), zero_mul, zero_add]
    have hpull : ∀ r : ℕ,
        kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          (((r + 1 : ℕ) : ℂ) ^ (k - 1) *
            Complex.exp (2 * Real.pi * Complex.I * (zs s : ℂ)) ^ (r + 1)) =
        kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          ((r + 1 : ℕ) : ℂ) ^ (k - 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) := fun r ↦ by
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (zs s : ℂ)) ^ (r + 1) =
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1
        dsimp [zs]
        ring
      rw [hexp]; ring
    have hcongr : ∑' r : ℕ, kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          (((r + 1 : ℕ) : ℂ) ^ (k - 1) *
            Complex.exp (2 * Real.pi * Complex.I * (zs s : ℂ)) ^ (r + 1)) =
        ∑' r : ℕ, kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          ((r + 1 : ℕ) : ℂ) ^ (k - 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) :=
      tsum_congr hpull
    rw [← hcongr, tsum_mul_left]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_swap : ∀ s : Fin M, Summable fun r : ℕ ↦
      kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
        ((r + 1 : ℕ) : ℂ) ^ (k - 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) := fun s ↦ by
    refine ((hgs_sum s).mul_left (kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ))).congr
      fun r ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (zs s : ℂ)) ^ (r + 1) =
        Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ)) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; dsimp [zs]; ring
    rw [hexp]; ring
  rw [← Summable.tsum_finsetSum (fun s _ ↦ hsum_swap s)]
  have hinner : ∀ r : ℕ,
      (∑ s : Fin M, kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
        ((r + 1 : ℕ) : ℂ) ^ (k - 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ))) =
      kernelGaussSum d 𝔫 ψ 1 *
        (((r + 1 : ℕ) : ℂ) ^ (k - 1) * kernelBCChar d 𝔫 ψ (r + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ))) := fun r ↦ by
    have hfactor : (∑ s : Fin M, kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          ((r + 1 : ℕ) : ℂ) ^ (k - 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ))) =
        (∑ s : Fin M, kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((r + 1 : ℕ) : ℂ) * ((s : ℕ) : ℂ) / (M : ℂ)))) *
          (((r + 1 : ℕ) : ℂ) ^ (k - 1) *
            Complex.exp (2 * Real.pi * Complex.I * ((r + 1 : ℕ) : ℂ) * (z : ℂ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring_nf
    rw [hfactor, Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((r + 1 : ℕ) : ℂ) * (s : ℂ) / (M : ℂ))))]
    change kernelGaussSum d 𝔫 ψ (r + 1) * _ = _
    rw [kernelGaussSum_eq_mul_bcChar hd8 𝔫 hdN ψ (r + 1)]
    ring
  simp_rw [hinner, tsum_mul_left]
  ring

end Lib.HilbertGalois.Rational
