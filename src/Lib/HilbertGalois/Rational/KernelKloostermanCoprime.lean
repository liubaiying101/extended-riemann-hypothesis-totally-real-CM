module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.NormGaussSumGlobal
import Lib.HilbertGalois.Rational.QuadGaussSumSign
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Global Kloosterman identity for `d ∤ a₁` via Fourier completion of the square
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private def e2pi (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
private def qForm (d : ℕ) (p q : ℤ) : ℤ := p ^ 2 + p * q - ((d : ℤ) - 1) / 4 * q ^ 2
private lemma e2pi_div (a b : ℂ) : e2pi (a / b) = Complex.exp (2 * Real.pi * Complex.I * a / b) := by rw [e2pi, mul_div_assoc]
private lemma e2pi_add (a b : ℂ) : e2pi (a + b) = e2pi a * e2pi b := by simp only [e2pi, mul_add, Complex.exp_add]

private lemma e2pi_periodic (M : ℕ) (hM : 0 < M) {a b : ℤ} (hab : (M : ℤ) ∣ a - b) :
    e2pi ((a : ℂ) / (M : ℂ)) = e2pi ((b : ℂ) / (M : ℂ)) := by
  obtain ⟨k, hk⟩ := hab; have ha : a = b + (M : ℤ) * k := by linarith
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; rw [ha]; push_cast
  rw [show ((b : ℂ) + (M : ℂ) * (k : ℂ)) / (M : ℂ) = (b : ℂ) / (M : ℂ) + (k : ℤ) by field_simp, e2pi_add,
    show e2pi (k : ℂ) = 1 from by simp [e2pi, mul_comm (2 * Real.pi * Complex.I), Complex.exp_int_mul_two_pi_mul_I], mul_one]

private lemma sum_range_e2pi_eq_ite (M : ℕ) (hM : 0 < M) (Z : ℤ) :
    ∑ k ∈ Finset.range M, e2pi (((k : ℤ) * Z : ℤ) / (M : ℂ)) = if (M : ℤ) ∣ Z then (M : ℂ) else 0 := by
  set ζ : ℂ := e2pi ((Z : ℂ) / (M : ℂ))
  simp_rw [show ∀ k : ℕ, e2pi (((k : ℤ) * Z : ℤ) / (M : ℂ)) = ζ ^ k from fun k ↦ by simp only [ζ, e2pi, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hζ : ζ = 1 := by simp only [ζ, e2pi]; push_cast; rw [show 2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ) / (M : ℂ)) = q * (2 * Real.pi * Complex.I) by field_simp]; exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ]
  · have hζ : ζ ≠ 1 := fun h1 ↦ by
      dsimp only [ζ, e2pi] at h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1; apply hdiv; refine ⟨q, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact_mod_cast (show (Z : ℂ) = ((M : ℤ) * q : ℤ) by push_cast; rw [(div_eq_iff hM0).mp (mul_left_cancel₀ hpi (hq.trans (mul_comm _ _))), mul_comm])
    rw [geom_sum_eq hζ, show ζ ^ M = 1 from by simp only [ζ, e2pi, ← Complex.exp_natCast_mul]; rw [show (M : ℂ) * (2 * Real.pi * Complex.I * ((Z : ℂ) / (M : ℂ))) = Z * (2 * Real.pi * Complex.I) by field_simp]; exact Complex.exp_int_mul_two_pi_mul_I Z]; simp

private lemma realQuadTrace_symp_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (p₁ q₁ p₂ q₂ : ℤ) :
    realQuadTrace d (realQuadConj d ((p₁ : 𝓞 (realQuadField d)) + (q₁ : 𝓞 _) * realQuadOmega d hd8) *
      ((p₂ : 𝓞 _) + (q₂ : 𝓞 _) * realQuadOmega d hd8) * realQuadSqrtInt d) = (p₁ * q₂ - p₂ * q₁) * (d : ℤ) := by
  let ω := realQuadOmega d hd8; let k₀ : ℤ := ((d : ℤ) - 1) / 4; have hk₀ : 4 * k₀ + 1 = (d : ℤ) := by omega
  have hsqrt : realQuadSqrtInt d = 2 * ω - 1 := Subtype.ext (by change realQuadSqrtMem d = 2 * ((1 + realQuadSqrtMem d) / 2) - 1; ring)
  have hconj : realQuadConj d ((p₁ : 𝓞 (realQuadField d)) + (q₁ : 𝓞 _) * ω) = ((p₁ + q₁ : ℤ) : 𝓞 _) - (q₁ : 𝓞 _) * ω := by rw [map_add, map_mul, map_intCast, map_intCast, realQuadConj_omega hd hd8]; push_cast; ring
  let A : ℤ := (p₁ + q₁) * p₂ - q₁ * q₂ * k₀; let B : ℤ := p₁ * q₂ - p₂ * q₁
  have h1 : realQuadConj d ((p₁ : 𝓞 _) + (q₁ : 𝓞 _) * ω) * ((p₂ : 𝓞 _) + (q₂ : 𝓞 _) * ω) = (A : 𝓞 _) + (B : 𝓞 _) * ω := by rw [hconj]; dsimp only [A, B, k₀]; push_cast; linear_combination -(q₁ * q₂ : 𝓞 (realQuadField d)) * realQuadOmega_sq hd8
  have h2 : ((A : 𝓞 _) + (B : 𝓞 _) * ω) * realQuadSqrtInt d = ((-A + 2 * B * k₀ : ℤ) : 𝓞 _) + ((2 * A + B : ℤ) : 𝓞 _) * ω := by rw [hsqrt]; dsimp only [k₀]; push_cast; linear_combination (2 * B : 𝓞 (realQuadField d)) * realQuadOmega_sq hd8
  rw [h1, h2, (realQuadNorm_trace_omega hd hd8 (-A + 2 * B * k₀) (2 * A + B)).2]; rw [← hk₀]; ring

/-- Explicit coordinate formula `T(p₁ + q₁ ω, p₂ + q₂ ω) = p₁ q₂ - p₂ q₁`. -/
theorem realQuadSymp_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (p₁ q₁ p₂ q₂ : ℤ) :
    realQuadSymp d ((p₁ : 𝓞 (realQuadField d)) + (q₁ : 𝓞 (realQuadField d)) * realQuadOmega d hd8)
      ((p₂ : 𝓞 (realQuadField d)) + (q₂ : 𝓞 (realQuadField d)) * realQuadOmega d hd8) = p₁ * q₂ - p₂ * q₁ := by
  unfold realQuadSymp; rw [realQuadTrace_symp_omega hd hd8 p₁ q₁ p₂ q₂]; exact Int.mul_ediv_cancel _ (by exact_mod_cast hd.ne_zero)

/-- Real-embedding formula `T(ν, y) = (-ν₁ y₂ + ν₂ y₁) / √d`. -/
theorem realQuadSymp_realEmb {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (ν y : 𝓞 (realQuadField d)) :
    (realQuadSymp d ν y : ℝ) = (-realEmb (realQuadPosPlace d) (ν : realQuadField d) *
        realEmb (realQuadNegPlace d) (y : realQuadField d) + realEmb (realQuadNegPlace d) (ν : realQuadField d) *
        realEmb (realQuadPosPlace d) (y : realQuadField d)) / Real.sqrt d := by
  let z := realQuadConj d ν * y * realQuadSqrtInt d
  have htr : realQuadTrace d z = realQuadSymp d ν y * (d : ℤ) := by
    obtain ⟨⟨p₁, q₁⟩, rfl, _⟩ := exists_unique_int_omega hd hd8 ν; obtain ⟨⟨p₂, q₂⟩, rfl, _⟩ := exists_unique_int_omega hd hd8 y
    rw [realQuadSymp_omega hd hd8 p₁ q₁ p₂ q₂]; exact realQuadTrace_symp_omega hd hd8 p₁ q₁ p₂ q₂
  have htrR : (realQuadTrace d z : ℝ) = realEmb (realQuadPosPlace d) (z : realQuadField d) + realEmb (realQuadNegPlace d) (z : realQuadField d) := by
    have h := congrArg (realEmb (realQuadPosPlace d)) (show ((realQuadTrace d z : ℤ) : realQuadField d) = (z : realQuadField d) +
      ((realQuadConj d z : 𝓞 (realQuadField d)) : realQuadField d) by exact_mod_cast congrArg Subtype.val (realQuadConj_add_self hd hd8 z).symm)
    rwa [map_intCast, map_add, show ((realQuadConj d z : 𝓞 _) : realQuadField d) = quadGalAut d (z : realQuadField d) from rfl, ← realEmb_negPlace_eq_posPlace_conj hd] at h
  obtain ⟨hsqrt_pos, hsqrt_neg⟩ := realEmb_pos_neg_sqrt hd
  have hcoe : (z : realQuadField d) = quadGalAut d (ν : realQuadField d) * (y : realQuadField d) * realQuadSqrtMem d := rfl
  have hz1 : realEmb (realQuadPosPlace d) (z : realQuadField d) = realEmb (realQuadNegPlace d) (ν : realQuadField d) * realEmb (realQuadPosPlace d) (y : realQuadField d) * Real.sqrt d := by
    rw [hcoe, map_mul, map_mul, ← realEmb_negPlace_eq_posPlace_conj hd, hsqrt_pos]
  have hz2 : realEmb (realQuadNegPlace d) (z : realQuadField d) = realEmb (realQuadPosPlace d) (ν : realQuadField d) * realEmb (realQuadNegPlace d) (y : realQuadField d) * (-Real.sqrt d) := by
    rw [hcoe, map_mul, map_mul, realEmb_negPlace_eq_posPlace_conj hd (quadGalAut d _), quadGalAut_sq hd, hsqrt_neg]
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  have htrR' : (realQuadSymp d ν y : ℝ) * (d : ℝ) = (-realEmb (realQuadPosPlace d) (ν : realQuadField d) * realEmb (realQuadNegPlace d) (y : realQuadField d) +
      realEmb (realQuadNegPlace d) (ν : realQuadField d) * realEmb (realQuadPosPlace d) (y : realQuadField d)) * Real.sqrt d := by
    rw [← show (realQuadTrace d z : ℝ) = (realQuadSymp d ν y : ℝ) * (d : ℝ) by exact_mod_cast htr, htrR, hz1, hz2]; ring
  rw [eq_div_iff hd_pos.ne']; apply mul_right_cancel₀ hd_pos.ne'; linear_combination htrR' + (realQuadSymp d ν y : ℝ) * Real.mul_self_sqrt (Nat.cast_nonneg d)

private lemma isCoprime_absNorm_iff_kernelModulus (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (T : ℕ) :
    Nat.Coprime T (Ideal.absNorm 𝔫.1) ↔ Nat.Coprime T (kernelModulus 𝔫 ψ) := by
  obtain ⟨hf'N, _, _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  refine ⟨fun h ↦ h.coprime_dvd_right ⟨kernelCofactor 𝔫 ψ, hf'N.symm⟩, fun h ↦ ?_⟩
  by_contra hnot; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnot
  have hpf' : p ∣ kernelModulus 𝔫 ψ := if hpf : p ∣ (ratDirichletChar 𝔫 ψ).conductor then hpf.trans (dvd_mul_right _ _)
    else (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right _ _), absNorm_ne_zero_of_mem 𝔫⟩, hpf⟩)).trans (dvd_mul_left _ _)
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd (hpdvd.trans (Nat.gcd_dvd_left _ _)) hpf')

private lemma ratDirichletChar_congr_f' (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {T₁ T₂ : ℕ} (h : (kernelModulus 𝔫 ψ : ℤ) ∣ (T₁ : ℤ) - (T₂ : ℤ)) :
    ratDirichletChar 𝔫 ψ (T₁ : ZMod (Ideal.absNorm 𝔫.1)) = ratDirichletChar 𝔫 ψ (T₂ : ZMod (Ideal.absNorm 𝔫.1)) := by
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ
  let _ : NeZero N := ⟨absNorm_ne_zero_of_mem 𝔫⟩; let _ : NeZero (kernelModulus 𝔫 ψ) := ⟨(kernelModulus_mul_cofactor 𝔫 ψ).2.1⟩
  have h12 : Nat.Coprime T₁ (kernelModulus 𝔫 ψ) ↔ Nat.Coprime T₂ (kernelModulus 𝔫 ψ) := by
    have hz : (T₁ : ZMod (kernelModulus 𝔫 ψ)) = (T₂ : ZMod (kernelModulus 𝔫 ψ)) := by exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub T₁ T₂ _).mpr (dvd_sub_comm.mp h)
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hz]
  by_cases hc : Nat.Coprime T₁ (kernelModulus 𝔫 ψ)
  · have h1 : χ (T₁ : ZMod N) = χ.primitiveCharacter (T₁ : ZMod χ.conductor) := by exact_mod_cast (DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (Nat.isCoprime_iff_coprime.mpr ((isCoprime_absNorm_iff_kernelModulus 𝔫 ψ T₁).mpr hc))).symm
    have h2 : χ (T₂ : ZMod N) = χ.primitiveCharacter (T₂ : ZMod χ.conductor) := by exact_mod_cast (DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (Nat.isCoprime_iff_coprime.mpr ((isCoprime_absNorm_iff_kernelModulus 𝔫 ψ T₂).mpr (h12.mp hc)))).symm
    rw [h1, h2]; congr 1; exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub T₁ T₂ _).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) (dvd_sub_comm.mp h))
  · have hn1 : ¬ Nat.Coprime T₁ N := mt (isCoprime_absNorm_iff_kernelModulus 𝔫 ψ T₁).mp hc; have hn2 : ¬ Nat.Coprime T₂ N := mt (isCoprime_absNorm_iff_kernelModulus 𝔫 ψ T₂).mp (h12.not.mp hc)
    rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime]), MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])]

private lemma sum_range_mul_split (A B : ℕ) (hA : 0 < A) (g : ℕ → ℂ) :
    ∑ T ∈ Finset.range (A * B), g T = ∑ u ∈ Finset.range A, ∑ k ∈ Finset.range B, g (u + k * A) := by
  rw [← Finset.sum_product']; refine (Finset.sum_bij (fun p _ ↦ p.1 + p.2 * A)
    (fun p hp ↦ by rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Finset.mem_range] at h1 h2 ⊢; nlinarith)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      rcases Finset.mem_product.mp hp₁ with ⟨h11, _⟩; rcases Finset.mem_product.mp hp₂ with ⟨h21, _⟩; rw [Finset.mem_range] at h11 h21
      have hdiv := congrArg (· / A) h; have hmod := congrArg (· % A) h
      simp only [Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt h11, Nat.div_eq_of_lt h21, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h21] at hdiv hmod; exact Prod.ext hmod hdiv)
    (fun T hT ↦ by rw [Finset.mem_range] at hT; exact ⟨(T % A, T / A), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt T hA), Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hT)⟩, by change T % A + T / A * A = T; rw [mul_comm]; exact Nat.mod_add_div T A⟩)
    (fun _ _ ↦ rfl)).symm

/-- Finite Fourier expansion of `[N₁' a₁ ∣ X] · w_N(-X / (N₁' a₁))` modulo `N a₁`. -/
theorem levelWeight_fourier_expansion (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {a₁ : ℕ} (ha₁ : 1 ≤ a₁) (X : ℤ) :
    (if ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ) ∣ X then kernelLevelWeight 𝔫 ψ (-(X / ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ))) else 0) =
      (kernelLevelGaussSum 𝔫 ψ 1 / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ)) * ∑ T ∈ Finset.range (Ideal.absNorm 𝔫.1 * a₁),
        ratDirichletChar 𝔫 ψ (T : ZMod (Ideal.absNorm 𝔫.1)) * Complex.exp (2 * Real.pi * Complex.I * (((T : ℤ) * X : ℤ) : ℂ) / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ)) := by
  set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set N₁' := kernelCofactor 𝔫 ψ; set χ := ratDirichletChar 𝔫 ψ
  obtain ⟨hf'N, hf'_ne, hN₁'_ne, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ; change f' * N₁' = N at hf'N
  have hf'_pos : 0 < f' := Nat.pos_of_ne_zero hf'_ne; have hB_pos : 0 < N₁' * a₁ := Nat.mul_pos (Nat.pos_of_ne_zero hN₁'_ne) ha₁
  have hf'0 : (f' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf'_ne; have hN₁'0 : (N₁' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁'_ne; have ha₁0 : (a₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [← e2pi_div]; rw [show N * a₁ = f' * (N₁' * a₁) by rw [← hf'N, mul_assoc], sum_range_mul_split f' (N₁' * a₁) hf'_pos]
  rw [show (∑ u ∈ Finset.range f', ∑ k ∈ Finset.range (N₁' * a₁), χ ((u + k * f' : ℕ) : ZMod N) * e2pi ((((u + k * f' : ℕ) : ℤ) * X : ℤ) / ((f' * (N₁' * a₁) : ℕ) : ℂ))) =
      (∑ u ∈ Finset.range f', χ (u : ZMod N) * e2pi (((u : ℤ) * X : ℤ) / ((f' * (N₁' * a₁) : ℕ) : ℂ))) * ∑ k ∈ Finset.range (N₁' * a₁), e2pi (((k : ℤ) * X : ℤ) / ((N₁' * a₁ : ℕ) : ℂ)) from by
    rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ratDirichletChar_congr_f' 𝔫 ψ (T₁ := u + k * f') (T₂ := u) ⟨(k : ℤ), by push_cast; ring⟩,
      show ((((u + k * f' : ℕ) : ℤ) * X : ℤ) : ℂ) / ((f' * (N₁' * a₁) : ℕ) : ℂ) = (((u : ℤ) * X : ℤ) : ℂ) / ((f' * (N₁' * a₁) : ℕ) : ℂ) + (((k : ℤ) * X : ℤ) : ℂ) / ((N₁' * a₁ : ℕ) : ℂ) by push_cast; field_simp, e2pi_add]; ring]
  rw [sum_range_e2pi_eq_ite (N₁' * a₁) hB_pos X]; split_ifs with hdvd
  · obtain ⟨X₀, hX₀⟩ := hdvd; rw [show -(X / ((N₁' * a₁ : ℕ) : ℤ)) = -X₀ from by rw [hX₀, Int.mul_ediv_cancel_left _ (by exact_mod_cast hB_pos.ne')]]
    simp_rw [show ∀ u : ℕ, e2pi (((u : ℤ) * X : ℤ) / ((f' * (N₁' * a₁) : ℕ) : ℂ)) = e2pi (((u : ℤ) * X₀ : ℤ) / (f' : ℂ)) from fun u ↦ by congr 1; rw [hX₀]; push_cast; field_simp]
    rw [show (kernelLevelGaussSum 𝔫 ψ 1 / ((f' * (N₁' * a₁) : ℕ) : ℂ)) * ((∑ u ∈ Finset.range f', χ (u : ZMod N) * e2pi (((u : ℤ) * X₀ : ℤ) / (f' : ℂ))) * ((N₁' * a₁ : ℕ) : ℂ)) =
        (f' : ℂ)⁻¹ * ∑ u ∈ Finset.range f', (kernelLevelGaussSum 𝔫 ψ 1 * χ (u : ZMod N)) * e2pi (((u : ℤ) * X₀ : ℤ) / (f' : ℂ)) from by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; push_cast; field_simp]
    simp_rw [show ∀ u : ℕ, kernelLevelGaussSum 𝔫 ψ 1 * χ (u : ZMod N) = ∑ s ∈ Finset.range f', kernelLevelWeight 𝔫 ψ (s : ℤ) * e2pi ((u : ℂ) * (s : ℂ) / (f' : ℂ)) from
      fun u ↦ by rw [← kernelLevelGaussSum_eq_mul_char 𝔫 ψ u]; rfl, Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [show ∀ s : ℕ, (∑ u ∈ Finset.range f', kernelLevelWeight 𝔫 ψ (s : ℤ) * e2pi ((u : ℂ) * (s : ℂ) / (f' : ℂ)) * e2pi (((u : ℤ) * X₀ : ℤ) / (f' : ℂ))) =
        kernelLevelWeight 𝔫 ψ (s : ℤ) * if (f' : ℤ) ∣ (s : ℤ) + X₀ then (f' : ℂ) else 0 from fun s ↦ by
      rw [show (∑ u ∈ Finset.range f', _) = kernelLevelWeight 𝔫 ψ (s : ℤ) * ∑ u ∈ Finset.range f', e2pi (((u : ℤ) * ((s : ℤ) + X₀) : ℤ) / (f' : ℂ)) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [mul_assoc, ← e2pi_add]; congr 2; push_cast; ring, sum_range_e2pi_eq_ite f' hf'_pos]]
    let s₀ : ℕ := ((-X₀).emod (f' : ℤ)).toNat
    have hs₀_eq : (s₀ : ℤ) = (-X₀).emod (f' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hf'_ne))
    have hs₀_lt : s₀ < f' := by exact_mod_cast (hs₀_eq ▸ Int.emod_lt_of_pos _ (by exact_mod_cast hf'_pos) : (s₀ : ℤ) < f')
    have hs₀_dvd : (f' : ℤ) ∣ (s₀ : ℤ) + X₀ := by rw [hs₀_eq, show (-X₀).emod (f' : ℤ) + X₀ = (-X₀).emod (f' : ℤ) - (-X₀) by ring]; exact Int.dvd_emod_sub_self
    rw [Finset.sum_eq_single s₀]
    · simp only [hs₀_dvd, ite_true]
      rw [show kernelLevelWeight 𝔫 ψ (s₀ : ℤ) = kernelLevelWeight 𝔫 ψ (-X₀) from by simpa using kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left (by simpa using hs₀_dvd)]
      field_simp
    · intro s hs hne; rw [Finset.mem_range] at hs; split_ifs with h1
      · exfalso; apply hne
        have := Int.eq_zero_of_abs_lt_dvd (by simpa using dvd_sub h1 hs₀_dvd) (abs_lt.mpr ⟨by omega, by omega⟩); omega
      · simp
    · intro h; exact absurd (Finset.mem_range.mpr hs₀_lt) h
  · simp

private lemma sum_range_gcd_split (N a₁ : ℕ) (ha₁ : 1 ≤ a₁) (F : ℕ → ℂ) :
    ∑ T ∈ Finset.range (N * a₁), F T = ∑ r ∈ Nat.divisors a₁, ∑ s ∈ Finset.range (N * (a₁ / r)), if Nat.Coprime (a₁ / r) s then F (r * s) else 0 := by
  simp_rw [← Finset.sum_filter]; trans ∑ p ∈ a₁.divisors.sigma (fun r ↦ (Finset.range (N * (a₁ / r))).filter (Nat.Coprime (a₁ / r))), F (p.1 * p.2)
  · refine Finset.sum_bij' (fun T _ ↦ ⟨Nat.gcd a₁ T, T / Nat.gcd a₁ T⟩) (fun p _ ↦ p.1 * p.2) (fun T hT ↦ ?_) (fun p hp ↦ ?_)
      (fun T _ ↦ Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ T)) (fun p hp ↦ ?_) (fun T _ ↦ congrArg F (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ T)).symm)
    · rw [Finset.mem_range] at hT; set r := Nat.gcd a₁ T; have hr_dvd := Nat.gcd_dvd_left a₁ T; have h1 := Nat.mul_div_cancel' hr_dvd; have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ T)
      exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a := r) (by nlinarith)), Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left T ha₁) (by rw [mul_one, ← Nat.gcd_mul_left, h1, h2])⟩⟩
    · rcases Finset.mem_sigma.mp hp with ⟨hr, hs⟩; rw [Nat.mem_divisors] at hr; rw [Finset.mem_filter, Finset.mem_range] at hs; rw [Finset.mem_range]
      calc p.1 * p.2 < p.1 * (N * (a₁ / p.1)) := Nat.mul_lt_mul_of_pos_left hs.1 (Nat.pos_of_dvd_of_pos hr.1 ha₁)
        _ = N * a₁ := by rw [← mul_assoc, mul_comm p.1 N, mul_assoc, Nat.mul_div_cancel' hr.1]
    · rcases Finset.mem_sigma.mp hp with ⟨hr, hs⟩; rw [Nat.mem_divisors] at hr; rw [Finset.mem_filter] at hs
      have hgcd : Nat.gcd a₁ (p.1 * p.2) = p.1 := by conv_lhs => rw [← Nat.mul_div_cancel' hr.1]; rw [Nat.gcd_mul_left, hs.2, mul_one]
      exact Sigma.ext hgcd (heq_of_eq (by rw [hgcd, Nat.mul_div_right _ (Nat.pos_of_dvd_of_pos hr.1 ha₁)]))
  · rw [Finset.sum_sigma]

private lemma sum_range_coprime_eq_units (B : ℕ) [NeZero B] (G : ℕ → ℂ) :
    (∑ s ∈ Finset.range B, if Nat.Coprime B s then G s else 0) = ∑ s : (ZMod B)ˣ, G s.1.val := by
  rw [← Finset.sum_filter]; refine (Finset.sum_bij (fun (s : (ZMod B)ˣ) _ ↦ s.1.val) (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact s.isUnit⟩)
    (fun _ _ _ _ h ↦ Units.ext (ZMod.val_injective B h)) (fun s hs ↦ by rw [Finset.mem_filter, Finset.mem_range] at hs; exact ⟨((ZMod.isUnit_iff_coprime s B).mpr hs.2.symm).unit, Finset.mem_univ _, ZMod.val_natCast_of_lt hs.1⟩) (fun _ _ ↦ rfl)).symm

private lemma innerSum_eval {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (B r : ℕ) [NeZero B] (hB : 0 < B) (hr : 0 < r)
    (p₀ q₀ : ℤ) (ν : 𝓞 (realQuadField d)) (hν : ν = (p₀ : 𝓞 (realQuadField d)) + (q₀ : 𝓞 (realQuadField d)) * realQuadOmega d hd8)
    (s x : (ZMod B)ˣ) (hdsx : (d : ZMod B) * s.1 * x.1 = 1) :
    ∑ p ∈ Finset.range (r * B), ∑ q ∈ Finset.range (r * B), e2pi ((((r : ℤ) * (s.1.val : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ))) : ℤ) / ((r * B : ℕ) : ℂ)) =
      if ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν then (r : ℂ) ^ 2 * normGaussSum d B (s.1.val : ℤ) * e2pi (((x.1.val : ℤ) * (realQuadNorm d ν / (r : ℤ) ^ 2) : ℤ) / (B : ℂ)) else 0 := by
  set k₀ : ℤ := ((d : ℤ) - 1) / 4; have hM_pos : 0 < B * r := Nat.mul_pos hB hr; have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'; have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [mul_comm r B, sum_range_mul_split B r hB]; simp_rw [sum_range_mul_split B r hB]
  simp_rw [show ∀ p₁ p₂ q₁ q₂ : ℕ, e2pi ((((r : ℤ) * (s.1.val : ℤ) * qForm d (p₁ + p₂ * B : ℕ) (q₁ + q₂ * B : ℕ) + (p₀ * ((q₁ + q₂ * B : ℕ) : ℤ) - q₀ * ((p₁ + p₂ * B : ℕ) : ℤ))) : ℤ) / ((B * r : ℕ) : ℂ)) =
      e2pi ((((r : ℤ) * (s.1.val : ℤ) * qForm d p₁ q₁ + (p₀ * (q₁ : ℤ) - q₀ * (p₁ : ℤ))) : ℤ) / ((B * r : ℕ) : ℂ)) * e2pi (((p₂ : ℤ) * (-q₀) : ℤ) / (r : ℂ)) * e2pi (((q₂ : ℤ) * p₀ : ℤ) / (r : ℂ)) from fun p₁ p₂ q₁ q₂ ↦ by
    rw [← e2pi_add, ← e2pi_add, show ((((r : ℤ) * (s.1.val : ℤ) * qForm d p₁ q₁ + (p₀ * (q₁ : ℤ) - q₀ * (p₁ : ℤ))) : ℤ) : ℂ) / ((B * r : ℕ) : ℂ) + (((p₂ : ℤ) * (-q₀) : ℤ) : ℂ) / (r : ℂ) +
        (((q₂ : ℤ) * p₀ : ℤ) : ℂ) / (r : ℂ) = (((r : ℤ) * (s.1.val : ℤ) * qForm d p₁ q₁ + (p₀ * (q₁ : ℤ) - q₀ * (p₁ : ℤ)) + (B : ℤ) * (p₀ * (q₂ : ℤ) - q₀ * (p₂ : ℤ)) : ℤ) : ℂ) / ((B * r : ℕ) : ℂ) by push_cast; field_simp; ring]
    exact e2pi_periodic (B * r) hM_pos ⟨(s.1.val : ℤ) * (2 * (p₁ : ℤ) * (p₂ : ℤ) + (p₂ : ℤ) ^ 2 * (B : ℤ) + (p₁ : ℤ) * (q₂ : ℤ) + (p₂ : ℤ) * (q₁ : ℤ) + (p₂ : ℤ) * (q₂ : ℤ) * (B : ℤ) -
      k₀ * (2 * (q₁ : ℤ) * (q₂ : ℤ) + (q₂ : ℤ) ^ 2 * (B : ℤ))), by dsimp [qForm, k₀]; ring⟩]
  rw [show (∑ p₁ ∈ Finset.range B, ∑ p₂ ∈ Finset.range r, ∑ q₁ ∈ Finset.range B, ∑ q₂ ∈ Finset.range r,
        e2pi ((((r : ℤ) * (s.1.val : ℤ) * qForm d p₁ q₁ + (p₀ * (q₁ : ℤ) - q₀ * (p₁ : ℤ))) : ℤ) / ((B * r : ℕ) : ℂ)) * e2pi (((p₂ : ℤ) * (-q₀) : ℤ) / (r : ℂ)) * e2pi (((q₂ : ℤ) * p₀ : ℤ) / (r : ℂ))) =
      (∑ p₁ ∈ Finset.range B, ∑ q₁ ∈ Finset.range B, e2pi ((((r : ℤ) * (s.1.val : ℤ) * qForm d p₁ q₁ + (p₀ * (q₁ : ℤ) - q₀ * (p₁ : ℤ))) : ℤ) / ((B * r : ℕ) : ℂ))) *
      (∑ p₂ ∈ Finset.range r, e2pi (((p₂ : ℤ) * (-q₀) : ℤ) / (r : ℂ))) * ∑ q₂ ∈ Finset.range r, e2pi (((q₂ : ℤ) * p₀ : ℤ) / (r : ℂ)) from by simp only [← Finset.sum_mul, ← Finset.mul_sum]]
  rw [sum_range_e2pi_eq_ite r hr (-q₀), sum_range_e2pi_eq_ite r hr p₀]
  have hdvd_iff : ((r : ℤ) ∣ p₀ ∧ (r : ℤ) ∣ q₀) ↔ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν := by
    refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨(u : 𝓞 _) + (v : 𝓞 _) * realQuadOmega d hd8, by rw [hν, hu, hv]; push_cast; ring⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨⟨u, v⟩, rfl, _⟩ := exists_unique_int_omega hd hd8 w; obtain ⟨_, _, hU⟩ := exists_unique_int_omega hd hd8 ν
    have h3 := (hU (p₀, q₀) hν).trans (hU ((r : ℤ) * u, (r : ℤ) * v) (by rw [hw]; push_cast; ring)).symm; exact ⟨⟨u, congrArg Prod.fst h3⟩, ⟨v, congrArg Prod.snd h3⟩⟩
  by_cases hdiv : (r : ℤ) ∣ p₀ ∧ (r : ℤ) ∣ q₀
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hdiv
    have hnq : (r : ℤ) ∣ -q₀ := dvd_neg.mpr ⟨v, hv⟩; have hp : (r : ℤ) ∣ p₀ := ⟨u, hu⟩; have hνd : ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν := hdvd_iff.mp ⟨hp, ⟨v, hv⟩⟩
    simp only [hnq, hp, hνd, ite_true]
    rw [show realQuadNorm d ν / (r : ℤ) ^ 2 = u ^ 2 + u * v - k₀ * v ^ 2 by
      rw [hν, (realQuadNorm_trace_omega hd hd8 p₀ q₀).1, hu, hv, show ((r : ℤ) * u) ^ 2 + (r : ℤ) * u * ((r : ℤ) * v) - k₀ * ((r : ℤ) * v) ^ 2 = (r : ℤ) ^ 2 * (u ^ 2 + u * v - k₀ * v ^ 2) by ring,
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hr.ne'))]]
    simp_rw [show ∀ p₁ q₁ : ℕ, e2pi ((((r : ℤ) * (s.1.val : ℤ) * qForm d p₁ q₁ + (p₀ * (q₁ : ℤ) - q₀ * (p₁ : ℤ))) : ℤ) / ((B * r : ℕ) : ℂ)) =
      e2pi ((((s.1.val : ℤ) * qForm d p₁ q₁ + (u * (q₁ : ℤ) - v * (p₁ : ℤ))) : ℤ) / (B : ℂ)) from fun p₁ q₁ ↦ by congr 1; rw [hu, hv]; push_cast; field_simp]
    let α₀ : ZMod B := x.1 * ((2 * k₀ * v - u : ℤ) : ZMod B); let β₀ : ZMod B := x.1 * ((2 * u + v : ℤ) : ZMod B)
    have htoZMod : ∀ g : ℕ → ℕ → ℂ, ∑ p₁ ∈ Finset.range B, ∑ q₁ ∈ Finset.range B, g p₁ q₁ = ∑ P : ZMod B, ∑ Q : ZMod B, g P.val Q.val := fun g ↦
      (Finset.sum_bij (fun (P : ZMod B) _ ↦ P.val) (fun P _ ↦ Finset.mem_range.mpr (ZMod.val_lt P)) (fun _ _ _ _ h ↦ ZMod.val_injective B h) (fun p hp ↦ ⟨(p : ZMod B), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hp)⟩)
        (fun P _ ↦ Finset.sum_bij (fun (Q : ZMod B) _ ↦ Q.val) (fun Q _ ↦ Finset.mem_range.mpr (ZMod.val_lt Q)) (fun _ _ _ _ h ↦ ZMod.val_injective B h) (fun q hq ↦ ⟨(q : ZMod B), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hq)⟩) (fun _ _ ↦ rfl))).symm
    rw [htoZMod _, ← Equiv.sum_comp (Equiv.addRight α₀), Finset.sum_congr rfl fun P _ ↦ (Equiv.sum_comp (Equiv.addRight β₀) _).symm]; simp only [Equiv.coe_addRight]
    have hshift : ∀ P Q : ZMod B, e2pi ((((s.1.val : ℤ) * qForm d (P + α₀).val (Q + β₀).val + (u * ((Q + β₀).val : ℤ) - v * ((P + α₀).val : ℤ))) : ℤ) / (B : ℂ)) =
        e2pi ((((s.1.val : ℤ) * qForm d P.val Q.val + (x.1.val : ℤ) * (u ^ 2 + u * v - k₀ * v ^ 2)) : ℤ) / (B : ℂ)) := by
      intro P Q; refine e2pi_periodic B hB ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ B).mp ?_)
      dsimp only [qForm]; rw [show ((d : ℤ) - 1) / 4 = k₀ from rfl]; push_cast; simp only [ZMod.natCast_zmod_val]
      have hd_eq : (d : ZMod B) = 4 * (k₀ : ZMod B) + 1 := by simpa using congrArg (Int.castRingHom (ZMod B)) (by omega : (d : ℤ) = 4 * k₀ + 1)
      have hdu : IsUnit (d : ZMod B) := ⟨⟨(d : ZMod B), s.1 * x.1, by rw [← mul_assoc, hdsx], by rw [mul_comm, ← mul_assoc, hdsx]⟩, rfl⟩
      have hα : (d : ZMod B) * s.1 * α₀ = 2 * (k₀ : ZMod B) * (v : ZMod B) - (u : ZMod B) := by simp only [α₀, ← mul_assoc, hdsx, one_mul]; push_cast; rfl
      have hβ : (d : ZMod B) * s.1 * β₀ = 2 * (u : ZMod B) + (v : ZMod B) := by simp only [β₀, ← mul_assoc, hdsx, one_mul]; push_cast; rfl
      apply eq_comm.mp; apply sub_eq_zero.mp; apply (hdu.pow 2 |>.mul s.isUnit).mul_left_cancel; rw [mul_zero]
      have hP : (d : ZMod B) ^ 2 * s.1 * (s.1 * ((P + α₀) ^ 2 + (P + α₀) * (Q + β₀) - (k₀ : ZMod B) * (Q + β₀) ^ 2) + ((u : ZMod B) * (Q + β₀) - (v : ZMod B) * (P + α₀)) - (s.1 * (P ^ 2 + P * Q - (k₀ : ZMod B) * Q ^ 2) + x.1 * ((u : ZMod B) ^ 2 + (u : ZMod B) * (v : ZMod B) - (k₀ : ZMod B) * (v : ZMod B) ^ 2))) =
          (d : ZMod B) * s.1 * P * (2 * ((d : ZMod B) * s.1 * α₀) + ((d : ZMod B) * s.1 * β₀) - (d : ZMod B) * (v : ZMod B)) + (d : ZMod B) * s.1 * Q * (((d : ZMod B) * s.1 * α₀) - 2 * (k₀ : ZMod B) * ((d : ZMod B) * s.1 * β₀) + (d : ZMod B) * (u : ZMod B)) +
          (((d : ZMod B) * s.1 * α₀) ^ 2 + ((d : ZMod B) * s.1 * α₀) * ((d : ZMod B) * s.1 * β₀) - (k₀ : ZMod B) * ((d : ZMod B) * s.1 * β₀) ^ 2 + (d : ZMod B) * ((u : ZMod B) * ((d : ZMod B) * s.1 * β₀) - (v : ZMod B) * ((d : ZMod B) * s.1 * α₀)) - (d : ZMod B) * ((d : ZMod B) * s.1 * x.1) * ((u : ZMod B) ^ 2 + (u : ZMod B) * (v : ZMod B) - (k₀ : ZMod B) * (v : ZMod B) ^ 2)) := by ring
      rw [hP, hα, hβ, hdsx, hd_eq]; ring
    simp_rw [hshift, show ∀ P Q : ZMod B, e2pi ((((s.1.val : ℤ) * qForm d P.val Q.val + (x.1.val : ℤ) * (u ^ 2 + u * v - k₀ * v ^ 2)) : ℤ) / (B : ℂ)) =
        e2pi (((s.1.val : ℤ) * qForm d P.val Q.val : ℤ) / (B : ℂ)) * e2pi (((x.1.val : ℤ) * (u ^ 2 + u * v - k₀ * v ^ 2) : ℤ) / (B : ℂ)) from fun P Q ↦ by rw [← e2pi_add]; congr 1; push_cast; ring, ← Finset.sum_mul]
    rw [← htoZMod (fun p₁ q₁ ↦ e2pi (((s.1.val : ℤ) * qForm d p₁ q₁ : ℤ) / (B : ℂ)))]
    unfold normGaussSum; simp_rw [← e2pi_div]; dsimp only [qForm]; ring
  · simp only [show ¬ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν from fun h ↦ hdiv (hdvd_iff.mpr h), ite_false]
    by_cases hq : (r : ℤ) ∣ q₀
    · simp [dvd_neg, hq, show ¬ (r : ℤ) ∣ p₀ from fun hp ↦ hdiv ⟨hp, hq⟩]
    · simp [dvd_neg, hq]

private lemma dirichlet_mul_unit_inv {N B : ℕ} [NeZero N] [NeZero B] (hNB : N ∣ B)
    (χ : DirichletCharacter ℂ N) (d r : ℕ) (hdN : Nat.Coprime d N) (s x : (ZMod B)ˣ) (hds : (d : ZMod B) * s.1 = (x⁻¹).1) :
    χ ((r * s.1.val : ℕ) : ZMod N) = χ (r : ZMod N) * starRingEnd ℂ (χ (d : ZMod N)) * χ⁻¹ (x.1.val : ZMod N) := by
  have hd_unit_N : IsUnit (d : ZMod N) := (ZMod.isUnit_iff_coprime d N).mpr hdN
  have hds_eq_xinv : (d : ZMod N) * (s.1.val : ZMod N) = ((x⁻¹).1.val : ZMod N) := by
    have h := congrArg (ZMod.castHom hNB (ZMod N)) hds; rwa [map_mul, map_natCast, ← ZMod.natCast_zmod_val s.1, ← ZMod.natCast_zmod_val (x⁻¹).1, map_natCast, map_natCast] at h
  have hx_inv_N : ((x⁻¹).1.val : ZMod N) * (x.1.val : ZMod N) = 1 := by
    have h := congrArg (ZMod.castHom hNB (ZMod N)) (by simp : ((x⁻¹ : (ZMod B)ˣ) * x).1 = 1); rwa [Units.val_mul, map_mul, ← ZMod.natCast_zmod_val (x⁻¹).1, ← ZMod.natCast_zmod_val x.1, map_natCast, map_natCast, map_one] at h
  have hd_norm : ‖χ (d : ZMod N)‖ = 1 := by
    rw [← hd_unit_N.unit_spec]; have hk : (χ (hd_unit_N.unit : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hk, norm_one])
  have hstar_d : starRingEnd ℂ (χ (d : ZMod N)) * χ (d : ZMod N) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd_norm]; norm_num
  have hx_u : IsUnit (x.1.val : ZMod N) := ⟨⟨(x.1.val : ZMod N), ((x⁻¹).1.val : ZMod N), by rw [mul_comm]; exact hx_inv_N, hx_inv_N⟩, rfl⟩
  have hχx : χ ((x⁻¹).1.val : ZMod N) = χ⁻¹ (x.1.val : ZMod N) := by rw [MulChar.inv_apply_eq_inv', ← hx_u.unit_spec]; exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hx_u.unit_spec, hx_inv_N, map_one])
  rw [Nat.cast_mul, map_mul, ← hχx, ← hds_eq_xinv, map_mul]; linear_combination (χ (r : ZMod N) * χ (s.1.val : ZMod N)) * hstar_d.symm

/-- Global Kloosterman identity for `1 ≤ a₁` with `d ∤ a₁`. -/
theorem kernelKloosterman_eq_of_not_dvd {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (m : ℕ) {a₁ : ℕ} (ha₁ : 1 ≤ a₁) (hda₁ : ¬ d ∣ a₁) (ν : 𝓞 (realQuadField d)) :
    kernelKloosterman d hd8 𝔫 ψ m a₁ ν = (kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ)) *
        ∑ r ∈ (Nat.divisors a₁).filter (fun r ↦ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν), (r : ℂ) * kernelBCChar d 𝔫 ψ r *
          kloostermanSum (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (Ideal.absNorm 𝔫.1 * (a₁ / r)) := by
  have hd : d.Prime := Fact.out; set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set N₁' := kernelCofactor 𝔫 ψ; set χ := ratDirichletChar 𝔫 ψ; set M := N * a₁
  obtain ⟨hf'N, _, _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ; change f' * N₁' = N at hf'N
  have hN0 : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫; let _ : NeZero N := ⟨hN0⟩; have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero hN0) ha₁
  obtain ⟨⟨p₀, q₀⟩, hν, _⟩ := exists_unique_int_omega hd hd8 ν; dsimp only at hν
  have hrew : kernelKloosterman d hd8 𝔫 ψ m a₁ ν = (legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * (kernelLevelGaussSum 𝔫 ψ 1 / (M : ℂ)) *
        ∑ T ∈ Finset.range M, χ (T : ZMod N) * e2pi (((T : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / (M : ℂ)) *
          ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, e2pi (((T : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / (M : ℂ)) := by
    unfold kernelKloosterman; dsimp only; have hnd : ¬ (d : ℤ) ∣ (a₁ : ℤ) := by exact_mod_cast hda₁
    have hterm : ∀ p q : ℕ, (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d ((p : 𝓞 (realQuadField d)) + (q : 𝓞 _) * realQuadOmega d hd8) + (d : ℤ) * (m : ℤ) then
          kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), (p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8,
            -((realQuadNorm d ((p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
          e2pi ((realQuadSymp d ν ((p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8) : ℂ) / (M : ℂ)) else 0) =
        (legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * (kernelLevelGaussSum 𝔫 ψ 1 / (M : ℂ)) *
          ∑ T ∈ Finset.range M, χ (T : ZMod N) * e2pi (((T : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / (M : ℂ)) *
            e2pi (((T : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / (M : ℂ)) := fun p q ↦ by
      have hs : realQuadSymp d ν ((p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8) = p₀ * (q : ℤ) - q₀ * (p : ℤ) := by rw [hν]; simpa [mul_comm] using realQuadSymp_omega hd hd8 p₀ q₀ p q
      have hn : realQuadNorm d ((p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8) = qForm d p q := (realQuadNorm_trace_omega hd hd8 p q).1
      rw [show (if ((N₁' * a₁ : ℕ) : ℤ) ∣ _ then _ else 0) = (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d ((p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8) + (d : ℤ) * (m : ℤ) then
            kernelLevelWeight 𝔫 ψ (-((realQuadNorm d ((p : 𝓞 _) + (q : 𝓞 _) * realQuadOmega d hd8) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) else 0) *
            ((legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * e2pi (((p₀ * (q : ℤ) - q₀ * (p : ℤ) : ℤ) : ℂ) / (M : ℂ))) from by
        split_ifs with h
        · simp only [kernelWeight, kernelGenusChar, hnd, not_false_eq_true, ite_true, hs]; dsimp only [N₁']; ring
        · simp]
      dsimp only [M, N, χ]; rw [levelWeight_fourier_expansion 𝔫 ψ ha₁, hn]; simp_rw [← e2pi_div]
      rw [mul_right_comm]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hexp : e2pi (((p₀ * (q : ℤ) - q₀ * (p : ℤ) : ℤ) : ℂ) / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ)) *
            e2pi (((T : ℤ) * (qForm d p q + (d : ℤ) * (m : ℤ)) : ℤ) / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ)) =
          e2pi (((T : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ)) *
            e2pi (((T : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ)) := by
        rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
      linear_combination (kernelLevelGaussSum 𝔫 ψ 1 / ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℂ) *
        (legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * ratDirichletChar 𝔫 ψ (T : ZMod (Ideal.absNorm 𝔫.1))) * hexp
    trans ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, (legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * (kernelLevelGaussSum 𝔫 ψ 1 / (M : ℂ)) *
        ∑ T ∈ Finset.range M, χ (T : ZMod N) * e2pi (((T : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / (M : ℂ)) * e2pi (((T : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / (M : ℂ))
    · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm p q
    simp_rw [← Finset.mul_sum]
    congr 1; conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
  rw [hrew, sum_range_gcd_split N a₁ ha₁]
  have hr_term : ∀ r ∈ Nat.divisors a₁, (∑ s ∈ Finset.range (N * (a₁ / r)), if Nat.Coprime (a₁ / r) s then
          χ ((r * s : ℕ) : ZMod N) * e2pi ((((r * s : ℕ) : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / (M : ℂ)) *
            ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, e2pi ((((r * s : ℕ) : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / (M : ℂ)) else 0) =
      if ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν then (r : ℂ) ^ 2 * (legendreSym d ((N * (a₁ / r) : ℕ) : ℤ) : ℂ) * ((N * (a₁ / r) : ℕ) : ℂ) *
          χ (r : ZMod N) * starRingEnd ℂ (χ (d : ZMod N)) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (a₁ / r)) else 0 := by
    intro r hr; have hr_dvd := Nat.dvd_of_mem_divisors hr; have hr_pos := Nat.pos_of_mem_divisors hr; set B := N * (a₁ / r)
    have hB_pos : 0 < B := Nat.mul_pos (Nat.pos_of_ne_zero hN0) (Nat.div_pos (Nat.le_of_dvd ha₁ hr_dvd) hr_pos); let _ : NeZero B := ⟨hB_pos.ne'⟩
    have hMrB : M = r * B := by dsimp [M, B]; rw [← mul_assoc, mul_comm r N, mul_assoc, Nat.mul_div_cancel' hr_dvd]
    have hdB : ¬ d ∣ B := fun h ↦ (hd.dvd_mul.mp h).elim hdN (fun ha ↦ hda₁ (ha.trans (Nat.div_dvd_of_dvd hr_dvd)))
    have hcop_filt : ∀ s : ℕ, (if Nat.Coprime (a₁ / r) s then χ ((r * s : ℕ) : ZMod N) * e2pi ((((r * s : ℕ) : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / (M : ℂ)) *
          ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, e2pi ((((r * s : ℕ) : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / (M : ℂ)) else 0) =
        if Nat.Coprime B s then χ ((r * s : ℕ) : ZMod N) * e2pi ((((r * s : ℕ) : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / (M : ℂ)) *
          ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, e2pi ((((r * s : ℕ) : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / (M : ℂ)) else 0 := fun s ↦ by
      by_cases ha : (a₁ / r).Coprime s
      · by_cases hNs : N.Coprime s
        · have hBs : B.Coprime s := Nat.Coprime.mul_left hNs ha; split_ifs; rfl
        · have hχ0 : χ ((r * s : ℕ) : ZMod N) = 0 := MulChar.map_nonunit χ (by rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]; exact fun h ↦ hNs (Nat.coprime_mul_iff_right.mp h).2)
          have hnBs : ¬ B.Coprime s := fun h ↦ hNs (Nat.coprime_mul_iff_left.mp h).1; split_ifs; rw [hχ0, zero_mul, zero_mul]
      · have hnBs : ¬ B.Coprime s := fun h ↦ ha (Nat.coprime_mul_iff_left.mp h).2; split_ifs; rfl
    simp_rw [hcop_filt, sum_range_coprime_eq_units B, hMrB]
    let hd_unit : (ZMod B)ˣ := ((ZMod.isUnit_iff_coprime d B).mpr (hd.coprime_iff_not_dvd.mpr hdB)).unit
    let e : (ZMod B)ˣ ≃ (ZMod B)ˣ := (Equiv.mulLeft hd_unit).trans (Equiv.inv (ZMod B)ˣ)
    have hinner_u : ∀ s : (ZMod B)ˣ, χ ((r * s.1.val : ℕ) : ZMod N) * e2pi ((((r * s.1.val : ℕ) : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / ((r * B : ℕ) : ℂ)) *
          ∑ p ∈ Finset.range (r * B), ∑ q ∈ Finset.range (r * B), e2pi ((((r * s.1.val : ℕ) : ℤ) * qForm d p q + (p₀ * (q : ℤ) - q₀ * (p : ℤ)) : ℤ) / ((r * B : ℕ) : ℂ)) =
        if ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν then (r : ℂ) ^ 2 * (legendreSym d (B : ℤ) : ℂ) * (B : ℂ) * χ (r : ZMod N) * starRingEnd ℂ (χ (d : ZMod N)) *
          (χ⁻¹ (((e s).1.val : ℕ) : ZMod N) * e2pi ((((m : ℤ) * (((e s)⁻¹).1.val : ℤ) + (realQuadNorm d ν / (r : ℤ) ^ 2) * ((e s).1.val : ℤ)) : ℤ) / (B : ℂ))) else 0 := fun s ↦ by
      let x : (ZMod B)ˣ := e s
      have hds : (d : ZMod B) * s.1 = (x⁻¹).1 := by
        change (d : ZMod B) * s.1 = ((hd_unit * s)⁻¹⁻¹).1; rw [inv_inv, Units.val_mul]
        exact congrArg (· * s.1) (((ZMod.isUnit_iff_coprime d B).mpr (hd.coprime_iff_not_dvd.mpr hdB)).unit_spec.symm)
      have hdsx : (d : ZMod B) * s.1 * x.1 = 1 := by rw [hds]; exact_mod_cast Units.inv_mul x
      simp_rw [show ∀ a b : ℤ, (((r * s.1.val : ℕ) : ℤ) * a + b) = (r : ℤ) * (s.1.val : ℤ) * a + b from fun _ _ ↦ by push_cast; ring]
      rw [innerSum_eval hd hd8 B r hB_pos hr_pos p₀ q₀ ν hν s x hdsx]; split_ifs with hν_dvd
      · have hcop_Bs : IsCoprime (B : ℤ) (s.1.val : ℤ) := Nat.isCoprime_iff_coprime.mpr (by rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact s.isUnit)
        rw [normGaussSum_eq_of_not_dvd hd8 hB_pos hdB hcop_Bs, dirichlet_mul_unit_inv (dvd_mul_right N (a₁ / r)) χ d r (hd.coprime_iff_not_dvd.mpr hdN) s x hds]
        have hexp_m : e2pi ((((r * s.1.val : ℕ) : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) / ((r * B : ℕ) : ℂ)) = e2pi (((m : ℤ) * ((x⁻¹).1.val : ℤ) : ℤ) / (B : ℂ)) := by
          have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'; have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
          rw [show ((((r * s.1.val : ℕ) : ℤ) * ((d : ℤ) * (m : ℤ)) : ℤ) : ℂ) / ((r * B : ℕ) : ℂ) = (((m : ℤ) * ((s.1.val : ℤ) * (d : ℤ)) : ℤ) : ℂ) / (B : ℂ) by push_cast; field_simp]
          refine e2pi_periodic B hB_pos ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ B).mp ?_); push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hds]; ring
        have hexp_comb : e2pi (((m : ℤ) * ((x⁻¹).1.val : ℤ) : ℤ) / (B : ℂ)) * e2pi (((x.1.val : ℤ) * (realQuadNorm d ν / (r : ℤ) ^ 2) : ℤ) / (B : ℂ)) =
            e2pi ((((m : ℤ) * ((x⁻¹).1.val : ℤ) + (realQuadNorm d ν / (r : ℤ) ^ 2) * (x.1.val : ℤ)) : ℤ) / (B : ℂ)) := by rw [← e2pi_add]; congr 1; push_cast; ring
        rw [hexp_m]; linear_combination (r : ℂ) ^ 2 * (legendreSym d (B : ℤ) : ℂ) * (B : ℂ) * χ (r : ZMod N) * starRingEnd ℂ (χ (d : ZMod N)) * χ⁻¹ (x.1.val : ZMod N) * hexp_comb
      · simp
    simp_rw [hinner_u]; split_ifs with hν_dvd
    · rw [← Finset.mul_sum]; congr 1
      rw [Fintype.sum_equiv e _ (fun x : (ZMod B)ˣ ↦ χ⁻¹ (x.1.val : ZMod N) * e2pi ((((m : ℤ) * ((x⁻¹).1.val : ℤ) + (realQuadNorm d ν / (r : ℤ) ^ 2) * (x.1.val : ℤ)) : ℤ) / (B : ℂ))) (fun _ ↦ rfl)]
      unfold kloostermanSum; rw [dite_eq_right_of_eq_false (eq_false hB_pos.ne')]
      by_cases hB1 : B = 1
      · simp only [hB1, ite_true]; have hN1 : N = 1 := Nat.eq_one_of_mul_eq_one_right (by simpa [B] using hB1)
        have hsub_B : Subsingleton (ZMod B) := by rw [hB1]; infer_instance
        have hsub_Bu : Subsingleton (ZMod B)ˣ := ⟨fun u v ↦ Units.ext (hsub_B.elim u.1 v.1)⟩
        have hsub_N : Subsingleton (ZMod N) := by rw [hN1]; infer_instance
        rw [Finset.sum_eq_single (1 : (ZMod B)ˣ) (fun u _ hu ↦ absurd (hsub_Bu.elim u 1) hu) (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [hsub_N.elim (((1 : (ZMod B)ˣ).1.val : ℕ) : ZMod N) 1]
        rw [Nat.cast_one, div_one, show e2pi _ = 1 from by rw [e2pi, mul_comm (2 * Real.pi * Complex.I)]; exact Complex.exp_int_mul_two_pi_mul_I _]; ring
      · simp only [hB1, ite_false]; simp_rw [← e2pi_div]
    · simp
  rw [Finset.sum_congr rfl hr_term, ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_filter] at hr; have hr_dvd := (Nat.mem_divisors.mp hr.1).1; have hr_pos := Nat.pos_of_mem_divisors hr.1
  have hleg_sq : (legendreSym d ((N₁' * (a₁ / r) : ℕ) : ℤ) : ℂ) ^ 2 = 1 := by
    have hnd : ¬ (d : ℤ) ∣ ((N₁' * (a₁ / r) : ℕ) : ℤ) := by exact_mod_cast fun h ↦ (hd.dvd_mul.mp h).elim (fun h1 ↦ hdN (h1.trans ⟨f', by rw [← hf'N, mul_comm]⟩)) (fun h2 ↦ hda₁ (h2.trans (Nat.div_dvd_of_dvd hr_dvd)))
    rcases legendreSym.eq_one_or_neg_one d (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]) with h1 | h1 <;> [rw [h1]; rw [h1]] <;> norm_num
  have hleg_eq : (legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * (legendreSym d ((N * (a₁ / r) : ℕ) : ℤ) : ℂ) = (legendreSym d (f' : ℤ) : ℂ) * (legendreSym d (r : ℤ) : ℂ) := by
    have ha1 : (a₁ : ℤ) = (r : ℤ) * ((a₁ / r : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hr_dvd).symm
    have hfN : (N : ℤ) = (f' : ℤ) * (N₁' : ℤ) := by exact_mod_cast hf'N.symm
    have hmul : ((N₁' : ℤ) * (a₁ : ℤ)) * ((N * (a₁ / r) : ℕ) : ℤ) = ((N₁' * (a₁ / r) : ℕ) : ℤ) ^ 2 * ((f' : ℤ) * (r : ℤ)) := by simp only [Nat.cast_mul]; rw [ha1, hfN]; ring
    have h1 := congrArg (fun x : ℤ ↦ (x : ℂ)) (show legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) * legendreSym d ((N * (a₁ / r) : ℕ) : ℤ) = legendreSym d ((N₁' * (a₁ / r) : ℕ) : ℤ) ^ 2 * (legendreSym d (f' : ℤ) * legendreSym d (r : ℤ)) by rw [← legendreSym.mul, hmul, legendreSym.mul, sq, legendreSym.mul, legendreSym.mul, ← sq])
    simp only [Int.cast_mul, Int.cast_pow] at h1; rw [h1, hleg_sq, one_mul]
  have hG : starRingEnd ℂ (χ (d : ZMod N)) * (legendreSym d (f' : ℤ) : ℂ) * kernelLevelGaussSum 𝔫 ψ 1 = kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ) := by
    have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)).ne'
    dsimp only [f', χ, N]; rw [kernelGaussSum_one_eq_level_mul_sqrt hd8 𝔫 hdN ψ]; field_simp
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'; have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have ha10 : (a₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have har0 : ((a₁ / r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd ha₁ hr_dvd) hr_pos).ne'
  have hrat : (M : ℂ)⁻¹ * ((r : ℂ) ^ 2 * ((N * (a₁ / r) : ℕ) : ℂ)) = (r : ℂ) := by
    have ha1 : (a₁ : ℂ) = (r : ℂ) * ((a₁ / r : ℕ) : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hr_dvd).symm
    dsimp [M]; push_cast; rw [ha1]; field_simp
  calc _ = ((M : ℂ)⁻¹ * ((r : ℂ) ^ 2 * ((N * (a₁ / r) : ℕ) : ℂ))) * ((legendreSym d ((N₁' : ℤ) * (a₁ : ℤ)) : ℂ) * (legendreSym d ((N * (a₁ / r) : ℕ) : ℤ) : ℂ)) * starRingEnd ℂ (χ (d : ZMod N)) * kernelLevelGaussSum 𝔫 ψ 1 * χ (r : ZMod N) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (a₁ / r)) := by ring
    _ = (starRingEnd ℂ (χ (d : ZMod N)) * (legendreSym d (f' : ℤ) : ℂ) * kernelLevelGaussSum 𝔫 ψ 1) * ((r : ℂ) * ((legendreSym d (r : ℤ) : ℂ) * χ (r : ZMod N)) * kloostermanSum N (⇑χ⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (a₁ / r))) := by rw [hrat, hleg_eq]; ring
    _ = _ := by rw [hG]; rfl

end Lib.HilbertGalois.Rational
