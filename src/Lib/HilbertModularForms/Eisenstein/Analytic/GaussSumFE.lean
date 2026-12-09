module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumRootNumber
import Lib.Speed

/-!
# Gauss sum inversion and Hecke `L`-function functional equation (upstream of `HasEisenstein`)

Proves `rayCharGaussSum_mul_inv`, `rayCharGaussSum_ne_zero`, and
`rayCharLValue_functional_equation` (`DK21` L928–933), shared by both `HasEisenstein` and
`ConstTermBasic`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
private theorem gammaℝ_ratio_mul_I_pow {k : ℤ} (hk : 1 ≤ k) :
    let q : ℕ := (k : ZMod 2).val
    Complex.I ^ q * (Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ)) / Complex.Gammaℝ ((k : ℂ) + (q : ℂ))) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ k / (2 * Complex.Gamma (k : ℂ)) := by
  intro q
  have hkne : ∀ n : ℕ, (k : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp only [intCast_re, neg_re, natCast_re] at this
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGne : Complex.Gamma (k : ℂ) ≠ 0 := Complex.Gamma_ne_zero hkne
  have hGℂ : Complex.Gammaℂ (k : ℂ) = 2 * (2 * (Real.pi : ℂ)) ^ (-k) * Complex.Gamma (k : ℂ) := by
    rw [Complex.Gammaℂ_def, ← cpow_intCast]; simp
  have hcos_pi : ∀ m : ℤ, Complex.cos ((m : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ m := fun m ↦ by
    rw [← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, Real.cos_int_mul_pi, ofReal_zpow, ofReal_neg, ofReal_one]
  have hfin (m : ℤ) (h1 : (Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ)))⁻¹ =
      2 * (2 * (Real.pi : ℂ)) ^ (-k) * Complex.Gamma (k : ℂ) * (-1 : ℂ) ^ m * (Complex.Gammaℝ ((k : ℂ) + (q : ℂ)))⁻¹)
      (hIk : Complex.I ^ k = Complex.I ^ q * (-1 : ℂ) ^ m) :
      Complex.I ^ q * (Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ)) / Complex.Gammaℝ ((k : ℂ) + (q : ℂ))) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ k / (2 * Complex.Gamma (k : ℂ)) := by
    have hG2 : Complex.Gammaℝ ((k : ℂ) + (q : ℂ)) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by
      rw [add_re, intCast_re, natCast_re]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α := ℝ) q])
    have hratio : Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ)) / Complex.Gammaℝ ((k : ℂ) + (q : ℂ)) =
        (2 * (2 * (Real.pi : ℂ)) ^ (-k) * Complex.Gamma (k : ℂ) * (-1 : ℂ) ^ m)⁻¹ := by
      rw [← inv_inv (_ / _), inv_div, div_eq_mul_inv, mul_comm, h1, mul_assoc, inv_mul_cancel₀ hG2, mul_one]
    rw [hratio, mul_zpow (2 * (Real.pi : ℂ)) Complex.I k, hIk, mul_inv, mul_inv, mul_inv,
      show ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m by rw [← inv_zpow, inv_neg, inv_one], ← zpow_neg, neg_neg]
    field_simp [hGne]
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq0 : q = 0 := by dsimp only [q]; rw [ZMod.intCast_eq_zero_iff_even.mpr ⟨m, hm⟩, ZMod.val_zero]
    refine hfin m ?_ (by rw [hq0, pow_zero, one_mul, hm, show m + m = 2 * m by ring, zpow_mul, zpow_two, I_mul_I])
    have h1 := Complex.inv_Gammaℝ_one_sub hkne
    rw [hGℂ, show (Real.pi : ℂ) * (k : ℂ) / 2 = (m : ℂ) * (Real.pi : ℂ) by rw [hm]; push_cast; ring, hcos_pi] at h1
    simpa [hq0] using h1
  · have hq1 : q = 1 := by dsimp only [q]; rw [ZMod.intCast_eq_one_iff_odd.mpr ⟨m, hm⟩, ZMod.val_one]
    refine hfin m ?_ (by rw [hq1, pow_one, hm, zpow_add₀ I_ne_zero, zpow_mul, zpow_two, I_mul_I, zpow_one, mul_comm])
    have h1 := Complex.inv_Gammaℝ_two_sub hkne
    rw [hGℂ, show (Real.pi : ℂ) * (k : ℂ) / 2 = (Real.pi : ℂ) / 2 + (m : ℂ) * (Real.pi : ℂ) by rw [hm]; push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, hcos_pi, zero_mul, add_zero, one_mul] at h1
    simpa [hq1, show (1 : ℂ) - (k : ℂ) + 1 = 2 - (k : ℂ) by ring] using h1

/-- Gauss sum inversion `τ(χ) τ(χ⁻¹) = sgn(-1)^q N(𝔟)` (`DK21` L932–933). -/
theorem rayCharGaussSum_mul_inv {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    open Classical in
    rayCharGaussSum χ * rayCharGaussSum χ⁻¹ =
      (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ w).val) *
        (Ideal.absNorm (finiteConductor0 χ).1 : ℂ) := by
  classical
  have h1 := (toAlpoge χ).rootNumber_mul_rootNumber_inv
  rw [← toAlpoge_inv χ, rootNumber_eq_rayCharGaussSum χ, rootNumber_eq_rayCharGaussSum χ⁻¹, finCond_inv] at h1
  set S := ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ w).val
  set N : ℂ := (Ideal.absNorm (finiteConductor0 χ).1 : ℂ)
  have hNne : N ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (finiteConductor0 χ).2)
  have hNp : N ^ (-(1 / 2 : ℂ)) * N ^ (-(1 / 2 : ℂ)) = N⁻¹ := by
    rw [← cpow_add _ _ hNne, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring, cpow_neg_one]
  have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal}, (-Complex.I) ^ (charSign χ w).val) *
      (∏ w : {w : InfinitePlace F // w.IsReal}, (-Complex.I) ^ (charSign χ⁻¹ w).val) = S := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [charSign_inv, ← mul_pow, neg_mul_neg, I_mul_I]
  have hS2 : S * S = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w _ ↦ by rw [← mul_pow]; norm_num
  have h2 : S * N⁻¹ * (rayCharGaussSum χ * rayCharGaussSum χ⁻¹) = 1 := by rw [← hsgn, ← hNp]; linear_combination h1
  calc rayCharGaussSum χ * rayCharGaussSum χ⁻¹
      = (S * N) * (S * N⁻¹ * (rayCharGaussSum χ * rayCharGaussSum χ⁻¹)) := by
        rw [show (S * N) * (S * N⁻¹ * (rayCharGaussSum χ * rayCharGaussSum χ⁻¹)) =
          (S * S) * (N * N⁻¹) * (rayCharGaussSum χ * rayCharGaussSum χ⁻¹) by ring, hS2, mul_inv_cancel₀ hNne]; ring
    _ = S * N := by rw [h2, mul_one]

/-- Gauss sum nonvanishing `τ(χ) ≠ 0`. -/
theorem rayCharGaussSum_ne_zero {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    rayCharGaussSum χ ≠ 0 := by
  refine left_ne_zero_of_mul (b := rayCharGaussSum χ⁻¹) ?_
  rw [rayCharGaussSum_mul_inv]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num)) ?_
  exact Nat.cast_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (finiteConductor0 χ).2

/-- Functional equation of `rayCharLValue` at `s = k ≥ 1` (`DK21` L928), derived from
`GroundTheory.Global.HeckeCharacter.continuedLFunction_functional_equation`. -/
theorem rayCharLValue_functional_equation {k : ℤ} (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsgn : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ w = (k : ZMod 2)) :
    let g : ℕ := Module.finrank ℚ F
    let 𝔣 := finiteConductor0 χ
    rayCharLValue χ (k : ℂ) =
      ((( |(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ)) *
        ((Ideal.absNorm 𝔣.1 : ℂ) ^ (1 - k)) *
        (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ))) /
      ((2 : ℂ) ^ g * (Complex.Gamma (k : ℂ)) ^ g * rayCharGaussSum χ⁻¹) *
        rayCharLValue χ⁻¹ (1 - (k : ℂ)) := by
  classical
  intro g 𝔣; set χa := toAlpoge χ; set q : ℕ := (k : ZMod 2).val
  have hcard : Fintype.card (InfinitePlace F) = g := by
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
    have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun w ↦
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
    have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
    omega
  have hcardR : Fintype.card {w : InfinitePlace F // w.IsReal} = g :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)).trans hcard
  have hgamma_of : ∀ (η : NarrowRayClassGroup 𝔫 →* ℂˣ), (∀ w, charSign η w = (k : ZMod 2)) → ∀ s : ℂ,
      (toAlpoge η).gammaFactor s = (Complex.Gammaℝ (s + (q : ℂ))) ^ g := fun η hη s ↦ by
    rw [GroundTheory.Global.HeckeCharacter.gammaFactor, ← hcard, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hp := toAlpoge_infiniteParams_eq η w
    rw [GroundTheory.Global.HeckeCharacter.infiniteGamma, ite_eq_left (NumberField.IsTotallyReal.isReal w),
      show (toAlpoge η).infiniteTau w = 0 from congrArg Prod.snd hp,
      show (toAlpoge η).infiniteWeight w = (q : ℤ) from (congrArg Prod.fst hp).trans (by rw [hη ⟨w, NumberField.IsTotallyReal.isReal w⟩]),
      ofReal_zero, zero_mul, add_zero, Int.cast_natCast]
  have hgamma := hgamma_of χ hsgn
  have hgamma_inv : ∀ s : ℂ, χa⁻¹.gammaFactor s = (Complex.Gammaℝ (s + (q : ℂ))) ^ g := fun s ↦ by
    rw [← toAlpoge_inv χ]; exact hgamma_of χ⁻¹ (fun w ↦ (charSign_inv χ w).trans (hsgn w)) s
  have hG1_ne : Complex.Gammaℝ ((k : ℂ) + (q : ℂ)) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by
    rw [add_re, intCast_re, natCast_re]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) q])
  have hG2_ne : Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ)) ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [add_re, sub_re, one_re, intCast_re, natCast_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_im, mul_zero, sub_zero] at hre
    have hmod := congrArg (Int.cast : ℤ → ZMod 2) (show (1 : ℤ) - k + (q : ℤ) = -(2 * (n : ℤ)) by exact_mod_cast hre)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, ZMod.natCast_zmod_val, q, sub_add_cancel] at hmod
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, neg_zero] at hmod; exact one_ne_zero hmod
  have hfe := χa.continuedLFunction_functional_equation (s := (k : ℂ))
    (by rw [hgamma]; exact pow_ne_zero g hG1_ne) (by rw [hgamma_inv]; exact pow_ne_zero g hG2_ne)
  have hDpos : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hNne : (Ideal.absNorm 𝔣.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔣.2)
  have hτinv_ne : rayCharGaussSum χ⁻¹ ≠ 0 := rayCharGaussSum_ne_zero χ⁻¹
  have hroot : χa.rootNumber = (Complex.I ^ q) ^ g * ((Ideal.absNorm 𝔣.1 : ℂ) ^ (1 / 2 : ℂ)) / rayCharGaussSum χ⁻¹ := by
    rw [rootNumber_eq_rayCharGaussSum χ, eq_div_of_mul_eq hτinv_ne (rayCharGaussSum_mul_inv χ)]
    have hsgnI : (∏ w : {w : InfinitePlace F // w.IsReal}, (-Complex.I) ^ (charSign χ w).val) *
        (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ w).val) = (Complex.I ^ q) ^ g := by
      rw [← Finset.prod_mul_distrib, ← hcardR, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [hsgn w, ← mul_pow]; ring
    have hNp : (Ideal.absNorm 𝔣.1 : ℂ) ^ (-(1 / 2 : ℂ)) * (Ideal.absNorm 𝔣.1 : ℂ) = (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 / 2 : ℂ) := by
      conv_lhs => rhs; rw [← cpow_one (Ideal.absNorm 𝔣.1 : ℂ)]
      rw [← cpow_add _ _ hNne]; congr 1; ring
    rw [← hsgnI, ← hNp]; change _ = _; ring
  have hDN : (χa.discrNormConductor : ℂ) ^ ((1 - (k : ℂ)) / 2) / (χa.discrNormConductor : ℂ) ^ ((k : ℂ) / 2) *
      (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 / 2 : ℂ) =
      ((|(discr F : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ)) * (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 - k) := by
    rw [← cpow_sub _ _ (ofReal_ne_zero.mpr χa.discrNormConductor_pos.ne'),
      show (1 - (k : ℂ)) / 2 - (k : ℂ) / 2 = (1 / 2 : ℂ) - (k : ℂ) by ring,
      GroundTheory.Global.HeckeCharacter.discrNormConductor, toAlpoge_conductor_eq χ,
      ofReal_mul, Complex.ofReal_mul_cpow hDpos.le, mul_assoc]
    congr 1; rw [ofReal_natCast, ← cpow_add _ _ hNne, ← cpow_intCast]; congr 1; push_cast; ring
  have hGpow : (Complex.I ^ q) ^ g * ((Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ))) ^ g / (Complex.Gammaℝ ((k : ℂ) + (q : ℂ))) ^ g) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) / ((2 : ℂ) ^ g * (Complex.Gamma (k : ℂ)) ^ g) := by
    rw [← div_pow, ← mul_pow, gammaℝ_ratio_mul_I_pow hk, div_pow, mul_pow, ← zpow_natCast, ← zpow_mul]
  have hA1 := χa.discrNormConductor_cpow_ne_zero ((k : ℂ) / 2); have hG1p := pow_ne_zero g hG1_ne
  rw [hgamma, hgamma_inv] at hfe
  have hsolve : χa.continuedLFunction (k : ℂ) =
      ((χa.discrNormConductor : ℂ) ^ ((1 - (k : ℂ)) / 2) / (χa.discrNormConductor : ℂ) ^ ((k : ℂ) / 2) * (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 / 2 : ℂ)) *
      ((Complex.I ^ q) ^ g * ((Complex.Gammaℝ (1 - (k : ℂ) + (q : ℂ))) ^ g / (Complex.Gammaℝ ((k : ℂ) + (q : ℂ))) ^ g)) /
      rayCharGaussSum χ⁻¹ * χa⁻¹.continuedLFunction (1 - (k : ℂ)) := by
    have hfe' := congrArg (· / ((χa.discrNormConductor : ℂ) ^ ((k : ℂ) / 2) * (Complex.Gammaℝ ((k : ℂ) + (q : ℂ))) ^ g)) hfe
    rw [mul_div_cancel_left₀ _ (mul_ne_zero hA1 hG1p), hroot] at hfe'; rw [hfe']; field_simp [hA1, hG1p, hτinv_ne]
  have hGne : Complex.Gamma (k : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [intCast_re]; exact_mod_cast (by omega : (0 : ℤ) < k))
  change χa.continuedLFunction (k : ℂ) = _ * (toAlpoge χ⁻¹).continuedLFunction (1 - (k : ℂ))
  rw [toAlpoge_inv χ]
  change χa.continuedLFunction (k : ℂ) = _ * χa⁻¹.continuedLFunction (1 - (k : ℂ))
  rw [hsolve, hDN, hGpow]
  field_simp [pow_ne_zero g (two_ne_zero' ℂ), pow_ne_zero g hGne, hτinv_ne]

end Lib.HilbertModularForms
