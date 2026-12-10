module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat

/-!
# `q`-expansion recursions of a rational Hecke eigenform

For `g ∈ S_k(𝔫, ψ)` over `ℚ` (`k ≥ 1`), `qExp_heckeT` (DK eq. (97)) turns `T_q g = a(q) g`
(`q ∤ 𝔫`) into `IsRatHeckeSeq` for `ratCoeff P k g`, and `U_ℓ g = c g` (`ℓ ∣ 𝔫`, so the
`ψ(ℓ)` term vanishes) into `ratCoeff (ℓ m) = c · ratCoeff m`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private def spanNat0 (n : ℕ) (hn : n ≠ 0) : (Ideal (𝓞 ℚ))⁰ :=
  ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn)⟩

private theorem ratCoeff_eq {k : ℤ} (P : PolarizationData ℚ) (g : AdelicFn ℚ)
    {n : ℕ} (hn : n ≠ 0) :
    ratCoeff P k g n = (qExp P k g).coeff (spanNat0 n hn) := by
  simp [ratCoeff, hn, spanNat0]

private theorem qExp_smul_coeff {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (P : PolarizationData ℚ)
    {g : AdelicFn ℚ} (hg : g ∈ ModularForms k (K1 𝔫)) (c : ℂ) (𝔪 : (Ideal (𝓞 ℚ))⁰) :
    (qExp P k (c • g)).coeff 𝔪 = c * (qExp P k g).coeff 𝔪 :=
  congrArg (fun q : QExpansion ℚ ℂ ↦ q.coeff 𝔪)
    ((qExpLinear P k).map_smul c ⟨g, ModularForms_le_holomorphic k (K1 𝔫) hg⟩)

private theorem absNorm_map_ratEquiv (J : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (J.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) = Ideal.absNorm J := by
  simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv J
    (J.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) Rat.ringOfIntegersEquiv rfl).toEquiv).symm

private theorem ideal_span_absNorm_eq_self_rat (J : Ideal (𝓞 ℚ)) :
    Ideal.span {(Ideal.absNorm J : 𝓞 ℚ)} = J := by
  have h := Int.ideal_span_absNorm_eq_self (J.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ))
  rw [absNorm_map_ratEquiv] at h
  have h' := congrArg (Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)) h
  simpa [Ideal.map_span, Ideal.map_map] using h'

private theorem prime_absNorm_asIdeal_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  have hne : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have hsp : (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).IsPrime := by
    have hp : (v.asIdeal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)).IsPrime :=
      Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
    rwa [← Int.ideal_span_absNorm_eq_self (v.asIdeal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)),
      absNorm_map_ratEquiv] at hp
  exact Nat.prime_iff_prime_int.mpr
    ((Ideal.span_singleton_prime (by exact_mod_cast hne)).mp hsp)

private theorem natCast_mem_asIdeal_iff_rat (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ}
    (hn : n ≠ 0) : (n : 𝓞 ℚ) ∈ v.asIdeal ↔ Ideal.absNorm v.asIdeal ∣ n := by
  rw [← mem_ratModulus_support_iff (hn := hn), mem_support_rat_iff,
    absNorm_ratModulus_finitePart]

private theorem spanNat0_mul_primeIdeal0 {a : ℕ} (ha : a ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ)) :
    spanNat0 a ha * primeIdeal0 v =
      spanNat0 (Ideal.absNorm v.asIdeal * a)
        (mul_ne_zero (prime_absNorm_asIdeal_rat v).ne_zero ha) := by
  apply Subtype.ext
  change Ideal.span {(a : 𝓞 ℚ)} * v.asIdeal =
    Ideal.span {((Ideal.absNorm v.asIdeal * a : ℕ) : 𝓞 ℚ)}
  conv_lhs => rw [← ideal_span_absNorm_eq_self_rat v.asIdeal]
  rw [Ideal.span_singleton_mul_span_singleton, mul_comm (a : 𝓞 ℚ), Nat.cast_mul]

theorem isRatHeckeSeq_ratCoeff {k : ℕ} (hk : 1 ≤ k) (P : PolarizationData ℚ)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) {O' : Type*} [CommRing O'] (ι : O' →+* ℂ)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a : HeightOneSpectrum (𝓞 ℚ) → O') {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hT : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) g = ι (a v) • g) :
    IsRatHeckeSeq k 𝔫 ι ψ a (ratCoeff P (k : ℤ) g) := by
  classical
  intro v hvn m
  by_cases hm : m = 0
  · subst hm
    simp [ratCoeff]
  have hq : Ideal.absNorm v.asIdeal ≠ 0 := (prime_absNorm_asIdeal_rat v).ne_zero
  have hqm : Ideal.absNorm v.asIdeal * m ≠ 0 := mul_ne_zero hq hm
  let 𝔪 := spanNat0 m hm
  have hqT := congrArg (fun q : QExpansion ℚ ℂ ↦ q.coeff 𝔪)
    (qExp_heckeT P (by exact_mod_cast hk) (primeIdeal0_isPrime v) hg.1)
  rw [hT v hvn, qExp_smul_coeff P hg.1.1 (ι (a v)) 𝔪] at hqT
  change ι (a v) * (qExp P (k : ℤ) g).coeff 𝔪 =
      (qExp P (k : ℤ) g).coeff (𝔪 * primeIdeal0 v) +
        if (primeIdeal0 v).1 ∣ 𝔪.1 then
          charOnIdeal ((Units.map ι.toMonoidHom).comp ψ) (primeIdeal0 v).1 *
            (Ideal.absNorm (primeIdeal0 v).1 : ℂ) ^ ((k : ℤ) - 1).toNat *
            (qExp P (k : ℤ) g).coeff (idealDiv 𝔪 (primeIdeal0 v))
        else 0 at hqT
  have hdvd : (primeIdeal0 v).1 ∣ 𝔪.1 ↔ Ideal.absNorm v.asIdeal ∣ m :=
    Ideal.dvd_span_singleton.trans (natCast_mem_asIdeal_iff_rat v hm)
  have htoNat : ((k : ℤ) - 1).toNat = k - 1 := by omega
  by_cases hdiv : Ideal.absNorm v.asIdeal ∣ m
  · have hdiv' : (primeIdeal0 v).1 ∣ 𝔪.1 := hdvd.mpr hdiv
    simp only [hdiv', ↓reduceIte] at hqT
    rw [ratCoeff_eq P g hqm, ratCoeff_eq P g hm, ← spanNat0_mul_primeIdeal0 hm v, hqT]
    simp only [hdiv, ↓reduceIte]
    obtain ⟨d, hd⟩ := hdiv
    have hd0 : d ≠ 0 := fun h0 ↦ hm (by simp [hd, h0])
    have hmul : 𝔪 = primeIdeal0 v * spanNat0 d hd0 := by
      rw [mul_comm, spanNat0_mul_primeIdeal0 hd0 v]
      exact Subtype.ext (by simp [𝔪, spanNat0, ← hd])
    have hdiv_eq : idealDiv 𝔪 (primeIdeal0 v) = spanNat0 d hd0 := by
      rw [hmul, idealDiv_mul_left]
    have hmq : m / Ideal.absNorm v.asIdeal = d := by
      rw [hd, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
    rw [hdiv_eq, hmq, ratCoeff_eq P g hd0, primeIdeal0_val, htoNat, charOnIdeal_map]
  · have hdiv' : ¬ (primeIdeal0 v).1 ∣ 𝔪.1 := mt hdvd.mp hdiv
    simp only [hdiv', ↓reduceIte] at hqT
    rw [ratCoeff_eq P g hqm, ratCoeff_eq P g hm, ← spanNat0_mul_primeIdeal0 hm v, hqT]
    simp only [hdiv, ↓reduceIte]
    rfl

theorem ratCoeff_mul_of_heckeU {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ.Prime) (P : PolarizationData ℚ)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 χ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) (hvd : v.asIdeal ∣ 𝔫.1) (c : ℂ)
    (hU : heckeU (k : ℤ) 𝔫 (primeIdeal0 v) g = c • g) (m : ℕ) :
    ratCoeff P (k : ℤ) g (ℓ * m) = c * ratCoeff P (k : ℤ) g m := by
  let _ := hk
  by_cases hm : m = 0
  · subst hm
    simp [ratCoeff]
  have hvnorm : Ideal.absNorm v.asIdeal = ℓ :=
    (Nat.prime_dvd_prime_iff_eq (prime_absNorm_asIdeal_rat v) hℓ).mp
      ((natCast_mem_asIdeal_iff_rat v hℓ.ne_zero).mp hv)
  have hℓm : ℓ * m ≠ 0 := mul_ne_zero hℓ.ne_zero hm
  let 𝔪 := spanNat0 m hm
  have hqU := congrArg (fun q : QExpansion ℚ ℂ ↦ q.coeff 𝔪)
    (qExp_heckeU_of_dvd P (primeIdeal0_isPrime v) hvd hg.1.1)
  rw [hU, qExp_smul_coeff P hg.1.1 c 𝔪] at hqU
  change c * (qExp P (k : ℤ) g).coeff 𝔪 = (qExp P (k : ℤ) g).coeff (𝔪 * primeIdeal0 v) at hqU
  have hsp := spanNat0_mul_primeIdeal0 hm v
  simp only [hvnorm] at hsp
  rw [ratCoeff_eq P g hℓm, ratCoeff_eq P g hm, ← hsp, ← hqU]

end Lib.HilbertGalois.Rational
