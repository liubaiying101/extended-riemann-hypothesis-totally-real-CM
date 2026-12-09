module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.RingTheory.TotallySplit

/-!
# Shifting an `𝔫`-smooth coefficient to the first coefficient

For `f ∈ S_k(𝔫, χ)` over `ℚ` and `n > 0` supported on primes `p ∣ N 𝔫`, applying `U_p = heckeT k 𝔫 (p)`
once for each prime factor `p` of `n` (with multiplicity) gives `g ∈ S_k(𝔫, χ)` with
`ratCoeff g 1 = ratCoeff f n` (`qExp_heckeT` with `χ(p) = 0`: `c_{U_p g}(m) = c_g(p m)`), and `g`
inherits every Hecke eigen-relation of `f` (`heckeT_comm_on_ModularFormsChar`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

theorem exists_eigen_ratCoeff_one {k : ℕ} (hk : 1 ≤ k) (P : PolarizationData ℚ)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {f : AdelicFn ℚ}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 χ) {n : ℕ} (hn : 0 < n)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Ideal.absNorm 𝔫.1) :
    ∃ g ∈ CuspFormsChar (k : ℤ) 𝔫 χ, ratCoeff P (k : ℤ) g 1 = ratCoeff P (k : ℤ) f n ∧
      ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (c : ℂ),
        heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = c • f →
          heckeT (k : ℤ) 𝔫 (primeIdeal0 v) g = c • g := by
  suffices h : ∀ (n : ℕ) (f : AdelicFn ℚ), f ∈ CuspFormsChar (k : ℤ) 𝔫 χ → 0 < n →
      (∀ p : ℕ, p.Prime → p ∣ n → p ∣ Ideal.absNorm 𝔫.1) →
      ∃ g ∈ CuspFormsChar (k : ℤ) 𝔫 χ, ratCoeff P (k : ℤ) g 1 = ratCoeff P (k : ℤ) f n ∧
        ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (c : ℂ),
          heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = c • f →
            heckeT (k : ℤ) 𝔫 (primeIdeal0 v) g = c • g from
    h n f hf hn hsmooth
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f hf hm hsm
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨f, hf, rfl, fun _ _ h ↦ h⟩
    · obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd hm1
      have hr_pos : 0 < r := Nat.pos_of_mul_pos_left hm
      have hr_lt : r < p * r := lt_mul_of_one_lt_left hr_pos hp.one_lt
      have hp_dvd : p ∣ Ideal.absNorm 𝔫.1 := hsm p hp (dvd_mul_right p r)
      have hv_prime : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := by
        have hI : Ideal.span {(p : 𝓞 ℚ)} =
            Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(p : ℤ)}) := by
          ext x
          rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
            ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast]
          rfl
        have hpZ : (Ideal.span {(p : ℤ)}).IsPrime :=
          (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
            (Nat.prime_iff_prime_int.mp hp)
        exact hI ▸ hpZ.comap _
      let v : HeightOneSpectrum (𝓞 ℚ) :=
        ⟨Ideal.span {(p : 𝓞 ℚ)}, hv_prime, by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero⟩
      have hv_dvd : v.asIdeal ∣ 𝔫.1 := by
        rw [Ideal.dvd_iff_le]
        let J := Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) 𝔫.1
        let a : ℤ := Submodule.IsPrincipal.generator J
        have ha : Ideal.span {a} = J := Ideal.span_singleton_generator J
        have hnorm : Ideal.absNorm 𝔫.1 = a.natAbs := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
            Nat.card_congr (Ideal.quotientEquiv 𝔫.1 J Rat.ringOfIntegersEquiv rfl).toEquiv,
            ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← ha, Ideal.absNorm_span_singleton]
          simp
        have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (hnorm ▸ hp_dvd)
        intro x hx
        have hxJ : Rat.ringOfIntegersEquiv x ∈ J := Ideal.mem_map_of_mem _ hx
        rw [← ha, Ideal.mem_span_singleton] at hxJ
        change x ∈ Ideal.span {(p : 𝓞 ℚ)}
        rw [Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast]
        exact hpa.trans hxJ
      let f' := heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f
      have hf' : f' ∈ CuspFormsChar (k : ℤ) 𝔫 χ := heckeT_mem_CuspFormsChar hf
      have hchar : charOnIdeal χ (primeIdeal0 v).1 = 0 :=
        charOnIdeal_eq_zero_of_not_coprime χ
          (not_mem_integralIdealsPrimeTo_of_dvd (primeIdeal0_isPrime v) hv_dvd)
      have hcoeff : ratCoeff P (k : ℤ) f' r = ratCoeff P (k : ℤ) f (p * r) := by
        have hq := qExp_heckeT P (by exact_mod_cast hk) (𝔮 := primeIdeal0 v) v.isPrime hf.1
        have hr0 : (⟨Ideal.span {(r : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
            rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
            exact_mod_cast hr_pos.ne')⟩ : (Ideal (𝓞 ℚ))⁰) * primeIdeal0 v =
            ⟨Ideal.span {((p * r : ℕ) : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
              rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
              exact_mod_cast hm.ne')⟩ := by
          ext1
          change Ideal.span {(r : 𝓞 ℚ)} * Ideal.span {(p : 𝓞 ℚ)} =
            Ideal.span {((p * r : ℕ) : 𝓞 ℚ)}
          rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← Nat.cast_mul]
        have hcoeff_eq := congrArg (fun c ↦ c.coeff ⟨Ideal.span {(r : 𝓞 ℚ)},
          mem_nonZeroDivisors_of_ne_zero (by
            rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
            exact_mod_cast hr_pos.ne')⟩) hq
        simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hchar, zero_mul,
          ite_self, add_zero, hr0] at hcoeff_eq
        simpa [ratCoeff, QExpansion.coeff, hr_pos.ne', hm.ne', f'] using hcoeff_eq
      have heig : ∀ (w : HeightOneSpectrum (𝓞 ℚ)) (c : ℂ),
          heckeT (k : ℤ) 𝔫 (primeIdeal0 w) f = c • f →
            heckeT (k : ℤ) 𝔫 (primeIdeal0 w) f' = c • f' := by
        intro w c hw
        dsimp [f']
        rw [heckeT_comm_on_ModularFormsChar w.isPrime v.isPrime hf.1, hw, map_smul]
      obtain ⟨g, hg, hg1, hgeig⟩ :=
        ih r hr_lt f' hf' hr_pos (fun q hq hqr ↦ hsm q hq (dvd_mul_of_dvd_right hqr p))
      exact ⟨g, hg, hg1.trans hcoeff, fun w c hw ↦ hgeig w c (heig w c hw)⟩

end Lib.HilbertGalois.Rational
