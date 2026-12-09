module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.Order.Interval.Finset.Box

/-!
# A nonzero `𝔫`-smooth coefficient of a rational Hecke eigenform

If `0 ≠ f ∈ S_k(𝔫, χ)` over `ℚ` is a `T_q`-eigenform for all `q ∤ 𝔫`, then some coefficient
`ratCoeff P k f n` with `n > 0` supported on primes dividing `N 𝔫` is nonzero.

Proof idea: `qExp` is injective on `M_k(K₁(𝔫))` (`qExp_injOn`) and constant terms of cusp forms vanish
(`const_eq_zero_of_mem_CuspForms`), so some `c(𝔪) ≠ 0`; by `qExp_heckeT` the `T_q`-recursion gives
`c(n m) = λ(m) c(n)` for `m` prime to `N 𝔫`, so the `N 𝔫`-smooth part `n` of `𝔪 = (n m)` has
`c(n) ≠ 0`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

theorem exists_ratCoeff_ne_zero_smooth {k : ℕ} (hk : 1 ≤ k) (P : PolarizationData ℚ)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {f : AdelicFn ℚ}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 χ) (hf0 : f ≠ 0) (lam : HeightOneSpectrum (𝓞 ℚ) → ℂ)
    (hT : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = lam v • f) :
    ∃ n : ℕ, 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ Ideal.absNorm 𝔫.1) ∧
      ratCoeff P (k : ℤ) f n ≠ 0 := by
  classical
  have hfM : f ∈ ModularForms (k : ℤ) (K1 𝔫) :=
    ModularFormsChar_le (k : ℤ) 𝔫 χ (CuspFormsChar_le_ModularFormsChar (k : ℤ) 𝔫 χ hf)
  have hq_ne : qExp P (k : ℤ) f ≠ 0 := by
    intro hq0
    apply hf0
    refine qExp_injOn P (k : ℤ) 𝔫 hfM (ModularForms (k : ℤ) (K1 𝔫)).zero_mem ?_
    simpa [qExpLinear] using hq0.trans ((qExpLinear P (k : ℤ)).map_zero.symm)
  have hconst : ∀ cl : NarrowClassGroup ℚ, (qExp P (k : ℤ) f).const cl = 0 :=
    const_eq_zero_of_mem_CuspForms P (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 χ hf)
  obtain ⟨𝔪, hm_ne⟩ : ∃ 𝔪 : (Ideal (𝓞 ℚ))⁰, (qExp P (k : ℤ) f).coeff 𝔪 ≠ 0 := by
    by_contra! hcoeff
    apply hq_ne
    ext x
    · exact hcoeff x
    · exact hconst x
  have hspan_nat : ∀ 𝔞 : (Ideal (𝓞 ℚ))⁰,
      ∃ n : ℕ, 0 < n ∧ Ideal.span {(n : 𝓞 ℚ)} = 𝔞.1 := by
    intro 𝔞
    let I : Ideal ℤ := 𝔞.1.map Rat.ringOfIntegersEquiv.toRingHom
    let g : ℤ := Submodule.IsPrincipal.generator I
    have hg_span : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
    have hg_nat : Ideal.span {(g.natAbs : ℤ)} = I := by
      rw [Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g).symm, hg_span]
    have hmap_back : I.map Rat.ringOfIntegersEquiv.symm.toRingHom = 𝔞.1 := by
      rw [Ideal.map_map]
      have hid : Rat.ringOfIntegersEquiv.symm.toRingHom.comp Rat.ringOfIntegersEquiv.toRingHom =
          RingHom.id (𝓞 ℚ) := by ext x; simp
      rw [hid, Ideal.map_id]
    have hspan_eq : Ideal.span {(g.natAbs : 𝓞 ℚ)} = 𝔞.1 := by
      calc Ideal.span {(g.natAbs : 𝓞 ℚ)}
          = (Ideal.span {(g.natAbs : ℤ)}).map Rat.ringOfIntegersEquiv.symm.toRingHom := by
            rw [Ideal.map_span, Set.image_singleton, map_natCast]
        _ = 𝔞.1 := by rw [hg_nat, hmap_back]
    have hn0 : g.natAbs ≠ 0 := by
      intro h0
      apply nonZeroDivisors.ne_zero 𝔞.2
      rw [Ideal.zero_eq_bot, ← hspan_eq, h0, Nat.cast_zero, Ideal.span_singleton_eq_bot]
    exact ⟨g.natAbs, Nat.pos_of_ne_zero hn0, hspan_eq⟩
  obtain ⟨n₀, hn₀_pos, hn₀_eq⟩ := hspan_nat 𝔪
  have h_ex : ∃ n : ℕ, 0 < n ∧ ratCoeff P (k : ℤ) f n ≠ 0 := by
    refine ⟨n₀, hn₀_pos, ?_⟩
    have hm_eq : (⟨Ideal.span {(n₀ : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn₀_pos.ne')⟩ :
        (Ideal (𝓞 ℚ))⁰) = 𝔪 := Subtype.ext hn₀_eq
    simpa [ratCoeff, hn₀_pos.ne', hm_eq] using hm_ne
  let n := Nat.find h_ex
  have hn_spec : 0 < n ∧ ratCoeff P (k : ℤ) f n ≠ 0 := Nat.find_spec h_ex
  have hn_min : ∀ m : ℕ, 0 < m → m < n → ratCoeff P (k : ℤ) f m = 0 := fun m hm0 hmn ↦ by
    by_contra hne
    exact Nat.find_min h_ex hmn ⟨hm0, hne⟩
  refine ⟨n, hn_spec.1, fun q hq hqn ↦ ?_, hn_spec.2⟩
  by_contra hqN
  have hq_prime_O : Prime (q : 𝓞 ℚ) := by
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    refine ⟨by exact_mod_cast hq.ne_zero, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · exact hq_int.not_isUnit (by simpa using hu.map Rat.ringOfIntegersEquiv.toRingHom)
    · have hd : (q : ℤ) ∣ Rat.ringOfIntegersEquiv a * Rat.ringOfIntegersEquiv b := by
        simpa [← map_mul] using map_dvd Rat.ringOfIntegersEquiv.toRingHom hab
      rcases hq_int.dvd_or_dvd hd with ha | hb
      · left
        have h1 := map_dvd Rat.ringOfIntegersEquiv.symm.toRingHom ha
        rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast,
          RingEquiv.symm_apply_apply] at h1
      · right
        have h1 := map_dvd Rat.ringOfIntegersEquiv.symm.toRingHom hb
        rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast,
          RingEquiv.symm_apply_apply] at h1
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {(q : 𝓞 ℚ)}, Ideal.span_singleton_prime hq_prime_O.ne_zero |>.mpr hq_prime_O, by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hq_prime_O.ne_zero⟩
  have hv_absNorm : Ideal.absNorm v.asIdeal = q := by
    have : NeZero q := ⟨hq.ne_zero⟩
    let e : 𝓞 ℚ ⧸ Ideal.span {(q : 𝓞 ℚ)} ≃+* ZMod q :=
      (Ideal.quotientEquiv _ (Ideal.span {(q : ℤ)}) Rat.ringOfIntegersEquiv (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
        (Int.quotientSpanNatEquivZMod q)
    change Ideal.absNorm (Ideal.span {(q : 𝓞 ℚ)}) = q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have hvn : ¬ v.asIdeal ∣ 𝔫.1 := by
    intro hdiv
    apply hqN
    rw [← hv_absNorm]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdiv)
  have hTv : qExp P (k : ℤ) (heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f) =
      lam v • qExp P (k : ℤ) f := by
    rw [hT v hvn]
    exact (qExpLinear P (k : ℤ)).map_smul (lam v)
      ⟨f, ModularForms_le_holomorphic (k : ℤ) (K1 𝔫) hfM⟩
  have hq_exp : qExp P (k : ℤ) (heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f) =
      heckeQ (k : ℤ) 𝔫 χ (primeIdeal0 v) (qExp P (k : ℤ) f) :=
    qExp_heckeT P (by exact_mod_cast hk) v.isPrime
      (CuspFormsChar_le_ModularFormsChar (k : ℤ) 𝔫 χ hf)
  have hEq := hTv.symm.trans hq_exp
  let m := n / q
  have hmq : m * q = n := Nat.div_mul_cancel hqn
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmq
    exact hn_spec.1.ne' hmq.symm
  have hm_lt : m < n := Nat.div_lt_self hn_spec.1 hq.one_lt
  let 𝔪₀ : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(m : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hm_pos.ne')⟩
  have hcoeff_eq := congrArg (fun c : QExpansion ℚ ℂ ↦ c.coeff 𝔪₀) hEq
  have hlhs : (lam v • qExp P (k : ℤ) f).coeff 𝔪₀ = 0 := by
    have hm_zero : ratCoeff P (k : ℤ) f m = 0 := hn_min m hm_pos hm_lt
    have hm_coeff : (qExp P (k : ℤ) f).coeff 𝔪₀ = 0 := by
      simpa [ratCoeff, hm_pos.ne', 𝔪₀] using hm_zero
    change lam v * (qExp P (k : ℤ) f).coeff 𝔪₀ = 0
    rw [hm_coeff, mul_zero]
  have hmul_id : 𝔪₀ * primeIdeal0 v =
      ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn_spec.1.ne')⟩ := by
    ext x
    simp only [Submonoid.coe_mul, primeIdeal0_val, 𝔪₀, v, Ideal.span_singleton_mul_span_singleton,
      ← Nat.cast_mul, hmq]
  have hrhs_first : (qExp P (k : ℤ) f).coeff (𝔪₀ * primeIdeal0 v) = ratCoeff P (k : ℤ) f n := by
    simp [ratCoeff, hn_spec.1.ne', hmul_id]
  have hrhs_second : (if (primeIdeal0 v).1 ∣ 𝔪₀.1 then
      charOnIdeal χ (primeIdeal0 v).1 * (Ideal.absNorm (primeIdeal0 v).1 : ℂ) ^ ((k : ℤ) - 1).toNat *
        (qExp P (k : ℤ) f).coeff (idealDiv 𝔪₀ (primeIdeal0 v)) else 0) = 0 := by
    split_ifs with hdvd
    · have hqm : q ∣ m := by
        rw [primeIdeal0_val] at hdvd
        change Ideal.span {(q : 𝓞 ℚ)} ∣ Ideal.span {(m : 𝓞 ℚ)} at hdvd
        rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvd
        have hdvd_int : (q : ℤ) ∣ (m : ℤ) := by
          simpa only [map_natCast] using map_dvd Rat.ringOfIntegersEquiv.toRingHom hdvd
        exact Int.ofNat_dvd.mp hdvd_int
      let m' := m / q
      have hm'q : m' * q = m := Nat.div_mul_cancel hqm
      have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hm'q
        exact hm_pos.ne' hm'q.symm
      have hm'_lt : m' < n := (Nat.div_lt_self hm_pos hq.one_lt).trans hm_lt
      let 𝔪' : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(m' : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hm'_pos.ne')⟩
      have hdiv_eq : idealDiv 𝔪₀ (primeIdeal0 v) = 𝔪' := by
        have hmul' : 𝔪' * primeIdeal0 v = 𝔪₀ := by
          ext x
          simp only [Submonoid.coe_mul, primeIdeal0_val, 𝔪', 𝔪₀, v,
            Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, hm'q]
        rw [← hmul', idealDiv_mul_right]
      have hm'_zero : ratCoeff P (k : ℤ) f m' = 0 := hn_min m' hm'_pos hm'_lt
      have hm'_coeff : (qExp P (k : ℤ) f).coeff (idealDiv 𝔪₀ (primeIdeal0 v)) = 0 := by
        rw [hdiv_eq]
        simpa [ratCoeff, hm'_pos.ne', 𝔪'] using hm'_zero
      simp [hm'_coeff]
    · rfl
  have hrhs : (heckeQ (k : ℤ) 𝔫 χ (primeIdeal0 v) (qExp P (k : ℤ) f)).coeff 𝔪₀ =
      ratCoeff P (k : ℤ) f n := by
    change (qExp P (k : ℤ) f).coeff (𝔪₀ * primeIdeal0 v) + _ = _
    rw [hrhs_first, hrhs_second, add_zero]
  rw [hlhs, hrhs] at hcoeff_eq
  exact hn_spec.2 hcoeff_eq.symm

end Lib.HilbertGalois.Rational
