module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Tactic.Lemma

/-!
# Admissible Narrow Moduli and Canonical HMF Characters

Provides the exact-support admissible narrow modulus `𝔠` for an abelian extension `H / F`
unramified outside a finite set `S` of finite primes of `F`, together with the identification of
`canonicalHMFChar` / `wkChar` with `diamondChar` at unramified primes and basic prime-norm
coprimality lemmas.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section Conductor

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Every prime `p` has at least one prime ideal of `𝓞 F` lying above it.

Proof sketch: `Ideal.span {(p : 𝓞 F)} ≠ ⊤` (its `absNorm` is `p ^ [F : ℚ] > 1`), so pick a
maximal ideal `M ≥ Ideal.span {(p : 𝓞 F)}` via `Ideal.exists_le_maximal`; `M ≠ ⊥` since `p ≠ 0`,
giving `v ∈ primesDividing F p`. -/
theorem primesDividing_nonempty (p : ℕ) [Fact p.Prime] :
    (primesDividing F p).Nonempty := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hsp_ne_bot : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hp
  have hnorm : 1 < Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
    exact one_lt_pow₀ (Fact.out : p.Prime).one_lt Module.finrank_pos.ne'
  have hsp_ne_top : Ideal.span {(p : 𝓞 F)} ≠ ⊤ :=
    Ideal.absNorm_eq_one_iff.not.mp hnorm.ne'
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) hsp_ne_top
  have hM_ne_bot : M ≠ ⊥ := fun h ↦ hsp_ne_bot (le_bot_iff.mp (hle.trans h.le))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hMmax.isPrime, hM_ne_bot⟩
  exact ⟨v, mem_primesDividing.mpr ((Ideal.span_singleton_le_iff_mem M).mp hle)⟩

section
open scoped AdicCompletionExtension

private lemma notMem_abelianConductor_of_isUnramifiedIn [IsAbelianGalois F H]
    {v : HeightOneSpectrum (𝓞 F)} (hur : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    ¬ v.asIdeal ∣ (abelianConductor F H).finitePart := by
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQlo
  have : Finite (𝓞 H ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have : IsAbelianGalois (v.adicCompletion F) (w.adicCompletion H) :=
    HeightOneSpectrum.isAbelianGalois_adicCompletion v w
  have hc : (abelianConductor F H).exponent v = 0 := by
    rw [exponent_abelianConductor v w, conductorExponent_eq_zero_iff,
      TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion]
    exact Ideal.ramificationIdx_eq_one_iff.mpr (hur w.asIdeal hQp hQlo)
  exact fun hcond ↦ (Modulus.mem_support_iff_exponent_ne_zero (abelianConductor F H) v).mp
    ((Modulus.mem_support_iff (abelianConductor F H) v).mpr hcond) hc

end

/-- For any finite set `S` of finite primes of `F` containing all primes ramified in an abelian
extension `H / F`, there exists a nonzero ideal `𝔠` of `𝓞 F` such that `narrowRayModulus 𝔠` is
admissible for `H / F` and `v.asIdeal ∣ 𝔠.1 ↔ v ∈ S`.

Proof sketch: let `𝔠₀ := ⟨(abelianConductor F H).finitePart, ...⟩` and set `𝔠 := 𝔠₀ * prodIdeal S`.
Then `abelianConductor F H ∣ narrowRayModulus 𝔠` (finite parts divide and `narrowRayModulus` carries
all real places), giving `IsAdmissibleModulus` by `isAdmissibleModulus_iff_abelianConductor_dvd`.
If `v.asIdeal ∣ 𝔠.1`, either `v ∈ (abelianConductor F H).support` (hence ramified via
`IsAdmissibleModulus.isUnramifiedAt_of_notMem_support` / `exponent_abelianConductor`, so `v ∈ S` by
`hS_ram`) or `v.asIdeal ∣ (prodIdeal S).1` (`v ∈ S` by `prime_dvd_prodIdeal_iff`). Conversely,
`v ∈ S → v.asIdeal ∣ (prodIdeal S).1 ∣ 𝔠.1`. -/
theorem exists_admissible_modulus_exact [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    ∃ 𝔠 : (Ideal (𝓞 F))⁰,
      IsAdmissibleModulus F H (narrowRayModulus 𝔠) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 ↔ v ∈ S := by
  let 𝔠₀ : (Ideal (𝓞 F))⁰ :=
    ⟨(abelianConductor F H).finitePart,
      mem_nonZeroDivisors_of_ne_zero (abelianConductor F H).finitePart_ne_zero⟩
  let 𝔠 : (Ideal (𝓞 F))⁰ := 𝔠₀ * prodIdeal S
  refine ⟨𝔠, ?_, fun v ↦ ⟨fun h ↦ ?_, fun hv ↦ ?_⟩⟩
  · refine (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr ?_
    refine Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, fun w _ ↦ mem_narrowModulus_infinitePart w⟩
  · rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le,
      ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le] at h
    rcases h with hcond | hprod
    · by_contra hvS
      exact notMem_abelianConductor_of_isUnramifiedIn (hS_ram v hvS) hcond
    · exact prime_dvd_prodIdeal_iff.mp hprod
  · exact dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hv) 𝔠₀.1

/-- At a prime `v` not dividing `𝔠`, `charOnIdeal (canonicalHMFChar hadm A) v.asIdeal` equals the
diamond character `diamondChar F H A v = [Frob_v]`.

Proof sketch: since `¬ v.asIdeal ∣ 𝔠.1`, `v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔠)`.
Unfold `charOnIdeal`, `canonicalHMFChar`, and `diamondChar`; use `rayClassQuotient_primeIdeleClass`
and `rayClassArtinMap_rayClassQuotient` to identify
`rayClassArtinMap (narrowRayModulus 𝔠) hadm (idealClass _ ⟨v.asIdeal, _⟩) = galFrob F H v`. -/
theorem charOnIdeal_canonicalHMFChar [IsAbelianGalois F H] {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (A : Type) [CommRing A] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) A]
    {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔠.1) :
    charOnIdeal (canonicalHMFChar hadm A) v.asIdeal = diamondChar F H A v := by
  classical
  have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔠) := by
    refine Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, ?_⟩)
    intro w hw hdvd
    have hwv : w = v :=
      HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm
    exact hv ((Modulus.mem_support_iff (narrowRayModulus 𝔠) v).mp (hwv ▸ hw))
  let I : idealsPrimeTo (narrowRayModulus 𝔠) :=
    TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔠).support
      ⟨v.asIdeal, hv_mem⟩
  have hI : ((I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) :=
    TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (narrowRayModulus 𝔠).support
      ⟨v.asIdeal, hv_mem⟩
  have hart : rayClassArtinMap (narrowRayModulus 𝔠) hadm
      (idealClass (narrowRayModulus 𝔠) ⟨v.asIdeal, hv_mem⟩) = galFrob F H v := by
    rw [idealClass_apply, ← rayClassQuotient_primeIdeleClass I hI, rayClassArtinMap_rayClassQuotient]
    rfl
  simp only [charOnIdeal, hv_mem, ↓reduceDIte, canonicalHMFChar, diamondChar,
    MonoidHom.comp_apply, Units.coe_map, hart]
  rfl

/-- Compatibility of `charOnIdeal` along `wkChar`: at a prime `v` dividing neither `𝔠`, `T`, nor
`P_dep`, `charOnIdeal (wkChar 𝔠 T P_dep var (canonicalHMFChar hadm A)) v.asIdeal = diamondChar F H A v`.

Proof sketch: apply `charOnIdeal_comp_classMap`, simplify `charDeplete` since `v` does not divide
`wkLevel 𝔠 T P_dep var`, and conclude by `charOnIdeal_canonicalHMFChar`. -/
theorem charOnIdeal_wkChar_eq_diamondChar [IsAbelianGalois F H] {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (A : Type) [CommRing A] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) A]
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (var : WkVariant)
    {v : HeightOneSpectrum (𝓞 F)} (hvc : ¬ v.asIdeal ∣ 𝔠.1) (hvT : v ∉ T) (hvP : v ∉ P_dep) :
    charOnIdeal (wkChar 𝔠 T P_dep var (canonicalHMFChar hadm A)) v.asIdeal =
      diamondChar F H A v := by
  classical
  rw [wkChar, charOnIdeal_comp_classMap]
  have hsupp : ∀ w ∈ (narrowRayModulus (wkLevel 𝔠 T P_dep var)).support, ¬ w.asIdeal ∣ v.asIdeal := by
    intro w hw hdvd
    have hwv : w = v :=
      HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm
    have hvdvd : v.asIdeal ∣ (wkLevel 𝔠 T P_dep var).1 :=
      (Modulus.mem_support_iff (narrowRayModulus (wkLevel 𝔠 T P_dep var)) v).mp (hwv ▸ hw)
    cases var <;>
      simp only [wkLevel, Submonoid.coe_mul, Ideal.dvd_iff_le] at hvdvd <;>
      simp only [v.isPrime.mul_le, ← Ideal.dvd_iff_le] at hvdvd
    · rcases hvdvd with h | h
      · exact hvc h
      · exact hvT (prime_dvd_prodIdeal_iff.mp h)
    · rcases hvdvd with (h | h) | h
      · exact hvc h
      · exact hvT (prime_dvd_prodIdeal_iff.mp h)
      · exact hvP (prime_dvd_prodIdeal_iff.mp h)
    · rcases hvdvd with (h | h) | h
      · exact hvc h
      · exact hvT (prime_dvd_prodIdeal_iff.mp h)
      · exact hvP (prime_dvd_prodIdeal_iff.mp h)
    · rcases hvdvd with h | h
      · exact hvc h
      · exact hvT (prime_dvd_prodIdeal_iff.mp h)
  rw [charDeplete]
  split_ifs with h
  · exact charOnIdeal_canonicalHMFChar hadm A hvc
  · exact absurd hsupp h

/-- If `(p : 𝓞 F) ∉ v.asIdeal` for a prime `p`, then `Ideal.absNorm v.asIdeal` is coprime to `p`.

Proof sketch: by `Nat.Prime.coprime_iff_not_dvd`, if `p ∣ Ideal.absNorm v.asIdeal`, then `p`
divides the cardinality of the finite field `𝓞 F ⧸ v.asIdeal`, forcing `p = 0` in `𝓞 F ⧸ v.asIdeal`,
i.e. `(p : 𝓞 F) ∈ v.asIdeal`. -/
theorem coprime_absNorm_of_notMem_prime {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)}
    (hv : (p : 𝓞 F) ∉ v.asIdeal) :
    Nat.Coprime (Ideal.absNorm v.asIdeal) p := by
  refine Nat.coprime_comm.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hdvd ↦ hv ?_)
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hx0 : x ≠ 0 := fun h0 ↦ by
    rw [h0, addOrderOf_zero] at hx
    exact (Fact.out : p.Prime).ne_one hx.symm
  have hpx : Ideal.Quotient.mk v.asIdeal (p : 𝓞 F) * x = 0 := by
    rw [map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have : v.asIdeal.IsPrime := v.isPrime
  rcases mul_eq_zero.mp hpx with hp0 | hx0'
  · exact Ideal.Quotient.eq_zero_iff_mem.mp hp0
  · exact absurd hx0' hx0

/-- If `(p : 𝓞 F) ∈ v.asIdeal` for a prime `p`, then `p ∣ Ideal.absNorm v.asIdeal`.

Proof sketch: `v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}`, so `Ideal.absNorm v.asIdeal ∣ p ^ [F : ℚ]`;
since `v.asIdeal ≠ ⊤`, `1 < Ideal.absNorm v.asIdeal`, so the prime `p` must divide it. -/
theorem dvd_absNorm_of_mem_prime {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)}
    (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    p ∣ Ideal.absNorm v.asIdeal := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℚ F := by
    calc Ideal.absNorm v.asIdeal
        ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) :=
          Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hv)
      _ = p ^ Module.finrank ℚ F := by
          rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
  have h1 : 1 < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
    omega
  have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk; omega
  rw [hk]
  exact dvd_pow_self p hk0

end Conductor

end Lib.BrumerStark
