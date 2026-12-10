module

public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.QuadPrimeTrichotomy
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank

/-!
# Odd narrow class number of `ℚ(√d)` (`d` prime, `d ≡ 1 mod 8`) and ideal-norm identities

* `exists_inv_sq_eq_narrowClass` & `narrowClass_inv_sq_bijective`: via TauCeti's genus-theory bound
  `narrowTwoRank_le_ncard_ramifiedPrimes_sub_one` (`ramifiedPrimes K_d = {d}`, so `2-rank = 0`),
  `c ↦ c⁻¹ ^ 2` is bijective on `NarrowClassGroup (realQuadField d)`.
* `legendreSym_absNorm_eq_one`: `(N(𝔟) / d) = +1` for every integral ideal `𝔟` coprime to `d`.
* `exists_prime_above_d`: existence of a height-one prime `wd` above `d`.
* `mul_conjIdeal_eq_span_absNorm`: `𝔟 · 𝔟' = (N(𝔟))` in `𝓞 (realQuadField d)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
  Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma minpoly_realQuadSqrtInt {d : ℕ} (hd : d.Prime) :
    minpoly ℤ (realQuadSqrtInt d) = X ^ 2 - C (d : ℤ) := by
  have hsq : realQuadSqrtInt d ^ 2 = (d : 𝓞 (realQuadField d)) :=
    Subtype.ext (Subtype.ext (realQuadSqrt_sq d))
  have hroot : aeval (realQuadSqrtInt d) (X ^ 2 - C (d : ℤ)) = 0 := by
    simp [map_sub, map_pow, aeval_X, hsq]
  have hint : IsIntegral ℤ (realQuadSqrtInt d) := RingOfIntegers.isIntegral _
  have hnotmem : realQuadSqrtInt d ∉ (algebraMap ℤ (𝓞 (realQuadField d))).range := by
    rintro ⟨n, hn⟩
    have hn' : (n : 𝓞 (realQuadField d)) = realQuadSqrtInt d := by simpa [eq_intCast] using hn
    have hnsq : (n : ℤ) ^ 2 = (d : ℤ) := by
      apply Int.cast_injective (α := 𝓞 (realQuadField d))
      push_cast
      rw [hn', hsq]
    have hd_sq : IsSquare d := ⟨n.natAbs, by
      have := congrArg Int.natAbs hnsq
      simpa [sq, Int.natAbs_mul] using this.symm⟩
    exact hd.not_isSquare hd_sq
  have h2le : 2 ≤ (minpoly ℤ (realQuadSqrtInt d)).natDegree :=
    (minpoly.two_le_natDegree_iff hint).mpr hnotmem
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_X_pow_sub_C _ two_ne_zero) (minpoly.isIntegrallyClosed_dvd hint hroot)
    (by rw [natDegree_X_pow_sub_C]; exact h2le)).symm

private lemma adjoin_realQuadSqrtInt_eq_top (d : ℕ) :
    Algebra.adjoin ℚ {((realQuadSqrtInt d : 𝓞 (realQuadField d)) : realQuadField d)} = ⊤ := by
  have hint : IsIntegral ℚ (realQuadSqrt d) :=
    ⟨X ^ 2 - C (d : ℚ), monic_X_pow_sub_C _ two_ne_zero, by simp [realQuadSqrt_sq]⟩
  let pb : PowerBasis ℚ (realQuadField d) := IntermediateField.adjoin.powerBasis hint
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, _, rfl⟩ := pb.exists_eq_aeval x
  exact Polynomial.aeval_mem_adjoin_singleton ℚ
    ((realQuadSqrtInt d : 𝓞 (realQuadField d)) : realQuadField d)

/-- For prime `d ≡ 1 (mod 8)`, `NarrowClassGroup (realQuadField d)` has `2`-rank `0`, so every
narrow class is of the form `b⁻¹ ^ 2`. -/
theorem exists_inv_sq_eq_narrowClass {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) :
    ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c := by
  have hd : d.Prime := Fact.out
  have hmin := minpoly_realQuadSqrtInt hd
  have hgen := adjoin_realQuadSqrtInt_eq_top d
  have hsf : Squarefree (d : ℤ) := (Nat.prime_iff_prime_int.mp hd).squarefree
  have hd1 : 1 < (d : ℤ).natAbs := by rw [Int.natAbs_natCast]; exact hd.one_lt
  have hfd : TauCeti.Multiquadratic.fundamentalDiscriminant (d : ℤ) = (d : ℤ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by omega)
  have hram : NumberField.ramifiedPrimes (realQuadField d) = {d} := by
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · intro hp
      have hpp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp
      have hdvd := (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
        hmin hgen hsf hpp).mp hp
      rw [hfd, Int.natCast_dvd_natCast] at hdvd
      exact (Nat.dvd_prime hd).mp hdvd |>.resolve_left hpp.ne_one
    · rintro rfl
      exact (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
        hmin hgen hsf hd).mpr (by rw [hfd])
  have htwo : NumberField.NarrowClassGroup.twoRank (realQuadField d) = 0 := by
    have hle := TauCeti.Multiquadratic.narrowTwoRank_le_ncard_ramifiedPrimes_sub_one
      hmin hgen hsf hd1
    rw [hram, Set.ncard_singleton] at hle
    omega
  have hcard := NumberField.NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank
    (realQuadField d)
  rw [htwo, pow_zero] at hcard
  have hsub : Subsingleton (NumberField.NarrowClassGroup.ElementaryTwoQuotient (realQuadField d)) :=
    Finite.card_le_one_iff_subsingleton.mp hcard.le
  intro c
  have hsq : IsSquare c := (TauCeti.elementaryTwoQuotientMk_eq_zero_iff c).mp (Subsingleton.elim _ 0)
  obtain ⟨a, ha⟩ := hsq
  exact ⟨a⁻¹, by rw [inv_inv, sq, ha]⟩

/-- `c ↦ c⁻¹ ^ 2` is a bijection on `NarrowClassGroup (realQuadField d)` for prime `d ≡ 1 (mod 8)`. -/
theorem narrowClass_inv_sq_bijective {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) :
    Function.Bijective (fun c : NarrowClassGroup (realQuadField d) ↦ c⁻¹ ^ 2) :=
  ⟨Finite.injective_iff_surjective.mpr (exists_inv_sq_eq_narrowClass hd8),
    exists_inv_sq_eq_narrowClass hd8⟩

private lemma legendreSym_prime_absNorm_eq_one {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    {P : Ideal (𝓞 (realQuadField d))} (hPp : P.IsPrime) (hP0 : P ≠ ⊥)
    (hcop : ¬ d ∣ Ideal.absNorm P) :
    legendreSym d (Ideal.absNorm P : ℤ) = 1 := by
  have hd : d.Prime := Fact.out
  have hd2 : d ≠ 2 := by omega
  let w : HeightOneSpectrum (𝓞 (realQuadField d)) := ⟨P, hPp, hP0⟩
  let pZ : Ideal ℤ := P.comap (algebraMap ℤ (𝓞 (realQuadField d)))
  have hpZ_prime : pZ.IsPrime := hPp.comap _
  have hpZ_ne : pZ ≠ ⊥ := by
    intro hbot
    have hmem : (Ideal.absNorm P : ℤ) ∈ pZ := by
      change ((Ideal.absNorm P : ℕ) : 𝓞 (realQuadField d)) ∈ P
      exact P.absNorm_mem
    rw [hbot, Ideal.mem_bot] at hmem
    exact Ideal.absNorm_eq_zero_iff.not.mpr hP0 (by exact_mod_cast hmem)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal pZ
  rw [hg] at hpZ_prime
  let q : ℕ := g.natAbs
  have hg_prime : Prime g :=
    (Ideal.span_singleton_prime (fun h ↦ hpZ_ne (by rw [hg, h]; simp))).mp hpZ_prime
  have hq : q.Prime := Int.prime_iff_natAbs_prime.mp hg_prime
  have : Fact q.Prime := ⟨hq⟩
  have hqw : (q : 𝓞 (realQuadField d)) ∈ w.asIdeal := by
    have hmem : (q : ℤ) ∈ pZ := by
      rw [hg, Ideal.mem_span_singleton]
      exact Int.dvd_natAbs.mpr dvd_rfl
    simpa [pZ, w] using hmem
  have hnorm_q : Ideal.absNorm P = q → legendreSym d (q : ℤ) = 1 := fun hnorm ↦ by
    have hqd : q ≠ d := fun h ↦ hcop (hnorm ▸ h ▸ dvd_rfl)
    by_cases hq2 : q = 2
    · rw [hq2]
      have h2z : ((2 : ℕ) : ZMod d) ≠ 0 := ZMod.prime_ne_zero d 2 hd2
      exact (legendreSym.eq_one_iff' d h2z).mpr ((ZMod.exists_sq_eq_two_iff hd2).mpr (Or.inl hd8))
    · rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := d) (q := q) (by omega) hq2]
      have hdz : ((d : ℕ) : ZMod q) ≠ 0 := ZMod.prime_ne_zero q d hqd
      rw [legendreSym.eq_one_iff' q hdz]
      have : Nontrivial (𝓞 (realQuadField d) ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPp.ne_top
      have hqR : ((q : ℕ) : 𝓞 (realQuadField d) ⧸ P) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
        exact hqw
      have hrc : ringChar (𝓞 (realQuadField d) ⧸ P) = q :=
        ((hq.dvd_iff_eq CharP.ringChar_ne_one).mp (ringChar.dvd hqR)).symm
      have : CharP (𝓞 (realQuadField d) ⧸ P) q := ringChar.of_eq hrc
      let f : ZMod q →+* 𝓞 (realQuadField d) ⧸ P := ZMod.castHom (dvd_refl q) _
      have hfin : Finite (𝓞 (realQuadField d) ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
      let : Fintype (𝓞 (realQuadField d) ⧸ P) := Fintype.ofFinite _
      have hcard : Fintype.card (ZMod q) = Fintype.card (𝓞 (realQuadField d) ⧸ P) := by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, hnorm]
      have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, hcard⟩
      obtain ⟨x, hx⟩ := hbij.2 (Ideal.Quotient.mk P (realQuadSqrtInt d))
      refine ⟨x, ?_⟩
      apply f.injective
      rw [map_mul, hx, ← map_mul, ← sq, show realQuadSqrtInt d ^ 2 = (d : 𝓞 (realQuadField d)) from
        Subtype.ext (Subtype.ext (realQuadSqrt_sq d))]
      simp [f]
  rcases quadPrime_trichotomy hd hq w hqw with
    ⟨_, _, _, hnorm, _⟩ | ⟨_, hnorm⟩ | ⟨_, hnorm⟩
  · exact hnorm.symm ▸ hnorm_q hnorm
  · change Ideal.absNorm P = q ^ 2 at hnorm
    rw [hnorm] at hcop ⊢
    have hq_ndvd : ¬ d ∣ q := fun h ↦ hcop (h.trans (dvd_pow_self q two_ne_zero))
    have hqd : q ≠ d := fun h ↦ hq_ndvd (h ▸ dvd_rfl)
    have hqz : ((q : ℤ) : ZMod d) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero d q hqd.symm
    simpa [Nat.cast_pow] using legendreSym.sq_one' d hqz
  · exact hnorm.symm ▸ hnorm_q hnorm

/-- For prime `d ≡ 1 (mod 8)`, every nonzero integral ideal `𝔟` of `𝓞 K_d` coprime to `d` has
norm a quadratic residue mod `d`: `(N(𝔟) / d) = +1`. -/
theorem legendreSym_absNorm_eq_one {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (hcop : ¬ d ∣ Ideal.absNorm 𝔟.1) :
    legendreSym d (Ideal.absNorm 𝔟.1 : ℤ) = 1 := by
  have h𝔟0 : 𝔟.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔟.2
  let F := UniqueFactorizationMonoid.normalizedFactors 𝔟.1
  have hprod : F.prod = 𝔟.1 := Ideal.prod_normalizedFactors_eq_self h𝔟0
  have hnorm_prod : (Ideal.absNorm 𝔟.1 : ℤ) = (F.map (fun P ↦ (Ideal.absNorm P : ℤ))).prod := by
    conv_lhs => rw [← hprod]
    rw [map_multiset_prod, Nat.cast_multiset_prod, Multiset.map_map]
    rfl
  rw [hnorm_prod, ← legendreSym.hom_apply, map_multiset_prod, Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨P, hPF, rfl⟩ := Multiset.mem_map.mp hx
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPF
  have hPp : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  have hP0 : P ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using hirr.ne_zero
  have hdvd : Ideal.absNorm P ∣ Ideal.absNorm 𝔟.1 :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPF))
  exact legendreSym_prime_absNorm_eq_one hd8 hPp hP0 fun h ↦ hcop (h.trans hdvd)

/-- There exists a height-one prime ideal `wd` of `𝓞 (realQuadField d)` containing `d`. -/
theorem exists_prime_above_d {d : ℕ} [Fact d.Prime] :
    ∃ wd : HeightOneSpectrum (𝓞 (realQuadField d)), (d : 𝓞 (realQuadField d)) ∈ wd.asIdeal := by
  have hd : d.Prime := Fact.out
  let I : Ideal (𝓞 (realQuadField d)) := Ideal.span {(d : 𝓞 (realQuadField d))}
  have hI_bot : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hd.ne_zero
  have hI_top : I ≠ ⊤ := by
    intro htop
    have hu : IsUnit (d : 𝓞 (realQuadField d)) := Ideal.span_singleton_eq_top.mp htop
    have hun : IsUnit (Algebra.norm ℤ (d : 𝓞 (realQuadField d))) := hu.map (Algebra.norm ℤ)
    have hnorm : Algebra.norm ℤ (d : 𝓞 (realQuadField d)) = (d : ℤ) ^ 2 := by
      change Algebra.norm ℤ (algebraMap ℤ (𝓞 (realQuadField d)) (d : ℤ)) = (d : ℤ) ^ 2
      rw [Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd]
    rw [hnorm, isUnit_pow_iff two_ne_zero] at hun
    rcases Int.isUnit_iff.mp hun with h1 | h1 <;> exact hd.ne_one (by omega)
  obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_top
  exact ⟨⟨M, hM_max.isPrime, fun h ↦ hI_bot (le_bot_iff.mp (hIM.trans h.le))⟩,
    hIM (Ideal.subset_span rfl)⟩

/-- Product of an integral ideal with its Galois conjugate: `𝔟 · 𝔟' = (N(𝔟))` in `𝓞 K_d`. -/
theorem mul_conjIdeal_eq_span_absNorm {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    𝔟.1 * (conjIdeal d 𝔟).1 = Ideal.span {(Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d))} := by
  have _ := hd8
  have hd : d.Prime := Fact.out
  have hmin := minpoly_realQuadSqrtInt hd
  have hgen := adjoin_realQuadSqrtInt_eq_top d
  have hconj_eq : realQuadConj d =
      (NumberField.ringOfIntegersQuadraticConj hmin hgen).toRingHom := by
    refine RingHom.ext fun x ↦ RingOfIntegers.coe_injective ?_
    have hgal : (quadGalAut d).toAlgHom = (NumberField.quadraticConj hmin hgen).toAlgHom := by
      let pb := PowerBasis.ofAdjoinEqTop' (realQuadSqrtInt d).isIntegral_coe.tower_top hgen
      refine pb.algHom_ext ?_
      change (quadGalAut d) pb.gen = (NumberField.quadraticConj hmin hgen) pb.gen
      rw [PowerBasis.ofAdjoinEqTop'_gen]
      have hL : quadGalAut d (algebraMap (𝓞 (realQuadField d)) (realQuadField d)
          (realQuadSqrtInt d)) =
          -(algebraMap (𝓞 (realQuadField d)) (realQuadField d) (realQuadSqrtInt d)) :=
        quadGalAut_sqrt hd
      have hR : NumberField.quadraticConj hmin hgen
          (algebraMap (𝓞 (realQuadField d)) (realQuadField d) (realQuadSqrtInt d)) =
          -(algebraMap (𝓞 (realQuadField d)) (realQuadField d) (realQuadSqrtInt d)) :=
        NumberField.quadraticConj_gen hmin hgen
      rw [hL, hR]
    have h1 : ((realQuadConj d x : 𝓞 (realQuadField d)) : realQuadField d) =
        quadGalAut d (x : realQuadField d) := rfl
    have h2 : ((NumberField.ringOfIntegersQuadraticConj hmin hgen x : 𝓞 (realQuadField d)) :
        realQuadField d) = NumberField.quadraticConj hmin hgen (x : realQuadField d) :=
      NumberField.coe_ringOfIntegersQuadraticConj hmin hgen x
    change ((realQuadConj d x : 𝓞 (realQuadField d)) : realQuadField d) =
      ((NumberField.ringOfIntegersQuadraticConj hmin hgen x : 𝓞 (realQuadField d)) :
        realQuadField d)
    rw [h1, h2]
    exact AlgHom.congr_fun hgal (x : realQuadField d)
  have hconj : (conjIdeal d 𝔟).1 =
      Ideal.map (NumberField.ringOfIntegersQuadraticConj hmin hgen) 𝔟.1 := by
    change Ideal.map (realQuadConj d) 𝔟.1 = _
    rw [hconj_eq]
    rfl
  rw [hconj, NumberField.mul_map_ringOfIntegersQuadraticConj_eq_map_relNorm hmin hgen,
    Ideal.relNorm_int, Ideal.map_span, Set.image_singleton, map_natCast]

end Lib.HilbertGalois.Rational
