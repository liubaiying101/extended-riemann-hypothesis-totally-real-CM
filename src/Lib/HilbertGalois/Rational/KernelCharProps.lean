module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.KernelCharDefs
import Lib.HilbertGalois.Rational.QuadPrimeTrichotomy
import Lib.HilbertGalois.Rational.QuadSplitCount
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Properties of `ratDirichletChar`, `kernelLevelWeight`, and `kernelBCChar`

* `ratDirichletChar_charOnIdeal`: `ratDirichletChar 𝔫 ψ (N v) = charOnIdeal ψ v.asIdeal` for `v ∤ 𝔫`.
* `kernelModulus_mul_cofactor`: `f' · N₁' = N`, `f' ≠ 0`, `N₁' ≠ 0`, `gcd(f_ψ, P₀) = 1`.
* `kernelLevelWeight_neg`: `w_N(-c) = ψ̄(-1) · w_N(c)`.
* `kernelLevelWeight_congr_mul`: if `c' ≡ u · c (mod f')` with `gcd(u, N) = 1`, then
  `w_N(c') = conj(χ_ψ(u)) · w_N(c)`.
* `isBCChar_kernelBCChar` & `kernelBCChar_ell`: `kernelBCChar` satisfies `IsBCChar` and vanishes at `ℓ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private lemma coe_ratNarrowRayEquivZMod_idealClass (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (I : integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    ((ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) I) :
        (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) =
      Ideal.absNorm (I : Ideal (𝓞 ℚ)) := by
  have aux : ∀ (𝔪 : Modulus ℚ)
      (h : 𝔪 = ratModulus (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))
      (J : integralIdealsPrimeTo 𝔪),
      ((h.symm.rec (motive := fun 𝔪' _ ↦ RayClassGroup 𝔪' ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ)
          (ratModulusEquivZMod (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))
          (idealClass 𝔪 J) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) =
        Ideal.absNorm (J : Ideal (𝓞 ℚ)) := by
    rintro _ rfl J
    exact coe_ratModulusEquivZMod_idealClass _ _ J
  exact aux (narrowRayModulus 𝔫) (narrowRayModulus_eq_ratModulus 𝔫) I

/-- On primes `v ∤ 𝔫`, `ratDirichletChar 𝔫 ψ` agrees with `charOnIdeal ψ v.asIdeal`. -/
theorem ratDirichletChar_charOnIdeal (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ¬ v.asIdeal ∣ 𝔫.1) :
    ratDirichletChar 𝔫 ψ (Ideal.absNorm v.asIdeal : ZMod (Ideal.absNorm 𝔫.1)) =
      charOnIdeal ψ v.asIdeal := by
  classical
  have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    prime_mem_integralIdealsPrimeTo_of_not_dvd hv
  let I : integralIdealsPrimeTo (narrowRayModulus 𝔫) := ⟨v.asIdeal, hv_mem⟩
  rw [← coe_ratNarrowRayEquivZMod_idealClass 𝔫 I, ratDirichletChar, MulChar.ofUnitHom_coe,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  simp [charOnIdeal, hv_mem, I]

/-- Exact factorization `f' · N₁' = N`, nonvanishing, and coprimality `gcd(f_ψ, P₀) = 1`. -/
theorem kernelModulus_mul_cofactor (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    kernelModulus 𝔫 ψ * kernelCofactor 𝔫 ψ = Ideal.absNorm 𝔫.1 ∧
      kernelModulus 𝔫 ψ ≠ 0 ∧ kernelCofactor 𝔫 ψ ≠ 0 ∧
      Nat.Coprime (ratDirichletChar 𝔫 ψ).conductor (kernelUnramRad 𝔫 ψ) := by
  have hN0 : Ideal.absNorm 𝔫.1 ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨hN0⟩
  set χ := ratDirichletChar 𝔫 ψ
  set S := (Ideal.absNorm 𝔫.1).primeFactors.filter fun p ↦ ¬ p ∣ χ.conductor
  have hcond_dvd : χ.conductor ∣ Ideal.absNorm 𝔫.1 := χ.conductor_dvd_level
  have hcond_ne : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hcop : Nat.Coprime χ.conductor (kernelUnramRad 𝔫 ψ) := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact (hp.1.1.coprime_iff_not_dvd.mpr hp.2).symm
  have hP0_ne : kernelUnramRad 𝔫 ψ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hf'_ne : kernelModulus 𝔫 ψ ≠ 0 := mul_ne_zero hcond_ne hP0_ne
  have hP0_dvd : kernelUnramRad 𝔫 ψ ∣ Ideal.absNorm 𝔫.1 := by
    change S.prod id ∣ Ideal.absNorm 𝔫.1
    have hsub : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ (Ideal.absNorm 𝔫.1).primeFactors) →
        T.prod id ∣ Ideal.absNorm 𝔫.1 := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        rw [Finset.prod_insert hpT]
        have hp_prime := Nat.prime_of_mem_primeFactors (hT p (Finset.mem_insert_self _ _))
        have hp_dvd := Nat.dvd_of_mem_primeFactors (hT p (Finset.mem_insert_self _ _))
        have hT_dvd := ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
        have hcop_pT : Nat.Coprime p (T.prod id) := Nat.Coprime.prod_right fun q hq ↦
          (Nat.coprime_primes hp_prime
            (Nat.prime_of_mem_primeFactors (hT q (Finset.mem_insert_of_mem hq)))).mpr
            (fun h ↦ hpT (h ▸ hq))
        exact hcop_pT.mul_dvd_of_dvd_of_dvd hp_dvd hT_dvd
    exact hsub S fun p hp ↦ (Finset.mem_filter.mp hp).1
  have hf'_dvd : kernelModulus 𝔫 ψ ∣ Ideal.absNorm 𝔫.1 :=
    hcop.mul_dvd_of_dvd_of_dvd hcond_dvd hP0_dvd
  have hmul : kernelModulus 𝔫 ψ * kernelCofactor 𝔫 ψ = Ideal.absNorm 𝔫.1 :=
    Nat.mul_div_cancel' hf'_dvd
  have hN1_ne : kernelCofactor 𝔫 ψ ≠ 0 := fun h ↦ hN0 (by simpa [h] using hmul.symm)
  exact ⟨hmul, hf'_ne, hN1_ne, hcop⟩

/-- Parity of `kernelLevelWeight`: `w_N(-c₀) = conj(χ_ψ(-1)) · w_N(c₀)`. -/
theorem kernelLevelWeight_neg (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (c₀ : ℤ) :
    kernelLevelWeight 𝔫 ψ (-c₀) =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1))) *
        kernelLevelWeight 𝔫 ψ c₀ := by
  dsimp only [kernelLevelWeight]
  have hneg : ((-c₀ : ℤ) : ZMod (ratDirichletChar 𝔫 ψ).conductor) =
      ((-1 : ℤ) : ZMod (ratDirichletChar 𝔫 ψ).conductor) *
        (c₀ : ZMod (ratDirichletChar 𝔫 ψ).conductor) := by
    push_cast; ring
  rw [hneg, map_mul, map_mul,
    DirichletCharacter.primitiveCharacter_apply_of_isCoprime _ ⟨-1, 0, by ring⟩]
  have hprod : (∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
        (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
        if (p : ℤ) ∣ -c₀ then ((p : ℂ) - 1) else -1) =
      ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
        (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
        if (p : ℤ) ∣ c₀ then ((p : ℂ) - 1) else -1 :=
    Finset.prod_congr rfl fun p _ ↦ by simp only [dvd_neg]
  rw [hprod]
  simp only [Int.cast_neg, Int.cast_one]
  ring

/-- Periodicity and scaling of `kernelLevelWeight`: if `c' ≡ u · c (mod f')` with `u` coprime to `N`,
then `w_N(c') = conj(χ_ψ(u)) · w_N(c)`. -/
theorem kernelLevelWeight_congr_mul (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {u c c' : ℤ} (hu : IsCoprime u (Ideal.absNorm 𝔫.1 : ℤ))
    (hcongr : (kernelModulus 𝔫 ψ : ℤ) ∣ c' - u * c) :
    kernelLevelWeight 𝔫 ψ c' =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1))) *
        kernelLevelWeight 𝔫 ψ c := by
  dsimp only [kernelLevelWeight]
  have hc_dvd : ((ratDirichletChar 𝔫 ψ).conductor : ℤ) ∣ c' - u * c :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) hcongr
  have hz_eq : (c' : ZMod (ratDirichletChar 𝔫 ψ).conductor) =
      (u : ZMod (ratDirichletChar 𝔫 ψ).conductor) *
        (c : ZMod (ratDirichletChar 𝔫 ψ).conductor) := by
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact dvd_sub_comm.mp hc_dvd
  rw [hz_eq, map_mul, map_mul, DirichletCharacter.primitiveCharacter_apply_of_isCoprime _ hu]
  have hprod : (∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
        (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
        if (p : ℤ) ∣ c' then ((p : ℂ) - 1) else -1) =
      ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter
        (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
        if (p : ℤ) ∣ c then ((p : ℂ) - 1) else -1 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have hp_N : p ∣ Ideal.absNorm 𝔫.1 := Nat.dvd_of_mem_primeFactors hp_mem.1
    have hp_P0 : p ∣ kernelUnramRad 𝔫 ψ := Finset.dvd_prod_of_mem id hp
    have hp_f' : (p : ℤ) ∣ kernelModulus 𝔫 ψ :=
      Int.natCast_dvd_natCast.mpr (hp_P0.trans (dvd_mul_left _ _))
    have hp_sub : (p : ℤ) ∣ c' - u * c := hp_f'.trans hcongr
    have hp_not_u : ¬ (p : ℤ) ∣ u := fun hpu ↦ by
      obtain ⟨a, b, hab⟩ := hu
      obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hp_N
      have h1 : (p : ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hpu a)
        (hk ▸ dvd_mul_of_dvd_right (dvd_mul_right (p : ℤ) k) b)
      exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
    have hdvd_iff : (p : ℤ) ∣ c' ↔ (p : ℤ) ∣ c := by
      have hsub_iff : (p : ℤ) ∣ c' ↔ (p : ℤ) ∣ u * c :=
        ⟨fun h ↦ by simpa using dvd_sub h hp_sub,
         fun h ↦ by simpa using dvd_add hp_sub h⟩
      exact hsub_iff.trans ((Nat.prime_iff_prime_int.mp hp_prime).dvd_mul.trans (or_iff_right hp_not_u))
    simp only [hdvd_iff]
  rw [hprod]
  ring

private lemma realQuadSqrt_int (d : ℕ) :
    ∃ s : 𝓞 (realQuadField d), s ^ 2 = (d : 𝓞 (realQuadField d)) := by
  have hint : IsIntegral ℤ (realQuadSqrtMem d) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℤ),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      eq_intCast, Int.cast_natCast, sub_eq_zero]
    exact Subtype.ext (realQuadSqrt_sq d)
  exact ⟨⟨realQuadSqrtMem d, hint⟩, Subtype.ext (Subtype.ext (realQuadSqrt_sq d))⟩

private lemma absNorm_span_nat_quad {d : ℕ} (hd : d.Prime) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (realQuadField d))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton,
    show (n : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) n by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
    finrank_realQuadField_of_prime hd, ← Nat.cast_pow, Int.natAbs_natCast]

private lemma quadSplitCount_two_of_two_primes {d q : ℕ} (hd : d.Prime) (hq : q.Prime)
    {𝔭₁ 𝔭₂ : HeightOneSpectrum (𝓞 (realQuadField d))} (hne : 𝔭₁ ≠ 𝔭₂)
    (hq1 : (q : 𝓞 (realQuadField d)) ∈ 𝔭₁.asIdeal)
    (hq2 : (q : 𝓞 (realQuadField d)) ∈ 𝔭₂.asIdeal)
    (hN1 : Ideal.absNorm 𝔭₁.asIdeal = q) :
    quadSplitCount d q = 2 := by
  rcases quadPrime_trichotomy hd hq 𝔭₁ hq1 with
    ⟨w', hne', hspan, hw1, hw'⟩ | ⟨_, hN_sq⟩ | ⟨hspan, _⟩
  · exact quadSplitCount_of_split hq hne' hspan hw1 hw'
  · exfalso; rw [hN1] at hN_sq; nlinarith [hq.two_le]
  · exfalso
    have hdvd : 𝔭₂.asIdeal ∣ 𝔭₁.asIdeal ^ 2 :=
      hspan ▸ Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq2))
    have hdvd1 : 𝔭₂.asIdeal ∣ 𝔭₁.asIdeal :=
      (Ideal.prime_of_isPrime 𝔭₂.ne_bot 𝔭₂.isPrime).dvd_of_dvd_pow hdvd
    exact hne (HeightOneSpectrum.ext
      (𝔭₁.isMaximal.eq_of_le 𝔭₂.isPrime.ne_top (Ideal.le_of_dvd hdvd1)))

private lemma legendreSym_eq_quadSplitCount_sub_one {d q : ℕ} [Fact d.Prime] [Fact q.Prime]
    (hd8 : d % 8 = 1) :
    (legendreSym d (q : ℤ) : ℂ) = (quadSplitCount d q : ℂ) - 1 := by
  have hd : d.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hd2 : d ≠ 2 := by omega
  have hd4 : d % 4 = 1 := by omega
  by_cases hqd : q = d
  · subst q
    have hleg : legendreSym d (d : ℤ) = 0 :=
      (legendreSym.eq_zero_iff d d).mpr (by norm_cast; exact ZMod.natCast_self d)
    obtain ⟨s, hs⟩ := realQuadSqrt_int d
    let I : Ideal (𝓞 (realQuadField d)) := Ideal.span {s}
    have hI_sq : Ideal.span {(d : 𝓞 (realQuadField d))} = I ^ 2 := by
      rw [Ideal.span_singleton_pow, ← hs]
    have hI_norm_sq : Ideal.absNorm I ^ 2 = d ^ 2 := by
      rw [← map_pow, ← hI_sq, absNorm_span_nat_quad hd d]
    have hI_norm : Ideal.absNorm I = d := Nat.pow_left_injective two_ne_zero hI_norm_sq
    have hI_irr : Irreducible I :=
      Ideal.irreducible_of_irreducible_absNorm (by rw [hI_norm]; exact (Nat.irreducible_iff_nat_prime _).mpr hd)
    have hI_prime : I.IsPrime :=
      Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hI_irr)
    let w : HeightOneSpectrum (𝓞 (realQuadField d)) := ⟨I, hI_prime, hI_irr.ne_zero⟩
    have hqsc : quadSplitCount d d = 1 := quadSplitCount_of_ram hd hI_sq hI_norm (w := w)
    rw [hleg, hqsc]; norm_num
  · by_cases hq2 : q = 2
    · subst q
      have h2d : ((2 : ℤ) : ZMod d) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero d 2 hd2
      have hleg : legendreSym d (2 : ℤ) = 1 :=
        (legendreSym.eq_one_iff d h2d).mpr
          (by simpa using (ZMod.exists_sq_eq_two_iff hd2).mpr (Or.inl hd8))
      obtain ⟨𝔭₁, 𝔭₂, hne, h21, h22, hN1, -, -⟩ :=
        exists_split_primes_realQuadField hd hd8 hq hqd (Or.inl rfl)
      have hqsc : quadSplitCount d 2 = 2 :=
        quadSplitCount_two_of_two_primes hd hq hne h21 h22 hN1
      rw [hqsc]; norm_num; exact hleg
    · have hqr : legendreSym q (d : ℤ) = legendreSym d (q : ℤ) :=
        legendreSym.quadratic_reciprocity_one_mod_four hd4 hq2
      have hdz : ((d : ℤ) : ZMod q) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero q d hqd
      rcases legendreSym.eq_one_or_neg_one q hdz with hleg | hleg
      · have hsq : ∃ x : ZMod q, x ^ 2 = (d : ZMod q) := by
          obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff q hdz).mp hleg
          rw [← sq] at hx
          exact ⟨x, by exact_mod_cast hx.symm⟩
        obtain ⟨𝔭₁, 𝔭₂, hne, hq1, hq2', hN1, -, -⟩ :=
          exists_split_primes_realQuadField hd hd8 hq hqd (Or.inr hsq)
        have hqsc : quadSplitCount d q = 2 :=
          quadSplitCount_two_of_two_primes hd hq hne hq1 hq2' hN1
        rw [← hqr, hleg, hqsc]; norm_num
      · have hnsq : ¬ IsSquare ((d : ℤ) : ZMod q) := (legendreSym.eq_neg_one_iff q).mp hleg
        have hqsc : quadSplitCount d q = 0 := by
          rw [quadSplitCount]
          refine @Nat.card_of_isEmpty _ ⟨fun ⟨𝔞, h𝔞⟩ ↦ hnsq ?_⟩
          let R := 𝓞 (realQuadField d) ⧸ 𝔞
          have hcardR : Nat.card R = q := by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h𝔞]
          have : Finite R := Nat.finite_of_card_ne_zero (hcardR.symm ▸ hq.ne_zero)
          let _ : Fintype R := Fintype.ofFinite R
          have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardR]; exact hq.one_lt)
          have : CharP R q := (charP_iff R q).mpr fun n ↦ by
            refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
            · have hmem : (n : 𝓞 (realQuadField d)) ∈ 𝔞 := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hn)
              have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
              rw [h𝔞, absNorm_span_nat_quad hd n] at hdvd
              exact hq.dvd_of_dvd_pow hdvd
            · obtain ⟨k, rfl⟩ := hn
              have hq_mem : (q : 𝓞 (realQuadField d)) ∈ 𝔞 := h𝔞 ▸ Ideal.absNorm_mem 𝔞
              have hq0 : (q : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem
              simp [Nat.cast_mul, hq0]
          let f : ZMod q →+* R := ZMod.castHom dvd_rfl R
          have hf_surj : Function.Surjective f :=
            ((Fintype.bijective_iff_injective_and_card f).mpr
              ⟨f.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardR]⟩).2
          obtain ⟨s, hs⟩ := realQuadSqrt_int d
          obtain ⟨x, hx⟩ := hf_surj (Ideal.Quotient.mk 𝔞 s)
          refine ⟨x, ?_⟩
          apply f.injective
          rw [map_mul, hx, ← pow_two, ← map_pow, hs, Int.cast_natCast, map_natCast]
          rfl
        rw [← hqr, hleg, hqsc]; norm_num

/-- `kernelBCChar d 𝔫 ((Units.map ι.toMonoidHom).comp ψ)` satisfies `IsBCChar d 𝔫 ι ψ`. -/
theorem isBCChar_kernelBCChar {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    {O' : Type*} [CommRing O'] (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) :
    IsBCChar d 𝔫 ι ψ (kernelBCChar d 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) := by
  refine ⟨by simp [kernelBCChar], fun m n ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [kernelBCChar, Nat.cast_mul, legendreSym.mul, Int.cast_mul, map_mul]
    ring
  · have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩
    simp only [kernelBCChar]
    rw [ratDirichletChar_charOnIdeal 𝔫 _ v hv, ← charOnIdeal_map ι ψ v.asIdeal,
      legendreSym_eq_quadSplitCount_sub_one hd8]

/-- `kernelBCChar` vanishes at `ℓ` whenever `ℓ ∣ N`. -/
theorem kernelBCChar_ell {d ℓ : ℕ} [Fact d.Prime] [Fact ℓ.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hℓ_dvd : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    kernelBCChar d 𝔫 ψ ℓ = 0 := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hℓ
  have hmem : (ℓ : 𝓞 ℚ) ∈ v.asIdeal :=
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr (hv ▸ dvd_rfl)
  have hdvd : ℓ ∣ Ideal.absNorm 𝔫.1 :=
    hv ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hℓ_dvd v hmem))
  have hnu : ¬ IsUnit (ℓ : ZMod (Ideal.absNorm 𝔫.1)) := fun hu ↦ by
    rw [ZMod.isUnit_iff_coprime] at hu
    exact hℓ.ne_one (Nat.dvd_one.mp (hu ▸ Nat.dvd_gcd dvd_rfl hdvd))
  simp [kernelBCChar, MulChar.map_nonunit _ hnu]

end Lib.HilbertGalois.Rational
