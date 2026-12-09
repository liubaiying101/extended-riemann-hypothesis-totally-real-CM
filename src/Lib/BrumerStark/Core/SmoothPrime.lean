module

public import Lib.BrumerStark.Core.Defs
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Smooth Primes and Closure of Condition (1)

Proves:
* `Lib.BrumerStark.NoRootsOfUnityCongOne.mono`: enlarging `T` preserves Condition (1).
* `Lib.BrumerStark.isSmoothPrime_of_deligneRibet` and
  `Lib.BrumerStark.isSmoothPrime_of_isDeligneRibetPrime`: the Deligne–Ribet residue-characteristic
  bound (`r > [F : ℚ] + 1`) together with unramifiedness of `q` in `H / F` implies
  `IsSmoothPrime F H q` = `NoRootsOfUnityCongOne F H {q}` (Dasgupta–Kakde (2023), §1).
* `Lib.BrumerStark.noRootsOfUnityCongOne_of_two_primes_diff_resChar`: two primes of distinct
  residue characteristics in `T` satisfy Condition (1) (DK §1).
* `Lib.BrumerStark.noRootsOfUnityCongOne_subfield_descent`: Condition (1) descends from `H` to any
  intermediate field `F → K → H` (Dasgupta–Kakde §5.2).
* `Lib.BrumerStark.primesAboveFinset` and `Lib.BrumerStark.noRootsOfUnityCongOne_base_ascent`:
  Condition (1) is invariant under base-field ascent `(F, H, T) ↦ (K, H, T_K)` (Dasgupta–Kakde
  Lemma 5.3).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

namespace Lib.BrumerStark

/-! ### Monotonicity and helper lemmas on prime-order roots of unity -/

/-- Enlarging `T` preserves Condition (1). -/
theorem NoRootsOfUnityCongOne.mono {F H : Type} [Field F] [Field H] [Algebra F H]
    {T₁ T₂ : Finset (HeightOneSpectrum (𝓞 F))} (hsub : T₁ ⊆ T₂)
    (h : NoRootsOfUnityCongOne F H T₁) :
    NoRootsOfUnityCongOne F H T₂ :=
  fun ζ hζ hcong ↦ h ζ hζ fun v hv w hw ↦ hcong v (hsub hv) w hw

private lemma prod_one_sub_primitive_root_eq_prime
    {H : Type*} [Field H] [CharZero H] {ξ : H} {r : ℕ} (hr : r.Prime)
    (hξ : IsPrimitiveRoot ξ r) :
    ∏ i ∈ Finset.Ico 1 r, ((1 : H) - ξ ^ i) = (r : H) := by
  have hpoly :
      Polynomial.X ^ r - 1 = ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (ξ ^ i)) := by
    have hroots : (Finset.range r).val.map (fun i ↦ ξ ^ i) =
        (Polynomial.X ^ r - 1 : Polynomial H).roots := by
      have hnd : ((Finset.range r).val.map (fun i ↦ ξ ^ i)).Nodup := by
        refine Multiset.nodup_map_iff_inj_on (Finset.range r).nodup |>.mpr fun a ha b hb hab ↦ ?_
        rw [Finset.mem_val, Finset.mem_range] at ha hb
        exact hξ.pow_inj ha hb hab
      have hsub : (Finset.range r).val.map (fun i ↦ ξ ^ i) ≤
          (Polynomial.X ^ r - 1 : Polynomial H).roots := by
        rw [Multiset.le_iff_subset hnd]
        intro z hz
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
        rw [← map_one Polynomial.C, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hr.pos 1),
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow, sub_self]
      have hcard : ((Polynomial.X ^ r - 1 : Polynomial H).roots).card ≤
          ((Finset.range r).val.map (fun i ↦ ξ ^ i)).card := by
        rw [Multiset.card_map, Finset.range_val, Multiset.card_range]
        exact (Polynomial.card_roots' _).trans (by
          rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C])
      exact Multiset.eq_of_le_of_card_le hsub hcard
    have hsplit : Polynomial.Splits (Polynomial.X ^ r - 1 : Polynomial H) := by
      refine Polynomial.splits_iff_card_roots.mpr ?_
      rw [← hroots, Multiset.card_map, Finset.range_val, Multiset.card_range,
        ← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C]
    have hmonic : (Polynomial.X ^ r - 1 : Polynomial H).Monic := by
      rw [← map_one Polynomial.C]
      exact Polynomial.monic_X_pow_sub_C 1 hr.ne_zero
    have hprod := hsplit.eq_prod_roots_of_monic hmonic
    rw [← hroots] at hprod
    simpa [Finset.prod_eq_multiset_prod] using hprod
  have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hr.pos
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 r := by simp
  rw [hrange, Finset.prod_insert h0_not, pow_zero, map_one] at hpoly
  have hgeom : (Polynomial.X ^ r - 1 : Polynomial H) =
      (Polynomial.X - 1) * ∑ i ∈ Finset.range r, Polynomial.X ^ i := by
    simpa using (mul_geom_sum (Polynomial.X : Polynomial H) r).symm
  rw [hgeom] at hpoly
  have hne : (Polynomial.X - 1 : Polynomial H) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hsum_eq := mul_left_cancel₀ hne hpoly
  have heval := congrArg (Polynomial.eval (1 : H)) hsum_eq
  simpa [Polynomial.eval_prod] using heval.symm

private lemma ideal_finset_prod_mem_pow {R ι : Type*} [CommRing R]
    (I : Ideal R) (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a nontrivial root of unity `ζ ∈ μ(H)` satisfies `ζ ≡ 1 (mod Q)`, then for the smallest
prime factor `r` of `orderOf ζ`, we have `(r : 𝓞 H) ∈ Q ^ (r - 1)`. -/
private lemma minFac_mem_pow_of_root_sub_one_mem
    {H : Type} [Field H] [NumberField H] {ζ : (𝓞 H)ˣ} (hζ_fin : IsOfFinOrder ζ) (hζ_ne : ζ ≠ 1)
    {Q : Ideal (𝓞 H)} (hζ_Q : (ζ : 𝓞 H) - 1 ∈ Q) :
    let r := (orderOf ζ).minFac
    r.Prime ∧ (r : 𝓞 H) ∈ Q ^ (r - 1) := by
  have hord_pos : 0 < orderOf ζ := orderOf_pos_iff.mpr hζ_fin
  have hord_ne1 : orderOf ζ ≠ 1 := mt orderOf_eq_one_iff.mp hζ_ne
  let r : ℕ := (orderOf ζ).minFac
  have hr : r.Prime := Nat.minFac_prime hord_ne1
  have hr_dvd : r ∣ orderOf ζ := Nat.minFac_dvd _
  let ξ : (𝓞 H)ˣ := ζ ^ (orderOf ζ / r)
  have hξ_ord : orderOf ξ = r := by
    rw [orderOf_pow' ζ (Nat.div_ne_zero_iff.mpr ⟨hr.ne_zero, Nat.le_of_dvd hord_pos hr_dvd⟩),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hr_dvd), Nat.div_div_self hr_dvd hord_pos.ne']
  have hξ_prim : IsPrimitiveRoot (ξ : H) r := by
    have hord_H : orderOf (ξ : H) = r := by
      have hu : orderOf (ξ : 𝓞 H) = orderOf ξ :=
        orderOf_injective (Units.coeHom (𝓞 H)) Units.coeHom_injective ξ
      have halg : orderOf (algebraMap (𝓞 H) H (ξ : 𝓞 H)) = orderOf (ξ : 𝓞 H) :=
        orderOf_injective (algebraMap (𝓞 H) H).toMonoidHom
          (FaithfulSMul.algebraMap_injective (𝓞 H) H) (ξ : 𝓞 H)
      exact halg.trans (hu.trans hξ_ord)
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨by rw [← hord_H, pow_orderOf_eq_one], fun l hl ↦ by
      rwa [← hord_H, orderOf_dvd_iff_pow_eq_one]⟩
  have hξ_Q : (ξ : 𝓞 H) - 1 ∈ Q := by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (ζ : 𝓞 H) 1 (orderOf ζ / r)
    have heq : (ξ : 𝓞 H) - 1 = ((ζ : 𝓞 H) - 1) * c := by
      simpa [ξ, Units.val_pow_eq_pow_val] using hc
    rw [heq]
    exact Q.mul_mem_right c hζ_Q
  refine ⟨hr, ?_⟩
  have hprod_H : ∏ i ∈ Finset.Ico 1 r, ((1 : H) - (ξ : H) ^ i) = (r : H) :=
    prod_one_sub_primitive_root_eq_prime hr hξ_prim
  have hprod_O : ∏ i ∈ Finset.Ico 1 r, ((1 : 𝓞 H) - (ξ : 𝓞 H) ^ i) = (r : 𝓞 H) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 H) H
    simpa [map_prod, map_sub, map_one, map_pow, map_natCast] using hprod_H
  rw [← hprod_O]
  have hcard : (Finset.Ico 1 r).card = r - 1 := by simp [Nat.card_Ico]
  rw [← hcard]
  refine ideal_finset_prod_mem_pow Q (Finset.Ico 1 r) _ fun i _ ↦ ?_
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : 𝓞 H) (ξ : 𝓞 H) i
  rw [one_pow] at hc
  rw [hc]
  exact Q.mul_mem_right c (by simpa using Q.neg_mem hξ_Q)

/-! ### Deligne–Ribet primes and two primes of distinct residue characteristics -/

/-- The Deligne–Ribet residue-characteristic bound on `q` (`∀ r, r.Prime → (r : 𝓞 F) ∈ q.asIdeal →
[F : ℚ] + 1 < r`), together with `q` being unramified in `H / F`, implies `IsSmoothPrime F H q`
(Dasgupta–Kakde §1, `bs-refs/dk.txt` L149–150). -/
theorem isSmoothPrime_of_deligneRibet
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F))
    (hq_unram : Algebra.IsUnramifiedIn (𝓞 H) q.asIdeal)
    (hq_DR : ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal → Module.finrank ℚ F + 1 < r) :
    IsSmoothPrime F H q := by
  intro ζ hζ_fin hζ_cong
  by_contra hζ_ne
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 H)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩
  have hw_under : w.under (𝓞 F) = q := HeightOneSpectrum.ext hQlo.over.symm
  have hζ_Q : (ζ : 𝓞 H) - 1 ∈ Q := hζ_cong q (Finset.mem_singleton_self q) w hw_under
  obtain ⟨hr, hr_mem_Q⟩ := minFac_mem_pow_of_root_sub_one_mem hζ_fin hζ_ne hζ_Q
  set r := (orderOf ζ).minFac
  have hr_mem_Q1 : (r : 𝓞 H) ∈ Q := Ideal.pow_le_self (by have := hr.two_le; omega) hr_mem_Q
  have hr_mem_q : (r : 𝓞 F) ∈ q.asIdeal := by
    have heq : algebraMap (𝓞 F) (𝓞 H) (r : 𝓞 F) = (r : 𝓞 H) := map_natCast _ r
    rw [hQlo.over, Ideal.mem_comap, heq]
    exact hr_mem_Q1
  have hlt := hq_DR r hr hr_mem_q
  let pZ : Ideal ℤ := Ideal.span {(r : ℤ)}
  have hpZ_prime : pZ.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hr.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hr))
  have hpZ_ne : pZ ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hr.ne_zero)
  have : pZ.IsMaximal := hpZ_prime.isMaximal hpZ_ne
  have hq_lo_Z : q.asIdeal.LiesOver pZ := by
    refine ⟨Ideal.ext fun z ↦ ?_⟩
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      rw [hk, map_mul]
      exact q.asIdeal.mul_mem_right _ (by simpa using hr_mem_q)
    · intro hz
      by_contra hndvd
      have hpr : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
      obtain ⟨a, b, hab⟩ := (hpr.coprime_iff_not_dvd.mpr hndvd).symm
      have h1 : (1 : 𝓞 F) ∈ q.asIdeal := by
        have := congrArg (Int.cast : ℤ → 𝓞 F) hab
        rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_one] at this
        rw [← this]
        exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left _ (by simpa using hz))
          (q.asIdeal.mul_mem_left _ (by simpa using hr_mem_q))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hQ_lo_Z : Q.LiesOver pZ := Ideal.LiesOver.trans Q q.asIdeal pZ
  have hram_Q_q : Q.ramificationIdx (𝓞 F) = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr (hq_unram Q hQp hQlo)
  have hram_tower : Q.ramificationIdx ℤ = q.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 F) (T := 𝓞 H) (q := q.asIdeal) (r := Q)
  rw [hram_Q_q, mul_one] at hram_tower
  have hpZ_map_ne : pZ.map (algebraMap ℤ (𝓞 H)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_le_ker,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 H)),
      le_bot_iff]
    exact hpZ_ne
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q
  have hdvd_pow : Q ^ (r - 1) ∣ pZ.map (algebraMap ℤ (𝓞 H)) := by
    rw [Ideal.dvd_iff_le, show pZ.map (algebraMap ℤ (𝓞 H)) = Ideal.span {(r : 𝓞 H)} by
      simp [pZ, Ideal.map_span]]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr_mem_Q)
  have hr_le_ram : r - 1 ≤ Q.ramificationIdx ℤ := by
    obtain ⟨K_id, hK⟩ := hdvd_pow
    have hK_ne : K_id ≠ ⊥ := right_ne_zero_of_mul (hK ▸ hpZ_map_ne)
    have hQ_irred : Irreducible Q :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mpr (Ideal.prime_of_isPrime hQ_ne hQp)
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pZ Q hpZ_map_ne, hK,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hQ_ne) hK_ne,
      Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_nsmul, UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_irred]
    simp only [normalize_eq, Multiset.count_singleton_self, mul_one]
    omega
  have hram_le_finrank : q.asIdeal.ramificationIdx ℤ ≤ Module.finrank ℚ F := by
    have : Fintype (pZ.primesOver (𝓞 F)) := Fintype.ofFinite _
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 F) pZ
    rw [NumberField.RingOfIntegers.rank F] at hsum
    have hmem : (⟨q.asIdeal, ⟨q.isPrime, ‹q.asIdeal.LiesOver pZ›⟩⟩ : pZ.primesOver (𝓞 F)) ∈
        Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun P : pZ.primesOver (𝓞 F) ↦
      P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _) hmem
    have : q.asIdeal.IsPrime := q.isPrime
    exact (Nat.le_mul_of_pos_right _ (q.asIdeal.inertiaDeg_pos ℤ)).trans (hle.trans hsum.le)
  omega

/-- `IsDeligneRibetPrime F q` together with `q` unramified in `H / F` implies `IsSmoothPrime F H q`. -/
theorem isSmoothPrime_of_isDeligneRibetPrime
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F))
    (hq_unram : Algebra.IsUnramifiedIn (𝓞 H) q.asIdeal)
    (hq_DR : IsDeligneRibetPrime F q) :
    IsSmoothPrime F H q := by
  obtain ⟨r₀, hr₀, hr₀_mem, hr₀_gt⟩ := hq_DR
  refine isSmoothPrime_of_deligneRibet q hq_unram fun r hr hr_mem ↦ ?_
  have hreq : r = r₀ := by
    by_contra hne
    have hcop : IsCoprime (r : ℤ) (r₀ : ℤ) :=
      (Nat.coprime_primes hr hr₀).mpr hne |>.isCoprime
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (1 : 𝓞 F) ∈ q.asIdeal := by
      have := congrArg (Int.cast : ℤ → 𝓞 F) hab
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_one] at this
      rw [← this]
      exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left _ (by simpa using hr_mem))
        (q.asIdeal.mul_mem_left _ (by simpa using hr₀_mem))
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  exact hreq ▸ hr₀_gt

/-- If `T` contains two primes of distinct residue characteristics, then `NoRootsOfUnityCongOne F H T`
holds (Dasgupta–Kakde §1, `bs-refs/dk.txt` L149). -/
theorem noRootsOfUnityCongOne_of_two_primes_diff_resChar
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    {v₁ v₂ : HeightOneSpectrum (𝓞 F)} (hv₁ : v₁ ∈ T) (hv₂ : v₂ ∈ T)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hmem₁ : (p₁ : 𝓞 F) ∈ v₁.asIdeal) (hmem₂ : (p₂ : 𝓞 F) ∈ v₂.asIdeal) :
    NoRootsOfUnityCongOne F H T := by
  intro ζ hζ_fin hζ_cong
  by_contra hζ_ne
  obtain ⟨⟨Q₁, hQ₁p, hQ₁lo⟩⟩ := (inferInstance : Nonempty (v₁.asIdeal.primesOver (𝓞 H)))
  obtain ⟨⟨Q₂, hQ₂p, hQ₂lo⟩⟩ := (inferInstance : Nonempty (v₂.asIdeal.primesOver (𝓞 H)))
  let w₁ : HeightOneSpectrum (𝓞 H) := ⟨Q₁, hQ₁p, Ideal.ne_bot_of_liesOver_of_ne_bot v₁.ne_bot Q₁⟩
  let w₂ : HeightOneSpectrum (𝓞 H) := ⟨Q₂, hQ₂p, Ideal.ne_bot_of_liesOver_of_ne_bot v₂.ne_bot Q₂⟩
  have hr₁ := minFac_mem_pow_of_root_sub_one_mem hζ_fin hζ_ne
    (hζ_cong v₁ hv₁ w₁ (HeightOneSpectrum.ext hQ₁lo.over.symm))
  have hr₂ := minFac_mem_pow_of_root_sub_one_mem hζ_fin hζ_ne
    (hζ_cong v₂ hv₂ w₂ (HeightOneSpectrum.ext hQ₂lo.over.symm))
  set r := (orderOf ζ).minFac
  have hr : r.Prime := hr₁.1
  have hr_v₁ : (r : 𝓞 F) ∈ v₁.asIdeal := by
    rw [hQ₁lo.over, Ideal.mem_comap, map_natCast]
    exact Ideal.pow_le_self (by have := hr.two_le; omega) hr₁.2
  have hr_v₂ : (r : 𝓞 F) ∈ v₂.asIdeal := by
    rw [hQ₂lo.over, Ideal.mem_comap, map_natCast]
    exact Ideal.pow_le_self (by have := hr.two_le; omega) hr₂.2
  have huniq : ∀ (v : HeightOneSpectrum (𝓞 F)) {a b : ℕ},
      a.Prime → b.Prime → (a : 𝓞 F) ∈ v.asIdeal → (b : 𝓞 F) ∈ v.asIdeal → a = b := by
    intro v a b ha hb ha_mem hb_mem
    by_contra hab
    obtain ⟨x, y, hxy⟩ := ((Nat.coprime_primes ha hb).mpr hab).isCoprime
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
      have := congrArg (Int.cast : ℤ → 𝓞 F) hxy
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_one] at this
      rw [← this]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (by simpa using ha_mem))
        (v.asIdeal.mul_mem_left _ (by simpa using hb_mem))
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  exact hne ((huniq v₁ hr hp₁ hr_v₁ hmem₁).symm.trans (huniq v₂ hr hp₂ hr_v₂ hmem₂))

/-! ### Closure under subfield descent and base-field ascent (DK §5.2, Lemma 5.3) -/

/-- **Subfield descent** (Dasgupta–Kakde §5.2): Condition (1) descends from `H` to any
intermediate extension `F → K → H`. -/
theorem noRootsOfUnityCongOne_subfield_descent
    {F K H : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h : NoRootsOfUnityCongOne F H T) :
    NoRootsOfUnityCongOne F K T := by
  intro ζ hζ_fin hζ_cong
  let f : 𝓞 K →+* 𝓞 H := algebraMap (𝓞 K) (𝓞 H)
  let ζH : (𝓞 H)ˣ := Units.map f.toMonoidHom ζ
  have hf_inj : Function.Injective f := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 H)
  have hζH_fin : IsOfFinOrder ζH := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ_fin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  have hζH_one : ζH = 1 := by
    refine h ζH hζH_fin fun v hv w hw ↦ ?_
    let u : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
    have hu_under : u.under (𝓞 F) = v := by
      apply HeightOneSpectrum.ext
      change Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) w.asIdeal) =
        v.asIdeal
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      exact congrArg HeightOneSpectrum.asIdeal hw
    have hmem_u : (ζ : 𝓞 K) - 1 ∈ u.asIdeal := hζ_cong v hv u hu_under
    have : f ((ζ : 𝓞 K) - 1) ∈ w.asIdeal := hmem_u
    simpa [ζH, f, map_sub, map_one] using this
  apply Units.ext
  exact hf_inj (by simpa [ζH, f] using congrArg Units.val hζH_one)

/-- The finite set of primes of `𝓞 K` lying over primes in `T : Finset (HeightOneSpectrum (𝓞 F))`. -/
def primesAboveFinset (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 K) T.finite_toSet).toFinset

@[simp]
theorem mem_primesAboveFinset {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {T : Finset (HeightOneSpectrum (𝓞 F))} {u : HeightOneSpectrum (𝓞 K)} :
    u ∈ primesAboveFinset F K T ↔ u.under (𝓞 F) ∈ T := by
  simp only [primesAboveFinset, Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff,
    Finset.mem_coe]

/-- **Base-field ascent** (Dasgupta–Kakde Lemma 5.3, `bs-refs/dk.txt` L1734–1759): for any tower
`F → K → H` (in particular `K = H_p`), Condition (1) for `(F, H, T)` is equivalent to Condition (1)
for `(K, H, T_K)`, where `T_K = primesAboveFinset F K T`. -/
theorem noRootsOfUnityCongOne_base_ascent
    {F K H : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    NoRootsOfUnityCongOne F H T ↔ NoRootsOfUnityCongOne K H (primesAboveFinset F K T) := by
  have hunder : ∀ w : HeightOneSpectrum (𝓞 H),
      (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) := fun w ↦ by
    apply HeightOneSpectrum.ext
    change Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) w.asIdeal) =
      Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  constructor
  · intro h ζ hζ hcong
    refine h ζ hζ fun v hv w hw ↦ ?_
    refine hcong (w.under (𝓞 K)) ?_ w rfl
    rw [mem_primesAboveFinset, hunder, hw]
    exact hv
  · intro h ζ hζ hcong
    refine h ζ hζ fun u hu w hw ↦ ?_
    rw [mem_primesAboveFinset] at hu
    refine hcong (u.under (𝓞 F)) hu w ?_
    rw [← hw, hunder]

end Lib.BrumerStark
