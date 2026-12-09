module

public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneHelpers
public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneRay
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# `[F : ℚ] = 1` Valuation, `CuspPUnram`, `C_pkSpace`, and `constTermMap` Transport

Proves that `C.eA : 𝔸ᶠ[𝓞 F, F] ≃+* 𝔸ᶠ[𝓞 ℚ, ℚ]` preserves valuations at corresponding primes
(`finrankOneValued_eq`), `cuspInftyPred`, `CuspPUnram`, `adelicConstWeight`, `rawConstTerm`,
`constTermMap`, and constructs `finrankOneC_pkEquiv` commuting with `diamondCusp`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section ValuedAndCusps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_prime_gen (C : FinrankOneCore F) (w : HeightOneSpectrum (𝓞 F)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ w.asIdeal = Ideal.span {π} := by
  let J : (Ideal (𝓞 F))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  obtain ⟨c, hc⟩ := NarrowClassGroup.toClassGroup_surjective (ClassGroup.mk F (FractionalIdeal.mk0 F J))
  have hmk : ClassGroup.mk F (FractionalIdeal.mk0 F J) = 1 := by
    have : c = 1 := @Subsingleton.elim _ C.hsub_nc c 1
    rw [← hc, this, map_one]
  obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff.mp hmk
  have hmem : α ∈ (J.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    change α ∈ ((FractionalIdeal.mk0 F J).1 : Submodule (𝓞 F) F)
    rw [hα]
    exact Submodule.mem_span_singleton_self α
  obtain ⟨π, hπJ, hπα⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
  have hsp : w.asIdeal = Ideal.span {π} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπJ))
    intro b hb
    have hbF : (b : F) ∈ ((FractionalIdeal.mk0 F J).1 : Submodule (𝓞 F) F) :=
      (FractionalIdeal.mem_coeIdeal _).mpr ⟨b, hb, rfl⟩
    rw [hα, Submodule.mem_span_singleton] at hbF
    obtain ⟨r, hr⟩ := hbF
    have hr' : algebraMap (𝓞 F) F (r * π) = algebraMap (𝓞 F) F b := by
      simpa [Algebra.smul_def, ← hπα, map_mul] using hr
    have hb_eq : b = r * π := (FaithfulSMul.algebraMap_injective (𝓞 F) F hr').symm
    rw [hb_eq, Ideal.mem_span_singleton]
    exact dvd_mul_left π r
  have hπ0 : π ≠ 0 := fun h ↦ w.ne_bot (by rw [hsp, h, Ideal.span_singleton_eq_bot])
  exact ⟨π, hπ0, hsp⟩

private lemma valued_int_eq {K : Type} [Field K] [NumberField K]
    (u : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (u.adicCompletion K) r) = u.intValuation r :=
  (u.valuedAdicCompletion_eq_valuation (K := K) r).trans (u.valuation_of_algebraMap r)

private lemma valued_prime_gen_eq {K : Type} [Field K] [NumberField K]
    (u : HeightOneSpectrum (𝓞 K)) {π : 𝓞 K} (hπ0 : π ≠ 0) (hπ : u.asIdeal = Ideal.span {π}) :
    Valued.v (algebraMap (𝓞 K) (u.adicCompletion K) π) = WithZero.exp (-1) := by
  rw [valued_int_eq]
  have hle1 : u.intValuation π ≤ WithZero.exp (-1) :=
    (u.intValuation_le_pow_iff_dvd π 1).mpr (by rw [pow_one, hπ])
  have hnot2 : ¬ u.intValuation π ≤ WithZero.exp (-2) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, u.intValuation_le_pow_iff_dvd, ← hπ]
    intro hdvd
    have hle := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rw [map_pow, sq] at hle
    have h2 : 2 ≤ Ideal.absNorm u.asIdeal := by
      rcases Nat.lt_trichotomy (Ideal.absNorm u.asIdeal) 1 with h | h | h
      · exact absurd (Ideal.absNorm_eq_zero_iff.mp (Nat.lt_one_iff.mp h)) u.ne_bot
      · exact absurd (Ideal.absNorm_eq_one_iff.mp h) u.isPrime.ne_top
      · exact h
    have hpos : 0 < Ideal.absNorm u.asIdeal := by omega
    have hle' := Nat.le_of_dvd hpos hle
    nlinarith
  have hne0 : u.intValuation π ≠ 0 := u.intValuation_ne_zero π hπ0
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne0
  have hle1' : Multiplicative.toAdd m ≤ -1 := by
    rw [← hm] at hle1; exact WithZero.coe_le_coe.mp hle1
  have hnot2' : ¬ Multiplicative.toAdd m ≤ -2 := by
    rw [← hm] at hnot2; exact mt WithZero.coe_le_coe.mpr hnot2
  have hm_eq : Multiplicative.toAdd m = -1 := by omega
  rw [← hm]
  exact congrArg WithZero.coe (Multiplicative.toAdd.injective hm_eq)

private lemma valued_unit_at_prime_eq_one {K : Type} [Field K] [NumberField K]
    (u : HeightOneSpectrum (𝓞 K)) {d : 𝓞 K} (hd : d ∉ u.asIdeal) :
    Valued.v (algebraMap (𝓞 K) (u.adicCompletion K) d) = 1 := by
  rw [valued_int_eq]
  have hle0 : u.intValuation d ≤ 1 := u.intValuation_le_one d
  have hnot1 : ¬ u.intValuation d ≤ WithZero.exp (-1) := by
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, u.intValuation_le_pow_iff_dvd, pow_one,
      Ideal.dvd_span_singleton]
    exact hd
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ zero_mem _)
  have hne0 : u.intValuation d ≠ 0 := u.intValuation_ne_zero d hd0
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne0
  have hle0' : Multiplicative.toAdd m ≤ 0 := by
    rw [← hm] at hle0; exact WithZero.coe_le_coe.mp hle0
  have hnot1' : ¬ Multiplicative.toAdd m ≤ -1 := by
    rw [← hm] at hnot1; exact mt WithZero.coe_le_coe.mpr hnot1
  have hm_eq : Multiplicative.toAdd m = 0 := by omega
  rw [← hm]
  exact congrArg WithZero.coe (Multiplicative.toAdd.injective hm_eq)

private lemma valued_le_exp_neg_iff_exists_clear {K : Type} [Field K] [NumberField K]
    (u : HeightOneSpectrum (𝓞 K)) (hprinc : ∀ u' : HeightOneSpectrum (𝓞 K),
      ∃ π' : 𝓞 K, π' ≠ 0 ∧ u'.asIdeal = Ideal.span {π'})
    {π : 𝓞 K} (hπ0 : π ≠ 0) (hπ : u.asIdeal = Ideal.span {π})
    (x : 𝔸ᶠ[𝓞 K, K]) (m : ℤ) :
    Valued.v (x u) ≤ WithZero.exp (-m) ↔
      ∃ d : 𝓞 K, d ∉ u.asIdeal ∧ d ≠ 0 ∧
        algebraMap K 𝔸ᶠ[𝓞 K, K] ((d : K) * ((π : K) ^ m)⁻¹) * x ∈ integralAdeles (𝓞 K) K := by
  have hπK : (π : K) ≠ 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hπ0
  have hvπ : Valued.v (algebraMap K (u.adicCompletion K) (π : K)) = WithZero.exp (-1) := by
    simpa [IsScalarTower.algebraMap_apply (𝓞 K) K (u.adicCompletion K) π] using
      valued_prime_gen_eq u hπ0 hπ
  have hv_pow : Valued.v (algebraMap K (u.adicCompletion K) ((π : K) ^ m)⁻¹) =
      WithZero.exp m := by
    simp only [map_inv₀, map_zpow₀, hvπ]
    change ((WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ m)⁻¹ =
      WithZero.coe (Multiplicative.ofAdd m)
    rw [← WithZero.coe_zpow, ← WithZero.coe_inv, ← ofAdd_zsmul, ← ofAdd_neg]
    simp
  constructor
  · intro hx
    let y : 𝔸ᶠ[𝓞 K, K] := algebraMap K 𝔸ᶠ[𝓞 K, K] ((π : K) ^ m)⁻¹ * x
    have hyu : Valued.v (y u) ≤ 1 := by
      change Valued.v (algebraMap K (u.adicCompletion K) ((π : K) ^ m)⁻¹ * x u) ≤ 1
      rw [map_mul, hv_pow]
      calc WithZero.exp m * Valued.v (x u) ≤ WithZero.exp m * WithZero.exp (-m) :=
            mul_le_mul_of_nonneg_left hx zero_le
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    let S : Set (HeightOneSpectrum (𝓞 K)) := {u' | y u' ∉ u'.adicCompletionIntegers K}
    have hSfin : S.Finite := y.2
    let Sf : Finset (HeightOneSpectrum (𝓞 K)) := hSfin.toFinset
    have huS : u ∉ Sf := by
      simp [Sf, S, mem_adicCompletionIntegers, hyu]
    choose π' hπ'0 hπ' using hprinc
    have hclear (u' : HeightOneSpectrum (𝓞 K)) : ∃ n : ℕ,
        Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) (π' u' ^ n) * y u') ≤ 1 := by
      rcases eq_or_ne (Valued.v (y u')) 0 with hy0 | hy0
      · exact ⟨0, by simp [hy0]⟩
      obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp hy0
      let n : ℕ := (Multiplicative.toAdd r).toNat
      refine ⟨n, ?_⟩
      have hvn : Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) (π' u' ^ n)) =
          WithZero.exp (-(n : ℤ)) := by
        rw [map_pow, map_pow, valued_prime_gen_eq u' (hπ'0 u') (hπ' u'), ← WithZero.exp_nsmul]
        simp
      rw [map_mul, hvn, ← hr]
      change WithZero.exp (-(n : ℤ)) * WithZero.exp (Multiplicative.toAdd r) ≤ WithZero.exp 0
      rw [← WithZero.exp_add, WithZero.exp_le_exp]
      omega
    choose n hn using hclear
    let d : 𝓞 K := ∏ u' ∈ Sf, π' u' ^ n u'
    have hd_not : d ∉ u.asIdeal := by
      intro hd
      rw [u.isPrime.prod_mem_iff] at hd
      obtain ⟨u', hu', hpow⟩ := hd
      have hmem : π' u' ∈ u.asIdeal := u.isPrime.mem_of_pow_mem _ hpow
      have hle : u'.asIdeal ≤ u.asIdeal := by rw [hπ' u', Ideal.span_singleton_le_iff_mem]; exact hmem
      have heq : u' = u := HeightOneSpectrum.ext ((u'.isMaximal).eq_of_le u.isPrime.ne_top hle)
      exact huS (heq ▸ hu')
    have hd0 : d ≠ 0 := fun h ↦ hd_not (h ▸ zero_mem _)
    refine ⟨d, hd_not, hd0, mem_integralAdeles.mpr fun u' ↦ ?_⟩
    rw [mem_adicCompletionIntegers]
    have hprod : algebraMap K 𝔸ᶠ[𝓞 K, K] ((d : K) * ((π : K) ^ m)⁻¹) * x =
        algebraMap K 𝔸ᶠ[𝓞 K, K] (d : K) * y := by
      simp [y, map_mul, mul_assoc]
    rw [hprod]
    change Valued.v (algebraMap K (u'.adicCompletion K) (d : K) * y u') ≤ 1
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) K (u'.adicCompletion K) d]
    by_cases hu' : u' ∈ Sf
    · obtain ⟨q, hq⟩ : π' u' ^ n u' ∣ d := Finset.dvd_prod_of_mem _ hu'
      calc Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) d * y u')
          = Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) q *
              (algebraMap (𝓞 K) (u'.adicCompletion K) (π' u' ^ n u') * y u')) := by
            rw [hq, mul_comm (π' u' ^ n u') q]; simp only [map_mul, mul_assoc]
        _ = Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) q) *
              Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) (π' u' ^ n u') * y u') :=
            map_mul Valued.v _ _
        _ ≤ 1 * 1 := mul_le_mul (by
              rw [valued_int_eq]
              exact u'.intValuation_le_one q) (hn u') zero_le zero_le_one
        _ = 1 := one_mul 1
    · have hyu' : Valued.v (y u') ≤ 1 := by
        by_contra hgt
        exact hu' (hSfin.mem_toFinset.mpr (by simpa [S, mem_adicCompletionIntegers] using hgt))
      calc Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) d * y u')
          = Valued.v (algebraMap (𝓞 K) (u'.adicCompletion K) d) * Valued.v (y u') := map_mul _ _ _
        _ ≤ 1 * 1 := mul_le_mul (by
            rw [valued_int_eq]
            exact u'.intValuation_le_one d) hyu' zero_le zero_le_one
        _ = 1 := one_mul 1
  · rintro ⟨d, hd, -, hc⟩
    have hc_u : Valued.v (algebraMap K (u.adicCompletion K) ((d : K) * ((π : K) ^ m)⁻¹) * x u) ≤ 1 := by
      have h := mem_integralAdeles.mp hc u
      rw [mem_adicCompletionIntegers] at h
      exact h
    have hvd : Valued.v (algebraMap K (u.adicCompletion K) (d : K)) = 1 := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) K (u.adicCompletion K) d]
      exact valued_unit_at_prime_eq_one u hd
    simp only [map_mul, hvd, hv_pow, one_mul] at hc_u
    calc Valued.v (x u) = WithZero.exp (-m) * (WithZero.exp m * Valued.v (x u)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-m) * 1 := mul_le_mul_of_nonneg_left hc_u zero_le
      _ = WithZero.exp (-m) := mul_one _

theorem finrankOneValued_eq (C : FinrankOneCore F) (x : 𝔸ᶠ[𝓞 F, F])
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Valued.v ((C.eA x) v) = Valued.v (x (finrankOnePlaceEquiv C v)) := by
  let w := finrankOnePlaceEquiv C v
  obtain ⟨π, hπ0, hπ⟩ := exists_prime_gen C w
  let πℚ := C.eO π
  have hπℚ0 : πℚ ≠ 0 := fun h ↦ hπ0 (C.eO.injective (h.trans (map_zero C.eO).symm))
  have hπℚ : v.asIdeal = Ideal.span {πℚ} := by
    have hmap : v.asIdeal = w.asIdeal.map C.eO.toRingHom := Ideal.ext fun b ↦ by
      rw [Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective]
      exact ⟨fun hb ↦ ⟨C.eO.symm b, (mem_placeEquiv_iff C v _).mpr (by simpa using hb),
          C.eO.apply_symm_apply b⟩,
        fun ⟨a, ha, hab⟩ ↦ hab ▸ (mem_placeEquiv_iff C v a).mp ha⟩
    rw [hmap, hπ, Ideal.map_span, Set.image_singleton]
    rfl
  have hprincℚ : ∀ v' : HeightOneSpectrum (𝓞 ℚ),
      ∃ π' : 𝓞 ℚ, π' ≠ 0 ∧ v'.asIdeal = Ideal.span {π'} := fun v' ↦ by
    obtain ⟨π', h0, hsp⟩ := exists_prime_gen C (finrankOnePlaceEquiv C v')
    refine ⟨C.eO π', fun h ↦ h0 (C.eO.injective (h.trans (map_zero C.eO).symm)), ?_⟩
    exact Ideal.ext fun b ↦ by
      rw [Ideal.mem_span_singleton]
      have hb : b ∈ v'.asIdeal ↔ C.eO.symm b ∈ (finrankOnePlaceEquiv C v').asIdeal := by
        rw [mem_placeEquiv_iff, C.eO.apply_symm_apply]
      rw [hb, hsp, Ideal.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨C.eO a, C.eO.symm.injective (by simp [ha])⟩,
        fun ⟨b', hb'⟩ ↦ ⟨C.eO.symm b', C.eO.injective (by simp [hb'])⟩⟩
  have hle_iff (k : ℤ) : Valued.v ((C.eA x) v) ≤ WithZero.exp k ↔ Valued.v (x w) ≤ WithZero.exp k := by
    rw [show k = -(-k) from (neg_neg k).symm,
      valued_le_exp_neg_iff_exists_clear v hprincℚ hπℚ0 hπℚ (C.eA x) (-k),
      valued_le_exp_neg_iff_exists_clear w (exists_prime_gen C) hπ0 hπ x (-k)]
    refine ⟨fun ⟨dℚ, hdℚ, hdℚ0, hc⟩ ↦ ⟨C.eO.symm dℚ, ?_, ?_, ?_⟩,
      fun ⟨d, hd, hd0, hc⟩ ↦ ⟨C.eO d, ?_, ?_, ?_⟩⟩
    · intro hd; exact hdℚ (by simpa using (mem_placeEquiv_iff C v (C.eO.symm dℚ)).mp hd)
    · exact fun h ↦ hdℚ0 (C.eO.symm.injective (h.trans (map_zero C.eO.symm).symm))
    · have halg : C.eA (algebraMap F 𝔸ᶠ[𝓞 F, F] ((C.eO.symm dℚ : F) * ((π : F) ^ (-k))⁻¹) * x) =
          algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] ((dℚ : ℚ) * ((πℚ : ℚ) ^ (-k))⁻¹) * C.eA x := by
        rw [map_mul, C.heA_alg, map_mul, map_inv₀, map_zpow₀, ← C.heO, C.eO.apply_symm_apply,
          show πℚ = C.eO π from rfl, ← C.heO]
      exact (C.heA_int _).mp (halg.symm ▸ hc)
    · intro hdℚ; exact hd ((mem_placeEquiv_iff C v d).mpr hdℚ)
    · exact fun h ↦ hd0 (C.eO.injective (h.trans (map_zero C.eO).symm))
    · have halg : C.eA (algebraMap F 𝔸ᶠ[𝓞 F, F] ((d : F) * ((π : F) ^ (-k))⁻¹) * x) =
          algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] ((C.eO d : ℚ) * ((πℚ : ℚ) ^ (-k))⁻¹) * C.eA x := by
        rw [map_mul, C.heA_alg, map_mul, map_inv₀, map_zpow₀, ← C.heO d,
          show πℚ = C.eO π from rfl, ← C.heO π]
      rw [← halg, C.heA_int]
      exact hc
  rcases eq_or_ne (Valued.v ((C.eA x) v)) 0 with hq0 | hq0 <;>
      rcases eq_or_ne (Valued.v (x w)) 0 with hw0 | hw0
  · rw [hq0, hw0]
  · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp hw0
    have h1 := (hle_iff (Multiplicative.toAdd r - 1)).mp (by simp [hq0])
    rw [← hr] at h1
    have h2 := WithZero.coe_le_coe.mp h1
    change Multiplicative.toAdd r ≤ Multiplicative.toAdd r - 1 at h2
    omega
  · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp hq0
    have h1 := (hle_iff (Multiplicative.toAdd r - 1)).mpr (by simp [hw0])
    rw [← hr] at h1
    have h2 := WithZero.coe_le_coe.mp h1
    change Multiplicative.toAdd r ≤ Multiplicative.toAdd r - 1 at h2
    omega
  · obtain ⟨r₁, hr₁⟩ := WithZero.ne_zero_iff_exists.mp hq0
    obtain ⟨r₂, hr₂⟩ := WithZero.ne_zero_iff_exists.mp hw0
    have h1 := (hle_iff (Multiplicative.toAdd r₂)).mpr (by rw [← hr₂]; rfl)
    have h2 := (hle_iff (Multiplicative.toAdd r₁)).mp (by rw [← hr₁]; rfl)
    rw [← hr₁] at h1; rw [← hr₂] at h2
    have h1' := WithZero.coe_le_coe.mp h1
    have h2' := WithZero.coe_le_coe.mp h2
    have hr : r₁ = r₂ := Multiplicative.toAdd.injective (le_antisymm h1' h2')
    rw [← hr₁, ← hr₂, hr]

end ValuedAndCusps

end Lib.HilbertModularForms.Geometry.Engine
