module

public import Lib.BrumerStark.Statement.DyadicTarget
import Lib.BrumerStark.Assembly.DyadicMain
import Lib.BrumerStark.DeligneRibetPrime
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.Padics.PrincipalUnits

/-!
# Consumer Lemma `InertiaGrowth₂` (`DyadicInertiaGrowthProp`)

Proves `Lib.BrumerStark.dyadicInertiaGrowth : DyadicInertiaGrowthProp` (`G1` audit §1.4; BS2
Lemma 1.2(1)–(2), `L109–111`): for any CM field `E` with `[CMFieldWithRoot5040 E]`, `g₀ = [E⁺ : ℚ]`,
and `k₁ = Nat.log2 g₀ + 1` (so `g₀ < 2^{k₁}`), every `g ∈ Gal(Ω / E)` satisfying
`κ(g) ≡ 1 (mod 2^{k₁})` restricts on `H_b = E(μ_{2^b})` to an element of the inertia group of every
prime `Q` of `H_b` above `2`.

Proof structure:
1. For `b ≤ k₁`, `κ(g) ≡ 1 (mod 2^b)` forces `layerRestrictE 2 b g = 1`.
2. For `b > k₁`: `2 = ∏_{i odd < 2^b} (1 - ζ^i)` in `𝓞 H_b` gives `2^{b-1} ≤ e(Q / (2))`;
   `E / E⁺` is unramified at all finite primes (`isUnramifiedIn_of_hasPrimitiveRoot5040`), and
   `e(Q_{E⁺} / (2)) ≤ g₀ < 2^{k₁}`, so `|I_Q(H_b / E)| ≥ 2^{b - k₁}`.
3. Meanwhile, `Gal(H_b / E)` is a cyclic `2`-group embedding into `(ZMod (2^b))ˣ`, and the subgroup
   `{κ ≡ 1 mod 2^{k₁}}` has order `≤ 2^{b - k₁}`, hence lies inside `I_Q(H_b / E)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum New Lib.Iwasawa
  TauCeti.GlobalNumberFields
open scoped NumberField

namespace Lib.BrumerStark

namespace DyadicEq

/-- Restriction of `g : Gal(New.Ω / E)` to an `E`-automorphism of `layerField 2 E b`. -/
def layerRestrictOverE (E : Type) [Field E] [CMFieldWithRoot5040 E] (b : ℕ) :
    Gal(New.Ω / E) →* (layerField 2 E b ≃ₐ[E] layerField 2 E b) where
  toFun g :=
    { (layerRestrictE 2 b g).toRingEquiv with
      commutes' := fun a ↦ Subtype.ext (g.commutes a) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp]
theorem layerRestrictOverE_toRingEquiv (E : Type) [Field E] [CMFieldWithRoot5040 E] (b : ℕ)
    (g : Gal(New.Ω / E)) :
    (layerRestrictOverE E b g).toRingEquiv = (layerRestrictE 2 b g).toRingEquiv :=
  rfl

/-- If `2^n ∣ (u : ℤ_2) - 1` for a unit `u ∈ ℤ_2ˣ`, then `u ≡ 1 (mod 2^n)`. -/
theorem unitsToZModPow_eq_one_of_dvd {n : ℕ} (u : ℤ_[2]ˣ)
    (h : (2 : ℤ_[2]) ^ n ∣ (u : ℤ_[2]) - 1) :
    PadicInt.unitsToZModPow n u = 1 :=
  TauCeti.unitsToZModPow_eq_one_iff.mpr (TauCeti.mem_unitsPrincipal_iff.mpr h)

/-- For `b ≤ k`, `2^k ∣ κ(g) - 1` forces `layerRestrictE 2 b g = 1`. -/
theorem layerRestrictE_eq_one_of_le (E : Type) [Field E] [CMFieldWithRoot5040 E]
    {b k : ℕ} (hb : b ≤ k) (g : Gal(New.Ω / E))
    (hg : (2 : ℤ_[2]) ^ k ∣ ((New.cyclotomicChar New.Ω 2 g : ℤ_[2]ˣ) : ℤ_[2]) - 1) :
    layerRestrictE 2 b g = 1 := by
  have hu : PadicInt.unitsToZModPow b (New.cyclotomicChar New.Ω 2 g) = 1 :=
    unitsToZModPow_eq_one_of_dvd _ ((pow_dvd_pow (2 : ℤ_[2]) hb).trans hg)
  apply layerRestrictToE_prod_layerCycChar_injective 2 b
  ext1
  · simp
  · dsimp only
    rw [layerCycChar_layerRestrictE, New.cyclotomicCharMod_prime_pow_eq b, MonoidHom.comp_apply,
      map_one]
    apply Units.ext
    simpa using congrArg Units.val hu

/-- For `b ≥ 1`, every prime `Q` of `layerField 2 E b` above `2` has absolute ramification index
`e(Q / (2)) ≥ 2^{b - 1}` (since `(2) = (1 - ζ_{2^b})^{2^{b-1}}` in `𝓞 H_b`). -/
theorem two_pow_le_ramificationIdx_layerField (E : Type) [Field E] [CMFieldWithRoot5040 E]
    {b : ℕ} (hb : 1 ≤ b) (Q : Ideal (𝓞 (layerField 2 E b))) (hQp : Q.IsPrime)
    (hQ2 : (2 : 𝓞 (layerField 2 E b)) ∈ Q) :
    2 ^ (b - 1) ≤ Q.ramificationIdx ℤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : b ≠ 0)
  rw [Nat.add_sub_cancel]
  let H := layerField 2 E (k + 1)
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot New.Ω (2 ^ (k + 1))
  let ζH : H := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
  have hζH : IsPrimitiveRoot ζH (2 ^ (k + 1)) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
  have hζint : IsIntegral ℤ ζH := ⟨Polynomial.X ^ (2 ^ (k + 1)) - 1,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ two_ne_zero), by simp [hζH.pow_eq_one]⟩
  let ζ : 𝓞 H := ⟨ζH, hζint⟩
  have hζ : IsPrimitiveRoot ζ (2 ^ (k + 1)) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζH
  have hcyc := congrArg (Polynomial.eval (1 : 𝓞 H))
    (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [Polynomial.eval_one_cyclotomic_prime_pow] at hcyc
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hcyc
  have hdvd : (1 - ζ) ^ (2 ^ k) ∣ (2 : 𝓞 H) := by
    have hprod := Finset.prod_dvd_prod_of_dvd (fun _ ↦ 1 - ζ) (fun μ ↦ 1 - μ)
      (s := primitiveRoots (2 ^ (k + 1)) (𝓞 H)) fun μ hμ ↦ by
        rw [mem_primitiveRoots (pow_pos two_pos _)] at hμ
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
        simpa using one_sub_dvd_one_sub_pow ζ i
    rw [Finset.prod_const, hζ.card_primitiveRoots,
      Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)] at hprod
    simp only [Nat.succ_sub_one, show 2 - 1 = 1 from rfl, mul_one, ← hcyc] at hprod
    exact_mod_cast hprod
  have h1ζQ : 1 - ζ ∈ Q := by
    have hmem : ∏ μ ∈ primitiveRoots (2 ^ (k + 1)) (𝓞 H), (1 - μ) ∈ Q := by
      rw [← hcyc]; exact_mod_cast hQ2
    obtain ⟨μ, hμ, hμQ⟩ := hQp.prod_mem_iff.mp hmem
    rw [mem_primitiveRoots (pow_pos two_pos _)] at hμ
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    obtain ⟨c, hc⟩ := one_sub_dvd_one_sub_pow μ j
    rw [hj] at hc
    rw [hc]
    exact Q.mul_mem_right c hμQ
  have hQne : Q ≠ ⊥ := fun h0 ↦ two_ne_zero (Ideal.mem_bot.mp (h0 ▸ hQ2))
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp2_ne : p2 ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
  have hp2_max : p2.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  have hQlo : Q.LiesOver p2 := ⟨by
    refine hp2_max.eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_under, map_ofNat]
    exact hQ2⟩
  have hle_pow : Ideal.map (algebraMap ℤ (𝓞 H)) p2 ≤ Q ^ (2 ^ k) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    change (2 : 𝓞 H) ∈ Q ^ (2 ^ k)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_comm]
    exact Ideal.mul_mem_left _ c (Ideal.pow_mem_pow h1ζQ _)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p2 Q hp2_ne,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count
      (Ideal.map_ne_bot_of_ne_bot hp2_ne) hQp hQne]
  have hdvd_ideal : Q ^ (2 ^ k) ∣ Ideal.map (algebraMap ℤ (𝓞 H)) p2 := Ideal.dvd_iff_le.mpr hle_pow
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero _ hQne) (Ideal.map_ne_bot_of_ne_bot hp2_ne),
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime hQne hQp).irreducible,
    normalize_eq, Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le] at hdvd_ideal
  exact hdvd_ideal

/-- For `k₁ := Nat.log2 [E⁺ : ℚ] + 1 < b`, every prime `Q` of `layerField 2 E b` above `2` has
inertia group in `Gal(H_b / E)` of order at least `2^{b - k₁}`. -/
theorem card_inertia_layerField_over_E_ge (E : Type) [Field E] [CMFieldWithRoot5040 E]
    {b : ℕ} (hb : Nat.log2 (Module.finrank ℚ (maximalRealSubfield E)) + 1 < b)
    (Q : Ideal (𝓞 (layerField 2 E b))) (hQp : Q.IsPrime)
    (hQ2 : (2 : 𝓞 (layerField 2 E b)) ∈ Q) :
    2 ^ (b - (Nat.log2 (Module.finrank ℚ (maximalRealSubfield E)) + 1)) ≤
      Nat.card (Q.inertia (layerField 2 E b ≃ₐ[E] layerField 2 E b)) := by
  let F := maximalRealSubfield E
  let H := layerField 2 E b
  let k₁ := Nat.log2 (Module.finrank ℚ F) + 1
  have hb1 : 1 ≤ b := by omega
  have he2 := two_pow_le_ramificationIdx_layerField E hb1 Q hQp hQ2
  let P : Ideal (𝓞 E) := Q.under (𝓞 E)
  let vI : Ideal (𝓞 F) := P.under (𝓞 F)
  have hP_prime : P.IsPrime := Ideal.IsPrime.under (𝓞 E) Q
  have hvI_prime : vI.IsPrime := Ideal.IsPrime.under (𝓞 F) P
  have h2P : (2 : 𝓞 E) ∈ P := by rw [Ideal.mem_under, map_ofNat]; exact hQ2
  have hP_ne : P ≠ ⊥ := fun h0 ↦ two_ne_zero (Ideal.mem_bot.mp (h0 ▸ h2P))
  have h2vI : (2 : 𝓞 F) ∈ vI := by rw [Ideal.mem_under, map_ofNat]; exact h2P
  have hvI_ne : vI ≠ ⊥ := fun h0 ↦ two_ne_zero (Ideal.mem_bot.mp (h0 ▸ h2vI))
  let v : HeightOneSpectrum (𝓞 F) := ⟨vI, hvI_prime, hvI_ne⟩
  have hunr : Algebra.IsUnramifiedAt (𝓞 F) P :=
    isUnramifiedIn_of_hasPrimitiveRoot5040 E v P hP_prime ⟨rfl⟩
  have hP_ram : P.ramificationIdx (𝓞 F) = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr hunr
  have h_tower1 : Q.ramificationIdx ℤ = vI.ramificationIdx ℤ * Q.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower vI Q
  have h_tower2 : Q.ramificationIdx (𝓞 F) = P.ramificationIdx (𝓞 F) * Q.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_tower P Q
  rw [hP_ram, one_mul] at h_tower2
  rw [h_tower2] at h_tower1
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp2_max : p2.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  have hvI_lo : vI.LiesOver p2 := ⟨by
    refine hp2_max.eq_of_le (Ideal.IsPrime.under ℤ vI).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_under, map_ofNat]
    exact h2vI⟩
  have hvI_le : vI.ramificationIdx ℤ ≤ Module.finrank ℚ F := by
    have : Fintype (p2.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p2).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank p2 (𝓞 F)
    rw [RingOfIntegers.rank F] at hsum
    have hmem : (⟨vI, hvI_prime, hvI_lo⟩ : p2.primesOver (𝓞 F)) ∈ Finset.univ := Finset.mem_univ _
    have hterm := Finset.single_le_sum (f := fun q : p2.primesOver (𝓞 F) ↦
      q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _) hmem
    have hpos : 0 < vI.inertiaDeg ℤ := Ideal.inertiaDeg_pos vI ℤ
    nlinarith
  have hg₀_lt : Module.finrank ℚ F < 2 ^ k₁ := by
    dsimp [k₁]
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self one_lt_two _
  let : IsGalois E H := IsGalois.tower_top_of_isGalois F E H
  have hP_max : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne hP_prime
  have : Finite (𝓞 E ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne
  have hcard_in : Nat.card (Q.inertia (H ≃ₐ[E] H)) = Q.ramificationIdx (𝓞 E) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := H ≃ₐ[E] H) P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q (H ≃ₐ[E] H)]
  let res : (H ≃ₐ[E] H) →* (H ≃ₐ[F] H) :=
    { toFun := fun σ ↦ σ.restrictScalars F
      map_one' := by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  have hres_inj : Function.Injective res := fun σ₁ σ₂ h ↦ AlgEquiv.ext fun x ↦
    congrArg (fun τ : H ≃ₐ[F] H ↦ τ x) h
  have h2grp : IsPGroup 2 (H ≃ₐ[E] H) := (isPGroup_two_layerGal E b).of_injective res hres_inj
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (h2grp.to_subgroup (Q.inertia (H ≃ₐ[E] H)))
  rw [← hcard_in, hm] at h_tower1
  have hlt : 2 ^ (b - 1) < 2 ^ (k₁ + m) := by
    rw [pow_add]
    calc 2 ^ (b - 1) ≤ vI.ramificationIdx ℤ * 2 ^ m := h_tower1 ▸ he2
      _ < 2 ^ k₁ * 2 ^ m := Nat.mul_lt_mul_of_pos_right (hvI_le.trans_lt hg₀_lt) (pow_pos two_pos m)
  have hle_exp : b - k₁ ≤ m := by
    have := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
    omega
  rw [hm]
  exact Nat.pow_le_pow_right two_pos hle_exp

/-- In a finite cyclic `p`-group, subgroup containment is determined by cardinality. -/
theorem subgroup_le_of_card_le_of_isCyclic_of_isPGroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G) (hcyc : IsCyclic G) {H₁ H₂ : Subgroup G}
    (hcard : Nat.card H₁ ≤ Nat.card H₂) : H₁ ≤ H₂ := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hp.to_subgroup H₁)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hp.to_subgroup H₂)
  have hab : a ≤ b := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (ha ▸ hb ▸ hcard)
  have hdvd : Nat.card H₁ ∣ Nat.card H₂ := by
    rw [ha, hb]
    exact pow_dvd_pow p hab
  let S : Subgroup G :=
    { carrier := {z : G | z ^ Nat.card H₂ = 1}
      mul_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_pow, hx, hy, mul_one]
      one_mem' := one_pow _
      inv_mem' := fun hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; rw [inv_pow, hx, inv_one] }
  have hH₂_le : H₂ ≤ S := fun y hy ↦ by
    change y ^ Nat.card H₂ = 1
    exact congrArg (Subtype.val : H₂ → G) (pow_card_eq_one' (x := (⟨y, hy⟩ : H₂)))
  have hS_card : Nat.card S ≤ Nat.card H₂ := by
    classical
    let := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa [S] using IsCyclic.card_pow_eq_one_le (α := G) (n := Nat.card H₂) Nat.card_pos
  have hH₂_eq : H₂ = S := Subgroup.eq_of_le_of_card_ge hH₂_le hS_card
  rw [hH₂_eq]
  intro x hx
  change x ^ Nat.card H₂ = 1
  obtain ⟨m, hm⟩ := hdvd
  have hx1 : x ^ Nat.card H₁ = 1 :=
    congrArg (Subtype.val : H₁ → G) (pow_card_eq_one' (x := (⟨x, hx⟩ : H₁)))
  rw [hm, pow_mul, hx1, one_pow]

/-- For `1 ≤ k ≤ b`, the kernel of `(ZMod (2^b))ˣ →* (ZMod (2^k))ˣ` has cardinality `2^{b - k}`. -/
theorem card_ker_zmod_units_castHom {k b : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) :
    Nat.card (Units.map (ZMod.castHom (pow_dvd_pow 2 hkb) (ZMod (2 ^ k))).toMonoidHom).ker =
      2 ^ (b - k) := by
  let φ := Units.map (ZMod.castHom (pow_dvd_pow 2 hkb) (ZMod (2 ^ k))).toMonoidHom
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective (pow_dvd_pow 2 hkb)
  have hmul : Nat.card φ.ker * φ.ker.index = Nat.card (ZMod (2 ^ b))ˣ :=
    Subgroup.card_mul_index φ.ker
  have hcard_k : Nat.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
    simp
  have hcard_b : Nat.card (ZMod (2 ^ b))ˣ = 2 ^ (b - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < b)]
    simp
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ hsurj, Subgroup.card_top,
    hcard_k, hcard_b] at hmul
  have hexp : b - 1 = (b - k) + (k - 1) := by omega
  rw [hexp, pow_add] at hmul
  exact Nat.mul_right_cancel (pow_pos two_pos (k - 1)) hmul

/-- `Gal(layerField 2 E b / E)` is a cyclic `2`-group. -/
theorem isCyclic_and_isPGroup_layerGal_over_E (E : Type) [Field E] [CMFieldWithRoot5040 E]
    (b : ℕ) :
    IsCyclic (layerField 2 E b ≃ₐ[E] layerField 2 E b) ∧
      IsPGroup 2 (layerField 2 E b ≃ₐ[E] layerField 2 E b) := by
  let F := maximalRealSubfield E
  let H := layerField 2 E b
  let res : (H ≃ₐ[E] H) →* (H ≃ₐ[F] H) :=
    { toFun := fun σ ↦ σ.restrictScalars F
      map_one' := by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  have hres_inj : Function.Injective res := fun σ₁ σ₂ h ↦ AlgEquiv.ext fun x ↦
    congrArg (fun τ : H ≃ₐ[F] H ↦ τ x) h
  refine ⟨?_, (isPGroup_two_layerGal E b).of_injective res hres_inj⟩
  obtain ⟨g₀, hg₀⟩ := exists_generator_cycChar 2 E
  refine ⟨layerRestrictOverE E b g₀, fun σ ↦ ?_⟩
  have heps : layerEpsChar 2 b (res σ) = 1 := by
    have h1 : layerRestrictToE 2 b (res σ) = 1 := by
      ext a
      apply (algebraMap E H).injective
      rw [algebraMap_layerRestrictToE]
      exact σ.commutes a
    simp [layerEpsChar, h1]
  obtain ⟨k, hk⟩ := exists_zpow_layerRestrictE 2 b hg₀ (res σ) heps
  have hres_eq : res (layerRestrictOverE E b g₀) = layerRestrictE 2 b g₀ := by ext; rfl
  refine ⟨k, hres_inj ?_⟩
  dsimp only
  rw [zpow_natCast, map_pow, hres_eq, hk]

end DyadicEq

/-- **`InertiaGrowth₂`** (`T-DYEQ` / `T-ASM`; `G1` audit §1.4; BS2 Lemma 1.2(1)–(2) `L109–111`):
for `[CMFieldWithRoot5040 E]` and `k₁ = Nat.log2 [E⁺ : ℚ] + 1`, every `g ∈ Gal(Ω / E)` with
`2^{k₁} ∣ κ(g) - 1` restricts on `H_b = E(μ_{2^b})` into the inertia group of every prime of
`H_b` above `2`. -/
theorem dyadicInertiaGrowth : DyadicInertiaGrowthProp := by
  intro E _ _ b g hg Q hQp hQ2 a
  let F := maximalRealSubfield E
  let H := layerField 2 E b
  let k₁ := Nat.log2 (Module.finrank ℚ F) + 1
  by_cases hbk : b ≤ k₁
  · have h1 := DyadicEq.layerRestrictE_eq_one_of_le E hbk g hg
    rw [h1]
    change RingOfIntegers.mapRingEquiv (RingEquiv.refl H) a - a ∈ Q
    have hmap : RingOfIntegers.mapRingEquiv (RingEquiv.refl H) a = a := by
      apply RingOfIntegers.coe_injective; rfl
    rw [hmap, sub_self]
    exact Q.zero_mem
  · push Not at hbk
    obtain ⟨hcyc, h2grp⟩ := DyadicEq.isCyclic_and_isPGroup_layerGal_over_E E b
    let : CommGroup (H ≃ₐ[E] H) :=
      { mul_comm := fun x y ↦ by
          obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := H ≃ₐ[E] H)
          obtain ⟨m, rfl⟩ := hg₀ x
          obtain ⟨n, rfl⟩ := hg₀ y
          rw [← zpow_add, add_comm, zpow_add] }
    have : IsGalois E H := IsGalois.tower_top_of_isGalois F E H
    have : Finite (H ≃ₐ[E] H) := inferInstance
    let res : (H ≃ₐ[E] H) →* (H ≃ₐ[F] H) :=
      { toFun := fun σ ↦ σ.restrictScalars F
        map_one' := by ext; rfl
        map_mul' := fun _ _ ↦ by ext; rfl }
    have hres_inj : Function.Injective res := fun σ₁ σ₂ h ↦ AlgEquiv.ext fun x ↦
      congrArg (fun τ : H ≃ₐ[F] H ↦ τ x) h
    let ψ : (H ≃ₐ[E] H) →* (ZMod (2 ^ b))ˣ := (layerCycChar 2 b).comp res
    have hψ_inj : Function.Injective ψ := fun σ₁ σ₂ h ↦ hres_inj <|
      layerRestrictToE_prod_layerCycChar_injective 2 b <| Prod.ext
        (by
          ext x
          apply (algebraMap E H).injective
          rw [algebraMap_layerRestrictToE, algebraMap_layerRestrictToE]
          exact (σ₁.commutes x).trans (σ₂.commutes x).symm)
        h
    let red : (ZMod (2 ^ b))ˣ →* (ZMod (2 ^ k₁))ˣ :=
      Units.map (ZMod.castHom (pow_dvd_pow 2 hbk.le) (ZMod (2 ^ k₁))).toMonoidHom
    let H₁ : Subgroup (H ≃ₐ[E] H) := (red.comp ψ).ker
    have hH₁_card : Nat.card H₁ ≤ 2 ^ (b - k₁) := by
      have hinj : Function.Injective (fun x : H₁ ↦
          (⟨ψ x.1, x.2⟩ : red.ker)) := fun x y h ↦
        Subtype.ext (hψ_inj (congrArg Subtype.val h))
      calc Nat.card H₁ ≤ Nat.card red.ker := Nat.card_le_card_of_injective _ hinj
        _ = 2 ^ (b - k₁) := DyadicEq.card_ker_zmod_units_castHom (Nat.le_add_left 1 _) hbk.le
    have hH₂_card : 2 ^ (b - k₁) ≤ Nat.card (Q.inertia (H ≃ₐ[E] H)) :=
      DyadicEq.card_inertia_layerField_over_E_ge E hbk Q hQp hQ2
    have hle : H₁ ≤ Q.inertia (H ≃ₐ[E] H) :=
      DyadicEq.subgroup_le_of_card_le_of_isCyclic_of_isPGroup h2grp hcyc (hH₁_card.trans hH₂_card)
    have hg_mem : DyadicEq.layerRestrictOverE E b g ∈ H₁ := by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      change red (layerCycChar 2 b (res (DyadicEq.layerRestrictOverE E b g))) = 1
      have hres_eq : res (DyadicEq.layerRestrictOverE E b g) = layerRestrictE 2 b g := by
        ext; rfl
      have hval : layerCycChar 2 b (layerRestrictE 2 b g) =
          PadicInt.unitsToZModPow b (New.cyclotomicChar New.Ω 2 g) := by
        apply Units.ext
        rw [layerCycChar_layerRestrictE, New.cyclotomicCharMod_prime_pow_eq b, MonoidHom.comp_apply,
          PadicInt.coe_unitsToZModPow_apply]
        rfl
      rw [hres_eq, hval]
      change ZMod.unitsMap (pow_dvd_pow 2 hbk.le)
          (PadicInt.unitsToZModPow b (New.cyclotomicChar New.Ω 2 g)) = 1
      rw [PadicInt.unitsMap_unitsToZModPow]
      exact DyadicEq.unitsToZModPow_eq_one_of_dvd _ hg
    have hmem := (Ideal.mem_inertia.mp (hle hg_mem)) a
    convert hmem using 2
    apply RingOfIntegers.coe_injective
    rfl

end Lib.BrumerStark
