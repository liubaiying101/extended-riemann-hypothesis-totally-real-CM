module

public import Lib.HilbertModularForms.Newforms.LocalPrincipalSeries
import Lib.HilbertModularForms.Newforms.CasselmanIntertwining
import Lib.HilbertModularForms.Newforms.CasselmanIntertwiningBorel
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Tactic.TypeStar

/-!
# Local `GL₂(F_𝔭)` Casselman principal-series representation for ordinary eigenforms

Re-exports `LocalPrincipalSeries`, establishes continuity of `unramifiedLocChar` and
`localCentralChar`, and assembles `exists_localPrincipalSeries_equiv` and
`casselman_ordinary_principalSeries` matching `HilbertNewformProp.casselman_ordinary_principalSeries`
in `Interface/HilbertNewforms.lean`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- `unramifiedLocChar 𝔭 α` is locally constant on `(New.LocField 𝔭)ˣ`, hence continuous. -/
theorem continuous_unramifiedLocChar (𝔭 : HeightOneSpectrum (𝓞 F)) (α : ℂˣ) :
    Continuous (unramifiedLocChar 𝔭 α) := by
  refine MonoidHom.continuous_of_isOpen_ker (unramifiedLocChar 𝔭 α) ?_
  let U : Set (New.LocField 𝔭)ˣ :=
    {u | (u : New.LocField 𝔭) ∈ (New.LocInt 𝔭 : Set (New.LocField 𝔭)) ∧
      ((u⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) ∈ (New.LocInt 𝔭 : Set (New.LocField 𝔭))}
  have hU_open : IsOpen U :=
    ((Valued.isOpen_valuationSubring (New.LocField 𝔭)).preimage Units.continuous_val).inter
      ((Valued.isOpen_valuationSubring (New.LocField 𝔭)).preimage
        (Units.continuous_val.comp continuous_inv))
  have hU_sub : U ⊆ ((unramifiedLocChar 𝔭 α).ker : Set (New.LocField 𝔭)ˣ) := by
    intro u hu
    have hle : Valued.v (u : New.LocField 𝔭) ≤ 1 := hu.1
    have hinv : Valued.v ((u⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) ≤ 1 := hu.2
    have hv : Valued.v (u : New.LocField 𝔭) = 1 := by
      refine le_antisymm hle ?_
      calc (1 : WithZero (Multiplicative ℤ))
          = Valued.v (((u * u⁻¹ : (New.LocField 𝔭)ˣ) : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) := by
              rw [mul_inv_cancel, Units.val_one, map_one]
        _ = Valued.v (u : New.LocField 𝔭) *
              Valued.v ((u⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) := by
              rw [Units.val_mul, map_mul]
        _ ≤ Valued.v (u : New.LocField 𝔭) * 1 := mul_le_mul_of_nonneg_left hinv zero_le
        _ = Valued.v (u : New.LocField 𝔭) := mul_one _
    simp [MonoidHom.mem_ker, unramifiedLocChar, hv]
  have h1 : (1 : (New.LocField 𝔭)ˣ) ∈ U := ⟨one_mem _, by simp [one_mem]⟩
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU_open.mem_nhds h1) hU_sub)

/-- The local central character `localCentralChar ψ 𝔭` is continuous on `(New.LocField 𝔭)ˣ`. -/
theorem continuous_localCentralChar {𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : Continuous (localCentralChar ψ 𝔭) :=
  (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) ψ).continuous.comp
    (NumberField.IdeleClassGroup.continuous_ofAdicCompletion (𝓞 F) F 𝔭)

/-- **Casselman–Iwahori intertwining theorem:** assembles `exists_nonzero_equivariant_map_to_localPrincipalSeries`,
`injective_of_nonzero_equivariant_map_localSubrep`, and `localPrincipalSeries_irreducible` into
a `GL₂(F_𝔭)`-equivariant isomorphism `localSubrep 𝔭 f ≃ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂`. -/
theorem exists_localPrincipalSeries_equiv {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f)
    (hnondeg : let μ₁ := unramifiedLocChar 𝔭 α
      let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ) ∧
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ)⁻¹) :
    let μ₁ := unramifiedLocChar 𝔭 α
    let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
    ∃ e : localSubrep 𝔭 f ≃ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂,
      ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f),
        (e ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
          rightTranslate_mem_localSubrep 𝔭 f g v.2⟩).1 = fun x ↦ (e v).1 (x * g) := by
  intro μ₁ μ₂
  obtain ⟨Φ, hΦ0, hΦ_eq⟩ :=
    exists_nonzero_equivariant_map_to_localPrincipalSeries hk h𝔭 hf hf0 heig hU
  have hΦ_inj : Function.Injective Φ :=
    injective_of_nonzero_equivariant_map_localSubrep hk h𝔭 hf hf0 heig hU hnondeg Φ hΦ0 hΦ_eq
  have hμ₁ : IsUnramifiedLocChar 𝔭 μ₁ := isUnramifiedLocChar_unramifiedLocChar 𝔭 α
  have hμ₂ : Continuous μ₂ :=
    (continuous_localCentralChar ψ 𝔭).mul (continuous_unramifiedLocChar 𝔭 α).inv
  have hW_inv : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (φ : LocalPrincipalSeries 𝔭 μ₁ μ₂),
      φ ∈ LinearMap.range Φ →
        (⟨fun x ↦ φ.1 (x * g), localPrincipalSeries_rightTranslate_mem 𝔭 μ₁ μ₂ g φ.2⟩ :
          LocalPrincipalSeries 𝔭 μ₁ μ₂) ∈ LinearMap.range Φ := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
      rightTranslate_mem_localSubrep 𝔭 f g v.2⟩, Subtype.ext (hΦ_eq g v)⟩
  have hW_ne : LinearMap.range Φ ≠ ⊥ := by
    intro hbot
    apply hΦ0
    refine LinearMap.ext fun v ↦ ?_
    have hv : Φ v ∈ (⊥ : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)) :=
      hbot ▸ LinearMap.mem_range_self Φ v
    simpa using hv
  have hΦ_surj : Function.Surjective Φ :=
    LinearMap.range_eq_top.mp
      (localPrincipalSeries_irreducible 𝔭 hμ₁ hμ₂ hnondeg (LinearMap.range Φ) hW_inv hW_ne)
  exact ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, fun g v ↦ hΦ_eq g v⟩

private theorem prime_dvd_absNorm_of_mem {F : Type*} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime] {𝔭 : HeightOneSpectrum (𝓞 F)} (hℓ : (ℓ : 𝓞 F) ∈ 𝔭.asIdeal) :
    ℓ ∣ Ideal.absNorm 𝔭.asIdeal := by
  have hdiv : Ideal.absNorm 𝔭.asIdeal ∣ Ideal.absNorm (Ideal.span {(ℓ : 𝓞 F)}) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hℓ))
  have hspan : Ideal.absNorm (Ideal.span {(ℓ : 𝓞 F)}) =
      ℓ ^ Module.finrank ℤ (𝓞 F) := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast]
    simp [Int.natAbs_natCast]
  rw [hspan] at hdiv
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).mp hdiv
  rcases eq_or_ne m 0 with rfl | hm0
  · exfalso
    have hlt : 1 < Ideal.absNorm 𝔭.asIdeal := New.FinPlace.one_lt_q 𝔭
    rw [hm, pow_zero] at hlt
    exact lt_irrefl 1 hlt
  · rw [hm]
    exact dvd_pow_self ℓ hm0

private theorem not_isUnit_natCast_of_finite_padicInt
    (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] :
    ¬ IsUnit (ℓ : O) := by
  rintro ⟨u, hu⟩
  have hy : (ℓ : O) * (u⁻¹ : Oˣ) = 1 := by rw [← hu, Units.mul_inv]
  have hint : IsIntegral ℤ_[ℓ] ((u⁻¹ : Oˣ) : O) :=
    (Algebra.IsIntegral.of_finite ℤ_[ℓ] O).isIntegral _
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  let y : O := (u⁻¹ : Oˣ)
  let d : ℕ := p.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), algebraMap ℤ_[ℓ] O (p.coeff i) * y ^ i = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, d] using hp_eval
  have hmul : (ℓ : O) ^ d *
      ∑ i ∈ Finset.range (d + 1), algebraMap ℤ_[ℓ] O (p.coeff i) * y ^ i = 0 := by
    rw [hsum, mul_zero]
  rw [Finset.mul_sum] at hmul
  have hsplit : (ℓ : O) ^ d * (algebraMap ℤ_[ℓ] O (p.coeff d) * y ^ d) +
      ∑ i ∈ Finset.range d, (ℓ : O) ^ d * (algebraMap ℤ_[ℓ] O (p.coeff i) * y ^ i) = 0 := by
    rwa [Finset.sum_range_succ, add_comm] at hmul
  have hlead : (ℓ : O) ^ d * (algebraMap ℤ_[ℓ] O (p.coeff d) * y ^ d) = 1 := by
    rw [hp_monic.coeff_natDegree, map_one, one_mul, ← mul_pow, hy, one_pow]
  let m : ℤ_[ℓ] := ∑ i ∈ Finset.range d, p.coeff i * (ℓ : ℤ_[ℓ]) ^ (d - i)
  have hm_mem : m ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    refine Ideal.sum_mem _ fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hsub : 1 ≤ d - i := Nat.sub_pos_of_lt hi_lt
    have hp_non : (ℓ : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := PadicInt.p_nonunit
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hp_non _ hsub)
  have hm_eq : algebraMap ℤ_[ℓ] O m =
      ∑ i ∈ Finset.range d, (ℓ : O) ^ d * (algebraMap ℤ_[ℓ] O (p.coeff i) * y ^ i) := by
    simp only [m, map_sum, map_mul, map_pow, map_natCast]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := (Finset.mem_range.mp hi).le
    calc algebraMap ℤ_[ℓ] O (p.coeff i) * (ℓ : O) ^ (d - i)
        = algebraMap ℤ_[ℓ] O (p.coeff i) * (ℓ : O) ^ (d - i) * ((ℓ : O) * y) ^ i := by
            rw [hy, one_pow, mul_one]
      _ = (ℓ : O) ^ (d - i + i) * (algebraMap ℤ_[ℓ] O (p.coeff i) * y ^ i) := by
            rw [mul_pow, pow_add]; ring
      _ = (ℓ : O) ^ d * (algebraMap ℤ_[ℓ] O (p.coeff i) * y ^ i) := by
            rw [Nat.sub_add_cancel hi_le]
  have hzero : algebraMap ℤ_[ℓ] O (1 + m) = 0 := by
    rw [map_add, map_one, hm_eq, ← hlead, hsplit]
  have hunit1m : IsUnit (1 + m) := by
    by_contra hnu
    have hmem : 1 + m ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h1 : (1 : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      simpa using sub_mem hmem hm_mem
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[ℓ]).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact not_isUnit_zero (hzero ▸ hunit1m.map (algebraMap ℤ_[ℓ] O))

private theorem ringHom_injective_of_finite_padicInt
    (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (ι : O →+* ℂ) :
    Function.Injective ι := by
  have hnu : ¬ IsUnit (ℓ : O) := not_isUnit_natCast_of_finite_padicInt ℓ O
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ_dvd : ϖ ∣ (ℓ : O) := by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal]
    exact hnu
  have hιϖ : ι ϖ ≠ 0 := by
    intro h0
    rcases hϖ_dvd with ⟨c, hc⟩
    have hℓ0 : (ℓ : ℂ) = 0 := by
      calc (ℓ : ℂ) = ι (ℓ : O) := by simp
        _ = ι (ϖ * c) := by rw [hc]
        _ = ι ϖ * ι c := map_mul _ _ _
        _ = 0 := by rw [h0, zero_mul]
    exact (Fact.out : ℓ.Prime).ne_zero (Nat.cast_eq_zero.mp hℓ0)
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  rw [map_mul, map_pow] at hx
  have hv0 : ι (v : O) ≠ 0 := (v.isUnit.map ι).ne_zero
  rcases mul_eq_zero.mp hx with h | h
  · exact hv0 h
  · exact hιϖ (eq_zero_of_pow_eq_zero h)

/-- **Casselman's local `GL₂(F_𝔭)` principal-series theorem** for `ℓ`-ordinary eigenforms of
weight `k ≥ 3`, matching `HilbertNewformProp.casselman_ordinary_principalSeries` in frozen
Wave 0 seam `S-#5` (`Interface/HilbertNewforms.lean`). -/
theorem casselman_ordinary_principalSeries
    (ℓ : ℕ) [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℤ) (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (hℓ : (ℓ : 𝓞 F) ∈ 𝔭.asIdeal) (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (ι : O →+* ℂ) (u : Oˣ)
    (f : AdelicFn F) (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f = ι (u : O) • f) :
    ∃ (μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ)
      (e : localSubrep 𝔭 f ≃ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂),
      Continuous μ₁ ∧ Continuous μ₂ ∧ IsUnramifiedLocChar 𝔭 μ₁ ∧
      (μ₁ (New.uniformizer 𝔭) : ℂ) *
        (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = ι (u : O) ∧
      μ₁ * μ₂ = localCentralChar ψ 𝔭 ∧
      ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f),
        (e ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
          rightTranslate_mem_localSubrep 𝔭 f g v.2⟩).1 = fun x ↦ (e v).1 (x * g) := by
  let q : ℕ := Ideal.absNorm 𝔭.asIdeal
  have hq_pos_nat : 0 < q := New.FinPlace.q_pos 𝔭
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos_nat.ne'
  let qpowR : ℝ := (q : ℝ) ^ (((k : ℝ) - 1) / 2)
  have hqpowR_pos : 0 < qpowR := Real.rpow_pos_of_pos hq_pos _
  let qpow : ℂ := (qpowR : ℂ)
  have hqpow_ne : qpow ≠ 0 := Complex.ofReal_ne_zero.mpr hqpowR_pos.ne'
  let α : ℂˣ := Units.mk0 (ι (u : O) / qpow) (div_ne_zero (u.isUnit.map ι).ne_zero hqpow_ne)
  have hα_mul : (α : ℂ) * qpow = ι (u : O) := by
    simp only [α, Units.val_mk0, div_mul_cancel₀ _ hqpow_ne]
  have hU' : heckeU k 𝔫 (primeIdeal0 𝔭) f = ((α : ℂ) * qpow) • f := by rwa [hα_mul]
  let μ₁ := unramifiedLocChar 𝔭 α
  let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
  have hnondeg : (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠
        (New.FinPlace.q 𝔭 : ℂ) ∧
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠
        (New.FinPlace.q 𝔭 : ℂ)⁻¹ := by
    have hμ₁_unif : μ₁ (New.uniformizer 𝔭) = α := unramifiedLocChar_uniformizer 𝔭 α
    let ζ : ℂˣ := localCentralChar ψ 𝔭 (New.uniformizer 𝔭)
    have hμ₂_unif : (μ₂ (New.uniformizer 𝔭) : ℂ) = (ζ : ℂ) * (α : ℂ)⁻¹ := by
      simp [μ₂, ζ, hμ₁_unif]
    have hratio : (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) =
        (α : ℂ) ^ 2 / (ζ : ℂ) := by
      rw [hμ₁_unif, hμ₂_unif, div_mul_eq_div_div, div_inv_eq_mul, sq]
      ring
    have hk1_nat : 2 ≤ (k - 1).toNat := by omega
    let k1 : ℕ := (k - 1).toNat
    have hk1R : (k1 : ℝ) = (k : ℝ) - 1 := by
      have : (k1 : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hqpow_sq : qpow ^ 2 = (q : ℂ) ^ k1 := by
      have hR : qpowR ^ 2 = (q : ℝ) ^ k1 := by
        dsimp [qpowR]
        rw [← Real.rpow_natCast (q : ℝ) k1, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hq_pos.le]
        congr 1; linarith [hk1R]
      calc qpow ^ 2 = ((qpowR ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = (((q : ℝ) ^ k1 : ℝ) : ℂ) := by rw [hR]
        _ = (q : ℂ) ^ k1 := by push_cast; rfl
    have hα_sq : (α : ℂ) ^ 2 = (ι (u : O)) ^ 2 / (q : ℂ) ^ k1 := by
      rw [← hα_mul, mul_pow, hqpow_sq, mul_div_cancel_right₀ _ (pow_ne_zero _ hqC_ne)]
    obtain ⟨N, hN_pos, hN_pow⟩ := (HeckeCharacter.isFiniteOrder_iff _).mp
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter (𝔪 := narrowRayModulus 𝔫) ψ)
    have hζN_unit : ζ ^ N = 1 := by
      have h1 := hN_pow (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F 𝔭 (New.uniformizer 𝔭))
      simpa [ζ, localCentralChar] using h1
    have hζN : (ζ : ℂ) ^ N = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hζN_unit
    have hcontra : ∀ m : ℕ, 0 < m → (ι (u : O)) ^ (2 * N) = (q : ℂ) ^ m → False := by
      intro m hm hm_eq
      have hι_eq : ι ((u : O) ^ (2 * N)) = ι ((q : O) ^ m) := by
        simpa [map_pow, map_natCast] using hm_eq
      have hO_eq : (u : O) ^ (2 * N) = (q : O) ^ m :=
        ringHom_injective_of_finite_padicInt ℓ O ι hι_eq
      have hunit_pow : IsUnit ((q : O) ^ m) := hO_eq ▸ (u.isUnit.pow _)
      have hunit_q : IsUnit (q : O) := (isUnit_pow_iff hm.ne').mp hunit_pow
      have hdvd : (ℓ : O) ∣ (q : O) := by
        obtain ⟨t, ht⟩ := prime_dvd_absNorm_of_mem hℓ
        exact ⟨(t : O), by rw [show (q : O) = ((ℓ * t : ℕ) : O) from congrArg Nat.cast ht,
          Nat.cast_mul]⟩
      exact not_isUnit_natCast_of_finite_padicInt ℓ O (isUnit_of_dvd_unit hdvd hunit_q)
    constructor <;> intro hbad
    · have h1 : (ι (u : O)) ^ 2 = (ζ : ℂ) * (q : ℂ) ^ (k1 + 1) := by
        rw [hratio, hα_sq] at hbad
        change (ι (u : O)) ^ 2 / (q : ℂ) ^ k1 / (ζ : ℂ) = (q : ℂ) at hbad
        rw [div_eq_iff ζ.ne_zero, div_eq_iff (pow_ne_zero _ hqC_ne)] at hbad
        rw [hbad, pow_succ]; ring
      have h2 := congrArg (· ^ N) h1
      rw [← pow_mul, mul_pow, hζN, one_mul, ← pow_mul] at h2
      exact hcontra ((k1 + 1) * N) (Nat.mul_pos (Nat.succ_pos _) hN_pos) h2
    · have h1 : (ι (u : O)) ^ 2 = (ζ : ℂ) * (q : ℂ) ^ (k1 - 1) := by
        rw [hratio, hα_sq] at hbad
        change (ι (u : O)) ^ 2 / (q : ℂ) ^ k1 / (ζ : ℂ) = (q : ℂ)⁻¹ at hbad
        rw [div_eq_iff ζ.ne_zero, div_eq_iff (pow_ne_zero _ hqC_ne)] at hbad
        have hkq : (q : ℂ) ^ k1 = (q : ℂ) ^ (k1 - 1) * (q : ℂ) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hbad, hkq]
        calc (q : ℂ)⁻¹ * (ζ : ℂ) * ((q : ℂ) ^ (k1 - 1) * (q : ℂ))
            = (ζ : ℂ) * (q : ℂ) ^ (k1 - 1) * ((q : ℂ)⁻¹ * (q : ℂ)) := by ring
          _ = (ζ : ℂ) * (q : ℂ) ^ (k1 - 1) := by rw [inv_mul_cancel₀ hqC_ne, mul_one]
      have h2 := congrArg (· ^ N) h1
      rw [← pow_mul, mul_pow, hζN, one_mul, ← pow_mul] at h2
      exact hcontra ((k1 - 1) * N) (Nat.mul_pos (Nat.sub_pos_of_lt (by omega)) hN_pos) h2
  obtain ⟨e, he_eq⟩ := exists_localPrincipalSeries_equiv hk h𝔭 hf hf0 heig hU' hnondeg
  refine ⟨μ₁, μ₂, e, continuous_unramifiedLocChar 𝔭 α,
    (continuous_localCentralChar ψ 𝔭).mul (continuous_unramifiedLocChar 𝔭 α).inv,
    isUnramifiedLocChar_unramifiedLocChar 𝔭 α, ?_, ?_, he_eq⟩
  · simpa [μ₁, unramifiedLocChar_uniformizer] using hα_mul
  · simp [μ₂]

end Lib.HilbertModularForms
