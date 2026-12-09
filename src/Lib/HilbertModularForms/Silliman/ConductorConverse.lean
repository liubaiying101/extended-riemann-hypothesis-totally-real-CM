module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.DyadicEq.InertiaNorm

/-!
# Admissible-modulus conductor converse and prime support

Determines the prime support of an admissible narrow modulus `narrowRayModulus 𝔠` using class
field theory (`TauCeti.ClassFieldTheory.IsAdmissibleModulus.mem_support_of_ramified`):

* `dvd_conductor_of_mem_ramifiedPrimeSet`: for any abelian extension `H / F`, admissible narrow
  modulus `narrowRayModulus 𝔠`, and ramified prime set `Sram`, every `v ∈ Sram` divides `𝔠`.
* For `OddHMFSetup`: `S.Sram ⊆ primesDividing F ℓ`, `v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram`,
  `S.Sram = ∅ → S.𝔠 = 1`, and `S.Sram.Nonempty → S.𝔠 ≠ 1`.
* For `DyadicData` with `D.τ ≠ 1`: every `v ∈ D.S = primesDividing F 2` is ramified in `H / F`
  (since `D.τ ≠ 1` lies in the inertia group of every prime of `H` above `2`), hence divides every
  admissible narrow modulus `𝔠`, giving `v.asIdeal ∣ 𝔠.1 ↔ v ∈ D.S` and `𝔠 ≠ 1`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory Lib.BrumerStark Lib.Iwasawa
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman

section General

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- **Conductor converse:** every prime ramified in an abelian extension `H / F` divides every
admissible narrow modulus `𝔠` of `H / F`. -/
theorem dvd_conductor_of_not_isUnramifiedIn [IsAbelianGalois F H] {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) {v : HeightOneSpectrum (𝓞 F)}
    (hram : ¬ Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    v.asIdeal ∣ 𝔠.1 := by
  have hex : ∃ (Q : Ideal (𝓞 H)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
      ¬ Algebra.IsUnramifiedAt (𝓞 F) Q := by
    by_contra hall
    push Not at hall
    exact hram fun Q hQp hQlo ↦ hall Q hQp hQlo
  obtain ⟨Q, hQp, hQlo, hQram⟩ := hex
  have hmem : v ∈ (narrowRayModulus 𝔠).support := hadm.mem_support_of_ramified v Q hQram
  exact (Modulus.mem_support_iff (narrowRayModulus 𝔠) v).mp hmem

/-- Every prime in `Sram` (`IsRamifiedPrimeSet F H Sram`) divides any admissible narrow modulus
`𝔠` of `H / F`. -/
theorem dvd_conductor_of_mem_ramifiedPrimeSet [IsAbelianGalois F H]
    {Sram : Finset (HeightOneSpectrum (𝓞 F))} (hSram : IsRamifiedPrimeSet F H Sram)
    {𝔠 : (Ideal (𝓞 F))⁰} (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram) :
    v.asIdeal ∣ 𝔠.1 :=
  dvd_conductor_of_not_isUnramifiedIn hadm ((hSram v).mp hv)

/-- Combined with the upper-bound hypothesis `∀ v, v.asIdeal ∣ 𝔠.1 → v ∈ Sram`, an admissible
narrow modulus has exact prime support `Sram`. -/
theorem dvd_conductor_iff_mem_ramifiedPrimeSet [IsAbelianGalois F H]
    {Sram : Finset (HeightOneSpectrum (𝓞 F))} (hSram : IsRamifiedPrimeSet F H Sram)
    {𝔠 : (Ideal (𝓞 F))⁰} (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 → v ∈ Sram)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ 𝔠.1 ↔ v ∈ Sram :=
  ⟨h𝔠 v, dvd_conductor_of_mem_ramifiedPrimeSet hSram hadm⟩

/-- A nonzero ideal of `𝓞 F` with no prime ideal divisors is `1` (the unit ideal `⊤`). -/
theorem ideal0_eq_one_of_forall_not_dvd {𝔠 : (Ideal (𝓞 F))⁰}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔠.1) :
    𝔠 = 1 := by
  apply Subtype.ext
  rw [Submonoid.coe_one, Ideal.one_eq_top]
  by_contra hne
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal 𝔠.1 hne
  have hMbot : M ≠ ⊥ := fun hbot ↦
    nonZeroDivisors.ne_zero 𝔠.2 (by rw [Ideal.zero_eq_bot]; exact le_bot_iff.mp (hle.trans hbot.le))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hMmax.isPrime, hMbot⟩
  exact h v (Ideal.dvd_iff_le.mpr hle)

end General

section OddSetup

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- In `OddHMFSetup`, every prime in `S.Sram` lies above `ℓ`. -/
theorem oddHMFSetup_Sram_subset_primesDividing (S : OddHMFSetup ℓ F H) :
    S.Sram ⊆ primesDividing F ℓ := by
  intro v hv
  rw [mem_primesDividing]
  by_contra hnot
  exact (S.hSram v).mp hv (S.D.hram v hnot)

/-- In `OddHMFSetup`, the prime divisors of `S.𝔠` are precisely the primes in `S.Sram`. -/
theorem oddHMFSetup_dvd_conductor_iff (S : OddHMFSetup ℓ F H) (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram :=
  dvd_conductor_iff_mem_ramifiedPrimeSet S.hSram S.hadm S.h𝔠 v

/-- Case 1 (`S.Sram = ∅`) implies `S.𝔠 = 1`. -/
theorem oddHMFSetup_conductor_eq_one_of_Sram_eq_empty (S : OddHMFSetup ℓ F H)
    (hS : S.Sram = ∅) :
    S.𝔠 = 1 :=
  ideal0_eq_one_of_forall_not_dvd fun v hv ↦ by
    have hvmem := S.h𝔠 v hv
    rw [hS] at hvmem
    exact Finset.notMem_empty v hvmem

/-- Case 2 (`S.Sram.Nonempty`) implies `S.𝔠 ≠ 1`. -/
theorem oddHMFSetup_conductor_ne_one_of_Sram_nonempty (S : OddHMFSetup ℓ F H)
    (hS : S.Sram.Nonempty) :
    S.𝔠 ≠ 1 := by
  obtain ⟨v, hv⟩ := hS
  intro h1
  have hdvd : v.asIdeal ∣ S.𝔠.1 := (oddHMFSetup_dvd_conductor_iff S v).mpr hv
  rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hdvd
  exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))

/-- In `OddHMFSetup`, `S.𝔠 = 1` if and only if `S.Sram = ∅`. -/
theorem oddHMFSetup_conductor_eq_one_iff (S : OddHMFSetup ℓ F H) :
    S.𝔠 = 1 ↔ S.Sram = ∅ :=
  ⟨fun h1 ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      oddHMFSetup_conductor_ne_one_of_Sram_nonempty S ⟨v, hv⟩ h1,
    oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S⟩

end OddSetup

section DyadicSetup

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- In `DyadicData`, `D.S` is equal to `primesDividing F 2`. -/
theorem dyadicData_S_eq_primesDividing (D : DyadicData F H) :
    D.S = primesDividing F 2 := by
  ext v
  rw [mem_primesDividing]
  exact ⟨D.hS_two v, D.hS_all v⟩

/-- For `DyadicData` with `D.τ ≠ 1`, every prime `v ∈ D.S = S_2(F)` is ramified in `H / F`
because `D.τ` is a nontrivial element of the inertia group at every prime of `H` above `v`. -/
theorem dyadicData_not_isUnramifiedIn_of_tau_ne_one (D : DyadicData F H) (hτ : D.τ ≠ 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ D.S) :
    ¬ Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := by
  intro hunr
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  have hQ2 : (2 : 𝓞 H) ∈ Q := by
    rw [← map_ofNat (algebraMap (𝓞 F) (𝓞 H)) 2, ← Ideal.mem_comap, ← Ideal.under_def, ← hQlo.over]
    exact D.hS_two v hv
  have hτ_inert : D.τ ∈ Q.inertia (H ≃ₐ[F] H) := Ideal.mem_inertia.mpr fun a ↦ by
    rw [show D.τ • a = RingOfIntegers.mapRingEquiv D.τ.toRingEquiv a from
      RingOfIntegers.coe_injective (NumberField.algebraMap_smul_eq_apply D.τ a)]
    exact D.hτ Q hQp hQ2 a
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hQunr : Algebra.IsUnramifiedAt (𝓞 F) Q := hunr Q hQp hQlo
  have hcard : Nat.card (Q.inertia (H ≃ₐ[F] H)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := H ≃ₐ[F] H) v.asIdeal Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q (H ≃ₐ[F] H),
      Ideal.ramificationIdx_eq_one_iff.mpr hQunr]
  have hsub : Subsingleton (Q.inertia (H ≃ₐ[F] H)) :=
    (Finite.card_le_one_iff_subsingleton).mp hcard.le
  exact hτ (congrArg Subtype.val (Subsingleton.elim (⟨D.τ, hτ_inert⟩ : Q.inertia (H ≃ₐ[F] H)) 1))

/-- For `DyadicData` with `D.τ ≠ 1`, every prime `v ∈ D.S = S_2(F)` divides any admissible narrow
modulus `𝔠` of `H / F`. -/
theorem dyadicData_dvd_conductor_of_tau_ne_one (D : DyadicData F H) (hτ : D.τ ≠ 1)
    {𝔠 : (Ideal (𝓞 F))⁰} (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ D.S) :
    v.asIdeal ∣ 𝔠.1 :=
  dvd_conductor_of_not_isUnramifiedIn hadm (dyadicData_not_isUnramifiedIn_of_tau_ne_one D hτ hv)

/-- For `DyadicData` with `D.τ ≠ 1` and an admissible narrow modulus `𝔠` supported inside `D.S`,
`𝔠` has exact prime support `D.S` and `𝔠 ≠ 1`. -/
theorem dyadicData_dvd_conductor_iff_of_tau_ne_one (D : DyadicData F H) (hτ : D.τ ≠ 1)
    {𝔠 : (Ideal (𝓞 F))⁰} (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 → v ∈ D.S) :
    (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 ↔ v ∈ D.S) ∧ 𝔠 ≠ 1 := by
  refine ⟨fun v ↦ ⟨h𝔠 v, dyadicData_dvd_conductor_of_tau_ne_one D hτ hadm⟩, fun h1 ↦ ?_⟩
  obtain ⟨v, hv⟩ := D.S_nonempty
  have hdvd : v.asIdeal ∣ 𝔠.1 := dyadicData_dvd_conductor_of_tau_ne_one D hτ hadm hv
  rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hdvd
  exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))

end DyadicSetup

end Lib.HilbertModularForms.Silliman
