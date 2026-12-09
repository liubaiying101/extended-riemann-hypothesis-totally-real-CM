module

public import Lib.HilbertModularForms.Analytic.HeckeQExp
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar

/-!
# Eisenstein `q`-expansion coefficients and ideal divisor arithmetic

Defines ideal divisor sums and non-constant Fourier coefficients of Hilbert Eisenstein series over
any commutative ring `A` (DK §7.3 eq. (99), `dk.txt L2643, L2675`):
`primeIdeal0`, `prodIdeal`, `idealDivisors`, `charDeplete`, `eisSum`, `eisNonconst`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F]

/-- View a nonzero prime ideal `v : HeightOneSpectrum (𝓞 F)` as an element of `(Ideal (𝓞 F))⁰`. -/
def primeIdeal0 (v : HeightOneSpectrum (𝓞 F)) : (Ideal (𝓞 F))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)⟩

/-- Squarefree product `∏_{v ∈ S} v` in `(Ideal (𝓞 F))⁰`. -/
def prodIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) : (Ideal (𝓞 F))⁰ :=
  ∏ v ∈ S, primeIdeal0 v

/-- Deplete an ideal function `χ` at a finite set of primes `S`, returning `0` on ideals divisible
by any `v ∈ S`. -/
def charDeplete {A : Type*} [CommRing A] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : Ideal (𝓞 F) → A) (𝔞 : Ideal (𝓞 F)) : A :=
  open Classical in
  if ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔞 then χ 𝔞 else 0

@[simp]
theorem primeIdeal0_val (v : HeightOneSpectrum (𝓞 F)) : (primeIdeal0 v).1 = v.asIdeal := rfl

theorem primeIdeal0_isPrime (v : HeightOneSpectrum (𝓞 F)) : (primeIdeal0 v).1.IsPrime := v.isPrime

@[simp]
theorem prodIdeal_empty : prodIdeal (F := F) ∅ = 1 := Finset.prod_empty

theorem prodIdeal_insert [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {v : HeightOneSpectrum (𝓞 F)} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hv : v ∉ S) : prodIdeal (insert v S) = primeIdeal0 v * prodIdeal S :=
  Finset.prod_insert hv

theorem prodIdeal_dvd_prodIdeal {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F))} (h : S₁ ⊆ S₂) :
    (prodIdeal S₁).1 ∣ (prodIdeal S₂).1 := by
  classical
  have hmul : prodIdeal S₂ = prodIdeal S₁ * prodIdeal (S₂ \ S₁) := by
    simp only [prodIdeal]; exact (Finset.prod_sdiff h).symm.trans (mul_comm _ _)
  exact ⟨(prodIdeal (S₂ \ S₁)).1, congrArg Subtype.val hmul⟩

theorem charDeplete_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (χ : Ideal (𝓞 F) → A) (𝔞 : Ideal (𝓞 F)) :
    φ (charDeplete S χ 𝔞) = charDeplete S (φ ∘ χ) 𝔞 := by
  simp only [charDeplete]; split_ifs <;> simp

@[simp]
theorem charDeplete_empty {A : Type*} [CommRing A] (χ : Ideal (𝓞 F) → A) (𝔞 : Ideal (𝓞 F)) :
    charDeplete (F := F) ∅ χ 𝔞 = χ 𝔞 := by
  simp [charDeplete]

theorem charDeplete_eq_zero_of_mem {A : Type*} [CommRing A]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S)
    (χ : Ideal (𝓞 F) → A) {𝔞 : Ideal (𝓞 F)} (hva : v.asIdeal ∣ 𝔞) :
    charDeplete S χ 𝔞 = 0 := by
  simp only [charDeplete]; split_ifs with h
  · exact absurd hva (h v hv)
  · rfl

@[simp]
theorem charDeplete_one {A : Type*} [CommRing A] (S : Finset (HeightOneSpectrum (𝓞 F)))
    {χ : Ideal (𝓞 F) → A} (hχ : χ 1 = 1) : charDeplete S χ 1 = 1 := by
  have h1 : ∀ v ∈ S, ¬ v.asIdeal ∣ (1 : Ideal (𝓞 F)) := fun v _ hv ↦
    v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using hv)))
  simp only [charDeplete]; split_ifs with h
  · exact hχ
  · exact absurd h1 h

section NumberFieldSection

variable [NumberField F]

theorem prime_dvd_prodIdeal_iff {v : HeightOneSpectrum (𝓞 F)}
    {S : Finset (HeightOneSpectrum (𝓞 F))} :
    v.asIdeal ∣ (prodIdeal S).1 ↔ v ∈ S := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [prodIdeal_empty, Submonoid.coe_one, Ideal.one_eq_top, Finset.notMem_empty, iff_false]
    exact fun h ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd h))
  | @insert w S hw ih =>
    rw [prodIdeal_insert hw, Submonoid.coe_mul, primeIdeal0_val, Ideal.dvd_iff_le,
      v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, ih, Finset.mem_insert]
    exact or_congr_left ⟨fun hd ↦
      HeightOneSpectrum.ext ((w.isMaximal).eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd)).symm,
      fun h ↦ h ▸ dvd_rfl⟩

theorem prodIdeal_dvd_one_iff {S : Finset (HeightOneSpectrum (𝓞 F))} :
    (prodIdeal S).1 ∣ (1 : Ideal (𝓞 F)) ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, fun h ↦ by simp [h]⟩
  have hd : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := (prime_dvd_prodIdeal_iff.mpr hv).trans h
  exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using hd)))

theorem charDeplete_mul {A : Type*} [CommRing A] (S : Finset (HeightOneSpectrum (𝓞 F)))
    {χ : Ideal (𝓞 F) → A} (hχ : ∀ a b, χ (a * b) = χ a * χ b) (𝔞 𝔟 : Ideal (𝓞 F)) :
    charDeplete S χ (𝔞 * 𝔟) = charDeplete S χ 𝔞 * charDeplete S χ 𝔟 := by
  have hiff : (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔞 * 𝔟) ↔
      (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔞) ∧ (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔟) := by
    simp only [Ideal.dvd_iff_le]
    exact ⟨fun h ↦ ⟨fun v hv ha ↦ h v hv (v.isPrime.mul_le.mpr (Or.inl ha)),
        fun v hv hb ↦ h v hv (v.isPrime.mul_le.mpr (Or.inr hb))⟩,
      fun ⟨ha, hb⟩ v hv hab ↦ (v.isPrime.mul_le.mp hab).elim (ha v hv) (hb v hv)⟩
  simp only [charDeplete]
  split_ifs with hab ha hb ha' hb' <;> simp_all

/-- Finiteness of the set of nonzero integral ideal divisors of a nonzero ideal `𝔪`. -/
theorem finite_idealDivisors (𝔪 : (Ideal (𝓞 F))⁰) :
    {𝔯 : (Ideal (𝓞 F))⁰ | 𝔯.1 ∣ 𝔪.1}.Finite := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have : Finite (𝓞 F ⧸ 𝔪.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔪.1 h𝔪0
  let f : (Ideal (𝓞 F))⁰ → Set (𝓞 F ⧸ 𝔪.1) := fun 𝔯 ↦ (Ideal.Quotient.mk 𝔪.1) '' (𝔯.1 : Set (𝓞 F))
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) fun 𝔯₁ h𝔯₁ 𝔯₂ h𝔯₂ heq ↦ Subtype.ext ?_
  ext x
  have hmem : ∀ {I : Ideal (𝓞 F)}, 𝔪.1 ≤ I →
      (x ∈ I ↔ Ideal.Quotient.mk 𝔪.1 x ∈ (Ideal.Quotient.mk 𝔪.1) '' (I : Set (𝓞 F))) := fun hle ↦
    ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ by
      simpa using Ideal.add_mem _ (hle (Ideal.Quotient.eq.mp hxy.symm)) hy⟩
  rw [hmem (Ideal.le_of_dvd h𝔯₁), hmem (Ideal.le_of_dvd h𝔯₂)]
  exact (congrArg (Ideal.Quotient.mk 𝔪.1 x ∈ ·) heq).to_iff

/-- The finite set of nonzero integral ideal divisors of `𝔪`. -/
def idealDivisors (𝔪 : (Ideal (𝓞 F))⁰) : Finset (Ideal (𝓞 F))⁰ :=
  (finite_idealDivisors 𝔪).toFinset

/-- General Eisenstein divisor sum `∑_{𝔯 ∣ 𝔪} f₁(𝔪/𝔯) f₂(𝔯) (N 𝔯)^{k - 1}` over any commutative
ring `A` (DK §7.3 eq. (99)). -/
def eisSum {A : Type*} [CommRing A] (k : ℤ) (f₁ f₂ : Ideal (𝓞 F) → A) (𝔪 : (Ideal (𝓞 F))⁰) : A :=
  ∑ 𝔯 ∈ idealDivisors 𝔪,
    f₁ (idealDiv 𝔪 𝔯).1 * f₂ 𝔯.1 * (Ideal.absNorm 𝔯.1 : A) ^ (k - 1).toNat

/-- Non-constant Fourier coefficients of `E_k(χ₁, χ₂)` over any commutative ring `A`
(DK eq. (99), `dk.txt L2643, L2675`). -/
def eisNonconst {A : Type*} [CommRing A] (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* Aˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* Aˣ) :
    (Ideal (𝓞 F))⁰ → A :=
  eisSum k (charOnIdeal χ₁) (charOnIdeal χ₂)

@[simp] theorem mem_idealDivisors_iff {𝔪 𝔯 : (Ideal (𝓞 F))⁰} :
    𝔯 ∈ idealDivisors 𝔪 ↔ 𝔯.1 ∣ 𝔪.1 := Set.Finite.mem_toFinset _

@[simp] theorem idealDivisors_one : idealDivisors (1 : (Ideal (𝓞 F))⁰) = {1} := by
  ext 𝔯; simp [Ideal.one_eq_top, Ideal.dvd_iff_le, Subtype.ext_iff]

theorem idealDiv_mul_left (𝔮 𝔯 : (Ideal (𝓞 F))⁰) : idealDiv (𝔮 * 𝔯) 𝔮 = 𝔯 :=
  Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2)
    (congrArg Subtype.val (idealDiv_spec (𝔪 := 𝔮 * 𝔯) (𝔮 := 𝔮) ⟨𝔯.1, rfl⟩)).symm)

theorem idealDiv_mul_right (𝔯 𝔮 : (Ideal (𝓞 F))⁰) : idealDiv (𝔯 * 𝔮) 𝔮 = 𝔯 := by
  rw [mul_comm, idealDiv_mul_left]

@[simp] theorem idealDiv_one (𝔪 : (Ideal (𝓞 F))⁰) : idealDiv 𝔪 1 = 𝔪 := by
  simpa using idealDiv_mul_left 1 𝔪

@[simp] theorem idealDiv_self (𝔪 : (Ideal (𝓞 F))⁰) : idealDiv 𝔪 𝔪 = 1 := by
  simpa using idealDiv_mul_left 𝔪 1

@[simp]
theorem charOnIdeal_one {A : Type*} [CommRing A] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) : charOnIdeal ψ 1 = 1 := by
  classical
  have h1 : (1 : Ideal (𝓞 F)) ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := one_mem _
  have hcls : idealClass (narrowRayModulus 𝔫) ⟨1, h1⟩ = 1 := map_one _
  simp only [charOnIdeal, h1, ↓reduceDIte, hcls, map_one, Units.val_one]

theorem charOnIdeal_mul {A : Type*} [CommRing A] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔞 𝔟 : Ideal (𝓞 F)) :
    charOnIdeal ψ (𝔞 * 𝔟) = charOnIdeal ψ 𝔞 * charOnIdeal ψ 𝔟 := by
  classical
  by_cases ha : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) <;>
    by_cases hb : 𝔟 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
  · have hab : 𝔞 * 𝔟 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := mul_mem ha hb
    have hcls : idealClass (narrowRayModulus 𝔫) ⟨𝔞 * 𝔟, hab⟩ =
        idealClass (narrowRayModulus 𝔫) ⟨𝔞, ha⟩ * idealClass (narrowRayModulus 𝔫) ⟨𝔟, hb⟩ :=
      idealClass_mul (narrowRayModulus 𝔫) ⟨𝔞, ha⟩ ⟨𝔟, hb⟩
    simp only [charOnIdeal, hab, ha, hb, ↓reduceDIte, hcls, map_mul, Units.val_mul]
  · have hab : 𝔞 * 𝔟 ∉ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun h ↦ by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff] at hb h
      exact hb ⟨fun h0 ↦ h.1 (by simp [h0]), fun v hv hvb ↦ h.2 v hv (dvd_mul_of_dvd_right hvb 𝔞)⟩
    rw [charOnIdeal_eq_zero_of_not_coprime ψ hab, charOnIdeal_eq_zero_of_not_coprime ψ hb, mul_zero]
  · have hab : 𝔞 * 𝔟 ∉ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun h ↦ by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff] at ha h
      exact ha ⟨fun h0 ↦ h.1 (by simp [h0]), fun v hv hva ↦ h.2 v hv (dvd_mul_of_dvd_left hva 𝔟)⟩
    rw [charOnIdeal_eq_zero_of_not_coprime ψ hab, charOnIdeal_eq_zero_of_not_coprime ψ ha, zero_mul]
  · have hab : 𝔞 * 𝔟 ∉ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun h ↦ by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff] at ha h
      exact ha ⟨fun h0 ↦ h.1 (by simp [h0]), fun v hv hva ↦ h.2 v hv (dvd_mul_of_dvd_left hva 𝔟)⟩
    rw [charOnIdeal_eq_zero_of_not_coprime ψ hab, charOnIdeal_eq_zero_of_not_coprime ψ ha, zero_mul]

theorem charOnIdeal_eq_zero_of_dvd {A : Type*} [CommRing A] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {v : HeightOneSpectrum (𝓞 F)}
    (hvn : v.asIdeal ∣ 𝔫.1) {𝔞 : Ideal (𝓞 F)} (hva : v.asIdeal ∣ 𝔞) :
    charOnIdeal ψ 𝔞 = 0 :=
  charOnIdeal_eq_zero_of_not_coprime ψ fun h ↦
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp h)).2 v
      ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hvn) hva

theorem charOnIdeal_comp_classMap {A : Type*} [CommRing A] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (h : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂)
    (ψ : NarrowRayClassGroup 𝔫₁ →* Aˣ) (𝔞 : Ideal (𝓞 F)) :
    charOnIdeal (ψ.comp (classMap h)) 𝔞 =
      charDeplete (narrowRayModulus 𝔫₂).support (charOnIdeal ψ) 𝔞 := by
  classical
  by_cases h2 : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫₂)
  · have h1 : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫₁) := integralIdealsPrimeTo_antitone h h2
    have hcop := (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp h2)).2
    simp only [charOnIdeal, charDeplete, h2, h1, ↓reduceDIte, MonoidHom.comp_apply,
      classMap_idealClass]
    split_ifs with hc
    · congr 3; exact Subtype.ext (coe_integralIdealsPrimeToInclusion h _)
    · exact absurd hcop hc
  · rw [charOnIdeal_eq_zero_of_not_coprime _ h2]
    unfold charDeplete
    split_ifs with hcop
    · symm; apply charOnIdeal_eq_zero_of_not_coprime
      intro h1
      have hbot : 𝔞 ≠ ⊥ := (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp h1)).1
      exact h2 (Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨hbot, hcop⟩))
    · rfl

theorem eisSum_one {A : Type*} [CommRing A] (k : ℤ) {f₁ f₂ : Ideal (𝓞 F) → A}
    (h₁ : f₁ 1 = 1) (h₂ : f₂ 1 = 1) : eisSum k f₁ f₂ 1 = 1 := by
  simp only [eisSum, idealDivisors_one, Finset.sum_singleton, idealDiv_one, Submonoid.coe_one,
    h₁, h₂, mul_one, map_one, Nat.cast_one, one_pow]

theorem eisSum_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    (f₁ f₂ : Ideal (𝓞 F) → A) (𝔪 : (Ideal (𝓞 F))⁰) :
    φ (eisSum k f₁ f₂ 𝔪) = eisSum k (φ ∘ f₁) (φ ∘ f₂) 𝔪 := by
  simp [eisSum, map_sum, map_mul, map_pow]

theorem eisNonconst_one {A : Type*} [CommRing A] (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* Aˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* Aˣ) :
    eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ 1 = 1 :=
  eisSum_one k (charOnIdeal_one χ₁) (charOnIdeal_one χ₂)

theorem eisNonconst_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* Aˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* Aˣ) (𝔪 : (Ideal (𝓞 F))⁰) :
    φ (eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ 𝔪) =
      eisNonconst k 𝔫₁ 𝔫₂ ((Units.map φ.toMonoidHom).comp χ₁)
        ((Units.map φ.toMonoidHom).comp χ₂) 𝔪 := by
  simpa [eisNonconst, Function.comp_def, charOnIdeal_map] using
    eisSum_map φ k (charOnIdeal χ₁) (charOnIdeal χ₂) 𝔪

/-- Multiplicativity of `eisSum` on coprime ideals. -/
theorem eisSum_mul_of_coprime {A : Type*} [CommRing A] (k : ℤ) {f₁ f₂ : Ideal (𝓞 F) → A}
    (hf₁ : ∀ a b, f₁ (a * b) = f₁ a * f₁ b) (hf₂ : ∀ a b, f₂ (a * b) = f₂ a * f₂ b)
    {𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔪₁.1 𝔪₂.1) :
    eisSum k f₁ f₂ (𝔪₁ * 𝔪₂) = eisSum k f₁ f₂ 𝔪₁ * eisSum k f₁ f₂ 𝔪₂ := by
  classical
  have hsup : 𝔪₁.1 ⊔ 𝔪₂.1 = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have hbij : idealDivisors (𝔪₁ * 𝔪₂) =
      (idealDivisors 𝔪₁ ×ˢ idealDivisors 𝔪₂).image (fun p ↦ p.1 * p.2) := by
    ext 𝔯; simp only [mem_idealDivisors_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
    refine ⟨fun h ↦ ?_, fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ h ▸ mul_dvd_mul ha hb⟩
    let a : (Ideal (𝓞 F))⁰ := ⟨𝔯.1 ⊔ 𝔪₁.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero 𝔪₁.2 (le_bot_iff.mp ((le_sup_right : 𝔪₁.1 ≤ 𝔯.1 ⊔ 𝔪₁.1).trans
        (by simpa [Ideal.zero_eq_bot] using h0.le)))⟩
    let b : (Ideal (𝓞 F))⁰ := ⟨𝔯.1 ⊔ 𝔪₂.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero 𝔪₂.2 (le_bot_iff.mp ((le_sup_right : 𝔪₂.1 ≤ 𝔯.1 ⊔ 𝔪₂.1).trans
        (by simpa [Ideal.zero_eq_bot] using h0.le)))⟩
    refine ⟨a, b, ⟨Ideal.dvd_iff_le.mpr le_sup_right, Ideal.dvd_iff_le.mpr le_sup_right⟩, Subtype.ext ?_⟩
    apply le_antisymm
    · rw [Submonoid.coe_mul, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
        (sup_le Ideal.mul_le_right (Ideal.le_of_dvd h))
    · calc 𝔯.1 = 𝔯.1 * (𝔪₁.1 ⊔ 𝔪₂.1) := by rw [hsup, Ideal.mul_top]
        _ = 𝔯.1 * 𝔪₁.1 ⊔ 𝔯.1 * 𝔪₂.1 := Ideal.mul_sup _ _ _
        _ ≤ (𝔯.1 ⊔ 𝔪₁.1) * (𝔯.1 ⊔ 𝔪₂.1) :=
          sup_le (by rw [mul_comm]; exact Ideal.mul_mono le_sup_right le_sup_left)
            (Ideal.mul_mono le_sup_left le_sup_right)
  have hinj : Set.InjOn (fun p : (Ideal (𝓞 F))⁰ × (Ideal (𝓞 F))⁰ ↦ p.1 * p.2)
      ↑(idealDivisors 𝔪₁ ×ˢ idealDivisors 𝔪₂) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_idealDivisors_iff] at h₁ h₂
    have heq' : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val heq
    have hcop12 : IsCoprime a₁.1 b₂.1 :=
      Ideal.isCoprime_iff_sup_eq.mpr (top_le_iff.mp (hsup ▸ sup_le_sup (Ideal.le_of_dvd h₁.1) (Ideal.le_of_dvd h₂.2)))
    have hcop21 : IsCoprime a₂.1 b₁.1 :=
      Ideal.isCoprime_iff_sup_eq.mpr (top_le_iff.mp (hsup ▸ sup_le_sup (Ideal.le_of_dvd h₂.1) (Ideal.le_of_dvd h₁.2)))
    have ha : a₁ = a₂ := Subtype.ext (le_antisymm
      (Ideal.le_of_dvd (hcop21.dvd_of_dvd_mul_right ⟨b₂.1, heq'⟩))
      (Ideal.le_of_dvd (hcop12.dvd_of_dvd_mul_right ⟨b₁.1, heq'.symm⟩)))
    subst ha
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero a₁.2) heq'))
  rw [eisSum, hbij, Finset.sum_image hinj, eisSum, eisSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  simp only [Finset.mem_product, mem_idealDivisors_iff] at hab
  have hdiv : idealDiv (𝔪₁ * 𝔪₂) (a * b) = idealDiv 𝔪₁ a * idealDiv 𝔪₂ b := by
    have h1 := idealDiv_spec hab.1; have h2 := idealDiv_spec hab.2
    conv_lhs => rw [h1, h2, show a * idealDiv 𝔪₁ a * (b * idealDiv 𝔪₂ b) =
      (a * b) * (idealDiv 𝔪₁ a * idealDiv 𝔪₂ b) by ac_rfl]
    exact idealDiv_mul_left _ _
  rw [hdiv, Submonoid.coe_mul, Submonoid.coe_mul, hf₁, hf₂, map_mul, Nat.cast_mul, mul_pow]
  ring

/-- Explicit geometric-sum evaluation of `eisSum` on a prime power `𝔮^e`. -/
theorem eisSum_prime_pow {A : Type*} [CommRing A] (k : ℤ) {f₁ f₂ : Ideal (𝓞 F) → A}
    (hf₁_one : f₁ 1 = 1) (hf₁ : ∀ a b, f₁ (a * b) = f₁ a * f₁ b)
    (hf₂_one : f₂ 1 = 1) (hf₂ : ∀ a b, f₂ (a * b) = f₂ a * f₂ b)
    {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (e : ℕ) :
    eisSum k f₁ f₂ (𝔮 ^ e) =
      ∑ j ∈ Finset.range (e + 1),
        f₁ 𝔮.1 ^ (e - j) * (f₂ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat) ^ j := by
  classical
  have hf_pow : ∀ {f : Ideal (𝓞 F) → A}, f 1 = 1 → (∀ a b, f (a * b) = f a * f b) →
      ∀ n : ℕ, f (𝔮.1 ^ n) = f 𝔮.1 ^ n := fun h1 hm n ↦ by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hm, ih, pow_succ]
  have h𝔮_prime : Prime 𝔮.1 :=
    Ideal.prime_of_isPrime (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2) h𝔮
  have hbij : idealDivisors (𝔮 ^ e) = (Finset.range (e + 1)).image (fun j ↦ 𝔮 ^ j) := by
    ext 𝔯; simp only [mem_idealDivisors_iff, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun h ↦ ?_, fun ⟨j, hj, h⟩ ↦ by rw [← h, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]; exact pow_dvd_pow 𝔮.1 hj⟩
    obtain ⟨j, hj, hassoc⟩ := (dvd_prime_pow h𝔮_prime e).mp (by simpa [SubmonoidClass.coe_pow] using h)
    refine ⟨j, hj, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow]
    exact le_antisymm (Ideal.le_of_dvd hassoc.dvd) (Ideal.le_of_dvd hassoc.symm.dvd)
  have hinj : Set.InjOn (fun j : ℕ ↦ 𝔮 ^ j) ↑(Finset.range (e + 1)) := fun i _ j _ hij ↦ by
    have hnorm : Ideal.absNorm 𝔮.1 ^ i = Ideal.absNorm 𝔮.1 ^ j := by
      simpa [SubmonoidClass.coe_pow, map_pow] using congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) hij
    have hgt : 1 < Ideal.absNorm 𝔮.1 := by
      have h0 : Ideal.absNorm 𝔮.1 ≠ 0 :=
        Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
      have h1 : Ideal.absNorm 𝔮.1 ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr h𝔮.ne_top
      omega
    exact Nat.pow_right_injective hgt hnorm
  rw [eisSum, hbij, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdiv : idealDiv (𝔮 ^ e) (𝔮 ^ j) = 𝔮 ^ (e - j) := by
    have hpow : 𝔮 ^ e = 𝔮 ^ j * 𝔮 ^ (e - j) := by rw [← pow_add, Nat.add_sub_cancel' hje]
    rw [hpow, idealDiv_mul_left]
  rw [hdiv, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hf_pow hf₁_one hf₁, hf_pow hf₂_one hf₂,
    map_pow, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm j, pow_mul]
  ring

end NumberFieldSection

end Lib.HilbertModularForms
