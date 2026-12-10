module

public import Lib.HilbertModularForms.Eisenstein.WkCoeff
import Mathlib.Tactic.TypeStar

/-!
# Formula-level Hecke eigen-identities for `E_k` and `W_k`

Explicit `heckeQ` action (DK eq. (97)) on `eisSum`, `smoothT`, `wkCoeffGen`, and `wkCoeff` over
any commutative ring `A`: good `T_𝔩`-eigenvalues (`L2661, L3444–3446, L3504`, BS2 `L416`), bad
`U_𝔭`-eigenvalues (`L2663, L3454, L3502`, BS2 `L416, L442`), and `𝔭`-stabilization / `U_𝔭^n`
splitting identities (DK §8.4 Cors 8.19 & 8.21, `L3344–3391`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

private theorem isCoprime_of_isPrime_not_dvd {𝔮 𝔞 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hnd : ¬ 𝔮.1 ∣ 𝔞.1) : IsCoprime 𝔮.1 𝔞.1 :=
  Ideal.isCoprime_iff_sup_eq.mpr <| by_contra fun h ↦ hnd <| Ideal.dvd_iff_le.mpr <| le_sup_right.trans
    ((h𝔮.isMaximal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)).eq_of_le h le_sup_left).symm.le

private theorem not_dvd_of_isPrime_ne {v w : (Ideal (𝓞 F))⁰}
    (hv : v.1.IsPrime) (hw : w.1.IsPrime) (hne : v.1 ≠ w.1) : ¬ v.1 ∣ w.1 := fun hd ↦
  hne ((hw.isMaximal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero w.2)).eq_of_le hv.ne_top (Ideal.le_of_dvd hd)).symm

private theorem isCoprime_prodIdeal {S : Finset (HeightOneSpectrum (𝓞 F))} {𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hS : ∀ v ∈ S, v.asIdeal ≠ 𝔮.1) : IsCoprime (prodIdeal S).1 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  | @insert v S hv ih =>
    rw [prodIdeal_insert hv, Submonoid.coe_mul]
    exact (isCoprime_of_isPrime_not_dvd (primeIdeal0_isPrime v) (not_dvd_of_isPrime_ne (primeIdeal0_isPrime v) h𝔮 (hS v (Finset.mem_insert_self v S)))).mul_left
      (ih fun w hw ↦ hS w (Finset.mem_insert_of_mem hw))

private theorem exists_prime_pow_mul_not_dvd {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ (e : ℕ) (𝔞 : (Ideal (𝓞 F))⁰), 𝔪 = 𝔮 ^ e * 𝔞 ∧ ¬ 𝔮.1 ∣ 𝔞.1 := by
  induction hn : Ideal.absNorm 𝔪.1 using Nat.strong_induction_on generalizing 𝔪 with
  | ind n ih =>
    by_cases hdiv : 𝔮.1 ∣ 𝔪.1
    · have hlt : Ideal.absNorm (idealDiv 𝔪 𝔮).1 < Ideal.absNorm 𝔪.1 := by
        have hspec := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) (idealDiv_spec hdiv); simp only [Submonoid.coe_mul, map_mul] at hspec
        have := Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
        have := Ideal.absNorm_eq_one_iff.not.mpr h𝔮.ne_top
        have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (idealDiv 𝔪 𝔮).2))
        nlinarith [show 2 ≤ Ideal.absNorm 𝔮.1 by omega]
      obtain ⟨e, 𝔞, h𝔞, hnd⟩ := ih _ (hn ▸ hlt) (idealDiv 𝔪 𝔮) rfl
      exact ⟨e + 1, 𝔞, by rw [idealDiv_spec hdiv, h𝔞, pow_succ', mul_assoc], hnd⟩
    · exact ⟨0, 𝔪, by simp, hdiv⟩

private def geomSum {A : Type*} [CommRing A] (x y : A) (n : ℕ) : A := ∑ j ∈ Finset.range (n + 1), x ^ (n - j) * y ^ j

private theorem geomSum_succ_left {A : Type*} [CommRing A] (x y : A) (n : ℕ) : geomSum x y (n + 1) = x * geomSum x y n + y ^ (n + 1) := by
  rw [geomSum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, geomSum, Finset.mul_sum]; exact congrArg (· + y ^ (n + 1)) <|
    Finset.sum_congr rfl fun j hj ↦ by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [show n + 1 - j = n - j + 1 by omega, pow_succ', mul_assoc]

private theorem geomSum_succ_right {A : Type*} [CommRing A] (x y : A) (n : ℕ) : geomSum x y (n + 1) = x ^ (n + 1) + y * geomSum x y n := by
  rw [geomSum, Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, add_comm, geomSum, Finset.mul_sum]; exact congrArg (x ^ (n + 1) + ·) <|
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ, pow_succ', mul_left_comm]

/-- Unified Hecke eigen-identity for multiplicative `eisSum k f₁ f₂`: whenever `𝔮` is prime and
`charOnIdeal ψ 𝔮 = f₁ 𝔮 * f₂ 𝔮`, `heckeQ` acts on `.coeff` by `f₁ 𝔮 + f₂ 𝔮 * (N 𝔮)^{k - 1}`. -/
theorem heckeQ_eisSum_coeff {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {f₁ f₂ : Ideal (𝓞 F) → A}
    (hf₁_one : f₁ 1 = 1) (hf₁ : ∀ a b, f₁ (a * b) = f₁ a * f₁ b)
    (hf₂_one : f₂ 1 = 1) (hf₂ : ∀ a b, f₂ (a * b) = f₂ a * f₂ b)
    {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hψ : charOnIdeal ψ 𝔮.1 = f₁ 𝔮.1 * f₂ 𝔮.1)
    {c : QExpansion F A} (hc : c.coeff = eisSum k f₁ f₂) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫 ψ 𝔮 c).coeff 𝔪 =
      (f₁ 𝔮.1 + f₂ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat) * c.coeff 𝔪 := by
  classical
  obtain ⟨e, 𝔞, rfl, hnd⟩ := exists_prime_pow_mul_not_dvd h𝔮 𝔪
  let x := f₁ 𝔮.1; let y := f₂ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat
  have hpp : ∀ n : ℕ, eisSum k f₁ f₂ (𝔮 ^ n * 𝔞) = geomSum x y n * eisSum k f₁ f₂ 𝔞 := fun n ↦ by
    rw [eisSum_mul_of_coprime k hf₁ hf₂ ((SubmonoidClass.coe_pow 𝔮 n).symm ▸ (isCoprime_of_isPrime_not_dvd h𝔮 hnd).pow_left),
      eisSum_prime_pow k hf₁_one hf₁ hf₂_one hf₂ h𝔮 n]; rfl
  have hc' : c.1 = eisSum k f₁ f₂ := hc
  simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hc', hψ]
  cases e with
  | zero =>
    rw [show 𝔮 ^ 0 * 𝔞 * 𝔮 = 𝔮 ^ 1 * 𝔞 by simp [mul_comm]]
    simp only [show ¬ 𝔮.1 ∣ (𝔮 ^ 0 * 𝔞).1 by simpa using hnd, ↓reduceIte, add_zero]
    rw [hpp 1, hpp 0, geomSum_succ_left, show geomSum x y 0 = 1 by simp [geomSum], mul_one, one_mul, pow_one]
  | succ n =>
    simp only [show 𝔮.1 ∣ (𝔮 ^ (n + 1) * 𝔞).1 from ⟨(𝔮 ^ n * 𝔞).1, by rw [pow_succ', mul_assoc]; rfl⟩, ↓reduceIte,
      show idealDiv (𝔮 ^ (n + 1) * 𝔞) 𝔮 = 𝔮 ^ n * 𝔞 by rw [pow_succ', mul_assoc, idealDiv_mul_left],
      show 𝔮 ^ (n + 1) * 𝔞 * 𝔮 = 𝔮 ^ (n + 2) * 𝔞 by rw [mul_right_comm, ← pow_succ]]
    rw [hpp (n + 2), hpp (n + 1), hpp n, geomSum_succ_left x y (n + 1), geomSum_succ_left x y n]
    change (x * (x * geomSum x y n + y ^ (n + 1)) + y ^ (n + 2)) * eisSum k f₁ f₂ 𝔞 +
        x * f₂ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat * (geomSum x y n * eisSum k f₁ f₂ 𝔞) =
      (x + y) * ((x * geomSum x y n + y ^ (n + 1)) * eisSum k f₁ f₂ 𝔞)
    rw [show x * f₂ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat = x * y by simp only [y]; ring]; ring

/-- `heckeQ` at a prime `𝔮 ∉ T` commutes with `T`-smoothing on non-constant coefficients. -/
theorem heckeQ_smoothT_coeff {A : Type*} [CommRing A] (k : ℤ) {𝔠 𝔫 : (Ideal (𝓞 F))⁰}
    (ψ₀ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hT : ∀ v ∈ T, v.asIdeal ≠ 𝔮.1) {g : (Ideal (𝓞 F))⁰ → A}
    {c : QExpansion F A} (hc : c.coeff = smoothT k ψ₀ T g) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫 ψ 𝔮 c).coeff 𝔪 =
      smoothT k ψ₀ T (fun 𝔞 ↦ (heckeQ k 𝔫 ψ 𝔮 (g, 0)).coeff 𝔞) 𝔪 := by
  classical
  have hcop : ∀ S ∈ T.powerset, IsCoprime (prodIdeal S).1 𝔮.1 := fun S hS ↦
    isCoprime_prodIdeal h𝔮 fun v hv ↦ hT v (Finset.mem_powerset.mp hS hv)
  have h1 : ∀ S ∈ T.powerset, (prodIdeal S).1 ∣ (𝔪 * 𝔮).1 ↔ (prodIdeal S).1 ∣ 𝔪.1 := fun S hS ↦
    ⟨fun h ↦ (hcop S hS).dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h 𝔮.1⟩
  have hid1 : ∀ {S}, (prodIdeal S).1 ∣ 𝔪.1 → idealDiv (𝔪 * 𝔮) (prodIdeal S) = idealDiv 𝔪 (prodIdeal S) * 𝔮 := fun {S} h ↦ by
    rw [show 𝔪 * 𝔮 = prodIdeal S * (idealDiv 𝔪 (prodIdeal S) * 𝔮) by rw [← mul_assoc, ← idealDiv_spec h], idealDiv_mul_left]
  have hc' : c.1 = smoothT k ψ₀ T g := hc
  simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hc', smoothT]
  by_cases hq : 𝔮.1 ∣ 𝔪.1
  · have hmq : 𝔪.1 = 𝔮.1 * (idealDiv 𝔪 𝔮).1 := congrArg Subtype.val (idealDiv_spec hq)
    simp only [hq, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [h1 S hS, show (prodIdeal S).1 ∣ (idealDiv 𝔪 𝔮).1 ↔ (prodIdeal S).1 ∣ 𝔪.1 from
      ⟨fun h ↦ hmq.symm ▸ dvd_mul_of_dvd_right h _, fun h ↦ (hcop S hS).dvd_of_dvd_mul_left (hmq ▸ h)⟩]
    by_cases hdiv : (prodIdeal S).1 ∣ 𝔪.1
    · have hms : 𝔪.1 = (prodIdeal S).1 * (idealDiv 𝔪 (prodIdeal S)).1 := congrArg Subtype.val (idealDiv_spec hdiv)
      have hqm : 𝔮.1 ∣ (idealDiv 𝔪 (prodIdeal S)).1 := (hcop S hS).symm.dvd_of_dvd_mul_left (hms ▸ hq)
      simp only [hdiv, hqm, ↓reduceIte, hid1 hdiv, show idealDiv (idealDiv 𝔪 𝔮) (prodIdeal S) = idealDiv (idealDiv 𝔪 (prodIdeal S)) 𝔮 by
        rw [show idealDiv 𝔪 𝔮 = prodIdeal S * idealDiv (idealDiv 𝔪 (prodIdeal S)) 𝔮 from Subtype.ext <| mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2) <| by
          have := congrArg Subtype.val (idealDiv_spec hqm); simp only [Submonoid.coe_mul] at this ⊢; rw [← hmq, hms, this, mul_left_comm], idealDiv_mul_left]]; ring
    · simp [hdiv]
  · simp only [hq, ↓reduceIte, add_zero]; refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [h1 S hS]
    by_cases hdiv : (prodIdeal S).1 ∣ 𝔪.1
    · simp [hdiv, show ¬ 𝔮.1 ∣ (idealDiv 𝔪 (prodIdeal S)).1 from fun h ↦ hq ((congrArg Subtype.val (idealDiv_spec hdiv)).symm ▸ dvd_mul_of_dvd_right h _), hid1 hdiv]
    · simp [hdiv]

open Classical in private theorem smoothT_const_mul {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ₀ : NarrowRayClassGroup 𝔠 →* Aˣ) (T : Finset (HeightOneSpectrum (𝓞 F))) (a : A) (g : (Ideal (𝓞 F))⁰ → A) (𝔪 : (Ideal (𝓞 F))⁰) :
    smoothT k ψ₀ T (fun 𝔞 ↦ a * g 𝔞) 𝔪 = a * smoothT k ψ₀ T g 𝔪 := by
  simp only [smoothT, Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : (prodIdeal S).1 ∣ 𝔪.1 <;> simp [h, mul_left_comm]

open Classical in private theorem smoothT_sub {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ₀ : NarrowRayClassGroup 𝔠 →* Aˣ) (T : Finset (HeightOneSpectrum (𝓞 F))) (g₁ g₂ : (Ideal (𝓞 F))⁰ → A) (𝔪 : (Ideal (𝓞 F))⁰) :
    smoothT k ψ₀ T g₁ 𝔪 - smoothT k ψ₀ T g₂ 𝔪 = smoothT k ψ₀ T (fun 𝔞 ↦ g₁ 𝔞 - g₂ 𝔞) 𝔪 := by
  simp only [smoothT, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : (prodIdeal S).1 ∣ 𝔪.1 <;> simp [h, mul_sub]

open Classical in private theorem charDeplete_of_forall_ne {A : Type*} [CommRing A] {S : Finset (HeightOneSpectrum (𝓞 F))}
    {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hS : ∀ v ∈ S, v.asIdeal ≠ 𝔮.1) (χ : Ideal (𝓞 F) → A) : charDeplete S χ 𝔮.1 = χ 𝔮.1 := by
  simp only [charDeplete, ite_eq_left_iff]; exact fun h ↦ absurd (fun v hv ↦ not_dvd_of_isPrime_ne (primeIdeal0_isPrime v) h𝔮 (hS v hv)) h

omit [NumberField F] in open Classical in
private theorem charDeplete_insert_of_not_dvd {A : Type*} [CommRing A] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (S : Finset (HeightOneSpectrum (𝓞 F))) (χ : Ideal (𝓞 F) → A) {𝔞 : Ideal (𝓞 F)} (h : ¬ 𝔭.asIdeal ∣ 𝔞) :
    charDeplete (insert 𝔭 S) χ 𝔞 = charDeplete S χ 𝔞 :=
  if_congr ⟨fun hp v hv ↦ hp v (Finset.mem_insert_of_mem hv), fun hs v hv ↦ (Finset.mem_insert.mp hv).elim (fun e ↦ e ▸ h) (hs v)⟩ rfl rfl

private theorem heckeQ_wkCoeffGen_eq {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hT : ∀ v ∈ T, v.asIdeal ≠ 𝔮.1)
    (hψ : charOnIdeal ψ' 𝔮.1 = charDeplete S₁ (charOnIdeal ψ) 𝔮.1 * charDeplete S₂ (fun _ ↦ 1) 𝔮.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' 𝔮 c).coeff 𝔪 = (charDeplete S₁ (charOnIdeal ψ) 𝔮.1 + charDeplete S₂ (fun _ ↦ 1) 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat) * c.coeff 𝔪 := by
  rw [heckeQ_smoothT_coeff k ψ ψ' T h𝔮 hT hc 𝔪]
  simp_rw [fun 𝔞 ↦ heckeQ_eisSum_coeff k 𝔫' ψ' (charDeplete_one S₁ (charOnIdeal_one ψ)) (charDeplete_mul S₁ (charOnIdeal_mul ψ))
    (charDeplete_one S₂ rfl) (charDeplete_mul S₂ (χ := fun _ ↦ (1 : A)) (fun _ _ ↦ (mul_one 1).symm)) h𝔮 hψ (c := ((eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)), 0) : QExpansion F A)) rfl 𝔞,
    smoothT_const_mul]; rw [show smoothT k ψ T (QExpansion.coeff (eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ fun x ↦ 1), 0)) 𝔪 = c.coeff 𝔪 from congrFun hc.symm 𝔪]

private theorem heckeQ_wkCoeffGen_U_zero {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (h0 : charDeplete S₁ (charOnIdeal ψ) 𝔭.asIdeal = 0 ∨ charDeplete S₂ (fun _ ↦ (1 : A)) 𝔭.asIdeal = 0)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 = (charDeplete S₁ (charOnIdeal ψ) 𝔭.asIdeal + charDeplete S₂ (fun _ ↦ 1) 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat) * c.coeff 𝔪 := by
  simpa only [primeIdeal0_val] using heckeQ_wkCoeffGen_eq k 𝔠 𝔫' T S₁ S₂ ψ ψ' 𝔭.isPrime
    (fun w hw h ↦ hT (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw))
    (by rw [primeIdeal0_val, charOnIdeal_eq_zero_of_dvd ψ' h𝔭𝔫 dvd_rfl]; rcases h0 with h | h <;> simp [h]) hc 𝔪

/-- Good `T_𝔩`-eigenvalue on `wkCoeffGen`: `(ψ(𝔩) + N 𝔩^{k - 1})`. -/
theorem heckeQ_wkCoeffGen_good {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔩 : (Ideal (𝓞 F))⁰} (h𝔩 : 𝔩.1.IsPrime)
    (hT : ∀ v ∈ T, v.asIdeal ≠ 𝔩.1) (hS₁ : ∀ v ∈ S₁, v.asIdeal ≠ 𝔩.1)
    (hS₂ : ∀ v ∈ S₂, v.asIdeal ≠ 𝔩.1) (hψ : charOnIdeal ψ' 𝔩.1 = charOnIdeal ψ 𝔩.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' 𝔩 c).coeff 𝔪 =
      (charOnIdeal ψ 𝔩.1 + (Ideal.absNorm 𝔩.1 : A) ^ (k - 1).toNat) * c.coeff 𝔪 := by
  have h1 := charDeplete_of_forall_ne h𝔩 hS₁ (charOnIdeal ψ); have h2 := charDeplete_of_forall_ne h𝔩 hS₂ (fun _ ↦ (1 : A))
  simpa [h1, h2] using heckeQ_wkCoeffGen_eq k 𝔠 𝔫' T S₁ S₂ ψ ψ' h𝔩 hT (by simp [h1, h2, hψ]) hc 𝔪

/-- Good `T_𝔩`-eigenvalue on `wkCoeff` for `.one`, `.oneP`, and `.psiP`
(DK `L2661, L3444–3446, L3504`, BS2 `L416`). -/
theorem heckeQ_wkCoeff_good {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {v : WkVariant} (hv : v ≠ .dual)
    {𝔩 : (Ideal (𝓞 F))⁰} (h𝔩 : 𝔩.1.IsPrime)
    (hT : ∀ w ∈ T, w.asIdeal ≠ 𝔩.1) (hP : ∀ w ∈ P_dep, w.asIdeal ≠ 𝔩.1)
    (hψ : charOnIdeal ψ' 𝔩.1 = charOnIdeal ψ 𝔩.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ v) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' 𝔩 c).coeff 𝔪 =
      (charOnIdeal ψ 𝔩.1 + (Ideal.absNorm 𝔩.1 : A) ^ (k - 1).toNat) * c.coeff 𝔪 := by
  cases v with
  | one  => exact heckeQ_wkCoeffGen_good k 𝔠 𝔫' T ∅ ∅ ψ ψ' h𝔩 hT (by simp) (by simp) hψ hc 𝔪
  | oneP => exact heckeQ_wkCoeffGen_good k 𝔠 𝔫' T ∅ P_dep ψ ψ' h𝔩 hT (by simp) hP hψ hc 𝔪
  | psiP => exact heckeQ_wkCoeffGen_good k 𝔠 𝔫' T P_dep ∅ ψ ψ' h𝔩 hT hP (by simp) hψ hc 𝔪
  | dual => exact absurd rfl hv

/-- Good `T_𝔩`-eigenvalue on the dual variant `W_k(1, ψ)`: `(1 + ψ(𝔩) N 𝔩^{k - 1})`. -/
theorem heckeQ_wkCoeff_dual_good {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔩 : (Ideal (𝓞 F))⁰} (h𝔩 : 𝔩.1.IsPrime) (hT : ∀ w ∈ T, w.asIdeal ≠ 𝔩.1)
    (hψ : charOnIdeal ψ' 𝔩.1 = charOnIdeal ψ 𝔩.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ .dual) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' 𝔩 c).coeff 𝔪 =
      (1 + charOnIdeal ψ 𝔩.1 * (Ideal.absNorm 𝔩.1 : A) ^ (k - 1).toNat) * c.coeff 𝔪 := by
  have hc' : c.coeff = smoothT k ψ T (eisSum k (fun _ ↦ 1) (charOnIdeal ψ)) := hc
  rw [heckeQ_smoothT_coeff k ψ ψ' T h𝔩 hT hc' 𝔪]
  have heis : ∀ 𝔞, (heckeQ k 𝔫' ψ' 𝔩 ((eisSum k (fun _ ↦ 1) (charOnIdeal ψ), 0) : QExpansion F A)).coeff 𝔞 =
      (1 + charOnIdeal ψ 𝔩.1 * (Ideal.absNorm 𝔩.1 : A) ^ (k - 1).toNat) * eisSum k (fun _ ↦ 1) (charOnIdeal ψ) 𝔞 := fun 𝔞 ↦
    heckeQ_eisSum_coeff k 𝔫' ψ' (f₁ := fun _ ↦ 1) rfl (fun _ _ ↦ (mul_one 1).symm) (charOnIdeal_one ψ) (charOnIdeal_mul ψ) h𝔩 (by simp [hψ]) rfl 𝔞
  simp_rw [heis, smoothT_const_mul]; rw [← hc']

/-- `U_𝔭`-eigenvalue `(N 𝔭)^{k - 1}` on `W_k(ψ, 1)` for `𝔭 ∣ 𝔠` (DK `L2663, L3454`, BS2 `L416`). -/
theorem heckeQ_wkCoeff_U_one {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭𝔠 : 𝔭.asIdeal ∣ 𝔠.1) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (hT : 𝔭 ∉ T) {c : QExpansion F A} (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ .one)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 =
      (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat * c.coeff 𝔪 := by
  have hT' : ∀ w ∈ T, w.asIdeal ≠ (primeIdeal0 𝔭).1 := fun w hw h ↦ hT (HeightOneSpectrum.ext h ▸ hw)
  have hψ : charOnIdeal ψ' (primeIdeal0 𝔭).1 = charOnIdeal ψ (primeIdeal0 𝔭).1 := by
    rw [primeIdeal0_val, charOnIdeal_eq_zero_of_dvd ψ' h𝔭𝔫 dvd_rfl, charOnIdeal_eq_zero_of_dvd ψ h𝔭𝔠 dvd_rfl]
  simpa [primeIdeal0_val, charOnIdeal_eq_zero_of_dvd ψ h𝔭𝔠 dvd_rfl] using
    heckeQ_wkCoeffGen_good k 𝔠 𝔫' T ∅ ∅ ψ ψ' 𝔭.isPrime hT' (by simp) (by simp) hψ hc 𝔪

/-- `U_𝔭`-eigenvalue `ψ(𝔭)` on `W_k(ψ, 1_{P_dep})` for `𝔭 ∈ P_dep` (DK Cor 8.19, `L3350–3362`). -/
theorem heckeQ_wkCoeff_U_oneP {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭P : 𝔭 ∈ P_dep) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (hT : 𝔭 ∉ T) {c : QExpansion F A} (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ .oneP)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 = charOnIdeal ψ 𝔭.asIdeal * c.coeff 𝔪 := by
  have h2 : charDeplete P_dep (fun _ ↦ (1 : A)) 𝔭.asIdeal = 0 := charDeplete_eq_zero_of_mem h𝔭P _ dvd_rfl
  simpa [h2] using heckeQ_wkCoeffGen_U_zero k 𝔠 𝔫' T ∅ P_dep ψ ψ' hT h𝔭𝔫 (Or.inr h2) hc 𝔪

/-- `U_𝔭`-eigenvalue `(N 𝔭)^{k - 1}` on `W_k(ψ_{P_dep}, 1)` for `𝔭 ∣ 𝔠` or `𝔭 ∈ P_dep`. -/
theorem heckeQ_wkCoeff_U_psiP {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔠.1 ∨ 𝔭 ∈ P_dep) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (hT : 𝔭 ∉ T) {c : QExpansion F A} (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ .psiP)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 =
      (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat * c.coeff 𝔪 := by
  have h1 : charDeplete P_dep (charOnIdeal ψ) 𝔭.asIdeal = 0 := h𝔭.elim
    (fun hc_dvd ↦ by simp only [charDeplete, charOnIdeal_eq_zero_of_dvd ψ hc_dvd dvd_rfl]; split_ifs <;> rfl)
    (fun hmem ↦ charDeplete_eq_zero_of_mem hmem _ dvd_rfl)
  simpa [h1] using heckeQ_wkCoeffGen_U_zero k 𝔠 𝔫' T P_dep ∅ ψ ψ' hT h𝔭𝔫 (Or.inl h1) hc 𝔪

/-- `U_𝔭`-eigenvalue `1` on the dual variant `W_k(1, ψ)` for `𝔭 ∣ 𝔠`. -/
theorem heckeQ_wkCoeff_U_dual {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭𝔠 : 𝔭.asIdeal ∣ 𝔠.1) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (hT : 𝔭 ∉ T) {c : QExpansion F A} (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ .dual)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 = c.coeff 𝔪 := by
  have hT' : ∀ w ∈ T, w.asIdeal ≠ (primeIdeal0 𝔭).1 := fun w hw h ↦ hT (HeightOneSpectrum.ext h ▸ hw)
  have hψ : charOnIdeal ψ' (primeIdeal0 𝔭).1 = charOnIdeal ψ (primeIdeal0 𝔭).1 := by
    rw [primeIdeal0_val, charOnIdeal_eq_zero_of_dvd ψ' h𝔭𝔫 dvd_rfl, charOnIdeal_eq_zero_of_dvd ψ h𝔭𝔠 dvd_rfl]
  simpa [primeIdeal0_val, charOnIdeal_eq_zero_of_dvd ψ h𝔭𝔠 dvd_rfl] using
    heckeQ_wkCoeff_dual_good k 𝔠 𝔫' T P_dep ψ ψ' 𝔭.isPrime hT' hψ hc 𝔪

private theorem heckeQ_sub_wkCoeffGen_core {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T) (hS₁ : 𝔭 ∉ S₁) (hS₂ : 𝔭 ∉ S₂) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (C C' : A) (f₁' f₂' : Ideal (𝓞 F) → A)
    (hf₁' : ∀ a b, f₁' (a * b) = f₁' a * f₁' b) (hf₂' : ∀ a b, f₂' (a * b) = f₂' a * f₂' b)
    (hb : ∀ 𝔟 : (Ideal (𝓞 F))⁰, ¬ 𝔭.asIdeal ∣ 𝔟.1 → eisSum k f₁' f₂' 𝔟 = eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)) 𝔟)
    (hstep : ∀ e : ℕ, geomSum (charOnIdeal ψ 𝔭.asIdeal) ((Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat) (e + 1) -
      C * geomSum (charOnIdeal ψ 𝔭.asIdeal) ((Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat) e = C' * eisSum k f₁' f₂' (primeIdeal0 𝔭 ^ e))
    (𝔪 : (Ideal (𝓞 F))⁰) : (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 - C * c.coeff 𝔪 = C' * smoothT k ψ T (eisSum k f₁' f₂') 𝔪 := by
  have hψ0 : charOnIdeal ψ' 𝔭.asIdeal = 0 := charOnIdeal_eq_zero_of_dvd ψ' h𝔭𝔫 dvd_rfl
  rw [heckeQ_smoothT_coeff k ψ ψ' T 𝔭.isPrime (fun w hw h ↦ hT (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) hc 𝔪,
    hc, wkCoeffGen, ← smoothT_const_mul, smoothT_sub, ← smoothT_const_mul]
  rw [show smoothT k ψ T (fun 𝔞 ↦ (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) ((eisSum k (charDeplete S₁ (charOnIdeal ψ))
      (charDeplete S₂ (fun _ ↦ 1)), 0) : QExpansion F A)).coeff 𝔞 - C * eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)) 𝔞) 𝔪 =
    smoothT k ψ T (fun 𝔞 ↦ C' * eisSum k f₁' f₂' 𝔞) 𝔪 from by
    congr 1; ext 𝔞; obtain ⟨e, 𝔟, rfl, hnd⟩ := exists_prime_pow_mul_not_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime 𝔞
    have hhecke : (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) ((eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)), 0) : QExpansion F A)).coeff (primeIdeal0 𝔭 ^ e * 𝔟) =
        eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)) (primeIdeal0 𝔭 ^ (e + 1) * 𝔟) := by
      rw [show primeIdeal0 𝔭 ^ (e + 1) * 𝔟 = primeIdeal0 𝔭 ^ e * 𝔟 * primeIdeal0 𝔭 by rw [pow_succ, mul_right_comm]]
      simp [heckeQ, QExpansion.coeff, primeIdeal0_val, hψ0]; by_cases h : 𝔭.asIdeal ∣ 𝔭.asIdeal ^ e * 𝔟.1 <;> simp [h]
    have hcop : ∀ n : ℕ, IsCoprime (primeIdeal0 𝔭 ^ n).1 𝔟.1 := fun n ↦
      (SubmonoidClass.coe_pow (primeIdeal0 𝔭) n).symm ▸ (isCoprime_of_isPrime_not_dvd 𝔭.isPrime hnd).pow_left
    have hf₁ := charDeplete_mul S₁ (charOnIdeal_mul ψ); have hf₂ := charDeplete_mul S₂ (χ := fun _ ↦ (1 : A)) (fun _ _ ↦ (mul_one 1).symm)
    have hx := primeIdeal0_val 𝔭 ▸ charDeplete_of_forall_ne 𝔭.isPrime (fun w hw h ↦ hS₁ (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) (charOnIdeal ψ)
    have hy := primeIdeal0_val 𝔭 ▸ charDeplete_of_forall_ne 𝔭.isPrime (fun w hw h ↦ hS₂ (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) (fun _ ↦ (1 : A))
    have hs := hstep e; simp only [geomSum] at hs
    rw [hhecke, eisSum_mul_of_coprime k hf₁ hf₂ (hcop (e + 1)), eisSum_mul_of_coprime k hf₁ hf₂ (hcop e), eisSum_mul_of_coprime k hf₁' hf₂' (hcop e), hb 𝔟 hnd,
      eisSum_prime_pow k (charDeplete_one S₁ (charOnIdeal_one ψ)) hf₁ (charDeplete_one S₂ rfl) hf₂ 𝔭.isPrime (e + 1),
      eisSum_prime_pow k (charDeplete_one S₁ (charOnIdeal_one ψ)) hf₁ (charDeplete_one S₂ rfl) hf₂ 𝔭.isPrime e, primeIdeal0_val, hx, hy, one_mul,
      show ∀ u v w : A, u * w - C * (v * w) = (u - C * v) * w from fun _ _ _ ↦ by ring, hs]; ring]

/-- `(U_𝔭 - ψ(𝔭)) W_k(ψ_{S₁}, 1_{S₂}) = (N 𝔭)^{k - 1} W_k(ψ_{insert 𝔭 S₁}, 1_{S₂})`. -/
theorem heckeQ_sub_psi_wkCoeffGen [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T) (hS₁ : 𝔭 ∉ S₁) (hS₂ : 𝔭 ∉ S₂)
    (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 - charOnIdeal ψ 𝔭.asIdeal * c.coeff 𝔪 =
      (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat * wkCoeffGen k 𝔠 T (insert 𝔭 S₁) S₂ ψ 𝔪 := by
  have hf₁' := charDeplete_mul (insert 𝔭 S₁) (charOnIdeal_mul ψ); have hf₂ := charDeplete_mul S₂ (χ := fun _ ↦ (1 : A)) (fun _ _ ↦ (mul_one 1).symm)
  refine heckeQ_sub_wkCoeffGen_core k 𝔠 𝔫' T S₁ S₂ ψ ψ' hT hS₁ hS₂ h𝔭𝔫 hc (charOnIdeal ψ 𝔭.asIdeal) ((Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat)
    (charDeplete (insert 𝔭 S₁) (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)) hf₁' hf₂
    (fun 𝔟 hnd ↦ Finset.sum_congr rfl fun 𝔯 h𝔯 ↦ by rw [charDeplete_insert_of_not_dvd _ _ _ fun h ↦
      hnd ((congrArg Subtype.val (idealDiv_spec (mem_idealDivisors_iff.mp h𝔯))).symm ▸ dvd_mul_of_dvd_right h _)]) (fun e ↦ ?_) 𝔪
  have h2 := primeIdeal0_val 𝔭 ▸ charDeplete_of_forall_ne 𝔭.isPrime (fun w hw h ↦ hS₂ (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) (fun _ ↦ (1 : A))
  rw [eisSum_prime_pow k (charDeplete_one _ (charOnIdeal_one ψ)) hf₁' (charDeplete_one S₂ rfl) hf₂ 𝔭.isPrime e,
    primeIdeal0_val, charDeplete_eq_zero_of_mem (Finset.mem_insert_self 𝔭 S₁) _ dvd_rfl, h2, one_mul, geomSum_succ_left, add_sub_cancel_left, pow_succ',
    Finset.sum_eq_single e (fun j hj hne ↦ by rw [zero_pow (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne)).ne', zero_mul]) (by simp),
    Nat.sub_self, pow_zero, one_mul]

/-- `(U_𝔭 - (N 𝔭)^{k - 1}) W_k(ψ_{S₁}, 1_{S₂}) = ψ(𝔭) W_k(ψ_{S₁}, 1_{insert 𝔭 S₂})`. -/
theorem heckeQ_sub_norm_wkCoeffGen [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T) (hS₁ : 𝔭 ∉ S₁) (hS₂ : 𝔭 ∉ S₂)
    (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) c).coeff 𝔪 -
        (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat * c.coeff 𝔪 =
      charOnIdeal ψ 𝔭.asIdeal * wkCoeffGen k 𝔠 T S₁ (insert 𝔭 S₂) ψ 𝔪 := by
  have hf₁ := charDeplete_mul S₁ (charOnIdeal_mul ψ); have hf₂' := charDeplete_mul (insert 𝔭 S₂) (χ := fun _ ↦ (1 : A)) (fun _ _ ↦ (mul_one 1).symm)
  refine heckeQ_sub_wkCoeffGen_core k 𝔠 𝔫' T S₁ S₂ ψ ψ' hT hS₁ hS₂ h𝔭𝔫 hc ((Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat)
    (charOnIdeal ψ 𝔭.asIdeal) (charDeplete S₁ (charOnIdeal ψ)) (charDeplete (insert 𝔭 S₂) (fun _ ↦ 1)) hf₁ hf₂'
    (fun 𝔟 hnd ↦ Finset.sum_congr rfl fun 𝔯 h𝔯 ↦ by rw [charDeplete_insert_of_not_dvd _ _ _ fun h ↦ hnd (h.trans (mem_idealDivisors_iff.mp h𝔯))]) (fun e ↦ ?_) 𝔪
  have h1 := primeIdeal0_val 𝔭 ▸ charDeplete_of_forall_ne 𝔭.isPrime (fun w hw h ↦ hS₁ (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) (charOnIdeal ψ)
  rw [eisSum_prime_pow k (charDeplete_one S₁ (charOnIdeal_one ψ)) hf₁ (charDeplete_one _ rfl) hf₂' 𝔭.isPrime e,
    primeIdeal0_val, charDeplete_eq_zero_of_mem (Finset.mem_insert_self 𝔭 S₂) _ dvd_rfl, h1, zero_mul, geomSum_succ_right, add_sub_cancel_right, pow_succ',
    Finset.sum_eq_single 0 (fun j _ hne ↦ by rw [zero_pow hne, mul_zero]) (by simp), Nat.sub_zero, pow_zero, mul_one]

/-- Explicit `U_𝔭^n`-splitting identity feeding DK Cor 8.19 Case 1a (Dasgupta–Kakde (2023)). -/
theorem heckeQ_pow_wkCoeffGen_split [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {A : Type*} [CommRing A] (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T) (hS₁ : 𝔭 ∉ S₁) (hS₂ : 𝔭 ∉ S₂)
    (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    {c : QExpansion F A} (hc : c.coeff = wkCoeffGen k 𝔠 T S₁ S₂ ψ) (n : ℕ)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    (charOnIdeal ψ 𝔭.asIdeal - (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat) *
        (((heckeQ k 𝔫' ψ' (primeIdeal0 𝔭)) ^ n) c).coeff 𝔪 =
      charOnIdeal ψ 𝔭.asIdeal ^ (n + 1) * wkCoeffGen k 𝔠 T S₁ (insert 𝔭 S₂) ψ 𝔪 -
        ((Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat) ^ (n + 1) *
          wkCoeffGen k 𝔠 T (insert 𝔭 S₁) S₂ ψ 𝔪 := by
  let U := heckeQ k 𝔫' ψ' (primeIdeal0 𝔭); let x := charOnIdeal ψ 𝔭.asIdeal; let y := (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat
  let w₁ := wkCoeffGen k 𝔠 T (insert 𝔭 S₁) S₂ ψ; let w₂ := wkCoeffGen k 𝔠 T S₁ (insert 𝔭 S₂) ψ
  have hU_w₁ : ∀ 𝔞, (U ((w₁, 0) : QExpansion F A)).coeff 𝔞 = y * w₁ 𝔞 := fun 𝔞 ↦ by
    have h1 : charDeplete (insert 𝔭 S₁) (charOnIdeal ψ) 𝔭.asIdeal = 0 := charDeplete_eq_zero_of_mem (Finset.mem_insert_self 𝔭 S₁) _ dvd_rfl
    have h2 : charDeplete S₂ (fun _ ↦ (1 : A)) 𝔭.asIdeal = 1 :=
      primeIdeal0_val 𝔭 ▸ charDeplete_of_forall_ne 𝔭.isPrime (fun w hw h ↦ hS₂ (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) (fun _ ↦ (1 : A))
    have h := heckeQ_wkCoeffGen_U_zero k 𝔠 𝔫' T (insert 𝔭 S₁) S₂ ψ ψ' hT h𝔭𝔫 (Or.inl h1) (c := ((w₁, 0) : QExpansion F A)) rfl 𝔞
    rwa [h1, h2, zero_add, one_mul] at h
  have hU_w₂ : ∀ 𝔞, (U ((w₂, 0) : QExpansion F A)).coeff 𝔞 = x * w₂ 𝔞 := fun 𝔞 ↦ by
    have h2 : charDeplete (insert 𝔭 S₂) (fun _ ↦ (1 : A)) 𝔭.asIdeal = 0 := charDeplete_eq_zero_of_mem (Finset.mem_insert_self 𝔭 S₂) _ dvd_rfl
    have h1 : charDeplete S₁ (charOnIdeal ψ) 𝔭.asIdeal = x :=
      primeIdeal0_val 𝔭 ▸ charDeplete_of_forall_ne 𝔭.isPrime (fun w hw h ↦ hS₁ (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw)) (charOnIdeal ψ)
    have h := heckeQ_wkCoeffGen_U_zero k 𝔠 𝔫' T S₁ (insert 𝔭 S₂) ψ ψ' hT h𝔭𝔫 (Or.inr h2) (c := ((w₂, 0) : QExpansion F A)) rfl 𝔞
    rwa [h1, h2, zero_mul, add_zero] at h
  induction n generalizing 𝔪 with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    linear_combination heckeQ_sub_norm_wkCoeffGen k 𝔠 𝔫' T S₁ S₂ ψ ψ' hT hS₁ hS₂ h𝔭𝔫 hc 𝔪 - heckeQ_sub_psi_wkCoeffGen k 𝔠 𝔫' T S₁ S₂ ψ ψ' hT hS₁ hS₂ h𝔭𝔫 hc 𝔪
  | succ m ih =>
    let d₂ : QExpansion F A := x ^ (m + 1) • ((w₂, 0) : QExpansion F A) - y ^ (m + 1) • ((w₁, 0) : QExpansion F A)
    have hU_eq (f₁ f₂ : QExpansion F A) (hf : ∀ 𝔞, f₁.1 𝔞 = f₂.1 𝔞) : (U f₁).1 𝔪 = (U f₂).1 𝔪 := by simp only [U, heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hf]
    have hUc := hU_eq ((x - y) • ((U ^ m) c)) d₂ fun 𝔞 ↦ by change (x - y) * ((U ^ m) c).coeff 𝔞 = x ^ (m + 1) * w₂ 𝔞 - y ^ (m + 1) * w₁ 𝔞; exact ih 𝔞
    have hmul := congrArg (fun d : QExpansion F A ↦ d.coeff 𝔪) (U.map_smul (x - y) ((U ^ m) c))
    simp only [QExpansion.coeff, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at hmul
    rw [pow_succ', mul_apply_eq_comp]; change (x - y) * (U ((U ^ m) c)).1 𝔪 = _
    rw [← hmul, hUc]; dsimp only [d₂]; change (U (x ^ (m + 1) • (w₂, 0) - y ^ (m + 1) • (w₁, 0))).coeff 𝔪 = _
    rw [map_sub, map_smul, map_smul]; change x ^ (m + 1) * (U ((w₂, 0) : QExpansion F A)).coeff 𝔪 - y ^ (m + 1) * (U ((w₁, 0) : QExpansion F A)).coeff 𝔪 = _; rw [hU_w₂, hU_w₁]; ring

end Lib.HilbertModularForms
