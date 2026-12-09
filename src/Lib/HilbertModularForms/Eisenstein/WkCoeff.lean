module

public import Lib.HilbertModularForms.Eisenstein.QExpData
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar

/-!
# Fourier coefficients of modified Eisenstein series `W_1` and `W_k`

Defines the `T`-smoothing operator and explicit Fourier coefficients `wkCoeff` for all variants of
`W_k` in DK §8.1, §8.3–8.4 (`dk.txt L2749–2752, L3104–3190, L3320–3401`) and BS2 §5 (`L411–437`):
`WkVariant`, `wkLevel`, `wkChar`, `smoothCoeff`, `smoothT`, `wkCoeffGen`, `wkCoeff`, normalization
`wkCoeff_one`, ring-hom functoriality `wkCoeff_map`, and weight-`1` congruences modulo `p^N`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Variants of the `T`-smoothed Eisenstein series `W_k` used across DK Cases 1a, 1b, 2 and BS2:
* `.one`: `W_k(ψ, 1)` (DK Thms 8.17–8.18, Cor 8.19 Case 1a, BS2 Thm 5.2);
* `.oneP`: `W_k(ψ, 1_{P_dep})` (DK Cor 8.19 Case 1a/1b);
* `.psiP`: `W_k(ψ_{P_dep}, 1)` (DK Cor 8.19 Case 1b, Cor 8.21 Case 2);
* `.dual`: `W_k(1, ψ)` (dual Eisenstein series with `T_𝔩`-eigenvalue `1 + ψ(𝔩) N 𝔩^{k - 1}`). -/
inductive WkVariant
  | one
  | oneP
  | psiP
  | dual
  deriving DecidableEq, Repr

/-- Level of the modified Eisenstein series `W_k` for base modulus `𝔠`, smoothing primes `T`,
and extra depletion/stabilization primes `P_dep`. -/
def wkLevel (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) :
    WkVariant → (Ideal (𝓞 F))⁰
  | .one  => 𝔠 * prodIdeal T
  | .oneP => 𝔠 * prodIdeal T * prodIdeal P_dep
  | .psiP => 𝔠 * prodIdeal T * prodIdeal P_dep
  | .dual => 𝔠 * prodIdeal T

theorem narrowRayModulus_dvd_wkLevel (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (v : WkVariant) :
    narrowRayModulus 𝔠 ∣ narrowRayModulus (wkLevel 𝔠 T P_dep v) := by
  cases v with
  | one  => exact narrowRayModulus_dvd_mul 𝔠 (prodIdeal T)
  | dual => exact narrowRayModulus_dvd_mul 𝔠 (prodIdeal T)
  | oneP =>
    exact Modulus.dvd_trans (narrowRayModulus_dvd_mul 𝔠 (prodIdeal T))
      (narrowRayModulus_dvd_mul (𝔠 * prodIdeal T) (prodIdeal P_dep))
  | psiP =>
    exact Modulus.dvd_trans (narrowRayModulus_dvd_mul 𝔠 (prodIdeal T))
      (narrowRayModulus_dvd_mul (𝔠 * prodIdeal T) (prodIdeal P_dep))

/-- Nebentypus character induced from `G_𝔠^+` to `G_{wkLevel 𝔠 T P_dep v}^+`. -/
def wkChar {A : Type*} [CommRing A] (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (v : WkVariant)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) :
    NarrowRayClassGroup (wkLevel 𝔠 T P_dep v) →* Aˣ :=
  ψ.comp (classMap (narrowRayModulus_dvd_wkLevel 𝔠 T P_dep v))

/-- Smoothing weight `μ(𝔪) ψ(𝔪) (N 𝔪)^k` for `𝔪 = ∏_{v ∈ S} v` (DK Def 8.2, `dk.txt L2751`). -/
def smoothCoeff {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (S : Finset (HeightOneSpectrum (𝓞 F))) : A :=
  (-1 : A) ^ S.card * ∏ v ∈ S, charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : A) ^ k.toNat

/-- Action of the `T`-smoothing operator `∑_{𝔪 ∣ 𝔱} μ(𝔪) ψ(𝔪) (N 𝔪)^k (· | 𝔪)` on non-constant
Fourier coefficients. -/
def smoothT {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : (Ideal (𝓞 F))⁰ → A) (𝔪 : (Ideal (𝓞 F))⁰) : A :=
  open Classical in
  ∑ S ∈ T.powerset,
    if (prodIdeal S).1 ∣ 𝔪.1 then smoothCoeff k ψ S * c (idealDiv 𝔪 (prodIdeal S)) else 0

/-- Generalized `T`-smoothed Eisenstein coefficients `W_k(ψ_{S₁}, 1_{S₂})` over any commutative
ring `A`. -/
def wkCoeffGen {A : Type*} [CommRing A] (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) : (Ideal (𝓞 F))⁰ → A :=
  smoothT k ψ T (eisSum k (charDeplete S₁ (charOnIdeal ψ)) (charDeplete S₂ (fun _ ↦ 1)))

/-- Explicit non-constant Fourier coefficients of `W_k` for each `WkVariant` over any commutative
ring `A` (DK Def 8.2, Prop 8.14, Cors 8.19 & 8.21, BS2 §5). -/
def wkCoeff {A : Type*} [CommRing A] (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) : WkVariant → (Ideal (𝓞 F))⁰ → A
  | .one  => wkCoeffGen k 𝔠 T ∅ ∅ ψ
  | .oneP => wkCoeffGen k 𝔠 T ∅ P_dep ψ
  | .psiP => wkCoeffGen k 𝔠 T P_dep ∅ ψ
  | .dual => smoothT k ψ T (eisSum k (fun _ ↦ 1) (charOnIdeal ψ))

/-! ### Normalization (`c(1) = 1`) and ring-homomorphism functoriality -/

@[simp]
theorem smoothCoeff_empty {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) :
    smoothCoeff k ψ (∅ : Finset (HeightOneSpectrum (𝓞 F))) = 1 := by
  simp [smoothCoeff]

theorem smoothT_one {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {c : (Ideal (𝓞 F))⁰ → A} (hc : c 1 = 1) :
    smoothT k ψ T c 1 = 1 := by
  classical
  unfold smoothT
  rw [Finset.sum_eq_single (∅ : Finset (HeightOneSpectrum (𝓞 F)))]
  · simp [hc]
  · intro S _ hS
    split_ifs with h
    · exact absurd (prodIdeal_dvd_one_iff.mp (by simpa using h)) hS
    · rfl
  · simp

@[simp]
theorem wkCoeffGen_one {A : Type*} [CommRing A] (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) :
    wkCoeffGen k 𝔠 T S₁ S₂ ψ 1 = 1 :=
  smoothT_one k ψ T (eisSum_one k (charDeplete_one S₁ (charOnIdeal_one ψ)) (charDeplete_one S₂ rfl))

@[simp]
theorem wkCoeff_one {A : Type*} [CommRing A] (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (v : WkVariant) :
    wkCoeff k 𝔠 T P_dep ψ v 1 = 1 := by
  cases v with
  | one  => exact wkCoeffGen_one k 𝔠 T ∅ ∅ ψ
  | oneP => exact wkCoeffGen_one k 𝔠 T ∅ P_dep ψ
  | psiP => exact wkCoeffGen_one k 𝔠 T P_dep ∅ ψ
  | dual => exact smoothT_one k ψ T (eisSum_one k rfl (charOnIdeal_one ψ))

theorem smoothCoeff_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    φ (smoothCoeff k ψ S) = smoothCoeff k ((Units.map φ.toMonoidHom).comp ψ) S := by
  simp [smoothCoeff, map_mul, map_pow, map_prod, charOnIdeal_map]

theorem smoothT_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (c : (Ideal (𝓞 F))⁰ → A) (𝔪 : (Ideal (𝓞 F))⁰) :
    φ (smoothT k ψ T c 𝔪) =
      smoothT k ((Units.map φ.toMonoidHom).comp ψ) T (φ ∘ c) 𝔪 := by
  classical
  simp only [smoothT, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : (prodIdeal S).1 ∣ 𝔪.1 <;> simp [h, smoothCoeff_map]

theorem wkCoeffGen_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    (𝔠 : (Ideal (𝓞 F))⁰) (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (𝔪 : (Ideal (𝓞 F))⁰) :
    φ (wkCoeffGen k 𝔠 T S₁ S₂ ψ 𝔪) =
      wkCoeffGen k 𝔠 T S₁ S₂ ((Units.map φ.toMonoidHom).comp ψ) 𝔪 := by
  unfold wkCoeffGen
  rw [smoothT_map]
  congr 1; ext 𝔞
  simp [Function.comp_def, eisSum_map, charDeplete_map, charOnIdeal_map]

theorem wkCoeff_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant) (𝔪 : (Ideal (𝓞 F))⁰) :
    φ (wkCoeff k 𝔠 T P_dep ψ v 𝔪) =
      wkCoeff k 𝔠 T P_dep ((Units.map φ.toMonoidHom).comp ψ) v 𝔪 := by
  cases v with
  | one  => exact wkCoeffGen_map φ k 𝔠 T ∅ ∅ ψ 𝔪
  | oneP => exact wkCoeffGen_map φ k 𝔠 T ∅ P_dep ψ 𝔪
  | psiP => exact wkCoeffGen_map φ k 𝔠 T P_dep ∅ ψ 𝔪
  | dual =>
    unfold wkCoeff; rw [smoothT_map]
    congr 1; ext 𝔞
    simp [Function.comp_def, eisSum_map, charOnIdeal_map]

/-! ### Weight-`1` congruences modulo `p^N` (DK `L2711, L3321`, BS2 `L430`) -/

private theorem nat_pow_sub_one_mem_span {A : Type*} [CommRing A] {a p N e : ℕ}
    (hcop : Nat.Coprime a p) (hdvd : Nat.totient (p ^ N) ∣ e) :
    (a : A) ^ e - 1 ∈ Ideal.span {(p ^ N : A)} := by
  have hmod : a ^ e ≡ 1 [MOD p ^ N] := by
    obtain ⟨m, rfl⟩ := hdvd
    rw [pow_mul]
    simpa [one_pow] using (Nat.ModEq.pow_totient (hcop.pow_right N)).pow m
  obtain ⟨q, hq⟩ : (p ^ N : ℤ) ∣ (a ^ e : ℤ) - 1 := by
    simpa [Int.natCast_pow] using (Nat.modEq_iff_dvd.mp hmod.symm)
  have hcast : (a : A) ^ e - 1 = (q : A) * (p ^ N : A) := by
    have := congrArg (Int.cast : ℤ → A) hq
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, Int.cast_mul, mul_comm] using this
  rw [hcast]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private theorem prod_sub_prod_mem {A ι : Type*} [CommRing A] (I : Ideal A) (S : Finset ι)
    (f g : ι → A) (h : ∀ x ∈ S, f x - g x ∈ I) :
    (∏ x ∈ S, f x) - (∏ x ∈ S, g x) ∈ I := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * ((∏ x ∈ s, f x) - ∏ x ∈ s, g x) := by ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_right _ (h a (Finset.mem_insert_self a s)))
      (I.mul_mem_left _ (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

private theorem smoothCoeff_sub_weight_one {A : Type*} [CommRing A] {k : ℤ} (hk : 1 ≤ k)
    {p N : ℕ} (hdvd : Nat.totient (p ^ N) ∣ (k - 1).toNat)
    {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, Nat.Coprime (Ideal.absNorm v.asIdeal) p) :
    smoothCoeff k ψ S - smoothCoeff 1 ψ S ∈ Ideal.span {(p ^ N : A)} := by
  have hk_eq : k.toNat = (k - 1).toNat + 1 := by omega
  unfold smoothCoeff
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (prod_sub_prod_mem _ S _ _ fun v hv ↦ ?_)
  rw [hk_eq, pow_succ, show Int.toNat 1 = 1 from rfl, pow_one,
    show charOnIdeal ψ v.asIdeal *
      ((Ideal.absNorm v.asIdeal : A) ^ (k - 1).toNat * (Ideal.absNorm v.asIdeal : A)) -
      charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : A) =
      (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : A)) *
        ((Ideal.absNorm v.asIdeal : A) ^ (k - 1).toNat - 1) by ring]
  exact Ideal.mul_mem_left _ _ (nat_pow_sub_one_mem_span (hS v hv) hdvd)

private theorem smoothT_eisSum_sub_weight_one {A : Type*} [CommRing A] {k : ℤ} (hk : 1 ≤ k)
    {p N : ℕ} (hdvd : Nat.totient (p ^ N) ∣ (k - 1).toNat)
    {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : ∀ v ∈ T, Nat.Coprime (Ideal.absNorm v.asIdeal) p)
    (f₁ f₂ : Ideal (𝓞 F) → A) {𝔪 : (Ideal (𝓞 F))⁰}
    (hf₂ : ∀ 𝔯 ∈ idealDivisors 𝔪, f₂ 𝔯.1 = 0 ∨ Nat.Coprime (Ideal.absNorm 𝔯.1) p) :
    smoothT k ψ T (eisSum k f₁ f₂) 𝔪 - smoothT 1 ψ T (eisSum 1 f₁ f₂) 𝔪 ∈
      Ideal.span {(p ^ N : A)} := by
  classical
  unfold smoothT
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun S hS ↦ ?_
  by_cases hdiv : (prodIdeal S).1 ∣ 𝔪.1
  · simp only [hdiv, ↓reduceIte]
    have hsplit : smoothCoeff k ψ S * eisSum k f₁ f₂ (idealDiv 𝔪 (prodIdeal S)) -
        smoothCoeff 1 ψ S * eisSum 1 f₁ f₂ (idealDiv 𝔪 (prodIdeal S)) =
        (smoothCoeff k ψ S - smoothCoeff 1 ψ S) * eisSum k f₁ f₂ (idealDiv 𝔪 (prodIdeal S)) +
        smoothCoeff 1 ψ S *
          (eisSum k f₁ f₂ (idealDiv 𝔪 (prodIdeal S)) - eisSum 1 f₁ f₂ (idealDiv 𝔪 (prodIdeal S))) := by ring
    rw [hsplit]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (smoothCoeff_sub_weight_one hk hdvd ψ
      fun v hv ↦ hT v (Finset.mem_powerset.mp hS hv))) (Ideal.mul_mem_left _ _ ?_)
    unfold eisSum
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun 𝔯 h𝔯 ↦ ?_
    have h𝔯𝔪 : 𝔯 ∈ idealDivisors 𝔪 := mem_idealDivisors_iff.mpr <|
      (mem_idealDivisors_iff.mp h𝔯).trans ⟨(prodIdeal S).1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec hdiv)⟩
    rcases hf₂ 𝔯 h𝔯𝔪 with h0 | hcop
    · simp [h0]
    · simp only [sub_self, Int.toNat_zero, pow_zero, mul_one]
      rw [show f₁ (idealDiv (idealDiv 𝔪 (prodIdeal S)) 𝔯).1 * f₂ 𝔯.1 *
          (Ideal.absNorm 𝔯.1 : A) ^ (k - 1).toNat -
          f₁ (idealDiv (idealDiv 𝔪 (prodIdeal S)) 𝔯).1 * f₂ 𝔯.1 =
          (f₁ (idealDiv (idealDiv 𝔪 (prodIdeal S)) 𝔯).1 * f₂ 𝔯.1) *
            ((Ideal.absNorm 𝔯.1 : A) ^ (k - 1).toNat - 1) by ring]
      exact Ideal.mul_mem_left _ _ (nat_pow_sub_one_mem_span hcop hdvd)
  · simp [hdiv]

/-- Congruence `wkCoeffGen k ≡ wkCoeffGen 1 (mod p^N)` at ideals `𝔪` coprime to `p`. -/
theorem wkCoeffGen_modEq_weight_one {A : Type*} [CommRing A] {k : ℤ} (hk : 1 ≤ k)
    {p N : ℕ} (hdvd : Nat.totient (p ^ N) ∣ (k - 1).toNat)
    (𝔠 : (Ideal (𝓞 F))⁰) (T S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, Nat.Coprime (Ideal.absNorm v.asIdeal) p)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) {𝔪 : (Ideal (𝓞 F))⁰}
    (h𝔪 : Nat.Coprime (Ideal.absNorm 𝔪.1) p) :
    wkCoeffGen k 𝔠 T S₁ S₂ ψ 𝔪 - wkCoeffGen 1 𝔠 T S₁ S₂ ψ 𝔪 ∈
      Ideal.span {(p ^ N : A)} :=
  smoothT_eisSum_sub_weight_one hk hdvd ψ T hT _ _ fun 𝔯 h𝔯 ↦ Or.inr <| by
    have hspec := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1)
      (idealDiv_spec (mem_idealDivisors_iff.mp h𝔯))
    simp only [Submonoid.coe_mul, map_mul] at hspec
    exact h𝔪.coprime_dvd_left ⟨Ideal.absNorm (idealDiv 𝔪 𝔯).1, hspec⟩

/-- Congruence `wkCoeff k ≡ wkCoeff 1 (mod p^N)` at ideals `𝔪` coprime to `p` for every variant. -/
theorem wkCoeff_modEq_weight_one {A : Type*} [CommRing A] {k : ℤ} (hk : 1 ≤ k)
    {p N : ℕ} (hdvd : Nat.totient (p ^ N) ∣ (k - 1).toNat)
    (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, Nat.Coprime (Ideal.absNorm v.asIdeal) p)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant) {𝔪 : (Ideal (𝓞 F))⁰}
    (h𝔪 : Nat.Coprime (Ideal.absNorm 𝔪.1) p) :
    wkCoeff k 𝔠 T P_dep ψ v 𝔪 - wkCoeff 1 𝔠 T P_dep ψ v 𝔪 ∈
      Ideal.span {(p ^ N : A)} := by
  cases v with
  | one  => exact wkCoeffGen_modEq_weight_one hk hdvd 𝔠 T ∅ ∅ hT ψ h𝔪
  | oneP => exact wkCoeffGen_modEq_weight_one hk hdvd 𝔠 T ∅ P_dep hT ψ h𝔪
  | psiP => exact wkCoeffGen_modEq_weight_one hk hdvd 𝔠 T P_dep ∅ hT ψ h𝔪
  | dual =>
    exact smoothT_eisSum_sub_weight_one hk hdvd ψ T hT _ _ fun 𝔯 h𝔯 ↦ Or.inr <| by
      have hspec := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1)
        (idealDiv_spec (mem_idealDivisors_iff.mp h𝔯))
      simp only [Submonoid.coe_mul, map_mul] at hspec
      exact h𝔪.coprime_dvd_left ⟨Ideal.absNorm (idealDiv 𝔪 𝔯).1, hspec⟩

/-- Full-ideal congruence `W_k(ψ, 1_{P_dep}) ≡ W_1(ψ, 1_{P_dep}) (mod p^N)` for **all** nonzero
ideals `𝔪` when `P_dep` contains every prime above `p` (DK Cor 8.19). -/
theorem wkCoeff_oneP_modEq_weight_one {A : Type*} [CommRing A] {k : ℤ} (hk : 1 ≤ k)
    {p N : ℕ} [Fact p.Prime] (hdvd : Nat.totient (p ^ N) ∣ (k - 1).toNat)
    (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, Nat.Coprime (Ideal.absNorm v.asIdeal) p)
    (hP : ∀ w : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ w.asIdeal → w ∈ P_dep)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (𝔪 : (Ideal (𝓞 F))⁰) :
    wkCoeff k 𝔠 T P_dep ψ .oneP 𝔪 - wkCoeff 1 𝔠 T P_dep ψ .oneP 𝔪 ∈
      Ideal.span {(p ^ N : A)} := by
  refine smoothT_eisSum_sub_weight_one hk hdvd ψ T hT _ _ fun 𝔯 _ ↦ ?_
  by_cases hcop : Nat.Coprime (Ideal.absNorm 𝔯.1) p
  · exact Or.inr hcop
  · left
    have hp : Nat.Prime p := Fact.out
    have hpdvd : p ∣ Ideal.absNorm 𝔯.1 := by
      by_contra hnd; exact hcop (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hne : 𝔯.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔯.2
    have : Finite (𝓞 F ⧸ 𝔯.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔯.1 hne
    have : Fintype (𝓞 F ⧸ 𝔯.1) := Fintype.ofFinite (𝓞 F ⧸ 𝔯.1)
    have hcard : p ∣ Fintype.card (𝓞 F ⧸ 𝔯.1) := by
      simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using hpdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hcard
    have hnot_top : Ideal.span {(p : 𝓞 F)} ⊔ 𝔯.1 ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨u, hu, r, hr, hur⟩ := htop
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
      have h1 : (p : 𝓞 F) * c + r = 1 := by simpa [mul_comm] using hur
      have hpx : (p : 𝓞 F ⧸ 𝔯.1) * x = 0 := by
        rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
      have hx0 : x = 0 := by
        have hq : Ideal.Quotient.mk 𝔯.1 ((p : 𝓞 F) * c + r) = 1 := by rw [h1, map_one]
        have hr0 : Ideal.Quotient.mk 𝔯.1 r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
        have hpc : (p : 𝓞 F ⧸ 𝔯.1) * Ideal.Quotient.mk 𝔯.1 c = 1 := by
          simpa [map_add, map_mul, hr0] using hq
        calc x = 1 * x := (one_mul x).symm
          _ = Ideal.Quotient.mk 𝔯.1 c * ((p : 𝓞 F ⧸ 𝔯.1) * x) := by rw [← hpc]; ring
          _ = 0 := by rw [hpx, mul_zero]
      exact hp.ne_one (by simpa [hx0] using hx.symm)
    obtain ⟨𝔓, hmax, hle⟩ := Ideal.exists_le_maximal _ hnot_top
    let w : HeightOneSpectrum (𝓞 F) :=
      ⟨𝔓, hmax.isPrime, fun hbot ↦ hne (le_bot_iff.mp (hbot ▸ le_sup_right.trans hle))⟩
    have hpw : (p : 𝓞 F) ∈ w.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hle)
    exact charDeplete_eq_zero_of_mem (hP w hpw) _ (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))

omit [NumberField F] in
theorem totient_prime_pow_dvd_mul {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Nat.totient (p ^ N) ∣ (p - 1) * p ^ N := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Nat.totient_prime_pow hp (Nat.succ_pos n)]
    exact ⟨p, by simp [pow_succ]; ring⟩

omit [NumberField F] in
theorem totient_two_pow_dvd (N : ℕ) : Nat.totient (2 ^ N) ∣ 2 ^ N := by
  simpa using totient_prime_pow_dvd_mul Nat.prime_two N

end Lib.HilbertModularForms
