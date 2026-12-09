module

public import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.GroupRingForms.OrdProjWkGenHelper
import Lib.BrumerStark.GroupRingForms.OrdProjWkHelper
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Lib.HilbertModularForms.Hecke.Commutative
import Mathlib.RingTheory.Coalgebra.IsFrobenius

/-!
# Ordinary Projector Congruences on `wkCoeff`

Formal `q`-expansion congruences for Hida's ordinary projector `ordProjCuspForms` applied to cusp
forms congruent to `W_1(ψ, 1)` or `W_k(ψ, 1)` (shared by `OddCongruence` and
`DyadicCongruence`):
* `ordProjCuspForms_coeffModEq_of_heckeQProd_modEq`: transfers `CoeffModEq J` through
  `ordProjCuspForms` via finite-level `heckeQProd ^ N!` approximations.
* `heckeQProd_pow_wkCoeff_one_modEq`: `heckeQProd Sord ^ N!` fixes `wkCoeff 1 ... .one` mod `p^r`
  for large `N` (both at primes dividing `𝔠` and primes outside `𝔠`).
* `heckeQProd_pow_wkCoeff_k_modEq`: for `k ≥ 2` and `P'` disjoint from `𝔠`, `heckeQProd P' ^ N!`
  sends `wkCoeff k ... .one` to `z · wkCoeff k ... .oneP` mod `p^r` (DK Cor 8.19).
* `heckeQSubPsiProd_wkCoeff`: iterated `(U_𝔭 - ψ(𝔭))` action on `wkCoeffGen` (DK Thm 8.23).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors

namespace Lib.BrumerStark

section OrdProjWk

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Transfers a congruence `QExpansion.CoeffModEq J f c₀` through `ordProjCuspForms` whenever
`(heckeQProd k 𝔫 ψ Sord ^ N! c₀).coeff 𝔪` converges `p`-adically to `target 𝔪` modulo `J`.

Proof sketch: identical to `ordProjQ_coeffModEq`: for each `r`, choose `N ≥ max N₀ |End(M / p^r M)|`
so that `(ordProjCuspForms f).coeff 𝔪 ≡ (heckeQProd ^ N! f).coeff 𝔪 (mod p^r)` and
`heckeQProd ^ N!` preserves `CoeffModEq J` (since every `𝔭 ∈ Sord` divides `𝔫`). Then
`(ordProjCuspForms f).coeff 𝔪 - target 𝔪 ∈ Ideal.span {(p : A) ^ r} ⊔ J` for every `r`, and
`IsHausdorff (Ideal.span {(p : A)}) (A ⧸ J)` finishes the proof. -/
theorem ordProjCuspForms_coeffModEq_of_heckeQProd_modEq (P : PolarizationData F)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    {k : ℤ} (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (Sord : Finset (HeightOneSpectrum (𝓞 F))) (hSord : ∀ 𝔭 ∈ Sord, 𝔭.asIdeal ∣ 𝔫.1)
    [Module.Finite A (cuspFormsOverChar P k 𝔫 A ψ)]
    {J : Ideal A} {f : cuspFormsOverChar P k 𝔫 A ψ} {c₀ : QExpansion F A} {target : (Ideal (𝓞 F))⁰ → A}
    (hcong : QExpansion.CoeffModEq J f.1 c₀)
    (hlim : ∀ (r : ℕ) (𝔪 : (Ideal (𝓞 F))⁰), ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) c₀).coeff 𝔪 - target 𝔪 ∈
        Ideal.span {(p : A) ^ r} ⊔ J) :
    letI : IsNoetherianRing A := isNoetherianRing_of_finite_padicInt (p := p) A
    letI : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_span_prime_of_finite (p := p) A
    letI : Finite (A ⧸ Ideal.span {(p : A)}) := finite_quot_span_prime_of_finite (p := p) A
    QExpansion.CoeffModEq J (ordProjCuspForms P (Ideal.span {(p : A)}) hk 𝔫 ψ Sord hSord f).1
      (coeffQExp target) := by
  have : IsNoetherianRing A := isNoetherianRing_of_finite_padicInt (p := p) A
  have : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_span_prime_of_finite (p := p) A
  have : Finite (A ⧸ Ideal.span {(p : A)}) := finite_quot_span_prime_of_finite (p := p) A
  let I := Ideal.span {(p : A)}
  let M := cuspFormsOverChar P k 𝔫 A ψ
  have hM : ∀ c ∈ M, heckeQProd k 𝔫 ψ Sord c ∈ M :=
    fun _ hc ↦ heckeQProd_mem_cuspFormsOverChar P hk hSord hc
  have : IsAdicComplete I M := isAdicComplete_of_finite I
  have hfinM := finite_quot_pow_smul_top (R := A) (M := M) I
  have hhausQ : IsHausdorff I (A ⧸ J) :=
    IsHausdorff.of_le_jacobson I (A ⧸ J) (IsAdicComplete.le_jacobson I)
  intro 𝔪
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine hhausQ.haus _ fun r ↦ ?_
  have := hfinM r
  let U := LinearMap.restrict (heckeQProd k 𝔫 ψ Sord) hM
  obtain ⟨N₀, hN₀⟩ := hlim r 𝔪
  let N := max N₀ (Nat.card (Module.End A (M ⧸ (I ^ r • ⊤ : Submodule A M))))
  have hdiff : ordProjCuspForms P I hk 𝔫 ψ Sord hSord f - (U ^ N.factorial) f ∈
      (I ^ r • ⊤ : Submodule A M) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfinM U r) f
    rw [← finIdempotent_eq_pow_factorial (modPowEnd I U r) (le_max_right _ _)] at h1
    exact h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U r N.factorial) f)
  have hcoeff_mem : ∀ z ∈ (I ^ r • ⊤ : Submodule A M), z.1.coeff 𝔪 ∈ I ^ r := fun _ hz ↦
    Submodule.smul_induction_on hz
      (fun _ ha _ _ ↦ Ideal.mul_mem_right _ (I ^ r) ha) (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
  have hpow_coe : ∀ n : ℕ, ((U ^ n) f).1 = (heckeQProd k 𝔫 ψ Sord ^ n) f.1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg (heckeQProd k 𝔫 ψ Sord) ih
  have h1 : (ordProjCuspForms P I hk 𝔫 ψ Sord hSord f).1.coeff 𝔪 -
      ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) f.1).coeff 𝔪 ∈ I ^ r := by
    have hm := hcoeff_mem _ hdiff
    rwa [Submodule.coe_sub, hpow_coe] at hm
  have h2 : ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) f.1).coeff 𝔪 -
      ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) c₀).coeff 𝔪 ∈ J :=
    heckeQProd_pow_coeffModEq k 𝔫 ψ Sord hSord N.factorial hcong 𝔪
  have h3 : ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) c₀).coeff 𝔪 - target 𝔪 ∈ I ^ r ⊔ J := by
    rw [show I ^ r = Ideal.span {(p : A) ^ r} from Ideal.span_singleton_pow (p : A) r]
    exact hN₀ N (le_max_left _ _)
  have htot : (ordProjCuspForms P I hk 𝔫 ψ Sord hSord f).1.coeff 𝔪 - target 𝔪 ∈ I ^ r ⊔ J := by
    have hsplit : (ordProjCuspForms P I hk 𝔫 ψ Sord hSord f).1.coeff 𝔪 - target 𝔪 =
        ((ordProjCuspForms P I hk 𝔫 ψ Sord hSord f).1.coeff 𝔪 -
          ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) f.1).coeff 𝔪) +
        (((heckeQProd k 𝔫 ψ Sord ^ N.factorial) f.1).coeff 𝔪 -
          ((heckeQProd k 𝔫 ψ Sord ^ N.factorial) c₀).coeff 𝔪) +
        (((heckeQProd k 𝔫 ψ Sord ^ N.factorial) c₀).coeff 𝔪 - target 𝔪) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)) h3
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htot
  rw [SModEq.zero]
  change Ideal.Quotient.mk J ((ordProjCuspForms P I hk 𝔫 ψ Sord hSord f).1.coeff 𝔪 -
    (coeffQExp target).coeff 𝔪) ∈ (I ^ r • ⊤ : Submodule A (A ⧸ J))
  have hsub_eq : (ordProjCuspForms P I hk 𝔫 ψ Sord hSord f).1.coeff 𝔪 - (coeffQExp target).coeff 𝔪 =
      a + b := hab.symm
  rw [hsub_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero,
    show Ideal.Quotient.mk J a = a • (1 : A ⧸ J) by simp [Algebra.smul_def]]
  exact Submodule.smul_mem_smul ha trivial

/-- For any finite set `Sord` of primes dividing `𝔫` and disjoint from `T` (some possibly dividing
`𝔠`, others prime to `𝔠`), `heckeQProd k 𝔫 ψ' Sord ^ N!` fixes `wkCoeff 1 𝔠 T ∅ ψ .one` modulo
`p^r` for all sufficiently large `N`.

Proof sketch: since `𝔭 ∣ 𝔫` for all `𝔭 ∈ Sord`, `heckeQ k 𝔫 ψ' (primeIdeal0 𝔭)` is independent of
`k` and agrees with weight `1`. Induct on `Sord`: if `𝔭 ∣ 𝔠`, `heckeQ_wkCoeff_U_one` gives
`U_𝔭 W_1 = W_1` identically. If `𝔭 ∤ 𝔠`, then `ψ(𝔭) ∈ Aˣ` is a unit, and `heckeQ_sub_psi_wkCoeffGen`
+ `heckeQ_sub_norm_wkCoeffGen` at weight `1` give `(U_𝔭 - ψ(𝔭))(U_𝔭 - 1) W_1 = 0`, so `U_𝔭` is
invertible on the 2-generator `A`-submodule `Span{W_1, U_𝔭 W_1}` (with `U_𝔭⁻¹ = ψ(𝔭)⁻¹((ψ(𝔭)+1) - U_𝔭)`).
On its finite mod-`p^r` quotient, `U_𝔭^{N!} = id` for all large `N`. -/
theorem heckeQProd_pow_wkCoeff_one_modEq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (T Sord : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    (hSord_dvd : ∀ 𝔭 ∈ Sord, 𝔭.asIdeal ∣ 𝔫.1)
    (hSord_T : ∀ 𝔭 ∈ Sord, 𝔭 ∉ T)
    (r : ℕ) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ((heckeQProd k 𝔫 ψ' Sord ^ N.factorial) (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one))).coeff 𝔪 -
        wkCoeff 1 𝔠 T ∅ ψ .one 𝔪 ∈ Ideal.span {(p : A) ^ r} := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hS : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) → (∀ 𝔭 ∈ S, 𝔭 ∉ T) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        QExpansion.CoeffModEq (Ideal.span {(p : A) ^ r})
          ((heckeQProd k 𝔫 ψ' S ^ N.factorial) (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one)))
          (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      refine ⟨0, fun N _ ↦ ?_⟩
      rw [heckeQProd_empty, one_pow, one_apply_eq_self]
      exact coeffModEq_refl _ _
    | insert 𝔭 S h𝔭 ih =>
      intro hS_dvd hS_T
      obtain ⟨N₁, hN₁⟩ := ih (fun 𝔮 h𝔮 ↦ hS_dvd 𝔮 (Finset.mem_insert_of_mem h𝔮))
        (fun 𝔮 h𝔮 ↦ hS_T 𝔮 (Finset.mem_insert_of_mem h𝔮))
      obtain ⟨N₂, hN₂⟩ := heckeQ_pow_wkCoeff_one_modEq (p := p) k 𝔠 𝔫 T ψ ψ'
        (hS_dvd 𝔭 (Finset.mem_insert_self 𝔭 S)) (hS_T 𝔭 (Finset.mem_insert_self 𝔭 S)) r
      refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
      rw [heckeQProd_insert k 𝔫 ψ' h𝔭,
        show (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 F))⁰) =
          primeIdeal0 𝔭 from rfl,
        (heckeQ_comm_heckeQProd k 𝔫 ψ' 𝔭 S).mul_pow, mul_apply_eq_comp]
      have h1 : QExpansion.CoeffModEq (Ideal.span {(p : A) ^ r})
          ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
            ((heckeQProd k 𝔫 ψ' S ^ N.factorial) (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one))))
          ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
            (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one))) := by
        simpa [heckeQProd_singleton,
          show (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 F))⁰) =
            primeIdeal0 𝔭 from rfl] using heckeQProd_pow_coeffModEq k 𝔫 ψ' {𝔭}
          (fun 𝔮 h𝔮 ↦ (Finset.mem_singleton.mp h𝔮) ▸ hS_dvd 𝔭 (Finset.mem_insert_self 𝔭 S))
          N.factorial (hN₁ N (le_trans (le_max_left _ _) hN))
      exact coeffModEq_trans h1 (hN₂ N (le_trans (le_max_right _ _) hN))
  obtain ⟨N₀, hN₀⟩ := hS Sord hSord_dvd hSord_T
  exact ⟨N₀, fun N hN ↦ hN₀ N hN 𝔪⟩

/-- For `k ≥ 2` and a finite set `P'` of primes above `p` dividing `𝔫` and disjoint from `𝔠` and
`T`, `ψ(𝔭) - (N𝔭)^{k-1}` is a unit in `A` for each `𝔭 ∈ P'`, and with `z` the product of
`ψ(𝔭) * (ψ(𝔭) - (N𝔭)^{k-1})⁻¹`, `(heckeQProd k 𝔫 ψ' P' ^ N!) (wkCoeff k 𝔠 T ∅ ψ .one)` agrees
with `z * wkCoeff k 𝔠 T P' ψ .oneP` modulo `p^r` for all sufficiently large `N` (DK Cor 8.19,
`dk.txt L3344–3352`).

Proof sketch: for each `𝔭 ∈ P'`, `ψ(𝔭) ∈ Aˣ` (since `𝔭 ∤ 𝔠`) and `p ∣ N𝔭` (`dvd_absNorm_of_mem_prime`),
so `(N𝔭)^{k-1} ∈ Ideal.span {(p : A)} ≤ Ideal.jacobson ⊥`; hence `ψ(𝔭) - (N𝔭)^{k-1}` is a unit.
Induct on `P'` using `heckeQ_pow_wkCoeffGen_split`: mod `p^r`, for large `N`,
`ψ(𝔭)^{N! + 1} ≡ ψ(𝔭)` (by finite order of units in `A ⧸ (p^r)`) and `((N𝔭)^{k-1})^{N! + 1} ≡ 0`. -/
theorem heckeQProd_pow_wkCoeff_k_modEq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {k : ℤ} (hk : 2 ≤ k) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (T P' : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    (hP'_p : ∀ 𝔭 ∈ P', (p : 𝓞 F) ∈ 𝔭.asIdeal)
    (hP'_𝔠 : ∀ 𝔭 ∈ P', ¬ 𝔭.asIdeal ∣ 𝔠.1)
    (hP'_dvd : ∀ 𝔭 ∈ P', 𝔭.asIdeal ∣ 𝔫.1)
    (hP'_T : ∀ 𝔭 ∈ P', 𝔭 ∉ T) :
    ∃ z : Aˣ,
      (z : A) * (∏ 𝔭 ∈ P', (charOnIdeal ψ 𝔭.asIdeal - (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat)) =
        ∏ 𝔭 ∈ P', charOnIdeal ψ 𝔭.asIdeal ∧
      ∀ (r : ℕ) (𝔪 : (Ideal (𝓞 F))⁰), ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((heckeQProd k 𝔫 ψ' P' ^ N.factorial) (coeffQExp (wkCoeff k 𝔠 T ∅ ψ .one))).coeff 𝔪 -
          (z : A) * wkCoeff k 𝔠 T P' ψ .oneP 𝔪 ∈ Ideal.span {(p : A) ^ r} := by
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨z, hz_eq, hz_lim⟩ := heckeQProd_pow_wkCoeffGen_modEq (p := p) hk 𝔠 𝔫 T ψ ψ' P'
    hP'_p hP'_𝔠 hP'_dvd hP'_T
  refine ⟨z, hz_eq, fun r 𝔪 ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hz_lim r
  exact ⟨N₀, fun N hN ↦ hN₀ N hN 𝔪⟩

/-- Commuting product `∏_{𝔭 ∈ P'} (U_𝔭 - charOnIdeal ψ 𝔭)` on `QExpansion F A`. -/
def heckeQSubPsiProd {A : Type} [CommRing A] (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    (P' : Finset (HeightOneSpectrum (𝓞 F))) : Module.End A (QExpansion F A) :=
  P'.noncommProd
    (fun 𝔭 ↦ heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) - charOnIdeal ψ 𝔭.asIdeal • LinearMap.id)
    fun 𝔭 _ 𝔮 _ _ ↦ by
      have hcomm : Commute (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭)) (heckeQ k 𝔫 ψ' (primeIdeal0 𝔮)) :=
        heckeQ_comm_end k 𝔫 ψ' 𝔭.isPrime 𝔮.isPrime
      exact (hcomm.sub_right (Commute.smul_right (Commute.one_right _) _)).sub_left
        ((Commute.smul_left (Commute.one_left _) _).sub_right
          (Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _))

omit [NumberField.IsTotallyReal F] in
private theorem heckeQSubPsiProd_insert {A : Type} [CommRing A] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ) {𝔭 : HeightOneSpectrum (𝓞 F)}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (h𝔭 : 𝔭 ∉ S) :
    heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' (insert 𝔭 S) =
      (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) - charOnIdeal ψ 𝔭.asIdeal • LinearMap.id) *
        heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' S :=
  Finset.noncommProd_insert_of_notMem S 𝔭 _ _ h𝔭

/-- Iterated action of `∏_{𝔭 ∈ P'} (U_𝔭 - ψ(𝔭))` on `W_1(ψ, 1)` yields `W_1(ψ_{P'}, 1)` (at weight
`k` for `heckeQ` since all `𝔭 ∈ P'` divide `𝔫`), and annihilates `W_k(ψ, 1_{P'})` when `P'.Nonempty`.

Proof sketch: for `W_1`, induct on `P'` using `heckeQ_sub_psi_wkCoeffGen` at weight `1` (noting
`heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) = heckeQ 1 𝔫 ψ' (primeIdeal0 𝔭)` because `𝔭 ∣ 𝔫`, and
`(N𝔭)^0 = 1`). For `W_k(.oneP)`, pick any `𝔭 ∈ P'` and factor `(U_𝔭 - ψ(𝔭))` to the right;
`heckeQ_wkCoeff_U_oneP` gives `(U_𝔭 - ψ(𝔭)) W_k(.oneP) = 0`. -/
theorem heckeQSubPsiProd_wkCoeff {A : Type} [CommRing A] (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (T P' : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    (hP'_dvd : ∀ 𝔭 ∈ P', 𝔭.asIdeal ∣ 𝔫.1)
    (hP'_T : ∀ 𝔭 ∈ P', 𝔭 ∉ T) :
    (∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' P' (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one))).coeff 𝔪 =
        wkCoeff 1 𝔠 T P' ψ .psiP 𝔪) ∧
    (P'.Nonempty → ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' P' (coeffQExp (wkCoeff k 𝔠 T P' ψ .oneP))).coeff 𝔪 = 0) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  constructor
  · have hS : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
        (∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) → (∀ 𝔭 ∈ S, 𝔭 ∉ T) →
        (heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' S (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one))).coeff =
          wkCoeffGen 1 𝔠 T S ∅ ψ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ _
        change ((1 : Module.End A (QExpansion F A)) (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one))).coeff = _
        rfl
      | @insert 𝔭 S h𝔭 ih =>
        intro hSdvd hST
        have hih := ih (fun 𝔮 h𝔮 ↦ hSdvd 𝔮 (Finset.mem_insert_of_mem h𝔮))
          (fun 𝔮 h𝔮 ↦ hST 𝔮 (Finset.mem_insert_of_mem h𝔮))
        ext 𝔪
        rw [heckeQSubPsiProd_insert k 𝔠 𝔫 ψ ψ' h𝔭, mul_apply_eq_comp, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply,
          heckeQ_eq_of_dvd k 1 𝔫 ψ' (hSdvd 𝔭 (Finset.mem_insert_self 𝔭 S))]
        have hsp := heckeQ_sub_psi_wkCoeffGen 1 𝔠 𝔫 T S ∅ ψ ψ'
          (hST 𝔭 (Finset.mem_insert_self 𝔭 S)) h𝔭 (by simp)
          (hSdvd 𝔭 (Finset.mem_insert_self 𝔭 S)) hih 𝔪
        simpa [QExpansion.coeff] using hsp
    intro 𝔪
    exact congrFun (hS P' hP'_dvd hP'_T) 𝔪
  · rintro ⟨𝔭, h𝔭P⟩ 𝔪
    have hcomm : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
        Commute (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) - charOnIdeal ψ 𝔭.asIdeal • LinearMap.id)
          (heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' S) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty =>
        change Commute _ (1 : Module.End A (QExpansion F A))
        exact Commute.one_right _
      | insert 𝔮 S h𝔮 ih =>
        have h1 : Commute (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) - charOnIdeal ψ 𝔭.asIdeal • LinearMap.id)
            (heckeQ k 𝔫 ψ' (primeIdeal0 𝔮) - charOnIdeal ψ 𝔮.asIdeal • LinearMap.id) := by
          have hc : Commute (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭)) (heckeQ k 𝔫 ψ' (primeIdeal0 𝔮)) :=
            heckeQ_comm_end k 𝔫 ψ' 𝔭.isPrime 𝔮.isPrime
          exact (hc.sub_right (Commute.smul_right (Commute.one_right _) _)).sub_left
            ((Commute.smul_left (Commute.one_left _) _).sub_right
              (Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _))
        rw [heckeQSubPsiProd_insert k 𝔠 𝔫 ψ ψ' h𝔮]
        exact h1.mul_right ih
    have hsplit : heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' P' =
        heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' (P'.erase 𝔭) *
          (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) - charOnIdeal ψ 𝔭.asIdeal • LinearMap.id) := by
      have hins : P' = insert 𝔭 (P'.erase 𝔭) := (Finset.insert_erase h𝔭P).symm
      conv_lhs => rw [hins, heckeQSubPsiProd_insert k 𝔠 𝔫 ψ ψ' (Finset.notMem_erase 𝔭 P')]
      exact (hcomm (P'.erase 𝔭)).eq
    have hkill : (heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) -
          charOnIdeal ψ 𝔭.asIdeal • (LinearMap.id : Module.End A (QExpansion F A)))
        (coeffQExp (wkCoeff k 𝔠 T P' ψ .oneP)) = 0 := by
      have h0 : charOnIdeal ψ' 𝔭.asIdeal = 0 :=
        charOnIdeal_eq_zero_of_dvd ψ' (hP'_dvd 𝔭 h𝔭P) dvd_rfl
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      ext 𝔞
      · have hup := heckeQ_wkCoeff_U_oneP k 𝔠 𝔫 T P' ψ ψ' h𝔭P (hP'_dvd 𝔭 h𝔭P)
          (hP'_T 𝔭 h𝔭P) (c := coeffQExp (wkCoeff k 𝔠 T P' ψ .oneP)) rfl 𝔞
        simpa [QExpansion.coeff, coeffQExp] using sub_eq_zero.mpr hup
      · simp [heckeQ, QExpansion.const, coeffQExp, h0]
    rw [hsplit, mul_apply_eq_comp, hkill, map_zero]
    rfl

end OrdProjWk

end Lib.BrumerStark
