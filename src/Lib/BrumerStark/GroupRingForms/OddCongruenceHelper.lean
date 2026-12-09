module

public import Lib.BrumerStark.GroupRingForms.OrdProjWk
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.GroupRingForms.OrdProjWkHelper
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Congruence Lemmas for the Odd-`ℓ` Ordinary Cusp Form

Supporting lemmas for `OddCongruence` (Dasgupta–Kakde (2023), Cors 8.19, 8.21, Thm 8.23): weight
selection, `QExpansion.CoeffModEq` stability under Hecke operators, the good-prime
eigencongruence for `W_1(ψ, 1)` modulo `Θ^#`, the unit congruence `z⁻¹ ≡ 1 (mod Θ^#)`, and scalar
detection on `x W_1(ψ, 1) - W_k(ψ, 1_{P'})`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section OddCongruenceHelper

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Chooses a weight `k > 1` with `k ≡ 1` modulo `(ℓ - 1) ℓ^m`, `M₀ (ℓ - 1) ℓ^N` and
`φ(ℓ^{m_Θ})`, and with `m_Θ ≤ k - 1`. -/
theorem pick_odd_weight (ℓ : ℕ) [Fact ℓ.Prime] {M₀ : ℕ} (hM₀ : 0 < M₀) (N m m_Θ : ℕ) :
    ∃ k : ℕ, 1 < k ∧ (ℓ - 1) * ℓ ^ m ∣ k - 1 ∧ M₀ * (ℓ - 1) * ℓ ^ N ∣ k - 1 ∧
      Nat.totient (ℓ ^ m_Θ) ∣ k - 1 ∧ m_Θ ≤ k - 1 := by
  set K := max N (max m m_Θ)
  set k := 1 + M₀ * (ℓ - 1) * ℓ ^ K
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hℓ1 : 1 ≤ ℓ - 1 := by omega
  have hbase_pos : 0 < (ℓ - 1) * ℓ ^ K := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hpos : 0 < M₀ * (ℓ - 1) * ℓ ^ K := by rw [mul_assoc]; exact Nat.mul_pos hM₀ hbase_pos
  have hk_sub : k - 1 = M₀ * (ℓ - 1) * ℓ ^ K := Nat.add_sub_cancel_left 1 _
  have h2K : m_Θ < 2 ^ K := lt_of_le_of_lt (le_trans (le_max_right m m_Θ) (le_max_right N _))
    Nat.lt_two_pow_self
  have hpow2 : 2 ^ K ≤ ℓ ^ K := Nat.pow_le_pow_left hℓ2 K
  have hle_mul : (ℓ - 1) * ℓ ^ K ≤ M₀ * (ℓ - 1) * ℓ ^ K := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hM₀
  have hdvd_M₀ : (ℓ - 1) * ℓ ^ K ∣ M₀ * (ℓ - 1) * ℓ ^ K := by
    rw [mul_assoc]; exact dvd_mul_left _ _
  refine ⟨k, by omega, ?_, ?_, ?_, by nlinarith⟩
  · rw [hk_sub]
    exact (mul_dvd_mul_left _ (Nat.pow_dvd_pow ℓ (le_trans (le_max_left m m_Θ) (le_max_right N _)))).trans hdvd_M₀
  · rw [hk_sub]; exact mul_dvd_mul_left (M₀ * (ℓ - 1)) (Nat.pow_dvd_pow ℓ (le_max_left N _))
  · rw [hk_sub]
    exact ((totient_prime_pow_dvd_mul Fact.out m_Θ).trans
      (mul_dvd_mul_left _ (Nat.pow_dvd_pow ℓ (le_trans (le_max_right m m_Θ) (le_max_right N _))))).trans hdvd_M₀

/-- For `v ∤ ℓ`, `φ(ℓ^{m_Θ}) ∣ k - 1` and `ℓ^{m_Θ} ∈ (Θ^#)`: `(N v)^{k-1} ≡ 1 (mod Θ^#)`. -/
theorem pow_sub_one_mem_span_theta (S : OddHMFSetup ℓ F H) {m_Θ k : ℕ}
    (hm_Θ : (ℓ : S.R) ^ m_Θ ∈ Ideal.span {S.Θ}) (hk_tot : Nat.totient (ℓ ^ m_Θ) ∣ k - 1)
    {v : HeightOneSpectrum (𝓞 F)} (hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal) :
    (Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) - 1 ∈ Ideal.span {S.Θ} := by
  have hmod : Ideal.absNorm v.asIdeal ^ (k - 1) ≡ 1 [MOD ℓ ^ m_Θ] := by
    obtain ⟨q, hq⟩ := hk_tot
    rw [hq, pow_mul]
    simpa [one_pow] using
      (Nat.ModEq.pow_totient ((coprime_absNorm_of_notMem_prime hvℓ).pow_right m_Θ)).pow q
  obtain ⟨q, hq⟩ : (ℓ ^ m_Θ : ℤ) ∣ (Ideal.absNorm v.asIdeal : ℤ) ^ (k - 1) - 1 := by
    simpa [Int.natCast_pow] using (Nat.modEq_iff_dvd.mp hmod.symm)
  have hcast : (Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) - 1 = (q : S.R) * (ℓ : S.R) ^ m_Θ := by
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, Int.cast_mul, mul_comm] using
      congrArg (Int.cast : ℤ → S.R) hq
  exact hcast ▸ Ideal.mul_mem_left _ _ hm_Θ

omit [NumberField.IsTotallyReal F] in
/-- Scalar multiplication preserves `QExpansion.CoeffModEq J`. -/
theorem coeffModEq_smul {A : Type} [CommRing A] {J : Ideal A} (a : A)
    {c₁ c₂ : QExpansion F A} (h : QExpansion.CoeffModEq J c₁ c₂) :
    QExpansion.CoeffModEq J (a • c₁) (a • c₂) := fun 𝔪 ↦ by
  simpa [QExpansion.coeff, ← mul_sub] using J.mul_mem_left a (h 𝔪)

omit [NumberField.IsTotallyReal F] in
/-- `heckeQ k 𝔫 ψ 𝔮` preserves `QExpansion.CoeffModEq J`. -/
theorem coeffModEq_heckeQ {A : Type} [CommRing A] {J : Ideal A} (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔮 : (Ideal (𝓞 F))⁰)
    {c₁ c₂ : QExpansion F A} (h : QExpansion.CoeffModEq J c₁ c₂) :
    QExpansion.CoeffModEq J (heckeQ k 𝔫 ψ 𝔮 c₁) (heckeQ k 𝔫 ψ 𝔮 c₂) := by
  classical
  intro 𝔪
  have h1 := h (𝔪 * 𝔮); have h2 := h (idealDiv 𝔪 𝔮)
  change (heckeQ k 𝔫 ψ 𝔮 c₁).coeff 𝔪 - (heckeQ k 𝔫 ψ 𝔮 c₂).coeff 𝔪 ∈ J
  simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hdvd : 𝔮.1 ∣ 𝔪.1
  · simp only [QExpansion.coeff, hdvd, ↓reduceIte] at h1 h2 ⊢
    rw [show (c₁.1 (𝔪 * 𝔮) + charOnIdeal ψ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat *
        c₁.1 (idealDiv 𝔪 𝔮)) - (c₂.1 (𝔪 * 𝔮) + charOnIdeal ψ 𝔮.1 *
        (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat * c₂.1 (idealDiv 𝔪 𝔮)) =
        (c₁.1 (𝔪 * 𝔮) - c₂.1 (𝔪 * 𝔮)) + charOnIdeal ψ 𝔮.1 *
        (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat * (c₁.1 (idealDiv 𝔪 𝔮) - c₂.1 (idealDiv 𝔪 𝔮)) by ring]
    exact J.add_mem h1 (J.mul_mem_left _ h2)
  · simpa [QExpansion.coeff, hdvd] using h1

omit [NumberField.IsTotallyReal F] in
/-- `heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' P'` preserves `QExpansion.CoeffModEq J`. -/
theorem coeffModEq_heckeQSubPsiProd {A : Type} [CommRing A] {J : Ideal A}
    (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ) (P' : Finset (HeightOneSpectrum (𝓞 F)))
    {c₁ c₂ : QExpansion F A} (h : QExpansion.CoeffModEq J c₁ c₂) :
    QExpansion.CoeffModEq J (heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' P' c₁)
      (heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' P' c₂) := by
  refine Finset.noncommProd_induction _ _ _
    (fun T : Module.End A (QExpansion F A) ↦
      ∀ {c₁ c₂ : QExpansion F A}, QExpansion.CoeffModEq J c₁ c₂ → QExpansion.CoeffModEq J (T c₁) (T c₂))
    (fun _ _ ha hb {_ _} hxy ↦ ha (hb hxy)) (fun {_ _} hxy ↦ hxy) (fun 𝔭 _ {_ _} hxy ↦ fun 𝔪 ↦ ?_) h
  have h1 := coeffModEq_heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) hxy 𝔪
  have h2 := coeffModEq_smul (charOnIdeal ψ 𝔭.asIdeal) hxy 𝔪
  convert J.sub_mem h1 h2 using 1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, QExpansion.coeff,
    Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Termwise congruent finite products are congruent modulo an ideal. -/
theorem prod_sub_prod_mem_ideal {A ι : Type} [CommRing A] (I : Ideal A) (s : Finset ι)
    (f g : ι → A) (h : ∀ x ∈ s, f x - g x ∈ I) : (∏ x ∈ s, f x) - (∏ x ∈ s, g x) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * ((∏ x ∈ s, f x) - ∏ x ∈ s, g x) by ring]
    exact I.add_mem (I.mul_mem_right _ (h a (Finset.mem_insert_self a s)))
      (I.mul_mem_left _ (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

/-- Good-prime Eisenstein eigencongruence for `W_1(ψ, 1)` at weight `k` (DK eq. (108)): for
`v ∉ T ∪ P'` with `v ∤ ℓ`, `T_v W_1 ≡ ((N v)^{k-1} + ⟨v⟩) W_1 (mod Θ^#)` at level
`wkLevel S.𝔠 S.D.T P' .oneP`. -/
theorem heckeQ_good_W1_modEq (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (P' : Finset (HeightOneSpectrum (𝓞 F)))
    {m_Θ k : ℕ} (hk : 1 ≤ k) (hm_Θ : (ℓ : S.R) ^ m_Θ ∈ Ideal.span {S.Θ})
    (hk_tot : Nat.totient (ℓ ^ m_Θ) ∣ k - 1)
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ S.D.T) (hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (hvP' : v ∉ P') :
    let W₁ : QExpansion F S.R := coeffQExp (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one)
    QExpansion.CoeffModEq (Ideal.span {S.Θ})
      (heckeQ k (wkLevel S.𝔠 S.D.T P' .oneP) (wkChar S.𝔠 S.D.T P' .oneP S.ψ) (primeIdeal0 v) W₁)
      (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • W₁) := by
  classical
  intro W₁ 𝔪
  have hvc : ¬ v.asIdeal ∣ S.𝔠.1 := mt (h𝔠 v).mp fun hvS ↦ (S.hSram v).mp hvS (S.D.hram v hvℓ)
  have hψ_full : charOnIdeal (wkChar S.𝔠 S.D.T P' .oneP S.ψ) v.asIdeal = diamondChar F H S.R v :=
    charOnIdeal_wkChar_eq_diamondChar S.hadm S.R S.D.T P' .oneP hvc hvT hvP'
  have hψ_base : charOnIdeal S.ψ v.asIdeal = diamondChar F H S.R v :=
    charOnIdeal_canonicalHMFChar S.hadm S.R hvc
  have hdiffN : (Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) - 1 ∈ Ideal.span {S.Θ} :=
    pow_sub_one_mem_span_theta S hm_Θ hk_tot hvℓ
  have hW1 : (heckeQ 1 (wkLevel S.𝔠 S.D.T P' .oneP) (wkChar S.𝔠 S.D.T P' .oneP S.ψ) (primeIdeal0 v) W₁).coeff 𝔪 =
      (diamondChar F H S.R v + 1) * W₁.coeff 𝔪 := by
    simpa [hψ_base, primeIdeal0_val] using
      heckeQ_wkCoeff_good (v := .one) 1 S.𝔠 (wkLevel S.𝔠 S.D.T P' .oneP) S.D.T ∅ S.ψ (wkChar S.𝔠 S.D.T P' .oneP S.ψ)
        (by decide) v.isPrime (fun w hw h ↦ hvT (HeightOneSpectrum.ext (h.trans (primeIdeal0_val v)) ▸ hw))
        (by simp) (by simpa [primeIdeal0_val] using hψ_full.trans hψ_base.symm) (c := W₁) rfl 𝔪
  have hk_nat : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have hstep1 : (heckeQ k (wkLevel S.𝔠 S.D.T P' .oneP) (wkChar S.𝔠 S.D.T P' .oneP S.ψ) (primeIdeal0 v) W₁).coeff 𝔪 -
      (heckeQ 1 (wkLevel S.𝔠 S.D.T P' .oneP) (wkChar S.𝔠 S.D.T P' .oneP S.ψ) (primeIdeal0 v) W₁).coeff 𝔪 ∈ Ideal.span {S.Θ} := by
    change (heckeQ k _ _ _ _).1 𝔪 - (heckeQ 1 _ _ _ _).1 𝔪 ∈ _
    simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, hk_nat]
    split_ifs with hdvd
    · simp only [primeIdeal0_val, QExpansion.coeff]
      rw [show (W₁.1 (𝔪 * primeIdeal0 v) + charOnIdeal (wkChar S.𝔠 S.D.T P' .oneP S.ψ) v.asIdeal *
            (Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) * W₁.1 (idealDiv 𝔪 (primeIdeal0 v))) -
            (W₁.1 (𝔪 * primeIdeal0 v) + charOnIdeal (wkChar S.𝔠 S.D.T P' .oneP S.ψ) v.asIdeal *
            (Ideal.absNorm v.asIdeal : S.R) ^ ((1 : ℤ) - 1).toNat *
            W₁.1 (idealDiv 𝔪 (primeIdeal0 v))) =
            (charOnIdeal (wkChar S.𝔠 S.D.T P' .oneP S.ψ) v.asIdeal * W₁.1 (idealDiv 𝔪 (primeIdeal0 v))) *
            ((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) - 1) by simp; ring]
      exact Ideal.mul_mem_left _ _ hdiffN
    · simp
  have hstep2 : (heckeQ 1 (wkLevel S.𝔠 S.D.T P' .oneP) (wkChar S.𝔠 S.D.T P' .oneP S.ψ) (primeIdeal0 v) W₁).coeff 𝔪 -
      (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • W₁).coeff 𝔪 ∈
      Ideal.span {S.Θ} := by
    rw [show (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • W₁).coeff 𝔪 =
        ((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) * W₁.coeff 𝔪 from rfl,
      hW1, show (diamondChar F H S.R v + 1) * W₁.coeff 𝔪 -
        ((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) * W₁.coeff 𝔪 =
        (-W₁.coeff 𝔪) * ((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) - 1) by ring]
    exact Ideal.mul_mem_left _ _ hdiffN
  simpa using (Ideal.span {S.Θ}).add_mem hstep1 hstep2

/-- If `z · ∏_{𝔭 ∈ P'} (ψ(𝔭) - (N𝔭)^{k-1}) = ∏_{𝔭 ∈ P'} ψ(𝔭)` for primes `𝔭 ∈ P'` above `ℓ`
prime to `𝔠`, and `ℓ^{m_Θ} ∈ (Θ^#)` with `m_Θ ≤ k - 1`, then `z⁻¹ ≡ 1 (mod Θ^#)`. -/
theorem units_inv_sub_one_mem_span_theta (S : OddHMFSetup ℓ F H)
    (P' : Finset (HeightOneSpectrum (𝓞 F))) (hP'ℓ : ∀ 𝔭 ∈ P', (ℓ : 𝓞 F) ∈ 𝔭.asIdeal)
    (hP'𝔠 : ∀ 𝔭 ∈ P', ¬ 𝔭.asIdeal ∣ S.𝔠.1) {m_Θ k : ℕ}
    (hm_Θ : (ℓ : S.R) ^ m_Θ ∈ Ideal.span {S.Θ}) (hm_le_k : m_Θ ≤ k - 1) {z : S.Rˣ}
    (hz_eq : (z : S.R) * (∏ 𝔭 ∈ P', (charOnIdeal S.ψ 𝔭.asIdeal -
        (Ideal.absNorm 𝔭.asIdeal : S.R) ^ ((k : ℤ) - 1).toNat)) =
      ∏ 𝔭 ∈ P', charOnIdeal S.ψ 𝔭.asIdeal) :
    (↑(z⁻¹) : S.R) - 1 ∈ Ideal.span {S.Θ} := by
  classical
  have hk_nat : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have hprod_sub : (∏ 𝔭 ∈ P', (charOnIdeal S.ψ 𝔭.asIdeal -
        (Ideal.absNorm 𝔭.asIdeal : S.R) ^ ((k : ℤ) - 1).toNat)) -
      ∏ 𝔭 ∈ P', charOnIdeal S.ψ 𝔭.asIdeal ∈ Ideal.span {S.Θ} := by
    refine prod_sub_prod_mem_ideal (Ideal.span {S.Θ}) _ _ _ fun 𝔭 h𝔭 ↦ ?_
    have hdvd_nat : ℓ ^ m_Θ ∣ Ideal.absNorm 𝔭.asIdeal ^ (k - 1) :=
      (pow_dvd_pow ℓ hm_le_k).trans
        (pow_dvd_pow_of_dvd (dvd_absNorm_of_mem_prime (hP'ℓ 𝔭 h𝔭)) (k - 1))
    have hdvd_pow : (ℓ : S.R) ^ m_Θ ∣ (Ideal.absNorm 𝔭.asIdeal : S.R) ^ ((k : ℤ) - 1).toNat := by
      rw [hk_nat]; simpa only [Nat.cast_pow] using Nat.cast_dvd_cast (α := S.R) hdvd_nat
    obtain ⟨c, hc⟩ := hdvd_pow
    rw [show charOnIdeal S.ψ 𝔭.asIdeal - (Ideal.absNorm 𝔭.asIdeal : S.R) ^ ((k : ℤ) - 1).toNat -
        charOnIdeal S.ψ 𝔭.asIdeal = -((Ideal.absNorm 𝔭.asIdeal : S.R) ^ ((k : ℤ) - 1).toNat) by
      ring, Ideal.neg_mem_iff, hc, mul_comm]
    exact Ideal.mul_mem_left _ _ hm_Θ
  have hz_mul : (↑(z⁻¹) : S.R) * (∏ 𝔭 ∈ P', charOnIdeal S.ψ 𝔭.asIdeal) =
      ∏ 𝔭 ∈ P', (charOnIdeal S.ψ 𝔭.asIdeal -
        (Ideal.absNorm 𝔭.asIdeal : S.R) ^ ((k : ℤ) - 1).toNat) := by
    rw [← hz_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hu : IsUnit (∏ 𝔭 ∈ P', charOnIdeal S.ψ 𝔭.asIdeal) :=
    Finset.prod_induction _ (fun a : S.R ↦ IsUnit a) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun 𝔭 h𝔭 ↦ isUnit_charOnIdeal S.ψ (hP'𝔠 𝔭 h𝔭)
  obtain ⟨u, hu_eq⟩ := hu
  have h0 : ((↑(z⁻¹) : S.R) - 1) * (u : S.R) ∈ Ideal.span {S.Θ} := by
    rw [sub_mul, one_mul, hu_eq, hz_mul]; exact hprod_sub
  have h1 := (Ideal.span {S.Θ}).mul_mem_right (↑(u⁻¹) : S.R) h0
  rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h1

/-- Scalar detection (DK Thm 8.23, first bullet) on `x W_1(ψ, 1) - W_k(ψ, 1_{P'})`: for a prime
`𝔭 ∈ P'` with `𝔭 ∉ T`, `𝔭 ∤ 𝔠`, comparing the coefficients at `1` and `𝔭` shows that
`α • (x W_1 - W_k) ≡ 0 (mod x Θ^#)` forces `α ∈ (x Θ^#)`. -/
theorem mem_span_of_smul_wkCoeff_modEq_zero (S : OddHMFSetup ℓ F H)
    (P' : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭P' : 𝔭 ∈ P') (h𝔭T : 𝔭 ∉ S.D.T) (h𝔭c : ¬ 𝔭.asIdeal ∣ S.𝔠.1)
    (h𝔭dvd : 𝔭.asIdeal ∣ (wkLevel S.𝔠 S.D.T P' .oneP).1) {x α : S.R}
    (hα : QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
      (α • (x • (coeffQExp (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one) : QExpansion F S.R) -
        coeffQExp (wkCoeff k S.𝔠 S.D.T P' S.ψ .oneP))) 0) :
    α ∈ Ideal.span {x * S.Θ} := by
  classical
  let W₁ : QExpansion F S.R := coeffQExp (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one)
  let WkP : QExpansion F S.R := coeffQExp (wkCoeff k S.𝔠 S.D.T P' S.ψ .oneP)
  have hαW : QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) (α • (x • W₁ - WkP)) 0 := hα
  have hnot1 : ¬ 𝔭.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun h ↦
    𝔭.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using h)))
  have hW1_p : W₁.coeff (primeIdeal0 𝔭) = charOnIdeal S.ψ 𝔭.asIdeal + 1 := by
    have h1 : (heckeQ 1 (wkLevel S.𝔠 S.D.T ∅ .one) (wkChar S.𝔠 S.D.T ∅ .one S.ψ)
        (primeIdeal0 𝔭) W₁).coeff 1 = W₁.coeff (primeIdeal0 𝔭) := by
      change W₁.coeff (1 * primeIdeal0 𝔭) + (if (primeIdeal0 𝔭).1 ∣ (1 : (Ideal (𝓞 F))⁰).1 then _ else 0) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [primeIdeal0_val] using h) hnot1, one_mul, add_zero]
    have hψ_wk : charOnIdeal (wkChar S.𝔠 S.D.T ∅ .one S.ψ) 𝔭.asIdeal = charOnIdeal S.ψ 𝔭.asIdeal := by
      rw [charOnIdeal_wkChar_eq_diamondChar S.hadm S.R S.D.T ∅ .one h𝔭c h𝔭T (Finset.notMem_empty _),
        charOnIdeal_canonicalHMFChar S.hadm S.R h𝔭c]
    have hg := heckeQ_wkCoeff_good (v := .one) 1 S.𝔠 (wkLevel S.𝔠 S.D.T ∅ .one) S.D.T ∅ S.ψ
      (wkChar S.𝔠 S.D.T ∅ .one S.ψ) (by decide) 𝔭.isPrime
      (fun w hw h ↦ h𝔭T (HeightOneSpectrum.ext (h.trans (primeIdeal0_val 𝔭)) ▸ hw))
      (by simp) (by simpa [primeIdeal0_val] using hψ_wk) (c := W₁) rfl 1
    dsimp only [W₁, coeffQExp, QExpansion.coeff] at hg
    rw [wkCoeff_one, mul_one] at hg
    exact h1.symm.trans hg
  have hWkP_p : WkP.coeff (primeIdeal0 𝔭) = charOnIdeal S.ψ 𝔭.asIdeal := by
    have h1 : (heckeQ (k : ℤ) (wkLevel S.𝔠 S.D.T P' .oneP) (wkChar S.𝔠 S.D.T P' .oneP S.ψ) (primeIdeal0 𝔭) WkP).coeff 1 =
        WkP.coeff (primeIdeal0 𝔭) := by
      change WkP.coeff (1 * primeIdeal0 𝔭) + (if (primeIdeal0 𝔭).1 ∣ (1 : (Ideal (𝓞 F))⁰).1 then _ else 0) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [primeIdeal0_val] using h) hnot1, one_mul, add_zero]
    have hg := heckeQ_wkCoeff_U_oneP (k : ℤ) S.𝔠 (wkLevel S.𝔠 S.D.T P' .oneP) S.D.T P' S.ψ (wkChar S.𝔠 S.D.T P' .oneP S.ψ)
      h𝔭P' h𝔭dvd h𝔭T (c := WkP) rfl 1
    dsimp only [WkP, coeffQExp, QExpansion.coeff] at hg
    rw [wkCoeff_one, mul_one] at hg
    exact h1.symm.trans hg
  have h_at1 : α * (x - 1) ∈ Ideal.span {x * S.Θ} := by
    simpa [W₁, WkP, QExpansion.coeff, coeffQExp, wkCoeff_one] using hαW 1
  have h_atp : α * (x * (charOnIdeal S.ψ 𝔭.asIdeal + 1) - charOnIdeal S.ψ 𝔭.asIdeal) ∈
      Ideal.span {x * S.Θ} := by
    have h := hαW (primeIdeal0 𝔭)
    change α * (x * W₁.coeff (primeIdeal0 𝔭) - WkP.coeff (primeIdeal0 𝔭)) - 0 ∈ Ideal.span {x * S.Θ} at h
    rwa [hW1_p, hWkP_p, sub_zero] at h
  rw [show α = α * (x * (charOnIdeal S.ψ 𝔭.asIdeal + 1) - charOnIdeal S.ψ 𝔭.asIdeal) -
      (charOnIdeal S.ψ 𝔭.asIdeal + 1) * (α * (x - 1)) by ring]
  exact (Ideal.span {x * S.Θ}).sub_mem h_atp ((Ideal.span {x * S.Θ}).mul_mem_left _ h_at1)

end OddCongruenceHelper

end Lib.BrumerStark
