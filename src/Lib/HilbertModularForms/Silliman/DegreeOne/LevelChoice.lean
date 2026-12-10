module

public import Lib.HilbertGalois.Rational.KernelCharDefs
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.Data.Nat.Squarefree

/-!
# Level Decomposition `N = pe * m` and `hpos` Criterion for `ℚ` (`g = 1`)

Provides:
1. `levelPe p N := p ^ N.factorization p` and `levelM p N := N / levelPe p N`, with
   `levelPe_mul_levelM`, `coprime_levelM`, `coprime_levelM_levelPe`, and `hpe_of_hpos`.
2. `rat_hpos_iff`: `hpos` holds iff `p ∣ N ∧ (p = 2 → 4 ∣ N)`.
3. `squarefree_levelM_of_primeToPSquarefree`: `PrimeToPSquarefreeProp ℚ p 𝔫` implies
   `Squarefree (levelM p (Ideal.absNorm 𝔫.1))`.
4. `ratRayToZModPeM`: `NarrowRayClassGroup 𝔫 ≃* (ZMod (levelPe p N * levelM p N))ˣ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open Lib.HilbertGalois.Rational Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section LevelDecomposition
/-- The `p`-primary part `p ^ v_p(N)` of a natural number `N`. -/
def levelPe (p N : ℕ) : ℕ := p ^ N.factorization p
/-- The prime-to-`p` cofactor `N / p ^ v_p(N)` of a natural number `N`. -/
def levelM (p N : ℕ) : ℕ := N / levelPe p N
theorem levelPe_mul_levelM (p N : ℕ) : levelPe p N * levelM p N = N :=
  Nat.ordProj_mul_ordCompl_eq_self N p
instance neZero_levelPe (p N : ℕ) [Fact p.Prime] : NeZero (levelPe p N) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
lemma neZero_levelM (p : ℕ) {N : ℕ} (hN : N ≠ 0) : NeZero (levelM p N) :=
  ⟨(Nat.ordCompl_pos p hN).ne'⟩

theorem coprime_levelM {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0) : Nat.Coprime (levelM p N) p :=
  (Nat.coprime_ordCompl (Fact.out : p.Prime) hN).symm

theorem coprime_levelM_levelPe {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0) :
    Nat.Coprime (levelM p N) (levelPe p N) :=
  (coprime_levelM hN).pow_right _

theorem hpe_of_hpos {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0) (h : p ∣ N ∧ (p = 2 → 4 ∣ N)) :
    p ∣ levelPe p N ∧ (p = 2 → 4 ∣ levelPe p N) := by
  have hp : p.Prime := Fact.out
  constructor
  · exact dvd_trans (pow_one p).symm.dvd
      (Nat.pow_dvd_pow p ((hp.dvd_iff_one_le_factorization hN).mp h.1))
  · rintro rfl
    exact dvd_trans (by decide : 4 ∣ 2 ^ 2)
      (Nat.pow_dvd_pow 2 ((Nat.prime_two.pow_dvd_iff_le_factorization hN (k := 2)).mp (h.2 rfl)))

end LevelDecomposition

section RationalModulus

private lemma natCast_dvd_natCast_rat_iff {a b : ℕ} : ((a : ℕ) : 𝓞 ℚ) ∣ ((b : ℕ) : 𝓞 ℚ) ↔ a ∣ b := by
  rw [← map_dvd_iff Rat.ringOfIntegersEquiv]
  simp only [map_natCast, Int.natCast_dvd_natCast]

theorem rat_exponent_eq_factorization (𝔫 : (Ideal (𝓞 ℚ))⁰) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (narrowRayModulus 𝔫).exponent v = (Ideal.absNorm 𝔫.1).factorization (Ideal.absNorm v.asIdeal) := by
  set q := Ideal.absNorm v.asIdeal
  set N := Ideal.absNorm 𝔫.1
  have hq : q.Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hN : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have hiff (k : ℕ) : k ≤ (narrowRayModulus 𝔫).exponent v ↔ k ≤ N.factorization q := by
    rw [← (narrowRayModulus 𝔫).pow_dvd_finitePart_iff_le_exponent v,
      ← hq.pow_dvd_iff_le_factorization hN]
    change v.asIdeal ^ k ∣ 𝔫.1 ↔ q ^ k ∣ N
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
      ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔫.1,
      Ideal.span_singleton_pow, ← Nat.cast_pow,
      Ideal.span_singleton_dvd_span_singleton_iff_dvd, natCast_dvd_natCast_rat_iff]
  exact Nat.le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

theorem pPartIdeal_rat_eq (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    (pPartIdeal p 𝔫).1 = Ideal.span {((levelPe p (Ideal.absNorm 𝔫.1) : ℕ) : 𝓞 ℚ)} := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨v_p, hv_p⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  let S := (narrowRayModulus 𝔫).support.filter (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (p : 𝓞 ℚ) ∈ v.asIdeal)
  have hmem_iff (v : HeightOneSpectrum (𝓞 ℚ)) : v ∈ S ↔ v ∈ (narrowRayModulus 𝔫).support ∧ v = v_p := by
    simp only [S, Finset.mem_filter, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    refine and_congr_right fun _ ↦ ⟨fun hd ↦ ?_, fun h ↦ h ▸ hv_p.symm ▸ dvd_rfl⟩
    have hq : (Ideal.absNorm v.asIdeal).Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
    exact Rat.HeightOneSpectrum.absNorm_asIdeal_injective
      (((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).trans hv_p.symm)
  have hprod : ((pPartIdeal p 𝔫).1 : Ideal (𝓞 ℚ)) =
      ∏ v ∈ S, v.asIdeal ^ (narrowRayModulus 𝔫).exponent v := by
    change ((∏ v ∈ S, primeIdeal0 v ^ (narrowRayModulus 𝔫).exponent v : (Ideal (𝓞 ℚ))⁰) :
        Ideal (𝓞 ℚ)) = _
    induction S using Finset.induction with
    | empty => simp [Ideal.one_eq_top]
    | @insert w s hw ih =>
      rw [Finset.prod_insert hw, Submonoid.coe_mul, ih, Finset.prod_insert hw, SubmonoidClass.coe_pow]
      rfl
  have habs : Ideal.absNorm (pPartIdeal p 𝔫).1 = levelPe p (Ideal.absNorm 𝔫.1) := by
    rw [hprod, map_prod]
    by_cases hv : v_p ∈ (narrowRayModulus 𝔫).support
    · have hS : S = {v_p} := Finset.ext fun v ↦ by
        rw [Finset.mem_singleton, hmem_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
      rw [hS, Finset.prod_singleton, map_pow, hv_p, rat_exponent_eq_factorization 𝔫 v_p, hv_p]; rfl
    · have hS : S = ∅ := Finset.ext fun v ↦ by
        simp only [Finset.notMem_empty, iff_false, hmem_iff]; rintro ⟨h1, rfl⟩; exact hv h1
      have hexp0 : (narrowRayModulus 𝔫).exponent v_p = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v_p).not.mp hv)
      rw [rat_exponent_eq_factorization 𝔫 v_p, hv_p] at hexp0
      rw [hS, Finset.prod_empty, levelPe, hexp0, pow_zero]
  rw [← habs, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]

theorem rat_hpos_iff (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    (∀ u : (𝓞 ℚ)ˣ, (u : 𝓞 ℚ) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 ℚ) : ℚ)) ↔
      p ∣ Ideal.absNorm 𝔫.1 ∧ (p = 2 → 4 ∣ Ideal.absNorm 𝔫.1) := by
  set N := Ideal.absNorm 𝔫.1
  have hN : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have hp : p.Prime := Fact.out
  have hdvd2 : ((levelPe p N : ℕ) : 𝓞 ℚ) ∣ (-2 : 𝓞 ℚ) ↔ levelPe p N ∣ 2 := by
    rw [← map_dvd_iff Rat.ringOfIntegersEquiv]
    simp only [map_natCast, map_neg, map_ofNat, Int.dvd_neg]
    exact Int.ofNat_dvd_left.trans (by norm_num)
  have hdvd_iff : ¬ levelPe p N ∣ 2 ↔ p ∣ N ∧ (p = 2 → 4 ∣ N) := by
    rw [levelPe]
    constructor
    · intro hnd
      have he0 : N.factorization p ≠ 0 := fun h0 ↦ hnd (by rw [h0, pow_zero]; exact one_dvd 2)
      refine ⟨(hp.dvd_iff_one_le_factorization hN).mpr (Nat.pos_of_ne_zero he0), fun hp2 ↦ ?_⟩
      subst hp2
      have hpos2 : 0 < N.factorization 2 := Nat.pos_of_ne_zero he0
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hN (k := 2)).mpr <| by
        by_contra hlt; have he1 : N.factorization 2 = 1 := by omega
        exact hnd (by rw [he1, pow_one])
    · rintro ⟨hpN, hp2⟩ ⟨k, hk⟩
      have h1 : 1 ≤ N.factorization p := (hp.dvd_iff_one_le_factorization hN).mp hpN
      have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (dvd_trans (dvd_trans (pow_one p).symm.dvd (Nat.pow_dvd_pow p h1)) ⟨k, hk⟩)
      subst hp_eq
      have h2le : 2 ≤ N.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hN (k := 2)).mp (hp2 rfl)
      have h4_dvd2 : 4 ∣ 2 := dvd_trans (Nat.pow_dvd_pow 2 h2le) ⟨k, hk⟩
      omega
  rw [← hdvd_iff, ← hdvd2]
  refine ⟨fun h hmem ↦ ?_, fun hnd u hu ↦ ?_⟩
  · have hpos := h (-1) (by
      rw [pPartIdeal_rat_eq, Ideal.mem_span_singleton]
      change ((levelPe p N : ℕ) : 𝓞 ℚ) ∣ (((-1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) - 1)
      simpa [show ((-1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) = -1 from rfl,
        show (-1 : 𝓞 ℚ) - 1 = (-2 : 𝓞 ℚ) by ring] using hmem)
    have hnorm : Algebra.norm ℚ ((((-1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) : ℚ)) = -1 := by simp
    linarith
  · rw [pPartIdeal_rat_eq, Ideal.mem_span_singleton] at hu
    rcases Rat.RingOfIntegers.isUnit_iff.mp u.isUnit with h1 | hm1
    · rw [show ((u : 𝓞 ℚ) : ℚ) = 1 by simpa using h1, map_one]; exact one_pos
    · exfalso
      have hum1 : (u : 𝓞 ℚ) = -1 := RingOfIntegers.ext (by simpa using hm1)
      rw [hum1, show (-1 : 𝓞 ℚ) - 1 = (-2 : 𝓞 ℚ) by ring] at hu
      exact hnd hu

theorem squarefree_levelM_of_primeToPSquarefree {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hsqf : ConstTerm.PrimeToPSquarefreeProp ℚ p 𝔫) :
    Squarefree (levelM p (Ideal.absNorm 𝔫.1)) := by
  set N := Ideal.absNorm 𝔫.1
  have hN : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  rw [Nat.squarefree_iff_factorization_le_one (neZero_levelM p hN).ne]
  intro q; change (ordCompl[p] N).factorization q ≤ 1; rw [Nat.factorization_ordCompl N p]
  by_cases hqp : q = p
  · subst hqp; simp
  · rw [Finsupp.erase_ne hqp]
    by_cases hq : q.Prime
    · obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hq
      have hvp : ¬ (p : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]
        exact fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq Fact.out).mp hd)
      have hexp := hsqf v hvp
      rwa [rat_exponent_eq_factorization 𝔫 v, hv] at hexp
    · simp [Nat.factorization_eq_zero_of_not_prime N hq]

/-- Canonical identification `NarrowRayClassGroup 𝔫 ≃* (ZMod (levelPe p N * levelM p N))ˣ`. -/
def ratRayToZModPeM (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    NarrowRayClassGroup 𝔫 ≃*
      (ZMod (levelPe p (Ideal.absNorm 𝔫.1) * levelM p (Ideal.absNorm 𝔫.1)))ˣ :=
  (ratNarrowRayEquivZMod 𝔫).trans
    (Units.mapEquiv (ZMod.ringEquivCongr (levelPe_mul_levelM p (Ideal.absNorm 𝔫.1)).symm).toMulEquiv)

end RationalModulus

end Lib.HilbertModularForms.Silliman.DegreeOne
