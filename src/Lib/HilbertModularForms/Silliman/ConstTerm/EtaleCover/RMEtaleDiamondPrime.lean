module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Generalized Prime-to-`M` Ideal Representatives in Narrow Ray Class Groups (`RMEtaleDiamondPrime`)

Generalizes `PrimeToPDiamond.exists_primeToP_ideal_in_rayClass` to arbitrary positive integers
`M : ℕ` (`M ≠ 0`), producing both:
1. `exists_primeTo_ideal_in_rayClass`: fractional ideal representatives
   `𝔟 : idealsPrimeTo (narrowRayModulus (levelMulNat hM 𝔫))`, and
2. `exists_primeTo_integralIdeal_in_rayClass`: nonzero **integral** ideal representatives
   `𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat hM 𝔫))` with
   `(Ideal.absNorm 𝔞.1).Coprime M` representing every class in `NarrowRayClassGroup 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section PrimeToMRepresentatives

variable {F : Type} [Field F] [NumberField F]

/-- Auxiliary modulus `𝔫 * (M)` capturing coprimality to both `𝔫` and all primes dividing `M`. -/
abbrev levelMulNat {M : ℕ} (hM : M ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ :=
  𝔫 * natIdeal F hM

/-- Modulus divisibility `narrowRayModulus 𝔫 ∣ narrowRayModulus (levelMulNat hM 𝔫)`. -/
theorem narrowRayModulus_dvd_levelMulNat {M : ℕ} (hM : M ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰) :
    narrowRayModulus 𝔫 ∣ narrowRayModulus (levelMulNat (F := F) hM 𝔫) := by
  rw [Modulus.dvd_iff, narrowRayModulus_finitePart, narrowRayModulus_finitePart]
  exact ⟨dvd_mul_right 𝔫.1 _, Finset.Subset.refl _⟩

/-- Every narrow ray class modulo `𝔫` is represented by a fractional ideal prime to both `𝔫` and
all primes dividing `M` (generalizing `PrimeToPDiamond.exists_primeToP_ideal_in_rayClass`). -/
theorem exists_primeTo_ideal_in_rayClass {M : ℕ} (hM : M ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) :
    ∃ 𝔟 : idealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫)),
      rayClassMk (narrowRayModulus 𝔫)
        (idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulNat hM 𝔫)) 𝔟) =
        d := by
  obtain ⟨d', hd'⟩ := classMap_surjective (narrowRayModulus_dvd_levelMulNat (F := F) hM 𝔫) d
  obtain ⟨𝔟, rfl⟩ := rayClassMk_surjective (narrowRayModulus (levelMulNat (F := F) hM 𝔫)) d'
  refine ⟨𝔟, ?_⟩
  rw [← hd', classMap_rayClassMk]

private lemma prime_mem_asIdeal_of_dvd_absNorm (v : HeightOneSpectrum (𝓞 F))
    {q : ℕ} (hq : q.Prime) (hqN : q ∣ Ideal.absNorm v.asIdeal) :
    (q : 𝓞 F) ∈ v.asIdeal := by
  have hne : v.asIdeal ≠ ⊥ := v.ne_bot
  have hpos : 0 < Ideal.absNorm v.asIdeal :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero hne⟩
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact hpos.ne')
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let pc := ringChar (𝓞 F ⧸ v.asIdeal)
  obtain ⟨n, hpc, hcard⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) pc
  rw [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard] at hcard
  have hqpc : q ∣ pc := hq.dvd_of_dvd_pow (hcard ▸ hqN)
  have hq_eq : q = pc := ((hpc.dvd_iff_eq hq.ne_one).mp hqpc).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hq_eq]
  exact CharP.cast_eq_zero (𝓞 F ⧸ v.asIdeal) pc

private lemma nat_prime_dvd_multiset_prod {q : ℕ} (hq : q.Prime) (s : Multiset ℕ)
    (h : q ∣ s.prod) : ∃ m ∈ s, q ∣ m := by
  induction s using Multiset.induction with
  | empty => simp only [Multiset.prod_zero] at h; exact absurd h hq.not_dvd_one
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨m, hm, hqm⟩ := ih hs
      exact ⟨m, Multiset.mem_cons_of_mem hm, hqm⟩

private lemma coprime_absNorm_of_mem_integralIdealsPrimeTo {M : ℕ} (hM : M ≠ 0)
    (𝔫 : (Ideal (𝓞 F))⁰) (J : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫))) :
    (Ideal.absNorm J.1).Coprime M := by
  obtain ⟨hJ_ne, hJ_ndvd⟩ := mem_integralIdealsAway_iff.mp J.2
  refine Nat.coprime_of_dvd' fun q hq hqJ hqM ↦ ?_
  have hfac_prod : (UniqueFactorizationMonoid.factors J.1).prod = J.1 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hJ_ne
    simpa [Units.eq_one u] using hu
  have hnorm_prod : Ideal.absNorm J.1 =
      ((UniqueFactorizationMonoid.factors J.1).map Ideal.absNorm).prod := by
    conv_lhs => rw [← hfac_prod]
    exact map_multiset_prod Ideal.absNorm (UniqueFactorizationMonoid.factors J.1)
  rw [hnorm_prod] at hqJ
  obtain ⟨m, hm_mem, hqm⟩ := nat_prime_dvd_multiset_prod hq _ hqJ
  obtain ⟨p, hp_mem, rfl⟩ := Multiset.mem_map.mp hm_mem
  have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
  have hp_prime : p.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
  have hp_ne_bot : p ≠ ⊥ := hp_irr.ne_zero
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp_prime, hp_ne_bot⟩
  have hp_dvd_J : v.asIdeal ∣ J.1 := by
    rw [← hfac_prod]
    exact Multiset.dvd_prod hp_mem
  have hv_mem : v ∈ (narrowRayModulus (levelMulNat (F := F) hM 𝔫)).support := by
    rw [Modulus.mem_support_iff, narrowRayModulus_finitePart]
    have hq_mem : (q : 𝓞 F) ∈ v.asIdeal := prime_mem_asIdeal_of_dvd_absNorm v hq hqm
    have hM_mem : (M : 𝓞 F) ∈ v.asIdeal := by
      obtain ⟨c, rfl⟩ := hqM
      rw [Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ hq_mem
    have hdvdM : v.asIdeal ∣ (natIdeal F hM).1 :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hM_mem)
    exact dvd_mul_of_dvd_right hdvdM _
  exact absurd hp_dvd_J (hJ_ndvd v hv_mem)

/-- Every narrow ray class modulo `𝔫` is represented by a nonzero **integral** ideal
`𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat hM 𝔫))` whose absolute norm is coprime
to `M` (`(Ideal.absNorm 𝔞.1).Coprime M`). -/
theorem exists_primeTo_integralIdeal_in_rayClass {M : ℕ} (hM : M ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) :
    ∃ 𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫)),
      𝔞.1 ≠ ⊥ ∧
      (Ideal.absNorm 𝔞.1).Coprime M ∧
      idealClass (narrowRayModulus 𝔫)
        (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫) 𝔞) = d := by
  obtain ⟨d', hd'⟩ := classMap_surjective (narrowRayModulus_dvd_levelMulNat (F := F) hM 𝔫) d
  obtain ⟨𝔞, rfl⟩ := idealClass_surjective (narrowRayModulus (levelMulNat (F := F) hM 𝔫)) d'
  refine ⟨𝔞, (mem_integralIdealsAway_iff.mp 𝔞.2).1,
    coprime_absNorm_of_mem_integralIdealsPrimeTo hM 𝔫 𝔞, ?_⟩
  rw [← hd', classMap_idealClass]

end PrimeToMRepresentatives

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
