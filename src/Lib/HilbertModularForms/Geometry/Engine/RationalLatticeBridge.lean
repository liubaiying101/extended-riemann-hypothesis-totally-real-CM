module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.TypeStar

/-!
# Global Integrality Bridge: `⋂_p ℤ_{(p)} = ℤ` and Bounded Denominators

Establishes the arithmetic bridge from `ℚ`-rationality and `p`-adic integrality to global `ℤ`-
integrality of Hilbert modular `q`-expansions:
1. `rat_mem_int_of_forall_padicInt` and `qExp_int_of_forall_prime_padicInt`: a rational
   `q`-expansion integral at every prime `p` lies in `QExpansion F ℤ`.
2. `mem_formsOver_complex_of_rat_bddDenom` and `integralLatticeFull_of_rat_span_bddDenom`:
   spanning by `ℚ`-rational forms with bounded denominators implies `IntegralLatticeFull` and
   `qExpImage (CuspForms) ≤ cuspFormsOver ℂ`.
3. `diamondIntegralCuspStable_of_rat_and_padic`: reduces `GeometricHMFEngineProp.diamondIntegralCuspStable`
   directly to `ℚ`-rationality and `p`-adic stability.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section RatPadic

theorem rat_mem_int_of_forall_padicInt (q : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], (q : ℚ_[p]) ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p])) :
    ∃ n : ℤ, (n : ℚ) = q := by
  by_cases hden : q.den = 1
  · exact ⟨q.num, by conv_rhs => rw [← Rat.num_div_den q, hden, Nat.cast_one, div_one]⟩
  · let p := q.den.minFac
    have hp : p.Prime := Nat.minFac_prime hden
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := h p
    have hnorm : ‖(q : ℚ_[p])‖ ≤ 1 := by
      rw [← hz]
      exact PadicInt.norm_le_one z
    have hunit : IsUnit (q.den : ℤ_[p]) := PadicInt.isUnit_den q hnorm
    have hnorm1 : ‖(q.den : ℚ_[p])‖ = 1 := by
      simpa using PadicInt.isUnit_iff.mp hunit
    have hlt : ‖(q.den : ℚ_[p])‖ < 1 :=
      Padic.norm_natCast_lt_one_iff.mpr (Nat.minFac_dvd q.den)
    exact absurd hnorm1 hlt.ne

theorem qExp_int_of_forall_prime_padicInt {F : Type} [Field F] [NumberField F]
    (q : QExpansion F ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ c : QExpansion F ℤ_[p],
      QExpansion.map (algebraMap ℤ_[p] ℚ_[p]) c = QExpansion.map (algebraMap ℚ ℚ_[p]) q) :
    ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℚ) c = q := by
  have h1 : ∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = q.1 𝔪 := fun 𝔪 ↦ by
    refine rat_mem_int_of_forall_padicInt (q.1 𝔪) fun p _ ↦ ?_
    obtain ⟨c, hc⟩ := h p
    refine ⟨c.1 𝔪, ?_⟩
    have hm := congrFun (congrArg Prod.fst hc) 𝔪
    simpa [QExpansion.map] using hm
  have h2 : ∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = q.2 cl := fun cl ↦ by
    refine rat_mem_int_of_forall_padicInt (q.2 cl) fun p _ ↦ ?_
    obtain ⟨c, hc⟩ := h p
    refine ⟨c.2 cl, ?_⟩
    have hc' := congrFun (congrArg Prod.snd hc) cl
    simpa [QExpansion.map] using hc'
  choose f1 hf1 using h1
  choose f2 hf2 using h2
  exact ⟨(f1, f2), Prod.ext (funext hf1) (funext hf2)⟩

theorem exists_common_denom_of_finset_primes {I : Type*} (q : I → ℚ) (S : Finset ℕ)
    (haway : ∀ i (p : ℕ), p.Prime → p ∉ S → Nat.Coprime (q i).den p)
    (hat : ∀ p ∈ S, ∃ e : ℕ, ∀ i, ¬ p ^ (e + 1) ∣ (q i).den) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q i := by
  classical
  let S' := S.filter Nat.Prime
  let e : ℕ → ℕ := fun p ↦ if hp : p ∈ S then (hat p hp).choose else 0
  let d : ℕ := ∏ p ∈ S', p ^ e p
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero
  refine ⟨d, hd0, fun i ↦ ?_⟩
  have hdvd : (q i).den ∣ d := by
    rw [← Nat.factorization_le_iff_dvd (q i).den_nz hd0]
    intro p
    by_cases hp : p.Prime
    · by_cases hpS : p ∈ S
      · have hpS' : p ∈ S' := Finset.mem_filter.mpr ⟨hpS, hp⟩
        have hpe : p ^ e p ∣ d := Finset.dvd_prod_of_mem _ hpS'
        have hle_d : e p ≤ d.factorization p := by
          have := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hd0).mpr hpe p
          simpa [hp.factorization_pow] using this
        have hnot : ¬ p ^ (e p + 1) ∣ (q i).den := by
          simpa [e, hpS] using (hat p hpS).choose_spec i
        rw [hp.pow_dvd_iff_le_factorization (q i).den_nz, not_le] at hnot
        exact Nat.le_of_lt_succ (hnot.trans_le (Nat.succ_le_succ hle_d))
      · have hcop : Nat.Coprime (q i).den p := haway i p hp hpS
        have hndvd : ¬ p ∣ (q i).den := hp.coprime_iff_not_dvd.mp hcop.symm
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  have hmul : (d : ℚ) * q i = (k : ℚ) * (((q i).den : ℚ) * q i) := by
    rw [hk, Nat.cast_mul]
    ring
  rw [hmul, Rat.den_mul_eq_num]
  push_cast
  ring

end RatPadic

section HMFBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem mem_span_qExpImage_of_rat_bddDenom (P : PolarizationData F) (k : ℤ)
    (M : Submodule ℂ (AdelicFn F)) {c : QExpansion F ℂ}
    (hc : c ∈ qExpImage P k M)
    (q : QExpansion F ℚ) (hq : QExpansion.map (algebraMap ℚ ℂ) q = c)
    (d : ℤ) (hd : d ≠ 0)
    (hcoeff : ∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.1 𝔪)
    (hconst : ∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.2 cl) :
    c ∈ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
        (qExpImage P k M).toAddSubgroup : Set (QExpansion F ℤ))) := by
  choose f1 hf1 using hcoeff
  choose f2 hf2 using hconst
  let cZ : QExpansion F ℤ := (f1, f2)
  have hcZ_q : QExpansion.map (Int.castRingHom ℚ) cZ = d • q := by
    ext 𝔪
    · exact hf1 𝔪
    · exact hf2 𝔪
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hcZ_C : QExpansion.map (Int.castRingHom ℂ) cZ = (d : ℂ) • c := by
    calc QExpansion.map (Int.castRingHom ℂ) cZ
        = QExpansion.map (algebraMap ℚ ℂ) (QExpansion.map (Int.castRingHom ℚ) cZ) := by
          rw [← QExpansion.map_comp, hcomp]
      _ = QExpansion.map (algebraMap ℚ ℂ) (d • q) := by rw [hcZ_q]
      _ = d • QExpansion.map (algebraMap ℚ ℂ) q := map_zsmul _ d q
      _ = (d : ℂ) • c := by rw [hq, Int.cast_smul_eq_zsmul]
  have hcZ_mem : cZ ∈ AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
      (qExpImage P k M).toAddSubgroup := by
    change QExpansion.map (Int.castRingHom ℂ) cZ ∈ qExpImage P k M
    rw [hcZ_C]
    exact (qExpImage P k M).smul_mem (d : ℂ) hc
  have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hspan_mem : (d : ℂ) • c ∈ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
        (qExpImage P k M).toAddSubgroup : Set (QExpansion F ℤ))) := by
    rw [← hcZ_C]
    exact Submodule.subset_span ⟨cZ, hcZ_mem, rfl⟩
  simpa [smul_smul, hdC] using Submodule.smul_mem _ (d : ℂ)⁻¹ hspan_mem

theorem mem_formsOver_complex_of_rat_bddDenom (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {c : QExpansion F ℂ}
    (hc : c ∈ qExpImage P k (ModularForms k (K1 𝔫)))
    (q : QExpansion F ℚ) (hq : QExpansion.map (algebraMap ℚ ℂ) q = c)
    (d : ℤ) (hd : d ≠ 0)
    (hcoeff : ∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.1 𝔪)
    (hconst : ∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.2 cl) :
    c ∈ formsOver P k (K1 𝔫) ℂ :=
  mem_span_qExpImage_of_rat_bddDenom P k (ModularForms k (K1 𝔫)) hc q hq d hd hcoeff hconst

theorem mem_cuspFormsOver_complex_of_rat_bddDenom (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {c : QExpansion F ℂ}
    (hc : c ∈ qExpImage P k (CuspForms k (K1 𝔫)))
    (q : QExpansion F ℚ) (hq : QExpansion.map (algebraMap ℚ ℂ) q = c)
    (d : ℤ) (hd : d ≠ 0)
    (hcoeff : ∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.1 𝔪)
    (hconst : ∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.2 cl) :
    c ∈ cuspFormsOver P k (K1 𝔫) ℂ :=
  mem_span_qExpImage_of_rat_bddDenom P k (CuspForms k (K1 𝔫)) hc q hq d hd hcoeff hconst

theorem integralLatticeFull_of_rat_span_bddDenom (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Set (QExpansion F ℂ))
    (hspan : qExpImage P k (ModularForms k (K1 𝔫)) ≤ Submodule.span ℂ S)
    (hmem : ∀ c ∈ S, c ∈ qExpImage P k (ModularForms k (K1 𝔫)))
    (hbdd : ∀ c ∈ S, ∃ (q : QExpansion F ℚ) (d : ℤ), d ≠ 0 ∧
      QExpansion.map (algebraMap ℚ ℂ) q = c ∧
      (∀ 𝔪, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.1 𝔪) ∧
      (∀ cl, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.2 cl)) :
    IntegralLatticeFull P k 𝔫 := by
  refine hspan.trans (Submodule.span_le.mpr fun c hc ↦ ?_)
  obtain ⟨q, d, hd, hq, hcoeff, hconst⟩ := hbdd c hc
  exact mem_formsOver_complex_of_rat_bddDenom P k 𝔫 (hmem c hc) q hq d hd hcoeff hconst

theorem cuspFormsOver_ge_of_rat_span_bddDenom (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Set (QExpansion F ℂ))
    (hspan : qExpImage P k (CuspForms k (K1 𝔫)) ≤ Submodule.span ℂ S)
    (hmem : ∀ c ∈ S, c ∈ qExpImage P k (CuspForms k (K1 𝔫)))
    (hbdd : ∀ c ∈ S, ∃ (q : QExpansion F ℚ) (d : ℤ), d ≠ 0 ∧
      QExpansion.map (algebraMap ℚ ℂ) q = c ∧
      (∀ 𝔪, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.1 𝔪) ∧
      (∀ cl, ∃ n : ℤ, (n : ℚ) = (d : ℚ) * q.2 cl)) :
    qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  refine hspan.trans (Submodule.span_le.mpr fun c hc ↦ ?_)
  obtain ⟨q, d, hd, hq, hcoeff, hconst⟩ := hbdd c hc
  exact mem_cuspFormsOver_complex_of_rat_bddDenom P k 𝔫 (hmem c hc) q hq d hd hcoeff hconst

theorem diamondIntegralCuspStable_of_rat_and_padic (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}
    (hrat : ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f))
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ (ι : ℚ_[p] →+* ℂ) (c : QExpansion F ℤ_[p]),
      QExpansion.map (ι.comp (algebraMap ℤ_[p] ℚ_[p])) c = qExp P k (diamond 𝔫 𝔞 f)) :
    ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) := by
  obtain ⟨q, hq⟩ := hrat
  have hq_padic : ∀ (p : ℕ) [Fact p.Prime], ∃ c : QExpansion F ℤ_[p],
      QExpansion.map (algebraMap ℤ_[p] ℚ_[p]) c = QExpansion.map (algebraMap ℚ ℚ_[p]) q := by
    intro p _
    obtain ⟨ι, c, hc⟩ := hpadic p
    have hι : ι.comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ ℂ := by
      ext r
      simp
    have hinj : Function.Injective (QExpansion.map (F := F) ι) := fun a b hab ↦
      Prod.ext (funext fun 𝔪 ↦ ι.injective (congrFun (congrArg Prod.fst hab) 𝔪))
        (funext fun cl ↦ ι.injective (congrFun (congrArg Prod.snd hab) cl))
    refine ⟨c, hinj ?_⟩
    rw [← QExpansion.map_comp, hc, ← QExpansion.map_comp, hι, hq]
  obtain ⟨c', hc'⟩ := qExp_int_of_forall_prime_padicInt q hq_padic
  refine ⟨c', ?_⟩
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [← hcomp, QExpansion.map_comp, hc', hq]

end HMFBridge

end Lib.HilbertModularForms.Geometry.Engine
