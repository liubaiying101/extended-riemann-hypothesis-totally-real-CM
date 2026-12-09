module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.RingTheory.LocalRing.Quotient
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.ResidueField

/-!
# Completions of Noetherian Local Domains and `ℤ_[p]` Embeddings

Completes the ring-theoretic preparation for constructing generic arcs on arithmetic schemes:
- Quotients of complete Noetherian local rings by prime ideals remain complete (and retain finite
  residue fields).
- Every Noetherian local domain embeds locally into a complete Noetherian local domain of
  cardinality at most the continuum `𝔠`.
- A complete local ring with `p` in its maximal ideal receives a canonical ring homomorphism from
  `ℤ_[p]`, injective when `D` is a domain of characteristic not `p`.
- `ℤ_[p]` is uncountable, whereas completions and fraction fields of Noetherian local rings with
  finite residue field have cardinality at most `𝔠`.
-/

@[expose] public section

open IsLocalRing

namespace Lib.RingTheory.GenericArc

section QuotientAndDomain

/-- A prime quotient of a complete Noetherian local ring is complete at its maximal ideal. -/
theorem isAdicComplete_quotient {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (P : Ideal R) [hP : P.IsPrime] :
    have : IsLocalRing (R ⧸ P) := TauCeti.isLocalRing_quotient hP.ne_top
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  have : IsLocalRing (R ⧸ P) := TauCeti.isLocalRing_quotient hP.ne_top
  have : Module.Finite R (R ⧸ P) := Module.Finite.quotient R (P : Submodule R R)
  exact IsAdicComplete.of_finite_of_isLocalRing R (R ⧸ P)

/-- A prime quotient of a local ring with finite residue field has finite residue field. -/
theorem finite_residueField_quotient {R : Type*} [CommRing R] [IsLocalRing R]
    (P : Ideal R) [hP : P.IsPrime] [Finite (ResidueField R)] :
    have : IsLocalRing (R ⧸ P) := TauCeti.isLocalRing_quotient hP.ne_top
    Finite (ResidueField (R ⧸ P)) := by
  have : IsLocalRing (R ⧸ P) := TauCeti.isLocalRing_quotient hP.ne_top
  have : IsLocalHom (Ideal.Quotient.mk P) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  refine Finite.of_surjective (ResidueField.map (Ideal.Quotient.mk P)) fun y ↦ ?_
  obtain ⟨q, rfl⟩ := residue_surjective y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨residue R r, ResidueField.map_residue _ r⟩

/-- The maximal-ideal completion of a Noetherian local domain has a prime ideal contracting to `⊥`. -/
theorem exists_prime_comap_eq_bot_adicCompletion (A : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] :
    ∃ P : Ideal (AdicCompletion (maximalIdeal A) A),
      P.IsPrime ∧ P.comap (algebraMap A _) = ⊥ := by
  have : Module.FaithfullyFlat A (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.faithfullyFlat_of_isLocalRing A
  obtain ⟨P, hP, hP_over⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat
      (B := AdicCompletion (maximalIdeal A) A) (⊥ : Ideal A)
  exact ⟨P, hP, hP_over.over.symm⟩

end QuotientAndDomain

section Cardinality

open scoped Cardinal

/-- The maximal-ideal completion of a Noetherian local ring with finite residue field has
cardinality at most the continuum `𝔠`. -/
theorem cardinal_adicCompletion_le_continuum (A : Type) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [Finite (ResidueField A)] :
    Cardinal.mk (AdicCompletion (maximalIdeal A) A) ≤ Cardinal.continuum := by
  let m := maximalIdeal A
  have hinj : Function.Injective
      (fun (x : AdicCompletion m A) (n : ℕ) ↦ AdicCompletion.evalₐ m n x) :=
    fun _ _ h ↦ AdicCompletion.ext_evalₐ (congrFun h)
  calc
    #(AdicCompletion m A)
      ≤ #(∀ n : ℕ, A ⧸ m ^ n) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.prod (fun n : ℕ ↦ #(A ⧸ m ^ n)) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : ℕ ↦ (ℵ₀ : Cardinal.{0})) :=
      Cardinal.prod_le_prod _ _ fun n ↦ (Cardinal.lt_aleph0_of_finite (A ⧸ m ^ n)).le
    _ = ℵ₀ ^ (#ℕ) := by simp [Cardinal.prod_const]
    _ = ℵ₀ ^ ℵ₀ := by simp
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0

/-- The fraction field of a domain of cardinality at most `𝔠` has cardinality at most `𝔠`. -/
theorem cardinal_fractionRing_le_continuum (R : Type) [CommRing R] [IsDomain R]
    (hR : Cardinal.mk R ≤ Cardinal.continuum) :
    Cardinal.mk (FractionRing R) ≤ Cardinal.continuum := by
  have hsurj : Function.Surjective (fun p : R × nonZeroDivisors R ↦
      (Localization.mk p.1 p.2 : FractionRing R)) := fun z ↦ by
    induction z using Localization.induction_on with
    | H a => exact ⟨a, rfl⟩
  have hinj : Function.Injective (fun p : R × nonZeroDivisors R ↦ (p.1, (p.2 : R))) :=
    fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  calc
    #(FractionRing R)
      ≤ #(R × nonZeroDivisors R) := Cardinal.mk_le_of_surjective hsurj
    _ ≤ #(R × R) := Cardinal.mk_le_of_injective hinj
    _ = #R * #R := by simp
    _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' hR hR
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

end Cardinality

section CompleteLocalDomain

/-- Every Noetherian local domain with finite residue field embeds via a local homomorphism into a
complete Noetherian local domain with finite residue field of cardinality at most `𝔠`. -/
theorem exists_complete_local_domain_of_local_domain (A : Type) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [Finite (ResidueField A)] :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D) (_ : IsLocalRing D)
      (_ : IsAdicComplete (maximalIdeal D) D) (_ : Finite (ResidueField D))
      (f : A →+* D), Function.Injective f ∧ IsLocalHom f ∧
        Cardinal.mk D ≤ Cardinal.continuum := by
  let Rhat := AdicCompletion (maximalIdeal A) A
  obtain ⟨P, hP, hcomap⟩ := exists_prime_comap_eq_bot_adicCompletion A
  have : P.IsPrime := hP
  have : IsLocalRing (Rhat ⧸ P) := TauCeti.isLocalRing_quotient hP.ne_top
  have : IsAdicComplete (maximalIdeal (Rhat ⧸ P)) (Rhat ⧸ P) := isAdicComplete_quotient P
  have : Finite (ResidueField Rhat) :=
    Finite.of_equiv _ (TauCeti.AdicCompletion.residueFieldEquiv A).toEquiv
  have : Finite (ResidueField (Rhat ⧸ P)) := finite_residueField_quotient P
  let f : A →+* Rhat ⧸ P := (Ideal.Quotient.mk P).comp (algebraMap A Rhat)
  have hf_inj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
    have hmem : x ∈ P.comap (algebraMap A Rhat) := hx
    rwa [hcomap] at hmem
  have : IsLocalHom (Ideal.Quotient.mk P) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hf_loc : IsLocalHom f := inferInstance
  have hcard : Cardinal.mk (Rhat ⧸ P) ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective).trans
      (cardinal_adicCompletion_le_continuum A)
  exact ⟨Rhat ⧸ P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, hf_inj, hf_loc, hcard⟩

end CompleteLocalDomain

section PadicIntHom

/-- Canonical ring homomorphism from `ℤ_[p]` to an `m`-adically complete local ring `D` in which
`p` lies in the maximal ideal. -/
noncomputable def padicIntRingHom (D : Type*) [CommRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] (p : ℕ) [Fact p.Prime]
    (hp : (p : D) ∈ maximalIdeal D) : ℤ_[p] →+* D :=
  let zmodToQuotPow (n : ℕ) : ZMod (p ^ n) →+* D ⧸ maximalIdeal D ^ n :=
    have hker : Ideal.span {(p ^ n : ℤ)} ≤
        RingHom.ker (Int.castRingHom (D ⧸ maximalIdeal D ^ n)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast]
      rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal D ^ n)) p, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hp n
    (Ideal.Quotient.lift (Ideal.span {(p ^ n : ℤ)})
      (Int.castRingHom (D ⧸ maximalIdeal D ^ n)) hker).comp
      (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom
  IsAdicComplete.liftRingHom (maximalIdeal D)
    (fun n ↦ (zmodToQuotPow n).comp (PadicInt.toZModPow n))
    fun {m n} hle ↦ by
      rw [← PadicInt.zmod_cast_comp_toZModPow m n hle]
      simp only [← RingHom.comp_assoc]
      congr 1
      exact RingHom.ext_zmod _ _

/-- The canonical map `ℤ_[p] →+* D` sends `p` to `(p : D)`. -/
@[simp]
theorem padicIntRingHom_p {D : Type*} [CommRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] {p : ℕ} [Fact p.Prime]
    (hp : (p : D) ∈ maximalIdeal D) :
    padicIntRingHom D p hp (p : ℤ_[p]) = (p : D) :=
  map_natCast (padicIntRingHom D p hp) p

/-- The canonical map `ℤ_[p] →+* D` respects natural-number casts. -/
theorem padicIntRingHom_natCast {D : Type*} [CommRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] {p : ℕ} [Fact p.Prime]
    (hp : (p : D) ∈ maximalIdeal D) (n : ℕ) :
    padicIntRingHom D p hp (n : ℤ_[p]) = (n : D) :=
  map_natCast (padicIntRingHom D p hp) n

/-- The canonical map `ℤ_[p] →+* D` respects integer casts. -/
theorem padicIntRingHom_intCast {D : Type*} [CommRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] {p : ℕ} [Fact p.Prime]
    (hp : (p : D) ∈ maximalIdeal D) (n : ℤ) :
    padicIntRingHom D p hp (n : ℤ_[p]) = (n : D) :=
  map_intCast (padicIntRingHom D p hp) n

/-- If `D` is a domain in which `p ≠ 0`, then `padicIntRingHom D p hp` is injective. -/
theorem padicIntRingHom_injective {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] {p : ℕ} [Fact p.Prime]
    (hp : (p : D) ∈ maximalIdeal D) (hp0 : (p : D) ≠ 0) :
    Function.Injective (padicIntRingHom D p hp) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro c hc
  by_contra hc0
  rw [RingHom.mem_ker] at hc
  have hspec := PadicInt.unitCoeff_spec hc0
  have hmul : padicIntRingHom D p hp c =
      padicIntRingHom D p hp (PadicInt.unitCoeff hc0 : ℤ_[p]) * (p : D) ^ c.valuation := by
    conv_lhs => rw [hspec, map_mul, map_pow, map_natCast]
  rw [hc] at hmul
  have hunit : IsUnit (padicIntRingHom D p hp (PadicInt.unitCoeff hc0 : ℤ_[p])) :=
    (PadicInt.unitCoeff hc0).isUnit.map _
  have hpow : (p : D) ^ c.valuation ≠ 0 := pow_ne_zero _ hp0
  exact mul_ne_zero hunit.ne_zero hpow hmul.symm

end PadicIntHom

section UncountablePadicInt

open scoped Classical in
/-- `ℤ_[p]` is uncountable, proved by injecting `ℕ → Bool` via `p`-adic partial sums. -/
theorem uncountable_padicInt (p : ℕ) [Fact p.Prime] : Uncountable ℤ_[p] := by
  let seq (f : ℕ → Bool) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, if f k then (p : ℤ) ^ k else 0
  have hstep (f : ℕ → Bool) (i : ℕ) : (p : ℤ) ^ i ∣ seq f (i + 1) - seq f i := by
    simp only [seq, Finset.sum_range_succ, add_sub_cancel_left]
    split_ifs <;> simp
  let embed (f : ℕ → Bool) : ℤ_[p] :=
    PadicInt.ofIntSeq (seq f) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (seq f) p (hstep f))
  have hinj : Function.Injective embed := by
    intro f g hfg
    by_contra hne
    have hex : ∃ k, f k ≠ g k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let k := Nat.find hex
    have hk : f k ≠ g k := Nat.find_spec hex
    have hlt : ∀ j < k, f j = g j := fun j hj ↦ by
      by_contra hjne
      exact Nat.find_min hex hj hjne
    have hmod : (embed f).toZModPow (k + 1) = (embed g).toZModPow (k + 1) := congrArg _ hfg
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (hstep f),
      PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (hstep g)] at hmod
    have hpref : seq f k = seq g k :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hlt j (Finset.mem_range.mp hj)]
    simp only [seq, Finset.sum_range_succ, Int.cast_add, hpref] at hmod
    have hdiff := add_left_cancel hmod
    have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      cases hfk : f k <;> cases hgk : g k
      · exact absurd (hfk.trans hgk.symm) hk
      · simpa [hfk, hgk] using hdiff.symm
      · simpa [hfk, hgk] using hdiff
      · exact absurd (hfk.trans hgk.symm) hk
    have hle : p ^ (k + 1) ≤ p ^ k := by
      have hdvd_nat : p ^ (k + 1) ∣ p ^ k := by
        rw [← Int.natCast_dvd_natCast]
        simpa using hdvd
      exact Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos k) hdvd_nat
    have hlt_pow : p ^ k < p ^ (k + 1) :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self k)
    omega
  have : Uncountable (ℕ → Bool) :=
    Cardinal.aleph0_lt_mk_iff.mp (by
      rw [Cardinal.mk_pi, Cardinal.prod_const]
      simp [Cardinal.aleph0_lt_continuum])
  exact hinj.uncountable

end UncountablePadicInt

end Lib.RingTheory.GenericArc
