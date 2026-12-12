module

public import Lib.BrumerStark.Core.Defs
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite

/-!
# Smoothed Class Group Cardinality

Relates the cardinality of the `T`-smoothed ray class group
`Cl^T(H) = RayClassGroup (smoothingModulusT F H T)` to the ordinary class number `h_H`, the
residue-unit product `∏_{w ∣ T} (Nw - 1)`, and the unit index `[(𝓞 H)ˣ : U_{H,T}]`:

```
#Cl^T(H) * [(𝓞 H)ˣ : U_{H,T}] = #Cl(H) * ∏_{w ∣ T} (Nw - 1)
```

together with torsion-freeness `U_{H,T} ∩ μ_H = {1}` (`w_H^T = 1`) under Dasgupta–Kakde's
Condition (1) (`NoRootsOfUnityCongOne F H T`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- The finite set of height-one primes of `𝓞 H` lying above a finite set `T` of primes of `F`. -/
def primesAboveFinset (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Finset (HeightOneSpectrum (𝓞 H)) := by
  classical
  exact T.biUnion fun v ↦
    (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 H)).attach.image fun Q ↦
      have hQ := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 H)).mp Q.2
      have := hQ.2  -- `Q.1` lies over `v`; found by instance search in the next line
      ⟨Q.1, hQ.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩

/-- Membership in `primesAboveFinset F H T` means lying over some prime `v ∈ T`. -/
theorem mem_primesAboveFinset_iff (T : Finset (HeightOneSpectrum (𝓞 F)))
    (w : HeightOneSpectrum (𝓞 H)) :
    w ∈ primesAboveFinset F H T ↔ ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal := by
  classical
  rw [primesAboveFinset]
  erw [Finset.mem_biUnion]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  erw [Finset.mem_image]
  simp only [Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 H)).mp hQ).2
  · intro hw
    exact ⟨w.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 H)).mpr
      ⟨w.isPrime, hw⟩, rfl⟩

/-- A prime `w` of `𝓞 H` lies over `v` iff `w.under (𝓞 F) = v`. -/
theorem under_eq_iff_liesOver (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    w.under (𝓞 F) = v ↔ w.asIdeal.LiesOver v.asIdeal := by
  let _ := ‹NumberField F›
  let _ := ‹NumberField H›
  rw [HeightOneSpectrum.ext_iff, Ideal.liesOver_iff, eq_comm]
  rfl

/-- The subgroup `U_{H,T}` of units of `𝓞 H` congruent to `1` modulo `rayIdealT F H T`. -/
abbrev smoothUnitsT (T : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (𝓞 H)ˣ :=
  unitsCongruenceSubgroup (smoothingModulusT F H T)

/-- A unit `u ∈ (𝓞 H)ˣ` lies in `U_{H,T}` iff `u - 1 ∈ rayIdealT F H T`. -/
theorem mem_smoothUnitsT_iff (T : Finset (HeightOneSpectrum (𝓞 F))) (u : (𝓞 H)ˣ) :
    u ∈ smoothUnitsT F H T ↔ (u : 𝓞 H) - 1 ∈ rayIdealT F H T :=
  TauCeti.GlobalNumberFields.mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty rfl

/-- When every prime in `T` is unramified in `H / F`, the extended ideal `rayIdealT F H T` is the
squarefree product of the primes of `H` lying above `T`. -/
theorem rayIdealT_eq_prod_primesAboveFinset (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    rayIdealT F H T = ∏ w ∈ primesAboveFinset F H T, w.asIdeal := by
  classical
  have hdisj : (T : Set (HeightOneSpectrum (𝓞 F))).PairwiseDisjoint fun v ↦
      (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 H)).attach.image fun Q ↦
        have hQ := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 H)).mp Q.2
        have := hQ.2  -- `Q.1` lies over `v`; found by instance search in the next line
        (⟨Q.1, hQ.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩ :
          HeightOneSpectrum (𝓞 H)) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    erw [Finset.mem_image] at hw₁ hw₂
    obtain ⟨Q₁, -, rfl⟩ := hw₁
    obtain ⟨Q₂, -, hQeq⟩ := hw₂
    have hL₁ := ((IsDedekindDomain.mem_primesOverFinset_iff v₁.ne_bot (𝓞 H)).mp Q₁.2).2
    have hL₂ := ((IsDedekindDomain.mem_primesOverFinset_iff v₂.ne_bot (𝓞 H)).mp Q₂.2).2
    have hQ12 : Q₁.1 = Q₂.1 := congrArg HeightOneSpectrum.asIdeal hQeq.symm
    exact hne (HeightOneSpectrum.ext (hL₁.over.trans (hQ12 ▸ hL₂.over).symm))
  have hprod : ∏ w ∈ primesAboveFinset F H T, w.asIdeal =
      ∏ v ∈ T, ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 H), Q := by
    rw [primesAboveFinset]
    erw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    erw [Finset.prod_image]
    · exact Finset.prod_attach _ fun Q ↦ Q
    · intro a _ b _ hab
      exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hab)
  rw [hprod, rayIdealT]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [rayIdeal, Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot]
  refine Finset.prod_congr ?_ fun Q hQ ↦ ?_
  · ext Q
    rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 H)]
    exact Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 H))
  · have hQ' : Q ∈ v.asIdeal.primesOver (𝓞 H) :=
      (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 H)).mp hQ
    have : Q.IsPrime := hQ'.1
    have : Q.LiesOver v.asIdeal := hQ'.2
    have : Algebra.IsUnramifiedAt (𝓞 F) Q := hT_unram v hv Q hQ'.1 hQ'.2
    have hram : Q.ramificationIdx (𝓞 F) = 1 := Ideal.ramificationIdx_eq_one_iff.mpr ‹_›
    rw [hram, pow_one]

private lemma finset_prod_eq_iInf_of_pairwise_isCoprime {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Ideal R) (h : Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    ∏ i ∈ s, f i = ⨅ i : s, f i.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    have hcop : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi ↦ h (fun hia ↦ ha (hia ▸ hi))
    rw [Finset.prod_insert ha, Ideal.mul_eq_inf_of_isCoprime hcop, ih]
    refine le_antisymm (le_iInf fun i ↦ ?_) (le_inf ?_ (le_iInf fun i ↦ ?_))
    · rcases Finset.mem_insert.mp i.2 with hia | hi
      · rw [hia]; exact inf_le_left
      · exact inf_le_of_right_le (iInf_le (fun j : s ↦ f j.1) ⟨i.1, hi⟩)
    · exact iInf_le (fun j : ↥(insert a s) ↦ f j.1) ⟨a, Finset.mem_insert_self a s⟩
    · exact iInf_le (fun j : ↥(insert a s) ↦ f j.1) ⟨i.1, Finset.mem_insert_of_mem i.2⟩

private lemma card_units_quotient_prime (w : HeightOneSpectrum (𝓞 H)) :
    Nat.card (𝓞 H ⧸ w.asIdeal)ˣ = Ideal.absNorm w.asIdeal - 1 := by
  let _ : Field (𝓞 H ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hnorm : Nat.card (𝓞 H ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne : Nat.card (𝓞 H ⧸ w.asIdeal) ≠ 0 := by
    rw [hnorm, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  let _ : Finite (𝓞 H ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hne
  let _ : Fintype (𝓞 H ⧸ w.asIdeal) := Fintype.ofFinite _
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_eq_nat_card, hnorm]

/-- By the Chinese Remainder Theorem, for unramified `T`,
`#(𝓞 H ⧸ rayIdealT F H T)ˣ = ∏_{w ∣ T} (Nw - 1)`. -/
theorem card_units_quotient_rayIdealT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nat.card (𝓞 H ⧸ rayIdealT F H T)ˣ =
      ∏ w ∈ primesAboveFinset F H T, (Ideal.absNorm w.asIdeal - 1) := by
  rw [rayIdealT_eq_prod_primesAboveFinset F H T hT_unram]
  let S := primesAboveFinset F H T
  have hcop : Pairwise (Function.onFun IsCoprime fun w : S ↦ w.1.asIdeal) := fun a b hab ↦
    HeightOneSpectrum.isCoprime_of_ne a.1 b.1 (mt Subtype.ext hab)
  have hprod : ∏ w ∈ S, w.asIdeal = ⨅ w : S, w.1.asIdeal :=
    finset_prod_eq_iInf_of_pairwise_isCoprime S (fun w ↦ w.asIdeal) fun a b hab ↦
      HeightOneSpectrum.isCoprime_of_ne a b hab
  rw [hprod]
  let eRing := Ideal.quotientInfRingEquivPiQuotient (fun w : S ↦ w.1.asIdeal) hcop
  let eUnits : (𝓞 H ⧸ ⨅ w : S, w.1.asIdeal)ˣ ≃* ∀ w : S, (𝓞 H ⧸ w.1.asIdeal)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.piUnits
  rw [Nat.card_congr eUnits.toEquiv, Nat.card_pi]
  simp_rw [card_units_quotient_prime H]
  exact Finset.prod_coe_sort S fun w ↦ Ideal.absNorm w.asIdeal - 1

/-- Multiplicative form of the `T`-smoothed ray class number formula:
`#Cl^T(H) * [(𝓞 H)ˣ : U_{H,T}] = #Cl(H) * ∏_{w ∣ T} (Nw - 1)`. -/
theorem card_rayClassGroup_smoothingModulusT_mul_index (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nat.card (RayClassGroup (smoothingModulusT F H T)) * (smoothUnitsT F H T).index =
      NumberField.classNumber H *
        ∏ w ∈ primesAboveFinset F H T, (Ideal.absNorm w.asIdeal - 1) := by
  rw [smoothUnitsT, TauCeti.GlobalNumberFields.card_rayClassGroup_mul_index]
  have hinf : (smoothingModulusT F H T).infinitePart = ∅ := rfl
  have hfin : (smoothingModulusT F H T).finitePart = rayIdealT F H T := rfl
  rw [hinf, hfin, Finset.card_empty, pow_zero, mul_one, card_units_quotient_rayIdealT F H T hT_unram,
    NumberField.classNumber, Nat.card_eq_fintype_card]

/-- Division form of the `T`-smoothed ray class number formula:
`#Cl^T(H) = #Cl(H) * (∏_{w ∣ T} (Nw - 1)) / [(𝓞 H)ˣ : U_{H,T}]`. -/
theorem card_rayClassGroup_smoothingModulusT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nat.card (RayClassGroup (smoothingModulusT F H T)) =
      NumberField.classNumber H *
        (∏ w ∈ primesAboveFinset F H T, (Ideal.absNorm w.asIdeal - 1)) /
          (smoothUnitsT F H T).index :=
  Nat.eq_div_of_mul_eq_left Subgroup.FiniteIndex.index_ne_zero
    (card_rayClassGroup_smoothingModulusT_mul_index F H T hT_unram)

/-- Under Condition (1) (`NoRootsOfUnityCongOne F H T`), no nontrivial root of unity of `H` lies in
`U_{H,T}` (`w_H^T = 1`). -/
theorem smoothUnitsT_inf_torsion_eq_bot (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : NoRootsOfUnityCongOne F H T) :
    smoothUnitsT F H T ⊓ NumberField.Units.torsion H = ⊥ := by
  rw [eq_bot_iff]
  intro ζ ⟨hζ_unit, hζ_tor⟩
  rw [Subgroup.mem_bot]
  refine hT ζ ((CommGroup.mem_torsion ζ).mp hζ_tor) fun v hv w hw ↦ ?_
  have hmem : (ζ : 𝓞 H) - 1 ∈ rayIdealT F H T := (mem_smoothUnitsT_iff F H T ζ).mp hζ_unit
  have hle₁ : rayIdealT F H T ≤ rayIdeal F H v :=
    Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ hv)
  have hlo : w.asIdeal.LiesOver v.asIdeal := (under_eq_iff_liesOver F H v w).mp hw
  have hle₂ : rayIdeal F H v ≤ w.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (w.asIdeal.over_def v.asIdeal))
  exact hle₂ (hle₁ hmem)

/-- Under Condition (1), `w_H = torsionOrder H` divides `[(𝓞 H)ˣ : U_{H,T}]`, with quotient
`[(𝓞 H)ˣ : U_{H,T} · μ_H]`. -/
theorem index_smoothUnitsT_eq_index_sup_torsion_mul_torsionOrder
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : NoRootsOfUnityCongOne F H T) :
    (smoothUnitsT F H T).index =
      (smoothUnitsT F H T ⊔ NumberField.Units.torsion H).index *
        NumberField.Units.torsionOrder H := by
  have hrel := Subgroup.relIndex_mul_index (le_sup_left : smoothUnitsT F H T ≤
    smoothUnitsT F H T ⊔ NumberField.Units.torsion H)
  have hsup : (smoothUnitsT F H T).relIndex (smoothUnitsT F H T ⊔ NumberField.Units.torsion H) =
      (smoothUnitsT F H T).relIndex (NumberField.Units.torsion H) :=
    Subgroup.relIndex_sup_left _ _
  have hsub : (smoothUnitsT F H T).subgroupOf (NumberField.Units.torsion H) = ⊥ := by
    ext ⟨ζ, hζ⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one]
    constructor
    · intro h
      have hinf : ζ ∈ smoothUnitsT F H T ⊓ NumberField.Units.torsion H := ⟨h, hζ⟩
      rwa [smoothUnitsT_inf_torsion_eq_bot F H T hT, Subgroup.mem_bot] at hinf
    · intro h
      rw [h]
      exact one_mem _
  have hcard : (smoothUnitsT F H T).relIndex (NumberField.Units.torsion H) =
      NumberField.Units.torsionOrder H := by
    rw [Subgroup.relIndex, hsub, Subgroup.index_bot, NumberField.Units.torsionOrder]
  rw [← hrel, hsup, hcard, mul_comm]

/-- Divisibility form: `torsionOrder H ∣ [(𝓞 H)ˣ : U_{H,T}]` under Condition (1). -/
theorem torsionOrder_dvd_index_smoothUnitsT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : NoRootsOfUnityCongOne F H T) :
    NumberField.Units.torsionOrder H ∣ (smoothUnitsT F H T).index := by
  rw [index_smoothUnitsT_eq_index_sup_torsion_mul_torsionOrder F H T hT]
  exact dvd_mul_left _ _

end Lib.BrumerStark.ClassNumber
