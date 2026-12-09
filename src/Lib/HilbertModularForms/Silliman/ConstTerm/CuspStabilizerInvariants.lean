module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Mathlib.Tactic.TypeStar

/-!
# Cusp Stabilizer Invariants and Odd-Weight Admissibility

Verifies that `p ∣ |Stab_{Γ̃}(c')|` creates no obstruction at `p`-unramified cusps:
1. `norm_pos_of_isAdmissibleWeight_odd`: for odd `k` and nontrivial `ℤ_[p]`-torsion-free `R`
   (including `p = 2`), `IsAdmissibleWeight p k 𝔫 R` forces `0 < N(u)` for all
   `u ≡ 1 (mod pPartIdeal p 𝔫)`.
2. `borelSign_odd_eq` & `C_pkSpace_odd_eq`: `borelSign k R b` and `C_pkSpace p k 𝔫 R` are
   identical across all odd weights `k`.
3. `formalRingQ0Lat_unitInvariants_equiv`: over any ring `A` (including char `p`, even when
   `p ∣ [U₁ : U']`), `(FormalRingQ0Lat L M_hi hL U' hU' hUL' A)^{U₁} ≃+* FormalRingQ0Lat L ... U₁ A`.
4. `formalRingQ0Lat_transInvariants_equiv` & `formalRingQ0Lat_stabInvariants_equiv`: exact
   invariants under `1 → N_trans → Stab → U₁/U' → 1` whenever `∀ ν ∈ L_big \ L_small, ∃ n ∈ N,
   IsUnit (χ n ν - 1)` (e.g. `1 - ζ_M^a ∈ O_unrˣ` for `p ∤ M`), without inverting `|Stab|`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section AdmissibleOdd

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

/-- For odd `k` and any nontrivial `ℤ_[p]`-torsion-free ring `R` (even at `p = 2`),
`IsAdmissibleWeight p k 𝔫 R` forces every unit `≡ 1 mod pPartIdeal p 𝔫` to have positive norm. -/
theorem norm_pos_of_isAdmissibleWeight_odd {k : ℕ} (hk : k % 2 = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    {R : Type} [CommRing R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hadm : IsAdmissibleWeight p k 𝔫 R) :
    ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F) := by
  rcases hadm with heven | htwo | hpos
  · obtain ⟨t, ht⟩ := heven; omega
  · exfalso
    have h2 : (2 : ℤ_[p]) ≠ 0 := by norm_num
    have h2R : (2 : ℤ_[p]) • (1 : R) = 0 := by
      have h := htwo (1 : R)
      simpa [two_zsmul, two_smul] using h
    exact one_ne_zero ((smul_eq_zero.mp h2R).resolve_left h2)
  · exact hpos

/-- For any two odd integers `k₁, k₂`, `borelSign k₁ R b = borelSign k₂ R b`. -/
theorem borelSign_odd_eq {k₁ k₂ : ℤ} (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂)
    (R : Type*) [Ring R] (b : GL (Fin 2) F) :
    borelSign k₁ R b = borelSign k₂ R b := by
  unfold borelSign
  simp [h₁, h₂]

/-- `C_pkSpace p k 𝔫 R` is identical for all odd weights `k`. -/
theorem C_pkSpace_odd_eq (p : ℕ) {k₁ k₂ : ℤ} (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂)
    (𝔫 : (Ideal (𝓞 F))⁰) (R : Type*) [CommRing R] :
    C_pkSpace p k₁ 𝔫 R = C_pkSpace p k₂ 𝔫 R := by
  ext φ
  simp only [C_pkSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, borelSign_odd_eq h₁ h₂ R]

/-- `C_pkChar p k 𝔫 R ψ` is identical for all odd weights `k`. -/
theorem C_pkChar_odd_eq (p : ℕ) {k₁ k₂ : ℤ} (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂)
    (𝔫 : (Ideal (𝓞 F))⁰) (R : Type*) [CommRing R] (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) :
    C_pkChar p k₁ 𝔫 R ψ = C_pkChar p k₂ 𝔫 R ψ := by
  unfold C_pkChar
  rw [C_pkSpace_odd_eq p h₁ h₂ 𝔫 R]

/-- Under `IsAdmissibleWeight p k 𝔫 R` (odd `k`, nontrivial torsion-free `R`), any diagonal matrix
`b ∈ BorelPlus F` whose `(1, 1)` entry is a unit `u ≡ 1 (mod pPartIdeal p 𝔫)` has `borelSign = 1`. -/
theorem borelSign_eq_one_of_isAdmissibleWeight_odd {k : ℕ} (hk : k % 2 = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    {R : Type} [CommRing R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hadm : IsAdmissibleWeight p k 𝔫 R) {b : GL (Fin 2) F} {u : (𝓞 F)ˣ}
    (hb11 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 = ((u : 𝓞 F) : F))
    (hu : (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1) :
    borelSign (k : ℤ) R b = 1 := by
  have hpos := norm_pos_of_isAdmissibleWeight_odd hk 𝔫 hadm u hu
  unfold borelSign
  rw [hb11]
  simp [hpos]

end AdmissibleOdd

section FormalRingStabInvariants

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Subring of `U₁`-invariant series inside `FormalRingQ0Lat L M_hi hL U' hU' hUL' A`. -/
def formalRingQ0LatUnitInvariants
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' U₁ : Subgroup (𝓞 F)ˣ} (hle : U' ≤ U₁)
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (A : Type*) [CommRing A] :
    Subring (FormalRingQ0Lat L M_hi hL U' (hle.trans hU₁) (fun u hu ↦ hUL₁ u (hle hu)) A) where
  carrier := { f | ∀ u : U₁, FormalQSeries.smulUnit u.1 (hU₁ u.2) f.1.1 = f.1.1 }
  mul_mem' {a b} ha hb u := by rw [Subring.coe_mul, Subring.coe_mul, map_mul, ha u, hb u]
  one_mem' u := by rw [Subring.coe_one, Subring.coe_one, map_one]
  add_mem' {a b} ha hb u := by rw [Subring.coe_add, Subring.coe_add, map_add, ha u, hb u]
  zero_mem' u := by rw [Subring.coe_zero, Subring.coe_zero, map_zero]
  neg_mem' {a} ha u := by rw [Subring.coe_neg, Subring.coe_neg, map_neg, ha u]

/-- Over ANY commutative ring `A` (including char `p`, with NO `IsUnit [U₁ : U']`), the
`U₁`-invariants of `FormalRingQ0Lat L M_hi hL U' hU' hUL' A` (`U' ≤ U₁`) are ring-equivalent to
`FormalRingQ0Lat L M_hi hL U₁ hU₁ hUL₁ A`, preserving constant series and constant terms. -/
def formalRingQ0Lat_unitInvariants_equiv
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' U₁ : Subgroup (𝓞 F)ˣ} (hle : U' ≤ U₁)
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (A : Type*) [CommRing A] :
    formalRingQ0LatUnitInvariants (M_hi := M_hi) (hL := hL) hle (hU₁ := hU₁) (hUL₁ := hUL₁) A ≃+*
      FormalRingQ0Lat L M_hi hL U₁ hU₁ hUL₁ A where
  toFun f := ⟨⟨f.1.1.1, f.2⟩, f.1.2⟩
  invFun g := ⟨⟨⟨g.1.1, fun u ↦ g.1.2 ⟨u.1, hle u.2⟩⟩, g.2⟩, g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Subring of translation-invariant series in `FormalRingQ0Lat L_big ... A` for a diagonal
character action `q^ν ↦ χ n ν · q^ν` (`N` acting multiplicatively on `PosSupport M_hi`). -/
def formalRingQ0LatTransInvariants
    {L_big : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_big : L_big ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U, ∀ ν ∈ L_big, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_big}
    {A : Type*} [CommRing A] {N : Type*}
    (χ : N → PosSupport M_hi → Aˣ)
    (hχ_zero : ∀ n, χ n (PosSupport.zero M_hi) = 1)
    (hχ_add : ∀ n ν₁ ν₂, χ n (PosSupport.add ν₁ ν₂) = χ n ν₁ * χ n ν₂) :
    Subring (FormalRingQ0Lat L_big M_hi hL_big U hU hUL_big A) where
  carrier := { f | ∀ (n : N) (ν : PosSupport M_hi), (χ n ν : A) * f.1.1.coeff ν = f.1.1.coeff ν }
  mul_mem' {a b} ha hb n ν := by
    change (χ n ν : A) * ∑ p ∈ posPairs M_hi ν, a.1.1.coeff p.1 * b.1.1.coeff p.2 =
      ∑ p ∈ posPairs M_hi ν, a.1.1.coeff p.1 * b.1.1.coeff p.2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd : PosSupport.add p.1 p.2 = ν := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
    rw [← hadd, hχ_add n p.1 p.2, Units.val_mul]
    calc ((χ n p.1 : A) * (χ n p.2 : A)) * (a.1.1.coeff p.1 * b.1.1.coeff p.2)
        = ((χ n p.1 : A) * a.1.1.coeff p.1) * ((χ n p.2 : A) * b.1.1.coeff p.2) := by ring
      _ = a.1.1.coeff p.1 * b.1.1.coeff p.2 := by rw [ha n p.1, hb n p.2]
  one_mem' n ν := by
    classical
    change (χ n ν : A) * (if ν = PosSupport.zero M_hi then (1 : A) else 0) =
      if ν = PosSupport.zero M_hi then (1 : A) else 0
    split_ifs with h
    · rw [h, hχ_zero n, Units.val_one, mul_one]
    · rw [mul_zero]
  add_mem' {a b} ha hb n ν := by
    change (χ n ν : A) * (a.1.1.coeff ν + b.1.1.coeff ν) = a.1.1.coeff ν + b.1.1.coeff ν
    rw [mul_add, ha n ν, hb n ν]
  zero_mem' n ν := by change (χ n ν : A) * 0 = 0; rw [mul_zero]
  neg_mem' {a} ha n ν := by
    change (χ n ν : A) * (-a.1.1.coeff ν) = -a.1.1.coeff ν
    rw [mul_neg, ha n ν]

/-- **Tame translation-kernel invariants over ANY ring `A`:** whenever `χ n ν = 1` for `ν ∈ L_small`
and `∀ ν ∈ L_big \ L_small, ∃ n ∈ N, IsUnit ((χ n ν : A) - 1)` (e.g. `1 - ζ_M^a ∈ O_unrˣ` for
`p ∤ M`), `N`-invariants of `FormalRingQ0Lat L_big ... A` equal `FormalRingQ0Lat L_small ... A`
in EVERY characteristic (including char `p`). -/
def formalRingQ0Lat_transInvariants_equiv
    {L_small L_big : Submodule ℤ F} (hL_le : L_small ≤ L_big)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_big : L_big ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_small : ∀ u ∈ U, ∀ ν ∈ L_small, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_small}
    {hUL_big : ∀ u ∈ U, ∀ ν ∈ L_big, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_big}
    {A : Type*} [CommRing A] {N : Type*}
    (χ : N → PosSupport M_hi → Aˣ)
    (hχ_zero : ∀ n, χ n (PosSupport.zero M_hi) = 1)
    (hχ_add : ∀ n ν₁ ν₂, χ n (PosSupport.add ν₁ ν₂) = χ n ν₁ * χ n ν₂)
    (hχ_triv : ∀ (n : N) (ν : PosSupport M_hi), ν.1 ∈ L_small → χ n ν = 1)
    (hχ_sep : ∀ ν : PosSupport M_hi, ν.1 ∈ L_big → ν.1 ∉ L_small →
      ∃ n : N, IsUnit ((χ n ν : A) - 1)) :
    formalRingQ0LatTransInvariants (L_big := L_big) (M_hi := M_hi) (hL_big := hL_big)
        (U := U) (hU := hU) (hUL_big := hUL_big) χ hχ_zero hχ_add ≃+*
      FormalRingQ0Lat L_small M_hi (hL_le.trans hL_big) U hU hUL_small A where
  toFun f := ⟨f.1.1, fun ν hν ↦ by
    by_cases hbig : ν.1 ∈ L_big
    · obtain ⟨n, u, hu⟩ := hχ_sep ν hbig hν
      have hmul : ((χ n ν : A) - 1) * f.1.1.1.coeff ν = 0 := by
        rw [sub_mul, one_mul, f.2 n ν, sub_self]
      rw [← hu] at hmul
      exact u.mul_right_eq_zero.mp hmul
    · exact f.1.2 ν hbig⟩
  invFun g := ⟨⟨g.1, fun ν hν ↦ g.2 ν (fun hs ↦ hν (hL_le hs))⟩, fun n ν ↦ by
    by_cases hs : ν.1 ∈ L_small
    · rw [hχ_triv n ν hs, Units.val_one, one_mul]
    · rw [g.2 ν hs, mul_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **Combined stabilizer invariants (`1 → N_trans → Stab_{H₁}(c') → U₁/U' → 1`):**
over ANY ring `A` (even when `p ∣ [U₁ : U']`), series in `FormalRingQ0Lat L_big ... U' A` fixed by
both `N_trans` (tame character action) and `U₁` (exponent permutation) are ring-equivalent to
`FormalRingQ0Lat L_small ... U₁ A`. -/
def formalRingQ0Lat_stabInvariants_equiv
    {L_small L_big : Submodule ℤ F} (hL_le : L_small ≤ L_big)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_big : L_big ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' U₁ : Subgroup (𝓞 F)ˣ} (hle : U' ≤ U₁)
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_small : ∀ u ∈ U₁, ∀ ν ∈ L_small, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_small}
    {hUL_big : ∀ u ∈ U₁, ∀ ν ∈ L_big, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_big}
    {A : Type*} [CommRing A] {N : Type*}
    (χ : N → PosSupport M_hi → Aˣ)
    (hχ_zero : ∀ n, χ n (PosSupport.zero M_hi) = 1)
    (hχ_add : ∀ n ν₁ ν₂, χ n (PosSupport.add ν₁ ν₂) = χ n ν₁ * χ n ν₂)
    (hχ_triv : ∀ (n : N) (ν : PosSupport M_hi), ν.1 ∈ L_small → χ n ν = 1)
    (hχ_sep : ∀ ν : PosSupport M_hi, ν.1 ∈ L_big → ν.1 ∉ L_small →
      ∃ n : N, IsUnit ((χ n ν : A) - 1)) :
    (formalRingQ0LatTransInvariants (L_big := L_big) (M_hi := M_hi) (hL_big := hL_big)
        (U := U') (hU := hle.trans hU₁) (hUL_big := fun u hu ↦ hUL_big u (hle hu))
        χ hχ_zero hχ_add ⊓
      formalRingQ0LatUnitInvariants (L := L_big) (M_hi := M_hi) (hL := hL_big) hle
        (hU₁ := hU₁) (hUL₁ := hUL_big) A :
      Subring (FormalRingQ0Lat L_big M_hi hL_big U' (hle.trans hU₁)
        (fun u hu ↦ hUL_big u (hle hu)) A)) ≃+*
      FormalRingQ0Lat L_small M_hi (hL_le.trans hL_big) U₁ hU₁ hUL_small A where
  toFun f := ⟨⟨f.1.1.1, f.2.2⟩, fun ν hν ↦ by
    by_cases hbig : ν.1 ∈ L_big
    · obtain ⟨n, u, hu⟩ := hχ_sep ν hbig hν
      have hmul : ((χ n ν : A) - 1) * f.1.1.1.coeff ν = 0 := by
        rw [sub_mul, one_mul, f.2.1 n ν, sub_self]
      rw [← hu] at hmul
      exact u.mul_right_eq_zero.mp hmul
    · exact f.1.2 ν hbig⟩
  invFun g := ⟨⟨⟨g.1.1, fun u ↦ g.1.2 ⟨u.1, hle u.2⟩⟩, fun ν hν ↦ g.2 ν (fun hs ↦ hν (hL_le hs))⟩,
    ⟨fun n ν ↦ by
      by_cases hs : ν.1 ∈ L_small
      · rw [hχ_triv n ν hs, Units.val_one, one_mul]
      · rw [g.2 ν hs, mul_zero], g.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end FormalRingStabInvariants

end Lib.HilbertModularForms.Silliman.ConstTerm
