module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CharAutAugIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteIndexUnitIntegral
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.RootsOfUnityExt
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Integrality of Commensurable Lattice-Refinement Maps

Proves integrality of lattice-refinement maps at all primes `p` (including `p = 2` and `p ∣ d_lat`):
* `formalRingQ0LatOfLeUnitLe_injective`, `formalRingQ0LatOfLeUnitLe_constHom`.
* `isIntegral_formalRingQ0LatOfLeUnitLe_of_charAut`: integrality over an integral domain `O'` with
  enough `d_lat`-th roots of unity when `U₂` acts trivially on `L₁ / L₀`.
* `isIntegral_formalRingQ0LatOfLeUnitLe`: integrality of `formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le O`
  for commensurable `L₀ ≤ L₁` (`d_lat • L₁ ≤ L₀`, `0 < d_lat`), `M_hi₀ ≤ M_hi₁`, finite-index
  `U₁ ≤ U₀`, and any characteristic-`0` DVR `O`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section LatticeRefinementIntegral

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Injectivity of `formalRingQ0LatOfLeUnitLe` over any commutative ring `O`. -/
theorem formalRingQ0LatOfLeUnitLe_injective
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (O : Type*) [CommRing O] :
    Function.Injective (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le
      (hL₀ := hL₀) (hL₁ := hL₁) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O) := by
  intro f g hfg
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  have h := congrArg (fun x ↦ x.1.1.coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩) hfg
  change (if h' : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then f.1.1.coeff ⟨ν.1, h', ν.2.2⟩ else 0) =
    (if h' : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then g.1.1.coeff ⟨ν.1, h', ν.2.2⟩ else 0) at h
  rwa [dite_eq_left ν.2.1, dite_eq_left ν.2.1] at h

/-- `formalRingQ0LatOfLeUnitLe` intertwines `FormalRingQ0Lat.constHom`. -/
theorem formalRingQ0LatOfLeUnitLe_constHom
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (O : Type*) [CommRing O] (a : O) :
    formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le
        (hL₀ := hL₀) (hL₁ := hL₁) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O
        (FormalRingQ0Lat.constHom O a) =
      FormalRingQ0Lat.constHom O a := by
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      (if (⟨ν.1, h, ν.2.2⟩ : PosSupport M_hi₀) = PosSupport.zero M_hi₀ then a else 0) else 0) =
    if ν = PosSupport.zero M_hi₁ then a else 0
  by_cases h0 : ν.1 = 0
  · have hm : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [h0]; exact (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F).zero_mem
    have h1 : (⟨ν.1, hm, ν.2.2⟩ : PosSupport M_hi₀) = PosSupport.zero M_hi₀ := Subtype.ext h0
    have h2 : ν = PosSupport.zero M_hi₁ := Subtype.ext h0
    rw [dite_eq_left hm, ite_eq_left h1, ite_eq_left h2]
  · have h2 : ν ≠ PosSupport.zero M_hi₁ := fun h ↦ h0 (congrArg Subtype.val h)
    rw [ite_eq_right h2]
    split_ifs with hm h1
    · exact absurd (congrArg Subtype.val h1) h0
    · rfl
    · rfl

private theorem isIntegral_formalRingQ0LatOfLeUnitLe_of_charAut_aux
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀)
    {U₂ : Subgroup (𝓞 F)ˣ} {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₂, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₂, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (hU₂_fix : ∀ u ∈ U₂, ∀ ν : L₁, (((u : (𝓞 F)ˣ) : F) * ν.1) - ν.1 ∈ L₀)
    {O' : Type*} [CommRing O'] [IsDomain O']
    [HasEnoughRootsOfUnity O' (Monoid.exponent (Multiplicative (L₁ ⧸ L₀.comap L₁.subtype)))]
    [Fintype (Multiplicative (L₁ ⧸ L₀.comap L₁.subtype) →* O'ˣ)] :
    (formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
      (hU₀ := hU₂) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O').IsIntegral := by
  classical
  let A_sub := L₀.comap L₁.subtype
  let A := L₁ ⧸ A_sub
  let G := Multiplicative A →* O'ˣ
  let ι₀₂ := formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
    (hU₀ := hU₂) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O'
  have hι₀₂_inj : Function.Injective ι₀₂ :=
    formalRingQ0LatOfLeUnitLe_injective hL_le hM_le le_rfl O'
  intro f
  let aut (χ : G) := charAut hU₂_fix (hL₁ := hL₁) (hU₂ := hU₂) (hUL₂ := hUL₁) χ
  let P : Polynomial _ := ∏ χ : G, (Polynomial.X - Polynomial.C (aut χ f))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_eval : Polynomial.eval f P = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : aut 1 f = f := by
      apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
      change (if hν : ν.1 ∈ L₁ then
          ((1 : G) (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ν.1, hν⟩)) : O') * f.1.1.coeff ν
        else 0) = f.1.1.coeff ν
      by_cases hν : ν.1 ∈ L₁
      · rw [dite_eq_left hν, MonoidHom.one_apply, Units.val_one, one_mul]
      · rw [dite_eq_right hν, f.2 ν hν]
    rw [h1, sub_self]
  have haut_mul (χ₁ χ₂ : G) (g) : aut (χ₁ * χ₂) g = aut χ₁ (aut χ₂ g) := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if hν : ν.1 ∈ L₁ then
        ((χ₁ * χ₂) (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ν.1, hν⟩)) : O') * g.1.1.coeff ν
      else 0) =
      if hν : ν.1 ∈ L₁ then
        (χ₁ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ν.1, hν⟩)) : O') *
          (if hν' : ν.1 ∈ L₁ then
            (χ₂ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ν.1, hν'⟩)) : O') * g.1.1.coeff ν
          else 0) else 0
    by_cases hν : ν.1 ∈ L₁
    · rw [dite_eq_left hν, dite_eq_left hν, dite_eq_left hν, MonoidHom.mul_apply, Units.val_mul, mul_assoc]
    · rw [dite_eq_right hν, dite_eq_right hν]
  have hP_inv (χ₀ : G) : P.map (aut χ₀) = P := by
    dsimp only [P]; rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun χ _ ↦ χ₀ * χ) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun χ _ ↦ ⟨χ₀⁻¹ * χ, Finset.mem_univ _, mul_inv_cancel_left _ _⟩)
      fun χ _ ↦ by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← haut_mul]
  have hcoeff_supp (k : ℕ) (ν : PosSupport M_hi₁) (hν0 : ν.1 ∉ L₀) :
      (P.coeff k).1.1.coeff ν = 0 := by
    by_cases hν1 : ν.1 ∈ L₁
    · let a : Multiplicative A := Multiplicative.ofAdd (Submodule.Quotient.mk (⟨ν.1, hν1⟩ : L₁))
      have ha_ne : a ≠ 1 := fun h ↦ hν0 <| by
        have h0 : Submodule.Quotient.mk (p := A_sub) ⟨ν.1, hν1⟩ = 0 := h
        rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
      have _ : Finite A := finite_quotient_of_commensurable hL₁ hd hd_mem
      obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative A) O' ha_ne
      have hfix : (aut χ (P.coeff k)).1.1.coeff ν = (P.coeff k).1.1.coeff ν := by
        have h := congrArg (fun Q' ↦ (Q'.coeff k).1.1.coeff ν) (hP_inv χ)
        rwa [Polynomial.coeff_map] at h
      change (if h : ν.1 ∈ L₁ then (χ a : O') * (P.coeff k).1.1.coeff ν else 0) = _ at hfix
      rw [dite_eq_left hν1] at hfix
      have hsub : ((χ a : O') - 1) * (P.coeff k).1.1.coeff ν = 0 := by
        rw [sub_mul, one_mul, hfix, sub_self]
      have hne0 : (χ a : O') - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hχ (Units.ext (by simpa only [Units.val_one] using h))
      exact (mul_eq_zero.mp hsub).resolve_left hne0
    · exact (P.coeff k).2 ν hν1
  let liftC (k : ℕ) : FormalRingQ0Lat L₀ M_hi₀ hL₀ U₂ hU₂ hUL₀ O' :=
    ⟨⟨⟨fun ν ↦ (P.coeff k).1.1.coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩⟩, fun u ↦ by
      ext ν; exact congrArg (fun q : FormalQSeries F M_hi₁ O' ↦
        q.coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩) ((P.coeff k).1.2 u)⟩,
    fun ν hν ↦ hcoeff_supp k ⟨ν.1, hM_le ν.2.1, ν.2.2⟩ hν⟩
  have hι_liftC (k : ℕ) : ι₀₂ (liftC k) = P.coeff k := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      (P.coeff k).1.1.coeff ⟨ν.1, hM_le h, ν.2.2⟩ else 0) = (P.coeff k).1.1.coeff ν
    by_cases h0 : ν.1 ∈ L₀
    · have hm : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) := hL₀ h0
      rw [dite_eq_left hm]
    · rw [hcoeff_supp k ν h0]
      split_ifs with h
      · exact hcoeff_supp k ⟨ν.1, hM_le h, ν.2.2⟩ h0
      · rfl
  let P₀ : Polynomial (FormalRingQ0Lat L₀ M_hi₀ hL₀ U₂ hU₂ hUL₀ O') :=
    ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (liftC k)
  have hP₀_map : P₀.map ι₀₂ = P := by
    dsimp only [P₀]
    rw [Polynomial.map_sum]
    simp_rw [Polynomial.map_monomial, hι_liftC]
    exact P.as_sum_range.symm
  have hP₀_monic : P₀.Monic := by
    change P₀.leadingCoeff = 1; apply hι₀₂_inj
    rw [← Polynomial.leadingCoeff_map_of_injective hι₀₂_inj, hP₀_map, hP_monic.leadingCoeff, map_one]
  refine ⟨P₀, hP₀_monic, ?_⟩
  rw [← Polynomial.eval_map, hP₀_map, hP_eval]

/-- Character-automorphism integrality step over an integral domain `O'` with enough `d_lat`-th
roots of unity when `U₂` acts trivially on `L₁ / L₀`. -/
theorem isIntegral_formalRingQ0LatOfLeUnitLe_of_charAut
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀)
    {U₂ : Subgroup (𝓞 F)ˣ} {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₂, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₂, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (hU₂_fix : ∀ u ∈ U₂, ∀ ν : L₁, (((u : (𝓞 F)ˣ) : F) * ν.1) - ν.1 ∈ L₀)
    {O' : Type*} [CommRing O'] [IsDomain O'] [HasEnoughRootsOfUnity O' d_lat] :
    (formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
      (hU₀ := hU₂) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O').IsIntegral := by
  let A_sub := L₀.comap L₁.subtype
  let A := L₁ ⧸ A_sub
  have _ : Finite A := finite_quotient_of_commensurable hL₁ hd hd_mem
  have hkill_mult : ∀ a : Multiplicative A, a ^ d_lat = 1 := fun a ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a.toAdd
    change Multiplicative.ofAdd (d_lat • Submodule.Quotient.mk x) = 1
    rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr]
    · rfl
    · change ((d_lat • x : L₁) : F) ∈ L₀
      simpa only [Submodule.coe_smul, ← natCast_zsmul] using hd_mem x.1 x.2
  have hexp_dvd : Monoid.exponent (Multiplicative A) ∣ d_lat :=
    Monoid.exponent_dvd_of_forall_pow_eq_one hkill_mult
  have _ : NeZero d_lat := ⟨hd.ne'⟩
  have hroots_exp : HasEnoughRootsOfUnity O' (Monoid.exponent (Multiplicative A)) :=
    HasEnoughRootsOfUnity.of_dvd O' hexp_dvd
  have _ : Finite (Multiplicative A →* O'ˣ) :=
    Finite.of_equiv _
      (@CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative A) O' _ _ _ hroots_exp).some.symm.toEquiv
  exact @isIntegral_formalRingQ0LatOfLeUnitLe_of_charAut_aux F _ _ _ L₀ L₁ M_hi₀ M_hi₁ hL₀ hL₁
    hL_le hM_le d_lat hd hd_mem U₂ hU₂ hUL₀ hUL₁ hU₂_fix O' _ _ hroots_exp (Fintype.ofFinite _)

/-- **WP3c (Commensurable lattice + finite-index unit integrality):** if `L₀ ≤ L₁` with
`d_lat • L₁ ≤ L₀` (`0 < d_lat`), `M_hi₀ ≤ M_hi₁`, `U₁ ≤ U₀` finite index, and `O` is a
characteristic-`0` DVR (all `p`, including `p = 2` and `p ∣ d_lat`), then
`formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le O` is an integral ring homomorphism. -/
theorem isIntegral_formalRingQ0LatOfLeUnitLe
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    [(U₁.subgroupOf U₀).FiniteIndex]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] :
    (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le
      (hL₀ := hL₀) (hL₁ := hL₁) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O).IsIntegral := by
  classical
  let A_sub := L₀.comap L₁.subtype
  let A := L₁ ⧸ A_sub
  have _ : Finite A := finite_quotient_of_commensurable hL₁ hd hd_mem
  let _ : Fintype A := Fintype.ofFinite A
  let mulA (u : U₁) : A →+ A := QuotientAddGroup.lift A_sub.toAddSubgroup
    ({ toFun x := Submodule.Quotient.mk (⟨((u.1 : (𝓞 F)ˣ) : F) * x.1, hUL₁ u.1 u.2 x.1 x.2⟩ : L₁)
       map_zero' := by simp [mul_zero]; rfl
       map_add' x y := by
         rw [← Submodule.Quotient.mk_add]
         exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_add _ x.1 y.1)) } : L₁ →+ A)
    (fun x hx ↦ by
      change Submodule.Quotient.mk (⟨((u.1 : (𝓞 F)ˣ) : F) * x.1, _⟩ : L₁) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact hUL₀ u.1 (hU_le u.2) x.1 hx)
  let actU : U₁ →* Equiv.Perm A :=
    { toFun u :=
        { toFun := mulA u, invFun := mulA u⁻¹
          left_inv a := by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext
            change ((u.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1 : (𝓞 F)ˣ) : F) * x.1) = x.1
            rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
          right_inv a := by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext
            change ((u.1 : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * x.1) = x.1
            rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul] }
      map_one' := by
        ext a; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change (((1 : (𝓞 F)ˣ) : 𝓞 F) : F) * x.1 = x.1; simp
      map_mul' u v := by
        ext a; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change ((algebraMap (𝓞 F) F) ↑(↑(u * v) : (𝓞 F)ˣ) * x.1) =
          ((u.1 : (𝓞 F)ˣ) : F) * (((v.1 : (𝓞 F)ˣ) : F) * x.1)
        rw [Subgroup.coe_mul, Units.val_mul, map_mul, mul_assoc] }
  let U₂ : Subgroup (𝓞 F)ˣ := actU.ker.map U₁.subtype
  have hU₂_le_U₁ : U₂ ≤ U₁ := fun u hu ↦ by rcases hu with ⟨v, _, rfl⟩; exact v.2
  have hU₂_le_U₀ : U₂ ≤ U₀ := hU₂_le_U₁.trans hU_le
  have _ : (U₂.subgroupOf U₁).FiniteIndex := by
    have hEq : U₂.subgroupOf U₁ = actU.ker := by ext v; simp [U₂, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    rw [hEq]
    have _ : Finite (U₁ ⧸ actU.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective actU)
    exact Subgroup.finiteIndex_of_finite_quotient
  have _ : (U₂.subgroupOf U₀).FiniteIndex := by
    let _ : Finite (U₀ ⧸ U₁.subgroupOf U₀) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Finite (U₁ ⧸ U₂.subgroupOf U₁) := Subgroup.finite_quotient_of_finiteIndex
    let φ : (U₀ ⧸ U₁.subgroupOf U₀) × (U₁ ⧸ U₂.subgroupOf U₁) → U₀ ⧸ U₂.subgroupOf U₀ :=
      fun ⟨q₀, q₁⟩ ↦ QuotientGroup.mk (Quotient.out q₀ * ⟨(Quotient.out q₁).1, hU_le (Quotient.out q₁).2⟩)
    have hφ : Function.Surjective φ := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let q₀ : U₀ ⧸ U₁.subgroupOf U₀ := QuotientGroup.mk x
      have hmem : (Quotient.out q₀)⁻¹ * x ∈ U₁.subgroupOf U₀ := QuotientGroup.eq.mp (Quotient.out_eq q₀)
      let u₁ : U₁ := ⟨((Quotient.out q₀)⁻¹ * x).1, hmem⟩
      let q₁ : U₁ ⧸ U₂.subgroupOf U₁ := QuotientGroup.mk u₁
      refine ⟨(q₀, q₁), QuotientGroup.eq.mpr ?_⟩
      have hu₁ : (Quotient.out q₁)⁻¹ * u₁ ∈ U₂.subgroupOf U₁ := QuotientGroup.eq.mp (Quotient.out_eq q₁)
      change ((Quotient.out q₀ * ⟨(Quotient.out q₁).1, hU_le (Quotient.out q₁).2⟩)⁻¹ * x).1 ∈ U₂
      have heq : ((Quotient.out q₀ * ⟨(Quotient.out q₁).1, hU_le (Quotient.out q₁).2⟩)⁻¹ * x).1 =
          ((Quotient.out q₁)⁻¹ * u₁).1 := by simp [u₁, mul_assoc]
      rw [heq]; exact hu₁
    have _ : Finite (U₀ ⧸ U₂.subgroupOf U₀) := Finite.of_surjective φ hφ
    exact Subgroup.finiteIndex_of_finite_quotient
  have hU₂_fix : ∀ u ∈ U₂, ∀ ν : L₁, (((u : (𝓞 F)ˣ) : F) * ν.1) - ν.1 ∈ L₀ := by
    intro u hu ν; rcases hu with ⟨v, hv, rfl⟩
    have hv_fix := congrArg (fun σ : Equiv.Perm A ↦ σ (Submodule.Quotient.mk ν)) (MonoidHom.mem_ker.mp hv)
    change Submodule.Quotient.mk ⟨((v.1 : (𝓞 F)ˣ) : F) * ν.1, hUL₁ v.1 v.2 ν.1 ν.2⟩ =
      Submodule.Quotient.mk ν at hv_fix
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at hv_fix
    simpa only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, Subgroup.coe_subtype] using hv_fix
  obtain ⟨O', _, _, _, _, _, _, hinj_alg⟩ := exists_finite_free_roots_extension O d_lat hd
  let hUL₁' : ∀ u ∈ U₂, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁ := fun u hu ↦ hUL₁ u (hU₂_le_U₁ hu)
  let hUL₀' : ∀ u ∈ U₂, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀ := fun u hu ↦ hUL₀ u (hU₂_le_U₀ hu)
  let ι := formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := hL₀) (hL₁ := hL₁)
    (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O
  let ιU₀ := formalRingQ0LatOfUnitLe (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀) hU₂_le_U₀
    (hU_big := hU₀) (hUL_big := hUL₀) O
  let ιO₀ := Geometry.Engine.formalRingQ0LatMap L₀ M_hi₀ hL₀ U₂ (hU₂_le_U₀.trans hU₀) hUL₀'
    (algebraMap O O')
  let ιL := formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
    (hU₀ := hU₂_le_U₀.trans hU₀) (hUL₀ := hUL₀') (hUL₁ := hUL₁') O'
  let ιU₁ := formalRingQ0LatOfUnitLe (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁) hU₂_le_U₁
    (hU_big := hU_le.trans hU₀) (hUL_big := hUL₁) O
  let ιO₁ := Geometry.Engine.formalRingQ0LatMap L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀))
    hUL₁' (algebraMap O O')
  have hιU₀_int : ιU₀.IsIntegral :=
    isIntegral_formalRingQ0Lat_of_finiteIndex_le (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      hU₂_le_U₀ (hU_big := hU₀) (hUL_big := hUL₀) O
  have hιO₀_int : ιO₀.IsIntegral := isIntegral_formalRingQ0LatMap_of_finite_free
  have hιL_int : ιL.IsIntegral :=
    isIntegral_formalRingQ0LatOfLeUnitLe_of_charAut hL_le hM_le hd hd_mem hU₂_fix
  have hcomp_int : (ιL.comp (ιO₀.comp ιU₀)).IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.IsIntegral.trans _ _ hιU₀_int hιO₀_int) hιL_int
  have hcomm : ιL.comp (ιO₀.comp ιU₀) = (ιO₁.comp ιU₁).comp ι := by
    ext g ν
    change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
        algebraMap O O' (g.1.1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) =
      algebraMap O O' (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
        g.1.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0)
    by_cases h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h, map_zero]
  have hιU₁_inj : Function.Injective ιU₁ := fun f g hfg ↦
    Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) hfg))
  have hιO₁_inj : Function.Injective ιO₁ := fun f g hfg ↦ by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    exact hinj_alg (congrArg (fun x ↦ x.1.1.coeff ν) hfg)
  intro f
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hcomp_int (ιO₁ (ιU₁ f))
  refine ⟨Q, hQ_monic, ?_⟩
  apply hιU₁_inj; apply hιO₁_inj
  rw [map_zero, map_zero]
  change (ιO₁.comp ιU₁) (Polynomial.eval₂ ι f Q) = 0
  rw [Polynomial.hom_eval₂, ← hcomm]
  exact hQ_eval

end LatticeRefinementIntegral

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
