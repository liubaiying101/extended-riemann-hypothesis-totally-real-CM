module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.RootsOfUnityExt
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Character-Duality Augmentation Ideal Step

* `augIdeal_le_prime_of_charAut`: character-product step lifting `augIdeal T₀(U₂, O') ≤ Q'`
  to `augIdeal T₁(U₂, O') ≤ Q'` over an integral domain `O'` with enough `d_lat`-th roots
  of unity.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section CharAutAugIdeal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem augIdeal_le_prime_of_charAut_aux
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
    [Fintype (Multiplicative (L₁ ⧸ L₀.comap L₁.subtype) →* O'ˣ)]
    {Q' : Ideal (FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ hU₂ hUL₁ O')} [Q'.IsPrime]
    (haug₀ : FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      (U := U₂) (hU := hU₂) (hUL := hUL₀) O' ≤
        Q'.comap (formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
          (hU₀ := hU₂) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O')) :
    FormalRingQ0Lat.augIdeal (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁)
      (U := U₂) (hU := hU₂) (hUL := hUL₁) O' ≤ Q' := by
  classical
  let A_sub := L₀.comap L₁.subtype
  let A := L₁ ⧸ A_sub
  let G := Multiplicative A →* O'ˣ
  intro f hf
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
      ext ν
      exact congrArg (fun q : FormalQSeries F M_hi₁ O' ↦
          q.coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩) ((P.coeff k).1.2 u)⟩,
    fun ν hν ↦ hcoeff_supp k ⟨ν.1, hM_le ν.2.1, ν.2.2⟩ hν⟩
  have hconst_aut (χ : G) : FormalRingQ0Lat.constCoeffHom O' (aut χ f) = 0 := by
    change (if h : (PosSupport.zero M_hi₁).1 ∈ L₁ then _ * f.1.1.coeff (PosSupport.zero M_hi₁) else 0) = 0
    rw [show f.1.1.coeff (PosSupport.zero M_hi₁) = 0 from hf]
    simp
  have hP_map_const : P.map (FormalRingQ0Lat.constCoeffHom O') =
      Polynomial.X ^ Fintype.card G := by
    dsimp only [P]; rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hconst_aut, map_zero, sub_zero]
    simp [Finset.prod_const]
  have hcoeff_mem_Q' (k : ℕ) (hk : k < Fintype.card G) : P.coeff k ∈ Q' := by
    have hck : liftC k ∈ FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
        (U := U₂) (hU := hU₂) (hUL := hUL₀) O' := by
      change (P.coeff k).1.1.coeff ⟨(PosSupport.zero M_hi₀).1, hM_le (PosSupport.zero M_hi₀).2.1,
        (PosSupport.zero M_hi₀).2.2⟩ = 0
      change FormalRingQ0Lat.constCoeffHom O' (P.coeff k) = 0
      rw [← Polynomial.coeff_map, hP_map_const, Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne
    have hmem := haug₀ hck
    change formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
      (hU₀ := hU₂) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O' (liftC k) ∈ Q' at hmem
    convert hmem using 1
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (P.coeff k).1.1.coeff ν = (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      (P.coeff k).1.1.coeff ⟨ν.1, hM_le h, ν.2.2⟩ else 0)
    by_cases h0 : ν.1 ∈ L₀
    · have hm : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) := hL₀ h0
      rw [dite_eq_left hm]
    · rw [hcoeff_supp k ν h0]; symm
      split_ifs with h
      · exact hcoeff_supp k ⟨ν.1, hM_le h, ν.2.2⟩ h0
      · rfl
  let _ : Nontrivial (FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ hU₂ hUL₁ O') :=
    ⟨⟨1, 0, fun h ↦ ‹Q'.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ Q'.zero_mem))⟩⟩
  have hdeg : P.natDegree = Fintype.card G := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hpow_eq : f ^ Fintype.card G =
      - ∑ k ∈ Finset.range (Fintype.card G), P.coeff k * f ^ k := by
    have hev := hP_eval
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
      show P.coeff (Fintype.card G) = 1 from hdeg ▸ hP_monic.leadingCoeff, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hpow_mem : f ^ Fintype.card G ∈ Q' := by
    rw [hpow_eq]
    exact Q'.neg_mem (Q'.sum_mem fun k hk ↦
      Q'.mul_mem_right _ (hcoeff_mem_Q' k (Finset.mem_range.mp hk)))
  exact ‹Q'.IsPrime›.mem_of_pow_mem _ hpow_mem

/-- Character-product step: for `L₀ ≤ L₁` with `d_lat • L₁ ≤ L₀` and `U₂` acting trivially on
`L₁ / L₀`, any prime `Q'` over an integral domain `O'` with enough `d_lat`-th roots of unity
whose contraction to `T₀(U₂, O')` contains `augIdeal T₀(U₂, O')` contains `augIdeal T₁(U₂, O')`. -/
theorem augIdeal_le_prime_of_charAut
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀)
    {U₂ : Subgroup (𝓞 F)ˣ} {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₂, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₂, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (hU₂_fix : ∀ u ∈ U₂, ∀ ν : L₁, (((u : (𝓞 F)ˣ) : F) * ν.1) - ν.1 ∈ L₀)
    {O' : Type*} [CommRing O'] [IsDomain O'] [HasEnoughRootsOfUnity O' d_lat]
    {Q' : Ideal (FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ hU₂ hUL₁ O')} [Q'.IsPrime]
    (haug₀ : FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      (U := U₂) (hU := hU₂) (hUL := hUL₀) O' ≤
        Q'.comap (formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
          (hU₀ := hU₂) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O')) :
    FormalRingQ0Lat.augIdeal (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁)
      (U := U₂) (hU := hU₂) (hUL := hUL₁) O' ≤ Q' := by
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
  have hfin_G : Finite (Multiplicative A →* O'ˣ) :=
    Finite.of_equiv _
      (@CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative A) O' _ _ _ hroots_exp).some.symm.toEquiv
  exact @augIdeal_le_prime_of_charAut_aux F _ _ _ L₀ L₁ M_hi₀ M_hi₁ hL₀ hL₁ hL_le hM_le d_lat hd
    hd_mem U₂ hU₂ hUL₀ hUL₁ hU₂_fix O' _ _ hroots_exp (Fintype.ofFinite _) Q' _ haug₀

end CharAutAugIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
