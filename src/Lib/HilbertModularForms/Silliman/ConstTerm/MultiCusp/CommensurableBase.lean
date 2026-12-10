module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteIndexUnitIntegral
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.NormDivRadical
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Base Inclusion and Unit-Index Augmentation Ideal Lemmas

1. `formalRingQ0LatOfLeUnitLe`: canonical inclusion
   `FormalRingQ0Lat L₀ M_hi₀ _ U₀ _ _ R →+* FormalRingQ0Lat L₁ M_hi₁ _ U₁ _ _ R`
   for `L₀ ≤ L₁`, `M_hi₀ ≤ M_hi₁`, `U₁ ≤ U₀`.
2. `augIdeal_le_prime_of_unitLe`: for `U₁ ≤ U₀` finite index (same `L, M_hi`), any prime `Q` of
   `T₁` containing `incl '' augIdeal T₀` contains `augIdeal T₁`.
3. `finite_quotient_of_commensurable` and `isIntegral_formalRingQ0LatMap_of_finite_free`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section CommensurableInclude

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical inclusion `FormalRingQ0Lat L₀ M_hi₀ _ U₀ _ _ R →+* FormalRingQ0Lat L₁ M_hi₁ _ U₁ _ _ R`
for `L₀ ≤ L₁`, `M_hi₀ ≤ M_hi₁`, and `U₁ ≤ U₀`. -/
def formalRingQ0LatOfLeUnitLe
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (R : Type*) [CommRing R] :
    FormalRingQ0Lat L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ R →+*
      FormalRingQ0Lat L₁ M_hi₁ hL₁ U₁ (hU_le.trans hU₀) hUL₁ R where
  toFun f :=
    ⟨⟨formalQSeriesOfLe hM_le R f.1.1, fun u ↦ by
      change FormalQSeries.smulUnit u.1 (hU_le.trans hU₀ u.2) (formalQSeriesOfLe hM_le R f.1.1) = _
      rw [formalQSeriesOfLe_smulUnit]
      exact congrArg (formalQSeriesOfLe hM_le R) (f.1.2 ⟨u.1, hU_le u.2⟩)⟩,
    fun ν hν ↦ by
      dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs with hmem
      · exact f.2 ⟨ν.1, hmem, ν.2.2⟩ (fun h0 ↦ hν (hL_le h0))
      · rfl⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (formalQSeriesOfLe hM_le R)))
  map_zero' := Subtype.ext (Subtype.ext (map_zero (formalQSeriesOfLe hM_le R)))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add (formalQSeriesOfLe hM_le R) _ _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul (formalQSeriesOfLe hM_le R) _ _))

theorem constCoeffHom_formalRingQ0LatOfLeUnitLe
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (R : Type*) [CommRing R] (f : FormalRingQ0Lat L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ R) :
    FormalRingQ0Lat.constCoeffHom R
        (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := hL₀) (hL₁ := hL₁)
          (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) R f) =
      FormalRingQ0Lat.constCoeffHom R f := by
  change (formalQSeriesOfLe hM_le R f.1.1).coeff (PosSupport.zero M_hi₁) =
    f.1.1.coeff (PosSupport.zero M_hi₀)
  dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have h0 : (PosSupport.zero M_hi₁).1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.zero_mem _
  rw [dite_eq_left h0]; rfl

theorem formalRingQ0LatOfLeUnitLe_injective
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (R : Type*) [CommRing R] :
    Function.Injective (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := hL₀)
      (hL₁ := hL₁) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) R) := by
  intro f g hfg
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  have hc := congrArg (fun x ↦ x.1.1.coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩) hfg
  change (formalQSeriesOfLe hM_le R f.1.1).coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩ =
    (formalQSeriesOfLe hM_le R g.1.1).coeff ⟨ν.1, hM_le ν.2.1, ν.2.2⟩ at hc
  change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      f.1.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      g.1.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0) at hc
  rw [dite_eq_left ν.2.1, dite_eq_left ν.2.1] at hc
  exact hc

end CommensurableInclude

section UnitAndLatticeBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def unitAut'
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] (u : U_big) :
    FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
        (fun v hv ↦ hUL_big v (hU_le hv)) R →+*
      FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
        (fun v hv ↦ hUL_big v (hU_le hv)) R where
  toFun f :=
    ⟨⟨FormalQSeries.smulUnit u.1 (hU_big u.2) f.1.1, fun v ↦ by
      ext ν
      have hcomm : PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2))
          (PosSupport.smulUnit v.1⁻¹ (inv_mem (hU_big (hU_le v.2))) ν) =
          PosSupport.smulUnit v.1⁻¹ (inv_mem (hU_big (hU_le v.2)))
          (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν) := by
        apply Subtype.ext
        change ((u.1⁻¹ : (𝓞 F)ˣ) : F) * (((v.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) =
          ((v.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1)
        ring
      change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2))
        (PosSupport.smulUnit v.1⁻¹ (inv_mem (hU_big (hU_le v.2))) ν)) =
        f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν)
      rw [hcomm]
      exact congrArg (fun g : FormalQSeries F M_hi R ↦ g.coeff _) (f.1.2 v)⟩,
    fun ν hν ↦ by
      change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν) = 0
      refine f.2 _ fun hmem ↦ hν ?_
      have h := hUL_big u.1 u.2 _ hmem
      have h1 : ((u.1 : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) = ν.1 := by
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
      rwa [show ((PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) ν).1) =
        (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) from rfl, h1] at h⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

/-- For `U_sub ≤ U_big` finite index, any prime `Q` of `T_sub` whose contraction to `T_big`
contains `augIdeal T_big` satisfies `augIdeal T_sub ≤ Q`. -/
theorem augIdeal_le_prime_of_unitLe
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [(U_sub.subgroupOf U_big).FiniteIndex] {O : Type*} [CommRing O]
    {Q : Ideal (FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
      (fun u hu ↦ hUL_big u (hU_le hu)) O)} [Q.IsPrime]
    (hQ_big : FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U_big) (hU := hU_big) (hUL := hUL_big) O ≤
        Q.comap (formalRingQ0LatOfLeUnitLe le_rfl le_rfl hU_le (hUL₁ := fun u hu ↦ hUL_big u (hU_le hu)) O)) :
    FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U_sub) (hU := hU_le.trans hU_big) (hUL := fun u hu ↦ hUL_big u (hU_le hu)) O ≤ Q := by
  let H := U_sub.subgroupOf U_big
  let _ : Finite (U_big ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (U_big ⧸ H) := Fintype.ofFinite _
  let aut := unitAut' (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le
    (hU_big := hU_big) (hUL_big := hUL_big) O
  have haut_mul (u v : U_big) (f) : aut (u * v) f = aut u (aut v f) := by
    apply Subtype.ext; apply Subtype.ext; ext ν
    change f.1.1.coeff (PosSupport.smulUnit (u.1 * v.1)⁻¹ _ ν) =
      f.1.1.coeff (PosSupport.smulUnit v.1⁻¹ _ (PosSupport.smulUnit u.1⁻¹ _ ν))
    congr 1; apply Subtype.ext
    change (((u.1 * v.1)⁻¹ : (𝓞 F)ˣ) : F) * ν.1 =
      ((v.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1)
    rw [mul_inv_rev, Units.val_mul, map_mul, mul_assoc]
  have haut_sub {u : U_big} (hu : u ∈ H) (f) : aut u f = f :=
    Subtype.ext (Subtype.ext (f.1.2 ⟨u.1, hu⟩))
  have haut_eq_of_mk {u v : U_big}
      (h : (QuotientGroup.mk u : U_big ⧸ H) = QuotientGroup.mk v) (f) :
      aut u f = aut v f := by
    have hmem : u⁻¹ * v ∈ H := QuotientGroup.eq.mp h
    have hv : v = u * (u⁻¹ * v) := by group
    rw [hv, haut_mul, haut_sub hmem]
  intro f hf
  let P : Polynomial _ := ∏ q : U_big ⧸ H, (Polynomial.X - Polynomial.C (aut (Quotient.out q) f))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_eval : Polynomial.eval f P = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : U_big ⧸ H)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : Quotient.out (1 : U_big ⧸ H) ∈ H :=
      (QuotientGroup.eq_one_iff _).mp (Quotient.out_eq (1 : U_big ⧸ H))
    rw [haut_sub h1, sub_self]
  have hP_inv (u : U_big) : P.map (aut u) = P := by
    dsimp only [P]; rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun q _ ↦ QuotientGroup.mk u * q) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun q _ ↦ ⟨(QuotientGroup.mk u)⁻¹ * q, Finset.mem_univ _, mul_inv_cancel_left _ _⟩)
      fun q _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← haut_mul]
    congr 2; refine haut_eq_of_mk ?_ f
    change QuotientGroup.mk (u * Quotient.out q) = QuotientGroup.mk (Quotient.out (QuotientGroup.mk u * q))
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have hcoeff_inv (k : ℕ) (u : U_big) :
      FormalQSeries.smulUnit u.1 (hU_big u.2) (P.coeff k).1.1 = (P.coeff k).1.1 := by
    have h := congrArg (fun Q' ↦ (Q'.coeff k).1.1) (hP_inv u)
    rwa [Polynomial.coeff_map] at h
  let liftC (k : ℕ) : FormalRingQ0Lat L M_hi hL_hi U_big hU_big hUL_big O :=
    ⟨⟨(P.coeff k).1.1, fun u ↦ hcoeff_inv k u⟩, (P.coeff k).2⟩
  have hconst_aut (u : U_big) : FormalRingQ0Lat.constCoeffHom O (aut u f) = 0 := by
    change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) (PosSupport.zero M_hi)) = 0
    rw [show PosSupport.smulUnit u.1⁻¹ (inv_mem (hU_big u.2)) (PosSupport.zero M_hi) =
        PosSupport.zero M_hi from Subtype.ext (by simp [PosSupport.smulUnit, PosSupport.zero])]
    exact hf
  have hP_map_const : P.map (FormalRingQ0Lat.constCoeffHom O) =
      Polynomial.X ^ Fintype.card (U_big ⧸ H) := by
    dsimp only [P]; rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hconst_aut, map_zero, sub_zero]
    simp [Finset.prod_const]
  have hcoeff_mem_Q (k : ℕ) (hk : k < Fintype.card (U_big ⧸ H)) : P.coeff k ∈ Q := by
    have hck : liftC k ∈ FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U_big) (hU := hU_big) (hUL := hUL_big) O := by
      change (P.coeff k).1.1.coeff (PosSupport.zero M_hi) = 0
      change FormalRingQ0Lat.constCoeffHom O (P.coeff k) = 0
      rw [← Polynomial.coeff_map, hP_map_const, Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne
    have hmem := hQ_big hck
    change formalRingQ0LatOfLeUnitLe le_rfl le_rfl hU_le
      (hUL₁ := fun u hu ↦ hUL_big u (hU_le hu)) O (liftC k) ∈ Q at hmem
    convert hmem using 1
    apply Subtype.ext; apply Subtype.ext; ext ν
    change (P.coeff k).1.1.coeff ν =
      (formalQSeriesOfLe le_rfl O (liftC k).1.1).coeff ν
    change (P.coeff k).1.1.coeff ν =
      (if h : ν.1 ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) then
        (P.coeff k).1.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0)
    rw [dite_eq_left ν.2.1]
  let _ : Nontrivial (FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
      (fun u hu ↦ hUL_big u (hU_le hu)) O) :=
    ⟨⟨1, 0, fun h ↦ ‹Q.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ Q.zero_mem))⟩⟩
  have hdeg : P.natDegree = Fintype.card (U_big ⧸ H) := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hpow_eq : f ^ Fintype.card (U_big ⧸ H) =
      - ∑ k ∈ Finset.range (Fintype.card (U_big ⧸ H)), P.coeff k * f ^ k := by
    have hev := hP_eval
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
      show P.coeff (Fintype.card (U_big ⧸ H)) = 1 from hdeg ▸ hP_monic.leadingCoeff, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hpow_mem : f ^ Fintype.card (U_big ⧸ H) ∈ Q := by
    rw [hpow_eq]
    exact Q.neg_mem (Q.sum_mem fun k hk ↦
      Q.mul_mem_right _ (hcoeff_mem_Q k (Finset.mem_range.mp hk)))
  exact ‹Q.IsPrime›.mem_of_pow_mem _ hpow_mem

private lemma finite_of_zmod_fg (d : ℕ) [NeZero d] (A : Type*) [AddCommGroup A]
    [Module (ZMod d) A] (s : Finset A) (hs : Submodule.span ℤ (s : Set A) = ⊤) :
    Finite A := by
  have hspan : Submodule.span (ZMod d) (s : Set A) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun a ↦ ?_
    have ha : a ∈ Submodule.span ℤ (s : Set A) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul z x _ hx =>
      have hsm : z • x = (z : ZMod d) • x := by
        calc z • x = z • ((1 : ZMod d) • x) := by rw [one_smul]
          _ = (z • (1 : ZMod d)) • x := (smul_assoc z (1 : ZMod d) x).symm
          _ = (z : ZMod d) • x := by rw [zsmul_one]
      rw [hsm]; exact Submodule.smul_mem _ _ hx
  have : Module.Finite (ZMod d) A := Module.finite_def.mpr ⟨s, hspan⟩
  exact Module.finite_of_finite (ZMod d)

omit [IsTotallyReal F] in
/-- Finite quotient for a commensurable pair of `ℤ`-lattices `L₀ ≤ L₁` with `d_lat • L₁ ≤ L₀`. -/
lemma finite_quotient_of_commensurable
    {L₀ L₁ : Submodule ℤ F} {M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    {d_lat : ℕ} (hd : 0 < d_lat)
    (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀) :
    Finite (L₁ ⧸ L₀.comap L₁.subtype) := by
  let d : (𝓞 F)⁰ := posNormDenom M_hi₁
  let emb : L₁ →ₗ[ℤ] 𝓞 F :=
    { toFun x := Classical.choose (posNormDenom_spec M_hi₁ x.1 (hL₁ x.2))
      map_add' x y := by
        apply (IsFractionRing.injective (𝓞 F) F)
        have hx := Classical.choose_spec (posNormDenom_spec M_hi₁ x.1 (hL₁ x.2))
        have hy := Classical.choose_spec (posNormDenom_spec M_hi₁ y.1 (hL₁ y.2))
        have hxy := Classical.choose_spec (posNormDenom_spec M_hi₁ (x + y).1 (hL₁ (x + y).2))
        change algebraMap (𝓞 F) F _ = algebraMap (𝓞 F) F _ + algebraMap (𝓞 F) F _
        rw [hxy, hx, hy, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Submodule.coe_add, mul_add]
      map_smul' z x := by
        apply (IsFractionRing.injective (𝓞 F) F)
        have hx := Classical.choose_spec (posNormDenom_spec M_hi₁ x.1 (hL₁ x.2))
        have hzx := Classical.choose_spec (posNormDenom_spec M_hi₁ (z • x).1 (hL₁ (z • x).2))
        change algebraMap (𝓞 F) F _ = z • algebraMap (𝓞 F) F _
        rw [hzx, hx, Submodule.coe_smul, smul_comm] }
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ Subtype.ext <| by
    have hx := Classical.choose_spec (posNormDenom_spec M_hi₁ x.1 (hL₁ x.2))
    have hy := Classical.choose_spec (posNormDenom_spec M_hi₁ y.1 (hL₁ y.2))
    have heq := congrArg (algebraMap (𝓞 F) F) hxy
    dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk] at heq
    rw [hx, hy, Algebra.smul_def, Algebra.smul_def] at heq
    have hd0 : ((d : 𝓞 F) : F) ≠ 0 := by
      exact_mod_cast nonZeroDivisors.ne_zero d.2
    exact mul_left_cancel₀ hd0 heq
  have hfin_L1 : Module.Finite ℤ L₁ :=
    Module.Finite.of_injective emb hemb_inj
  let A := L₁ ⧸ L₀.comap L₁.subtype
  have hfin_A : Module.Finite ℤ A :=
    Module.Finite.of_surjective (L₀.comap L₁.subtype).mkQ (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ := hfin_A.fg_top
  have hkill : ∀ a : A, d_lat • a = 0 := fun a ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change d_lat • Submodule.Quotient.mk x = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_smul, ← natCast_zsmul]
      using hd_mem x.1 x.2
  have _ : NeZero d_lat := ⟨hd.ne'⟩
  exact @finite_of_zmod_fg d_lat _ A _ (AddCommGroup.zmodModule hkill) s hs

/-- Finite-free base change of `FormalRingQ0Lat` is finite (hence integral) when `O'` is finite
free over `O`. -/
theorem isIntegral_formalRingQ0LatMap_of_finite_free
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O O' : Type} [CommRing O] [Nontrivial O] [CommRing O'] [Algebra O O']
    [Module.Finite O O'] [Module.Free O O'] :
    (Geometry.Engine.formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O O')).IsIntegral := by
  let ι := Module.Free.ChooseBasisIndex O O'
  let b : Module.Basis ι O O' := Module.Free.chooseBasis O O'
  have _ : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let T := FormalRingQ0Lat L M_hi hL U hU hUL O
  let T' := FormalRingQ0Lat L M_hi hL U hU hUL O'
  let _ : Algebra T T' := (Geometry.Engine.formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O O')).toAlgebra
  have hfin : Module.Finite T T' := by
    refine Module.finite_def.mpr ⟨Finset.univ.image (fun i ↦ FormalRingQ0Lat.constHom O' (b i)),
      eq_top_iff.mpr fun f _ ↦ ?_⟩
    let comp (i : ι) : T :=
      ⟨⟨⟨fun ν ↦ b.repr (f.1.1.coeff ν) i⟩, fun u ↦ by
        ext ν
        change b.repr (f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν)) i = _
        have h := congrArg (fun g : FormalQSeries F M_hi O' ↦ g.coeff ν) (f.1.2 u)
        change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) = f.1.1.coeff ν at h
        rw [h]⟩,
      fun ν hν ↦ by
        change b.repr (f.1.1.coeff ν) i = 0
        rw [f.2 ν hν, map_zero]; rfl⟩
    have hf_eq : f = ∑ i : ι, (comp i) • FormalRingQ0Lat.constHom O' (b i) := by
      apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
      change f.1.1.coeff ν =
        (∑ i : ι, Geometry.Engine.formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O O') (comp i) *
          FormalRingQ0Lat.constHom O' (b i)).1.1.coeff ν
      rw [coeff_finset_sum]
      have hterm (i : ι) :
          (Geometry.Engine.formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O O') (comp i) *
            FormalRingQ0Lat.constHom O' (b i)).1.1.coeff ν =
          (b.repr (f.1.1.coeff ν) i) • b i := by
        rw [mul_comm, coeff_constHom_mul]
        change b i * algebraMap O O' (b.repr (f.1.1.coeff ν) i) = _
        rw [mul_comm, Algebra.smul_def]
      simp_rw [hterm]
      exact (b.sum_repr (f.1.1.coeff ν)).symm
    rw [hf_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  exact (Algebra.IsIntegral.of_finite T T').isIntegral

end UnitAndLatticeBase

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
