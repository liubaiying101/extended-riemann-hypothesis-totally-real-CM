module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
import Mathlib.Tactic.TypeStar

/-!
# Finite-Index Unit-Subgroup Integrality for `FormalRingQ0Lat` (`M2b`)

Proves `isIntegral_formalRingQ0Lat_of_finiteIndex_le`: for `U_sub ≤ U_big ≤ (𝓞 F)ˣ_+` with
`(U_sub.subgroupOf U_big).FiniteIndex`, the canonical inclusion
`FormalRingQ0Lat L M_hi hL_hi U_big hU_big hUL_big R →+* FormalRingQ0Lat L M_hi hL_hi U_sub hU_sub hUL_sub R`
is integral (via the monic elementary-symmetric polynomial `∏_{q : U_big / U_sub} (X - q • f)`).
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section FiniteIndexUnitIntegral

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical inclusion `FormalRingQ0Lat ... U_big R →+* FormalRingQ0Lat ... U_sub R` for `U_sub ≤ U_big`. -/
def formalRingQ0LatOfUnitLe
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] :
    FormalRingQ0Lat L M_hi hL_hi U_big hU_big hUL_big R →+*
      FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big)
        (fun u hu ↦ hUL_big u (hU_le hu)) R where
  toFun f := ⟨⟨f.1.1, fun u ↦ f.1.2 ⟨u.1, hU_le u.2⟩⟩, f.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Ring endomorphism of `FormalRingQ0Lat ... U_sub R` given by `u ∈ U_big`. -/
private def formalRingQ0LatUnitAut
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

/-- **Finite-Index Unit-Subgroup Integrality (`M2b`):**
`FormalRingQ0Lat ... U_sub R` is integral over `FormalRingQ0Lat ... U_big R` whenever
`(U_sub.subgroupOf U_big).FiniteIndex`. -/
theorem isIntegral_formalRingQ0Lat_of_finiteIndex_le
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [(U_sub.subgroupOf U_big).FiniteIndex] (R : Type*) [CommRing R] :
    (formalRingQ0LatOfUnitLe (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le (hU_big := hU_big)
      (hUL_big := hUL_big) R).IsIntegral := by
  let H := U_sub.subgroupOf U_big
  let _ : Finite (U_big ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (U_big ⧸ H) := Fintype.ofFinite _
  let aut := formalRingQ0LatUnitAut (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le
    (hU_big := hU_big) (hUL_big := hUL_big) R
  have haut_mul (u v : U_big) (f) : aut (u * v) f = aut u (aut v f) := by
    apply Subtype.ext; apply Subtype.ext; ext ν
    change f.1.1.coeff (PosSupport.smulUnit (u.1 * v.1)⁻¹ _ ν) =
      f.1.1.coeff (PosSupport.smulUnit v.1⁻¹ _ (PosSupport.smulUnit u.1⁻¹ _ ν))
    congr 1; apply Subtype.ext
    change (((u.1 * v.1)⁻¹ : (𝓞 F)ˣ) : F) * ν.1 =
      ((v.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1)
    rw [mul_inv_rev, Units.val_mul, map_mul, mul_assoc]
  have haut_sub {u : U_big} (hu : u ∈ H) (f) : aut u f = f := by
    apply Subtype.ext; apply Subtype.ext; exact f.1.2 ⟨u.1, hu⟩
  have haut_eq_of_mk {u v : U_big} (h : (QuotientGroup.mk u : U_big ⧸ H) = QuotientGroup.mk v) (f) :
      aut u f = aut v f := by
    have hmem : u⁻¹ * v ∈ H := QuotientGroup.eq.mp h
    have hv : v = u * (u⁻¹ * v) := by group
    rw [hv, haut_mul, haut_sub hmem]
  intro f
  let P : Polynomial _ := ∏ q : U_big ⧸ H, (Polynomial.X - Polynomial.C (aut (Quotient.out q) f))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_eval : Polynomial.eval f P = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : U_big ⧸ H)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : (Quotient.out (1 : U_big ⧸ H)) ∈ H := by
      have heq : QuotientGroup.mk (Quotient.out (1 : U_big ⧸ H)) = (1 : U_big ⧸ H) :=
        Quotient.out_eq _
      exact (QuotientGroup.eq_one_iff _).mp heq
    rw [haut_sub h1, sub_self]
  have hP_inv (u : U_big) : P.map (aut u) = P := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun q _ ↦ QuotientGroup.mk u * q) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun q _ ↦ ⟨(QuotientGroup.mk u)⁻¹ * q, Finset.mem_univ _, mul_inv_cancel_left _ _⟩)
      fun q _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← haut_mul]
    congr 2
    refine haut_eq_of_mk ?_ f
    change QuotientGroup.mk (u * Quotient.out q) = QuotientGroup.mk (Quotient.out (QuotientGroup.mk u * q))
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have hcoeff_inv (k : ℕ) (u : U_big) : FormalQSeries.smulUnit u.1 (hU_big u.2) (P.coeff k).1.1 =
      (P.coeff k).1.1 := by
    have h := congrArg (fun Q ↦ (Q.coeff k).1.1) (hP_inv u)
    rwa [Polynomial.coeff_map] at h
  let incl := formalRingQ0LatOfUnitLe (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le
    (hU_big := hU_big) (hUL_big := hUL_big) R
  let liftC (k : ℕ) : FormalRingQ0Lat L M_hi hL_hi U_big hU_big hUL_big R :=
    ⟨⟨(P.coeff k).1.1, fun u ↦ hcoeff_inv k u⟩, (P.coeff k).2⟩
  let P₀ : Polynomial (FormalRingQ0Lat L M_hi hL_hi U_big hU_big hUL_big R) :=
    ∑ k ∈ P.support, Polynomial.monomial k (liftC k)
  have hP₀_map : P₀.map incl = P := by
    dsimp only [P₀]
    rw [Polynomial.map_sum]
    simp_rw [Polynomial.map_monomial]
    exact P.as_sum_support.symm
  refine ⟨P₀, ?_, ?_⟩
  · have hinj : Function.Injective incl := fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
    have hdeg : P₀.natDegree = P.natDegree := by
      rw [← hP₀_map, Polynomial.natDegree_map_eq_of_injective hinj]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hinj
    rw [map_one, ← Polynomial.coeff_map, hP₀_map]
    exact hP_monic.leadingCoeff
  · rw [Polynomial.eval₂_eq_eval_map, hP₀_map, hP_eval]

end FiniteIndexUnitIntegral

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
