module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteIndexUnitIntegral
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionMvPowerSeries
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalUnique
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivision
import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Tactic.TypeStar

/-!
# Adic Uniqueness and Unit-Subgroup Norm-Division Integrality (`M2b`)

1. `adicCompletion_hom_eq_of_of_eq`: two ring homs `AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat ... O`
   from a Noetherian local ring `R` sending `maximalIdeal R` into `maximalIdeal (FormalRingQ0Lat ... O)`
   and agreeing on `AdicCompletion.of _ R` are equal.
2. `formalQSeriesOfLe_smulUnit`: `formalQSeriesOfLe` commutes with `FormalQSeries.smulUnit`.
3. `isIntegral_of_normDivisionSystem_unitLe`: finite-index unit-subgroup integrality lift from a
   `NormDivisionSystem` over `U_big` to `FormalRingQ0Lat ... U_sub`.
-/

@[expose] public section
noncomputable section

open IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section AdicUnique

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Uniqueness of continuous homs `AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat ... O`. -/
theorem adicCompletion_hom_eq_of_of_eq
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R O : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (F₁ F₂ : AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (h1 : let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL) (R := O)
      ∀ m ∈ maximalIdeal R, F₁ (AdicCompletion.of (maximalIdeal R) R m) ∈ maximalIdeal _)
    (h2 : let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL) (R := O)
      ∀ m ∈ maximalIdeal R, F₂ (AdicCompletion.of (maximalIdeal R) R m) ∈ maximalIdeal _)
    (hof : ∀ r : R, F₁ (AdicCompletion.of (maximalIdeal R) R r) = F₂ (AdicCompletion.of (maximalIdeal R) R r)) :
    F₁ = F₂ := by
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL) (R := O)
  let σ := Fin (Fintype.card (InfinitePlace F))
  let _ := isAdicComplete_maximalIdeal_mvPowerSeries (σ := σ) (O := O)
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O
  let emb : T →+* MvPowerSeries σ O := B.embedSeriesHom.comp ((FormalRingQ0 M_hi U hU O).subtype.comp T.subtype)
  have h0 : B.natCoord (PosSupport.zero M_hi).1 = 0 := by
    ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord]
  have hemb_max (t : T) (ht : t ∈ maximalIdeal T) : emb t ∈ maximalIdeal (MvPowerSeries σ O) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    change ¬ IsUnit (B.embedSeries t.1.1 0); rw [← h0, B.embedSeries_natCoord]
    exact (isUnit_iff_constCoeff_formalRingQ0Lat t).not.mp ((mem_maximalIdeal _).mp ht)
  have hmap_pow (G : AdicCompletion (maximalIdeal R) R →+* T)
      (hG : ∀ m ∈ maximalIdeal R, G (AdicCompletion.of (maximalIdeal R) R m) ∈ maximalIdeal T)
      (n : ℕ) (z : AdicCompletion (maximalIdeal R) R)
      (hz : z ∈ ((maximalIdeal R ^ n) • ⊤ : Submodule R (AdicCompletion (maximalIdeal R) R))) :
      emb (G z) ∈ maximalIdeal (MvPowerSeries σ O) ^ n := by
    let eG : AdicCompletion (maximalIdeal R) R →+* MvPowerSeries σ O := emb.comp G
    change eG z ∈ _
    refine Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add eG]; exact Ideal.add_mem _ h₁ h₂)
    have hsm : a • w = algebraMap R (AdicCompletion (maximalIdeal R) R) a * w := rfl
    rw [hsm, map_mul eG]
    have ha_pow : eG (algebraMap R (AdicCompletion (maximalIdeal R) R) a) ∈ maximalIdeal (MvPowerSeries σ O) ^ n := by
      have hm := Ideal.mem_map_of_mem (eG.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))) ha
      rw [Ideal.map_pow] at hm
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun m hm' ↦ by
        rw [Ideal.mem_comap]; exact hemb_max _ (hG m hm')) n hm
    exact Ideal.mul_mem_right _ _ ha_pow
  ext x
  suffices h : emb (F₁ x) = emb (F₂ x) from
    congrArg (fun s : FormalQSeries F M_hi O ↦ s.coeff _) (B.embedSeriesHom_injective h)
  refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal (MvPowerSeries σ O)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hx_ker : x - AdicCompletion.of (maximalIdeal R) R r ∈
      LinearMap.ker (AdicCompletion.eval (maximalIdeal R) R n) := by
    rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_apply, AdicCompletion.eval_apply]
    change x.val n - Submodule.Quotient.mk r = 0; rw [hr, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal R).fg_of_isNoetherianRing] at hx_ker
  have hsub : emb (F₁ x) - emb (F₂ x) =
      emb (F₁ (x - AdicCompletion.of (maximalIdeal R) R r)) - emb (F₂ (x - AdicCompletion.of (maximalIdeal R) R r)) := by
    rw [map_sub F₁, map_sub F₂, map_sub emb, map_sub emb, hof r]; ring
  rw [hsub]
  exact Ideal.sub_mem _ (hmap_pow F₁ h1 n _ hx_ker) (hmap_pow F₂ h2 n _ hx_ker)

theorem formalQSeriesOfLe_smulUnit {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R : Type*} [CommRing R]
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (f : FormalQSeries F M₁ R) :
    FormalQSeries.smulUnit u hu (formalQSeriesOfLe hle R f) =
      formalQSeriesOfLe hle R (FormalQSeries.smulUnit u hu f) := by
  ext ν; dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hiff : (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν).1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    constructor
    · intro h
      have h' := Submodule.smul_mem (M₁ : Submodule (𝓞 F) F) (u : 𝓞 F) h
      change ((u : (𝓞 F)ˣ) : F) * (((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1) ∈ _ at h'
      rwa [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul] at h'
    · intro h; exact Submodule.smul_mem (M₁ : Submodule (𝓞 F) F) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) h
  change (if h : (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν).1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
      f.coeff _ else 0) = if h : _ then f.coeff _ else 0
  by_cases hν : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
  · rw [dite_eq_left (hiff.mpr hν), dite_eq_left hν]; rfl
  · rw [dite_eq_right (fun h ↦ hν (hiff.mp h)), dite_eq_right hν]

theorem isIntegral_of_normDivisionSystem_unitLe
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub U_big : Subgroup (𝓞 F)ˣ} (hU_le : U_sub ≤ U_big)
    {hU_big : U_big ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_big : ∀ u ∈ U_big, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [U_big.FiniteIndex] [(U_sub.subgroupOf U_big).FiniteIndex]
    {O A : Type*} [CommRing O] [CommRing A] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U_big hU_big hUL_big O K)
    (J : Ideal A) [IsAdicComplete J A]
    (ψ : A →+* FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big) (fun u hu ↦ hUL_big u (hU_le hu)) O)
    (cA : O →+* A) (hcA : ψ.comp cA = FormalRingQ0Lat.constHom O)
    (x : Fin K → A) (hx : ∀ j, x j ∈ J)
    (hψx : ∀ j, ψ (x j) = formalRingQ0LatOfUnitLe hU_le O (S.y j)) :
    ψ.IsIntegral := by
  let incl_U := formalRingQ0LatOfUnitLe (L := L) (M_hi := M_hi) (hL_hi := hL_hi) hU_le (hU_big := hU_big) (hUL_big := hUL_big) O
  let Φ_mv : MvPowerSeries (Fin K) O →+* A := adicCompleteMvPowerSeriesHom J cA x hx
  let y' := fun j ↦ incl_U (S.y j)
  have hcomp_eq : ψ.comp Φ_mv = incl_U.comp (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero) := by
    have h1 := mvPowerSeriesEvalLat_unique y' S.coeff_zero_eq_zero (ψ.comp Φ_mv)
      (fun r₀ ↦ by rw [RingHom.comp_apply, adicCompleteMvPowerSeriesHom_C, ← RingHom.comp_apply, hcA])
      (fun j ↦ by rw [RingHom.comp_apply, adicCompleteMvPowerSeriesHom_X, hψx j])
    have h2 := mvPowerSeriesEvalLat_unique y' S.coeff_zero_eq_zero (incl_U.comp (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero))
      (fun r₀ ↦ congrArg incl_U (mvPowerSeriesEvalLat_C S.y S.coeff_zero_eq_zero r₀))
      (fun j ↦ congrArg incl_U (mvPowerSeriesEvalLat_X S.y S.coeff_zero_eq_zero j))
    exact h1.trans h2.symm
  have hint_nd : (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).IsIntegral := by
    let _ := (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
    have _ := moduleFinite_of_normDivisionSystem S; exact (Algebra.IsIntegral.of_finite _ _).isIntegral
  have hint_U : incl_U.IsIntegral := isIntegral_formalRingQ0Lat_of_finiteIndex_le hU_le O
  have hint_comp : (ψ.comp Φ_mv).IsIntegral := hcomp_eq ▸ RingHom.IsIntegral.trans _ _ hint_nd hint_U
  let T := FormalRingQ0Lat L M_hi hL_hi U_sub (hU_le.trans hU_big) (fun u hu ↦ hUL_big u (hU_le hu)) O
  let _ : Algebra (MvPowerSeries (Fin K) O) A := Φ_mv.toAlgebra
  let _ : Algebra A T := ψ.toAlgebra
  let _ : Algebra (MvPowerSeries (Fin K) O) T := (ψ.comp Φ_mv).toAlgebra
  have _ : IsScalarTower (MvPowerSeries (Fin K) O) A T := .of_algebraMap_eq fun _ ↦ rfl
  exact fun q ↦ IsIntegral.tower_top (R := MvPowerSeries (Fin K) O) (A := A) (hint_comp q)

end AdicUnique
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
