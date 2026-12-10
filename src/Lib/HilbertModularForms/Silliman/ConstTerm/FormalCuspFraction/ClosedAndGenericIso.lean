module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.FlatLocalCompletion
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericLocMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap

/-!
# Closed-to-Generic Completed-Stalk Equiv (`ClosedAndGenericIso`)

1. `genericAdicLiftHom_surjective_of_closedEquiv`: surjectivity of `D.genericAdicLiftHom` from
   any closed-point completed-stalk equiv `e_c : Ô_{Y, D.c} ≃+* D.T` matching `D.ψ`.
2. `genericCompletedStalkEquiv_of_closedEquiv`: derives `Ô_{Y, D.genericPoint} ≃+* D.TK` from `e_c`.
3. `hfrac_generic_of_hfrac_closed`: proves `hfrac_closed → (hinj_η ∧ hint_η ∧ hfrac_η)` on
   `D : FormalCuspChartData O' toBase` in all characteristics (`p = 2` included).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField Order TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section ClosedToGeneric

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

theorem genericAdicLiftHom_surjective_of_closedEquiv (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    Function.Surjective D.genericAdicLiftHom := by
  let R_η := Y.presheaf.stalk D.genericPoint
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let T_loc := Localization.AtPrime I_aug
  obtain ⟨g_loc, hg_flat, hg_max, hg_res, hcomp⟩ :=
    augLoc_to_generic_data hg hnorm D hL_ne e_c he_c
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  have _ : IsLocalHom g_loc := isLocalHom_of_map_le g_loc hg_max.le
  let e_comp := adicCompletionEquiv_of_flat_isLocalHom g_loc hg_flat hg_max hg_res
  let _ : IsAdicComplete (maximalIdeal D.TK) D.TK :=
    isAdicComplete_maximalIdeal_formalRingQ0Lat_field hg hL_ne (FractionRing O')
      (hL := D.hL) (hU := D.hU) (hUL := D.hUL)
  have hle_loc : (maximalIdeal T_loc).map (augLocIota D) ≤ maximalIdeal D.TK := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O'),
      RingHom.comp_apply, augLocIota, IsLocalization.lift_eq]
    change algebraMap O' (FractionRing O') (FormalRingQ0Lat.constCoeffHom O' a) = 0
    rw [show FormalRingQ0Lat.constCoeffHom O' a = 0 from ha, map_zero]
  let lift_loc := adicCompletionLiftHom (maximalIdeal T_loc) (maximalIdeal D.TK) (augLocIota D) hle_loc
  have hlift_surj : Function.Surjective lift_loc :=
    formalRingQ0Lat_locCompletion_surjective hg hL_ne O' (hL := D.hL) (hU := D.hU) (hUL := D.hUL)
  let φ_comp : AdicCompletion (maximalIdeal R_η) R_η →+* D.TK := lift_loc.comp e_comp.toRingHom
  have hφ_surj : Function.Surjective φ_comp := hlift_surj.comp e_comp.surjective
  have hφ_of (r : R_η) : φ_comp (AdicCompletion.of (maximalIdeal R_η) R_η r) =
      D.genericStalkHom r := by
    dsimp only [φ_comp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, lift_loc,
      e_comp]
    rw [adicCompletionEquiv_of_flat_isLocalHom_of, adicCompletionLiftHom_of]
    exact RingHom.congr_fun hcomp r
  have hφ_eq : φ_comp = D.genericAdicLiftHom := by
    let _ := isAdicComplete_maximalIdeal_of_field (FractionRing O')
    refine adicCompletion_hom_eq_of_of_eq φ_comp D.genericAdicLiftHom (fun m hm ↦ ?_)
      (fun m hm ↦ ?_) (fun r ↦ (hφ_of r).trans (by
        rw [FormalCuspChartData.genericAdicLiftHom, formalRingQ0LatAdicLiftHomOfField,
          formalRingQ0LatAdicLiftHom_of]))
    · rw [hφ_of]; exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hm (isUnit_of_map_unit D.genericStalkHom m hu)
    · rw [FormalCuspChartData.genericAdicLiftHom, formalRingQ0LatAdicLiftHomOfField,
        formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hm (isUnit_of_map_unit D.genericStalkHom m hu)
  exact hφ_eq ▸ hφ_surj

/-- Generic-point completed-stalk equiv `Ô_{Y, D.genericPoint} ≃+* D.TK` deduced directly from a
closed-point completed-stalk equiv `e_c : Ô_{Y, D.c} ≃+* D.T` (in ALL characteristics). -/
def genericCompletedStalkEquiv_of_closedEquiv (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_η : IsGRing (Y.presheaf.stalk D.genericPoint))
    (hdim_c : ringKrullDim (Y.presheaf.stalk D.c) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) ≃+* D.TK := by
  let R_η := Y.presheaf.stalk D.genericPoint
  have _ : IsDomain (Y.presheaf.stalk D.c) := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).1
  have _ : IsDomain R_η := (isNormalScheme_iff_forall_stalk.mp hnorm D.genericPoint).1
  have _ : IsIntegrallyClosed R_η := (isNormalScheme_iff_forall_stalk.mp hnorm D.genericPoint).2
  have _ : IsDomain (AdicCompletion (maximalIdeal R_η) R_η) :=
    (isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_η)).1
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  have hgen_surj : Function.Surjective D.genericAdicLiftHom :=
    genericAdicLiftHom_surjective_of_closedEquiv hg hnorm D hL_ne e_c he_c
  have hdim_η : ringKrullDim (AdicCompletion (maximalIdeal R_η) R_η) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) := by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq le_rfl]
    exact D.ringKrullDim_genericStalk_le hdim_c
  have hdim_TK : (Module.finrank ℚ F : WithBot ℕ∞) ≤ ringKrullDim D.TK := by
    have hfin := finrank_le_ringKrullDim_localization_augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (A := FractionRing O') hg hL_ne
    let I_aug_K := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O')
    let _ : I_aug_K.IsPrime := isPrime_augIdeal_of_isDomain (FractionRing O')
    have hK_aug : I_aug_K = maximalIdeal D.TK :=
      (maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O')).symm
    let e_TK : D.TK ≃+* Localization.AtPrime I_aug_K :=
      (IsLocalization.atUnits D.TK I_aug_K.primeCompl (S := Localization.AtPrime I_aug_K)
        fun _ hs ↦ IsLocalRing.notMem_maximalIdeal.mp (hK_aug ▸ hs)).toRingEquiv
    exact hfin.trans (le_of_eq (ringKrullDim_eq_of_ringEquiv e_TK).symm)
  exact ringEquiv_of_surjective_of_krullDim_le D.genericAdicLiftHom hgen_surj hdim_η hdim_TK

/-- `hfrac_closed → hfrac_generic` on `D : FormalCuspChartData O' toBase`: from `hfrac` at the
closed cusp point `D.c`, deduce `hinj`, `hint`, `hfrac`, and `Ô_{Y, D.genericPoint} ≃+* D.TK`
at the generic boundary point `D.genericPoint`. -/
theorem hfrac_generic_of_hfrac_closed (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (hgring_η : IsGRing (Y.presheaf.stalk D.genericPoint))
    (hdim_c : ringKrullDim (Y.presheaf.stalk D.c) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1)
    (hfrac_c : ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a) :
    Function.Injective D.genericAdicLiftHom ∧
      D.genericAdicLiftHom.IsIntegral ∧
      (∀ s : D.TK,
        ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
          (Y.presheaf.stalk D.genericPoint),
          b ≠ 0 ∧ D.genericAdicLiftHom b * s = D.genericAdicLiftHom a) := by
  let e_c := closedCompletedStalkEquiv hnorm D hgring_c hfrac_c
  let e_η := genericCompletedStalkEquiv_of_closedEquiv hg hnorm D hL_ne hgring_η hdim_c e_c
    fun r ↦ formalRingQ0LatAdicLiftHom_of D.ψ r
  have he_η_eq : e_η.toRingHom = D.genericAdicLiftHom := RingHom.ext fun _ ↦ rfl
  refine ⟨he_η_eq ▸ e_η.injective, ?_, fun s ↦ ⟨e_η.symm s, 1, one_ne_zero, by
    rw [map_one, one_mul]
    exact ((congrArg (fun f : _ →+* D.TK ↦ f (e_η.symm s)) he_η_eq.symm).trans
      (e_η.apply_symm_apply s)).symm⟩⟩
  rw [← he_η_eq]
  exact RingHom.isIntegral_of_surjective _ e_η.surjective

end ClosedToGeneric

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
