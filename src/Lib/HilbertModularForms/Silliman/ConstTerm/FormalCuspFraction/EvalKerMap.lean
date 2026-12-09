module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
public import TauCeti.RingTheory.AdicCompletion.LocalRing
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Evaluation-Kernel Completion Extension (`EvalKerMap`)

1. `closedCompletedStalkEquiv`, `genericCompletedStalkEquiv`: completed-stalk isos from `hfrac`.
2. `evalStalkHom_ker_map_completion_eq`: under `e_c : Ô_{Y, D.c} ≃+* D.T`,
   `(ker D.evalStalkHom).map ι_c = augIdeal.comap e_c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section EvalKerMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- Closed-point completed-stalk equiv `Ô_{Y, D.c} ≃+* D.T` from `hfrac_closed`. -/
def closedCompletedStalkEquiv [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (hfrac : ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T :=
  have _ : IsDomain (Y.presheaf.stalk D.c) := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).1
  have _ : IsIntegrallyClosed (Y.presheaf.stalk D.c) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm D.c).2
  cuspChartIsoLat_of_isGRing D.ψ D.hinj D.hint hfrac

theorem closedCompletedStalkEquiv_toRingHom [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (hfrac : ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a) :
    (closedCompletedStalkEquiv hnorm D hgring_c hfrac).toRingHom =
      formalRingQ0LatAdicLiftHom D.ψ := rfl

/-- Generic-point completed-stalk equiv `Ô_{Y, D.genericPoint} ≃+* D.TK` from `hfrac_generic`. -/
def genericCompletedStalkEquiv [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    (hgring_η : IsGRing (Y.presheaf.stalk D.genericPoint))
    (hinj_η : Function.Injective D.genericAdicLiftHom)
    (hint_η : D.genericAdicLiftHom.IsIntegral)
    (hfrac_η : ∀ s : D.TK,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint),
        b ≠ 0 ∧ D.genericAdicLiftHom b * s = D.genericAdicLiftHom a) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) ≃+* D.TK :=
  have _ : IsDomain (Y.presheaf.stalk D.genericPoint) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm D.genericPoint).1
  have _ : IsIntegrallyClosed (Y.presheaf.stalk D.genericPoint) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm D.genericPoint).2
  cuspChartIsoLat_of_isGRing_of_field D.genericStalkHom hinj_η hint_η hfrac_η

lemma constCoeffHom_constHom_D (D : FormalCuspChartData (F := F) O' toBase) (o : O') :
    FormalRingQ0Lat.constCoeffHom O' (FormalRingQ0Lat.constHom O' o : D.T) = o := by
  classical
  change (if PosSupport.zero D.M_hi = PosSupport.zero D.M_hi then o else 0) = o; simp

def baseSectionStalkHom (D : FormalCuspChartData (F := F) O' toBase) :
    O' →+* Y.presheaf.stalk D.c :=
  (Y.presheaf.germ ⊤ D.c trivial).hom.comp
    (toBase.appTop.hom.comp (Scheme.ΓSpecIso (.of O')).inv.hom)

lemma evalStalkHom_baseSection (D : FormalCuspChartData (F := F) O' toBase) (o : O') :
    D.evalStalkHom (baseSectionStalkHom D o) = o := by
  change FormalRingQ0Lat.constCoeffHom O' (D.ψ (Y.presheaf.germ ⊤ D.c trivial
    (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o)))) = o
  rw [D.hϖ_compat, constCoeffHom_constHom_D]

lemma isLocalHom_baseSection (D : FormalCuspChartData (F := F) O' toBase) :
    IsLocalHom (baseSectionStalkHom D) := by
  refine ⟨fun o ho ↦ ?_⟩
  have hu : IsUnit (D.evalStalkHom (baseSectionStalkHom D o)) := ho.map D.evalStalkHom
  rwa [evalStalkHom_baseSection] at hu

lemma isLocalHom_of_map_le {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (f : A →+* B) (hle : (maximalIdeal A).map f ≤ maximalIdeal B) :
    IsLocalHom f :=
  ⟨fun _ ha ↦ by_contra fun hna ↦ notMem_maximalIdeal.mpr ha
    (hle (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr hna)))⟩

/-- Under `e_c : Ô_{Y, D.c} ≃+* D.T`, the extension of `ker D.evalStalkHom` to `Ô_{Y, D.c}`
equals `e_c⁻¹(FormalRingQ0Lat.augIdeal O')`. -/
theorem evalStalkHom_ker_map_completion_eq (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    let R_c := Y.presheaf.stalk D.c
    let R_hat := AdicCompletion (maximalIdeal R_c) R_c
    let ι_c : R_c →+* R_hat := algebraMap R_c R_hat
    (RingHom.ker D.evalStalkHom).map ι_c =
      (FormalRingQ0Lat.augIdeal O').comap e_c.toRingHom := by
  intro R_c R_hat ι_c
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing R_hat := isNoetherianRing_of_ringEquiv D.T e_c.symm
  have _ : IsLocalRing R_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_hat : maximalIdeal R_hat = (maximalIdeal R_c).map ι_c :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap]
    change e_c (AdicCompletion.of (maximalIdeal R_c) R_c r) ∈ FormalRingQ0Lat.augIdeal O'
    rw [he_c]
    exact RingHom.mem_ker.mp hr
  · intro x hx
    let K := (RingHom.ker D.evalStalkHom).map ι_c
    let M := R_hat ⧸ K
    have _ : Module.Finite R_hat M := Module.Finite.of_surjective
      ((Submodule.mkQ K).restrictScalars R_hat) Ideal.Quotient.mk_surjective
    have hq_zero : Ideal.Quotient.mk K x = 0 := by
      refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R_hat)).mpr fun n ↦ ?_
      obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
        (IsNoetherian.noetherian (maximalIdeal R_c)) n x
      have hxr_pow : x - ι_c r ∈ maximalIdeal R_hat ^ n := by
        rwa [hmax_hat, ← Ideal.map_pow]
      have hmax_map : (maximalIdeal R_hat).map e_c.toRingHom = maximalIdeal D.T := by
        apply le_antisymm
        · refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ ?_
          rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          exact (mem_maximalIdeal _).mp hy
            (show IsUnit y from e_c.symm_apply_apply y ▸ hu.map e_c.symm.toRingHom)
        · intro t ht
          rw [show t = e_c (e_c.symm t) from (e_c.apply_symm_apply t).symm]
          refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr fun hu ↦ ?_)
          exact (mem_maximalIdeal _).mp ht
            (show IsUnit t from e_c.apply_symm_apply t ▸ hu.map e_c.toRingHom)
      have he_pow : e_c x - D.ψ r ∈ maximalIdeal D.T ^ n := by
        have hm := Ideal.mem_map_of_mem e_c.toRingHom hxr_pow
        rw [Ideal.map_pow, hmax_map, map_sub,
          show ι_c r = AdicCompletion.of (maximalIdeal R_c) R_c r from rfl,
          show e_c.toRingHom x = e_c x from rfl,
          show e_c.toRingHom (AdicCompletion.of _ _ r) = D.ψ r from he_c r] at hm
        exact hm
      have hcc_le : (maximalIdeal D.T).map (FormalRingQ0Lat.constCoeffHom O') ≤ maximalIdeal O' := by
        refine Ideal.map_le_iff_le_comap.mpr fun t ht ↦ ?_
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (mem_maximalIdeal _).mp ht ((isUnit_iff_constCoeff_formalRingQ0Lat t).mpr hu)
      have heval_pow : D.evalStalkHom r ∈ maximalIdeal O' ^ n := by
        have hm := Ideal.mem_map_of_mem (FormalRingQ0Lat.constCoeffHom O') he_pow
        have hle_n : (maximalIdeal D.T ^ n).map (FormalRingQ0Lat.constCoeffHom O') ≤
            maximalIdeal O' ^ n := by
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono hcc_le n
        have hm' : FormalRingQ0Lat.constCoeffHom O' (e_c x) - D.evalStalkHom r ∈
            maximalIdeal O' ^ n := by
          change FormalRingQ0Lat.constCoeffHom O' (e_c x) -
            FormalRingQ0Lat.constCoeffHom O' (D.ψ r) ∈ maximalIdeal O' ^ n
          rw [← map_sub]
          exact hle_n hm
        have h0 : FormalRingQ0Lat.constCoeffHom O' (e_c x) = 0 := hx
        rw [h0, zero_sub] at hm'
        simpa using (maximalIdeal O' ^ n).neg_mem hm'
      have _ : IsLocalHom (baseSectionStalkHom D) := isLocalHom_baseSection D
      have hsec_max : (maximalIdeal O').map (baseSectionStalkHom D) ≤ maximalIdeal R_c :=
        Ideal.map_le_iff_le_comap.mpr fun o ho ↦ (mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp ho (isUnit_of_map_unit (baseSectionStalkHom D) o hu)
      have hsec_pow : ι_c (baseSectionStalkHom D (D.evalStalkHom r)) ∈ maximalIdeal R_hat ^ n := by
        have hm : baseSectionStalkHom D (D.evalStalkHom r) ∈ maximalIdeal R_c ^ n := by
          have := Ideal.mem_map_of_mem (baseSectionStalkHom D) heval_pow
          rw [Ideal.map_pow] at this
          exact (Ideal.pow_right_mono hsec_max n) this
        have hm2 := Ideal.mem_map_of_mem ι_c hm
        rwa [Ideal.map_pow, ← hmax_hat] at hm2
      have hr_ker : r - baseSectionStalkHom D (D.evalStalkHom r) ∈ RingHom.ker D.evalStalkHom := by
        rw [RingHom.mem_ker, map_sub, evalStalkHom_baseSection, sub_self]
      have hsplit : x = ι_c (r - baseSectionStalkHom D (D.evalStalkHom r)) +
          ((x - ι_c r) + ι_c (baseSectionStalkHom D (D.evalStalkHom r))) := by
        rw [map_sub]; ring
      let w := (x - ι_c r) + ι_c (baseSectionStalkHom D (D.evalStalkHom r))
      have hw : w ∈ maximalIdeal R_hat ^ n := (maximalIdeal R_hat ^ n).add_mem hxr_pow hsec_pow
      have hmk_eq : Ideal.Quotient.mk K x = Ideal.Quotient.mk K w := by
        conv_lhs => rw [hsplit]
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr_ker), zero_add]
      rw [SModEq.zero, hmk_eq, show (Ideal.Quotient.mk K w : M) = w • (1 : M) from
        ((Algebra.smul_def w (1 : M)).trans (mul_one _)).symm]
      exact Submodule.smul_mem_smul hw Submodule.mem_top
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq_zero

end EvalKerMap

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
