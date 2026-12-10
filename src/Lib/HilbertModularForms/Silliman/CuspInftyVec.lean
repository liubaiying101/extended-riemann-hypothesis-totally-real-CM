module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Silliman.ConductorConverse
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar

/-!
# Canonical `R`-Valued `C_∞(𝔫, 𝔫)` Character Vector and `ordProjForms` Congruence on `W₁`
-/
@[expose] public section
noncomputable section
namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix nonZeroDivisors NumberField

/-! ### 1. Explicit `R`-valued `C_∞(𝔫, 𝔫)` character vector -/

section CuspInftyCharVec

variable {F : Type} [Field F] [NumberField F]

private theorem invCol_cuspRepToGL (P : PolarizationData F) (𝒜 : CuspRep F)
    (v : HeightOneSpectrum (𝓞 F)) :
    invCol (cuspRepToGL P 𝒜) 0 v =
        (((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * algebraMap F (v.adicCompletion F) 𝒜.a ∧
    invCol (cuspRepToGL P 𝒜) 1 v = algebraMap F (v.adicCompletion F) 𝒜.c := by
  have hcomp_inv : (componentRep P 𝒜.cl)⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 := by
    apply inv_eq_of_mul_eq_one_right
    simp only [componentRep, diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
    ext i; fin_cases i <;> simp
  have hinv : (cuspRepToGL P 𝒜)⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 * diagEmb 𝒜.mat := by
    rw [cuspRepToGL, mul_inv_rev, hcomp_inv, ← map_inv, inv_inv]
  constructor
  · change ((↑(cuspRepToGL P 𝒜)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v = _
    rw [hinv]; simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.a]; left; rfl
  · change ((↑(cuspRepToGL P 𝒜)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = _
    rw [hinv]; simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.c]; rfl

theorem cuspRep_a_ne_zero_of_CInfty (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰}
    (h𝔫 : 𝔫 ≠ 1) {𝒜 : CuspRep F} (hC : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔫 𝔫) : 𝒜.a ≠ 0 := by
  have hex : ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 := by
    by_contra hall; push Not at hall; exact h𝔫 (ideal0_eq_one_of_forall_not_dvd hall)
  obtain ⟨v, hv⟩ := hex
  have hinf := hC v; rw [min_self] at hinf
  have hpos := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)
  have hlt1 : WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) < 1 :=
    WithZero.exp_lt_one_iff.mpr (by omega)
  intro ha0
  have h00 : invCol (cuspRepToGL P 𝒜) 0 v = 0 := by
    rw [(invCol_cuspRepToGL P 𝒜 v).1, ha0, map_zero, mul_zero]
  rw [h00, map_zero, max_eq_right zero_le] at hinf
  have h1ne : invCol (cuspRepToGL P 𝒜) 1 v ≠ 0 := fun h10 ↦ by
    have hdet0 : ((↑(cuspRepToGL P 𝒜)⁻¹.det : 𝔸ᶠ[𝓞 F, F]) v) = 0 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      change invCol (cuspRepToGL P 𝒜) 0 v * _ - _ * invCol (cuspRepToGL P 𝒜) 1 v = 0
      simp [h00, h10]
    exact coe_units_apply_ne_zero (cuspRepToGL P 𝒜)⁻¹.det v hdet0
  exact not_lt.mpr hinf (by simpa using mul_lt_mul_of_pos_right hlt1 (Valued.v.pos_iff.mpr h1ne))

theorem cuspA_mem_idealsPrimeTo_of_CInfty (P : PolarizationData F) {𝔠 𝔫 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔠.1 ∣ 𝔫.1) {𝒜 : CuspRep F} (hC : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔫 𝔫) (ha0 : 𝒜.a ≠ 0) :
    toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜.a ha0) * (cuspB P 𝒜)⁻¹ ∈
      idealsPrimeTo (narrowRayModulus 𝔠) := by
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜.a ha0) * (cuspB P 𝒜)⁻¹
  have hI_val : (I : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    simp [I, Units.val_mul, coe_toPrincipalIdeal]
  have hIle1 : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [hI_val]
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
        ≤ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :=
          mul_le_mul_of_nonneg_right le_sup_left zero_le
      _ = 1 := by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let J : Ideal (𝓞 F) := cuspA P 𝒜
  have hJI : (J : FractionalIdeal (𝓞 F)⁰ F) = (I : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.ext fun x ↦ by
      rw [FractionalIdeal.mem_coeIdeal, hI_val]
      refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp (by simpa using hIle1 (hI_val ▸ hx))
      exact ⟨r, show algebraMap (𝓞 F) F r ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a *
          ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) by rwa [hr], hr⟩
  have hJ0 : J ≠ 0 := fun h0 ↦ Units.ne_zero I (by rw [← hJI, h0]; rfl)
  rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro v hv
  rw [← hJI, FractionalIdeal.count_coeIdeal_eq_zero_iff hJ0]; intro hvdvd
  have hv𝔫 : v.asIdeal ∣ 𝔫.1 := ((Modulus.mem_support_iff _ v).mp hv).trans hdiv
  have hpos := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv𝔫)
  have hlt1 : WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) < 1 :=
    WithZero.exp_lt_one_iff.mpr (by omega)
  have hinf := hC v; rw [min_self] at hinf
  have h0ne : invCol (cuspRepToGL P 𝒜) 0 v ≠ 0 := by
    rw [(invCol_cuspRepToGL P 𝒜 v).1]
    exact mul_ne_zero (coe_units_apply_ne_zero (P.ϖ 𝒜.cl)⁻¹ v) ((map_ne_zero _).mpr ha0)
  have hlt_col : Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) < Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) := by
    by_contra hge; have hle := not_lt.mp hge; rw [max_eq_right hle] at hinf
    have h1ne : invCol (cuspRepToGL P 𝒜) 1 v ≠ 0 := fun h10 ↦ by
      rw [h10, map_zero] at hle; exact h0ne (Valued.v.zero_iff.mp (le_antisymm hle zero_le))
    exact not_lt.mpr hinf (by simpa using mul_lt_mul_of_pos_right hlt1 (Valued.v.pos_iff.mpr h1ne))
  have hϖ_ne : ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 := coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v
  have hmul_inv : (((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) = 1 := by
    rw [← FiniteAdeleRing.mul_apply]
    exact congrArg (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x v) (P.ϖ 𝒜.cl).inv_mul
  have hlt_ac : Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) *
      Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v)) < Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a) := by
    rw [(invCol_cuspRepToGL P 𝒜 v).1, (invCol_cuspRepToGL P 𝒜 v).2, map_mul] at hlt_col
    have h1 := mul_lt_mul_of_pos_right hlt_col (Valued.v.pos_iff.mpr hϖ_ne)
    have hval1 : Valued.v ((((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
        Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v)) = 1 := by
      rw [← map_mul, hmul_inv, map_one]
    rw [mul_right_comm, hval1, one_mul] at h1
    exact h1
  have hv_le (r : 𝓞 F) : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) ≤ 1 := by
    have h : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) =
        v.valuation F (algebraMap (𝓞 F) F r) := v.valuedAdicCompletion_eq_valuation' _
    rw [h]; exact v.valuation_le_one r
  have hle_B : ∀ x ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F),
      Valued.v (algebraMap F (v.adicCompletion F) x) ≤
        Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a) := by
    intro x hx
    simp only [cuspB, Units.val_mk0] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]; refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
    · obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp (FractionalIdeal.mem_coeToSubmodule.mp hx₁)
      rw [Algebra.smul_def, map_mul, map_mul]
      exact mul_le_of_le_one_left' (hv_le r)
    · rw [FractionalIdeal.coeToSubmodule_mul] at hx₂
      refine Submodule.mul_induction_on hx₂ (fun y hy z hz ↦ ?_) (fun _ _ hu hv' ↦ by
        rw [map_add]; exact (Valued.v.map_add _ _).trans (max_le hu hv'))
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp (FractionalIdeal.mem_coeToSubmodule.mp hy)
      have hz' : algebraMap F 𝔸ᶠ[𝓞 F, F] z ∈ finiteAdelicIdeal (periodIdeal P 𝒜.cl) :=
        (algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr (FractionalIdeal.mem_coeToSubmodule.mp hz)
      have hzv : Valued.v (algebraMap F (v.adicCompletion F) z) ≤
          Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v)) := by
        have hmem := (mem_finiteAdelicIdeal_iff (P.ϖ 𝒜.cl) (P.toFractionalIdeal_ϖ 𝒜.cl)).mp hz'
        have hv1 : Valued.v ((((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v *
            algebraMap F (v.adicCompletion F) z) ≤ 1 :=
          (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp hmem v)
        have hval1 : Valued.v ((((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
            Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v)) = 1 := by
          rw [← map_mul, hmul_inv, map_one]
        have h2 := mul_le_mul_of_nonneg_right hv1 (Valued.v.pos_iff.mpr hϖ_ne).le
        rwa [map_mul, mul_right_comm, hval1, one_mul, one_mul] at h2
      rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_mul]
      have h1 : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) *
          Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) *
          Valued.v (algebraMap F (v.adicCompletion F) z) ≤
          Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) *
          Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v)) :=
        mul_le_mul' (mul_le_of_le_one_left' (hv_le r)) hzv
      exact h1.trans hlt_ac.le
  have ha_mem : 𝒜.a ∈ ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) :
      FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← hJI]; rintro _ ⟨r, hr, rfl⟩; exact ⟨r, Ideal.le_of_dvd hvdvd hr, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hle (zero_le (a := (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)))
    have hsp : (I : FractionalIdeal (𝓞 F)⁰ F) * (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a := by
      rw [hI_val, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]
    rw [hsp] at hmul; exact hmul (FractionalIdeal.mem_spanSingleton_self _ 𝒜.a)
  have hlt_prod : ∀ y ∈ ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) *
      ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
      Valued.v (algebraMap F (v.adicCompletion F) y) <
        Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a) := fun y hy ↦ by
    refine Submodule.mul_induction_on hy (fun s hs t ht ↦ ?_) (fun _ _ hu hv' ↦ by
      rw [map_add]; exact (Valued.v.map_add _ _).trans_lt (max_lt hu hv'))
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp (FractionalIdeal.mem_coeToSubmodule.mp hs)
    rw [map_mul, map_mul]
    have hrv : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) < 1 := by
      have heq : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) =
          v.valuation F (algebraMap (𝓞 F) F r) :=
        v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 F) F r)
      rw [heq, v.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_dvd r).mpr
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hr))
    exact (mul_le_mul_of_nonneg_left (hle_B t (FractionalIdeal.mem_coeToSubmodule.mp ht)) zero_le).trans_lt
      (by simpa using mul_lt_mul_of_pos_right hrv (Valued.v.pos_iff.mpr ((map_ne_zero _).mpr ha0)))
  exact lt_irrefl _ (hlt_prod 𝒜.a (by rw [← FractionalIdeal.coeToSubmodule_mul]; exact FractionalIdeal.mem_coeToSubmodule.mpr ha_mem))

/-- Explicit `R`-valued vector supported on `CInftySet 𝔫 𝔫`, matching
`deltaCInfty P 𝔫 𝔫 𝒜 * evalSignedChar (rayCharPrimFin ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹` on `ℂ`. -/
def cuspInftyCharVec [NumberField.IsTotallyReal F] (P : PolarizationData F) {𝔠 𝔫 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔠.1 ∣ 𝔫.1) (h𝔫 : 𝔫 ≠ 1) (R : Type*) [CommRing R] (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : R :=
  open Classical in
  if hC : mkAdelicCusp 𝔫 g ∈ CInftySet 𝔫 𝔫 then
    let 𝒜 := cuspRepOfGL P 𝔫 g
    have h𝒜 : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔫 𝔫 := (cuspRepOfGL_toCusp P 𝔫 g).symm ▸ hC
    have ha0 : 𝒜.a ≠ 0 := cuspRep_a_ne_zero_of_CInfty P h𝔫 h𝒜
    have hI := cuspA_mem_idealsPrimeTo_of_CInfty P hdiv h𝒜 ha0
    (∏ w : InfinitePlace F, if 0 < realEmb w 𝒜.a then (1 : R) else -1) *
      (((ψ (rayClassMk (narrowRayModulus 𝔠) ⟨_, hI⟩))⁻¹ : Rˣ) : R)
  else 0

theorem cuspInftyCharVec_map [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔠.1 ∣ 𝔫.1) (h𝔫 : 𝔫 ≠ 1) {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (ψ : NarrowRayClassGroup 𝔠 →* Rˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    f (cuspInftyCharVec P hdiv h𝔫 R ψ g) =
      cuspInftyCharVec P hdiv h𝔫 S ((Units.map f.toMonoidHom).comp ψ) g := by
  classical
  simp only [cuspInftyCharVec]; split_ifs with hC
  · simp [map_mul, map_prod, apply_ite f, Units.coe_map_inv]
  · simp

theorem cuspInftyCharVec_complex [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔠.1 ∣ 𝔫.1) (h𝔫 : 𝔫 ≠ 1) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (hodd : IsTotallyOddChar ψ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    cuspInftyCharVec P hdiv h𝔫 ℂ ψ g =
      deltaCInfty P 𝔫 𝔫 (cuspRepOfGL P 𝔫 g) *
        evalSignedChar (rayCharPrimFin ψ)⁻¹ (cuspRepOfGL P 𝔫 g).a (cuspB P (cuspRepOfGL P 𝔫 g))⁻¹ := by
  classical
  simp only [cuspInftyCharVec, deltaCInfty, cuspRepOfGL_toCusp]
  split_ifs with hC
  · set 𝒜 := cuspRepOfGL P 𝔫 g
    have h𝒜 : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔫 𝔫 := (cuspRepOfGL_toCusp P 𝔫 g).symm ▸ hC
    have ha0 : 𝒜.a ≠ 0 := cuspRep_a_ne_zero_of_CInfty P h𝔫 h𝒜
    have hI := cuspA_mem_idealsPrimeTo_of_CInfty P hdiv h𝒜 ha0
    have hI0 : toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜.a ha0) * (cuspB P 𝒜)⁻¹ ∈
        idealsPrimeTo (narrowRayModulus (finiteConductor0 ψ)) :=
      TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦
        (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI) v
          ((Modulus.mem_support_iff (narrowRayModulus 𝔠) v).mpr
            (((Modulus.mem_support_iff (narrowRayModulus (finiteConductor0 ψ)) v).mp hv).trans
              (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψ)).1))
    rw [one_mul, evalSignedChar, dite_eq_right ha0, charOnFracIdeal, dite_eq_left hI0]
    congr 1
    · refine Fintype.prod_equiv
        (Equiv.subtypeUnivEquiv fun w : InfinitePlace F ↦ IsTotallyReal.isReal w).symm _ _ fun w ↦ ?_
      have hsign : charSign (rayCharPrimFin ψ)⁻¹ ⟨w, IsTotallyReal.isReal w⟩ = 1 := by
        have h1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 ψ))
            (rayCharPrimFin ψ) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ := by
          rw [rayCharPrimFin, HeckeCharacter.ofRayClassCharacter_induced,
            ← HeckeCharacter.ofRayClassCharacter_induced (RayClassCharacter.conductor_dvd ψ),
            RayClassCharacter.induced_primitiveCharacter]
        change (HeckeCharacter.ofRayClassCharacter _ (rayCharPrimFin ψ)⁻¹).infinityType.realParity
          ⟨w, IsTotallyReal.isReal w⟩ = 1
        rw [map_inv, h1, HeckeCharacter.infinityType_inv]
        have := hodd ⟨w, IsTotallyReal.isReal w⟩
        simp only [charSign] at this
        change -(HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ).infinityType.realParity
          ⟨w, IsTotallyReal.isReal w⟩ = 1
        rw [this]; decide
      simp [hsign, ZMod.val_one]
    · have hprim : (rayCharPrimFin ψ) (rayClassMk (narrowRayModulus (finiteConductor0 ψ)) ⟨_, hI0⟩) =
          ψ (rayClassMk (narrowRayModulus 𝔠) ⟨_, hI⟩) := by
        have h1 := RayClassCharacter.induced_primitiveCharacter ψ
        have h2 := congrArg (fun f : RayClassCharacter (narrowRayModulus 𝔠) ↦
          f (rayClassMk (narrowRayModulus 𝔠) ⟨_, hI⟩)) h1
        rw [rayCharPrimFin, RayClassCharacter.induced_apply, classMap_rayClassMk]
        have h3 : RayClassCharacter.induced (RayClassCharacter.conductor_dvd ψ)
            (RayClassCharacter.primitiveCharacter ψ) (rayClassMk (narrowRayModulus 𝔠) ⟨_, hI⟩) =
            (RayClassCharacter.primitiveCharacter ψ)
              (rayClassMk (RayClassCharacter.conductor ψ)
                (TauCeti.NumberFieldArithmetic.idealsAwayInclusion F
                  (Modulus.support_mono (RayClassCharacter.conductor_dvd ψ)) ⟨_, hI⟩)) := by
          rw [RayClassCharacter.induced_apply, classMap_rayClassMk]
        have hsub : TauCeti.NumberFieldArithmetic.idealsAwayInclusion F
            (Modulus.support_mono ((Modulus.dvd_iff (K := F) (𝔪 := RayClassCharacter.conductor ψ)
              (𝔫 := narrowRayModulus (finiteConductor0 ψ))).mpr
                ⟨dvd_rfl, (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψ)).2⟩)) ⟨_, hI0⟩ =
            TauCeti.NumberFieldArithmetic.idealsAwayInclusion F
              (Modulus.support_mono (RayClassCharacter.conductor_dvd ψ)) ⟨_, hI⟩ :=
          Subtype.ext (by simp [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
        rw [hsub, ← h3]; exact h2
      have hprim' : (ψ (rayClassMk (narrowRayModulus 𝔠) ⟨_, hI⟩))⁻¹ =
          ((rayCharPrimFin ψ) (rayClassMk (narrowRayModulus (finiteConductor0 ψ)) ⟨_, hI0⟩))⁻¹ :=
        congrArg Inv.inv hprim.symm
      exact congrArg Units.val hprim'
  · simp

theorem cuspInftyCharVec_complex_levelOne [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : 𝔫 ≠ 1) (ψ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
    (hodd : IsTotallyOddChar ψ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    cuspInftyCharVec P (one_dvd 𝔫.1) h𝔫 ℂ ψ g =
      deltaCInfty P 𝔫 𝔫 (cuspRepOfGL P 𝔫 g) *
        evalSignedChar ψ⁻¹ (cuspRepOfGL P 𝔫 g).a (cuspB P (cuspRepOfGL P 𝔫 g))⁻¹ := by
  classical
  simp only [cuspInftyCharVec, deltaCInfty, cuspRepOfGL_toCusp]
  split_ifs with hC
  · set 𝒜 := cuspRepOfGL P 𝔫 g
    have h𝒜 : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔫 𝔫 := (cuspRepOfGL_toCusp P 𝔫 g).symm ▸ hC
    have ha0 : 𝒜.a ≠ 0 := cuspRep_a_ne_zero_of_CInfty P h𝔫 h𝒜
    have hI := cuspA_mem_idealsPrimeTo_of_CInfty P (𝔠 := (1 : (Ideal (𝓞 F))⁰)) (one_dvd 𝔫.1) h𝒜 ha0
    rw [one_mul, evalSignedChar, dite_eq_right ha0, charOnFracIdeal, dite_eq_left hI]
    congr 1
    refine Fintype.prod_equiv
      (Equiv.subtypeUnivEquiv fun w : InfinitePlace F ↦ IsTotallyReal.isReal w).symm _ _ fun w ↦ ?_
    have hsign : charSign ψ⁻¹ ⟨w, IsTotallyReal.isReal w⟩ = 1 := by
      change (HeckeCharacter.ofRayClassCharacter _ ψ⁻¹).infinityType.realParity
        ⟨w, IsTotallyReal.isReal w⟩ = 1
      rw [map_inv, HeckeCharacter.infinityType_inv]
      have := hodd ⟨w, IsTotallyReal.isReal w⟩; simp only [charSign] at this
      change -(HeckeCharacter.ofRayClassCharacter (narrowRayModulus 1) ψ).infinityType.realParity
        ⟨w, IsTotallyReal.isReal w⟩ = 1
      rw [this]; decide
    simp [hsign, ZMod.val_one]
  · simp

end CuspInftyCharVec

/-! ### 2. `ordProjForms` congruence against `wkCoeff 1 𝔠 T ∅ ψ₀ .one` -/

section OrdProjCong

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- If `F ∈ formsOverChar P k 𝔫 R ψ` satisfies `F ≡ wkCoeff 1 𝔠 T ∅ ψ₀ .one (mod J)` and every
`𝔭 ∈ S` divides `𝔠` (and `𝔫`) with `𝔭 ∉ T`, then `ordProjForms ... S F` satisfies the exact same
congruence modulo `J`. -/
theorem ordProjForms_coeffModEq_wkCoeff_one (P : PolarizationData F) {R : Type} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] [Finite (R ⧸ I)] {k : ℤ} (hk : 1 ≤ k)
    {𝔠 𝔫 : (Ideal (𝓞 F))⁰} {T S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS_𝔫 : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) (hS_𝔠 : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔠.1) (hS_T : ∀ 𝔭 ∈ S, 𝔭 ∉ T)
    (ψ₀ : NarrowRayClassGroup 𝔠 →* Rˣ) (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    [Module.Finite R (formsOverChar P k 𝔫 R ψ)] {J : Ideal R}
    (f : formsOverChar P k 𝔫 R ψ)
    (hcong : QExpansion.CoeffModEq J f.1 (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one))) :
    QExpansion.CoeffModEq J
      (ordProjForms P I hk 𝔫 ψ S hS_𝔫 f).1 (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one)) := by
  classical
  have : IsAdicComplete I (formsOverChar P k 𝔫 R ψ) := isAdicComplete_of_finite I
  have hfinM := finite_quot_pow_smul_top (R := R) (M := formsOverChar P k 𝔫 R ψ) I
  have hstep : ∀ (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ 𝔭 ∈ S', 𝔭.asIdeal ∣ 𝔫.1) → (∀ 𝔭 ∈ S', 𝔭.asIdeal ∣ 𝔠.1) → (∀ 𝔭 ∈ S', 𝔭 ∉ T) →
      ∀ x : QExpansion F R,
      QExpansion.CoeffModEq J x (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one)) →
      QExpansion.CoeffModEq J (heckeQProd k 𝔫 ψ S' x) (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one)) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => intro _ _ _ x h; rw [heckeQProd_empty]; exact h
    | @insert 𝔭 S' h𝔭 ih =>
      intro hS'_𝔫 hS'_𝔠 hS'_T x h
      rw [heckeQProd_insert k 𝔫 ψ h𝔭, mul_apply_eq_comp]
      have h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫.1 := hS'_𝔫 𝔭 (Finset.mem_insert_self 𝔭 S')
      have h𝔭𝔠 : 𝔭.asIdeal ∣ 𝔠.1 := hS'_𝔠 𝔭 (Finset.mem_insert_self 𝔭 S')
      have h𝔭T : 𝔭 ∉ T := hS'_T 𝔭 (Finset.mem_insert_self 𝔭 S')
      have hchar : charOnIdeal ψ 𝔭.asIdeal = 0 := charOnIdeal_eq_zero_of_not_coprime ψ
        (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime h𝔭𝔫)
      have hprev := ih (fun 𝔮 hq ↦ hS'_𝔫 𝔮 (Finset.mem_insert_of_mem hq))
        (fun 𝔮 hq ↦ hS'_𝔠 𝔮 (Finset.mem_insert_of_mem hq))
        (fun 𝔮 hq ↦ hS'_T 𝔮 (Finset.mem_insert_of_mem hq)) x h
      intro 𝔪
      have hwk : wkCoeff 1 𝔠 T ∅ ψ₀ .one (𝔪 * primeIdeal0 𝔭) = wkCoeff 1 𝔠 T ∅ ψ₀ .one 𝔪 := by
        have hu := heckeQ_wkCoeff_U_one 1 𝔠 𝔫 T ∅ ψ₀ ψ h𝔭𝔠 h𝔭𝔫 h𝔭T
          (c := coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one)) rfl 𝔪
        simpa [heckeQ, QExpansion.coeff, coeffQExp, hchar] using hu
      have hprev' := hprev (𝔪 * primeIdeal0 𝔭)
      change ((heckeQProd k 𝔫 ψ S') x).1 (𝔪 * primeIdeal0 𝔭) - wkCoeff 1 𝔠 T ∅ ψ₀ .one (𝔪 * primeIdeal0 𝔭) ∈ J at hprev'
      rw [hwk] at hprev'
      simpa [heckeQ, primeIdeal0, QExpansion.coeff, coeffQExp, hchar] using hprev'
  let M := formsOverChar P k 𝔫 R ψ
  have hM : ∀ c ∈ M, heckeQProd k 𝔫 ψ S c ∈ M := fun c hc ↦
    heckeQProd_mem_formsOverChar P hk hS_𝔫 hc
  let U := LinearMap.restrict (heckeQProd k 𝔫 ψ S) hM
  have hpow : ∀ n : ℕ,
      QExpansion.CoeffModEq J ((U ^ n) f).1 (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one)) := fun n ↦ by
    induction n with
    | zero => exact hcong
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hstep S hS_𝔫 hS_𝔠 hS_T _ ih
  intro 𝔪
  have hhausQ : IsHausdorff I (R ⧸ J) := IsHausdorff.of_le_jacobson I (R ⧸ J) (IsAdicComplete.le_jacobson I)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine hhausQ.haus _ fun r ↦ ?_
  have := hfinM r
  set N := Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M)))
  have hdiff : ordProjForms P I hk 𝔫 ψ S hS_𝔫 f - (U ^ N.factorial) f ∈ (I ^ r • ⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfinM U r) f
    rw [← finIdempotent_eq_pow_factorial (modPowEnd I U r) le_rfl] at h1
    exact h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U r N.factorial) f)
  have h1 : (ordProjForms P I hk 𝔫 ψ S hS_𝔫 f - (U ^ N.factorial) f).1.coeff 𝔪 ∈ I ^ r :=
    Submodule.smul_induction_on hdiff (fun _ ha _ _ ↦ Ideal.mul_mem_right _ (I ^ r) ha)
      (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
  have h2 : ((U ^ N.factorial) f).1.coeff 𝔪 - wkCoeff 1 𝔠 T ∅ ψ₀ .one 𝔪 ∈ J := hpow N.factorial 𝔪
  have hsum : (ordProjForms P I hk 𝔫 ψ S hS_𝔫 f).1.coeff 𝔪 - wkCoeff 1 𝔠 T ∅ ψ₀ .one 𝔪 =
      (ordProjForms P I hk 𝔫 ψ S hS_𝔫 f - (U ^ N.factorial) f).1.coeff 𝔪 +
        (((U ^ N.factorial) f).1.coeff 𝔪 - wkCoeff 1 𝔠 T ∅ ψ₀ .one 𝔪) := by
    simp only [Submodule.coe_sub, QExpansion.coeff, Prod.fst_sub, Pi.sub_apply]; ring
  rw [SModEq.zero, show (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ₀ .one)).coeff 𝔪 = wkCoeff 1 𝔠 T ∅ ψ₀ .one 𝔪 from rfl,
    hsum, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr h2, add_zero]
  simpa using Ideal.mem_sup_left h1

end OrdProjCong

end Lib.HilbertModularForms.Silliman
