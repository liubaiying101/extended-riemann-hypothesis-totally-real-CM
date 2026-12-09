module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QuadCMChar
import Lib.DeligneRibet.Bridge
import Lib.HilbertModularForms.Eisenstein.Analytic.ConstTermBasic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Bounded-Denominator Unconditional Eisenstein Shifting Forms (`ShiftFormBdd`)

Strengthens M2's `exists_eisensteinShiftOne` and `exists_eisensteinShiftOdd` by explicitly exposing
a nonzero integer `d_H : ℤ` clearing all coefficients of `qH : QExpansion F ℚ` into `ℤ`
(immediate from the integrality of `eisNonconst` for quadratic characters and `d_H = scale.den`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section BoundedShiftForms

variable {F : Type} [Field F] [NumberField F]

private lemma heckeLContinued_congr' {χ₁ χ₂ : NumberField.HeckeCharacter (𝓞 F) F}
    (h₁ : HeckeCharacterIsFiniteOrder χ₁) (h₂ : HeckeCharacterIsFiniteOrder χ₂)
    (h : χ₁ = χ₂) (s : ℂ) :
    New.Tower.heckeLContinued χ₁ h₁ s = New.Tower.heckeLContinued χ₂ h₂ s := by
  cases h; rfl

private lemma rayCharToMathlibHecke_isUnramifiedAt_of_not_dvd' {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔠.1) :
    (rayCharToMathlibHecke ψ).IsUnramifiedAt v := by
  rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]; intro u
  let u' : (v.adicCompletion F)ˣ := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
  have hu1 : Valued.v (u' : v.adicCompletion F) = 1 := le_antisymm
    ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp u.1.2)
    (by have h := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp u⁻¹.1.2
        have hinv : ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletion F) = (u'⁻¹ : (v.adicCompletion F)ˣ) := rfl
        rw [hinv, Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (Valued.v.pos_iff.mpr u'.ne_zero)] at h; exact h)
  have hvexp : (narrowRayModulus 𝔠).exponent v = 0 :=
    not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp
      (fun h ↦ hv ((Modulus.mem_support_iff (narrowRayModulus 𝔠) v).mp h)))
  have hu_filt : u' ∈ TauCeti.unitFiltration (v.adicCompletion F) ((narrowRayModulus 𝔠).exponent v) := by
    rw [hvexp, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
    exact ⟨hu1, by simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hu1.le (map_one _).le)⟩
  have hmem : QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u') ∈ raySubgroup (narrowRayModulus 𝔠) :=
    mem_raySubgroup_iff.mpr ⟨_, ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr hu_filt, rfl⟩
  rw [← ker_rayClassQuotient] at hmem
  simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
    NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply, MulChar.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with hx
  · rw [show hx.unit = u' from Units.ext rfl]
    change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ
      (QuotientGroup.mk' _ (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u')) : ℂˣ) : ℂ) = 1
    rw [HeckeCharacter.ofRayClassCharacter_apply, MonoidHom.mem_ker.mp hmem, map_one, Units.val_one]
  · exact absurd u'.isUnit hx

private lemma exists_int_eisNonconst_quad {k : ℤ} {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hsq : ∀ a, ψ a ^ 2 = 1) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ n : ℤ, (n : ℂ) = eisNonconst k 1 𝔠 (1 : NarrowRayClassGroup 1 →* ℂˣ) ψ 𝔪 := by
  have hc1 (a : Ideal (𝓞 F)) : ∃ n : ℤ,
      (n : ℂ) = charOnIdeal (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) a := by
    by_cases ha : a ∈ integralIdealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))
    · exact ⟨1, by simp [charOnIdeal, ha]⟩
    · exact ⟨0, by simp [charOnIdeal, ha]⟩
  have hc2 (a : Ideal (𝓞 F)) : ∃ n : ℤ, (n : ℂ) = charOnIdeal ψ a := by
    by_cases ha : a ∈ integralIdealsPrimeTo (narrowRayModulus 𝔠)
    · have h2 : ((ψ (idealClass (narrowRayModulus 𝔠) ⟨a, ha⟩) : ℂˣ) : ℂ) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
      rcases sq_eq_one_iff.mp h2 with h1 | hm1
      · exact ⟨1, by simp [charOnIdeal, ha, h1]⟩
      · exact ⟨-1, by simp [charOnIdeal, ha, hm1]⟩
    · exact ⟨0, by simp [charOnIdeal, ha]⟩
  choose n1 hn1 using hc1; choose n2 hn2 using hc2
  refine ⟨∑ 𝔯 ∈ idealDivisors 𝔪, n1 (idealDiv 𝔪 𝔯).1 * n2 𝔯.1 * (Ideal.absNorm 𝔯.1 : ℤ) ^ (k - 1).toNat, ?_⟩
  simp only [eisNonconst, eisSum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hn1, hn2]

variable [NumberField.IsTotallyReal F]

private lemma bdd_rat_qExp_of_scaled_eis {k : ℤ} {cL : ℚ} (hcL : cL ≠ 0) {𝔠 : (Ideal (𝓞 F))⁰}
    (P : PolarizationData F) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hsq : ∀ a, ψ a ^ 2 = 1)
    (f : AdelicFn F)
    (hq_coeff : (qExp P k f).coeff = eisNonconst k 1 𝔠 (1 : NarrowRayClassGroup 1 →* ℂˣ) ψ)
    (hq_const : (qExp P k f).const = fun _ ↦ (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ)) :
    ((qExp P k ((((2 : ℚ) ^ Module.finrank ℚ F / cL : ℚ) : ℂ) • f)).const = fun _ ↦ 1) ∧
      ∃ (qH : QExpansion F ℚ) (dH : ℤ), dH ≠ 0 ∧
        QExpansion.map (algebraMap ℚ ℂ) qH =
          qExp P k ((((2 : ℚ) ^ Module.finrank ℚ F / cL : ℚ) : ℂ) • f) ∧
        (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.1 𝔪) ∧
        (∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.2 cl) := by
  let scale : ℚ := (2 : ℚ) ^ Module.finrank ℚ F / cL
  have hqs (g : AdelicFn F) : (qExp P k ((scale : ℂ) • g)) =
      ((scale : ℂ) • (qExp P k g).1, (scale : ℂ) • (qExp P k g).2) := by
    ext 𝔪 <;> simp [qExp, component, fourierCoeff_smul, mul_assoc]
  have hconst_eq : (qExp P k ((scale : ℂ) • f)).const = fun _ ↦ 1 := by
    ext cl; rw [hqs]; change (scale : ℂ) * (qExp P k f).const cl = 1
    rw [hq_const]; dsimp only [scale]
    have h2 : (2 : ℂ) ^ Module.finrank ℚ F * (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) = 1 := by
      rw [← zpow_natCast (2 : ℂ), ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    push_cast
    calc ((2 : ℂ) ^ Module.finrank ℚ F / (cL : ℂ)) * ((2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ))
        = ((2 : ℂ) ^ Module.finrank ℚ F * (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ)) * ((cL : ℂ) / (cL : ℂ)) := by ring
      _ = 1 := by rw [h2, div_self (Rat.cast_ne_zero.mpr hcL), mul_one]
  refine ⟨hconst_eq, ?_⟩
  choose n_c hn_c using fun 𝔪 ↦ exists_int_eisNonconst_quad (k := k) ψ hsq 𝔪
  let qH : QExpansion F ℚ := (fun 𝔪 ↦ scale * (n_c 𝔪 : ℚ), fun _ ↦ 1)
  refine ⟨qH, (scale.den : ℤ), Int.natCast_ne_zero.mpr scale.pos.ne', ?_, fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩
  · ext 𝔪
    · change (algebraMap ℚ ℂ (scale * (n_c 𝔪 : ℚ))) = (qExp P k ((scale : ℂ) • f)).coeff 𝔪
      rw [eq_ratCast, Rat.cast_mul, Rat.cast_intCast, hn_c, hqs]
      change (scale : ℂ) * eisNonconst k 1 𝔠 1 ψ 𝔪 = (scale : ℂ) * (qExp P k f).1 𝔪
      rw [show (qExp P k f).1 = eisNonconst k 1 𝔠 1 ψ from hq_coeff]
    · change (algebraMap ℚ ℂ 1) = (qExp P k ((scale : ℂ) • f)).const 𝔪
      rw [map_one, hconst_eq]
  · refine ⟨scale.num * n_c 𝔪, ?_⟩
    have hs : scale * (scale.den : ℚ) = (scale.num : ℚ) := Rat.mul_den_eq_num scale
    change ((scale.num * n_c 𝔪 : ℤ) : ℚ) = ((scale.den : ℤ) : ℚ) * (scale * (n_c 𝔪 : ℚ))
    rw [Int.cast_mul, Int.cast_natCast, ← hs]; ring
  · exact ⟨(scale.den : ℤ), by simp [qH]⟩

private lemma evalSignedChar_one_zero' (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 0 I = 1 := by
  rw [evalSignedChar, dite_eq_left rfl, ite_eq_left rfl]
  have hmem : I ∈ idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) :=
    TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
      simp only [narrowRayModulus, Modulus.mem_support_iff] at hv
      exact absurd (top_le_iff.mp (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using hv)))
        v.isPrime.ne_top
  simp [charOnFracIdeal, hmem]

/-- Even-weight shifting Eisenstein series (`w_sh ≥ 4` even, level `1`) with explicit bounded
`ℤ`-denominator `dH ≠ 0`. -/
theorem exists_eisensteinShiftOne_bdd (P : PolarizationData F) {w_sh : ℤ} (hw4 : 4 ≤ w_sh)
    (hwe : Even w_sh) :
    ∃ H_sh ∈ ModularForms w_sh (K1 (1 : (Ideal (𝓞 F))⁰)),
      (qExp P w_sh H_sh).const = (fun _ ↦ 1) ∧
      ∃ (qH : QExpansion F ℚ) (dH : ℤ), dH ≠ 0 ∧
        QExpansion.map (algebraMap ℚ ℂ) qH = qExp P w_sh H_sh ∧
        (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.1 𝔪) ∧
        (∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.2 cl) := by
  have hw2 : 2 ≤ w_sh := by omega
  have hmod2 : ((w_sh : ℤ) : ZMod 2) = 0 := by
    obtain ⟨m, rfl⟩ := hwe; rw [← two_mul]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  have hsgn : HasCompatibleSign w_sh (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 1 := fun w ↦ by
    rw [charSign_one, zero_add, hmod2]
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ w_sh = 2 ∧
      RayClassCharacter.conductor (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = Modulus.one F ∧
      RayClassCharacter.conductor (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = Modulus.one F) := by
    rintro ⟨_, h2, _⟩; omega
  have hE := hasEisenstein_all P w_sh (by omega) 1 1 1 1 hsgn hnotex
  let E := eisensteinSeries P w_sh 1 1 1 1
  have hE_mem : E ∈ ModularForms w_sh (K1 (1 : (Ideal (𝓞 F))⁰)) := by
    simpa [mul_one] using ModularFormsChar_le w_sh (1 * 1) _ (eisensteinSeries_mem P w_sh 1 1 1 1 hE)
  have hprim : IsFinitePrimitive (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) := by
    simp [IsFinitePrimitive, RayClassCharacter.conductor_one, Modulus.one_finitePart, Ideal.one_eq_top]
  let L := rayCharLValue (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (1 - (w_sh : ℂ))
  have hfin1 : HeckeCharacterIsFiniteOrder (1 : NumberField.HeckeCharacter (𝓞 F) F) :=
    ⟨1, one_pos, fun _ ↦ by simp⟩
  have hL_ne : L ≠ 0 := by
    have hfe := rayCharLValue_functional_equation (k := w_sh) (by omega)
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (fun w ↦ by rw [charSign_one, hmod2])
    have hw_ne : (w_sh : ℂ) ≠ 1 := by exact_mod_cast (by omega : w_sh ≠ 1)
    have hchar1 : rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := by
      ext c; simp [rayCharToMathlibHecke]
    have hLw_ne : rayCharLValue (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (w_sh : ℂ) ≠ 0 := by
      rw [rayCharLValue, heckeLContinued_congr' _ hfin1 hchar1,
        New.Tower.heckeLContinued_one_eq_dedekindZetaC F hfin1 hw_ne]
      exact TauCeti.LFunctions.dedekindZetaC_ne_zero_of_one_le_re F
        (by exact_mod_cast (by omega : (1 : ℤ) ≤ w_sh)) hw_ne
    intro h0; simp only [inv_one] at hfe
    rw [show rayCharLValue (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (1 - (w_sh : ℂ)) = L from rfl,
      h0, mul_zero] at hfe
    exact hLw_ne hfe
  have hunr1 : ∀ v : HeightOneSpectrum (𝓞 F), (1 : NumberField.HeckeCharacter (𝓞 F) F).IsUnramifiedAt v :=
    fun v ↦ by rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]; intro _; simp
  obtain ⟨cL, hcL_eq, -⟩ := Lib.DeligneRibet.heckeSDepleted_smoothed_integrality (K := F) ∅ ∅
    1 hfin1 (fun v _ ↦ hunr1 v) (fun _ ↦ by simp) w_sh.toNat (by omega)
  have hcL_eq' : (cL : ℂ) = L := by
    have hwn : ((w_sh.toNat : ℤ) : ℂ) = (w_sh : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w_sh)
    have hchar1 : rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := by
      ext c; simp [rayCharToMathlibHecke]
    rw [hcL_eq, Finset.prod_empty, mul_one, hwn, heckeLContinued_congr' hfin1 _ hchar1.symm]; rfl
  have hcL_ne : cL ≠ 0 := fun h0 ↦ hL_ne (by rw [← hcL_eq', h0, Rat.cast_zero])
  have hconst_E : (qExp P w_sh E).const = fun _ ↦ (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ) := by
    ext cl; rw [← normConstTerm_stdInftyCuspRep P hE_mem cl]
    have hct := constTerm_gt_one P w_sh hw2 1 1 1 1 hsgn hprim hnotex (stdInftyCuspRep cl)
    simp only [mul_one] at hct; rw [hct]
    have hδ : deltaCInfty P 1 1 (stdInftyCuspRep cl) = 1 :=
      ite_eq_left (stdInftyCusp_mem_CInftySet P 1 1 cl)
    have hhecke1 : rayCharToMathlibHecke (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) =
        rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) := by
      ext c; simp [inducedProdChar, rayCharToMathlibHecke]
    have hfin_eq : finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) = 1 := by
      have h1 : inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹ = 1 := by
        ext x; simp [inducedProdChar]
      rw [h1]; exact Subtype.ext (by simp [finiteConductor0, RayClassCharacter.conductor_one,
        Modulus.one_finitePart, Ideal.one_eq_top])
    have hgs_eq : rayCharGaussSum (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) = 1 := by
      rw [rayCharGaussSum_eq_of_hecke hhecke1, rayCharGaussSum_one]
    have hL1 : rayCharLValue (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹))⁻¹ (1 - (w_sh : ℂ)) = (cL : ℂ) := by
      have ht : rayCharToMathlibHecke (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹))⁻¹ =
          rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) := by
        ext y
        change ((HeckeCharacter.ofRayClassCharacter _ _ y : ℂˣ) : ℂ) = _
        rw [HeckeCharacter.ofRayClassCharacter_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
          ← HeckeCharacter.ofRayClassCharacter_apply]
        have hh := congrArg (fun f ↦ f y) ((hecke_primFin _).trans hhecke1)
        change ((HeckeCharacter.ofRayClassCharacter _ _ y : ℂˣ) : ℂ) =
          (rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) y) at hh
        rw [hh]; simp [rayCharToMathlibHecke]
      exact (rayCharLValue_eq_of_hecke ht _).trans hcL_eq'.symm
    have hc0 : (stdInftyCuspRep cl).c = 0 := by simp [stdInftyCuspRep, CuspRep.c]
    have hev0 : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
        evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
          (-(stdInftyCuspRep cl).c) I = 1 := fun I ↦ by rw [hc0, neg_zero, evalSignedChar_one_zero']
    have hpd' : primesDivNotDiv 1 (finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹)) = ∅ := by
      rw [hfin_eq]; simp [primesDivNotDiv]
    rw [hδ, one_mul]; dsimp only [eisPVal]
    rw [hL1, hgs_eq, hpd', Finset.prod_empty, Finset.prod_empty, hfin_eq]
    simp only [finCond_one, inv_one, rayCharGaussSum_one, hev0, evalSignedChar_stdInftyCuspRep,
      zpow_neg, zpow_natCast]
    norm_num
  exact ⟨_, (ModularForms w_sh (K1 (1 : (Ideal (𝓞 F))⁰))).smul_mem _ hE_mem,
    bdd_rat_qExp_of_scaled_eis hcL_ne P 1 (fun _ ↦ by simp) E
      (by simpa [mul_one] using qExp_coeff_eisensteinSeries P w_sh 1 1 1 1 hE) hconst_E⟩

/-- Odd-weight shifting Eisenstein series (`w_sh ≥ 3` odd, level `c.𝔠`) with explicit bounded
`ℤ`-denominator `dH ≠ 0`. -/
theorem exists_eisensteinShiftOdd_bdd (P : PolarizationData F) {w_sh : ℤ} (hw3 : 3 ≤ w_sh)
    (hwo : Odd w_sh) (c : OddQuadShiftChar F) :
    ∃ H_sh ∈ ModularForms w_sh (K1 c.𝔠),
      (qExp P w_sh H_sh).const = (fun _ ↦ 1) ∧
      ∃ (qH : QExpansion F ℚ) (dH : ℤ), dH ≠ 0 ∧
        QExpansion.map (algebraMap ℚ ℂ) qH = qExp P w_sh H_sh ∧
        (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.1 𝔪) ∧
        (∀ cl : NarrowClassGroup F, ∃ n : ℤ, (n : ℚ) = (dH : ℚ) * qH.2 cl) := by
  classical
  have hmod2 : ((w_sh : ℤ) : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hwo; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  have hsgn : HasCompatibleSign w_sh (1 : NarrowRayClassGroup 1 →* ℂˣ) c.ψ := fun w ↦ by
    rw [charSign_one, zero_add, c.hodd w, hmod2]
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ w_sh = 2 ∧
      RayClassCharacter.conductor (1 : NarrowRayClassGroup 1 →* ℂˣ) = Modulus.one F ∧
      RayClassCharacter.conductor c.ψ = Modulus.one F) := by rintro ⟨_, h2, _⟩; omega
  have hE := hasEisenstein_all P w_sh (by omega) 1 c.𝔠 1 c.ψ hsgn hnotex
  let E := eisensteinSeries P w_sh 1 c.𝔠 1 c.ψ
  have hE_mem : E ∈ ModularForms w_sh (K1 c.𝔠) := by
    simpa [one_mul] using ModularFormsChar_le w_sh (1 * c.𝔠) _ (eisensteinSeries_mem P w_sh 1 c.𝔠 1 c.ψ hE)
  let L := rayCharLValue c.ψ (1 - (w_sh : ℂ))
  have hL_ne : L ≠ 0 := by
    have hwn : ((w_sh.toNat : ℕ) : ℂ) = (w_sh : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w_sh)
    have heqL : L = New.Tower.heckeLContinued (galCharToHecke F c.H c.χG)
        (galCharToHecke_isFiniteOrder F c.H c.χG) (1 - ((w_sh.toNat : ℕ) : ℂ)) := by
      rw [show L = rayCharLValue c.ψ (1 - ((w_sh.toNat : ℕ) : ℂ)) by dsimp only [L]; rw [hwn]]
      exact heckeLContinued_congr' (rayCharToMathlibHecke_isFiniteOrder c.ψ)
        (galCharToHecke_isFiniteOrder F c.H c.χG) c.hhecke _
    have hw_oddN : Odd w_sh.toNat := by
      obtain ⟨m, hm⟩ := hwo
      refine ⟨m.toNat, ?_⟩; zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact hm
    rw [heqL]; exact heckeLContinued_one_sub_ne_zero_of_odd c.hχG_odd hw_oddN
  let χh := rayCharToMathlibHecke c.ψ
  let S := (narrowRayModulus c.𝔠).support.filter fun v ↦ ¬ χh.IsUnramifiedAt v
  obtain ⟨cL, hcL_eq, -⟩ := Lib.DeligneRibet.heckeSDepleted_smoothed_integrality (K := F) S ∅ χh
    (rayCharToMathlibHecke_isFiniteOrder c.ψ)
    (fun v hv ↦ by
      by_cases hsup : v ∈ (narrowRayModulus c.𝔠).support
      · exact not_not.mp fun hnu ↦ hv (Finset.mem_filter.mpr ⟨hsup, hnu⟩)
      · exact rayCharToMathlibHecke_isUnramifiedAt_of_not_dvd' c.ψ
          (fun hd ↦ hsup ((Modulus.mem_support_iff _ v).mpr hd)))
    (fun x ↦ by
      have hfx : χh x = galCharToHecke F c.H c.χG x := congrArg (fun f ↦ f x) c.hhecke
      rw [hfx]
      change (c.χG (ideleClassArtinMap F c.H x) : ℂ) ^ 2 = 1
      rw [← Units.val_pow_eq_pow_val, c.hχG_sq, Units.val_one])
    w_sh.toNat (by omega)
  have hprodS : (∏ v ∈ S, ((1 : ℂ) - (if χh.IsUnramifiedAt v then χh.localValue v else 0) *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-(1 - (w_sh.toNat : ℤ) : ℂ)))) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  have hcL_eq' : (cL : ℂ) = L := by
    have hwn : ((w_sh.toNat : ℤ) : ℂ) = (w_sh : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w_sh)
    rw [hcL_eq, hprodS, mul_one, hwn]; rfl
  have hcL_ne : cL ≠ 0 := fun h0 ↦ hL_ne (by rw [← hcL_eq', h0, Rat.cast_zero])
  have hconst_E : (qExp P w_sh E).const = fun _ ↦ (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ) := by
    ext cl; rw [← normConstTerm_stdInftyCuspRep P hE_mem cl]
    have hct := constTerm_gt_one P w_sh (by omega) 1 c.𝔠 1 c.ψ hsgn c.hprim hnotex (stdInftyCuspRep cl)
    simp only [one_mul] at hct; rw [hct]
    have hδ : deltaCInfty P c.𝔠 c.𝔠 (stdInftyCuspRep cl) = 1 :=
      ite_eq_left (stdInftyCusp_mem_CInftySet P c.𝔠 c.𝔠 cl)
    have hind : inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹ =
        c.ψ⁻¹.comp (classMap (narrowRayModulus_dvd_mul_left 1 c.𝔠)) := by ext x; simp [inducedProdChar]
    have hprod_eq : rayCharToMathlibHecke (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹) =
        rayCharToMathlibHecke c.ψ⁻¹ := by rw [hind, hecke_comp_classMap]
    have hfin_eq : finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹) = c.𝔠 := by
      rw [hind, finCond_comp, finCond_inv]; exact Subtype.ext c.hprim
    have hgauss : rayCharGaussSum (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹) /
        rayCharGaussSum c.ψ⁻¹ = 1 := by
      rw [rayCharGaussSum_eq_of_hecke hprod_eq, div_self (rayCharGaussSum_ne_zero _)]
    have hL_eq' : rayCharLValue (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹))⁻¹
        (1 - (w_sh : ℂ)) = L := by
      have hhecke_inv : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (η : NarrowRayClassGroup 𝔪 →* ℂˣ) (y),
          rayCharToMathlibHecke η⁻¹ y = (rayCharToMathlibHecke η y)⁻¹ := fun η y ↦ by
        change ((HeckeCharacter.ofRayClassCharacter _ η⁻¹ y : ℂˣ) : ℂ) = _
        rw [HeckeCharacter.ofRayClassCharacter_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
          ← HeckeCharacter.ofRayClassCharacter_apply]; rfl
      have htarget : rayCharToMathlibHecke
          (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹))⁻¹ =
          rayCharToMathlibHecke c.ψ := by
        ext y
        rw [hhecke_inv, congrArg (fun f ↦ f y) (hecke_primFin _),
          congrArg (fun f ↦ f y) hprod_eq, hhecke_inv, inv_inv]
      exact rayCharLValue_eq_of_hecke htarget _
    have hc0 : (stdInftyCuspRep cl).c = 0 := by simp [stdInftyCuspRep, CuspRep.c]
    have hev0 : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
        evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
          (-(stdInftyCuspRep cl).c) I = 1 := fun I ↦ by rw [hc0, neg_zero, evalSignedChar_one_zero']
    have hpd : primesDivNotDiv c.𝔠 (finiteConductor0 (inducedProdChar 1 c.𝔠 1 c.ψ⁻¹)) = ∅ := by
      rw [hfin_eq, primesDivNotDiv, Finset.sdiff_self]
    have hfin_c : finiteConductor0 c.ψ = c.𝔠 := Subtype.ext c.hprim
    rw [hδ, one_mul, hpd]
    simp only [eisPVal, hfin_eq, hfin_c, hgauss, div_self (Nat.cast_ne_zero.mpr
      (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr c.𝔠.2) : (Ideal.absNorm c.𝔠.1 : ℂ) ≠ 0),
      one_zpow, hev0, evalSignedChar_stdInftyCuspRep, hL_eq', hcL_eq',
      Finset.prod_empty, mul_one, zpow_neg, zpow_natCast]
  exact ⟨_, (ModularForms w_sh (K1 c.𝔠)).smul_mem _ hE_mem,
    bdd_rat_qExp_of_scaled_eis hcL_ne P c.ψ c.hsq E
      (by simpa [one_mul] using qExp_coeff_eisensteinSeries P w_sh 1 c.𝔠 1 c.ψ hE) hconst_E⟩

end BoundedShiftForms

end Lib.HilbertModularForms.Silliman.Rationality.Descent
