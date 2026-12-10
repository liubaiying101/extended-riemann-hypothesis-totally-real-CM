module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
public import Lib.HilbertModularForms.Eisenstein.Analytic.NormConstTerm
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CoprimeOddShiftChar
import Lib.DeligneRibet.Bridge
import Lib.HilbertModularForms.Eisenstein.Analytic.ConstTermBasic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.LFunctions.Factorization
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Even-Weight `ℚ`-Rational Shifting Eisenstein Forms in `ModularFormsChar` (`ShiftFormEvenChar`)

Builds the even-weight (`w_sh ≥ 4`, level `1`) `ℚ`-rational Eisenstein shift form
explicitly in `ModularFormsChar w_sh 1 1`, plus shared helpers for `ShiftFormChar`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section ShiftFormEvenChar

variable {F : Type} [Field F] [NumberField F]

lemma heckeLContinued_congr'' {χ₁ χ₂ : NumberField.HeckeCharacter (𝓞 F) F}
    (h₁ : HeckeCharacterIsFiniteOrder χ₁) (h₂ : HeckeCharacterIsFiniteOrder χ₂)
    (h : χ₁ = χ₂) (s : ℂ) :
    New.Tower.heckeLContinued χ₁ h₁ s = New.Tower.heckeLContinued χ₂ h₂ s := by
  cases h; rfl

lemma rayCharToMathlibHecke_isUnramifiedAt_of_not_dvd'' {𝔠 : (Ideal (𝓞 F))⁰}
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

private lemma exists_int_charOnIdeal {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (hsq : ∀ a, ψ a ^ 2 = 1) (a : Ideal (𝓞 F)) : ∃ n : ℤ, (n : ℂ) = charOnIdeal ψ a := by
  by_cases ha : a ∈ integralIdealsPrimeTo (narrowRayModulus 𝔠)
  · have h2 : ((ψ (idealClass (narrowRayModulus 𝔠) ⟨a, ha⟩) : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    rcases sq_eq_one_iff.mp h2 with h1 | hm1 <;> [exact ⟨1, by simp [charOnIdeal, ha, h1]⟩;
      exact ⟨-1, by simp [charOnIdeal, ha, hm1]⟩]
  · exact ⟨0, by simp [charOnIdeal, ha]⟩

private lemma exists_int_eisNonconst_quad' {k : ℤ} {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hsq : ∀ a, ψ a ^ 2 = 1) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ n : ℤ, (n : ℂ) = eisNonconst k 1 𝔠 (1 : NarrowRayClassGroup 1 →* ℂˣ) ψ 𝔪 := by
  choose n1 hn1 using @exists_int_charOnIdeal F _ _ _ (1 : NarrowRayClassGroup 1 →* ℂˣ) fun _ ↦ by simp
  choose n2 hn2 using @exists_int_charOnIdeal F _ _ _ ψ hsq
  refine ⟨∑ 𝔯 ∈ idealDivisors 𝔪, n1 (idealDiv 𝔪 𝔯).1 * n2 𝔯.1 * (Ideal.absNorm 𝔯.1 : ℤ) ^ (k - 1).toNat, ?_⟩
  simp only [eisNonconst, eisSum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hn1, hn2]

variable [NumberField.IsTotallyReal F]

lemma evalSignedChar_one_all {𝔪 : (Ideal (𝓞 F))⁰} (h𝔪 : 𝔪 = 1) (χ : NarrowRayClassGroup 𝔪 →* ℂˣ)
    (hχ : χ = 1) (x : F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar χ x I = 1 := by
  subst h𝔪; subst hχ; rw [evalSignedChar]
  split_ifs with hx h1
  · simp [charOnFracIdeal, mem_idealsPrimeTo_one rfl I]
  · exact (h1 rfl).elim
  · simp [charSign_one, charOnFracIdeal, mem_idealsPrimeTo_one rfl _]

lemma scale_mul_two_neg_cL (F : Type*) [Field F] [NumberField F] {cL : ℚ}
    (hcL : cL ≠ 0) :
    (((2 : ℚ) ^ Module.finrank ℚ F / cL : ℚ) : ℂ) *
        ((2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ)) = 1 := by
  have h2 : (2 : ℂ) ^ Module.finrank ℚ F * (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) = 1 := by
    rw [← zpow_natCast (2 : ℂ), ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  push_cast
  calc ((2 : ℂ) ^ Module.finrank ℚ F / (cL : ℂ)) * ((2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ))
      = ((2 : ℂ) ^ Module.finrank ℚ F * (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ)) * ((cL : ℂ) / (cL : ℂ)) := by ring
    _ = 1 := by rw [h2, div_self (Rat.cast_ne_zero.mpr hcL), mul_one]

lemma qExp_map_fix_of_scaled_eis {k : ℤ} {cL : ℚ} (hcL : cL ≠ 0) {𝔠 : (Ideal (𝓞 F))⁰}
    (P : PolarizationData F) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hsq : ∀ a, ψ a ^ 2 = 1)
    (f : AdelicFn F)
    (hq_coeff : (qExp P k f).coeff = eisNonconst k 1 𝔠 (1 : NarrowRayClassGroup 1 →* ℂˣ) ψ)
    (hq_const : (qExp P k f).const = fun _ ↦ (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ)) :
    let H := (((2 : ℚ) ^ Module.finrank ℚ F / cL : ℚ) : ℂ) • f
    (qExp P k H).const = (fun _ ↦ 1) ∧
    ∀ τ : ℂ ≃+* ℂ, QExpansion.map τ.toRingHom (qExp P k H) = qExp P k H := by
  let scale : ℚ := (2 : ℚ) ^ Module.finrank ℚ F / cL
  have hqs (g : AdelicFn F) : (qExp P k ((scale : ℂ) • g)) =
      ((scale : ℂ) • (qExp P k g).1, (scale : ℂ) • (qExp P k g).2) := by
    ext 𝔪 <;> simp [qExp, component, fourierCoeff_smul, mul_assoc]
  have hconst_eq : (qExp P k ((scale : ℂ) • f)).const = fun _ ↦ 1 := by
    ext cl; rw [hqs]; change (scale : ℂ) * (qExp P k f).const cl = 1
    rw [hq_const]; exact scale_mul_two_neg_cL F hcL
  refine ⟨hconst_eq, fun τ ↦ ?_⟩
  ext 𝔪
  · obtain ⟨n, hn⟩ := exists_int_eisNonconst_quad' (k := k) ψ hsq 𝔪
    have hce : (qExp P k ((scale : ℂ) • f)).coeff 𝔪 = ((scale * (n : ℚ) : ℚ) : ℂ) := by
      rw [hqs]; change (scale : ℂ) * (qExp P k f).1 𝔪 = _
      rw [show (qExp P k f).1 = eisNonconst k 1 𝔠 1 ψ from hq_coeff, ← hn]
      push_cast; ring
    change τ.toRingHom ((qExp P k ((scale : ℂ) • f)).coeff 𝔪) = (qExp P k ((scale : ℂ) • f)).coeff 𝔪
    rw [hce]; simp
  · change τ.toRingHom ((qExp P k ((scale : ℂ) • f)).const 𝔪) = (qExp P k ((scale : ℂ) • f)).const 𝔪
    rw [hconst_eq]; simp

lemma modularFormsChar_one_mul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ ModularFormsChar k (1 * 𝔫) (inducedProdChar 1 𝔫 1 χ)) :
    f ∈ ModularFormsChar k 𝔫 χ := by
  have h1n : (1 : (Ideal (𝓞 F))⁰) * 𝔫 = 𝔫 := one_mul 𝔫
  have heq : inducedProdChar 1 𝔫 1 χ = χ.comp (classMap (narrowRayModulus_dvd_mul_left 1 𝔫)) := by
    ext x; simp [inducedProdChar]
  rw [heq] at hf
  have hf1 : f ∈ ModularForms k (K1 𝔫) := by rw [← h1n]; exact hf.1
  refine ⟨hf1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  have h := (Submodule.mem_iInf _).1 hf.2 ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩
  have hdia : diamond (1 * 𝔫 : (Ideal (𝓞 F))⁰) ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩ f = diamond 𝔫 𝔞 f := by
    rw [← diamond_eq_rightTranslate_scalarGL ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩ (toFractionalIdeal_primeToIdele _ _)
        (fun v hv ↦ primeToIdele_apply_eq_one (1 * 𝔫) ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩ hv) hf.1,
      ← diamond_eq_rightTranslate_scalarGL 𝔞 (toFractionalIdeal_primeToIdele (1 * 𝔫) ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩)
        (fun v hv ↦ primeToIdele_apply_eq_one (1 * 𝔫) ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩ (h1n.symm ▸ hv)) hf1]
  have hinc : TauCeti.NumberFieldArithmetic.idealsAwayInclusion F
      (Modulus.support_mono (narrowRayModulus_dvd_mul_left 1 𝔫)) ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩ = 𝔞 :=
    Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
  change diamond (1 * 𝔫 : (Ideal (𝓞 F))⁰) ⟨𝔞.1, h1n.symm ▸ 𝔞.2⟩ f -
    (χ (classMap (narrowRayModulus_dvd_mul_left 1 𝔫) (rayClassMk _ _)) : ℂ) • f = 0 at h
  rw [classMap_rayClassMk, hinc, hdia] at h
  exact h

/-- Even-weight shifting Eisenstein series (`w_sh ≥ 4` even, level `1`) in `ModularFormsChar`. -/
theorem exists_eisensteinShiftOne_char (P : PolarizationData F) {w_sh : ℤ} (hw4 : 4 ≤ w_sh)
    (hwe : Even w_sh) :
    ∃ H_sh ∈ ModularFormsChar w_sh (1 : (Ideal (𝓞 F))⁰) (1 : NarrowRayClassGroup 1 →* ℂˣ),
      (qExp P w_sh H_sh).const = (fun _ ↦ 1) ∧
      (∀ τ : ℂ ≃+* ℂ, QExpansion.map τ.toRingHom (qExp P w_sh H_sh) = qExp P w_sh H_sh) ∧
      (∀ 𝒜 : CuspRep F, normConstTerm P w_sh 1 H_sh 𝒜 = 1) := by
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
  have hE_char : E ∈ ModularFormsChar w_sh (1 : (Ideal (𝓞 F))⁰) (1 : NarrowRayClassGroup 1 →* ℂˣ) :=
    modularFormsChar_one_mul (eisensteinSeries_mem P w_sh 1 1 1 1 hE)
  have hprim : IsFinitePrimitive (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) := by
    simp [IsFinitePrimitive, RayClassCharacter.conductor_one, Modulus.one_finitePart, Ideal.one_eq_top]
  let L := rayCharLValue (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (1 - (w_sh : ℂ))
  have hfin1 : HeckeCharacterIsFiniteOrder (1 : NumberField.HeckeCharacter (𝓞 F) F) :=
    ⟨1, one_pos, fun _ ↦ by simp⟩
  have hL_ne : L ≠ 0 := by
    have hfe := rayCharLValue_functional_equation (k := w_sh) (by omega)
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (fun w ↦ by rw [charSign_one, hmod2])
    have h1 : rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := by
      ext c; simp [rayCharToMathlibHecke]
    have hLw_ne : rayCharLValue (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (w_sh : ℂ) ≠ 0 := by
      rw [rayCharLValue, heckeLContinued_congr'' _ hfin1 h1, New.Tower.heckeLContinued_one_eq_dedekindZetaC F hfin1
        (show (w_sh : ℂ) ≠ 1 from by exact_mod_cast (by omega : w_sh ≠ 1))]
      exact TauCeti.LFunctions.dedekindZetaC_ne_zero_of_one_le_re F (by exact_mod_cast (by omega : 1 ≤ w_sh))
        (by exact_mod_cast (by omega : w_sh ≠ 1))
    intro hL0; apply hLw_ne
    have heq0 : rayCharLValue (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹ (1 - (w_sh : ℂ)) = 0 := by
      simpa [inv_one] using hL0
    rw [heq0] at hfe; dsimp only at hfe; rw [mul_zero] at hfe
    exact hfe
  obtain ⟨cL, hcL_eq, -⟩ := Lib.DeligneRibet.heckeSDepleted_smoothed_integrality (K := F) ∅ ∅ 1 hfin1
    (fun v _ ↦ by rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]; intro u; simp) (fun _ ↦ by simp)
    w_sh.toNat (by omega)
  have hcL_eq' : (cL : ℂ) = L := by
    have hwn : ((w_sh.toNat : ℤ) : ℂ) = (w_sh : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w_sh)
    have h1 : (1 : NumberField.HeckeCharacter (𝓞 F) F) =
        rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) := by
      ext c; simp [rayCharToMathlibHecke]
    dsimp only [L]
    rw [hcL_eq, Finset.prod_empty, mul_one, hwn, rayCharLValue,
      heckeLContinued_congr'' hfin1
        (rayCharToMathlibHecke_isFiniteOrder (F := F)
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)) h1]
  have hcL_ne : cL ≠ 0 := fun h0 ↦ hL_ne (by rw [← hcL_eq', h0, Rat.cast_zero])
  have hE_nc (𝒜 : CuspRep F) : normConstTerm P w_sh 1 E 𝒜 = (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ) := by
    have hct := constTerm_gt_one P w_sh (by omega) 1 1 1 1 hsgn hprim hnotex 𝒜
    simp only [mul_one] at hct
    have hδ : deltaCInfty P 1 1 𝒜 = 1 := ite_eq_left fun v ↦ by
      simp only [narrowRayModulus_exponent_one, min_self, Nat.cast_zero, neg_zero, WithZero.exp_zero, one_mul, le_max_right]
    have hind1 : inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹ =
        (1 : NarrowRayClassGroup ((1 : (Ideal (𝓞 F))⁰) * 1) →* ℂˣ) := by
      ext x; simp [inducedProdChar]
    have hfc_one (c : (Ideal (𝓞 F))⁰) :
        finiteConductor0 (1 : NarrowRayClassGroup c →* ℂˣ) = 1 := Subtype.ext <| by
      change (RayClassCharacter.conductor (1 : NarrowRayClassGroup c →* ℂˣ)).finitePart =
        (1 : (Ideal (𝓞 F))⁰).1
      rw [RayClassCharacter.conductor_one, Modulus.one_finitePart, Submonoid.coe_one, Ideal.one_eq_top]
    have hfc1 : finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) = 1 := by
      rw [hind1]; exact hfc_one _
    have hfc2 : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 :=
      hfc_one 1
    have hprim2 : (rayCharPrimFin (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ))⁻¹ = 1 := by
      rw [inv_eq_one]; refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨q, rfl⟩ := rayClassQuotient_surjective
        (narrowRayModulus (finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ))) x
      have h := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f q)
        (hecke_primFin (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ))
      change ((HeckeCharacter.ofRayClassCharacter _ _ q : ℂˣ) : ℂ) =
        ((HeckeCharacter.ofRayClassCharacter _ _ q : ℂˣ) : ℂ) at h
      rw [HeckeCharacter.ofRayClassCharacter_apply, HeckeCharacter.ofRayClassCharacter_apply] at h
      exact Units.ext (by simpa using h)
    have hpd : primesDivNotDiv 1 (finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹)) = ∅ := by
      rw [hfc1]; exact Finset.eq_empty_of_forall_notMem fun v hv ↦ by
        simp [primesDivNotDiv] at hv
    have hL1 : rayCharLValue (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹))⁻¹ (1 - (w_sh : ℂ)) = L := by
      refine rayCharLValue_eq_of_hecke (DFunLike.ext _ _ fun y ↦ ?_) _
      have hp_rhs : rayCharToMathlibHecke (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) y = 1 := by
        rw [hind1]; simp [rayCharToMathlibHecke]
      have h := (congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y)
        (hecke_primFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹))).trans hp_rhs
      change ((HeckeCharacter.ofRayClassCharacter _ _ y : ℂˣ) : ℂ) = 1 at h
      rw [HeckeCharacter.ofRayClassCharacter_apply] at h
      change ((HeckeCharacter.ofRayClassCharacter _ _ y : ℂˣ) : ℂ) =
        ((HeckeCharacter.ofRayClassCharacter _ _ y : ℂˣ) : ℂ)
      rw [HeckeCharacter.ofRayClassCharacter_apply, HeckeCharacter.ofRayClassCharacter_apply,
        MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h, inv_one,
        MonoidHom.one_apply, Units.val_one]
    have hgs : rayCharGaussSum (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 1 1
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) /
        rayCharGaussSum (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹ = 1 := by
      rw [rayCharGaussSum_eq_of_hecke (χ₂ := (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ))
          (DFunLike.ext _ _ fun y ↦ by rw [hind1]; simp [rayCharToMathlibHecke]),
        inv_one, div_self (by simp [rayCharGaussSum_one])]
    rw [hct, hδ, one_mul, hpd, eisPVal]; dsimp only
    rw [evalSignedChar_one_all rfl (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) rfl,
      evalSignedChar_one_all hfc2 _ hprim2, hL1, hgs]
    simp only [Finset.prod_empty, mul_one]
    rw [hfc1, hfc2, div_self (Nat.cast_ne_zero.mpr
        (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (1 : (Ideal (𝓞 F))⁰).2)),
      one_zpow, mul_one, ← hcL_eq', zpow_neg, zpow_natCast]
  have hconst_E : (qExp P w_sh E).const = fun _ ↦ (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ) :=
    funext fun cl ↦ by
      rw [← normConstTerm_stdInftyCuspRep P (ModularFormsChar_le w_sh 1 _ hE_char) cl, hE_nc]
  let scale : ℚ := (2 : ℚ) ^ Module.finrank ℚ F / cL
  obtain ⟨hconst_H, hmap_H⟩ := qExp_map_fix_of_scaled_eis hcL_ne P 1 (fun _ ↦ by simp) E
    (by simpa [mul_one] using qExp_coeff_eisensteinSeries P w_sh 1 1 1 1 hE) hconst_E
  refine ⟨(scale : ℂ) • E, (ModularFormsChar w_sh 1 1).smul_mem _ hE_char, hconst_H, hmap_H, fun 𝒜 ↦ ?_⟩
  rw [normConstTerm_smul P (scale : ℂ) (ModularFormsChar_le w_sh 1 _ hE_char), hE_nc]; exact scale_mul_two_neg_cL F hcL_ne

end ShiftFormEvenChar

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
