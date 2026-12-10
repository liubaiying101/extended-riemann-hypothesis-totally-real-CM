module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QuadCMChar
import Lib.DeligneRibet.Bridge
import Lib.HilbertModularForms.Eisenstein.Analytic.ConstTermBasic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormEvenChar
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Odd-Weight `ℚ`-Rational Shifting Eisenstein Forms in `ModularFormsChar` (`ShiftFormChar`)

Builds the odd-weight (`w_sh ≥ 3`, level `c.𝔠`) `ℚ`-rational Eisenstein shift form
explicitly in `ModularFormsChar w_sh c.𝔠 c.ψ`, together with:
- `QExpansion.map τ.toRingHom (qExp P w_sh H_sh) = qExp P w_sh H_sh` for all `τ : ℂ ≃+* ℂ`, and
- `normConstTerm P w_sh c.𝔠 H_sh 𝒜 ∈ {1, -1}` for all `𝒜 ∈ CInftySet c.𝔠 c.𝔠`.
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

section ShiftFormOddChar

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma evalSignedChar_quad_pm_one {𝔠 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hsq : ∀ a, χ a ^ 2 = 1) (x : F)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hprime : x = 0 → 𝔠 = 1)
    (hmem : ∀ hx : x ≠ 0, toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I ∈ idealsPrimeTo (narrowRayModulus 𝔠)) :
    evalSignedChar χ x I = 1 ∨ evalSignedChar χ x I = -1 := by
  classical
  have hchar_pm : ∀ K : (FractionalIdeal (𝓞 F)⁰ F)ˣ, K ∈ idealsPrimeTo (narrowRayModulus 𝔠) →
      charOnFracIdeal χ K = 1 ∨ charOnFracIdeal χ K = -1 := fun K hK ↦ by
    have h2 : ((χ (rayClassMk (narrowRayModulus 𝔠) ⟨K, hK⟩) : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    simpa [charOnFracIdeal, hK] using sq_eq_one_iff.mp h2
  rw [evalSignedChar]
  split_ifs with hx h1
  · exact hchar_pm I (mem_idealsPrimeTo_one h1 I)
  · exact (h1 (hprime hx)).elim
  · let : Fintype {w : InfinitePlace F // w.IsReal} := Fintype.ofFinite _
    have hsgn_sq : (∏ w : {w : InfinitePlace F // w.IsReal},
        (if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun w _ ↦ by split_ifs <;> simp [← pow_mul]
    rcases sq_eq_one_iff.mp hsgn_sq with h1 | hm1 <;>
      rcases hchar_pm _ (hmem hx) with hc1 | hcm1
    · exact Or.inl ((congrArg₂ (· * ·) (by convert h1) hc1).trans (mul_one 1))
    · exact Or.inr ((congrArg₂ (· * ·) (by convert h1) hcm1).trans (mul_neg_one 1))
    · exact Or.inr ((congrArg₂ (· * ·) (by convert hm1) hc1).trans (neg_one_mul 1))
    · exact Or.inl ((congrArg₂ (· * ·) (by convert hm1) hcm1).trans (show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num))

/-- Odd-weight shifting Eisenstein series (`w_sh ≥ 3` odd, level `c.𝔠`) in `ModularFormsChar`. -/
theorem exists_eisensteinShiftOdd_char (P : PolarizationData F) {w_sh : ℤ} (hw3 : 3 ≤ w_sh)
    (hwo : Odd w_sh) (c : OddQuadShiftChar F) :
    ∃ H_sh ∈ ModularFormsChar w_sh c.𝔠 c.ψ,
      (qExp P w_sh H_sh).const = (fun _ ↦ 1) ∧
      (∀ τ : ℂ ≃+* ℂ, QExpansion.map τ.toRingHom (qExp P w_sh H_sh) = qExp P w_sh H_sh) ∧
      (∀ 𝒜 : CuspRep F, 𝒜.toCusp P c.𝔠 ∈ CInftySet c.𝔠 c.𝔠 →
        normConstTerm P w_sh c.𝔠 H_sh 𝒜 = 1 ∨ normConstTerm P w_sh c.𝔠 H_sh 𝒜 = -1) := by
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
  have hE_char : E ∈ ModularFormsChar w_sh c.𝔠 c.ψ :=
    modularFormsChar_one_mul (eisensteinSeries_mem P w_sh 1 c.𝔠 1 c.ψ hE)
  have hprim : IsFinitePrimitive c.ψ := by rw [IsFinitePrimitive, c.hprim]
  let L := rayCharLValue c.ψ (1 - (w_sh : ℂ))
  have hL_ne : L ≠ 0 := by
    have hwn : ((w_sh.toNat : ℕ) : ℂ) = (w_sh : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w_sh)
    have heqL : L = New.Tower.heckeLContinued (galCharToHecke F c.H c.χG)
        (galCharToHecke_isFiniteOrder F c.H c.χG) (1 - ((w_sh.toNat : ℕ) : ℂ)) := by
      rw [show L = rayCharLValue c.ψ (1 - ((w_sh.toNat : ℕ) : ℂ)) by dsimp only [L]; rw [hwn]]
      exact heckeLContinued_congr'' (rayCharToMathlibHecke_isFiniteOrder c.ψ)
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
      · exact rayCharToMathlibHecke_isUnramifiedAt_of_not_dvd'' c.ψ
          (fun hd ↦ hsup ((Modulus.mem_support_iff _ v).mpr hd)))
    (fun x ↦ by
      have hfx : χh x = galCharToHecke F c.H c.χG x := congrArg (fun f ↦ f x) c.hhecke
      rw [hfx]; change (c.χG (ideleClassArtinMap F c.H x) : ℂ) ^ 2 = 1
      rw [← Units.val_pow_eq_pow_val, c.hχG_sq, Units.val_one])
    w_sh.toNat (by omega)
  have hprodS : (∏ v ∈ S, ((1 : ℂ) - (if χh.IsUnramifiedAt v then χh.localValue v else 0) *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-(1 - (w_sh.toNat : ℤ) : ℂ)))) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  have hcL_eq' : (cL : ℂ) = L := by
    have hwn : ((w_sh.toNat : ℤ) : ℂ) = (w_sh : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w_sh)
    rw [hcL_eq, hprodS, mul_one, hwn]; rfl
  have hcL_ne : cL ≠ 0 := fun h0 ↦ hL_ne (by rw [← hcL_eq', h0, Rat.cast_zero])
  have hind : inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹ =
      c.ψ⁻¹.comp (classMap (narrowRayModulus_dvd_mul_left 1 c.𝔠)) := by ext x; simp [inducedProdChar]
  have hprod_eq : rayCharToMathlibHecke (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹) =
      rayCharToMathlibHecke c.ψ⁻¹ := by rw [hind, hecke_comp_classMap]
  have hfin_eq : finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹) = c.𝔠 := by
    rw [hind, finCond_comp, finCond_inv]; exact Subtype.ext c.hprim
  have hfin_c : finiteConductor0 c.ψ = c.𝔠 := Subtype.ext c.hprim
  have hgauss : rayCharGaussSum (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹) /
      rayCharGaussSum c.ψ⁻¹ = 1 := by
    rw [rayCharGaussSum_eq_of_hecke hprod_eq, div_self (rayCharGaussSum_ne_zero _)]
  have hhecke_inv : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (η : NarrowRayClassGroup 𝔪 →* ℂˣ) (y),
      rayCharToMathlibHecke η⁻¹ y = (rayCharToMathlibHecke η y)⁻¹ := fun η y ↦ by
    change ((HeckeCharacter.ofRayClassCharacter _ η⁻¹ y : ℂˣ) : ℂ) = _
    rw [HeckeCharacter.ofRayClassCharacter_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
      ← HeckeCharacter.ofRayClassCharacter_apply]; rfl
  have hL_eq' : rayCharLValue (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹))⁻¹
      (1 - (w_sh : ℂ)) = L := by
    have htarget : rayCharToMathlibHecke
        (rayCharPrimFin (inducedProdChar (1 : (Ideal (𝓞 F))⁰) c.𝔠 1 c.ψ⁻¹))⁻¹ =
        rayCharToMathlibHecke c.ψ := by
      ext y; rw [hhecke_inv, congrArg (fun f ↦ f y) (hecke_primFin _),
        congrArg (fun f ↦ f y) hprod_eq, hhecke_inv, inv_inv]
    exact rayCharLValue_eq_of_hecke htarget _
  have hE_nc (𝒜 : CuspRep F) (h𝒜 : 𝒜.toCusp P c.𝔠 ∈ CInftySet c.𝔠 c.𝔠) :
      normConstTerm P w_sh c.𝔠 E 𝒜 =
        (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) *
          evalSignedChar (rayCharPrimFin c.ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ * (cL : ℂ) := by
    have hct := constTerm_gt_one P w_sh (by omega) 1 c.𝔠 1 c.ψ hsgn hprim hnotex 𝒜
    simp only [one_mul] at hct
    have hδ : deltaCInfty P c.𝔠 c.𝔠 𝒜 = 1 := ite_eq_left h𝒜
    have hpd : primesDivNotDiv c.𝔠 (finiteConductor0 (inducedProdChar 1 c.𝔠 1 c.ψ⁻¹)) = ∅ := by
      rw [hfin_eq, primesDivNotDiv, Finset.sdiff_self]
    rw [hct, hδ, one_mul, hpd, eisPVal]; dsimp only
    rw [evalSignedChar_one_all rfl (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) rfl,
      hgauss, hL_eq', hcL_eq']
    simp only [Finset.prod_empty, mul_one]
    rw [hfin_eq, congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ (Ideal.absNorm x.1 : ℂ)) hfin_c,
      div_self (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr c.𝔠.2)),
      one_zpow, mul_one, zpow_neg, zpow_natCast]
  have hE_const : ∀ cl, (qExp P w_sh E).const cl = (2 : ℂ) ^ (-Module.finrank ℚ F : ℤ) * (cL : ℂ) := fun cl ↦ by
    rw [← normConstTerm_stdInftyCuspRep P (ModularFormsChar_le w_sh c.𝔠 _ hE_char) cl,
      hE_nc (stdInftyCuspRep cl) (stdInftyCusp_mem_CInftySet P c.𝔠 c.𝔠 cl), evalSignedChar_stdInftyCuspRep]
    ring
  let scale : ℚ := (2 : ℚ) ^ Module.finrank ℚ F / cL
  obtain ⟨hconst_H, hmap_H⟩ := qExp_map_fix_of_scaled_eis hcL_ne P c.ψ c.hsq E
    (by simpa [one_mul] using qExp_coeff_eisensteinSeries P w_sh 1 c.𝔠 1 c.ψ hE) (funext hE_const)
  refine ⟨(scale : ℂ) • E, (ModularFormsChar w_sh c.𝔠 _).smul_mem _ hE_char, hconst_H, hmap_H,
    fun 𝒜 h𝒜 ↦ ?_⟩
  have hprim_sq : ∀ a : NarrowRayClassGroup (finiteConductor0 c.ψ), (rayCharPrimFin c.ψ)⁻¹ a ^ 2 = 1 := by
    intro a; obtain ⟨q, rfl⟩ := rayClassQuotient_surjective (narrowRayModulus (finiteConductor0 c.ψ)) a
    have hval := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f q) (hecke_primFin c.ψ)
    change ((HeckeCharacter.ofRayClassCharacter _ (rayCharPrimFin c.ψ) q : ℂˣ) : ℂ) =
      ((HeckeCharacter.ofRayClassCharacter _ c.ψ q : ℂˣ) : ℂ) at hval
    rw [HeckeCharacter.ofRayClassCharacter_apply, HeckeCharacter.ofRayClassCharacter_apply] at hval
    rw [MonoidHom.inv_apply, inv_pow, inv_eq_one]; exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, hval, ← Units.val_pow_eq_pow_val, c.hsq, Units.val_one])
  have hI01_mem (𝒜 : CuspRep F) (h𝒜 : 𝒜.toCusp P c.𝔠 ∈ CInftySet c.𝔠 c.𝔠) (ha0 : 𝒜.a ≠ 0) :
      toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜.a ha0) * (cuspB P 𝒜)⁻¹ ∈ idealsPrimeTo (narrowRayModulus c.𝔠) := by
    rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
    intro v hv
    have hvdC : v.asIdeal ∣ cuspC P 𝒜 :=
      ((Modulus.mem_support_iff _ v).mp hv).trans
        ((cInftySet_iff_dvd_cuspC P 1 c.𝔠 𝒜).mp (by rw [one_mul]; exact h𝒜))
    let I₀ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a
    let I₁ : FractionalIdeal (𝓞 F)⁰ F :=
      FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)
    let B : FractionalIdeal (𝓞 F)⁰ F := (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)
    have hK_eq : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜.a ha0) * (cuspB P 𝒜)⁻¹ :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = I₀ * B⁻¹ := by
      simp [I₀, B, coe_toPrincipalIdeal]
    have hcnt_nn : 0 ≤ FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜.a ha0) *
        (cuspB P 𝒜)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hK_eq, ← FractionalIdeal.count_one (R := 𝓞 F) F v]
      exact FractionalIdeal.count_mono F v (hK_eq ▸ Units.ne_zero _)
        ((mul_le_mul_of_nonneg_right le_sup_left zero_le).trans_eq (mul_inv_cancel₀ (Units.ne_zero (cuspB P 𝒜))))
    by_contra hne0
    have hsum1 : I₀ * B⁻¹ ⊔ I₁ * B⁻¹ = 1 := by
      change I₀ * B⁻¹ + I₁ * B⁻¹ = 1; rw [← add_mul]; change B * B⁻¹ = 1; exact mul_inv_cancel₀ (Units.ne_zero _)
    have h1_mem : (1 : F) ∈ ((I₀ * B⁻¹ ⊔ I₁ * B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
      rw [hsum1]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1_mem
    have hx_lt : v.valuation F x < 1 := by
      by_cases hx0 : x = 0; · simp [hx0]
      have hcx := (show 0 < FractionalIdeal.count F v (I₀ * B⁻¹) by rw [← hK_eq]; omega).trans_le
        (FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0)
          (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx))
      rw [valuation_eq_exp_neg_count v hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hy_lt : v.valuation F y < 1 := by
      have hI1_le : I₁ * B⁻¹ ≤ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) :=
        (cuspC_coe_eq (P := P) (𝒜 := 𝒜)).symm.trans_le
          ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (Ideal.le_of_dvd hvdC))
      obtain ⟨y₀, hy₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp (hI1_le hy)
      exact (v.valuation_lt_one_iff_mem y₀).mpr hy₀
    have h1_lt : v.valuation F (x + y) < 1 := (Valuation.map_add _ x y).trans_lt (max_lt hx_lt hy_lt)
    rw [hxy, map_one] at h1_lt; exact lt_irrefl _ h1_lt
  have hev_pm : evalSignedChar (rayCharPrimFin c.ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ = 1 ∨
      evalSignedChar (rayCharPrimFin c.ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ = -1 := by
    refine evalSignedChar_quad_pm_one (rayCharPrimFin c.ψ)⁻¹ hprim_sq 𝒜.a (cuspB P 𝒜)⁻¹
      (fun ha0 ↦ ?_) (fun ha0 ↦ by rw [hfin_c]; exact hI01_mem 𝒜 h𝒜 ha0)
    have hcb : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔ _ = _; simp [ha0]
    have hc_ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := fun h0 ↦
      Units.ne_zero (cuspB P 𝒜) (by rw [hcb, h0])
    have hdvd1 := (cInftySet_iff_dvd_cuspC P 1 c.𝔠 𝒜).mp (by rw [one_mul]; exact h𝒜)
    rw [show cuspC P 𝒜 = 1 from by
      rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 F) (K := F), cuspC_coe_eq, hcb, mul_inv_cancel₀ hc_ne,
        Ideal.one_eq_top, FractionalIdeal.coeIdeal_top], Ideal.one_eq_top] at hdvd1
    exact hfin_c.trans (Subtype.ext ((top_le_iff.mp (Ideal.le_of_dvd hdvd1)).trans Ideal.one_eq_top.symm))
  rw [normConstTerm_smul P (scale : ℂ) (ModularFormsChar_le w_sh c.𝔠 _ hE_char), hE_nc 𝒜 h𝒜]
  have hmul := scale_mul_two_neg_cL F hcL_ne
  dsimp only [scale] at hmul ⊢
  rcases hev_pm with h1' | hm1
  · rw [h1']; left; linear_combination hmul
  · rw [hm1]; right; linear_combination -hmul

end ShiftFormOddChar

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
