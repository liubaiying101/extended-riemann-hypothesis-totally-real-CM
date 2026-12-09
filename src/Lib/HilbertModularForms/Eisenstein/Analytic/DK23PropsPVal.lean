module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE

/-!
# Specializations of `eisPVal` (Dasgupta–Kakde 2023, Proposition 8.4)

Proves `eisPVal_triv_right`, `eisPVal_triv_left`, and `deltaC0_kill_eisPVal`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem eisPVal_triv_right {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k) (hodd : Odd k)
    {𝔠 : (Ideal (𝓞 F))⁰} (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hprim : IsFinitePrimitive ψ) (hoddψ : IsTotallyOddChar ψ)
    (hP : ∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔠.1) (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1)
    (𝒜 : CuspRep F) :
    let 𝔫 := wkLevel 𝔠 T P_dep .psiP
    let ψP := ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))
    deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
        eisPVal P k ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 𝒜 ∅
          (JSet P 𝔫 (prodIdeal P_dep) 𝒜) =
      deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 * (rayCharGaussSum ψ / (Ideal.absNorm 𝔠.1 : ℂ) ^ k) *
        evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) *
        (rayCharLValue ψ⁻¹ (1 - (k : ℂ)) / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ k)) := by
  classical
  let _ := hk; let _ := hodd; let _ := hoddψ; let _ := hT
  intro 𝔫 ψP
  by_cases h0 : 𝒜.toCusp P 𝔫 ∈ C0Set (𝔠 * prodIdeal P_dep) 𝔫
  · have hδ : deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 = 1 := by simp [deltaC0, h0]
    rw [hδ, one_mul, one_mul]
    have h1fin : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := finCond_one
    have hmk1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := by ext x; simp
    have hχprod_hecke : rayCharToMathlibHecke
        (inducedProdChar (𝔠 * prodIdeal P_dep) 1 ψP
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) =
        rayCharToMathlibHecke ψ := by
      have hid : inducedProdChar (𝔠 * prodIdeal P_dep) 1 ψP
          (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹ =
          ψP.comp (classMap (narrowRayModulus_dvd_mul (𝔠 * prodIdeal P_dep) 1)) := by
        ext x; simp [inducedProdChar]
      rw [hid, hecke_comp_classMap, hecke_comp_classMap]
    have hgs_prod : rayCharGaussSum (inducedProdChar (𝔠 * prodIdeal P_dep) 1 ψP
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) = rayCharGaussSum ψ :=
      rayCharGaussSum_eq_of_hecke hχprod_hecke
    have hgs_1 : rayCharGaussSum ((1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) = 1 := by
      rw [inv_one]; exact rayCharGaussSum_one
    have hfc_prod : finiteConductor0 (inducedProdChar (𝔠 * prodIdeal P_dep) 1 ψP
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹) = 𝔠 := by
      rw [finCond_eq_of_hecke hχprod_hecke]
      exact Subtype.ext hprim
    have heval1 : evalSignedChar (rayCharPrimFin (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ))⁻¹
        𝒜.a (cuspB P 𝒜)⁻¹ = 1 := by
      have hcond1 : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := finCond_one
      have aux : ∀ {c : (Ideal (𝓞 F))⁰} (hc : c = 1) (p : NarrowRayClassGroup c →* ℂˣ),
          rayCharToMathlibHecke p = rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) →
          evalSignedChar p⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ = 1 := by
        intro c hc p hp; cases hc
        have hpeq : p = 1 := by
          refine HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus 1) ?_
          ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) hp
        rw [hpeq, inv_one]; exact evalSignedChar_one _ _
      exact aux hcond1 _ (hecke_primFin _)
    have hL : rayCharLValue (rayCharPrimFin (inducedProdChar (𝔠 * prodIdeal P_dep) 1 ψP
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹))⁻¹ (1 - (k : ℂ)) =
        rayCharLValue ψ⁻¹ (1 - (k : ℂ)) :=
      rayCharLValue_eq_of_hecke (hecke_inv_congr
        ((hecke_primFin _).trans hχprod_hecke)) _
    have hjset : JSet P 𝔫 (prodIdeal P_dep) 𝒜 = P_dep :=
      jSet_prodIdeal_eq_of_C0Set P P_dep (dvd_mul_left _ _) h0
    have hprod_dep : (∏ v ∈ JSet P 𝔫 (prodIdeal P_dep) 𝒜,
          ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar (𝔠 * prodIdeal P_dep) 1 ψP
            (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)⁻¹)) v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-k))) =
        ∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ k) := by
      rw [hjset]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [rayCharPrimEval_eq_of_hecke ((hecke_primFin _).trans hχprod_hecke) v,
        rayCharPrimEval_eq_charOnIdeal ψ (hP v hv), zpow_neg, div_eq_mul_inv]
    have heval_c : evalSignedChar ψP (-𝒜.c)
        (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ *
          (FractionalIdeal.mk0 F (finiteConductor0
            (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)))⁻¹) =
        evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) := by
      rw [h1fin, hmk1, inv_one, mul_one]
      let J := periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹
      by_cases ha1 : 𝔠 * prodIdeal P_dep = 1
      · have hc1 : 𝔠 = 1 := by
          apply Subtype.ext
          have hmul : 𝔠.1 * (prodIdeal P_dep).1 = ⊤ := by
            rw [← Submonoid.coe_mul, ha1]; exact Ideal.one_eq_top
          exact (top_le_iff.mp (hmul ▸ Ideal.mul_le_left)).trans Ideal.one_eq_top.symm
        have aux2 : ∀ {c₁ c₂ : (Ideal (𝓞 F))⁰} (h1 : c₁ = 1) (h2 : c₂ = 1)
            (f₁ : NarrowRayClassGroup c₁ →* ℂˣ) (f₂ : NarrowRayClassGroup c₂ →* ℂˣ),
            rayCharToMathlibHecke f₁ = rayCharToMathlibHecke f₂ →
            evalSignedChar f₁ (-𝒜.c) J = evalSignedChar f₂ (-𝒜.c) J := by
          intro c₁ c₂ h1 h2 f₁ f₂ hf; subst h1 h2
          have hfeq : f₁ = f₂ := HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus 1)
            (by ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) hf)
          rw [hfeq]
        exact aux2 ha1 hc1 ψP ψ (hecke_comp_classMap _ ψ)
      · have hc0 : 𝒜.c ≠ 0 := by
          intro hc0_eq
          have hnt : (𝔠 * prodIdeal P_dep).1 ≠ ⊤ := fun ht ↦
            ha1 (Subtype.ext (ht.trans Ideal.one_eq_top.symm))
          obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hnt
          let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, fun hbot ↦
            nonZeroDivisors.ne_zero (𝔠 * prodIdeal P_dep).2 (bot_unique (hbot ▸ hm_le))⟩
          have hv_a : v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1 := Ideal.dvd_iff_le.mpr hm_le
          have hv_n : v.asIdeal ∣ 𝔫.1 := by
            rw [show 𝔫 = 𝔠 * prodIdeal T * prodIdeal P_dep from rfl, mul_right_comm]
            exact dvd_mul_of_dvd_left hv_a _
          have hle : Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) ≤
              Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) := h0 v hv_a hv_n
          have h10 : invCol (cuspRepToGL P 𝒜) 1 v = 0 := by
            rw [(invCol_cuspRepToGL P 𝒜 v).2, hc0_eq, map_zero]
          have h00 : invCol (cuspRepToGL P 𝒜) 0 v = 0 := by
            rw [h10, map_zero] at hle
            exact Valued.v.zero_iff.mp (le_antisymm hle zero_le)
          rcases invCol_ne_zero_pair (cuspRepToGL P 𝒜) v with hne | hne
          · exact hne h00
          · exact hne h10
        have hnc0 : -𝒜.c ≠ 0 := neg_ne_zero.mpr hc0
        let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 (-𝒜.c) hnc0) * J
        have hI_coe : (I : FractionalIdeal (𝓞 F)⁰ F) = (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
          simp only [I, Units.val_mul, J, cuspC_coe_eq, coe_toPrincipalIdeal, Units.val_mk0,
            Units.val_inv_eq_inv_val]
          rw [spanSingleton_neg_eq, mul_assoc]
        have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
          have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
          rw [hI_coe.symm] at hJ0
          exact Units.ne_zero I hJ0
        have hI_mem_a : I ∈ idealsPrimeTo (narrowRayModulus (𝔠 * prodIdeal P_dep)) :=
          TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
            have hhv_a : v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1 :=
              (Modulus.mem_support_iff _ v).mp hv
            have hhv_n : v.asIdeal ∣ 𝔫.1 := by
              rw [show 𝔫 = 𝔠 * prodIdeal T * prodIdeal P_dep from rfl, mul_right_comm]
              exact dvd_mul_of_dvd_left hhv_a _
            have hle := h0 v hhv_a hhv_n
            have hndvd : ¬ v.asIdeal ∣ cuspC P 𝒜 := fun hd ↦
              not_le_of_gt ((cuspC_dvd_iff_val_lt P 𝒜 hc0 v).mp hd) hle
            rw [hI_coe]
            exact (FractionalIdeal.count_coeIdeal_eq_zero_iff hc_ne).mpr hndvd
        have hI_mem_c : I ∈ idealsPrimeTo (narrowRayModulus 𝔠) :=
          TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦
            TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI_mem_a v
              (Modulus.support_mono (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)) hv)
        simp only [evalSignedChar, hnc0, ↓reduceDIte]
        congr 1
        · refine Finset.prod_congr rfl fun w _ ↦ ?_
          split_ifs
          · rfl
          · rw [charSign_comp_classMap]
        · change charOnFracIdeal ψP I = charOnFracIdeal ψ I
          simp only [charOnFracIdeal, hI_mem_a, hI_mem_c, ↓reduceDIte]
          change (ψ (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep))
            (rayClassMk (narrowRayModulus (𝔠 * prodIdeal P_dep)) ⟨I, hI_mem_a⟩)) : ℂ) = _
          rw [classMap_rayClassMk]
          exact congrArg (fun x ↦ (ψ (rayClassMk (narrowRayModulus 𝔠) x) : ℂ))
            (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
    rw [eisPVal]; dsimp only
    rw [hgs_prod, hgs_1, div_one, heval1, mul_one, heval_c, hL,
      Finset.prod_empty, mul_one, hprod_dep, hfc_prod, h1fin, show ((1 : (Ideal (𝓞 F))⁰).1) = ⊤ from
        Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, one_div]
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_zpow]
    ring
  · have hδ : deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 = 0 := by simp [deltaC0, h0]
    simp [hδ]

theorem eisPVal_triv_left {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (𝒜 : CuspRep F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    eisPVal P 1 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ 𝒜 S ∅ =
      evalSignedChar (rayCharPrimFin ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
        (rayCharLValue ψ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval ψ v)) := by
  classical
  have hχprod_hecke : rayCharToMathlibHecke
      (inducedProdChar 1 𝔠 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹) =
      rayCharToMathlibHecke ψ⁻¹ := by
    have hid : inducedProdChar 1 𝔠 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹ =
        ψ⁻¹.comp (classMap (narrowRayModulus_dvd_mul_left 1 𝔠)) := by
      ext x; simp [inducedProdChar]
    rw [hid, hecke_comp_classMap]
  have hgs_eq : rayCharGaussSum (inducedProdChar 1 𝔠
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹) = rayCharGaussSum ψ⁻¹ :=
    rayCharGaussSum_eq_of_hecke hχprod_hecke
  have hgs_div : rayCharGaussSum (inducedProdChar 1 𝔠
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹) / rayCharGaussSum ψ⁻¹ = 1 := by
    rw [hgs_eq, div_self (rayCharGaussSum_ne_zero ψ⁻¹)]
  have hfc_eq : finiteConductor0 (inducedProdChar 1 𝔠
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹) = finiteConductor0 ψ := by
    rw [finCond_eq_of_hecke hχprod_hecke, finCond_inv]
  have hnorm_ne : (Ideal.absNorm (finiteConductor0 ψ).1 : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (finiteConductor0 ψ).2)
  have hnorm_div : (((Ideal.absNorm (finiteConductor0 ψ).1 : ℂ) /
      (Ideal.absNorm (finiteConductor0 (inducedProdChar 1 𝔠
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹)).1 : ℂ)) ^ (1 : ℤ)) = 1 := by
    rw [hfc_eq, div_self hnorm_ne, one_zpow]
  have heval_c : evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (-𝒜.c)
      (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F (finiteConductor0 ψ))⁻¹) = 1 :=
    evalSignedChar_one _ _
  have hprim_hecke : rayCharToMathlibHecke (rayCharPrimFin (inducedProdChar 1 𝔠
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹))⁻¹ =
      rayCharToMathlibHecke ψ := by
    have h1 := hecke_inv_congr ((hecke_primFin _).trans hχprod_hecke)
    rwa [inv_inv] at h1
  have hL : rayCharLValue (rayCharPrimFin (inducedProdChar 1 𝔠
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹))⁻¹ (1 - ((1 : ℤ) : ℂ)) =
      rayCharLValue ψ 0 := by
    rw [Int.cast_one, sub_self, rayCharLValue_eq_of_hecke hprim_hecke]
  have hprod : (∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 1 𝔠
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψ⁻¹))⁻¹ v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1))) =
      ∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval ψ v) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [sub_self, zpow_zero, mul_one, rayCharPrimEval_eq_of_hecke hprim_hecke v]
  rw [eisPVal]; dsimp only
  rw [hgs_div, hnorm_div, heval_c, hL, hprod, Finset.prod_empty, mul_one, div_eq_mul_inv]
  ring

theorem deltaC0_kill_eisPVal {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ)
    {𝔠 : (Ideal (𝓞 F))⁰} (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (𝒜 : CuspRep F) :
    let 𝔫 := wkLevel 𝔠 T P_dep .psiP
    let ψP := ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))
    deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
        eisPVal P k ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 𝒜 ∅
          (JSet P 𝔫 (prodIdeal P_dep) 𝒜) =
      eisPVal P k ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 𝒜 ∅
        (JSet P 𝔫 (prodIdeal P_dep) 𝒜) := by
  classical
  intro 𝔫 ψP
  by_cases h0 : 𝒜.toCusp P 𝔫 ∈ C0Set (𝔠 * prodIdeal P_dep) 𝔫
  · simp [deltaC0, h0]
  · have hδ : deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 = 0 := by simp [deltaC0, h0]
    rw [hδ, zero_mul]
    have hnot : ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1 ∧
        v.asIdeal ∣ 𝔫.1 ∧ Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) < Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) := by
      by_contra h; push Not at h
      exact h0 (fun v hva hvn ↦ h v hva hvn)
    obtain ⟨v, hva, _, hvlt⟩ := hnot
    have ha_ne1 : 𝔠 * prodIdeal P_dep ≠ 1 := fun h1 ↦ by
      have hva' : v.asIdeal ∣ ((1 : (Ideal (𝓞 F))⁰).1) := congrArg Subtype.val h1 ▸ hva
      rw [OneMemClass.coe_one, Ideal.one_eq_top] at hva'
      exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hva'))
    have h1fin : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := finCond_one
    have hmk1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := by ext x; simp
    have heval0 : evalSignedChar ψP (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ *
        (FractionalIdeal.mk0 F (finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)))⁻¹) = 0 := by
      rw [h1fin, hmk1, inv_one, mul_one]
      by_cases hc0 : 𝒜.c = 0
      · simp [evalSignedChar, hc0, ha_ne1]
      · have hnc0 : -𝒜.c ≠ 0 := neg_ne_zero.mpr hc0
        let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
          toPrincipalIdeal (𝓞 F) F (Units.mk0 (-𝒜.c) hnc0) * (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹)
        have hI_coe : (I : FractionalIdeal (𝓞 F)⁰ F) = (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
          simp only [I, Units.val_mul, cuspC_coe_eq, coe_toPrincipalIdeal, Units.val_mk0,
            Units.val_inv_eq_inv_val]
          rw [spanSingleton_neg_eq, mul_assoc]
        have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
          have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
          rw [hI_coe.symm] at hJ0
          exact Units.ne_zero I hJ0
        have hv_dvd : v.asIdeal ∣ cuspC P 𝒜 := (cuspC_dvd_iff_val_lt P 𝒜 hc0 v).mpr hvlt
        have hnotmem : I ∉ idealsPrimeTo (narrowRayModulus (𝔠 * prodIdeal P_dep)) := fun hmem ↦ by
          have hcz := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v
            ((Modulus.mem_support_iff _ v).mpr hva)
          rw [hI_coe] at hcz
          exact ((FractionalIdeal.count_coeIdeal_eq_zero_iff hc_ne).mp hcz) hv_dvd
        simp only [evalSignedChar, hnc0, ↓reduceDIte]
        change _ * charOnFracIdeal ψP I = 0
        simp [charOnFracIdeal, hnotmem]
    symm
    rw [eisPVal]; dsimp only
    rw [heval0]; ring

end Lib.HilbertModularForms
