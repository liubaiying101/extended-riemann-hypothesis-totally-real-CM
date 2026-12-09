module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsPVal
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaisedConst
import Lib.HilbertModularForms.Eisenstein.Analytic.NormConstTerm

/-!
# Constant Terms of `W_1` at Arbitrary Cusps (Dasgupta–Kakde 2023, Proposition 8.7)

Computes the normalized constant term of `W_1(ψ_{P_dep}, 1)` at an arbitrary cusp `𝒜`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

/-- DK23 Prop 8.7 (Dasgupta–Kakde (2023), `Change 74`): constant terms of `W_1(ψ_{P_dep}, 1)`. -/
theorem constTerm_analyticWk_eq_one (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (hprim : IsFinitePrimitive ψ) (hoddψ : IsTotallyOddChar ψ)
    (hP : ∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔠.1) (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1)
    (𝒜 : CuspRep F) :
    let 𝔫 := wkLevel 𝔠 T P_dep .psiP
    normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T P_dep ψ .psiP) 𝒜 =
      deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 * (rayCharGaussSum ψ / (Ideal.absNorm 𝔠.1 : ℂ)) *
        evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) *
        (rayCharLValue ψ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ))) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ))) +
      deltaCInfty P (𝔠 * prodIdeal T) 𝔫 𝒜 * evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
        (rayCharLValueST ψ ∅ T 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) := by
  classical
  intro 𝔫
  let ψP := ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))
  have hsgn : HasCompatibleSign 1 ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :=
    fun w ↦ by rw [charSign_comp_classMap, hoddψ w, charSign_one, add_zero]; rfl
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (1 : ℤ) = 2 ∧
      RayClassCharacter.conductor ψP = Modulus.one F ∧
      RayClassCharacter.conductor (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = Modulus.one F) := by
    rintro ⟨_, h12, _⟩; exact absurd h12 (by decide)
  have hE : HasEisensteinSeries P 1 (𝔠 * prodIdeal P_dep) 1 ψP 1 :=
    hasEisenstein_all P 1 le_rfl (𝔠 * prodIdeal P_dep) 1 ψP 1 hsgn hnotex
  have hEmem := eisensteinSeries_mem P 1 (𝔠 * prodIdeal P_dep) 1 ψP 1 hE
  have hlev : ∀ S ∈ T.powerset, levelRaise 1 (prodIdeal S)
      (eisensteinSeries P 1 (𝔠 * prodIdeal P_dep) 1 ψP 1) ∈ ModularForms 1 (K1 𝔫) := fun S hS ↦ by
    have hdvd : ((𝔠 * prodIdeal P_dep * 1) * prodIdeal S).1 ∣ 𝔫.1 := by
      have h1 : (𝔠 * prodIdeal P_dep * 1) * prodIdeal S = 𝔠 * prodIdeal S * prodIdeal P_dep := by
        rw [mul_one, mul_right_comm]
      rw [h1, show 𝔫 = 𝔠 * prodIdeal T * prodIdeal P_dep from rfl]
      change 𝔠.1 * (prodIdeal S).1 * (prodIdeal P_dep).1 ∣ 𝔠.1 * (prodIdeal T).1 * (prodIdeal P_dep).1
      exact mul_dvd_mul_right (mul_dvd_mul_left _ (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS))) _
    exact ModularForms_antitone 1 (K1_antitone_of_dvd hdvd) (levelRaise_mem hEmem.1)
  have hmem : ∀ S ∈ T.powerset, smoothCoeff 1 ψ S • levelRaise 1 (prodIdeal S)
      (eisensteinSeries P 1 (𝔠 * prodIdeal P_dep) 1 ψP 1) ∈ ModularForms 1 (K1 𝔫) := fun S hS ↦
    Submodule.smul_mem _ _ (hlev S hS)
  have hsum : normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T P_dep ψ .psiP) 𝒜 =
      ∑ S ∈ T.powerset, smoothCoeff 1 ψ S * normConstTerm P 1 𝔫
        (levelRaise 1 (prodIdeal S) (eisensteinSeries P 1 (𝔠 * prodIdeal P_dep) 1 ψP 1)) 𝒜 := by
    simp only [analyticWk, eisensteinVariant, analyticW, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [normConstTerm_sum P T.powerset _ hmem 𝒜]
    exact Finset.sum_congr rfl fun S hS ↦ normConstTerm_smul P _ (hlev S hS) 𝒜
  have hfc_psiP : finiteConductor0 ψP = 𝔠 := by rw [finCond_comp]; exact Subtype.ext hprim
  have himp_psiP : imprimitivePart ψP = prodIdeal P_dep := by
    rw [imprimitivePart, hfc_psiP, mul_comm]; exact idealDiv_mul_right _ _
  have hcop_1 : ∀ x : Ideal (𝓞 F), IsCoprime x (1 : (Ideal (𝓞 F))⁰).1 := fun _ ↦
    isCoprime_one_right
  have hsq1 : Squarefree (1 : (Ideal (𝓞 F))⁰).1 := by
    rw [show (1 : (Ideal (𝓞 F))⁰).1 = (prodIdeal (F := F) ∅).1 from by simp [prodIdeal]]
    exact squarefree_prodIdeal ∅
  have hfc_1 : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := finCond_one
  have himp_1 : imprimitivePart (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := by
    rw [imprimitivePart, hfc_1]; exact idealDiv_one_one
  have hchar_eq : ∀ v ∈ T, charOnIdeal ψP v.asIdeal = charOnIdeal ψ v.asIdeal := fun v hvT ↦ by
    rw [← rayCharPrimEval_eq_charOnIdeal ψP (hT v hvT),
      rayCharPrimEval_eq_of_hecke (hecke_comp_classMap _ ψ) v,
      rayCharPrimEval_eq_charOnIdeal ψ fun hd ↦ hT v hvT (dvd_mul_of_dvd_left hd _)]
  have heis_left : eisPVal P 1 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) ψP 𝒜
      (JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜) ∅ =
      evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ * (rayCharLValue ψ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
        ∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal) := by
    rw [eisPVal_triv_left]
    have hL : rayCharLValue ψP 0 = rayCharLValue ψ 0 :=
      rayCharLValue_eq_of_hecke (hecke_comp_classMap _ ψ) 0
    have hev : evalSignedChar (rayCharPrimFin ψP)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ =
        evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ := by
      have aux : ∀ {c : (Ideal (𝓞 F))⁰} (hc : c = 𝔠) (p : NarrowRayClassGroup c →* ℂˣ),
          rayCharToMathlibHecke p = rayCharToMathlibHecke ψ →
          evalSignedChar p⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ = evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ := by
        intro c hc p hp; cases hc
        have hpeq : p = ψ := HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus 𝔠)
          (by ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) hp)
        rw [hpeq]
      exact aux hfc_psiP (rayCharPrimFin ψP) ((hecke_primFin ψP).trans (hecke_comp_classMap _ ψ))
    have hprod : (∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - rayCharPrimEval ψP v)) =
        ∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvP : v ∈ P_dep := prime_dvd_prodIdeal_iff.mp ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1)
      rw [rayCharPrimEval_eq_of_hecke (hecke_comp_classMap _ ψ) v,
        rayCharPrimEval_eq_charOnIdeal ψ (hP v hvP)]
    rw [hL, hev, hprod]
  let T₁ := deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
    eisPVal P 1 ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 𝒜 ∅
      (JSet P 𝔫 (prodIdeal P_dep) 𝒜)
  let T₂ := deltaCInfty P 𝔠 𝔫 𝒜 * evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
    (rayCharLValue ψ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
    (∏ v ∈ JSet P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
    (∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal))
  have hterm : ∀ S ∈ T.powerset,
      smoothCoeff 1 ψ S * normConstTerm P 1 𝔫
        (levelRaise 1 (prodIdeal S) (eisensteinSeries P 1 (𝔠 * prodIdeal P_dep) 1 ψP 1)) 𝒜 =
      T₁ * ((-1 : ℂ) ^ S.card * (∏ v ∈ S, charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ)) *
          (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (Ideal.absNorm v.asIdeal : ℂ)⁻¹) *
          (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal)⁻¹)) +
      T₂ * ((-1 : ℂ) ^ S.card * (∏ v ∈ S, charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ)) *
          (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
          (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (1 : ℂ))) := fun S hS ↦ by
    have hct := constTerm_levelRaised_eq_one P (𝔠 * prodIdeal P_dep) 1 (prodIdeal T) (prodIdeal S)
      ψP 1 hsgn (hcop_1 _) (by rw [himp_psiP]; exact squarefree_prodIdeal P_dep)
      (by rw [hfc_psiP, himp_psiP]; exact isCoprime_prodIdeal hP)
      (by rw [himp_1]; exact hsq1) (by rw [hfc_1, himp_1]; exact hcop_1 _)
      (squarefree_prodIdeal T) (by rw [mul_one]; exact isCoprime_prodIdeal hT)
      (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS)) 𝒜
    have hneq : (𝔠 * prodIdeal P_dep) * 1 * prodIdeal T = 𝔫 := by
      rw [mul_one]; exact mul_right_comm _ _ _
    rw [hneq] at hct
    rw [hct, hfc_1, hfc_psiP, himp_1, himp_psiP, deltaCInfty_one, deltaC0_one,
      jSetCompl_one, jSet_one, Finset.prod_empty, mul_one, mul_one, heis_left]
    simp only [mul_one]
    have hpow : smoothCoeff 1 ψ S = (-1 : ℂ) ^ S.card *
        ∏ v ∈ S, charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) := by
      simp [smoothCoeff]
    have h1a : (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) =
        ∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (Ideal.absNorm v.asIdeal : ℂ)⁻¹ := by
      refine Finset.prod_congr rfl fun v _ ↦ by rw [charOnIdeal_one_prime, one_mul]
    have h1b : (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψP v.asIdeal)⁻¹) =
        ∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal)⁻¹ := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvT := Finset.mem_powerset.mp hS (prime_dvd_prodIdeal_iff.mp
        ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))
      rw [hchar_eq v hvT]
    have h2a : (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψP v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) =
        ∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹ := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvT := Finset.mem_powerset.mp hS (prime_dvd_prodIdeal_iff.mp
        ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))
      rw [hchar_eq v hvT]
    have h2b : (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜,
        (charOnIdeal (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) v.asIdeal)⁻¹) =
        ∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (1 : ℂ) := by
      refine Finset.prod_congr rfl fun v _ ↦ by rw [charOnIdeal_one_prime, inv_one]
    rw [hpow, h1a, h1b, h2a, h2b]
    dsimp only [T₁, T₂]
    rw [mul_add]
    congr 1
    · exact (fun w t a b : ℂ ↦ by ring : ∀ w t a b : ℂ, w * (t * a * b) = t * (w * a * b)) _ _ _ _
    · exact (fun w d e l pinf pj0 p2a p2b : ℂ ↦ by ring :
        ∀ w d e l pinf pj0 p2a p2b : ℂ,
          w * (d * (e * l * pinf) * pj0 * p2a * p2b) = (d * e * l * pj0 * pinf) * (w * p2a * p2b))
        _ _ _ _ _ _ _ _
  rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart : ∀ v ∈ T, v.asIdeal ∣ 𝔫.1 := fun v hv ↦ by
    rw [show 𝔫 = 𝔠 * prodIdeal T * prodIdeal P_dep from rfl]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hv) _) _
  rw [powerset_jSet_sum P 𝔫 T 𝒜 hpart
      (fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))
      (fun v ↦ (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
      (fun v ↦ (charOnIdeal ψ v.asIdeal)⁻¹),
    powerset_jSet_sum P 𝔫 T 𝒜 hpart
      (fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))
      (fun v ↦ (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)
      (fun _ ↦ (1 : ℂ))]
  have hS1 : T₁ * ((∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) * (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) * (charOnIdeal ψ v.asIdeal)⁻¹))) =
      deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 * (rayCharGaussSum ψ / (Ideal.absNorm 𝔠.1 : ℂ)) *
        evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) *
        (rayCharLValue ψ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ))) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ))) := by
    have h0' : (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) * (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) =
        ∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal) :=
      Finset.prod_congr rfl fun v _ ↦ by
        rw [mul_assoc, mul_inv_cancel₀ (absNorm_ne_zero_C v), mul_one]
    have hinf' : (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) * (charOnIdeal ψ v.asIdeal)⁻¹)) =
        ∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)) :=
      Finset.prod_congr rfl fun v hv ↦ by
        have hvT := prime_dvd_prodIdeal_iff.mp ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1)
        have hne := charOnIdeal_ne_zero ψ fun hd ↦ hT v hvT (dvd_mul_of_dvd_left hd _)
        rw [mul_comm (charOnIdeal ψ v.asIdeal), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have he := eisPVal_triv_right P (k := 1) le_rfl (⟨0, by ring⟩ : Odd (1 : ℤ))
      T P_dep ψ hprim hoddψ hP hT 𝒜
    dsimp only at he; simp only [zpow_one, Int.cast_one, sub_self] at he
    change T₁ * _ = _; dsimp only [T₁]; rw [he, h0', hinf']
    exact (mul_assoc _ _ _).symm
  have hS2 : T₂ * ((∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) * (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) * 1))) =
      deltaCInfty P (𝔠 * prodIdeal T) 𝔫 𝒜 * evalSignedChar ψ⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
        (rayCharLValueST ψ ∅ T 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal P_dep) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) := by
    have hT_c : ∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠.1 := fun v hv hd ↦ hT v hv (dvd_mul_of_dvd_left hd _)
    by_cases hJ0 : JSet P 𝔫 (prodIdeal T) 𝒜 = ∅
    · have hJinf : JSetCompl P 𝔫 (prodIdeal T) 𝒜 = T := by
        ext v; simp only [JSetCompl, Finset.mem_filter, Modulus.mem_support_iff]
        rw [show (narrowRayModulus (prodIdeal T)).finitePart = (prodIdeal T).1 from rfl,
          prime_dvd_prodIdeal_iff]
        refine ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, (cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v hv) 𝒜).mpr
          fun h0 ↦ Finset.notMem_empty v (hJ0 ▸ Finset.mem_filter.mpr
            ⟨(Modulus.mem_support_iff _ v).mpr (prime_dvd_prodIdeal_iff.mpr hv), h0⟩)⟩⟩
      have hdelta : deltaCInfty P 𝔠 𝔫 𝒜 = deltaCInfty P (𝔠 * prodIdeal T) 𝔫 𝒜 := by
        have hc : 𝒜.toCusp P 𝔫 ∈ CInftySet (𝔠 * prodIdeal T) 𝔫 ↔ 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔠 𝔫 := by
          rw [cInftySet_mul_prodIdeal P T hT_c 𝒜]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v hv ↦ by
            have := Finset.mem_filter.mp (hJinf ▸ hv); exact this.2⟩⟩
        simp [deltaCInfty, hc]
      have hST : rayCharLValueST ψ ∅ T 0 = rayCharLValue ψ 0 *
          ∏ v ∈ T, ((1 : ℂ) - charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ)) := by
        simp only [rayCharLValueST, Finset.prod_empty, mul_one, sub_zero, Complex.cpow_one]
        congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
        rw [rayCharPrimEval_eq_charOnIdeal ψ (hT_c v hv)]
      rw [hJ0, Finset.prod_empty, one_mul, hJinf]
      dsimp only [T₂]; rw [hdelta, hST]
      simp only [mul_one]
      exact (fun a b l d x y p : ℂ ↦ by ring :
        ∀ a b l d x y p : ℂ, a * b * (l / d) * x * y * p = a * b * ((l * p) / d) * x * y)
        _ _ _ _ _ _ _
    · obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hJ0
      have hv₀T : v₀ ∈ T := prime_dvd_prodIdeal_iff.mp
        ((Modulus.mem_support_iff _ v₀).mp (Finset.mem_filter.mp hv₀).1)
      have hv₀_0 : 𝒜.toCusp P 𝔫 ∈ C0Set (primeIdeal0 v₀) 𝔫 := (Finset.mem_filter.mp hv₀).2
      have hnot_inf : 𝒜.toCusp P 𝔫 ∉ CInftySet (𝔠 * prodIdeal T) 𝔫 := fun hinf ↦
        ((cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v₀ hv₀T) 𝒜).mp
          (((cInftySet_mul_prodIdeal P T hT_c 𝒜).mp hinf).2 v₀ hv₀T)) hv₀_0
      have hdelta0 : deltaCInfty P (𝔠 * prodIdeal T) 𝔫 𝒜 = 0 := by simp [deltaCInfty, hnot_inf]
      have hne0 : charOnIdeal ψ v₀.asIdeal * (Ideal.absNorm v₀.asIdeal : ℂ) ≠ 0 :=
        mul_ne_zero (charOnIdeal_ne_zero ψ (hT_c v₀ hv₀T)) (absNorm_ne_zero_C v₀)
      have hzero : (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) * (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)) = 0 :=
        Finset.prod_eq_zero hv₀ (by rw [mul_inv_cancel₀ hne0, sub_self])
      rw [hzero, zero_mul, mul_zero, hdelta0, zero_mul, zero_mul, zero_mul, zero_mul]
  rw [hS1, hS2]

end Lib.HilbertModularForms
