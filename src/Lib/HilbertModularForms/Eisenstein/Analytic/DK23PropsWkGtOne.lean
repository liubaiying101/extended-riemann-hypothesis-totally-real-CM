module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsPVal
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaisedConst
import Lib.HilbertModularForms.Eisenstein.Analytic.NormConstTerm

/-!
# Constant Terms of `W_k` for `k > 1` (Dasgupta–Kakde 2023, Proposition 8.6)

Computes the normalized constant term of `W_k(ψ_{P_dep}, 1)` for odd `k > 1` at an arbitrary
cusp `𝒜`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

/-- DK23 Prop 8.6 (Dasgupta–Kakde (2023), `Change 76`): constant terms of `W_k(ψ_{P_dep}, 1)` for
odd `k > 1`. -/
theorem constTerm_analyticWk_gt_one (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (hodd : Odd k)
    (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hprim : IsFinitePrimitive ψ) (hoddψ : IsTotallyOddChar ψ)
    (hP : ∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔠.1) (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1)
    (𝒜 : CuspRep F) :
    let 𝔫 := wkLevel 𝔠 T P_dep .psiP
    normConstTerm P k 𝔫 (analyticWk P k 𝔠 T P_dep ψ .psiP) 𝒜 =
      deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
        (rayCharGaussSum ψ / (Ideal.absNorm 𝔠.1 : ℂ) ^ k) *
        evalSignedChar ψ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) *
        (rayCharLValue ψ⁻¹ (1 - (k : ℂ)) / (2 : ℂ) ^ Module.finrank ℚ F) *
        (∏ v ∈ P_dep, ((1 : ℂ) - charOnIdeal ψ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ k)) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ k)) := by
  classical
  intro 𝔫
  let ψP := ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))
  have hodd_k : (k : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hodd; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hsgn : HasCompatibleSign k ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :=
    fun w ↦ by rw [charSign_comp_classMap, hoddψ w, charSign_one, add_zero, hodd_k]
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor ψP = Modulus.one F ∧
      RayClassCharacter.conductor (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = Modulus.one F) := by
    rintro ⟨_, hk2, _⟩; exact absurd (hk2 ▸ hodd) (by decide)
  have hE : HasEisensteinSeries P k (𝔠 * prodIdeal P_dep) 1 ψP 1 :=
    hasEisenstein_all P k (by omega) (𝔠 * prodIdeal P_dep) 1 ψP 1 hsgn hnotex
  have hEmem := eisensteinSeries_mem P k (𝔠 * prodIdeal P_dep) 1 ψP 1 hE
  have hlev : ∀ S ∈ T.powerset, levelRaise k (prodIdeal S)
      (eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1 ψP 1) ∈ ModularForms k (K1 𝔫) := fun S hS ↦ by
    have hdvd : ((𝔠 * prodIdeal P_dep * 1) * prodIdeal S).1 ∣ 𝔫.1 := by
      have h1 : (𝔠 * prodIdeal P_dep * 1) * prodIdeal S = 𝔠 * prodIdeal S * prodIdeal P_dep := by
        rw [mul_one, mul_right_comm]
      rw [h1, show 𝔫 = 𝔠 * prodIdeal T * prodIdeal P_dep from rfl]
      change 𝔠.1 * (prodIdeal S).1 * (prodIdeal P_dep).1 ∣ 𝔠.1 * (prodIdeal T).1 * (prodIdeal P_dep).1
      exact mul_dvd_mul_right (mul_dvd_mul_left _ (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS))) _
    exact ModularForms_antitone k (K1_antitone_of_dvd hdvd) (levelRaise_mem hEmem.1)
  have hmem : ∀ S ∈ T.powerset, smoothCoeff k ψ S • levelRaise k (prodIdeal S)
      (eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1 ψP 1) ∈ ModularForms k (K1 𝔫) := fun S hS ↦
    Submodule.smul_mem _ _ (hlev S hS)
  have hsum : normConstTerm P k 𝔫 (analyticWk P k 𝔠 T P_dep ψ .psiP) 𝒜 =
      ∑ S ∈ T.powerset, smoothCoeff k ψ S * normConstTerm P k 𝔫
        (levelRaise k (prodIdeal S) (eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1 ψP 1)) 𝒜 := by
    simp only [analyticWk, eisensteinVariant, analyticW, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [normConstTerm_sum P T.powerset _ hmem 𝒜]
    exact Finset.sum_congr rfl fun S hS ↦ normConstTerm_smul P _ (hlev S hS) 𝒜
  have hfc_psiP : finiteConductor0 ψP = 𝔠 := by
    rw [finCond_comp]; exact Subtype.ext hprim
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
  have hcop_psiP : IsCoprime (finiteConductor0 ψP).1 (imprimitivePart ψP).1 := by
    rw [hfc_psiP, himp_psiP]; exact isCoprime_prodIdeal hP
  have hcop_cT : IsCoprime ((𝔠 * prodIdeal P_dep) * 1).1 (prodIdeal T).1 := by
    rw [mul_one]; exact isCoprime_prodIdeal hT
  have hsqT : Squarefree (prodIdeal T).1 := squarefree_prodIdeal T
  have hterm : ∀ S ∈ T.powerset,
      normConstTerm P k 𝔫 (levelRaise k (prodIdeal S) (eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1 ψP 1)) 𝒜 =
        (deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
          eisPVal P k ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 𝒜 ∅
            (JSet P 𝔫 (prodIdeal P_dep) 𝒜)) *
          (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
          (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal)⁻¹) := fun S hS ↦ by
    have hct := constTerm_levelRaised_gt_one P k hk (𝔠 * prodIdeal P_dep) 1 (prodIdeal T) (prodIdeal S)
      ψP 1 hsgn (by rw [hfc_1]; exact hcop_1 _) (by rw [himp_psiP]; exact squarefree_prodIdeal P_dep)
      hcop_psiP (by rw [himp_1]; exact hsq1) (by rw [hfc_1, himp_1]; exact hcop_1 _)
      (by rw [himp_1]; exact (hcop_1 _).symm) hsqT hcop_cT
      (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS)) hnotex 𝒜
    have hneq : (𝔠 * prodIdeal P_dep) * 1 * prodIdeal T = 𝔫 := by
      rw [mul_one]; exact mul_right_comm _ _ _
    rw [hneq] at hct
    have hkill := deltaC0_kill_eisPVal P k T P_dep ψ 𝒜
    dsimp only at hkill
    rw [hct, hfc_1, deltaCInfty_one, one_mul, himp_1, jSetCompl_one, jSet_one, Finset.prod_empty,
      mul_one, himp_psiP]
    nth_rw 1 [← hkill]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [charOnIdeal_one_prime, one_mul]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvT : v ∈ T := Finset.mem_powerset.mp hS (prime_dvd_prodIdeal_iff.mp
        ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))
      congr 1
      rw [← rayCharPrimEval_eq_charOnIdeal ψP (hT v hvT),
        rayCharPrimEval_eq_of_hecke (hecke_comp_classMap _ ψ) v,
        rayCharPrimEval_eq_charOnIdeal ψ fun hd ↦ hT v hvT (dvd_mul_of_dvd_left hd _)]
  rw [hsum]
  have hsum2 : (∑ S ∈ T.powerset, smoothCoeff k ψ S * normConstTerm P k 𝔫
        (levelRaise k (prodIdeal S) (eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1 ψP 1)) 𝒜) =
      (deltaC0 P (𝔠 * prodIdeal P_dep) 𝔫 𝒜 *
        eisPVal P k ψP (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) 𝒜 ∅
          (JSet P 𝔫 (prodIdeal P_dep) 𝒜)) *
        ∑ S ∈ T.powerset, (-1 : ℂ) ^ S.card *
          (∏ v ∈ S, (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)) *
          (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
          (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hterm S hS, smoothCoeff]
    have hpow : ∀ v : HeightOneSpectrum (𝓞 F),
        (Ideal.absNorm v.asIdeal : ℂ) ^ k.toNat = (Ideal.absNorm v.asIdeal : ℂ) ^ k := fun v ↦ by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [hpow]
    exact (fun a b c d : ℂ ↦ by ring : ∀ a b c d : ℂ, a * (b * c * d) = b * (a * c * d)) _ _ _ _
  have hpart : ∀ v ∈ T, v.asIdeal ∣ 𝔫.1 := fun v hv ↦ by
    rw [show 𝔫 = 𝔠 * prodIdeal T * prodIdeal P_dep from rfl]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hv) _) _
  rw [hsum2, powerset_jSet_sum P 𝔫 T 𝒜 hpart
      (fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)
      (fun v ↦ ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹)
      (fun v ↦ (charOnIdeal ψ v.asIdeal)⁻¹),
    eisPVal_triv_right P (by omega) hodd T P_dep ψ hprim hoddψ hP hT 𝒜]
  have hJ0_simp : (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜,
        ((1 : ℂ) - charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k *
          ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹)) =
      ∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (absNorm_ne_zero_C v)), mul_one]
  have hJinf_simp : (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜,
        ((1 : ℂ) - charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k *
          (charOnIdeal ψ v.asIdeal)⁻¹)) =
      ∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ k) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvT : v ∈ T := prime_dvd_prodIdeal_iff.mp ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1)
    have hne : charOnIdeal ψ v.asIdeal ≠ 0 := charOnIdeal_ne_zero ψ fun hd ↦ hT v hvT (dvd_mul_of_dvd_left hd _)
    rw [mul_comm (charOnIdeal ψ v.asIdeal), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hJ0_simp, hJinf_simp]
  exact (mul_assoc _ _ _).symm

end Lib.HilbertModularForms
