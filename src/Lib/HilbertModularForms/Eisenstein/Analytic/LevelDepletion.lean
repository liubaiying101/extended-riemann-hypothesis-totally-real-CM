module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein

/-!
# Möbius depletion identities for Hilbert Eisenstein series (`DK21` eqs. (e:level), (e:b1gen))

Proves left character depletion (`eisensteinSeries_deplete_left`) and right character depletion
(`eisensteinSeries_deplete_right`) expressing imprimitive Eisenstein series as explicit finite
linear combinations of level-raised primitive series.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Left character depletion identity (`DK21` eq. (e:level)):
`E_k((χ₁)_S, χ₂) = ∑_{T ⊆ S} (-1)^|T| χ₁(∏ T) E_k(χ₁, χ₂)|_{∏ T}`. -/
theorem eisensteinSeries_deplete_left (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔫₁.1)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    eisensteinSeries P k (𝔫₁ * prodIdeal S) 𝔫₂
        (χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ (prodIdeal S)))) χ₂ =
      ∑ T ∈ S.powerset,
        ((-1 : ℂ) ^ T.card * charOnIdeal χ₁ (prodIdeal T).1) •
          levelRaise k (prodIdeal T) (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂) := by
  classical
  let _ := hS
  have hE := hasEisenstein_all P k hk 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hnotex
  have hEmem := eisensteinSeries_mem P k 𝔫₁ 𝔫₂ χ₁ χ₂ hE
  have hRHS_mem : (∑ T ∈ S.powerset, ((-1 : ℂ) ^ T.card * charOnIdeal χ₁ (prodIdeal T).1) •
      levelRaise k (prodIdeal T) (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂)) ∈
      ModularFormsChar k ((𝔫₁ * prodIdeal S) * 𝔫₂)
        (inducedProdChar (𝔫₁ * prodIdeal S) 𝔫₂
          (χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ (prodIdeal S)))) χ₂) := by
    refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    have hdvd : ((𝔫₁ * 𝔫₂) * prodIdeal T).1 ∣ ((𝔫₁ * prodIdeal S) * 𝔫₂).1 := by
      simp only [Submonoid.coe_mul]
      rw [mul_right_comm 𝔫₁.1 𝔫₂.1 (prodIdeal T).1]
      exact mul_dvd_mul_right
        (mul_dvd_mul_left 𝔫₁.1 (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hT))) 𝔫₂.1
    let hmod : narrowRayModulus ((𝔫₁ * 𝔫₂) * prodIdeal T) ∣
        narrowRayModulus ((𝔫₁ * prodIdeal S) * 𝔫₂) :=
      Modulus.dvd_iff.mpr ⟨hdvd, Finset.Subset.refl _⟩
    have hmem := ModularFormsChar_mono_level (𝔫₁ := (𝔫₁ * 𝔫₂) * prodIdeal T)
      (𝔫₂ := (𝔫₁ * prodIdeal S) * 𝔫₂) hdvd _ (levelRaise_mem_char (𝔮 := prodIdeal T) hEmem)
    have hchar :
        ((inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂).comp
          (classMap (narrowRayModulus_dvd_mul (𝔫₁ * 𝔫₂) (prodIdeal T)))).comp
          (classMap hmod) =
        inducedProdChar (𝔫₁ * prodIdeal S) 𝔫₂
          (χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ (prodIdeal S)))) χ₂ := by
      ext x
      simp only [RayClassCharacter.onIdeals_apply, inducedProdChar, MonoidHom.comp_apply,
        MonoidHom.mul_apply, classMap_idealClass, Units.val_mul]
      exact congrArg₂ (· * ·)
        (congrArg (fun y ↦ (χ₁ (idealClass _ y) : ℂ))
          (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion])))
        (congrArg (fun y ↦ (χ₂ (idealClass _ y) : ℂ))
          (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion])))
    rwa [hchar] at hmem
  refine (eisensteinSeries_unique P (by omega) _ _ _ _ hRHS_mem ?_).symm
  ext 𝔪
  rw [qExp_coeff_linearComb S.powerset _ (fun T ↦ prodIdeal T) (ModularFormsChar_le k _ _ hEmem),
    qExp_coeff_eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ hE]
  simp only [eisNonconst]
  rw [sum_powerset_eisSum_left k S (charOnIdeal χ₁) (charOnIdeal χ₂) (charOnIdeal_mul χ₁) 𝔪]
  refine Finset.sum_congr rfl fun 𝔯 _ ↦ ?_
  rw [charOnIdeal_comp_classMap]
  by_cases hdiv : ∀ v ∈ S, ¬ v.asIdeal ∣ (idealDiv 𝔪 𝔯).1
  · unfold charDeplete; split_ifs with h1 h2
    · rfl
    · push Not at h2; obtain ⟨v, hv, hva⟩ := h2
      rcases v.isPrime.mul_le.mp (Ideal.le_of_dvd
        ((Modulus.mem_support_iff (narrowRayModulus (𝔫₁ * prodIdeal S)) v).mp hv)) with hvn | hvs
      · rw [charOnIdeal_eq_zero_of_dvd χ₁ (Ideal.dvd_iff_le.mpr hvn) hva]
      · exact absurd hva (hdiv v (prime_dvd_prodIdeal_iff.mp (Ideal.dvd_iff_le.mpr hvs)))
    · exact absurd hdiv h1
    · exact absurd hdiv h1
  · push Not at hdiv; obtain ⟨v, hv, hva⟩ := hdiv
    rw [charDeplete_eq_zero_of_mem hv _ hva,
      charDeplete_eq_zero_of_mem ((Modulus.mem_support_iff _ v).mpr
        (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hv) 𝔫₁.1)) _ hva]

/-- Right character depletion identity (`DK21` eq. (e:b1gen)):
`E_k(χ₁, χ₂) = ∑_{T ⊆ S} (-1)^|T| χ₂⁰(∏ T) (N(∏ T))^{k-1} E_k(χ₁, χ₂⁰)|_{∏ T}`. -/
theorem eisensteinSeries_deplete_right (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    let 𝔟₀ := finiteConductor0 χ₂
    let χ₂p := rayCharPrimFin χ₂
    let S := primesDivNotDiv 𝔫₂ 𝔟₀
    eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ =
      ∑ T ∈ S.powerset,
        ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 *
          (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat) •
          levelRaise k (prodIdeal T) (eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p) := by
  classical
  intro 𝔟₀ χ₂p S
  have hsgn' : HasCompatibleSign k χ₁ χ₂p := fun w ↦ by
    dsimp only [χ₂p]; rw [charSign_rayCharPrimFin]; exact hsgn w
  have hnotex' : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂p = Modulus.one F) := by
    dsimp only [χ₂p]; rw [conductor_rayCharPrimFin]; exact hnotex
  have hE := hasEisenstein_all P k hk 𝔫₁ 𝔟₀ χ₁ χ₂p hsgn' hnotex'
  have hEmem := eisensteinSeries_mem P k 𝔫₁ 𝔟₀ χ₁ χ₂p hE
  have hRHS_mem : (∑ T ∈ S.powerset, ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 *
      (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat) •
      levelRaise k (prodIdeal T) (eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p)) ∈
      ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂) := by
    refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    have h𝔟₀ : 𝔟₀.1 ∣ 𝔫₂.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1
    have hT_dvd : (prodIdeal T).1 ∣ 𝔫₂.1 := prodIdeal_dvd_iff.mpr fun v hv ↦
      (Modulus.mem_support_iff (narrowRayModulus 𝔫₂) v).mp
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hv)).1
    have hcop : IsCoprime 𝔟₀.1 (prodIdeal T).1 := Ideal.isCoprime_iff_sup_eq.mpr <| by
      by_contra hnt
      obtain ⟨M, hM, hsup⟩ := Ideal.exists_le_maximal _ hnt
      let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, fun hb ↦
        absurd (le_bot_iff.mp (hb ▸ le_sup_left.trans hsup))
          (Ideal.zero_eq_bot (R := 𝓞 F) ▸ nonZeroDivisors.ne_zero 𝔟₀.2)⟩
      have hvd : v.asIdeal ∣ (prodIdeal T).1 := Ideal.dvd_iff_le.mpr (le_sup_right.trans hsup)
      have hvT := prime_dvd_prodIdeal_iff.mp hvd
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hvT)).2
        ((Modulus.mem_support_iff (narrowRayModulus 𝔟₀) v).mpr (Ideal.dvd_iff_le.mpr (le_sup_left.trans hsup)))
    have hdvd : ((𝔫₁ * 𝔟₀) * prodIdeal T).1 ∣ (𝔫₁ * 𝔫₂).1 := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc]
      exact mul_dvd_mul_left _ (hcop.mul_dvd h𝔟₀ hT_dvd)
    let hmod : narrowRayModulus ((𝔫₁ * 𝔟₀) * prodIdeal T) ∣ narrowRayModulus (𝔫₁ * 𝔫₂) :=
      Modulus.dvd_iff.mpr ⟨hdvd, Finset.Subset.refl _⟩
    have hmem := ModularFormsChar_mono_level (𝔫₁ := (𝔫₁ * 𝔟₀) * prodIdeal T) (𝔫₂ := 𝔫₁ * 𝔫₂)
      hdvd _ (levelRaise_mem_char (𝔮 := prodIdeal T) hEmem)
    have hchar :
        ((inducedProdChar 𝔫₁ 𝔟₀ χ₁ χ₂p).comp
          (classMap (narrowRayModulus_dvd_mul (𝔫₁ * 𝔟₀) (prodIdeal T)))).comp
          (classMap hmod) =
        inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ := by
      ext x
      have hc : (χ₂p ((idealClass (narrowRayModulus 𝔟₀)) (integralIdealsPrimeToInclusion
          (narrowRayModulus_dvd_finiteConductor0 χ₂) (integralIdealsPrimeToInclusion
            (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) x))) : ℂ) =
          (χ₂ ((idealClass (narrowRayModulus 𝔫₂))
            (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) x)) : ℂ) := by
        have h1 := congrArg (fun f : NarrowRayClassGroup 𝔫₂ →* ℂˣ ↦
          (f (idealClass (narrowRayModulus 𝔫₂)
            (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) x)) : ℂ))
          (rayCharPrimFin_comp_classMap χ₂)
        rw [MonoidHom.comp_apply, classMap_idealClass] at h1
        exact h1
      simp only [RayClassCharacter.onIdeals_apply, inducedProdChar, MonoidHom.comp_apply,
        MonoidHom.mul_apply, classMap_idealClass, Units.val_mul]
      refine congrArg₂ (· * ·)
        (congrArg (fun y ↦ (χ₁ (idealClass _ y) : ℂ))
          (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion]))) ?_
      rw [← hc]
      exact congrArg (fun y ↦ (χ₂p (idealClass _ y) : ℂ))
        (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion]))
    rwa [hchar] at hmem
  refine (eisensteinSeries_unique P (by omega) _ _ _ _ hRHS_mem ?_).symm
  ext 𝔪
  rw [qExp_coeff_linearComb S.powerset _ (fun T ↦ prodIdeal T) (ModularFormsChar_le k _ _ hEmem),
    qExp_coeff_eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p hE]
  simp only [eisNonconst]
  let g₁ : Ideal (𝓞 F) → ℂ := fun 𝔞 ↦ charOnIdeal χ₂p 𝔞 * (Ideal.absNorm 𝔞 : ℂ) ^ (k - 1).toNat
  have hg₁ : ∀ a b, g₁ (a * b) = g₁ a * g₁ b := fun a b ↦ by
    simp only [g₁, charOnIdeal_mul, map_mul, Nat.cast_mul, mul_pow]; ring
  have h1 : ∀ T ∈ S.powerset,
      (if (prodIdeal T).1 ∣ 𝔪.1 then
        (-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 *
          (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat *
          eisSum k (charOnIdeal χ₁) (charOnIdeal χ₂p) (idealDiv 𝔪 (prodIdeal T)) else 0) =
      (if (prodIdeal T).1 ∣ 𝔪.1 then
        (-1 : ℂ) ^ T.card * g₁ (prodIdeal T).1 *
          eisSum 1 g₁ (charOnIdeal χ₁) (idealDiv 𝔪 (prodIdeal T)) else 0) := fun T _ ↦ by
    split_ifs
    · rw [eisSum_swap]; simp [g₁, mul_assoc]
    · rfl
  have h2 : charDeplete S g₁ = fun 𝔞 ↦
      charOnIdeal χ₂ 𝔞 * (Ideal.absNorm 𝔞 : ℂ) ^ (k - 1).toNat := by
    ext 𝔞
    rw [← rayCharPrimFin_comp_classMap χ₂,
      charOnIdeal_comp_classMap (narrowRayModulus_dvd_finiteConductor0 χ₂) (rayCharPrimFin χ₂)]
    by_cases hdiv : ∀ v ∈ (narrowRayModulus 𝔟₀).support, ¬ v.asIdeal ∣ 𝔞
    · have hiff : (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔞) ↔
          ∀ v ∈ (narrowRayModulus 𝔫₂).support, ¬ v.asIdeal ∣ 𝔞 :=
        ⟨fun h v hv ↦ by
            by_cases h0 : v ∈ (narrowRayModulus 𝔟₀).support
            · exact hdiv v h0
            · exact h v (Finset.mem_sdiff.mpr ⟨hv, h0⟩),
         fun h v hv ↦ h v (Finset.mem_sdiff.mp hv).1⟩
      simp only [charDeplete, g₁, hiff]; split_ifs <;> simp [χ₂p]
    · push Not at hdiv; obtain ⟨v, hv, hva⟩ := hdiv
      have hv2 := (Modulus.mem_support_iff (narrowRayModulus 𝔫₂) v).mpr
        (dvd_trans ((Modulus.mem_support_iff (narrowRayModulus 𝔟₀) v).mp hv)
          (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1)
      have hz := charOnIdeal_eq_zero_of_dvd χ₂p
        ((Modulus.mem_support_iff (narrowRayModulus 𝔟₀) v).mp hv) hva
      rw [charDeplete_eq_zero_of_mem hv2 _ hva]
      simp [charDeplete, g₁, hz]
  rw [Finset.sum_congr rfl h1, sum_powerset_eisSum_left 1 S g₁ (charOnIdeal χ₁) hg₁ 𝔪, h2,
    ← eisSum_swap k (charOnIdeal χ₁) (charOnIdeal χ₂) 𝔪]

end Lib.HilbertModularForms
