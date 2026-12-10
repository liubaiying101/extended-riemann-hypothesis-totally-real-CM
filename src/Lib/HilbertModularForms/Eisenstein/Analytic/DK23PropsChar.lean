module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Ray class character and Hecke-character compatibility lemmas (`DK23Props` helpers)

Proves invariance of `rayCharToMathlibHecke`, `finiteConductor0`, `charSign`, `rayCharLValue`,
and `rayCharPrimEval` under modulus induction, primitivization, inversion, and evaluation on
unramified prime ideals.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem hecke_comp_classMap {F : Type} [Field F] [NumberField F] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (h : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂) (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    rayCharToMathlibHecke (χ.comp (classMap h)) = rayCharToMathlibHecke χ := by
  have hind : χ.comp (classMap h) = RayClassCharacter.induced h χ := by ext x; simp
  ext c; change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₂)
    (χ.comp (classMap h)) c : ℂˣ) : ℂ) = _
  rw [hind, HeckeCharacter.ofRayClassCharacter_induced]; rfl

theorem hecke_primFin {F : Type} [Field F] [NumberField F] {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    rayCharToMathlibHecke (rayCharPrimFin χ) = rayCharToMathlibHecke χ := by
  ext c; change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 χ))
    (rayCharPrimFin χ) c : ℂˣ) : ℂ) = _
  rw [rayCharPrimFin, HeckeCharacter.ofRayClassCharacter_induced]
  have h2 := congrArg (fun η : RayClassCharacter (narrowRayModulus 𝔫) ↦
    ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) η c : ℂˣ) : ℂ))
    (RayClassCharacter.induced_primitiveCharacter χ)
  rw [HeckeCharacter.ofRayClassCharacter_induced] at h2; exact h2

theorem finCond_comp {F : Type} [Field F] [NumberField F] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (h : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂) (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    finiteConductor0 (χ.comp (classMap h)) = finiteConductor0 χ := by
  have hind : χ.comp (classMap h) = RayClassCharacter.induced h χ := by ext x; simp
  exact Subtype.ext (congrArg Modulus.finitePart (hind ▸ RayClassCharacter.conductor_induced h χ))

theorem finCond_inv {F : Type} [Field F] [NumberField F] {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) : finiteConductor0 χ⁻¹ = finiteConductor0 χ :=
  Subtype.ext (congrArg Modulus.finitePart (RayClassCharacter.conductor_inv χ))

theorem finCond_one {F : Type} [Field F] [NumberField F] :
    finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 :=
  Subtype.ext (by simp [finiteConductor0, Ideal.one_eq_top])

theorem rayCharLValue_eq_of_hecke {F : Type} [Field F] [NumberField F]
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ}
    {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ} (h : rayCharToMathlibHecke χ₁ = rayCharToMathlibHecke χ₂)
    (s : ℂ) : rayCharLValue χ₁ s = rayCharLValue χ₂ s := by
  simp only [rayCharLValue, h]

theorem rayCharPrimEval_eq_of_hecke {F : Type} [Field F] [NumberField F]
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ}
    {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ} (h : rayCharToMathlibHecke χ₁ = rayCharToMathlibHecke χ₂)
    (v : HeightOneSpectrum (𝓞 F)) : rayCharPrimEval χ₁ v = rayCharPrimEval χ₂ v := by
  simp only [rayCharPrimEval]; rw [h]

theorem hecke_inv_congr {F : Type} [Field F] [NumberField F] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}
    (h : rayCharToMathlibHecke χ₁ = rayCharToMathlibHecke χ₂) :
    rayCharToMathlibHecke χ₁⁻¹ = rayCharToMathlibHecke χ₂⁻¹ := by
  have hof : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁ =
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₂) χ₂ := by
    ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) h
  ext c
  change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁⁻¹ c : ℂˣ) : ℂ) =
    ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₂) χ₂⁻¹ c : ℂˣ) : ℂ)
  rw [map_inv, map_inv, hof]

theorem finCond_eq_of_hecke {F : Type} [Field F] [NumberField F] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}
    (h : rayCharToMathlibHecke χ₁ = rayCharToMathlibHecke χ₂) :
    finiteConductor0 χ₁ = finiteConductor0 χ₂ := by
  have hof : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁ =
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₂) χ₂ := by
    ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) h
  have hcond : (@RayClassCharacter.conductor F _ _ (narrowRayModulus 𝔫₁) χ₁) =
      (@RayClassCharacter.conductor F _ _ (narrowRayModulus 𝔫₂) χ₂) := by
    rw [← HeckeCharacter.conductor_ofRayClassCharacter (χ₁ : RayClassCharacter (narrowRayModulus 𝔫₁))
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ₁),
      ← HeckeCharacter.conductor_ofRayClassCharacter (χ₂ : RayClassCharacter (narrowRayModulus 𝔫₂))
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ₂)]
    have hfun : ∀ {f₁ f₂ : HeckeCharacter F} (hf : f₁ = f₂)
        (h1 : f₁.IsFiniteOrder) (h2 : f₂.IsFiniteOrder),
        f₁.conductor h1 = f₂.conductor h2 := fun hf _ _ ↦ by cases hf; rfl
    exact hfun hof _ _
  exact Subtype.ext (congrArg Modulus.finitePart hcond)

theorem charSign_one {F : Type} [Field F] [NumberField F] {𝔫 : (Ideal (𝓞 F))⁰}
    (w : {w : InfinitePlace F // w.IsReal}) :
    charSign (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) w = 0 := by
  simp [charSign]

theorem charSign_comp_classMap {F : Type} [Field F] [NumberField F]
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂)
    (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (w : {w : InfinitePlace F // w.IsReal}) :
    charSign (χ.comp (classMap h)) w = charSign χ w := by
  have hind : χ.comp (classMap h) = RayClassCharacter.induced h χ := by ext x; simp
  rw [charSign, hind, HeckeCharacter.ofRayClassCharacter_induced]; rfl

theorem evalSignedChar_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (x : F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) x I = 1 := by
  classical
  have hc : ∀ J : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      charOnFracIdeal (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) J = 1 := fun J ↦ by
    have hmem : J ∈ idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) :=
      TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
        simp only [narrowRayModulus, Modulus.mem_support_iff] at hv
        have hv' : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := hv
        rw [Ideal.one_eq_top] at hv'
        exact absurd (top_le_iff.mp (Ideal.le_of_dvd hv')) v.isPrime.ne_top
    simp [charOnFracIdeal, hmem]
  by_cases hx : x = 0
  · simp [evalSignedChar, hx, hc]
  · simp [evalSignedChar, hx, charSign_one, hc]

theorem rayCharPrimEval_eq_charOnIdeal {F : Type} [Field F] [NumberField F]
    {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)}
    (hv : ¬ v.asIdeal ∣ 𝔫.1) : rayCharPrimEval χ v = charOnIdeal χ v.asIdeal := by
  classical
  have hvs : v ∉ (narrowRayModulus 𝔫).support := fun h ↦
    hv ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp h)
  have hvexp : (narrowRayModulus 𝔫).exponent v = 0 :=
    not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hvs)
  have hram : (rayCharToMathlibHecke χ).IsUnramifiedAt v := by
    rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]
    intro u
    let u' : (v.adicCompletion F)ˣ := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
    have hu1 : Valued.v (u' : v.adicCompletion F) = 1 := by
      have h1 : Valued.v (u' : v.adicCompletion F) ≤ 1 :=
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp u.1.2
      have h2 : Valued.v ((u'⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1 :=
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp u⁻¹.1.2
      rw [Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (Valued.v.pos_iff.mpr u'.ne_zero)] at h2
      exact le_antisymm h1 h2
    have hu_filt : u' ∈ TauCeti.unitFiltration (v.adicCompletion F) ((narrowRayModulus 𝔫).exponent v) := by
      rw [hvexp, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨hu1, ?_⟩
      simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hu1.le (map_one _).le)
    have hmem : QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u') ∈ raySubgroup (narrowRayModulus 𝔫) :=
      mem_raySubgroup_iff.mpr ⟨_, ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr hu_filt, rfl⟩
    rw [← ker_rayClassQuotient] at hmem
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
      MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with hx
    · have hueq : hx.unit = u' := Units.ext rfl
      rw [hueq]
      simp only [MonoidHom.toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
        rayCharToMathlibHecke]
      change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ
        (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u') : ℂˣ) : ℂ) = 1
      rw [HeckeCharacter.ofRayClassCharacter_apply,
        show NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u' =
          QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
            (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u') from rfl,
        MonoidHom.mem_ker.mp hmem, map_one, Units.val_one]
    · exact absurd u'.isUnit hx
  obtain ⟨π, hπ_tau, hprime⟩ := exists_isUniformizer_primeIdeleClass_eq F v
  have hπu : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer
      (π : v.adicCompletion F) := by
    have hnorm : TauCeti.normalizedValuation (v.adicCompletion F) π =
        Multiplicative.ofAdd (1 : ℤ) :=
      (TauCeti.isUniformizer_def π).mp hπ_tau
    have hvwz : TauCeti.normalizedValuationWithZero
        (v.adicCompletion F) (π : v.adicCompletion F) = WithZero.exp (1 : ℤ) := by
      rw [TauCeti.normalizedValuationWithZero_coe, hnorm]; rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at hvwz
    have hv_eq : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
      have h1 := congrArg (·⁻¹) hvwz; simpa using h1
    rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      ⟨(π : v.adicCompletion F), hv_eq⟩]
    exact hv_eq
  let Iv : integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    ⟨v.asIdeal, TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hvs)⟩
  rw [rayCharPrimEval]; dsimp only
  split_ifs
  · rw [hram.localValue_eq (π : v.adicCompletion F) hπu]
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
      MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with hx
    · have hpeq : hx.unit = π := Units.ext rfl
      rw [hpeq]
      simp only [MonoidHom.toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
        rayCharToMathlibHecke]
      change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ
        (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π) : ℂˣ) : ℂ) = _
      rw [← hprime, HeckeCharacter.ofRayClassCharacter_apply]
      have hrc : rayClassQuotient (narrowRayModulus 𝔫) (primeIdeleClass F v) =
          idealClass (narrowRayModulus 𝔫) Iv := by
        rw [idealClass_apply]
        exact rayClassQuotient_primeIdeleClass (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F
          (narrowRayModulus 𝔫).support Iv) (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ Iv)
      rw [hrc, charOnIdeal]
      split_ifs
      · rfl
      · exact absurd Iv.2 ‹_›
    · exact absurd π.isUnit hx

end Lib.HilbertModularForms
