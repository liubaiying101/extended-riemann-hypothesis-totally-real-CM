module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar

/-!
# Gauss sum congruence and trivial-character evaluation (`DK23Props` helpers)

Proves `rayCharGaussSum_congr`, `rayCharGaussSum_eq_of_hecke`, and `rayCharGaussSum_one`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem rayCharGaussSum_congr {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}
    (hf : finiteConductor0 χ₁ = finiteConductor0 χ₂)
    (hp : HEq (rayCharPrimFin χ₁) (rayCharPrimFin χ₂)) :
    rayCharGaussSum χ₁ = rayCharGaussSum χ₂ := by
  have aux : ∀ {c₁ c₂ : (Ideal (𝓞 F))⁰} {p₁ : NarrowRayClassGroup c₁ →* ℂˣ}
      {p₂ : NarrowRayClassGroup c₂ →* ℂˣ}, c₁ = c₂ → HEq p₁ p₂ →
      (∑ᶠ q : (((FractionalIdeal.mk0 F c₁)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal
            (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            Submodule (𝓞 F) F) ⧸
          (Submodule.comap (((((FractionalIdeal.mk0 F c₁)⁻¹ *
              TauCeti.HilbertModular.polarizationCoordinateIdeal
                (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
              FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype)
            ((TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F)),
        evalSignedChar p₁ (Quotient.out q : _).1
          (FractionalIdeal.mk0 F c₁ * (TauCeti.HilbertModular.polarizationCoordinateIdeal
            (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((Algebra.trace ℚ F (Quotient.out q : _).1 : ℚ) : ℂ))) =
      (∑ᶠ q : (((FractionalIdeal.mk0 F c₂)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal
            (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            Submodule (𝓞 F) F) ⧸
          (Submodule.comap (((((FractionalIdeal.mk0 F c₂)⁻¹ *
              TauCeti.HilbertModular.polarizationCoordinateIdeal
                (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
              FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype)
            ((TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F)),
        evalSignedChar p₂ (Quotient.out q : _).1
          (FractionalIdeal.mk0 F c₂ * (TauCeti.HilbertModular.polarizationCoordinateIdeal
            (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((Algebra.trace ℚ F (Quotient.out q : _).1 : ℚ) : ℂ))) := by
    intro c₁ c₂ p₁ p₂ hc hpe; subst hc; cases eq_of_heq hpe; rfl
  unfold rayCharGaussSum
  exact aux hf hp

theorem rayCharGaussSum_eq_of_hecke {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}
    (h : rayCharToMathlibHecke χ₁ = rayCharToMathlibHecke χ₂) :
    rayCharGaussSum χ₁ = rayCharGaussSum χ₂ := by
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
  have hf : finiteConductor0 χ₁ = finiteConductor0 χ₂ :=
    Subtype.ext (congrArg Modulus.finitePart hcond)
  have hprim_eq : ∀ {c₂ : (Ideal (𝓞 F))⁰} (h12 : finiteConductor0 χ₁ = c₂)
      (p₂ : NarrowRayClassGroup c₂ →* ℂˣ),
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus c₂) p₂ =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁ →
      HEq (rayCharPrimFin χ₁) p₂ := by
    intro c₂ h12 p₂ hp2; subst h12
    have hp1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 χ₁))
        (rayCharPrimFin χ₁) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁ := by
      ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) (hecke_primFin χ₁)
    exact heq_of_eq (HeckeCharacter.ofRayClassCharacter_injective _ (hp1.trans hp2.symm))
  have hp2 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 χ₂))
      (rayCharPrimFin χ₂) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁ := by
    ext c; exact (congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c)
      (hecke_primFin χ₂)).trans (congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) h.symm)
  exact rayCharGaussSum_congr hf (hprim_eq hf (rayCharPrimFin χ₂) hp2)

theorem rayCharGaussSum_one {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    rayCharGaussSum (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := by
  have h1 : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := finCond_one
  have hp : ∀ {c₂ : (Ideal (𝓞 F))⁰} (h12 : finiteConductor0
      (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = c₂)
      (p₂ : NarrowRayClassGroup c₂ →* ℂˣ),
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus c₂) p₂ =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) 1 →
      HEq (rayCharPrimFin (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)) p₂ := by
    intro c₂ h12 p₂ hp2; subst h12
    have hp1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)))
        (rayCharPrimFin (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)) =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) 1 := by
      ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) (hecke_primFin _)
    exact heq_of_eq (HeckeCharacter.ofRayClassCharacter_injective _ (hp1.trans hp2.symm))
  have hgs : rayCharGaussSum (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) =
      (∑ᶠ q : (((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ *
            TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            Submodule (𝓞 F) F) ⧸
          (Submodule.comap (((((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ *
              TauCeti.HilbertModular.polarizationCoordinateIdeal
                (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
              FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype)
            ((TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F)),
        evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (Quotient.out q : _).1
          (FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) *
            (TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((Algebra.trace ℚ F (Quotient.out q : _).1 : ℚ) : ℂ))) := by
    have aux : ∀ {c₁ c₂ : (Ideal (𝓞 F))⁰} {p₁ : NarrowRayClassGroup c₁ →* ℂˣ}
        {p₂ : NarrowRayClassGroup c₂ →* ℂˣ}, c₁ = c₂ → HEq p₁ p₂ →
        (∑ᶠ q : (((FractionalIdeal.mk0 F c₁)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
              Submodule (𝓞 F) F) ⧸
            (Submodule.comap (((((FractionalIdeal.mk0 F c₁)⁻¹ *
                TauCeti.HilbertModular.polarizationCoordinateIdeal
                  (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
                FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype)
              ((TauCeti.HilbertModular.polarizationCoordinateIdeal
                (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
                Submodule (𝓞 F) F)),
          evalSignedChar p₁ (Quotient.out q : _).1
            (FractionalIdeal.mk0 F c₁ * (TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((Algebra.trace ℚ F (Quotient.out q : _).1 : ℚ) : ℂ))) =
        (∑ᶠ q : (((FractionalIdeal.mk0 F c₂)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
              Submodule (𝓞 F) F) ⧸
            (Submodule.comap (((((FractionalIdeal.mk0 F c₂)⁻¹ *
                TauCeti.HilbertModular.polarizationCoordinateIdeal
                  (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
                FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype)
              ((TauCeti.HilbertModular.polarizationCoordinateIdeal
                (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
                Submodule (𝓞 F) F)),
          evalSignedChar p₂ (Quotient.out q : _).1
            (FractionalIdeal.mk0 F c₂ * (TauCeti.HilbertModular.polarizationCoordinateIdeal
              (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((Algebra.trace ℚ F (Quotient.out q : _).1 : ℚ) : ℂ))) := by
      intro c₁ c₂ p₁ p₂ hc hpe; subst hc; cases eq_of_heq hpe; rfl
    unfold rayCharGaussSum
    exact aux h1 (hp h1 1 rfl)
  rw [hgs]
  have hmk1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := by ext x; simp
  let I : Submodule (𝓞 F) F :=
    ((((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ *
        TauCeti.HilbertModular.polarizationCoordinateIdeal
          (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  let J : Submodule (𝓞 F) I :=
    Submodule.comap I.subtype
      ((TauCeti.HilbertModular.polarizationCoordinateIdeal
        (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  have hJ : J = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype]
    have hz : (z : F) ∈ I := z.2
    have hz' : (z : F) ∈ (((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ *
        TauCeti.HilbertModular.polarizationCoordinateIdeal
          (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) := hz
    rwa [hmk1, inv_one, one_mul] at hz'
  have : Unique (I ⧸ J) := ⟨⟨0⟩, fun q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J q
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hJ ▸ Submodule.mem_top)⟩
  change (∑ᶠ q : I ⧸ J, evalSignedChar (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
      (Quotient.out q : I).1 _ *
    Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (Quotient.out q : I).1 : ℚ) : ℂ))) = 1
  rw [finsum_unique, evalSignedChar_one, one_mul]
  suffices h : ∀ q : I ⧸ J, Complex.exp (2 * Real.pi * Complex.I *
      ((Algebra.trace ℚ F (Quotient.out q : I).1 : ℚ) : ℂ)) = 1 from h _
  intro q
  let y : F := (Quotient.out q : I).1
  have hy : y ∈ I := (Quotient.out q : I).2
  have hx : y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hy' : y ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal
        (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      have hy0 : y ∈ (((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ *
          TauCeti.HilbertModular.polarizationCoordinateIdeal
            (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) := hy
      rwa [hmk1, inv_one, one_mul] at hy0
    rwa [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul] at hy'
  have hx1 : Algebra.trace ℚ F y ∈ (1 : FractionalIdeal ℤ⁰ ℚ) := by
    have := (FractionalIdeal.mem_dual one_ne_zero).mp hx 1 (FractionalIdeal.one_mem_one _)
    simpa [Algebra.traceForm_apply, mul_one] using this
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff ℤ⁰).mp hx1
  have htr : Algebra.trace ℚ F y = (m : ℚ) := hm.symm
  change Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F y : ℚ) : ℂ)) = 1
  rw [htr]; push_cast
  simpa [mul_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m

end Lib.HilbertModularForms
