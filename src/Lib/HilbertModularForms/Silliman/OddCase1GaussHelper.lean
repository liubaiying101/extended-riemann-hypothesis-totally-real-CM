module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Core.SmoothedLValues
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Tactic.TypeStar

/-!
# Case-1 (`𝔠 = 1`) Signed Evaluation, Gauss Sum, and Algebraic Cusp Unit

1. `mem_idealsPrimeTo_narrowRayModulus_one`: every fractional ideal is prime to `narrowRayModulus 1`.
2. `evalSignedChar_one_eq_of_artin`: `evalSignedChar ψC x I = charOnFracIdeal ψC I` at conductor `1`.
3. `rayCharGaussSum_of_conductor_one_of_artin` and `gaussSum_mul_evalSignedChar_one`.
4. `case1CuspUnit` and its functoriality / complex specialization.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix nonZeroDivisors NumberField

section ConductorOne

variable {F H : Type} [Field F] [NumberField F]

theorem mem_idealsPrimeTo_narrowRayModulus_one (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    I ∈ idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) := by
  rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
  intro v hv
  have hd : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := (Modulus.mem_support_iff (narrowRayModulus 1) v).mp hv
  exact absurd (top_unique (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using hd))) v.isPrime.ne_top

/-- Explicit `R`-valued unit factor at conductor `1` matching `gaussSum_mul_evalSignedChar_one`. -/
def case1CuspUnit (P : PolarizationData F) {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (R : Type*) [CommRing R] (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : R :=
  let 𝒜 := cuspRepOfGL P 𝔫 g
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (P.t 𝒜.cl)⁻¹ * (cuspB P 𝒜)⁻¹
  (ψ (h𝔠1 ▸ rayClassMk (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))
    ⟨I, mem_idealsPrimeTo_narrowRayModulus_one I⟩) : R)

theorem case1CuspUnit_map (P : PolarizationData F) {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    f (case1CuspUnit P (𝔫 := 𝔫) h𝔠1 R ψ g) =
      case1CuspUnit P (𝔫 := 𝔫) h𝔠1 S ((Units.map f.toMonoidHom).comp ψ) g := rfl

theorem case1CuspUnit_complex (P : PolarizationData F) {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    case1CuspUnit P (𝔫 := 𝔫) h𝔠1 ℂ ψ g =
      let 𝒜 := cuspRepOfGL P 𝔫 g
      charOnFracIdeal ψ ((P.t 𝒜.cl)⁻¹ * (cuspB P 𝒜)⁻¹) := by
  subst h𝔠1
  dsimp only [case1CuspUnit, charOnFracIdeal]
  rw [dite_eq_left (mem_idealsPrimeTo_narrowRayModulus_one _)]

variable [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- At conductor `1`, `evalSignedChar ψC x I = charOnFracIdeal ψC I` for every `x : F`. -/
theorem evalSignedChar_one_eq_of_artin
    (hadm : IsAdmissibleModulus F H (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    {χC : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χC (cmConjAut F H) = -1)
    (x : F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    let ψC := χC.comp (rayClassArtinMap (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) hadm)
    evalSignedChar ψC x I = charOnFracIdeal ψC I := by
  classical
  intro ψC
  have hψ_odd : IsTotallyOddChar ψC := isTotallyOddChar_of_artin hadm hχ_odd
  unfold evalSignedChar
  by_cases hx : x = 0
  · simp [hx]
  rw [dite_eq_right hx]
  let u : Fˣ := Units.mk0 x hx
  let 𝔪 := narrowRayModulus (1 : (Ideal (𝓞 F))⁰)
  have hmemI : I ∈ idealsPrimeTo 𝔪 := mem_idealsPrimeTo_narrowRayModulus_one I
  have hmemU : toPrincipalIdeal (𝓞 F) F u ∈ idealsPrimeTo 𝔪 :=
    mem_idealsPrimeTo_narrowRayModulus_one _
  have hmul : charOnFracIdeal ψC (toPrincipalIdeal (𝓞 F) F u * I) =
      (ψC (rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F u, hmemU⟩) : ℂ) * charOnFracIdeal ψC I := by
    unfold charOnFracIdeal
    rw [dite_eq_left (Subgroup.mul_mem _ hmemU hmemI), dite_eq_left hmemI]
    have hmk : rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F u * I, Subgroup.mul_mem _ hmemU hmemI⟩ =
        rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F u, hmemU⟩ * rayClassMk 𝔪 ⟨I, hmemI⟩ := by
      rw [← map_mul]; rfl
    rw [hmk, map_mul, Units.val_mul]
  let u' : primeToSubgroup 𝔪 := ⟨u, fun v hv ↦ False.elim <| by
    have hd : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := (Modulus.mem_support_iff 𝔪 v).mp (not_not.mp hv)
    exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using hd)))⟩
  let Sneg : Finset 𝔪.infinitePart := Finset.univ.filter fun w ↦ signHom u w.1 = -1
  have hsign_prod : (residueSignHom 𝔪 u').2 = ∏ w ∈ Sneg, (Pi.mulSingle w (-1 : ℤˣ)) := by
    apply funext; intro w
    rw [Finset.prod_apply, residueSignHom_snd, modulusSignHom_apply]
    change signHom u w.1 = _
    by_cases hw : w ∈ Sneg
    · rw [Finset.prod_eq_single w (fun w' _ hne ↦ Pi.mulSingle_eq_of_ne hne.symm _)
        (fun h ↦ absurd hw h), Pi.mulSingle_eq_same]
      exact (Finset.mem_filter.mp hw).2
    · rw [Finset.prod_eq_one fun w' hw' ↦
        Pi.mulSingle_eq_of_ne (by rintro rfl; exact hw hw') _]
      exact (Int.units_eq_one_or (signHom u w.1)).resolve_right fun h ↦
        hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
  have hfst : (residueSignHom 𝔪 u').1 = 1 := by
    have _ : Subsingleton (𝓞 F ⧸ 𝔪.finitePart) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.one_eq_top (R := 𝓞 F))
    exact Units.ext (Subsingleton.elim _ _)
  have hray_eq : rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F u, hmemU⟩ =
      ∏ w ∈ Sneg, rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 F) F w.1.1 (-1)) := by
    have hp : rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F u, hmemU⟩ = principalRayClass 𝔪 u' := by
      rw [principalRayClass_apply]
      congr 1; apply Subtype.ext
      rw [TauCeti.NumberFieldArithmetic.coe_principalIdealAway]
    rw [hp, ← residueSignRayClass_residueSignHom]
    calc residueSignRayClass 𝔪 (residueSignHom 𝔪 u')
        = residueSignRayClass 𝔪 (1, ∏ w ∈ Sneg, Pi.mulSingle w (-1)) := by
            congr 1; exact Prod.ext hfst hsign_prod
      _ = ∏ w ∈ Sneg, residueSignRayClass 𝔪 (1, Pi.mulSingle w (-1)) := by
            rw [← map_prod]; congr 1
            exact Prod.ext (by simp [Prod.fst_prod]) (by simp [Prod.snd_prod])
      _ = ∏ w ∈ Sneg, rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 F) F w.1.1 (-1)) :=
            Finset.prod_congr rfl fun w _ ↦ (rayClassQuotient_ofCompletion_neg_one 𝔪 w).symm
  have hψu : (ψC (rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F u, hmemU⟩) : ℂ) = (-1 : ℂ) ^ Sneg.card := by
    rw [hray_eq, map_prod, ← Units.coeHom_apply, map_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change (χC (rayClassArtinMap 𝔪 hadm
      (rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 F) F w.1.1 (-1)))) : ℂ) = -1
    rw [rayClassArtinMap_rayClassQuotient]
    have hneg : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.1.2
        ((-1 : (w.1.1.Completion)ˣ) : w.1.1.Completion) < 0 := by simp
    rw [ideleClassArtinMap_ofCompletion_of_neg w.1.1 hneg, hχ_odd, Units.val_neg, Units.val_one]
  have hsgn_prod : (∏ w : {w : InfinitePlace F // w.IsReal},
      if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign ψC w).val) =
      (-1 : ℂ) ^ Sneg.card := by
    have hterm (w : {w : InfinitePlace F // w.IsReal}) :
        (if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign ψC w).val) =
          if realEmb w.1 x < 0 then (-1 : ℂ) else 1 := by
      rw [hψ_odd w]; simp only [ZMod.val_one, pow_one]
      rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w.1)).mpr hx) with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
      · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le)]
    rw [Finset.prod_congr rfl fun w _ ↦ hterm w, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    congr 1
    have hinf_mem (w : {w : InfinitePlace F // w.IsReal}) : w ∈ 𝔪.infinitePart :=
      mem_narrowModulus_infinitePart w
    refine Finset.card_bij (fun w _ ↦ ⟨w, hinf_mem w⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (signHom_apply_eq_neg_one_iff u w).mpr (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (signHom_apply_eq_neg_one_iff u w.1).mp (Finset.mem_filter.mp hw).2⟩, Subtype.ext rfl⟩)
  rw [hmul, hψu, hsgn_prod, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- At conductor `1`, `rayCharGaussSum ψC = charOnFracIdeal ψC (polarizationCoordinateIdeal 1)⁻¹`. -/
theorem rayCharGaussSum_of_conductor_one_of_artin
    (hadm : IsAdmissibleModulus F H (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    {χC : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χC (cmConjAut F H) = -1) :
    let ψC := χC.comp (rayClassArtinMap (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) hadm)
    rayCharGaussSum ψC =
      charOnFracIdeal ψC (TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹ := by
  classical
  intro ψC
  unfold rayCharGaussSum
  dsimp only
  have h𝔟 : finiteConductor0 ψC = 1 := by
    apply Subtype.ext
    rw [Submonoid.coe_one, Ideal.one_eq_top]
    have hdvd : (RayClassCharacter.conductor ψC).finitePart ∣ (1 : Ideal (𝓞 F)) :=
      (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψC)).1
    exact top_unique ((Ideal.one_eq_top (R := 𝓞 F)) ▸ Ideal.le_of_dvd hdvd)
  let 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let I : Submodule (𝓞 F) F :=
    (((FractionalIdeal.mk0 F (finiteConductor0 ψC))⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F)
  let J : Submodule (𝓞 F) I :=
    (((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)).comap I.subtype
  have hI_eq : I = ((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
    dsimp only [I]; rw [h𝔟, map_one, inv_one, one_mul]
  have hJ_top : J = ⊤ := by
    rw [eq_top_iff]; intro a _
    show (a : F) ∈ ((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    rw [← hI_eq]; exact a.2
  have hsub : Subsingleton (I ⧸ J) := by
    rw [hJ_top]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  let _ : Unique (I ⧸ J) := uniqueOfSubsingleton (0 : I ⧸ J)
  change (∑ᶠ q : I ⧸ J,
    evalSignedChar (rayCharPrimFin ψC) (Quotient.out q : I).1
        (FractionalIdeal.mk0 F (finiteConductor0 ψC) * 𝔡Inv⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (Quotient.out q : I).1 : ℚ) : ℂ))) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
  set x : F := (Quotient.out (default : I ⧸ J) : I).1
  have hx_mem : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : x ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := by
      have hxI : x ∈ I := (Quotient.out (default : I ⧸ J) : I).2
      rwa [hI_eq] at hxI
    dsimp only [𝔡Inv] at h1
    rwa [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul] at h1
  obtain ⟨n, hn⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx_mem 1
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩)
  have htr : Algebra.trace ℚ F x = (n : ℚ) := by
    have : Algebra.traceForm ℚ F x 1 = (n : ℚ) := hn.symm
    simpa [Algebra.traceForm_apply] using this
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ)) = 1 := by
    rw [htr, Rat.cast_intCast, mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [hexp, mul_one]
  have hprim_hecke : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 ψC))
      (rayCharPrimFin ψC) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus 1) ψC := by
    dsimp only [rayCharPrimFin]
    rw [HeckeCharacter.ofRayClassCharacter_induced,
      ← HeckeCharacter.ofRayClassCharacter_induced (RayClassCharacter.conductor_dvd ψC),
      RayClassCharacter.induced_primitiveCharacter]
  have hprim_eq : ∀ {𝔫₁ : (Ideal (𝓞 F))⁰} (h : 𝔫₁ = 1) (ψ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ),
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) ψ₁ =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus 1) ψC →
      ∀ (y : F) (K : (FractionalIdeal (𝓞 F)⁰ F)ˣ),
        evalSignedChar ψ₁ y (FractionalIdeal.mk0 F 𝔫₁ * K) = evalSignedChar ψC y K := by
    rintro 𝔫₁ rfl ψ₁ hhecke y K
    have hψeq : ψ₁ = ψC := HeckeCharacter.ofRayClassCharacter_injective _ hhecke
    rw [hψeq, map_one, one_mul]
  rw [hprim_eq h𝔟 (rayCharPrimFin ψC) hprim_hecke x 𝔡Inv⁻¹,
    evalSignedChar_one_eq_of_artin hadm hχ_odd]

/-- Product of Gauss sum and signed evaluation at conductor `1` simplifies to a single character value. -/
theorem gaussSum_mul_evalSignedChar_one
    (P : PolarizationData F)
    (hadm : IsAdmissibleModulus F H (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    {χC : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χC (cmConjAut F H) = -1) (𝒜 : CuspRep F) :
    let ψC := χC.comp (rayClassArtinMap (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) hadm)
    rayCharGaussSum ψC * evalSignedChar ψC (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) =
      charOnFracIdeal ψC ((P.t 𝒜.cl)⁻¹ * (cuspB P 𝒜)⁻¹) := by
  intro ψC
  rw [rayCharGaussSum_of_conductor_one_of_artin hadm hχ_odd,
    evalSignedChar_one_eq_of_artin hadm hχ_odd]
  have hper : periodIdeal P 𝒜.cl =
      (P.t 𝒜.cl)⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    Units.ext <| by simp [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]
  unfold charOnFracIdeal
  have h1 := mem_idealsPrimeTo_narrowRayModulus_one
    (TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹
  have h2 := mem_idealsPrimeTo_narrowRayModulus_one (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹)
  have h3 := mem_idealsPrimeTo_narrowRayModulus_one ((P.t 𝒜.cl)⁻¹ * (cuspB P 𝒜)⁻¹)
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, ← Units.val_mul, ← map_mul, ← map_mul]
  refine congrArg (fun a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) ↦ (ψC a : ℂ))
    (congrArg (rayClassMk (narrowRayModulus 1)) (Subtype.ext ?_))
  dsimp only [Subgroup.coe_mul]
  rw [hper, ← mul_assoc, ← mul_assoc, mul_comm _ (P.t 𝒜.cl)⁻¹, mul_assoc (P.t 𝒜.cl)⁻¹,
    inv_mul_cancel, mul_one]

end ConductorOne

end Lib.HilbertModularForms.Silliman
