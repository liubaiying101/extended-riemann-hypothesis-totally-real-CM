module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
public import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaEulerHelper
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharSums
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaLValue
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.Speed
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Algebraic rewrite and `k = 1` evaluation of `heckeEisRawST0`

Defines `heckeEisRawST0` and `heckeEisT0PreFactor`, proves vanishing for `𝔫₂ ≠ 1` (`hprim`),
rewrites `heckeEisRawST0` at `𝔫₂ = 1` into `heckeEisT0PreFactor * ∏ xiZeroCont * eulerDepletedL`,
and evaluates the `k = 1, s = 0` limit.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The `u ≠ 0, t = 0` spectral sum of `heckeEisRawS` at the standard `∞`-cusp `(1, cl)`. -/
def heckeEisRawST0 (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  heckeEisConst P k 𝔫₁ 𝔫₂ cl *
    ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
      let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
      let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        ∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂,
          evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
            ((idealCovolume J₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) *
              orbitZetaSum k U J₁ (fracQuotRep q₁) (s - 1 / 2))

/-- Holomorphic `s`-prefactor multiplying `(∏ w, xiZeroCont k s (z w).im) * eulerDepletedL` in
`heckeEisRawST0` when `𝔫₂ = 1`. -/
def heckeEisT0PreFactor (P : PolarizationData F) (k : ℤ) (cl : NarrowClassGroup F)
    (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (s : ℂ) : ℂ :=
  (Complex.Gamma (k : ℂ)) ^ Module.finrank ℚ F /
      (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (Module.finrank ℚ F : ℤ)) *
    normFactor P k cl *
    ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - s)) *
    rayCharGaussSum χ₂ *
    charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹

omit [NumberField.IsTotallyReal F] in
private lemma charOnFracIdeal_mul_one {χ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ}
    (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : charOnFracIdeal χ (A * B) = charOnFracIdeal χ A * charOnFracIdeal χ B := by
  classical
  have hA := mem_idealsPrimeTo_one rfl A; have hB := mem_idealsPrimeTo_one rfl B; have hAB := mem_idealsPrimeTo_one rfl (A * B)
  simp only [charOnFracIdeal, hA, hB, hAB, ↓reduceDIte]
  rw [show (⟨A * B, hAB⟩ : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) = ⟨A, hA⟩ * ⟨B, hB⟩ from rfl, map_mul, map_mul, Units.val_mul]

private lemma card_infinitePlace_eq_finrank : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun w ↦
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
  have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  omega

omit [NumberField.IsTotallyReal F] in
private lemma hecke_mul_apply {𝔫 : (Ideal (𝓞 F))⁰} (χ₁ χ₂ : NarrowRayClassGroup 𝔫 →* ℂˣ) (c) :
    rayCharToMathlibHecke (χ₁ * χ₂) c = rayCharToMathlibHecke χ₁ c * rayCharToMathlibHecke χ₂ c := by simp [rayCharToMathlibHecke]
omit [NumberField.IsTotallyReal F] in
private lemma hecke_inv_apply {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (c) :
    rayCharToMathlibHecke χ⁻¹ c = (rayCharToMathlibHecke χ c)⁻¹ := by simp [rayCharToMathlibHecke]
omit [NumberField.IsTotallyReal F] in
private lemma hecke_induced_apply {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (c) :
    rayCharToMathlibHecke (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂) c = rayCharToMathlibHecke χ₁ c * rayCharToMathlibHecke χ₂ c := by
  rw [inducedProdChar, hecke_mul_apply, hecke_comp_classMap, hecke_comp_classMap]
omit [NumberField.IsTotallyReal F] in
private lemma fracQuot_mul_finite (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰) :
    Finite (fracQuot I (I * FractionalIdeal.mk0 F 𝔞)) :=
  finite_fracQuot <| by rw [Units.val_mul, FractionalIdeal.coe_mk0]; simpa using
    mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔞.1)) (FractionalIdeal.zero_le _)
omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
private lemma finsum_mul_left {α : Type*} [Finite α] (c : ℂ) (f : α → ℂ) : (∑ᶠ x : α, c * f x) = c * ∑ᶠ x : α, f x := by
  classical let : Fintype α := Fintype.ofFinite _; simp_rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum]

private noncomputable def gaussSumBody (𝔟 : (Ideal (𝓞 F))⁰) (p : NarrowRayClassGroup 𝔟 →* ℂˣ) : ℂ :=
  let 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let I : Submodule (𝓞 F) F := (((FractionalIdeal.mk0 F 𝔟)⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  let J : Submodule (𝓞 F) I := (((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)).comap I.subtype
  ∑ᶠ q : I ⧸ J, evalSignedChar p (Quotient.out q : I).1 (FractionalIdeal.mk0 F 𝔟 * 𝔡Inv⁻¹) *
    Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (Quotient.out q : I).1 : ℚ) : ℂ))

private lemma rayCharGaussSum_eq_body {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {𝔟 : (Ideal (𝓞 F))⁰} (h𝔟 : finiteConductor0 χ = 𝔟) (p : NarrowRayClassGroup 𝔟 →* ℂˣ)
    (hh : rayCharToMathlibHecke p = rayCharToMathlibHecke χ) : rayCharGaussSum χ = gaussSumBody 𝔟 p := by
  have aux : ∀ {c₁ c₂ : (Ideal (𝓞 F))⁰} (hc : c₁ = c₂) (p₁ : NarrowRayClassGroup c₁ →* ℂˣ) (p₂ : NarrowRayClassGroup c₂ →* ℂˣ),
      rayCharToMathlibHecke p₁ = rayCharToMathlibHecke p₂ → gaussSumBody c₁ p₁ = gaussSumBody c₂ p₂ := fun hc p₁ p₂ h ↦ by
    subst hc; exact congrArg (gaussSumBody _) <| HeckeCharacter.ofRayClassCharacter_injective _ (by ext y; exact congrArg (· y) h)
  exact aux h𝔟 (rayCharPrimFin χ) p ((hecke_primFin χ).trans hh.symm)

private lemma rayCharGaussSum_one_level (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :
    rayCharGaussSum χ₂ = charOnFracIdeal χ₂ (TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))⁻¹ := by
  have h1 : finiteConductor0 χ₂ = 1 := Subtype.ext <| by
    have hd := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1
    rw [narrowRayModulus_finitePart, OneMemClass.coe_one, Ideal.one_eq_top] at hd
    exact (top_le_iff.mp (Ideal.le_of_dvd hd)).trans Ideal.one_eq_top.symm
  rw [rayCharGaussSum_eq_body χ₂ h1 χ₂ rfl, gaussSumBody]
  have hmk1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := Units.ext (by simp)
  set 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  have hIeq : (((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hmk1, inv_one, one_mul]
  let I : Submodule (𝓞 F) F := (((FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰))⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  let J : Submodule (𝓞 F) I := (((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)).comap I.subtype
  have hmem : ∀ x : F, x ∈ (I : Submodule (𝓞 F) F) → x ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ hIeq ▸ hx
  have hJ : J = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦ by rw [Submodule.mem_comap, Submodule.coe_subtype]; exact hmem z.1 z.2
  have : Unique (I ⧸ J) := ⟨⟨0⟩, fun q ↦ by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J q; exact (Submodule.Quotient.mk_eq_zero J).mpr (hJ ▸ Submodule.mem_top)⟩
  have hterm : ∀ x : F, x ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) →
      evalSignedChar χ₂ x 𝔡Inv⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ)) = charOnFracIdeal χ₂ 𝔡Inv⁻¹ := fun x hx ↦ by
    have hx_dual : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rwa [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul] at hx
    obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff ℤ⁰).mp (show Algebra.trace ℚ F x ∈ (1 : FractionalIdeal ℤ⁰ ℚ) by
      simpa [Algebra.traceForm_apply, mul_one] using (FractionalIdeal.mem_dual one_ne_zero).mp hx_dual 1 (FractionalIdeal.one_mem_one _))
    rw [evalSignedChar_one_eq rfl χ₂ x hx, show Algebra.trace ℚ F x = (m : ℚ) from hm.symm]
    push_cast; rw [show Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 by simpa [mul_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m, mul_one]
  rw [finsum_unique, show FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) * 𝔡Inv⁻¹ = 𝔡Inv⁻¹ by rw [hmk1, one_mul]]
  refine hterm _ (hmem _ ?_); exact Subtype.coe_prop _

omit [NumberField.IsTotallyReal F] in
private lemma finCond_inducedProdChar_one_left {𝔫₁ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :
    finiteConductor0 (inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹) = finiteConductor0 χ₁ := by
  let 𝔟₀ := finiteConductor0 χ₁; let χprod := inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹
  have h1b : narrowRayModulus (1 : (Ideal (𝓞 F))⁰) ∣ narrowRayModulus 𝔟₀ := Modulus.dvd_iff.mpr ⟨by simp, Finset.Subset.refl _⟩
  let η : NarrowRayClassGroup 𝔟₀ →* ℂˣ := (χ₂.comp (classMap h1b)) * (rayCharPrimFin χ₁)⁻¹
  have hη : rayCharToMathlibHecke η = rayCharToMathlibHecke χprod := by
    ext c; simp [η, χprod, hecke_mul_apply, hecke_comp_classMap, hecke_inv_apply, hecke_primFin, hecke_induced_apply]
  have hd1 : (finiteConductor0 χprod).1 ∣ 𝔟₀.1 := by rw [finCond_eq_of_hecke hη.symm]; exact (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd η)).1
  have h1bp : narrowRayModulus (1 : (Ideal (𝓞 F))⁰) ∣ narrowRayModulus (finiteConductor0 χprod) := Modulus.dvd_iff.mpr ⟨by simp, Finset.Subset.refl _⟩
  let ζ : NarrowRayClassGroup (finiteConductor0 χprod) →* ℂˣ := (χ₂⁻¹.comp (classMap h1bp)) * rayCharPrimFin χprod
  have hζ : rayCharToMathlibHecke ζ = rayCharToMathlibHecke χ₁⁻¹ := by
    ext c; have hne : rayCharToMathlibHecke χ₂ c ≠ 0 := Units.ne_zero (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 1) χ₂ c)
    simp only [ζ, χprod, hecke_mul_apply, hecke_comp_classMap, hecke_primFin, hecke_induced_apply, hecke_inv_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hd2 : 𝔟₀.1 ∣ (finiteConductor0 χprod).1 := by
    rw [show 𝔟₀ = finiteConductor0 χ₁⁻¹ from (finCond_inv χ₁).symm, finCond_eq_of_hecke hζ.symm]
    exact (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ζ)).1
  exact Subtype.ext (le_antisymm (Ideal.le_of_dvd hd2) (Ideal.le_of_dvd hd1))

private lemma rayCharGaussSum_one_mul {𝔫₁ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :
    rayCharGaussSum (inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹) =
      charOnFracIdeal χ₂ (FractionalIdeal.mk0 F (finiteConductor0 χ₁)) * rayCharGaussSum χ₂ * rayCharGaussSum χ₁⁻¹ := by
  let 𝔟₀ := finiteConductor0 χ₁; let χprod := inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹
  have h1b : narrowRayModulus (1 : (Ideal (𝓞 F))⁰) ∣ narrowRayModulus 𝔟₀ := Modulus.dvd_iff.mpr ⟨by simp, Finset.Subset.refl _⟩
  let p_prod : NarrowRayClassGroup 𝔟₀ →* ℂˣ := (χ₂.comp (classMap h1b)) * (rayCharPrimFin χ₁)⁻¹
  have hp_prod : rayCharToMathlibHecke p_prod = rayCharToMathlibHecke χprod := by
    ext c; simp [p_prod, χprod, hecke_mul_apply, hecke_comp_classMap, hecke_inv_apply, hecke_primFin, hecke_induced_apply]
  rw [rayCharGaussSum_eq_body χprod (finCond_inducedProdChar_one_left χ₁ χ₂) p_prod hp_prod,
    rayCharGaussSum_eq_body χ₁⁻¹ (finCond_inv χ₁) (rayCharPrimFin χ₁)⁻¹ (hecke_inv_congr (hecke_primFin χ₁)), gaussSumBody, gaussSumBody]
  set 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F 𝔟₀)⁻¹ * 𝔡Inv
  let K : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F 𝔟₀ * 𝔡Inv⁻¹
  have hK : I₀⁻¹ = K := by rw [← show K⁻¹ = I₀ by simp [K, I₀, mul_comm], inv_inv]
  have hJI : (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := mul_le_mul_of_nonneg_right (FractionalIdeal.coeIdeal_le_one (I := 𝔟₀.1)) (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔟₀)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    rw [← FractionalIdeal.coe_mk0 F 𝔟₀, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hm
    simpa [I₀] using mul_le_mul_of_nonneg_right hm (FractionalIdeal.zero_le (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F))
  have : Finite (fracQuot I₀ 𝔡Inv) := finite_fracQuot hJI
  have eq_eval : ∀ {c₁ c₂ : (Ideal (𝓞 F))⁰} (hc : c₁ = c₂) (p₁ : NarrowRayClassGroup c₁ →* ℂˣ)
      (p₂ : NarrowRayClassGroup c₂ →* ℂˣ) (x : F), rayCharToMathlibHecke p₁ = rayCharToMathlibHecke p₂ →
      evalSignedChar p₁ x K = evalSignedChar p₂ x K := fun hc p₁ p₂ x h ↦ by
    subst hc; exact congrArg (fun p ↦ evalSignedChar p x K) (HeckeCharacter.ofRayClassCharacter_injective _ (by ext y; exact congrArg (· y) h))
  have hterm : ∀ q : fracQuot I₀ 𝔡Inv,
      evalSignedChar p_prod (Quotient.out q : (I₀ : FractionalIdeal (𝓞 F)⁰ F)).1 K *
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (Quotient.out q : (I₀ : FractionalIdeal (𝓞 F)⁰ F)).1 : ℚ) : ℂ)) =
      (charOnFracIdeal χ₂ (FractionalIdeal.mk0 F 𝔟₀) * rayCharGaussSum χ₂) *
        (evalSignedChar (rayCharPrimFin χ₁)⁻¹ (Quotient.out q : (I₀ : FractionalIdeal (𝓞 F)⁰ F)).1 K *
          Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (Quotient.out q : (I₀ : FractionalIdeal (𝓞 F)⁰ F)).1 : ℚ) : ℂ))) := fun q ↦ by
    let x : F := (Quotient.out q : (I₀ : FractionalIdeal (𝓞 F)⁰ F)).1
    have hind : evalSignedChar p_prod x K = evalSignedChar (inducedProdChar 1 𝔟₀ χ₂ (rayCharPrimFin χ₁)⁻¹) x K :=
      eq_eval (one_mul 𝔟₀).symm p_prod _ x (by ext c; simp [p_prod, hecke_mul_apply, hecke_comp_classMap, hecke_induced_apply])
    have hmul := evalSignedChar_inducedProdChar χ₂ (rayCharPrimFin χ₁) (I := I₀) x; rw [hK] at hmul
    rw [hind, ← hmul, ← hK, evalSignedChar_one_eq rfl χ₂ x (Quotient.out q : (I₀ : FractionalIdeal (𝓞 F)⁰ F)).2,
      hK, charOnFracIdeal_mul_one (FractionalIdeal.mk0 F 𝔟₀) 𝔡Inv⁻¹, rayCharGaussSum_one_level χ₂]; ring
  change (∑ᶠ q : fracQuot I₀ 𝔡Inv, _) = _ * (∑ᶠ q : fracQuot I₀ 𝔡Inv, _)
  rw [← finsum_mul_left]; exact finsum_congr hterm

/-- For finitely primitive `χ₂` with `𝔫₂ ≠ 1`, `heckeEisRawST0` vanishes identically. -/
theorem heckeEisRawST0_eq_zero_of_ne_one (P : PolarizationData F) (k : ℤ)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h𝔫₂ : 𝔫₂ ≠ 1) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F)
    (z : HilbertHalfSpace F) (s : ℂ) : heckeEisRawST0 P k χ₁ χ₂ cl z s = 0 := by
  classical
  unfold heckeEisRawST0; dsimp only
  refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun c ↦ mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun _ ↦ ?_))
  let 𝔯 := wideClassRep c; set I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯; set J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  have hmk : FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) = FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ := Units.ext (by simp [FractionalIdeal.coe_mk0])
  have hJ₂ : J₂ = I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) := by
    dsimp only [I₂, J₂]; rw [hmk]
    calc periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by rw [inv_mul_cancel, mul_one]
      _ = _ := by ac_rfl
  have hI₂_inv : FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * (wideClassRep c)⁻¹ = I₂⁻¹ := by dsimp only [I₂, 𝔯]; rw [mul_inv, mul_inv, inv_inv]; ac_rfl
  have : Finite (fracQuot I₂ J₂) := by rw [hJ₂]; exact fracQuot_mul_finite I₂ (𝔫₂ * 𝔫₁)
  have hpull : ∀ (a b : ℂ) (f : fracQuot I₂ J₂ → ℂ), (∑ᶠ q₂ : fracQuot I₂ J₂, a * f q₂ * b) = a * b * ∑ᶠ q₂, f q₂ :=
    fun a b f ↦ by rw [← finsum_mul_left]; exact finsum_congr fun _ ↦ by ring
  have hzero : ∑ᶠ q₂ : fracQuot I₂ J₂, evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) I₂⁻¹ = 0 := by
    rw [hJ₂, finsum_fracQuot_mul_eq_double I₂ 𝔫₂ 𝔫₁ (fun x ↦ evalSignedChar χ₂⁻¹ (-x) I₂⁻¹) fun x y hx hy ↦ by
      have hle : ((I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ ((I₂ * FractionalIdeal.mk0 F 𝔫₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hmk, ← mul_assoc, Units.val_mul, FractionalIdeal.coe_mk0]; simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫₁.1)) (FractionalIdeal.zero_le _)
      rw [neg_add]; exact evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ hx) (Submodule.neg_mem _ (hle hy))]
    have : Finite (fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂)) := fracQuot_mul_finite I₂ 𝔫₂
    have : Finite (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁))) := by rw [hmk, ← mul_assoc]; exact fracQuot_mul_finite _ 𝔫₁
    let : Fintype (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁))) := Fintype.ofFinite _
    have hinner : ∀ qa : fracQuot I₂ (I₂ * FractionalIdeal.mk0 F 𝔫₂),
        (∑ᶠ qb : fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁)), evalSignedChar χ₂⁻¹ (-(fracQuotRep qa + fracQuotRep qb)) I₂⁻¹) =
        ((Nat.card (fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁))) : ℂ) * evalSignedChar χ₂⁻¹ (-1) (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) * evalSignedChar χ₂⁻¹ (fracQuotRep qa) I₂⁻¹ := fun qa ↦ by
      have hcon : ∀ qb : fracQuot (I₂ * FractionalIdeal.mk0 F 𝔫₂) (I₂ * FractionalIdeal.mk0 F (𝔫₂ * 𝔫₁)),
          evalSignedChar χ₂⁻¹ (-(fracQuotRep qa + fracQuotRep qb)) I₂⁻¹ = evalSignedChar χ₂⁻¹ (-1) (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep qa) I₂⁻¹ := fun qb ↦ by
        have hmul := evalSignedChar_mul χ₂⁻¹ (Submodule.neg_mem _ (FractionalIdeal.one_mem_one (𝓞 F)⁰) : (-1 : F) ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) (show fracQuotRep qa ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) from (Quotient.out qa).2)
        rw [one_mul, neg_one_mul] at hmul
        rw [neg_add, evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ (Quotient.out qa).2 : -fracQuotRep qa ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F)) (Submodule.neg_mem _ (Quotient.out qb).2 : -fracQuotRep qb ∈ ((I₂ * FractionalIdeal.mk0 F 𝔫₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)), hmul]
      rw [finsum_congr hcon, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]; ring
    rw [finsum_congr hinner, finsum_mul_left]
    have hndvd : ¬ (finiteConductor0 χ₂⁻¹).1 ∣ ((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) := fun hd ↦ by
      have hfc : (finiteConductor0 χ₂⁻¹).1 = 𝔫₂.1 := by rw [finCond_inv]; exact hprim
      rw [hfc, OneMemClass.coe_one, Ideal.one_eq_top] at hd; exact h𝔫₂ (Subtype.ext ((top_le_iff.mp (Ideal.le_of_dvd hd)).trans Ideal.one_eq_top.symm))
    have h0 := finsum_evalSignedChar_coset_eq_zero (one_dvd 𝔫₂.1) χ₂⁻¹ hndvd I₂ (FractionalIdeal.zero_mem _)
    have hmk1 : I₂ * FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = I₂ := Units.ext (by simp)
    simp only [zero_add] at h0; rw [hmk1] at h0; rw [h0, mul_zero]
  simp_rw [hI₂_inv]; rw [hpull, hzero, mul_zero]

/-- For `𝔫₂ = 1`, rewrites `heckeEisRawST0` in the convergence region into
`heckeEisT0PreFactor * (∏ xiZeroCont) * eulerDepletedL`. -/
theorem heckeEisRawST0_n2_eq_one (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) {s : ℂ} (hks : 2 < 2 * s.re + (k : ℝ)) :
    heckeEisRawST0 P k χ₁ χ₂ cl z s =
      heckeEisT0PreFactor P k cl χ₂ s * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) *
        eulerDepletedL (inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹) ((k : ℂ) + 2 * (s - 1 / 2)) := by
  classical
  let _ := hk
  let χprod := inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹; let U := eisUnits (𝔫₁ * 1) k
  have hmk1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := Units.ext (by simp)
  have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hd_pos : (0 : ℝ) < (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))))
  have hD_pos : 0 < Real.sqrt |(NumberField.discr F : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
  let K : ℂ := ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹
  let G : (FractionalIdeal (𝓞 F)⁰ F)ˣ → ℂ := fun 𝔯 ↦ ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * (s - 1 / 2))) * ∑ᶠ q₁ : fracQuot 𝔯 (𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 1)), evalSignedChar χprod (fracQuotRep q₁) 𝔯⁻¹ * orbitZetaSum k U (𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 1)) (fracQuotRep q₁) (s - 1 / 2)
  have hsum_eq : (∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c; let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 1)
      let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 1)⁻¹ * 𝔯; let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) *
        ∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂,
          evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 1 * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
            ((idealCovolume J₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * orbitZetaSum k U J₁ (fracQuotRep q₁) (s - 1 / 2))) = K * ∑ᶠ c : ClassGroup (𝓞 F), G (wideClassRep c) := by
    have : Finite (ClassGroup (𝓞 F)) := Finite.of_fintype _; rw [← finsum_mul_left]; refine finsum_congr fun c ↦ ?_; dsimp only [G]
    set 𝔯 := wideClassRep c; set J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 1); set I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 1)⁻¹ * 𝔯; set J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
    have hI₂ : I₂ = periodIdeal P cl * 𝔯 := by dsimp only [I₂]; rw [hmk1, inv_one, mul_one]
    have hJ₂ : J₂ = I₂ * FractionalIdeal.mk0 F 𝔫₁ := by dsimp only [J₂]; rw [hI₂]; ac_rfl
    have hI₂_inv : FractionalIdeal.mk0 F 1 * (periodIdeal P cl)⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by rw [hI₂, hmk1, one_mul, mul_inv]
    have : Finite (fracQuot I₂ J₂) := by rw [hJ₂]; exact fracQuot_mul_finite I₂ 𝔫₁
    let : Fintype (fracQuot I₂ J₂) := Fintype.ofFinite _; have : Finite (fracQuot 𝔯 J₁) := fracQuot_mul_finite 𝔯 (𝔫₁ * 1)
    have hq2_sum : ∀ q₁ : fracQuot 𝔯 J₁,
        (∑ᶠ q₂ : fracQuot I₂ J₂, evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 1 * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) * ((idealCovolume J₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * orbitZetaSum k U J₁ (fracQuotRep q₁) (s - 1 / 2))) =
        ((Ideal.absNorm 𝔫₁.1 : ℂ) * charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹ * (idealCovolume J₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im)) * (evalSignedChar χprod (fracQuotRep q₁) 𝔯⁻¹ * orbitZetaSum k U J₁ (fracQuotRep q₁) (s - 1 / 2)) := fun q₁ ↦ by
      refine (finsum_congr fun q₂ ↦ show _ = (charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹ * (idealCovolume J₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im)) * (evalSignedChar χprod (fracQuotRep q₁) 𝔯⁻¹ * orbitZetaSum k U J₁ (fracQuotRep q₁) (s - 1 / 2)) by
        rw [hI₂_inv, evalSignedChar_one_eq rfl χ₂⁻¹ _ (Submodule.neg_mem _ (Quotient.out q₂).2 : -fracQuotRep q₂ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F)), show I₂⁻¹ = (periodIdeal P cl)⁻¹ * 𝔯⁻¹ from by rw [hI₂, mul_inv, mul_comm], charOnFracIdeal_mul_one, ← evalSignedChar_one_eq rfl χ₂⁻¹ (fracQuotRep q₁) (Quotient.out q₁).2, ← evalSignedChar_inducedProdChar χ₁ χ₂ (I := 𝔯) (fracQuotRep q₁)]; ring).trans ?_
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, show Nat.card (fracQuot I₂ J₂) = Ideal.absNorm 𝔫₁.1 from by rw [hJ₂]; exact card_fracQuot_mul I₂ 𝔫₁]; ring
    have hcov : (idealCovolume J₂ : ℂ)⁻¹ = ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (Ideal.absNorm 𝔫₁.1 : ℂ)⁻¹ * (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ := by
      have hnormJ₂ : (FractionalIdeal.absNorm (J₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) = (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ)⁻¹ * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ)⁻¹ * (Ideal.absNorm 𝔫₁.1 : ℚ) * (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
        dsimp only [J₂]; rw [Units.val_mul, Units.val_mul, map_mul, map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_periodIdeal]
      rw [idealCovolume, Complex.ofReal_mul, hnormJ₂]; push_cast; rw [mul_inv, mul_inv, mul_inv, mul_inv, inv_inv, inv_inv]
    have hr_ne : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
    have hr_pow : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ = (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * (s - 1 / 2)) := by rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hr_ne]; congr 1; ring
    have hn_ne : (Ideal.absNorm 𝔫₁.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₁.2)
    rw [finsum_congr hq2_sum, finsum_mul_left, hcov, ← mul_assoc]
    have hK_eq : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * ((Ideal.absNorm 𝔫₁.1 : ℂ) * charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹ * (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (Ideal.absNorm 𝔫₁.1 : ℂ)⁻¹ * (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹) * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im)) = K * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * (s - 1 / 2))) := by
      rw [← hr_pow]; dsimp only [K]; linear_combination ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹ * ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im)) * mul_inv_cancel₀ hn_ne
    rw [hK_eq, mul_assoc]
  have hs' : 1 < 2 * (s - 1 / 2).re + (k : ℝ) := by simp only [Complex.sub_re, Complex.one_re, div_ofNat_re]; linarith
  have horb := orbitZetaSum_charWeighted_eq_rayCharLValue χprod (fun w ↦ (charSign_inducedProdChar χ₁ χ₂ w).trans (hsgn w)) (eisUnits_finiteIndex (𝔫₁ * 1) k) le_rfl (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) hs'
  have ht_pow : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s) * (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) = (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - s) := by
    conv_lhs => rhs; rw [← Complex.cpow_one (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]; congr 1; ring
  have hUi : (U.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (@Subgroup.FiniteIndex.index_ne_zero _ _ _ (eisUnits_finiteIndex (𝔫₁ * 1) k))
  have hd_ne : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hD_ne : ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  unfold heckeEisRawST0; dsimp only; rw [hsum_eq, finsum_congr fun c ↦ congrArg G (one_mul (wideClassRep c)).symm, horb]
  unfold heckeEisConst heckeEisT0PreFactor eulerDepletedL; dsimp only
  rw [show ((1 : (Ideal (𝓞 F))⁰).1) = ⊤ from Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, mul_one, ← ht_pow]
  dsimp only [K, U, χprod] at *; field_simp [hUi, hd_ne, hD_ne]

/-- Evaluation at `k = 1, s = 0` of `heckeEisT0PreFactor * (∏ xiZeroCont) * eulerDepletedL`
when `𝔫₂ = 1`. -/
theorem heckeEisT0_eq_one_at_zero (P : PolarizationData F) {𝔫₁ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    let 𝔫 := 𝔫₁ * 1; let 𝔞₀ := finiteConductor0 χ₁; let 𝔞₁ := imprimitivePart χ₁; let 𝒜 := stdInftyCuspRep cl
    heckeEisT0PreFactor P 1 cl χ₂ 0 * (∏ w : InfinitePlace F, xiZeroCont 1 0 (z w).im) *
        eulerDepletedL (inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹) 0 =
      (normFactor P 1 cl)⁻¹ * deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 1 𝔫 𝒜 *
        eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ * ∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
  classical
  intro 𝔫 𝔞₀ 𝔞₁ 𝒜; let g : ℕ := Module.finrank ℚ F; let χL := inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹; let χR := (rayCharPrimFin (inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹))⁻¹
  have hxi : (∏ w : InfinitePlace F, xiZeroCont 1 0 (z w).im) = (-(Real.pi : ℂ) * Complex.I) ^ g := by
    have hterm : ∀ w : InfinitePlace F, xiZeroCont 1 0 (z w).im = -(Real.pi : ℂ) * Complex.I := fun w ↦ by simp [xiZeroCont]; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, card_infinitePlace_eq_finrank]; rfl
  have hnf : normFactor P 1 cl * ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - (0 : ℂ))) = (normFactor P 1 cl)⁻¹ := by
    have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
    simp only [normFactor, sub_zero, Complex.cpow_one, Int.cast_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    nth_rw 2 [← Real.rpow_one ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)]
    rw [← Real.rpow_add ht_pos, show -(1 : ℝ) / 2 + 1 = -(-(1 : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le]
  have hpow2 : (-(Real.pi : ℂ) * Complex.I) ^ g / (-2 * (Real.pi : ℂ) * Complex.I) ^ ((1 : ℤ) * (g : ℤ)) = ((2 : ℂ) ^ g)⁻¹ := by
    have hpne : (-(Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := pow_ne_zero g (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [one_mul, zpow_natCast, show (-2 * (Real.pi : ℂ) * Complex.I) ^ g = (2 : ℂ) ^ g * (-(Real.pi : ℂ) * Complex.I) ^ g by rw [← mul_pow]; ring_nf]; field_simp [hpne]
  have hδinf : deltaCInfty P 𝔞₀ 𝔫 𝒜 = 1 := by simp only [deltaCInfty]; exact ite_eq_left (stdInftyCusp_mem_CInftySet P 𝔞₀ 𝔫 cl)
  have hd_a0 : 𝔞₀.1 ∣ 𝔫₁.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1
  have ha1_dvd : 𝔞₁.1 ∣ 𝔫.1 := by have hspec := congrArg Subtype.val (idealDiv_spec hd_a0); rw [Submonoid.coe_mul] at hspec; rw [show 𝔫 = 𝔫₁ * 1 from rfl, mul_one, hspec]; exact dvd_mul_left _ _
  have hjset : JSet P 𝔫 𝔞₁ 𝒜 = ∅ := by ext v; simp only [JSet, Finset.mem_filter, Modulus.mem_support_iff, Finset.notMem_empty, iff_false, not_and]; intro hv h0; exact (cInftySet_iff_not_c0Set_primeIdeal0 P (dvd_trans hv ha1_dvd) 𝒜).mp (stdInftyCusp_mem_CInftySet P (primeIdeal0 v) 𝔫 cl) h0
  have hjsetc : JSetCompl P 𝔫 𝔞₁ 𝒜 = (narrowRayModulus 𝔞₁).support := by ext v; simp only [JSetCompl, Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact stdInftyCusp_mem_CInftySet P (primeIdeal0 v) 𝔫 cl
  have hB : cuspB P 𝒜 = 1 := Units.ext <| by change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) = 1; simp [show 𝒜.a = 1 from rfl, show 𝒜.c = 0 from rfl]
  have heval_a : evalSignedChar (rayCharPrimFin χ₁)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ = 1 := by
    rw [show 𝒜.a = 1 from rfl, hB, inv_one]
    have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (1 : F) one_ne_zero) = 1 := Units.ext <| by simp
    have hpos : ∀ w : {w : InfinitePlace F // w.IsReal}, 0 < realEmb w.1 1 := fun _ ↦ by rw [map_one]; norm_num
    simp only [evalSignedChar, one_ne_zero, ↓reduceDIte, hpos, ↓reduceIte, Finset.prod_const_one, one_mul, htp, charOnFracIdeal, one_mem _]; change ((rayCharPrimFin χ₁)⁻¹ (rayClassMk _ 1) : ℂ) = 1; simp
  have heval_c : evalSignedChar χ₂ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔞₀)⁻¹) = charOnFracIdeal χ₂ (periodIdeal P cl) * charOnFracIdeal χ₂ (FractionalIdeal.mk0 F 𝔞₀)⁻¹ := by
    rw [show 𝒜.c = 0 from rfl, neg_zero, show 𝒜.cl = cl from rfl, hB, inv_one, mul_one, ← inv_inv (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔞₀)⁻¹), evalSignedChar_one_eq rfl χ₂ 0 (FractionalIdeal.zero_mem _), inv_inv, charOnFracIdeal_mul_one]
  have hchar_per : charOnFracIdeal χ₂⁻¹ (periodIdeal P cl)⁻¹ = charOnFracIdeal χ₂ (periodIdeal P cl) := by
    have hI := mem_idealsPrimeTo_one rfl (periodIdeal P cl); have hIi := mem_idealsPrimeTo_one rfl (periodIdeal P cl)⁻¹; simp only [charOnFracIdeal, hI, hIi, ↓reduceDIte]
    rw [show (⟨(periodIdeal P cl)⁻¹, hIi⟩ : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) = ⟨periodIdeal P cl, hI⟩⁻¹ from rfl, map_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv, Units.val_inv_eq_inv_val, inv_inv]
  have hhecke : rayCharToMathlibHecke χR = rayCharToMathlibHecke χL := by ext c; simp [χR, χL, hecke_inv_apply, hecke_primFin, hecke_induced_apply]
  have hfin_L : finiteConductor0 χL = 𝔞₀ := by rw [finCond_eq_of_hecke hhecke.symm, finCond_inv, finCond_eq_of_hecke (hecke_primFin _), finCond_inducedProdChar_one_left]
  have hprod_eq : (∏ v ∈ primesDivNotDiv 𝔫 (finiteConductor0 χL), ((1 : ℂ) - rayCharPrimEval χL v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(0 : ℂ)))) = ∏ v ∈ JSetCompl P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - rayCharPrimEval χR v * (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1)) := by
    rw [hjsetc]
    have hsub : primesDivNotDiv 𝔫 (finiteConductor0 χL) ⊆ (narrowRayModulus 𝔞₁).support := fun v hv ↦ by
      rw [primesDivNotDiv, Finset.mem_sdiff, Modulus.mem_support_iff, Modulus.mem_support_iff, hfin_L] at hv
      have hspec := congrArg Subtype.val (idealDiv_spec hd_a0); rw [Submonoid.coe_mul] at hspec
      have hvn1 : v.asIdeal ∣ 𝔞₀.1 * 𝔞₁.1 := by simpa [𝔫, 𝔞₁, imprimitivePart, mul_one, hspec] using hv.1
      rcases v.isPrime.mul_le.mp (Ideal.le_of_dvd hvn1) with h0 | h1
      · exact absurd (Ideal.dvd_iff_le.mpr h0) hv.2
      · exact (Modulus.mem_support_iff _ v).mpr (Ideal.dvd_iff_le.mpr h1)
    rw [← Finset.prod_subset hsub fun v hv hvnot ↦ ?_]
    · refine Finset.prod_congr rfl fun v _ ↦ by rw [neg_zero, Complex.cpow_zero, sub_self, zpow_zero, rayCharPrimEval_eq_of_hecke hhecke]
    · have hvn : v.asIdeal ∣ 𝔫.1 := dvd_trans ((Modulus.mem_support_iff _ v).mp hv) ha1_dvd
      have hvf : v.asIdeal ∣ (finiteConductor0 χL).1 := by_contra fun hnf ↦ hvnot (Finset.mem_sdiff.mpr ⟨(Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hvn, fun hm ↦ hnf ((Modulus.mem_support_iff (narrowRayModulus (finiteConductor0 χL)) v).mp hm)⟩)
      have heval0 : rayCharPrimEval χR v = 0 := by
        rw [rayCharPrimEval_eq_of_hecke hhecke]; unfold rayCharPrimEval; dsimp only
        rw [← New.Tower.alpogeCoeff_asIdeal_eq (rayCharToMathlibHecke χL) (rayCharToMathlibHecke_isFiniteOrder χL) v]; exact (toAlpoge χL).coeff_asIdeal_of_dvd (toAlpoge_conductor_eq χL ▸ hvf)
      rw [heval0, zero_mul, sub_zero]
  have hτ1_ne : rayCharGaussSum χ₁⁻¹ ≠ 0 := rayCharGaussSum_ne_zero χ₁⁻¹
  have ha0_ratio : ((Ideal.absNorm 𝔞₀.1 : ℂ) / (Ideal.absNorm (finiteConductor0 (inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹)).1 : ℂ)) ^ (1 : ℤ) = 1 := by
    have ha0_ne : (Ideal.absNorm 𝔞₀.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔞₀.2)
    rw [finCond_inducedProdChar_one_left χ₁ χ₂, div_self ha0_ne, one_zpow]
  have hc2_mul : charOnFracIdeal χ₂ (FractionalIdeal.mk0 F 𝔞₀) * charOnFracIdeal χ₂ (FractionalIdeal.mk0 F 𝔞₀)⁻¹ = 1 := by
    rw [← charOnFracIdeal_mul_one, mul_inv_cancel]; have h1m := mem_idealsPrimeTo_one rfl (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    simp only [charOnFracIdeal, h1m, ↓reduceDIte]; change (χ₂ (rayClassMk _ 1) : ℂ) = 1; simp
  have c_mul_one : ∀ x : ℂ, x * 1 = x := mul_one
  rw [hδinf, deltaC0_one, hjset, Finset.prod_empty, c_mul_one, c_mul_one, c_mul_one]; unfold heckeEisT0PreFactor eulerDepletedL eisPVal; dsimp only
  rw [hxi, Int.cast_one, Complex.Gamma_one, one_pow, heval_a, heval_c, Finset.prod_empty, c_mul_one, ha0_ratio, rayCharGaussSum_one_mul χ₁ χ₂, show (1 : ℂ) - 1 = 0 by ring, rayCharLValue_eq_of_hecke hhecke, hprod_eq, hchar_per]
  dsimp only [χL, χR, g, 𝔞₀] at *
  have hrw_lhs : normFactor P 1 cl * ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - (0 : ℂ))) * ((-(Real.pi : ℂ) * Complex.I) ^ Module.finrank ℚ F / (-2 * (Real.pi : ℂ) * Complex.I) ^ ((1 : ℤ) * (Module.finrank ℚ F : ℤ))) = (normFactor P 1 cl)⁻¹ * ((2 : ℂ) ^ Module.finrank ℚ F)⁻¹ := by rw [hnf, hpow2]
  have hrw_rhs : charOnFracIdeal χ₂ (FractionalIdeal.mk0 F (finiteConductor0 χ₁)) * charOnFracIdeal χ₂ (FractionalIdeal.mk0 F (finiteConductor0 χ₁))⁻¹ * (rayCharGaussSum χ₁⁻¹ / rayCharGaussSum χ₁⁻¹) = 1 := by rw [hc2_mul, div_self hτ1_ne, mul_one]
  linear_combination (rayCharGaussSum χ₂ * charOnFracIdeal χ₂ (periodIdeal P cl) * rayCharLValue (inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹) 0 * ∏ v ∈ JSetCompl P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹))⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1))) * hrw_lhs - (rayCharGaussSum χ₂ * charOnFracIdeal χ₂ (periodIdeal P cl) * rayCharLValue (inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹) 0 * ∏ v ∈ JSetCompl P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 1 𝔫₁ χ₂ χ₁⁻¹))⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1))) * (normFactor P 1 cl)⁻¹ * ((2 : ℂ) ^ Module.finrank ℚ F)⁻¹ * hrw_rhs

end Lib.HilbertModularForms
