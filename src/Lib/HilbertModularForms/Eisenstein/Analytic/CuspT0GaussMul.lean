module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.Tactic.Lemma

/-!
# Auxiliary induced character `inducedAuxChar` and coprime Gauss-sum factorization (`DK21 (e:reformp)`)

Defines `inducedAuxChar` and proves `rayCharGaussSum_coprime_mul` for narrow ray class characters
with coprime finite conductors.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

/-- Induction of `rayCharPrimFin χ` to modulus `finiteConductor0 χ * 𝔪` (`χ₁^*` in `DK21` L976). -/
def inducedAuxChar {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔪 : (Ideal (𝓞 F))⁰) : NarrowRayClassGroup (finiteConductor0 χ * 𝔪) →* ℂˣ :=
  (rayCharPrimFin χ).comp (classMap (narrowRayModulus_dvd_mul (finiteConductor0 χ) 𝔪))

section TotallyReal

variable [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma rayCharToMathlibHecke_inducedProdChar {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (c : NumberField.IdeleClassGroup (𝓞 F) F) :
    rayCharToMathlibHecke (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) c =
      rayCharToMathlibHecke χ₁ c * rayCharToMathlibHecke χ₂⁻¹ c := by
  have h1 := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c)
    (hecke_comp_classMap (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂) χ₁)
  have h2 := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c)
    (hecke_comp_classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) χ₂⁻¹)
  change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus (𝔫₁ * 𝔫₂))
    (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) c : ℂˣ) : ℂ) = _
  rw [inducedProdChar, map_mul]
  change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus (𝔫₁ * 𝔫₂))
      (χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂))) c *
    HeckeCharacter.ofRayClassCharacter (narrowRayModulus (𝔫₁ * 𝔫₂))
      (χ₂⁻¹.comp (classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂))) c : ℂˣ) : ℂ) = _
  rw [Units.val_mul]
  exact congrArg₂ (· * ·) h1 h2

open GroundTheory.Global GroundTheory.Global.IdeleGroup in
omit [NumberField.IsTotallyReal F] in
private lemma finiteConductor0_inducedProdChar_coprime {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hcop : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1) :
    finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) = finiteConductor0 χ₁ * finiteConductor0 χ₂ := by
  set 𝔞₀ := finiteConductor0 χ₁; set 𝔟₀ := finiteConductor0 χ₂
  set χ := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
  set f₁ := (toAlpoge χ₁).toIdele.comp ofFinite
  set f₂ := (toAlpoge χ₂⁻¹).toIdele.comp ofFinite
  set f := (toAlpoge χ).toIdele.comp ofFinite
  have hf_mul : ∀ x, f x = f₁ x * f₂ x := fun x ↦ Subtype.ext <| rayCharToMathlibHecke_inducedProdChar χ₁ χ₂ _
  have hf_cont : Continuous f := (toAlpoge χ).continuous_toIdele.comp continuous_ofFinite
  have hf₁_cont : Continuous f₁ := (toAlpoge χ₁).continuous_toIdele.comp continuous_ofFinite
  have hf₂_cont : Continuous f₂ := (toAlpoge χ₂⁻¹).continuous_toIdele.comp continuous_ofFinite
  have hc_eq : conductor f = (finiteConductor0 χ).1 := toAlpoge_conductor_eq χ
  have hc₁_eq : conductor f₁ = 𝔞₀.1 := toAlpoge_conductor_eq χ₁
  have hc₂_eq : conductor f₂ = 𝔟₀.1 := by
    rw [show 𝔟₀ = finiteConductor0 χ₂⁻¹ from (finCond_inv χ₂).symm]; exact toAlpoge_conductor_eq χ₂⁻¹
  have hne_ab : (𝔞₀ * 𝔟₀).1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (𝔞₀ * 𝔟₀).2
  have hne_c := conductor_ne_bot f
  have hmult_dvd : ∀ {I J : (Ideal (𝓞 F))⁰}, I.1 ∣ J.1 → ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal I.1 ≤ multiplicity v.asIdeal J.1 := fun {I J} hIJ v ↦
    HeightOneSpectrum.multiplicity_le_of_ideal_ge v (Ideal.le_of_dvd hIJ)
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero J.2)
  have hdvd1 : conductor f ∣ (𝔞₀ * 𝔟₀).1 := by
    rw [← idealLevel_le_ker_iff Circle.noSmallSubgroups f hf_cont hne_ab]
    intro x hx
    have hk : ∀ {g : (FiniteAdeleRing (𝓞 F) F)ˣ →* Circle} (hg : Continuous g)
        {I : (Ideal (𝓞 F))⁰} (hIc : conductor g = I.1) (hIab : I.1 ∣ (𝔞₀ * 𝔟₀).1), x ∈ g.ker :=
      fun {g} hg {I} hIc hIab ↦ ((idealLevel_le_ker_iff Circle.noSmallSubgroups g hg
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero I.2)).mpr (hIc ▸ dvd_rfl))
        (finiteLevel_antitone (fun v ↦ hmult_dvd hIab v) hx)
    rw [MonoidHom.mem_ker, hf_mul, MonoidHom.mem_ker.mp (hk hf₁_cont hc₁_eq (dvd_mul_right _ _)),
      MonoidHom.mem_ker.mp (hk hf₂_cont hc₂_eq (dvd_mul_left _ _)), mul_one]
  have hf_exp := (finiteLevel_le_ker_iff Circle.noSmallSubgroups f hf_cont _).mp
    ((idealLevel_le_ker_iff Circle.noSmallSubgroups f hf_cont hne_c).mpr dvd_rfl)
  have hdvd_side : ∀ {g₁ g₂ : (FiniteAdeleRing (𝓞 F) F)ˣ →* Circle}
      (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hmul : ∀ x, f x = g₁ x * g₂ x),
      IsCoprime (conductor g₁) (conductor g₂) → conductor g₁ ∣ conductor f := by
    intro g₁ g₂ hg₁ hg₂ hmul hcop_g
    rw [← idealLevel_le_ker_iff Circle.noSmallSubgroups g₁ hg₁ hne_c,
      idealLevel, finiteLevel_le_ker_iff Circle.noSmallSubgroups g₁ hg₁]
    intro v
    by_cases hv : v.asIdeal ∣ conductor g₁
    · have hv₂ : ¬ v.asIdeal ∣ conductor g₂ := fun h2 ↦
        v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop_g) ▸
          sup_le (Ideal.le_of_dvd hv) (Ideal.le_of_dvd h2)))
      have hg₂_ker := (not_dvd_conductor_iff Circle.noSmallSubgroups g₂ hg₂ v).mp hv₂
      have hker_f := (unitsLevel_le_ker_iff v Circle.noSmallSubgroups
        (f.comp (finiteUnitsSingle v)) (hf_cont.comp (continuous_finiteUnitsSingle v))).mpr le_rfl
      have hker_g₁ : unitsLevel v (conductorExponentAt f v) ≤ (g₁.comp (finiteUnitsSingle v)).ker := by
        intro u hu
        have hu0 : u ∈ (Submonoid.ofClass (v.adicCompletionIntegers F)).units := by
          rw [← unitsLevel_zero]; exact unitsLevel_antitone v (Nat.zero_le _) hu
        have hfu : f (finiteUnitsSingle v u) = 1 := hker_f hu
        have hg₂u : g₂ (finiteUnitsSingle v u) = 1 := hg₂_ker hu0
        have heq := hmul (finiteUnitsSingle v u)
        rw [hfu, hg₂u, mul_one] at heq
        exact MonoidHom.mem_ker.mpr heq.symm
      exact ((unitsLevel_le_ker_iff v Circle.noSmallSubgroups
        (g₁.comp (finiteUnitsSingle v)) (hg₁.comp (continuous_finiteUnitsSingle v))).mp
        hker_g₁).trans (hf_exp v)
    · have h0 := (conductorExponentAt_eq_zero_iff Circle.noSmallSubgroups g₁ hg₁ v).mpr
        ((not_dvd_conductor_iff Circle.noSmallSubgroups g₁ hg₁ v).mp hv)
      change conductorExponent v _ ≤ _; change conductorExponent v _ = 0 at h0
      rw [h0]; exact Nat.zero_le _
  have hdvd_a := hc₁_eq ▸ hdvd_side hf₁_cont hf₂_cont hf_mul (hc₁_eq ▸ hc₂_eq ▸ hcop)
  have hdvd_b := hc₂_eq ▸ hdvd_side hf₂_cont hf₁_cont (fun x ↦ (hf_mul x).trans (mul_comm _ _))
    (hc₁_eq ▸ hc₂_eq ▸ hcop.symm)
  exact Subtype.ext (by
    rw [← hc_eq]; exact le_antisymm (Ideal.le_of_dvd (hcop.mul_dvd hdvd_a hdvd_b)) (Ideal.le_of_dvd hdvd1))

omit [NumberField.IsTotallyReal F] in
private lemma charOnFracIdeal_mk0 {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔞 : (Ideal (𝓞 F))⁰) :
    charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞) = charOnIdeal χ 𝔞.1 := by
  classical
  have hne : 𝔞.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2
  have hmem_iff : FractionalIdeal.mk0 F 𝔞 ∈ idealsPrimeTo (narrowRayModulus 𝔫) ↔
      𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff,
      Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    simp only [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal_eq_zero_iff hne,
      Modulus.mem_support_iff]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
  by_cases ha : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
  · have ha' := hmem_iff.mpr ha
    simp only [charOnFracIdeal, charOnIdeal, ha, ha', ↓reduceDIte]
    rw [idealClass_apply]
    exact congrArg (fun x ↦ (χ (rayClassMk (narrowRayModulus 𝔫) x) : ℂ))
      (Subtype.ext (Units.ext (by
        change (FractionalIdeal.mk0 F 𝔞 : FractionalIdeal (𝓞 F)⁰ F) = _
        rw [FractionalIdeal.coe_mk0]
        exact (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom
          (narrowRayModulus 𝔫).support ⟨𝔞.1, ha⟩).symm)))
  · have ha' := mt hmem_iff.mp ha
    simp [charOnFracIdeal, charOnIdeal, ha, ha']

private def gaussSumBody (𝔠 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) : ℂ :=
  let 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let I : Submodule (𝓞 F) F :=
    (((FractionalIdeal.mk0 F 𝔠)⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  let J : Submodule (𝓞 F) I :=
    (((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)).comap I.subtype
  ∑ᶠ q : I ⧸ J,
    let x : F := (Quotient.out q : I).1
    evalSignedChar ψ x (FractionalIdeal.mk0 F 𝔠 * 𝔡Inv⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ))

private lemma rayCharGaussSum_eq_gaussSumBody {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {𝔠 : (Ideal (𝓞 F))⁰} (hfc : finiteConductor0 χ = 𝔠)
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (hψ : rayCharToMathlibHecke ψ = rayCharToMathlibHecke χ) :
    rayCharGaussSum χ = gaussSumBody 𝔠 ψ := by
  have haux : ∀ {c₁ c₂ : (Ideal (𝓞 F))⁰} {p₁ : NarrowRayClassGroup c₁ →* ℂˣ}
      {p₂ : NarrowRayClassGroup c₂ →* ℂˣ}, c₁ = c₂ → HEq p₁ p₂ →
      gaussSumBody c₁ p₁ = gaussSumBody c₂ p₂ := by
    intro c₁ c₂ p₁ p₂ hc hpe; subst hc; cases eq_of_heq hpe; rfl
  have hp_eq : HEq (rayCharPrimFin χ) ψ := by
    subst hfc
    have hp1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 χ))
        (rayCharPrimFin χ) =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 χ)) ψ := by
      ext c
      exact (congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) (hecke_primFin χ)).trans
        (congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) hψ.symm)
    exact heq_of_eq (HeckeCharacter.ofRayClassCharacter_injective _ hp1)
  exact haux hfc hp_eq

omit [NumberField.IsTotallyReal F] in
private lemma exp_trace_eq_one_of_mem_𝔡Inv {d : F}
    (hd : d ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal
      (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F d : ℚ) : ℂ)) = 1 := by
  have hdual : d ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul] at hd
  have hx1 : Algebra.trace ℚ F d ∈ (1 : FractionalIdeal ℤ⁰ ℚ) := by
    have := (FractionalIdeal.mem_dual one_ne_zero).mp hdual 1 (FractionalIdeal.one_mem_one _)
    simpa [Algebra.traceForm_apply, mul_one] using this
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff ℤ⁰).mp hx1
  rw [show Algebra.trace ℚ F d = (m : ℚ) from hm.symm]; push_cast
  simpa [mul_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m

private lemma evalSignedChar_one_mk0 {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (𝔟 : (Ideal (𝓞 F))⁰) :
    evalSignedChar ψ 1 (FractionalIdeal.mk0 F 𝔟) = charOnIdeal ψ 𝔟.1 := by
  classical
  have h10 : (1 : F) ≠ 0 := one_ne_zero
  have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (1 : F) h10) = 1 := Units.ext (by simp)
  have hpos : ∀ w : {w : InfinitePlace F // w.IsReal}, (0 : ℝ) < realEmb w.1 (1 : F) :=
    fun _ ↦ by rw [map_one]; exact one_pos
  simp only [evalSignedChar, h10, ↓reduceDIte, hpos, ↓reduceIte, Finset.prod_const_one, one_mul,
    htp, charOnFracIdeal_mk0]

/-- Coprime conductor and Gauss-sum factorization `τ(χ₁ χ₂⁻¹) = χ₁°(𝔟₀) χ₂°⁻¹(𝔞₀) τ(χ₁) τ(χ₂⁻¹)`
when `gcd(𝔞₀, 𝔟₀) = 1` (`DK21` eq. (e:reformp)). -/
theorem rayCharGaussSum_coprime_mul {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hcop : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1) :
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔟₀ := finiteConductor0 χ₂
    finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) = 𝔞₀ * 𝔟₀ ∧
      rayCharGaussSum (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) =
        charOnIdeal (rayCharPrimFin χ₁) 𝔟₀.1 * charOnIdeal (rayCharPrimFin χ₂)⁻¹ 𝔞₀.1 *
          rayCharGaussSum χ₁ * rayCharGaussSum χ₂⁻¹ := by
  classical
  intro 𝔞₀ 𝔟₀
  have hcond := finiteConductor0_inducedProdChar_coprime χ₁ χ₂ hcop
  refine ⟨hcond, ?_⟩
  set ψ₁ : NarrowRayClassGroup 𝔞₀ →* ℂˣ := rayCharPrimFin χ₁
  set ψ₂ : NarrowRayClassGroup 𝔟₀ →* ℂˣ := (rayCharPrimFin χ₂)⁻¹
  set ψ : NarrowRayClassGroup (𝔞₀ * 𝔟₀) →* ℂˣ := inducedProdChar 𝔞₀ 𝔟₀ ψ₁ ψ₂
  have hhecke_prod : rayCharToMathlibHecke ψ =
      rayCharToMathlibHecke (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) := by
    ext c
    have h1 := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) (hecke_primFin χ₁)
    have h2 := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c)
      (hecke_inv_congr (hecke_primFin χ₂))
    rw [rayCharToMathlibHecke_inducedProdChar, rayCharToMathlibHecke_inducedProdChar, h1, h2]
  rw [rayCharGaussSum_eq_gaussSumBody _ hcond ψ hhecke_prod,
    show rayCharGaussSum χ₁ = gaussSumBody 𝔞₀ ψ₁ from rfl,
    rayCharGaussSum_eq_gaussSumBody χ₂⁻¹ (finCond_inv χ₂) ψ₂ (hecke_inv_congr (hecke_primFin χ₂))]
  set 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  set I₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F 𝔞₀)⁻¹ * 𝔡Inv
  set I₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F 𝔟₀)⁻¹ * 𝔡Inv
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀))⁻¹ * 𝔡Inv
  have hmk_mul : FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀) =
      FractionalIdeal.mk0 F 𝔞₀ * FractionalIdeal.mk0 F 𝔟₀ := Units.ext (by
    simp [FractionalIdeal.coe_mk0])
  have hI_eq₁ : I = I₁ * (FractionalIdeal.mk0 F 𝔟₀)⁻¹ := by
    simp only [I, I₁, hmk_mul, mul_inv]; ac_rfl
  have hI_eq₂ : I = I₂ * (FractionalIdeal.mk0 F 𝔞₀)⁻¹ := by
    simp only [I, I₂, hmk_mul, mul_inv]; ac_rfl
  have hI_mul_a : I * FractionalIdeal.mk0 F 𝔞₀ = I₂ := by rw [hI_eq₂, mul_assoc, inv_mul_cancel, mul_one]
  have hI_mul_b : I * FractionalIdeal.mk0 F 𝔟₀ = I₁ := by rw [hI_eq₁, mul_assoc, inv_mul_cancel, mul_one]
  have hI_mul_ab : I * FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀) = 𝔡Inv := by
    dsimp only [I]; rw [mul_comm _ 𝔡Inv, mul_assoc, inv_mul_cancel, mul_one]
  have h_one_le_inv : ∀ 𝔠 : (Ideal (𝓞 F))⁰,
      (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔠)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := fun 𝔠 ↦ by
    have hle : (FractionalIdeal.mk0 F 𝔠 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
      rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
    have := mul_le_mul_of_nonneg_right hle (FractionalIdeal.zero_le
      (((FractionalIdeal.mk0 F 𝔠)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at this
  have hmul_le_of_one : ∀ (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ),
      (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ B → (A : FractionalIdeal (𝓞 F)⁰ F) ≤ (A * B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    fun A B hB ↦ by rw [Units.val_mul]; simpa using mul_le_mul_of_nonneg_left hB (FractionalIdeal.zero_le _)
  have h𝔡_le_I₁ : (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) ≤ I₁ :=
    (show I₁ = 𝔡Inv * (FractionalIdeal.mk0 F 𝔞₀)⁻¹ by simp [I₁, mul_comm]) ▸ hmul_le_of_one _ _ (h_one_le_inv 𝔞₀)
  have h𝔡_le_I₂ : (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) ≤ I₂ :=
    (show I₂ = 𝔡Inv * (FractionalIdeal.mk0 F 𝔟₀)⁻¹ by simp [I₂, mul_comm]) ▸ hmul_le_of_one _ _ (h_one_le_inv 𝔟₀)
  have h𝔡_le_I : (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) ≤ I :=
    (show I = 𝔡Inv * (FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀))⁻¹ by simp [I, mul_comm]) ▸ hmul_le_of_one _ _ (h_one_le_inv (𝔞₀ * 𝔟₀))
  have hI₁_le_I : (I₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ I := hI_eq₁ ▸ hmul_le_of_one _ _ (h_one_le_inv 𝔟₀)
  have hI₂_le_I : (I₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ I := hI_eq₂ ▸ hmul_le_of_one _ _ (h_one_le_inv 𝔞₀)
  have := finite_fracQuot h𝔡_le_I₁; have := finite_fracQuot h𝔡_le_I₂; have := finite_fracQuot h𝔡_le_I
  have := Fintype.ofFinite (fracQuot I₁ 𝔡Inv)
  have := Fintype.ofFinite (fracQuot I₂ 𝔡Inv)
  have := Fintype.ofFinite (fracQuot I 𝔡Inv)
  obtain ⟨e₁, he₁, e₂, he₂, he_sum⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have hmul_alg : ∀ {𝔠 : (Ideal (𝓞 F))⁰} {e : 𝓞 F} {K L : (FractionalIdeal (𝓞 F)⁰ F)ˣ},
      e ∈ 𝔠.1 → FractionalIdeal.mk0 F 𝔠 * K = L →
      ∀ x ∈ (K : FractionalIdeal (𝓞 F)⁰ F), algebraMap (𝓞 F) F e * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) :=
    fun {𝔠 e K L} he hKL x hx ↦ by
      have hm : algebraMap (𝓞 F) F e ∈ (FractionalIdeal.mk0 F 𝔠 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]; exact ⟨e, he, rfl⟩
      have h := FractionalIdeal.mul_mem_mul hm hx
      rwa [← Units.val_mul, hKL] at h
  have hmul_e1_I1 := hmul_alg he₁ (show FractionalIdeal.mk0 F 𝔞₀ * I₁ = 𝔡Inv by simp [I₁, ← mul_assoc, mul_inv_cancel])
  have hmul_e2_I2 := hmul_alg he₂ (show FractionalIdeal.mk0 F 𝔟₀ * I₂ = 𝔡Inv by simp [I₂, ← mul_assoc, mul_inv_cancel])
  have hmul_e1_I := hmul_alg he₁ (by rw [mul_comm, hI_mul_a])
  have hmul_e2_I := hmul_alg he₂ (by rw [mul_comm, hI_mul_b])
  let incl₁ : fracQuot I₁ 𝔡Inv →ₗ[𝓞 F] fracQuot I 𝔡Inv :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp (Submodule.inclusion hI₁_le_I)) fun _ hx ↦
      (Submodule.Quotient.mk_eq_zero _).mpr hx
  let incl₂ : fracQuot I₂ 𝔡Inv →ₗ[𝓞 F] fracQuot I 𝔡Inv :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp (Submodule.inclusion hI₂_le_I)) fun _ hx ↦
      (Submodule.Quotient.mk_eq_zero _).mpr hx
  let crtMap : fracQuot I₁ 𝔡Inv × fracQuot I₂ 𝔡Inv → fracQuot I 𝔡Inv := fun p ↦ incl₁ p.1 + incl₂ p.2
  have hcrt_mk : ∀ (x₁ : (I₁ : FractionalIdeal (𝓞 F)⁰ F)) (x₂ : (I₂ : FractionalIdeal (𝓞 F)⁰ F)),
      crtMap (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) =
        Submodule.Quotient.mk ⟨x₁.1 + x₂.1, Submodule.add_mem _ (hI₁_le_I x₁.2) (hI₂_le_I x₂.2)⟩ :=
    fun _ _ ↦ rfl
  have hcrt_bij : Function.Bijective crtMap := by
    refine ⟨fun ⟨q₁, q₂⟩ ⟨q₁', q₂'⟩ heq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      obtain ⟨x₁', rfl⟩ := Submodule.Quotient.mk_surjective _ q₁'
      obtain ⟨x₂', rfl⟩ := Submodule.Quotient.mk_surjective _ q₂'
      rw [hcrt_mk, hcrt_mk, Submodule.Quotient.eq, Submodule.mem_comap] at heq
      change (x₁.1 + x₂.1) - (x₁'.1 + x₂'.1) ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) at heq
      have hdiff_I2 : x₁.1 - x₁'.1 ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show x₁.1 - x₁'.1 = ((x₁.1 + x₂.1) - (x₁'.1 + x₂'.1)) - (x₂.1 - x₂'.1) by ring]
        exact Submodule.sub_mem _ (h𝔡_le_I₂ heq) (Submodule.sub_mem _ x₂.2 x₂'.2)
      have h1d : x₁.1 - x₁'.1 ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := by
        have hsum : (algebraMap (𝓞 F) F e₁ + algebraMap (𝓞 F) F e₂) * (x₁.1 - x₁'.1) =
            x₁.1 - x₁'.1 := by rw [← map_add, he_sum, map_one, one_mul]
        rw [← hsum, add_mul]
        exact Submodule.add_mem _ (hmul_e1_I1 _ (Submodule.sub_mem _ x₁.2 x₁'.2)) (hmul_e2_I2 _ hdiff_I2)
      have h2d : x₂.1 - x₂'.1 ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show x₂.1 - x₂'.1 = ((x₁.1 + x₂.1) - (x₁'.1 + x₂'.1)) - (x₁.1 - x₁'.1) by ring]
        exact Submodule.sub_mem _ heq h1d
      exact Prod.ext ((Submodule.Quotient.eq _).mpr h1d) ((Submodule.Quotient.eq _).mpr h2d)
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨(Submodule.Quotient.mk ⟨algebraMap (𝓞 F) F e₂ * x.1, hmul_e2_I x.1 x.2⟩,
        Submodule.Quotient.mk ⟨algebraMap (𝓞 F) F e₁ * x.1, hmul_e1_I x.1 x.2⟩), ?_⟩
      rw [hcrt_mk]; congr 1; ext1
      change algebraMap (𝓞 F) F e₂ * x.1 + algebraMap (𝓞 F) F e₁ * x.1 = x.1
      rw [← add_mul, ← map_add, add_comm e₂ e₁, he_sum, map_one, one_mul]
  let e := Equiv.ofBijective crtMap hcrt_bij
  have hI_inv : FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀) * 𝔡Inv⁻¹ = I⁻¹ := by simp [I, mul_comm]
  have hI₁_inv : FractionalIdeal.mk0 F 𝔞₀ * 𝔡Inv⁻¹ = I₁⁻¹ := by simp [I₁, mul_comm]
  have hI₂_inv : FractionalIdeal.mk0 F 𝔟₀ * 𝔡Inv⁻¹ = I₂⁻¹ := by simp [I₂, mul_comm]
  have hterm : ∀ q₁ : fracQuot I₁ 𝔡Inv, ∀ q₂ : fracQuot I₂ 𝔡Inv,
      let x : F := (Quotient.out (e (q₁, q₂))).1
      let x₁ : F := (Quotient.out q₁).1; let x₂ : F := (Quotient.out q₂).1
      evalSignedChar ψ x (FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀) * 𝔡Inv⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ)) =
        (charOnIdeal ψ₁ 𝔟₀.1 * charOnIdeal ψ₂ 𝔞₀.1) *
          (evalSignedChar ψ₁ x₁ (FractionalIdeal.mk0 F 𝔞₀ * 𝔡Inv⁻¹) *
            Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x₁ : ℚ) : ℂ))) *
          (evalSignedChar ψ₂ x₂ (FractionalIdeal.mk0 F 𝔟₀ * 𝔡Inv⁻¹) *
            Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x₂ : ℚ) : ℂ))) := by
    intro q₁ q₂ x x₁ x₂
    have hx₁_mem : x₁ ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q₁).2
    have hx₂_mem : x₂ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q₂).2
    have hdiff : x - (x₁ + x₂) ∈ (𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmk : (Submodule.Quotient.mk (Quotient.out (e (q₁, q₂))) : fracQuot I 𝔡Inv) =
          Submodule.Quotient.mk ⟨x₁ + x₂, Submodule.add_mem _ (hI₁_le_I hx₁_mem) (hI₂_le_I hx₂_mem)⟩ := by
        refine (Quotient.out_eq (e (q₁, q₂))).trans ?_
        change crtMap (q₁, q₂) = _
        have hq₁ : q₁ = Submodule.Quotient.mk (Quotient.out q₁) := (Quotient.out_eq q₁).symm
        have hq₂ : q₂ = Submodule.Quotient.mk (Quotient.out q₂) := (Quotient.out_eq q₂).symm
        conv_lhs => rw [hq₁, hq₂]
        exact hcrt_mk (Quotient.out q₁) (Quotient.out q₂)
      rw [Submodule.Quotient.eq, Submodule.mem_comap] at hmk; exact hmk
    have heval_out : evalSignedChar ψ x I⁻¹ = evalSignedChar ψ (x₁ + x₂) I⁻¹ := by
      rw [show x = (x₁ + x₂) + (x - (x₁ + x₂)) by ring]
      exact evalSignedChar_add_mem ψ (Submodule.add_mem _ (hI₁_le_I hx₁_mem) (hI₂_le_I hx₂_mem))
        (by rwa [← Units.val_mul, hI_mul_ab])
    have hexp_out : Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x₁ : ℚ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x₂ : ℚ) : ℂ)) := by
      have htr : Algebra.trace ℚ F x = Algebra.trace ℚ F x₁ + Algebra.trace ℚ F x₂ +
          Algebra.trace ℚ F (x - (x₁ + x₂)) := by
        have h1 : x = x₁ + x₂ + (x - (x₁ + x₂)) := by ring
        conv_lhs => rw [h1]
        simp only [map_add]
      rw [htr]; push_cast
      rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add, exp_trace_eq_one_of_mem_𝔡Inv hdiff, mul_one]
    have heval_prod : evalSignedChar ψ (x₁ + x₂) I⁻¹ =
        evalSignedChar ψ₁ (x₁ + x₂) I⁻¹ * evalSignedChar ψ₂ (x₁ + x₂) I⁻¹ :=
      (evalSignedChar_inducedProdChar ψ₁ (rayCharPrimFin χ₂) (x₁ + x₂)).symm
    have heval_1 : evalSignedChar ψ₁ (x₁ + x₂) I⁻¹ =
        evalSignedChar ψ₁ x₁ I₁⁻¹ * charOnIdeal ψ₁ 𝔟₀.1 := by
      rw [evalSignedChar_add_mem ψ₁ (hI₁_le_I hx₁_mem) (by rwa [← Units.val_mul, hI_mul_a])]
      have hm := evalSignedChar_mul ψ₁ hx₁_mem (h_one_le_inv 𝔟₀ (FractionalIdeal.one_mem_one _))
      rw [mul_one, ← hI_eq₁, inv_inv, evalSignedChar_one_mk0] at hm; exact hm
    have heval_2 : evalSignedChar ψ₂ (x₁ + x₂) I⁻¹ =
        evalSignedChar ψ₂ x₂ I₂⁻¹ * charOnIdeal ψ₂ 𝔞₀.1 := by
      rw [add_comm x₁ x₂, evalSignedChar_add_mem ψ₂ (hI₂_le_I hx₂_mem) (by rwa [← Units.val_mul, hI_mul_b])]
      have hm := evalSignedChar_mul ψ₂ hx₂_mem (h_one_le_inv 𝔞₀ (FractionalIdeal.one_mem_one _))
      rw [mul_one, ← hI_eq₂, inv_inv, evalSignedChar_one_mk0] at hm; exact hm
    rw [hI_inv, hI₁_inv, hI₂_inv, heval_out, heval_prod, heval_1, heval_2, hexp_out]; ring
  change (∑ᶠ q : fracQuot I 𝔡Inv, _) =
    charOnIdeal ψ₁ 𝔟₀.1 * charOnIdeal ψ₂ 𝔞₀.1 * (∑ᶠ q₁ : fracQuot I₁ 𝔡Inv, _) *
      (∑ᶠ q₂ : fracQuot I₂ 𝔡Inv, _)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv e (fun p ↦
      evalSignedChar ψ (Quotient.out (e p)).1 (FractionalIdeal.mk0 F (𝔞₀ * 𝔟₀) * 𝔡Inv⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (Quotient.out (e p)).1 : ℚ) : ℂ)))
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

end TotallyReal

end Lib.HilbertModularForms
