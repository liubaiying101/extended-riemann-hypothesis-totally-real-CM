module

public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1Helpers
public import Lib.HilbertModularForms.Silliman.OddCase1WHelper
import Lib.BrumerStark.Ribet.RingBridge
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SylowAndCPk
import Mathlib.Tactic.TypeStar

/-!
# Case-1 Analytic `W₁` and `W_k` Constant-Term Identities

Analytic constant-term and `q`-expansion identities for `W₁` and `W_k` in Case 1
(`S.Sram = ∅`) specialized at any `φ : S.R →+* ℂ`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section Case1Complex

private theorem analyticWk_one_eq_psiP' (hEis : EisensteinConstTermProp)
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {k : ℤ} (hk : 1 ≤ k) {𝔠 : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    {ψ : NarrowRayClassGroup 𝔠 →* ℂˣ} (hψ : IsTotallyOddChar ψ) (hk_odd : Odd k) :
    analyticWk P k 𝔠 T ∅ ψ .one = analyticWk P k 𝔠 T ∅ ψ .psiP := by
  have hsign1 (w : {w : InfinitePlace F // w.IsReal}) :
      charSign (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) w = 0 := by simp [charSign, map_one]
  have hk_mod2 : (k : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hk_odd; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  have hnot2 : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (η : NarrowRayClassGroup 𝔪 →* ℂˣ),
      ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧ RayClassCharacter.conductor η = Modulus.one F ∧
        RayClassCharacter.conductor (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = Modulus.one F) := by
    rintro _ _ ⟨_, rfl, _⟩; obtain ⟨m, hm⟩ := hk_odd; omega
  have hhas1 : HasEisensteinVariant P k 𝔠 ∅ ψ .one :=
    hEis.hasEisenstein F P k hk 𝔠 1 ψ 1 (fun w ↦ by rw [hψ w, hsign1 w, add_zero, hk_mod2]) (hnot2 ψ)
  have hψP_odd : IsTotallyOddChar (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal ∅)))) := fun w ↦ by
    have heq : ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal ∅))) =
        RayClassCharacter.induced (narrowRayModulus_dvd_mul 𝔠 (prodIdeal ∅)) ψ :=
      MonoidHom.ext fun x ↦ (RayClassCharacter.induced_apply _ ψ x).symm
    unfold charSign; rw [heq, HeckeCharacter.ofRayClassCharacter_induced]; exact hψ w
  have hhasP : HasEisensteinVariant P k 𝔠 ∅ ψ .psiP :=
    hEis.hasEisenstein F P k hk (𝔠 * prodIdeal ∅) 1 _ 1
      (fun w ↦ by rw [hψP_odd w, hsign1 w, add_zero, hk_mod2]) (hnot2 _)
  have hlev : wkLevel 𝔠 T ∅ .psiP = wkLevel 𝔠 T ∅ .one := by simp [wkLevel, prodIdeal]
  refine eq_of_qExp_coeff_eq P (by omega) (wkLevel 𝔠 T ∅ .one)
    (ModularFormsChar_le k _ _ (analyticWk_mem_char P k 𝔠 T ∅ ψ .one hhas1))
    (hlev ▸ ModularFormsChar_le k _ _ (analyticWk_mem_char P k 𝔠 T ∅ ψ .psiP hhasP)) ?_
  rw [qExp_coeff_analyticWk P k 𝔠 T ∅ ψ .one hhas1, qExp_coeff_analyticWk P k 𝔠 T ∅ ψ .psiP hhasP]
  funext 𝔪; simp only [wkCoeff, wkCoeffGen, smoothT, smoothCoeff, eisSum, charDeplete_empty]

private theorem isFinitePrimitive_of_conductor_one' {F : Type} [Field F] [NumberField F]
    {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) :
    IsFinitePrimitive ψ := by
  subst h𝔠1; unfold IsFinitePrimitive; rw [Submonoid.coe_one, Ideal.one_eq_top]
  exact top_unique ((Ideal.one_eq_top (R := 𝓞 F)) ▸
    Ideal.le_of_dvd (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψ)).1)

private theorem deltaC0_one_eq_one' {F : Type} [Field F] [NumberField F]
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) :
    deltaC0 P (1 * prodIdeal ∅) 𝔫 𝒜 = 1 := by
  unfold deltaC0; apply ite_eq_left; intro v hv _
  rw [prodIdeal, Finset.prod_empty, mul_one, Submonoid.coe_one, Ideal.one_eq_top] at hv
  exact absurd (top_unique (Ideal.le_of_dvd hv)) v.isPrime.ne_top

private theorem case1C0Term_map' {F : Type} [Field F] [NumberField F]
    (P : PolarizationData F) {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (Lval : R) (𝒜 : CuspRep F) :
    f (case1C0Term P h𝔠1 T k R ψ Lval 𝒜) =
      case1C0Term P h𝔠1 T k S ((Units.map f.toMonoidHom).comp ψ) (f Lval) 𝒜 := by
  dsimp only [case1C0Term]
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_natCast, charOnIdeal_map]; rfl

private theorem case1C0Term_eq_gauss' {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (P : PolarizationData F) {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ)
    {χC : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χC (cmConjAut F H) = -1) (Lval : ℂ) (𝒜 : CuspRep F) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    let ψC := χC.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)
    case1C0Term P h𝔠1 T k ℂ ψC Lval 𝒜 =
      deltaC0 P (𝔠 * prodIdeal ∅) 𝔫 𝒜 * (rayCharGaussSum ψC / (Ideal.absNorm 𝔠.1 : ℂ) ^ (k : ℤ)) *
        evalSignedChar ψC (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹) * Lval *
        (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψC v.asIdeal)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ (k : ℤ))) := by
  subst h𝔠1; intro 𝔫 ψC
  rw [deltaC0_one_eq_one', Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one,
    one_zpow, div_one, one_mul, mul_assoc (rayCharGaussSum ψC), ← mul_assoc (rayCharGaussSum ψC),
    gaussSum_mul_evalSignedChar_one P hadm hχ_odd 𝒜]
  dsimp only [case1C0Term]; simp only [zpow_natCast]
  congr 3; dsimp only [charOnFracIdeal]; rw [dite_eq_left (mem_idealsPrimeTo_narrowRayModulus_one _)]

private theorem oddR_cmConj_eq_neg_one {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (S : OddHMFSetup ℓ F H) :
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R
      (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) (cmConjAut F H)) = -1 := by
  let G := H ≃ₐ[F] H
  let σ0 : G := cmConjAut F H
  have hcG' : σ0 ∈ S.G' := Ribet.cmConjAut_mem_G' S.D.hℓ_odd S.hG'_index
  let Ichi : Ideal (MonoidAlgebra S.O G) :=
    Ideal.span (Set.range fun g : S.G' ↦
      MonoidAlgebra.single (g : G) (1 : S.O) - MonoidAlgebra.single (1 : G) (S.χ g : S.O))
  have hquot : Ideal.Quotient.mk Ichi (MonoidAlgebra.single σ0 (1 : S.O)) =
      Ideal.Quotient.mk Ichi (MonoidAlgebra.single (1 : G) (-1 : S.O)) := by
    have h1 : Ideal.Quotient.mk Ichi
        (MonoidAlgebra.single σ0 (1 : S.O) -
          MonoidAlgebra.single (1 : G) (S.χ ⟨σ0, hcG'⟩ : S.O)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨σ0, hcG'⟩, rfl⟩)
    rw [(Ideal.Quotient.mk Ichi).map_sub, sub_eq_zero] at h1
    have hχcm : (S.χ ⟨σ0, hcG'⟩ : S.O) = -1 := by
      simpa using congrArg Units.val (S.hχ_odd ⟨σ0, hcG'⟩ rfl)
    simpa [hχcm] using h1
  let Iann : Ideal (chiComponent S.O G S.G' S.χ) :=
    annihilatorIdeal ((algebraMap (MonoidAlgebra ℤ G) (chiComponent S.O G S.G' S.χ)) S.Θ_sharp)
  change Ideal.Quotient.mk Iann (Ideal.Quotient.mk Ichi
    (MonoidAlgebra.mapRingHom G (Int.castRingHom S.O) (MonoidAlgebra.single σ0 (1 : ℤ)))) = -1
  rw [MonoidAlgebra.mapRingHom_single, map_one, hquot, MonoidAlgebra.single_neg,
    (Ideal.Quotient.mk Ichi).map_neg, (Ideal.Quotient.mk Iann).map_neg,
    ← MonoidAlgebra.one_def, (Ideal.Quotient.mk Ichi).map_one, (Ideal.Quotient.mk Iann).map_one]

private theorem oddR_theta_eval {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (S : OddHMFSetup ℓ F H) (φ : S.R →+* ℂ) :
    let χC : (H ≃ₐ[F] H) →* ℂˣ :=
      (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R)).toMonoidHom).comp
        (MonoidAlgebra.of ℤ (H ≃ₐ[F] H)).toHomUnits
    φ S.Θ = smoothedLValueT F H S.Sram S.D.T χC := by
  intro χC
  let G := H ≃ₐ[F] H
  rw [← S.hΘ χC]
  have hsum : S.Θ_sharp = ∑ σ : G, (S.Θ_sharp.coeff σ) • MonoidAlgebra.of ℤ G σ := by
    ext τ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply]
  have hterm : ∀ σ : G,
      φ (algebraMap (MonoidAlgebra ℤ G) S.R ((S.Θ_sharp.coeff σ) • MonoidAlgebra.of ℤ G σ)) =
        (S.Θ_sharp.coeff σ : ℂ) * (χC σ : ℂ) := fun σ ↦ by
    rw [Algebra.smul_def, (algebraMap (MonoidAlgebra ℤ G) S.R).map_mul, φ.map_mul]
    have h1 : (algebraMap (MonoidAlgebra ℤ G) S.R) ((algebraMap ℤ (MonoidAlgebra ℤ G)) (S.Θ_sharp.coeff σ)) =
        ((S.Θ_sharp.coeff σ : ℤ) : S.R) := map_intCast (algebraMap (MonoidAlgebra ℤ G) S.R) _
    rw [h1, map_intCast]; rfl
  let fR : MonoidAlgebra ℤ G →+* ℂ := φ.comp (algebraMap (MonoidAlgebra ℤ G) S.R)
  change fR S.Θ_sharp = _
  rw [congrArg fR hsum, map_sum fR]
  exact Finset.sum_congr rfl fun σ _ ↦ hterm σ

theorem case1_W1_complex_spec
    (hEis : EisensteinConstTermProp)
    {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) (hSram : S.Sram = ∅)
    (h𝔠1 : S.𝔠 = 1) (hdiv : S.𝔠.1 ∣ (wkLevel S.𝔠 S.D.T ∅ .one).1)
    (h𝔫 : wkLevel S.𝔠 S.D.T ∅ .one ≠ 1)
    (r₀ : ℕ) (u₀ : S.R)
    (hu₀ : ∀ φ : S.R →+* ℂ,
      let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
      φ u₀ = (ℓ : ℂ) ^ r₀ * (rayCharLValue ψφ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F))
    (h2_unit : IsUnit ((2 : S.R) ^ Module.finrank ℚ F))
    (φ : S.R →+* ℂ) :
    let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
    let ψₙ := wkChar S.𝔠 S.D.T ∅ .one S.ψ
    let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
    let fW1 := analyticWk S.P 1 S.𝔠 S.D.T ∅ ψφ .one
    let w0R : NarrowClassGroup F → S.R := fun c ↦
      case1C0Term S.P h𝔠1 S.D.T 1 S.R S.ψ u₀ (stdInftyCuspRep c) +
        (ℓ : S.R) ^ r₀ * ((h2_unit.unit⁻¹ : S.Rˣ) * S.Θ)
    fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) ∧
    (∀ 𝔪, (qExp S.P 1 fW1).coeff 𝔪 = φ (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪)) ∧
    (∀ c, (ℓ : ℂ) ^ r₀ * (qExp S.P 1 fW1).const c = φ (w0R c)) ∧
    (∀ g, (ℓ : ℂ) ^ r₀ * constTermMap S.P ℓ 1 𝔫 fW1 g =
      φ (case1C0Term S.P h𝔠1 S.D.T 1 S.R S.ψ u₀ (cuspRepOfGL S.P 𝔫 g)) +
        (ℓ : ℂ) ^ r₀ * φ ((h2_unit.unit⁻¹ : S.Rˣ) * S.Θ *
          cuspInftyCharVec S.P hdiv h𝔫 S.R S.ψ g)) := by
  classical
  intro 𝔫 ψₙ ψφ fW1 w0R
  let G := H ≃ₐ[F] H
  let χC : G →* ℂˣ :=
    (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) S.R)).toMonoidHom).comp
      (MonoidAlgebra.of ℤ G).toHomUnits
  have hψφ_eq : ψφ = χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by ext a; rfl
  have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by
    change φ (algebraMap (MonoidAlgebra ℤ G) S.R (MonoidAlgebra.of ℤ G (cmConjAut F H))) = -1
    rw [oddR_cmConj_eq_neg_one S, φ.map_neg, φ.map_one]
  have hψφ_odd : IsTotallyOddChar ψφ := by rw [hψφ_eq]; exact isTotallyOddChar_of_artin S.hadm hχC_odd
  have hhas : HasEisensteinVariant S.P 1 S.𝔠 ∅ ψφ .one :=
    hEis.hasEisenstein F S.P 1 le_rfl S.𝔠 1 ψφ 1 (fun w ↦ by rw [hψφ_odd w]; simp [charSign, map_one]) (by omega)
  have hfW1_char : fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) :=
    mem_modularFormsChar_unitsMap_wkChar φ S.ψ (analyticWk_mem_char S.P 1 S.𝔠 S.D.T ∅ ψφ .one hhas)
  have h2div : φ ((h2_unit.unit⁻¹ : S.Rˣ) * S.Θ) = φ S.Θ / (2 : ℂ) ^ Module.finrank ℚ F := by
    have h1 := congrArg φ h2_unit.val_inv_mul
    rw [map_mul, map_pow, map_ofNat, map_one] at h1
    rw [map_mul, eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_right_comm, h1, one_mul]
  have hprim_eval (𝒜 : CuspRep F) :
      evalSignedChar (rayCharPrimFin ψφ)⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ = evalSignedChar ψφ⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ := by
    have hhecke : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 ψφ))
        (rayCharPrimFin ψφ) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus S.𝔠) ψφ := by
      dsimp only [rayCharPrimFin]
      rw [HeckeCharacter.ofRayClassCharacter_induced,
        ← HeckeCharacter.ofRayClassCharacter_induced (RayClassCharacter.conductor_dvd ψφ),
        RayClassCharacter.induced_primitiveCharacter]
    have h𝔟 : finiteConductor0 ψφ = S.𝔠 := Subtype.ext (isFinitePrimitive_of_conductor_one' h𝔠1 ψφ)
    exact (show ∀ {𝔫₁} (_ : 𝔫₁ = S.𝔠) (ψ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ),
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) ψ₁ =
          HeckeCharacter.ofRayClassCharacter (narrowRayModulus S.𝔠) ψφ →
        evalSignedChar ψ₁⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ = evalSignedChar ψφ⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ from
      fun h ψ₁ hh ↦ by subst h; exact congrArg (fun η : NarrowRayClassGroup S.𝔠 →* ℂˣ ↦
        evalSignedChar η⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹) (HeckeCharacter.ofRayClassCharacter_injective _ hh)) h𝔟 _ hhecke
  have hconst_formula (𝒜 : CuspRep F) : (ℓ : ℂ) ^ r₀ * normConstTerm S.P 1 𝔫 fW1 𝒜 =
      φ (case1C0Term S.P h𝔠1 S.D.T 1 S.R S.ψ u₀ 𝒜) +
        (ℓ : ℂ) ^ r₀ * (deltaCInfty S.P 𝔫 𝔫 𝒜 * evalSignedChar ψφ⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ *
          φ ((h2_unit.unit⁻¹ : S.Rˣ) * S.Θ)) := by
    have hct := hEis.constTerm_analyticWk_eq_one F S.P S.𝔠 S.D.T ∅ ψφ
      (isFinitePrimitive_of_conductor_one' h𝔠1 ψφ) hψφ_odd (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
      (fun v _ hd ↦ by
        rw [h𝔠1, prodIdeal, Finset.prod_empty, mul_one, Submonoid.coe_one, Ideal.one_eq_top] at hd
        exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))) 𝒜
    rw [show wkLevel S.𝔠 S.D.T ∅ .psiP = 𝔫 by simp [𝔫, wkLevel, prodIdeal]] at hct
    have hsupp1 (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ (narrowRayModulus (prodIdeal ∅)).support) : False :=
      v.isPrime.ne_top (top_unique (Ideal.le_of_dvd (by
        simpa [prodIdeal, Ideal.one_eq_top] using (Modulus.mem_support_iff _ v).mp hv)))
    have hJ1 : JSet S.P 𝔫 (prodIdeal ∅) 𝒜 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hsupp1 v (Finset.mem_filter.mp hv).1
    have hJ2 : JSetCompl S.P 𝔫 (prodIdeal ∅) 𝒜 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hsupp1 v (Finset.mem_filter.mp hv).1
    have hcg := case1C0Term_eq_gauss' S.P h𝔠1 S.hadm S.D.T 1 hχC_odd (φ u₀) 𝒜
    rw [← hψφ_eq] at hcg
    have hST : rayCharLValueST ψφ ∅ S.D.T 0 = φ S.Θ := by
      rw [hψφ_eq, hEis.rayCharLValueST_eq_smoothedLValueT F H S.𝔠 S.hadm ∅ S.D.T χC, ← hSram]
      exact (oddR_theta_eval S φ).symm
    have hu₀φ : φ u₀ = (ℓ : ℂ) ^ r₀ * (rayCharLValue ψφ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F) := hu₀ φ
    rw [show fW1 = analyticWk S.P 1 S.𝔠 S.D.T ∅ ψφ .psiP from
        analyticWk_one_eq_psiP' hEis S.P le_rfl hψφ_odd odd_one, hct,
      case1C0Term_map' S.P h𝔠1 S.D.T 1 φ S.ψ,
      show (Units.map φ.toMonoidHom).comp S.ψ = ψφ from rfl,
      hcg, hu₀φ, hJ1, hJ2, Finset.prod_empty, Finset.prod_empty, Finset.prod_empty,
      mul_one, mul_one, mul_one, show S.𝔠 * prodIdeal S.D.T = 𝔫 from rfl,
      hST, ← h2div]
    simp only [Nat.cast_one, zpow_one]; ring
  refine ⟨hfW1_char, fun 𝔪 ↦ ?_, fun c ↦ ?_, fun g ↦ ?_⟩
  · rw [qExp_coeff_analyticWk S.P 1 S.𝔠 S.D.T ∅ ψφ .one hhas]
    exact (wkCoeff_map φ 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪).symm
  · rw [← normConstTerm_stdInftyCuspRep S.P (ModularFormsChar_le 1 𝔫 _ hfW1_char) c,
      hconst_formula (stdInftyCuspRep c),
      show deltaCInfty S.P 𝔫 𝔫 (stdInftyCuspRep c) = 1 from by
        unfold deltaCInfty; exact ite_eq_left (stdInftyCusp_mem_CInftySet S.P 𝔫 𝔫 c),
      evalSignedChar_stdInftyCuspRep, one_mul, one_mul]
    dsimp only [w0R]; simp only [φ.map_add, φ.map_mul, φ.map_pow, map_natCast]
  · unfold constTermMap
    rw [ite_eq_left (mem_CuspPUnram_of_conductor_one hSram _), normConstTermAdelic,
      hconst_formula (cuspRepOfGL S.P 𝔫 g), φ.map_mul, φ.map_mul, φ.map_mul,
      cuspInftyCharVec_map S.P hdiv h𝔫 φ S.ψ g,
      cuspInftyCharVec_complex S.P hdiv h𝔫 ψφ hψφ_odd g, hprim_eval]; ring

theorem case1_Wk_complex_spec
    (hEis : EisensteinConstTermProp)
    {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) (h𝔠1 : S.𝔠 = 1) (hSram : S.Sram = ∅)
    (k : ℕ) (hk2 : 2 ≤ k) (hk_odd : Odd k)
    (r₀ : ℕ) (u₀ : S.R)
    (hu₀ : ∀ φ : S.R →+* ℂ,
      let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
      φ u₀ = (ℓ : ℂ) ^ r₀ * (rayCharLValue ψφ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F))
    (x' : S.R)
    (hx'_L : ∀ φ : S.R →+* ℂ,
      let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
      φ x' * rayCharLValue ψφ⁻¹ 0 = rayCharLValue ψφ⁻¹ (1 - (k : ℂ)))
    (φ : S.R →+* ℂ) :
    let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
    let ψₙ := wkChar S.𝔠 S.D.T ∅ .one S.ψ
    let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
    let fWk := analyticWk S.P k S.𝔠 S.D.T ∅ ψφ .one
    fWk ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) ∧
    (∀ 𝔪, (qExp S.P k fWk).coeff 𝔪 = φ (wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one 𝔪)) ∧
    (∀ g, (ℓ : ℂ) ^ r₀ * constTermMap S.P ℓ k 𝔫 fWk g =
      φ (x' * case1C0Term S.P h𝔠1 S.D.T k S.R S.ψ u₀ (cuspRepOfGL S.P 𝔫 g))) := by
  classical
  intro 𝔫 ψₙ ψφ fWk
  let G := H ≃ₐ[F] H
  let χC : G →* ℂˣ :=
    (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) S.R)).toMonoidHom).comp
      (MonoidAlgebra.of ℤ G).toHomUnits
  have hψφ_eq : ψφ = χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by ext a; rfl
  have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by
    change φ (algebraMap (MonoidAlgebra ℤ G) S.R (MonoidAlgebra.of ℤ G (cmConjAut F H))) = -1
    rw [oddR_cmConj_eq_neg_one S, φ.map_neg, φ.map_one]
  have hψφ_odd : IsTotallyOddChar ψφ := by rw [hψφ_eq]; exact isTotallyOddChar_of_artin S.hadm hχC_odd
  have hk_oddZ : Odd (k : ℤ) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m, by push_cast; ring⟩
  have hk_mod2 : ((k : ℤ) : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hk_odd; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  have hhas : HasEisensteinVariant S.P k S.𝔠 ∅ ψφ .one :=
    hEis.hasEisenstein F S.P k (by omega) S.𝔠 1 ψφ 1
      (fun w ↦ by rw [hψφ_odd w, hk_mod2]; simp [charSign, map_one])
      (by rintro ⟨_, h2, _⟩; obtain ⟨m, hm⟩ := hk_odd; omega)
  have hfWk_char : fWk ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) :=
    mem_modularFormsChar_unitsMap_wkChar φ S.ψ (analyticWk_mem_char S.P k S.𝔠 S.D.T ∅ ψφ .one hhas)
  refine ⟨hfWk_char, fun 𝔪 ↦ ?_, fun g ↦ ?_⟩
  · rw [qExp_coeff_analyticWk S.P k S.𝔠 S.D.T ∅ ψφ .one hhas]
    exact (wkCoeff_map φ k S.𝔠 S.D.T ∅ S.ψ .one 𝔪).symm
  · unfold constTermMap
    rw [ite_eq_left (mem_CuspPUnram_of_conductor_one hSram _), normConstTermAdelic]
    have hct := hEis.constTerm_analyticWk_gt_one F S.P k (by omega) hk_oddZ S.𝔠 S.D.T ∅ ψφ
      (isFinitePrimitive_of_conductor_one' h𝔠1 ψφ) hψφ_odd (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
      (fun v _ hd ↦ by
        rw [h𝔠1, prodIdeal, Finset.prod_empty, mul_one, Submonoid.coe_one, Ideal.one_eq_top] at hd
        exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))) (cuspRepOfGL S.P 𝔫 g)
    rw [show wkLevel S.𝔠 S.D.T ∅ .psiP = 𝔫 by simp [𝔫, wkLevel, prodIdeal]] at hct
    have hcg := case1C0Term_eq_gauss' S.P h𝔠1 S.hadm S.D.T k hχC_odd (φ u₀) (cuspRepOfGL S.P 𝔫 g)
    rw [← hψφ_eq] at hcg
    rw [show fWk = analyticWk S.P k S.𝔠 S.D.T ∅ ψφ .psiP from
        analyticWk_one_eq_psiP' hEis S.P (by omega) hψφ_odd hk_oddZ, hct,
      φ.map_mul, case1C0Term_map' S.P h𝔠1 S.D.T k φ S.ψ,
      show (Units.map φ.toMonoidHom).comp S.ψ = ψφ from rfl, hcg, Finset.prod_empty, mul_one]
    have hxu : φ x' * φ u₀ =
        (ℓ : ℂ) ^ r₀ * (rayCharLValue ψφ⁻¹ (1 - ((k : ℤ) : ℂ)) / (2 : ℂ) ^ Module.finrank ℚ F) := by
      have h1 := hx'_L φ
      dsimp only at h1
      rw [show rayCharLValue ψφ⁻¹ (1 - ((k : ℤ) : ℂ)) = rayCharLValue ψφ⁻¹ (1 - (k : ℂ)) by norm_cast,
        ← h1, hu₀ φ]
      change φ x' * (↑ℓ ^ r₀ * (rayCharLValue ψφ⁻¹ 0 / 2 ^ Module.finrank ℚ F)) =
        ↑ℓ ^ r₀ * (φ x' * rayCharLValue ψφ⁻¹ 0 / 2 ^ Module.finrank ℚ F)
      ring
    simp only [zpow_natCast]
    have hrhs_eq : (deltaC0 S.P (S.𝔠 * prodIdeal ∅) 𝔫 (cuspRepOfGL S.P 𝔫 g) *
          (rayCharGaussSum ψφ / (Ideal.absNorm S.𝔠.1 : ℂ) ^ k) *
          evalSignedChar ψφ (-(cuspRepOfGL S.P 𝔫 g).c)
            (periodIdeal S.P (cuspRepOfGL S.P 𝔫 g).cl * (cuspB S.P (cuspRepOfGL S.P 𝔫 g))⁻¹) *
          (φ x' * φ u₀) *
        ∏ v ∈ JSet S.P 𝔫 (prodIdeal S.D.T) (cuspRepOfGL S.P 𝔫 g), (1 - charOnIdeal ψφ v.asIdeal)) *
        ∏ v ∈ JSetCompl S.P 𝔫 (prodIdeal S.D.T) (cuspRepOfGL S.P 𝔫 g),
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ k) =
        φ x' * ((deltaC0 S.P (S.𝔠 * prodIdeal ∅) 𝔫 (cuspRepOfGL S.P 𝔫 g) *
          (rayCharGaussSum ψφ / (Ideal.absNorm S.𝔠.1 : ℂ) ^ k) *
          evalSignedChar ψφ (-(cuspRepOfGL S.P 𝔫 g).c)
            (periodIdeal S.P (cuspRepOfGL S.P 𝔫 g).cl * (cuspB S.P (cuspRepOfGL S.P 𝔫 g))⁻¹) *
          φ u₀ *
        ∏ v ∈ JSet S.P 𝔫 (prodIdeal S.D.T) (cuspRepOfGL S.P 𝔫 g), (1 - charOnIdeal ψφ v.asIdeal)) *
        ∏ v ∈ JSetCompl S.P 𝔫 (prodIdeal S.D.T) (cuspRepOfGL S.P 𝔫 g),
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ k)) := by ring
    rw [← hrhs_eq, hxu]; ring

end Case1Complex

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
