module

public import Lib.DeligneRibet.PadicLFunction.StickelbergerCongruence
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.ConductorConverse
public import Lib.HilbertModularForms.Silliman.CuspInftyVec
public import Lib.HilbertModularForms.Silliman.OddAlgHelper
public import Lib.HilbertModularForms.Silliman.OddCase1GaussHelper
public import Lib.HilbertModularForms.Silliman.OddCase1RatioHelper
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.OddCase2W1Helper
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.Tactic.TypeStar
import Lib.BrumerStark.ClassNumber.PadicDVR

/-!
# Weight-`1` and Weight-`k` Algebraic Eisenstein Series for Odd-`ℓ` Case 1 (`DK Thm 8.17`)
Constructs `oddCase1W1_alg` and `oddCase1Wk_alg` over `oddChars S → FractionRing S.O` when `S.Sram = ∅`.
-/
@[expose] public section
noncomputable section
namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber Lib.DeligneRibet.PadicLFunction
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section OddCase1W

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private theorem analyticWk_one_eq_psiP (hEis : EisensteinConstTermProp) (P : PolarizationData F)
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

omit [IsTotallyReal F] in
private theorem isFinitePrimitive_of_conductor_one {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) : IsFinitePrimitive ψ := by
  subst h𝔠1; unfold IsFinitePrimitive; rw [Submonoid.coe_one, Ideal.one_eq_top]
  exact top_unique ((Ideal.one_eq_top (R := 𝓞 F)) ▸
    Ideal.le_of_dvd (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψ)).1)

omit [IsTotallyReal F] in
private theorem deltaC0_one_eq_one (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) :
    deltaC0 P (1 * prodIdeal ∅) 𝔫 𝒜 = 1 := by
  unfold deltaC0; apply ite_eq_left; intro v hv _
  rw [prodIdeal, Finset.prod_empty, mul_one, Submonoid.coe_one, Ideal.one_eq_top] at hv
  exact absurd (top_unique (Ideal.le_of_dvd hv)) v.isPrime.ne_top

theorem mem_CuspPUnram_of_conductor_one {S : OddHMFSetup ℓ F H} (hSram : S.Sram = ∅)
    (C : AdelicCusp F (wkLevel S.𝔠 S.D.T ∅ .one)) :
    C ∈ CuspPUnram ℓ (wkLevel S.𝔠 S.D.T ∅ .one) := by
  have h𝔠1 : S.𝔠 = 1 := oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S hSram
  have h𝔠_p : ∀ v ∈ (narrowRayModulus S.𝔠).support, (ℓ : 𝓞 F) ∈ v.asIdeal := fun v hv ↦ by
    rw [h𝔠1, Modulus.mem_support_iff] at hv
    exact absurd (top_unique ((Ideal.one_eq_top (R := 𝓞 F)) ▸ Ideal.le_of_dvd hv)) v.isPrime.ne_top
  have hp1 : pPartIdeal ℓ (wkLevel S.𝔠 S.D.T ∅ .one) = 1 := by
    rw [(pPartIdeal_wkLevel_eq ℓ h𝔠_p S.D.hT_ℓ).2, h𝔠1]
  unfold CuspPUnram; rw [hp1]
  induction C using Quotient.inductionOn with
  | h g =>
    intro v; rw [narrowRayModulus_exponent_one, min_eq_left (Nat.zero_le _)]
    simp only [Nat.cast_zero, neg_zero, WithZero.exp_zero, one_mul]; exact le_max_right _ _

/-- Case-1 `C_0` constant-term building block at weight `k ≥ 1` and cusp `𝒜`. -/
def case1C0Term (P : PolarizationData F) {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ)
    (R : Type*) [CommRing R] (ψ : NarrowRayClassGroup 𝔠 →* Rˣ) (Lval : R) (𝒜 : CuspRep F) : R :=
  let 𝔫 := wkLevel 𝔠 T ∅ .one
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (P.t 𝒜.cl)⁻¹ * (cuspB P 𝒜)⁻¹
  let u : R := (ψ (h𝔠1 ▸ rayClassMk (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))
    ⟨I, mem_idealsPrimeTo_narrowRayModulus_one I⟩) : R)
  u * Lval *
    (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : R) - charOnIdeal ψ v.asIdeal)) *
    (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : R) - (Ideal.absNorm v.asIdeal : R) ^ k))

omit [IsTotallyReal F] in
private theorem case1C0Term_map (P : PolarizationData F) {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (Lval : R) (𝒜 : CuspRep F) :
    f (case1C0Term P h𝔠1 T k R ψ Lval 𝒜) =
      case1C0Term P h𝔠1 T k S ((Units.map f.toMonoidHom).comp ψ) (f Lval) 𝒜 := by
  dsimp only [case1C0Term]
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_natCast, charOnIdeal_map]; rfl

private theorem case1C0Term_eq_gauss (P : PolarizationData F) {𝔠 : (Ideal (𝓞 F))⁰} (h𝔠1 : 𝔠 = 1)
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
  rw [deltaC0_one_eq_one, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one,
    one_zpow, div_one, one_mul, mul_assoc (rayCharGaussSum ψC), ← mul_assoc (rayCharGaussSum ψC),
    gaussSum_mul_evalSignedChar_one P hadm hχ_odd 𝒜]
  dsimp only [case1C0Term]; simp only [zpow_natCast]
  congr 3; dsimp only [charOnFracIdeal]; rw [dite_eq_left (mem_idealsPrimeTo_narrowRayModulus_one _)]

private theorem charEvalRat_inv_complex (S : OddHMFSetup ℓ F H) [CharZero S.O]
    (ιK : FractionRing S.O →+* ℂ) (χ : oddChars S) {k : ℕ}
    {Θ : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ : IsStickelbergerSharpAtOneSubT F H ∅ ∅ k Θ) :
    let χC : (H ≃ₐ[F] H) →* ℂˣ :=
      (Units.map (ιK.comp (algebraMap S.O (FractionRing S.O))).toMonoidHom).comp χ.1
    ιK (charEvalRat χ.1⁻¹ Θ) =
      rayCharLValue (χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm))⁻¹ (1 - (k : ℂ)) := by
  intro χC
  have hsum : Θ = ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (Θ.coeff σ) := by
    ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  have h1 : ιK (charEvalRat χ.1⁻¹ Θ) = smoothedLValueAtOneSubT F H ∅ ∅ k χC⁻¹ := by
    rw [← hΘ χC⁻¹]
    conv_lhs => dsimp only [charEvalRat]; rw [hsum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, χC]
  rw [h1]
  have hψinv : (χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm))⁻¹ =
      χC⁻¹.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by ext a; simp
  rw [hψinv, rayCharLValue_comp_artin S.hadm χC⁻¹]
  simp [smoothedLValueAtOneSubT, Iwasawa.sDepletedHeckeL]

private theorem psiK_map_eq_artin (S : OddHMFSetup ℓ F H) (ιK : FractionRing S.O →+* ℂ)
    (χ : oddChars S) :
    let evK : S.R →+* FractionRing S.O := (Pi.evalRingHom _ χ).comp (oddJointEvalK S).toRingHom
    let ψK : NarrowRayClassGroup S.𝔠 →* (FractionRing S.O)ˣ := (Units.map evK.toMonoidHom).comp S.ψ
    let χC : (H ≃ₐ[F] H) →* ℂˣ :=
      (Units.map (ιK.comp (algebraMap S.O (FractionRing S.O))).toMonoidHom).comp χ.1
    (Units.map ιK.toMonoidHom).comp ψK = χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) :=
  MonoidHom.ext fun a ↦ Units.ext <| by
    change ιK (oddJointEvalK S (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R
      (MonoidAlgebra.single (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm a) (1 : ℤ))) χ) = _
    rw [oddJointEvalK_algebraMap, MonoidAlgebra.mapRingHom_single, map_one]
    simp [MonoidHom.charEval]

/-- Weight-`1` algebraic Eisenstein series `W₁` over `oddChars S → FractionRing S.O` in Case 1
(`S.Sram = ∅`). -/
theorem oddCase1W1_alg (hEis : EisensteinConstTermProp)
    (S : OddHMFSetup ℓ F H) [CharZero S.O] (D_alg : AlgHMFData ℓ F S.P) (hSram : S.Sram = ∅)
    {ζ : S.O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one)))
    (ιK : FractionRing S.O →+* ℂ)
    (hιζ : ιK (algebraMap S.O (FractionRing S.O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one) : ℂ)))
    {Θ_0 : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_0 : IsStickelbergerSharpAtOneSubT F H ∅ ∅ 1 Θ_0) :
    let _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
    let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
    let K := FractionRing S.O
    let Φ := oddJointEvalK S
    let h𝔠1 : S.𝔠 = 1 := oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S hSram
    let hdiv : S.𝔠.1 ∣ 𝔫.1 := dvd_mul_right S.𝔠.1 (prodIdeal S.D.T).1
    let h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ by
      obtain ⟨v, hv⟩ := nonempty_of_noRootsOfUnityCongOne S.D.hT_cond1
      have hd : v.asIdeal ∣ 𝔫.1 := (prime_dvd_prodIdeal_iff.mpr hv).trans (dvd_mul_left _ _)
      rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
      exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
    ∃ W₁ : D_alg.AlgHMF 1 𝔫 (oddChars S → K),
      (∀ 𝔪, (D_alg.qexpAlg 1 𝔫 _ W₁).coeff 𝔪 = Φ (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪)) ∧
      (∀ a, D_alg.diamondAlg 1 𝔫 _ a W₁ =
        D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] _ (Φ (wkChar S.𝔠 S.D.T ∅ .one S.ψ a : S.R))) W₁) ∧
      (∀ g χ, D_alg.constAlg 1 𝔫 S.O ζ hζ _ W₁ g χ =
        let evK : S.R →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
        let ψK : NarrowRayClassGroup S.𝔠 →* Kˣ := (Units.map evK.toMonoidHom).comp S.ψ
        case1C0Term S.P h𝔠1 S.D.T 1 K ψK (charEvalRat χ.1⁻¹ Θ_0 / (2 : K) ^ Module.finrank ℚ F)
            (cuspRepOfGL S.P 𝔫 g) +
          (Φ S.Θ χ / (2 : K) ^ Module.finrank ℚ F) * cuspInftyCharVec S.P hdiv h𝔫 K ψK g) := by
  classical
  intro _ 𝔫 K Φ h𝔠1 hdiv h𝔫
  have hadmK : IsAdmissibleWeight ℓ 1 𝔫 K := isAdmissibleWeight_of_isAdmissibleModulus ℓ 1 S.hadm
    (by rw [h𝔠1, Submonoid.coe_one]; exact one_dvd _) K
  have hpiece (χ : oddChars S) :
      let evK : S.R →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
      let ψK : NarrowRayClassGroup S.𝔠 →* Kˣ := (Units.map evK.toMonoidHom).comp S.ψ
      ∃ x : D_alg.AlgHMF 1 𝔫 K,
        (∀ 𝔪, (D_alg.qexpAlg 1 𝔫 K x).coeff 𝔪 = wkCoeff 1 S.𝔠 S.D.T ∅ ψK .one 𝔪) ∧
        (∀ a, D_alg.diamondAlg 1 𝔫 K a x = D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] K (wkChar S.𝔠 S.D.T ∅ .one ψK a : K)) x) ∧
        (∀ g, D_alg.constAlg 1 𝔫 S.O ζ hζ K x g =
          case1C0Term S.P h𝔠1 S.D.T 1 K ψK (charEvalRat χ.1⁻¹ Θ_0 / (2 : K) ^ Module.finrank ℚ F) (cuspRepOfGL S.P 𝔫 g) +
            (evK S.Θ / (2 : K) ^ Module.finrank ℚ F) * cuspInftyCharVec S.P hdiv h𝔫 K ψK g) := by
    intro evK ψK
    let ιO : S.O →+* ℂ := ιK.comp (algebraMap S.O K); let χC : (H ≃ₐ[F] H) →* ℂˣ := (Units.map ιO.toMonoidHom).comp χ.1
    have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by simp [χC, oddChars_odd S χ.2]
    let ψC : NarrowRayClassGroup S.𝔠 →* ℂˣ := χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm)
    have hψC_eq : (Units.map ιK.toMonoidHom).comp ψK = ψC := psiK_map_eq_artin S ιK χ
    have hψC_odd : IsTotallyOddChar ψC := isTotallyOddChar_of_artin S.hadm hχC_odd
    have hhas : HasEisensteinVariant S.P 1 S.𝔠 ∅ ψC .one := hEis.hasEisenstein F S.P 1 le_rfl S.𝔠 1 ψC 1
      (fun w ↦ by rw [hψC_odd w]; simp [charSign, map_one]) (by omega)
    let f := analyticWk S.P 1 S.𝔠 S.D.T ∅ ψC .one
    have hf_char : f ∈ ModularFormsChar 1 𝔫 ((Units.map ιK.toMonoidHom).comp (wkChar S.𝔠 S.D.T ∅ .one ψK)) := by
      rw [show (Units.map ιK.toMonoidHom).comp (wkChar S.𝔠 S.D.T ∅ .one ψK) = wkChar S.𝔠 S.D.T ∅ .one ψC by
        rw [← hψC_eq]; ext a; rfl]; exact analyticWk_mem_char S.P 1 S.𝔠 S.D.T ∅ ψC .one hhas
    have hθ_val : ιK (evK S.Θ) = smoothedLValueT F H ∅ S.D.T χC := by
      rw [← hSram, ← S.hΘ χC]
      change ιK (oddJointEvalK S (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R S.Θ_sharp) χ) = _
      rw [oddJointEvalK_algebraMap]
      have hsum : S.Θ_sharp = ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (S.Θ_sharp.coeff σ) := by
        ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      conv_lhs => rw [hsum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, χC, ιO, K]
    have hL0_val : ιK (charEvalRat χ.1⁻¹ Θ_0) = rayCharLValue ψC⁻¹ 0 := by
      simpa [ψC, χC, ιO, K] using charEvalRat_inv_complex S ιK χ hΘ_0
    have hconst_formula (𝒜 : CuspRep F) : normConstTerm S.P 1 𝔫 f 𝒜 =
        ιK (case1C0Term S.P h𝔠1 S.D.T 1 K ψK (charEvalRat χ.1⁻¹ Θ_0 / (2 : K) ^ Module.finrank ℚ F) 𝒜) +
          deltaCInfty S.P 𝔫 𝔫 𝒜 * evalSignedChar (rayCharPrimFin ψC)⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ *
            ιK (evK S.Θ / (2 : K) ^ Module.finrank ℚ F) := by
      have hprim_eval : evalSignedChar (rayCharPrimFin ψC)⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ =
          evalSignedChar ψC⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ := by
        have hhecke : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 ψC))
            (rayCharPrimFin ψC) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus S.𝔠) ψC := by
          dsimp only [rayCharPrimFin]
          rw [HeckeCharacter.ofRayClassCharacter_induced,
            ← HeckeCharacter.ofRayClassCharacter_induced (RayClassCharacter.conductor_dvd ψC),
            RayClassCharacter.induced_primitiveCharacter]
        have h𝔟 : finiteConductor0 ψC = S.𝔠 := Subtype.ext (isFinitePrimitive_of_conductor_one h𝔠1 ψC)
        exact (show ∀ {𝔫₁} (_ : 𝔫₁ = S.𝔠) (ψ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ),
            HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) ψ₁ = HeckeCharacter.ofRayClassCharacter (narrowRayModulus S.𝔠) ψC →
            evalSignedChar ψ₁⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ = evalSignedChar ψC⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹ from fun h ψ₁ hh ↦ by
          subst h; exact congrArg (fun η : NarrowRayClassGroup S.𝔠 →* ℂˣ ↦ evalSignedChar η⁻¹ 𝒜.a (cuspB S.P 𝒜)⁻¹)
            (HeckeCharacter.ofRayClassCharacter_injective _ hh)) h𝔟 _ hhecke
      rw [hprim_eval]
      have hct := hEis.constTerm_analyticWk_eq_one F S.P S.𝔠 S.D.T ∅ ψC
        (isFinitePrimitive_of_conductor_one h𝔠1 ψC) hψC_odd (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (fun v _ hd ↦ by
          rw [h𝔠1, prodIdeal, Finset.prod_empty, mul_one, Submonoid.coe_one, Ideal.one_eq_top] at hd
          exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))) 𝒜
      rw [show wkLevel S.𝔠 S.D.T ∅ .psiP = 𝔫 by simp [𝔫, wkLevel, prodIdeal]] at hct
      rw [show f = analyticWk S.P 1 S.𝔠 S.D.T ∅ ψC .psiP from
          analyticWk_one_eq_psiP hEis S.P le_rfl hψC_odd odd_one, hct]
      have hsupp1 (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ (narrowRayModulus (prodIdeal ∅)).support) : False :=
        v.isPrime.ne_top (top_unique (Ideal.le_of_dvd (by
          simpa [prodIdeal, Ideal.one_eq_top] using (Modulus.mem_support_iff _ v).mp hv)))
      have hJ1 : JSet S.P 𝔫 (prodIdeal ∅) 𝒜 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hsupp1 v (Finset.mem_filter.mp hv).1
      have hJ2 : JSetCompl S.P 𝔫 (prodIdeal ∅) 𝒜 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hsupp1 v (Finset.mem_filter.mp hv).1
      rw [case1C0Term_map S.P h𝔠1 S.D.T 1 ιK ψK, hψC_eq, map_div₀, map_pow, map_ofNat, hL0_val,
        case1C0Term_eq_gauss S.P h𝔠1 S.hadm S.D.T 1 hχC_odd, hJ1, hJ2, Finset.prod_empty,
        Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, mul_one,
        show S.𝔠 * prodIdeal S.D.T = 𝔫 from rfl,
        hEis.rayCharLValueST_eq_smoothedLValueT F H S.𝔠 S.hadm ∅ S.D.T χC,
        map_div₀, map_pow, map_ofNat, hθ_val]
      simp only [Nat.cast_one, zpow_one]; rfl
    let q : QExpansion F K := (wkCoeff 1 S.𝔠 S.D.T ∅ ψK .one, fun c ↦
      case1C0Term S.P h𝔠1 S.D.T 1 K ψK (charEvalRat χ.1⁻¹ Θ_0 / (2 : K) ^ Module.finrank ℚ F)
        (stdInftyCuspRep c) + evK S.Θ / (2 : K) ^ Module.finrank ℚ F)
    have hq : qExp S.P 1 f = QExpansion.map ιK q := Prod.ext
      (funext fun 𝔪 ↦ by
        change (qExp S.P 1 f).coeff 𝔪 = ιK (wkCoeff 1 S.𝔠 S.D.T ∅ ψK .one 𝔪)
        rw [qExp_coeff_analyticWk S.P 1 S.𝔠 S.D.T ∅ ψC .one hhas, ← hψC_eq]
        exact (wkCoeff_map ιK 1 S.𝔠 S.D.T ∅ ψK .one 𝔪).symm)
      (funext fun c ↦ by
        change (qExp S.P 1 f).const c = ιK (q.2 c)
        rw [← normConstTerm_stdInftyCuspRep S.P (ModularFormsChar_le 1 𝔫 _ hf_char) c,
          hconst_formula (stdInftyCuspRep c),
          show deltaCInfty S.P 𝔫 𝔫 (stdInftyCuspRep c) = 1 from by
            unfold deltaCInfty; exact ite_eq_left (stdInftyCusp_mem_CInftySet S.P 𝔫 𝔫 c),
          evalSignedChar_stdInftyCuspRep, one_mul, one_mul]
        exact (map_add ιK _ _).symm)
    obtain ⟨x, hxq, hxdia, hxconst⟩ :=
      D_alg.flatBridge_of_complex 1 le_rfl 𝔫 S.O ζ hζ ιK hιζ hadmK (wkChar S.𝔠 S.D.T ∅ .one ψK) f hf_char q hq
    refine ⟨x, fun 𝔪 ↦ by rw [hxq]; rfl, hxdia, fun g ↦ ?_⟩
    apply ιK.injective
    rw [hxconst g, map_add, map_mul, cuspInftyCharVec_map S.P hdiv h𝔫 ιK ψK g, hψC_eq,
      cuspInftyCharVec_complex S.P hdiv h𝔫 ψC hψC_odd g]
    unfold constTermMap
    rw [ite_eq_left (mem_CuspPUnram_of_conductor_one hSram _), normConstTermAdelic, Nat.cast_one]
    dsimp only [f]; rw [hconst_formula (cuspRepOfGL S.P 𝔫 g)]; ring
  choose x hx_c hx_dia hx_const using hpiece; let _ := Fintype.ofFinite (oddChars S)
  obtain ⟨W₁, hW₁_c, _, hW₁_dia, hW₁_const⟩ := algHMF_pi_assemble D_alg hζ x
  refine ⟨W₁, fun 𝔪 ↦ funext fun χ ↦ (hW₁_c χ 𝔪).trans ((hx_c χ 𝔪).trans
      (wkCoeff_map ((Pi.evalRingHom _ χ).comp Φ.toRingHom) 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪).symm),
    fun a ↦ ?_, fun g χ ↦ (hW₁_const χ g).trans (hx_const χ g)⟩
  convert hW₁_dia a (fun χ ↦ wkChar S.𝔠 S.D.T ∅ .one
      ((Units.map ((Pi.evalRingHom _ χ).comp Φ.toRingHom).toMonoidHom).comp S.ψ))
      (fun χ ↦ hx_dia χ a) using 3; congr 1

/-- Weight-`k` (`k ≥ 2` odd) algebraic Eisenstein series `W_k` over `oddChars S → FractionRing S.O`
in Case 1 (`S.Sram = ∅`). -/
theorem oddCase1Wk_alg (hEis : EisensteinConstTermProp)
    (S : OddHMFSetup ℓ F H) [CharZero S.O] (D_alg : AlgHMFData ℓ F S.P) (hSram : S.Sram = ∅)
    {ζ : S.O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one)))
    (ιK : FractionRing S.O →+* ℂ)
    (hιζ : ιK (algebraMap S.O (FractionRing S.O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one) : ℂ)))
    {k : ℕ} (hk2 : 2 ≤ k) (hk_odd : Odd k)
    {Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_k : IsStickelbergerSharpAtOneSubT F H ∅ ∅ k Θ_k) :
    let _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
    let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
    let K := FractionRing S.O
    let Φ := oddJointEvalK S
    let h𝔠1 : S.𝔠 = 1 := oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S hSram
    ∃ Wk : D_alg.AlgHMF k 𝔫 (oddChars S → K),
      (∀ 𝔪, (D_alg.qexpAlg k 𝔫 _ Wk).coeff 𝔪 = Φ (wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one 𝔪)) ∧
      (∀ a, D_alg.diamondAlg k 𝔫 _ a Wk =
        D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] _ (Φ (wkChar S.𝔠 S.D.T ∅ .one S.ψ a : S.R))) Wk) ∧
      (∀ g χ, D_alg.constAlg k 𝔫 S.O ζ hζ _ Wk g χ =
        let evK : S.R →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
        let ψK : NarrowRayClassGroup S.𝔠 →* Kˣ := (Units.map evK.toMonoidHom).comp S.ψ
        case1C0Term S.P h𝔠1 S.D.T k K ψK (charEvalRat χ.1⁻¹ Θ_k / (2 : K) ^ Module.finrank ℚ F)
            (cuspRepOfGL S.P 𝔫 g)) := by
  classical
  intro _ 𝔫 K Φ h𝔠1
  have hadmK : IsAdmissibleWeight ℓ k 𝔫 K := isAdmissibleWeight_of_isAdmissibleModulus ℓ k S.hadm
    (by rw [h𝔠1, Submonoid.coe_one]; exact one_dvd _) K
  have hk_oddZ : Odd (k : ℤ) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m, by push_cast; ring⟩
  have hpiece (χ : oddChars S) :
      let evK : S.R →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
      let ψK : NarrowRayClassGroup S.𝔠 →* Kˣ := (Units.map evK.toMonoidHom).comp S.ψ
      ∃ x : D_alg.AlgHMF k 𝔫 K,
        (∀ 𝔪, (D_alg.qexpAlg k 𝔫 K x).coeff 𝔪 = wkCoeff k S.𝔠 S.D.T ∅ ψK .one 𝔪) ∧
        (∀ a, D_alg.diamondAlg k 𝔫 K a x = D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] K (wkChar S.𝔠 S.D.T ∅ .one ψK a : K)) x) ∧
        (∀ g, D_alg.constAlg k 𝔫 S.O ζ hζ K x g =
          case1C0Term S.P h𝔠1 S.D.T k K ψK (charEvalRat χ.1⁻¹ Θ_k / (2 : K) ^ Module.finrank ℚ F) (cuspRepOfGL S.P 𝔫 g)) := by
    intro evK ψK
    let ιO : S.O →+* ℂ := ιK.comp (algebraMap S.O K); let χC : (H ≃ₐ[F] H) →* ℂˣ := (Units.map ιO.toMonoidHom).comp χ.1
    have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by simp [χC, oddChars_odd S χ.2]
    let ψC : NarrowRayClassGroup S.𝔠 →* ℂˣ := χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm)
    have hψC_eq : (Units.map ιK.toMonoidHom).comp ψK = ψC := psiK_map_eq_artin S ιK χ
    have hψC_odd : IsTotallyOddChar ψC := isTotallyOddChar_of_artin S.hadm hχC_odd
    have hk_mod2 : ((k : ℤ) : ZMod 2) = 1 := by
      obtain ⟨m, hm⟩ := hk_odd; rw [hm]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
    have hhas : HasEisensteinVariant S.P k S.𝔠 ∅ ψC .one := hEis.hasEisenstein F S.P k (by omega) S.𝔠 1 ψC 1
      (fun w ↦ by rw [hψC_odd w, hk_mod2]; simp [charSign, map_one])
      (by rintro ⟨_, h2, _⟩; obtain ⟨m, hm⟩ := hk_odd; omega)
    let f := analyticWk S.P k S.𝔠 S.D.T ∅ ψC .one
    have hf_char : f ∈ ModularFormsChar k 𝔫 ((Units.map ιK.toMonoidHom).comp (wkChar S.𝔠 S.D.T ∅ .one ψK)) := by
      rw [show (Units.map ιK.toMonoidHom).comp (wkChar S.𝔠 S.D.T ∅ .one ψK) = wkChar S.𝔠 S.D.T ∅ .one ψC by
        rw [← hψC_eq]; ext a; rfl]; exact analyticWk_mem_char S.P k S.𝔠 S.D.T ∅ ψC .one hhas
    have hLk_val : ιK (charEvalRat χ.1⁻¹ Θ_k) = rayCharLValue ψC⁻¹ (1 - ((k : ℤ) : ℂ)) := by
      simpa [ψC, χC, ιO, K] using charEvalRat_inv_complex S ιK χ hΘ_k
    have hconst_formula (𝒜 : CuspRep F) : normConstTerm S.P k 𝔫 f 𝒜 =
        ιK (case1C0Term S.P h𝔠1 S.D.T k K ψK (charEvalRat χ.1⁻¹ Θ_k / (2 : K) ^ Module.finrank ℚ F) 𝒜) := by
      have hlev : wkLevel S.𝔠 S.D.T ∅ .psiP = 𝔫 := by simp [𝔫, wkLevel, prodIdeal]
      have hct := hEis.constTerm_analyticWk_gt_one F S.P k (by omega) hk_oddZ S.𝔠 S.D.T ∅ ψC
        (isFinitePrimitive_of_conductor_one h𝔠1 ψC) hψC_odd (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (fun v _ hd ↦ by
          rw [h𝔠1, prodIdeal, Finset.prod_empty, mul_one, Submonoid.coe_one, Ideal.one_eq_top] at hd
          exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))) 𝒜
      rw [hlev] at hct
      rw [show f = analyticWk S.P k S.𝔠 S.D.T ∅ ψC .psiP from
          analyticWk_one_eq_psiP hEis S.P (by omega) hψC_odd hk_oddZ, hct,
        case1C0Term_map S.P h𝔠1 S.D.T k ιK ψK, hψC_eq, map_div₀, map_pow, map_ofNat,
        hLk_val, case1C0Term_eq_gauss S.P h𝔠1 S.hadm S.D.T k hχC_odd, Finset.prod_empty, mul_one]
    let q : QExpansion F K := (wkCoeff k S.𝔠 S.D.T ∅ ψK .one, fun c ↦
      case1C0Term S.P h𝔠1 S.D.T k K ψK (charEvalRat χ.1⁻¹ Θ_k / (2 : K) ^ Module.finrank ℚ F)
        (stdInftyCuspRep c))
    have hq : qExp S.P k f = QExpansion.map ιK q := Prod.ext
      (funext fun 𝔪 ↦ by
        change (qExp S.P k f).coeff 𝔪 = ιK (wkCoeff k S.𝔠 S.D.T ∅ ψK .one 𝔪)
        rw [qExp_coeff_analyticWk S.P k S.𝔠 S.D.T ∅ ψC .one hhas, ← hψC_eq]
        exact (wkCoeff_map ιK k S.𝔠 S.D.T ∅ ψK .one 𝔪).symm)
      (funext fun c ↦ by
        change (qExp S.P k f).const c = ιK (q.2 c)
        rw [← normConstTerm_stdInftyCuspRep S.P (ModularFormsChar_le k 𝔫 _ hf_char) c,
          hconst_formula (stdInftyCuspRep c)])
    obtain ⟨x, hxq, hxdia, hxconst⟩ :=
      D_alg.flatBridge_of_complex k (by omega) 𝔫 S.O ζ hζ ιK hιζ hadmK (wkChar S.𝔠 S.D.T ∅ .one ψK) f hf_char q hq
    refine ⟨x, fun 𝔪 ↦ by rw [hxq]; rfl, hxdia, fun g ↦ ?_⟩
    apply ιK.injective; rw [hxconst g]
    unfold constTermMap
    rw [ite_eq_left (mem_CuspPUnram_of_conductor_one hSram _), normConstTermAdelic]
    dsimp only [f]; exact hconst_formula (cuspRepOfGL S.P 𝔫 g)
  choose x hx_c hx_dia hx_const using hpiece; let _ := Fintype.ofFinite (oddChars S)
  obtain ⟨Wk, hWk_c, _, hWk_dia, hWk_const⟩ := algHMF_pi_assemble D_alg hζ x
  refine ⟨Wk, fun 𝔪 ↦ funext fun χ ↦ (hWk_c χ 𝔪).trans ((hx_c χ 𝔪).trans
      (wkCoeff_map ((Pi.evalRingHom _ χ).comp Φ.toRingHom) k S.𝔠 S.D.T ∅ S.ψ .one 𝔪).symm),
    fun a ↦ ?_, fun g χ ↦ (hWk_const χ g).trans (hx_const χ g)⟩
  convert hWk_dia a (fun χ ↦ wkChar S.𝔠 S.D.T ∅ .one
      ((Units.map ((Pi.evalRingHom _ χ).comp Φ.toRingHom).toMonoidHom).comp S.ψ))
      (fun χ ↦ hx_dia χ a) using 3; congr 1

end OddCase1W

end Lib.HilbertModularForms.Silliman
