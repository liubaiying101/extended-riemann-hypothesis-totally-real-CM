module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
public import Lib.HilbertModularForms.Silliman.ConductorConverse
public import Lib.HilbertModularForms.Silliman.CuspInftyVec
public import Lib.HilbertModularForms.Silliman.OddAlgHelper
public import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.DeligneRibet.PadicLFunction.GaloisRayBridge

/-!
# Weight-`1` Algebraic Eisenstein Series for Odd-`ℓ` Case 2 (`DK Thm 8.18`)

Constructs `oddCase2W1_alg : D_alg.AlgHMF 1 𝔫 (oddChars S → FractionRing S.O)` via
`D_alg.flatBridge_of_complex` + `algHMF_pi_assemble`, matching `wkCoeff`, `S.Θ / 2^g`,
`diamondAlg`, and `constAlg = (S.Θ / 2^g) • cuspInftyCharVec`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber Lib.DeligneRibet.PadicLFunction
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section OddCase2W1

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

theorem oddJointEvalK_algebraMap (S : OddHMFSetup ℓ F H) (z : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (χ : oddChars S) :
    oddJointEvalK S (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R z) χ =
      algebraMap S.O (FractionRing S.O)
        (χ.1.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O) z)) := by
  simp only [oddJointEvalK, AlgHom.pi_apply, AlgHom.comp_apply, oddRToCharGroupRing_algebraMap,
    Set.charGroupRing.evalAlgHom_apply, Set.charGroupRing.coe_proj_apply, Algebra.ofId_apply]

/-- Weight-`1` algebraic Eisenstein series `W₁` over `oddChars S → FractionRing S.O` in Case 2
(`S.Sram.Nonempty`). -/
theorem oddCase2W1_alg (hEis : EisensteinConstTermProp)
    (S : OddHMFSetup ℓ F H) (D_alg : AlgHMFData ℓ F S.P) (hSram : S.Sram.Nonempty)
    {ζ : S.O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one)))
    (ιK : FractionRing S.O →+* ℂ)
    (hιζ : ιK (algebraMap S.O (FractionRing S.O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one) : ℂ))) :
    let _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
    let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
    let K := FractionRing S.O
    let Φ := oddJointEvalK S
    let hdiv : S.𝔠.1 ∣ 𝔫.1 := dvd_mul_right S.𝔠.1 (prodIdeal S.D.T).1
    let h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ oddHMFSetup_conductor_ne_one_of_Sram_nonempty S hSram <|
      ideal0_eq_one_of_forall_not_dvd fun v hv ↦ by
        have hd := hv.trans hdiv
        rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
        exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
    ∃ W₁ : D_alg.AlgHMF 1 𝔫 (oddChars S → K),
      (∀ 𝔪, (D_alg.qexpAlg 1 𝔫 _ W₁).coeff 𝔪 = Φ (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪)) ∧
      (∀ c χ, (D_alg.qexpAlg 1 𝔫 _ W₁).const c χ =
        Φ S.Θ χ / (2 : K) ^ Module.finrank ℚ F) ∧
      (∀ a, D_alg.diamondAlg 1 𝔫 _ a W₁ =
        D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] _ (Φ (wkChar S.𝔠 S.D.T ∅ .one S.ψ a : S.R))) W₁) ∧
      (∀ g χ, D_alg.constAlg 1 𝔫 S.O ζ hζ _ W₁ g χ =
        (Φ S.Θ χ / (2 : K) ^ Module.finrank ℚ F) *
          cuspInftyCharVec S.P hdiv h𝔫 K
            ((Units.map ((Pi.evalRingHom _ χ).comp Φ.toRingHom).toMonoidHom).comp S.ψ) g) := by
  classical
  intro _ 𝔫 K Φ hdiv h𝔫
  have h𝔠_iff := oddHMFSetup_dvd_conductor_iff S
  have h𝔠_ne1 := oddHMFSetup_conductor_ne_one_of_Sram_nonempty S hSram
  have hS_supp : (narrowRayModulus S.𝔠).support = S.Sram := by
    ext v; rw [Modulus.mem_support_iff]; exact h𝔠_iff v
  have h𝔠_p : ∀ v ∈ (narrowRayModulus S.𝔠).support, (ℓ : 𝓞 F) ∈ v.asIdeal := fun v hv ↦ by
    by_contra hnot; exact (S.hSram v).mp (hS_supp ▸ hv) (S.D.hram v hnot)
  have hT_p : ∀ v ∈ S.D.T, (ℓ : 𝓞 F) ∉ v.asIdeal := S.D.hT_ℓ
  have hadmK : IsAdmissibleWeight ℓ 1 𝔫 K :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ 1 S.hadm
      (by rw [(pPartIdeal_wkLevel_eq ℓ h𝔠_p hT_p).2]) K
  have hpiece (χ : oddChars S) :
      let evK : S.R →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
      let ψK : NarrowRayClassGroup S.𝔠 →* Kˣ := (Units.map evK.toMonoidHom).comp S.ψ
      ∃ x : D_alg.AlgHMF 1 𝔫 K,
        (∀ 𝔪, (D_alg.qexpAlg 1 𝔫 K x).coeff 𝔪 = wkCoeff 1 S.𝔠 S.D.T ∅ ψK .one 𝔪) ∧
        (∀ c, (D_alg.qexpAlg 1 𝔫 K x).const c = evK S.Θ / (2 : K) ^ Module.finrank ℚ F) ∧
        (∀ a, D_alg.diamondAlg 1 𝔫 K a x =
          D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] K (wkChar S.𝔠 S.D.T ∅ .one ψK a : K)) x) ∧
        (∀ g, D_alg.constAlg 1 𝔫 S.O ζ hζ K x g =
          (evK S.Θ / (2 : K) ^ Module.finrank ℚ F) * cuspInftyCharVec S.P hdiv h𝔫 K ψK g) := by
    intro evK ψK
    let ιO : S.O →+* ℂ := ιK.comp (algebraMap S.O K)
    let χC : (H ≃ₐ[F] H) →* ℂˣ := (Units.map ιO.toMonoidHom).comp χ.1
    have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by
      simp [χC, oddChars_odd S χ.2]
    let ψC : NarrowRayClassGroup S.𝔠 →* ℂˣ := χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm)
    have hψC_eq : (Units.map ιK.toMonoidHom).comp ψK = ψC := MonoidHom.ext fun a ↦ Units.ext <| by
      change ιK (oddJointEvalK S (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R
        (MonoidAlgebra.single (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm a) (1 : ℤ))) χ) = _
      rw [oddJointEvalK_algebraMap, MonoidAlgebra.mapRingHom_single, map_one]
      simp [MonoidHom.charEval, ψC, χC, ιO, K]
    have hψC_odd : IsTotallyOddChar ψC := isTotallyOddChar_of_artin S.hadm hχC_odd
    have hhas : HasEisensteinVariant S.P 1 S.𝔠 ∅ ψC .one :=
      hEis.hasEisenstein F S.P 1 le_rfl S.𝔠 1 ψC 1
        (fun w ↦ by rw [hψC_odd w]; simp [charSign, map_one]) (by omega)
    let f := analyticWk S.P 1 S.𝔠 S.D.T ∅ ψC .one
    have hf_char : f ∈ ModularFormsChar 1 𝔫 ((Units.map ιK.toMonoidHom).comp (wkChar S.𝔠 S.D.T ∅ .one ψK)) := by
      have h1 := analyticWk_mem_char S.P 1 S.𝔠 S.D.T ∅ ψC .one hhas
      have hwk_eq : (Units.map ιK.toMonoidHom).comp (wkChar S.𝔠 S.D.T ∅ .one ψK) = wkChar S.𝔠 S.D.T ∅ .one ψC := by
        rw [← hψC_eq]; ext a; rfl
      rwa [hwk_eq]
    have hθ_val : ιK (evK S.Θ) = smoothedLValueT F H S.Sram S.D.T χC := by
      rw [← S.hΘ χC]
      change ιK (oddJointEvalK S (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R S.Θ_sharp) χ) = _
      rw [oddJointEvalK_algebraMap]
      have hsum : S.Θ_sharp = ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (S.Θ_sharp.coeff σ) := by
        ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      conv_lhs => rw [hsum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, χC, ιO, K]
    have hq_const (c : NarrowClassGroup F) : (qExp S.P 1 f).const c =
        ιK (evK S.Θ / (2 : K) ^ Module.finrank ℚ F) := by
      rw [← normConstTerm_stdInftyCuspRep S.P (ModularFormsChar_le 1 𝔫 _ hf_char) c,
        analyticWk_constTerm_pUnram_general hEis S.P ℓ ψC hψC_odd h𝔠_p h𝔠_ne1 hT_p _
          (stdInftyCusp_mem_CuspPUnram S.P ℓ 𝔫 c),
        show deltaCInfty S.P 𝔫 𝔫 (stdInftyCuspRep c) = 1 from by
          unfold deltaCInfty; exact ite_eq_left (stdInftyCusp_mem_CInftySet S.P 𝔫 𝔫 c),
        evalSignedChar_stdInftyCuspRep, one_mul, one_mul, hS_supp,
        hEis.rayCharLValueST_eq_smoothedLValueT F H S.𝔠 S.hadm S.Sram S.D.T χC,
        map_div₀, hθ_val, map_pow, map_ofNat]
    let q : QExpansion F K :=
      (wkCoeff 1 S.𝔠 S.D.T ∅ ψK .one, fun _ ↦ evK S.Θ / (2 : K) ^ Module.finrank ℚ F)
    have hq : qExp S.P 1 f = QExpansion.map ιK q := by
      refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ hq_const c)
      change (qExp S.P 1 f).coeff 𝔪 = ιK (wkCoeff 1 S.𝔠 S.D.T ∅ ψK .one 𝔪)
      rw [qExp_coeff_analyticWk S.P 1 S.𝔠 S.D.T ∅ ψC .one hhas, ← hψC_eq]
      exact (wkCoeff_map ιK 1 S.𝔠 S.D.T ∅ ψK .one 𝔪).symm
    obtain ⟨x, hxq, hxdia, hxconst⟩ :=
      D_alg.flatBridge_of_complex 1 le_rfl 𝔫 S.O ζ hζ ιK hιζ hadmK (wkChar S.𝔠 S.D.T ∅ .one ψK) f hf_char q hq
    refine ⟨x, fun 𝔪 ↦ by rw [hxq]; rfl, fun c ↦ by rw [hxq]; rfl, hxdia, fun g ↦ ?_⟩
    apply ιK.injective; rw [hxconst g, map_mul, map_div₀, map_pow, map_ofNat, hθ_val,
      cuspInftyCharVec_map S.P hdiv h𝔫 ιK ψK g, hψC_eq]
    unfold constTermMap
    by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram ℓ 𝔫
    · rw [ite_eq_left hg, normConstTermAdelic, Nat.cast_one]
      dsimp only [f]
      rw [analyticWk_constTerm_pUnram_general hEis S.P ℓ ψC hψC_odd h𝔠_p h𝔠_ne1 hT_p _
          (by rwa [cuspRepOfGL_toCusp]),
        hS_supp, hEis.rayCharLValueST_eq_smoothedLValueT F H S.𝔠 S.hadm S.Sram S.D.T χC,
        cuspInftyCharVec_complex S.P hdiv h𝔫 ψC hψC_odd g]; ring
    · rw [ite_eq_right hg, cuspInftyCharVec_complex S.P hdiv h𝔫 ψC hψC_odd g]
      have hnot : (cuspRepOfGL S.P 𝔫 g).toCusp S.P 𝔫 ∉ CInftySet 𝔫 𝔫 := fun hC ↦ hg <| by
        rw [← cuspRepOfGL_toCusp S.P 𝔫 g]; intro v
        refine (hC v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
        rw [min_self, (pPartIdeal_wkLevel_eq ℓ h𝔠_p hT_p).2]
        have hm := Modulus.exponent_mono (𝔪 := narrowRayModulus S.𝔠) (𝔫 := narrowRayModulus 𝔫)
          (Modulus.dvd_iff.mpr ⟨hdiv, Finset.Subset.refl _⟩) v
        omega
      simp [deltaCInfty, hnot]
  choose x hx_c hx_0 hx_dia hx_const using hpiece
  let _ := Fintype.ofFinite (oddChars S)
  obtain ⟨W₁, hW₁_c, hW₁_0, hW₁_dia, hW₁_const⟩ := algHMF_pi_assemble D_alg hζ x
  refine ⟨W₁, fun 𝔪 ↦ funext fun χ ↦ ?_, fun c χ ↦ ?_, fun a ↦ ?_, fun g χ ↦ ?_⟩
  · exact (hW₁_c χ 𝔪).trans ((hx_c χ 𝔪).trans
      (wkCoeff_map ((Pi.evalRingHom _ χ).comp Φ.toRingHom) 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪).symm)
  · exact (hW₁_0 χ c).trans (hx_0 χ c)
  · convert hW₁_dia a (fun χ ↦ wkChar S.𝔠 S.D.T ∅ .one
      ((Units.map ((Pi.evalRingHom _ χ).comp Φ.toRingHom).toMonoidHom).comp S.ψ))
      (fun χ ↦ hx_dia χ a) using 3
    congr 1
  · exact (hW₁_const χ g).trans (hx_const χ g)

end OddCase2W1

end Lib.HilbertModularForms.Silliman
