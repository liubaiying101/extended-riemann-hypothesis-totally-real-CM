module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.ConductorConverse
public import Lib.HilbertModularForms.Silliman.CuspInftyVec
public import Lib.HilbertModularForms.Silliman.DyadicHiAlgHelper
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Lib.HilbertModularForms.Silliman.W1PUnramHelper

/-!
# Weight-`1` Algebraic Eisenstein Series over Dyadic High-Ring Characters

Constructs `dyadicW1_alg : D_alg.AlgHMF 1 𝔫 (dyadicHiChars D O' → FractionRing O')` via
`D_alg.flatBridge_of_complex` + `algHMF_pi_assemble`, matching `wkCoeff`, `Θ^# / 2^g`,
`diamondAlg`, and `constAlg = (Θ^# / 2^g) • cuspInftyCharVec`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section DyadicW1Alg

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

theorem dyadicW1_alg (hEis : EisensteinConstTermProp) (P : PolarizationData F)
    (D_alg : AlgHMFData 2 F P) (D : DyadicData F H) (hτ : D.τ ≠ 1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (𝔠 : (Ideal (𝓞 F))⁰) (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 → v ∈ D.S)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[2] O']
    [Module.Finite ℤ_[2] O']
    {ζ : O'} (hζ : IsPrimitiveRoot ζ (cuspRootOrder 2 (wkLevel 𝔠 D.T ∅ .one)))
    (ιK : FractionRing O' →+* ℂ)
    (hιζ : ιK (algebraMap O' (FractionRing O') ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder 2 (wkLevel 𝔠 D.T ∅ .one) : ℂ))) :
    let 𝔫 := wkLevel 𝔠 D.T ∅ .one
    let R₁ := dyadicHiRingOver F H O' D.τ
    let K := FractionRing O'
    let ψR := canonicalHMFChar hadm R₁
    let Φ := dyadicHiJointEvalK D O'
    let hdiv : 𝔠.1 ∣ 𝔫.1 := dvd_mul_right 𝔠.1 (prodIdeal D.T).1
    let h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ (dyadicData_dvd_conductor_iff_of_tau_ne_one D hτ hadm h𝔠).2 <|
      ideal0_eq_one_of_forall_not_dvd fun v hv ↦ by
        have hd := hv.trans hdiv
        rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
        exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
    ∃ W₁ : D_alg.AlgHMF 1 𝔫 (dyadicHiChars D O' → K),
      (∀ 𝔪, (D_alg.qexpAlg 1 𝔫 _ W₁).coeff 𝔪 = Φ (wkCoeff 1 𝔠 D.T ∅ ψR .one 𝔪)) ∧
      (∀ c χ, (D_alg.qexpAlg 1 𝔫 _ W₁).const c χ =
        Φ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) χ / (2 : K) ^ Module.finrank ℚ F) ∧
      (∀ a, D_alg.diamondAlg 1 𝔫 _ a W₁ =
        D_alg.mapAlg (Algebra.lmul ℤ_[2] _ (Φ (wkChar 𝔠 D.T ∅ .one ψR a : R₁))) W₁) ∧
      (∀ g χ, D_alg.constAlg 1 𝔫 O' ζ hζ _ W₁ g χ =
        (Φ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) χ / (2 : K) ^ Module.finrank ℚ F) *
          cuspInftyCharVec P hdiv h𝔫 K ((Units.map ((Pi.evalRingHom _ χ).comp Φ.toRingHom).toMonoidHom).comp ψR) g) := by
  classical
  intro 𝔫 R₁ K ψR Φ hdiv h𝔫
  have h𝔠_iff := (dyadicData_dvd_conductor_iff_of_tau_ne_one D hτ hadm h𝔠).1
  have h𝔠_ne1 := (dyadicData_dvd_conductor_iff_of_tau_ne_one D hτ hadm h𝔠).2
  have hS_supp : (narrowRayModulus 𝔠).support = D.S := by
    ext v; rw [Modulus.mem_support_iff]; exact h𝔠_iff v
  have h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal := fun v hv ↦
    D.hS_two v (hS_supp ▸ hv)
  have hT_p : ∀ v ∈ D.T, (2 : 𝓞 F) ∉ v.asIdeal := fun v hv h2 ↦
    Finset.disjoint_left.mp D.hST (D.hS_all v h2) hv
  have hadmK : IsAdmissibleWeight 2 1 𝔫 K :=
    isAdmissibleWeight_of_isAdmissibleModulus 2 1 hadm (by rw [(pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).2]) K
  have hpiece (χ : dyadicHiChars D O') :
      let evK : R₁ →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
      let ψK : NarrowRayClassGroup 𝔠 →* Kˣ := (Units.map evK.toMonoidHom).comp ψR
      ∃ x : D_alg.AlgHMF 1 𝔫 K,
        (∀ 𝔪, (D_alg.qexpAlg 1 𝔫 K x).coeff 𝔪 = wkCoeff 1 𝔠 D.T ∅ ψK .one 𝔪) ∧
        (∀ c, (D_alg.qexpAlg 1 𝔫 K x).const c =
          evK (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) / (2 : K) ^ Module.finrank ℚ F) ∧
        (∀ a, D_alg.diamondAlg 1 𝔫 K a x =
          D_alg.mapAlg (Algebra.lmul ℤ_[2] K (wkChar 𝔠 D.T ∅ .one ψK a : K)) x) ∧
        (∀ g, D_alg.constAlg 1 𝔫 O' ζ hζ K x g =
          (evK (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) / (2 : K) ^ Module.finrank ℚ F) *
            cuspInftyCharVec P hdiv h𝔫 K ψK g) := by
    intro evK ψK
    let ιO : O' →+* ℂ := ιK.comp (algebraMap O' K)
    let χC : (H ≃ₐ[F] H) →* ℂˣ := (Units.map ιO.toMonoidHom).comp χ.1
    have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by simp [χC, χ.2.1]
    let ψC : NarrowRayClassGroup 𝔠 →* ℂˣ := χC.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)
    have hψC_eq : (Units.map ιK.toMonoidHom).comp ψK = ψC := MonoidHom.ext fun a ↦ Units.ext <| by
      change ιK (algebraMap O' K (dyadicHiEval D O' χ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁
        (MonoidAlgebra.single (rayClassArtinMap (narrowRayModulus 𝔠) hadm a) 1)))) = _
      rw [dyadicHiEval_single, Int.cast_one, one_mul]; rfl
    have hψC_odd : IsTotallyOddChar ψC := isTotallyOddChar_of_artin hadm hχC_odd
    have hhas : HasEisensteinVariant P 1 𝔠 ∅ ψC .one :=
      hEis.hasEisenstein F P 1 le_rfl 𝔠 1 ψC 1 (fun w ↦ by rw [hψC_odd w]; simp [charSign, map_one]) (by omega)
    let f := analyticWk P 1 𝔠 D.T ∅ ψC .one
    have hf_char : f ∈ ModularFormsChar 1 𝔫 ((Units.map ιK.toMonoidHom).comp (wkChar 𝔠 D.T ∅ .one ψK)) := by
      have h1 := analyticWk_mem_char P 1 𝔠 D.T ∅ ψC .one hhas
      have hwk_eq : (Units.map ιK.toMonoidHom).comp (wkChar 𝔠 D.T ∅ .one ψK) = wkChar 𝔠 D.T ∅ .one ψC := by
        rw [← hψC_eq]; ext a; rfl
      rwa [hwk_eq]
    have hθ_val : ιK (evK (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp)) =
        smoothedLValueT F H D.S D.T χC := by
      rw [← hΘ χC]; change ιO (dyadicHiEval D O' χ (algebraMap _ R₁ Θ_sharp)) = _
      rw [dyadicHiEval_algebraMap, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by simp [χC]
    have hq_const (c : NarrowClassGroup F) : (qExp P 1 f).const c =
        ιK (evK (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) / (2 : K) ^ Module.finrank ℚ F) := by
      rw [← normConstTerm_stdInftyCuspRep P (ModularFormsChar_le 1 𝔫 _ hf_char) c,
        analyticWk_constTerm_pUnram_general hEis P 2 ψC hψC_odd h𝔠_p h𝔠_ne1 hT_p _
          (stdInftyCusp_mem_CuspPUnram P 2 𝔫 c),
        show deltaCInfty P 𝔫 𝔫 (stdInftyCuspRep c) = 1 from by
          unfold deltaCInfty; exact ite_eq_left (stdInftyCusp_mem_CInftySet P 𝔫 𝔫 c),
        evalSignedChar_stdInftyCuspRep, one_mul, one_mul, hS_supp,
        hEis.rayCharLValueST_eq_smoothedLValueT F H 𝔠 hadm D.S D.T χC, map_div₀, hθ_val, map_pow, map_ofNat]
    let q : QExpansion F K :=
      (wkCoeff 1 𝔠 D.T ∅ ψK .one, fun _ ↦ evK (algebraMap _ R₁ Θ_sharp) / (2 : K) ^ Module.finrank ℚ F)
    have hq : qExp P 1 f = QExpansion.map ιK q := by
      refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ hq_const c)
      change (qExp P 1 f).coeff 𝔪 = ιK (wkCoeff 1 𝔠 D.T ∅ ψK .one 𝔪)
      rw [qExp_coeff_analyticWk P 1 𝔠 D.T ∅ ψC .one hhas, ← hψC_eq]
      exact (wkCoeff_map ιK 1 𝔠 D.T ∅ ψK .one 𝔪).symm
    obtain ⟨x, hxq, hxdia, hxconst⟩ :=
      D_alg.flatBridge_of_complex 1 le_rfl 𝔫 O' ζ hζ ιK hιζ hadmK (wkChar 𝔠 D.T ∅ .one ψK) f hf_char q hq
    refine ⟨x, fun 𝔪 ↦ by rw [hxq]; rfl, fun c ↦ by rw [hxq]; rfl, hxdia, fun g ↦ ?_⟩
    apply ιK.injective; rw [hxconst g, map_mul, map_div₀, map_pow, map_ofNat, hθ_val,
      cuspInftyCharVec_map P hdiv h𝔫 ιK ψK g, hψC_eq]
    unfold constTermMap
    by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram 2 𝔫
    · rw [ite_eq_left hg, normConstTermAdelic, Nat.cast_one]
      dsimp only [f]
      rw [analyticWk_constTerm_pUnram_general hEis P 2 ψC hψC_odd h𝔠_p h𝔠_ne1 hT_p _
          (by rwa [cuspRepOfGL_toCusp]),
        hS_supp, hEis.rayCharLValueST_eq_smoothedLValueT F H 𝔠 hadm D.S D.T χC,
        cuspInftyCharVec_complex P hdiv h𝔫 ψC hψC_odd g]; ring
    · rw [ite_eq_right hg, cuspInftyCharVec_complex P hdiv h𝔫 ψC hψC_odd g]
      have hnot : (cuspRepOfGL P 𝔫 g).toCusp P 𝔫 ∉ CInftySet 𝔫 𝔫 := fun hC ↦ hg <| by
        rw [← cuspRepOfGL_toCusp P 𝔫 g]; intro v
        refine (hC v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
        rw [min_self, (pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).2]
        have hm := Modulus.exponent_mono (𝔪 := narrowRayModulus 𝔠) (𝔫 := narrowRayModulus 𝔫)
          (Modulus.dvd_iff.mpr ⟨hdiv, Finset.Subset.refl _⟩) v
        omega
      simp [deltaCInfty, hnot]
  choose x hx_c hx_0 hx_dia hx_const using hpiece
  let _ := Fintype.ofFinite (dyadicHiChars D O')
  obtain ⟨W₁, hW₁_c, hW₁_0, hW₁_dia, hW₁_const⟩ := algHMF_pi_assemble D_alg hζ x
  refine ⟨W₁, fun 𝔪 ↦ funext fun χ ↦ ?_, fun c χ ↦ ?_, fun a ↦ ?_, fun g χ ↦ ?_⟩
  · exact (hW₁_c χ 𝔪).trans ((hx_c χ 𝔪).trans
      (wkCoeff_map ((Pi.evalRingHom _ χ).comp Φ.toRingHom) 1 𝔠 D.T ∅ ψR .one 𝔪).symm)
  · exact (hW₁_0 χ c).trans (hx_0 χ c)
  · convert hW₁_dia a (fun χ ↦ wkChar 𝔠 D.T ∅ .one ((Units.map ((Pi.evalRingHom _ χ).comp Φ.toRingHom).toMonoidHom).comp ψR))
      (fun χ ↦ hx_dia χ a) using 3
    congr 1
  · exact (hW₁_const χ g).trans (hx_const χ g)

end DyadicW1Alg

end Lib.HilbertModularForms.Silliman
