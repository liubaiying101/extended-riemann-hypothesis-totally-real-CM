module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.BrumerStark.GroupRingForms.DyadicRingProps
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.ConductorConverse
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.DyadicDegenerate
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.CongruenceCore
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.RingTheory.Coalgebra.IsFrobenius

/-!
# Pure-Algebra Characteristic-0 Proof of `DyadicEisCuspCongruenceProp` (`BS2 Thm 5.2`)

Proves `dyadicEisCuspCongruence_of_routeCpp_seams` over `O₀ = ℤ_[2]` from
`EisensteinConstTermProp`, `IntegralLatticeFullProp`, `RouteCppHasseLiftProp`,
`RouteCppConstTermLiftProp`, `DyadicPowerTwoProp`, and `OrdinaryCuspidalityProp`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section DyadicCongruencePure

private theorem dyadic_W1_spec
    (hEis : EisensteinConstTermProp)
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰)
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (hS_supp : (narrowRayModulus 𝔠).support = D.S)
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal)
    (h𝔠_ne1 : 𝔠 ≠ 1)
    (hT_p : ∀ v ∈ D.T, (2 : 𝓞 F) ∉ v.asIdeal)
    (hpPart_𝔫 : pPartIdeal 2 (wkLevel 𝔠 D.T ∅ .one) = 𝔠)
    (hdiv : 𝔠.1 ∣ (wkLevel 𝔠 D.T ∅ .one).1)
    (h𝔫 : wkLevel 𝔠 D.T ∅ .one ≠ 1)
    {x : dyadicHiRingOver F H ℤ_[2] D.τ}
    (hx_mul : (2 : dyadicHiRingOver F H ℤ_[2] D.τ) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H ℤ_[2] D.τ) Θ_sharp)
    (φ : dyadicHiRingOver F H ℤ_[2] D.τ →+* ℂ) :
    let R₁ := dyadicHiRingOver F H ℤ_[2] D.τ
    let ψR : NarrowRayClassGroup 𝔠 →* R₁ˣ := canonicalHMFChar hadm R₁
    let 𝔫 := wkLevel 𝔠 D.T ∅ .one
    let ψₙ := wkChar 𝔠 D.T ∅ .one ψR
    let qW₁ : QExpansion F R₁ := (wkCoeff 1 𝔠 D.T ∅ ψR .one, fun _ ↦ x)
    let ψφ : NarrowRayClassGroup 𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp ψR
    let fW1 := analyticWk P 1 𝔠 D.T ∅ ψφ .one
    fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) ∧
    qExp P 1 fW1 = QExpansion.map φ qW₁ ∧
    ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      constTermMap P 2 1 𝔫 fW1 g =
        φ (x * cuspInftyCharVec P hdiv h𝔫 R₁ ψR g) := by
  classical
  let R₁ := dyadicHiRingOver F H ℤ_[2] D.τ
  let ψR : NarrowRayClassGroup 𝔠 →* R₁ˣ := canonicalHMFChar hadm R₁
  let 𝔫 := wkLevel 𝔠 D.T ∅ .one
  let ψₙ : NarrowRayClassGroup 𝔫 →* R₁ˣ := wkChar 𝔠 D.T ∅ .one ψR
  let qW₁ : QExpansion F R₁ := (wkCoeff 1 𝔠 D.T ∅ ψR .one, fun _ ↦ x)
  intro R₁₀ ψR₀ 𝔫₀ ψₙ₀ qW₁₀ ψφ
  let G := H ≃ₐ[F] H
  let χC : G →* ℂˣ :=
    (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) R₁)).toMonoidHom).comp
      (MonoidAlgebra.of ℤ G).toHomUnits
  have hψφ_eq : ψφ = χC.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm) := by
    ext a; rfl
  have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by
    have h0m : algebraMap (MonoidAlgebra ℤ G) (minusGroupRing ℤ_[2] G (cmConjAut F H))
        (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := by
      change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom G (Int.castRingHom ℤ_[2]) _) = 0
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      simp only [map_add, MonoidAlgebra.mapRingHom_single, map_one]
      exact Ideal.subset_span rfl
    have h0 : algebraMap (MonoidAlgebra ℤ G) R₁
        (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := by
      change Ideal.Quotient.mk _ (algebraMap (MonoidAlgebra ℤ G)
        (minusGroupRing ℤ_[2] G (cmConjAut F H)) _) = 0
      rw [h0m, map_zero]
    have h1 := congrArg φ h0
    rw [map_add, φ.map_add, φ.map_zero] at h1
    have h1one : φ (algebraMap (MonoidAlgebra ℤ G) R₁ (MonoidAlgebra.single (1 : G) (1 : ℤ))) = 1 := by
      rw [show MonoidAlgebra.single (1 : G) (1 : ℤ) = (1 : MonoidAlgebra ℤ G) from
        MonoidAlgebra.one_def.symm, map_one, map_one]
    rw [h1one] at h1
    change (φ (algebraMap (MonoidAlgebra ℤ G) R₁ (MonoidAlgebra.single (cmConjAut F H) 1)) : ℂ) = -1
    linear_combination h1
  have hψφ_odd : IsTotallyOddChar ψφ := by
    rw [hψφ_eq]; exact isTotallyOddChar_of_artin hadm hχC_odd
  have hhas : HasEisensteinVariant P 1 𝔠 ∅ ψφ .one :=
    hEis.hasEisenstein F P 1 le_rfl 𝔠 1 ψφ 1
      (fun w ↦ by rw [hψφ_odd w]; simp [charSign, map_one]) (by omega)
  let fW1 := analyticWk P 1 𝔠 D.T ∅ ψφ .one
  have hfW1_char : fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) :=
    mem_modularFormsChar_unitsMap_wkChar φ ψR
      (analyticWk_mem_char P 1 𝔠 D.T ∅ ψφ .one hhas)
  have hθ_val : φ (algebraMap (MonoidAlgebra ℤ G) R₁ Θ_sharp) =
      smoothedLValueT F H D.S D.T χC := by
    rw [← hΘ χC]
    have hsum : Θ_sharp = ∑ σ : G, (Θ_sharp.coeff σ) • MonoidAlgebra.of ℤ G σ := by
      ext τ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply]
    have hterm : ∀ σ : G,
        φ (algebraMap (MonoidAlgebra ℤ G) R₁ ((Θ_sharp.coeff σ) • MonoidAlgebra.of ℤ G σ)) =
          (Θ_sharp.coeff σ : ℂ) * (χC σ : ℂ) := fun σ ↦ by
      rw [Algebra.smul_def, (algebraMap (MonoidAlgebra ℤ G) R₁).map_mul, φ.map_mul]
      have h1 : (algebraMap (MonoidAlgebra ℤ G) R₁) ((algebraMap ℤ (MonoidAlgebra ℤ G)) (Θ_sharp.coeff σ)) =
          ((Θ_sharp.coeff σ : ℤ) : R₁) := map_intCast (algebraMap (MonoidAlgebra ℤ G) R₁) _
      rw [h1, map_intCast]; rfl
    let fR : MonoidAlgebra ℤ G →+* ℂ := φ.comp (algebraMap (MonoidAlgebra ℤ G) R₁)
    change fR Θ_sharp = _
    rw [congrArg fR hsum, map_sum fR]
    exact Finset.sum_congr rfl fun σ _ ↦ hterm σ
  have hx_val : φ x = φ (algebraMap (MonoidAlgebra ℤ G) R₁ Θ_sharp) / (2 : ℂ) ^ Module.finrank ℚ F := by
    have hx_c := congrArg φ hx_mul
    rw [map_mul, map_pow, map_ofNat] at hx_c
    exact eq_div_of_mul_eq (pow_ne_zero _ (by norm_num)) (by rw [mul_comm]; exact hx_c)
  have hq_eq : qExp P 1 fW1 = QExpansion.map φ qW₁ := by
    refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
    · change (qExp P 1 fW1).coeff 𝔪 = φ (wkCoeff 1 𝔠 D.T ∅ ψR .one 𝔪)
      rw [qExp_coeff_analyticWk P 1 𝔠 D.T ∅ ψφ .one hhas]
      exact (wkCoeff_map φ 1 𝔠 D.T ∅ ψR .one 𝔪).symm
    · change (qExp P 1 fW1).const c = φ x
      rw [← normConstTerm_stdInftyCuspRep P (ModularFormsChar_le 1 𝔫 _ hfW1_char) c,
        analyticWk_constTerm_pUnram_general hEis P 2 ψφ hψφ_odd h𝔠_p h𝔠_ne1 hT_p _
          (stdInftyCusp_mem_CuspPUnram P 2 𝔫 c),
        show deltaCInfty P 𝔫 𝔫 (stdInftyCuspRep c) = 1 from by
          unfold deltaCInfty; exact ite_eq_left (stdInftyCusp_mem_CInftySet P 𝔫 𝔫 c),
        evalSignedChar_stdInftyCuspRep, one_mul, one_mul, hS_supp, hψφ_eq,
        hEis.rayCharLValueST_eq_smoothedLValueT F H 𝔠 hadm D.S D.T χC,
        ← hθ_val, ← hx_val]
  refine ⟨hfW1_char, hq_eq, fun g ↦ ?_⟩
  rw [map_mul, hx_val, cuspInftyCharVec_map P hdiv h𝔫 φ ψR g]
  unfold constTermMap
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram 2 𝔫
  · rw [ite_eq_left hg, normConstTermAdelic,
      analyticWk_constTerm_pUnram_general hEis P 2 ψφ hψφ_odd h𝔠_p h𝔠_ne1 hT_p _
        (by rwa [cuspRepOfGL_toCusp]),
      hS_supp, hψφ_eq, hEis.rayCharLValueST_eq_smoothedLValueT F H 𝔠 hadm D.S D.T χC,
      ← hθ_val, ← hψφ_eq, cuspInftyCharVec_complex P hdiv h𝔫 ψφ hψφ_odd g]
    ring
  · rw [ite_eq_right hg]
    have hnot : (cuspRepOfGL P 𝔫 g).toCusp P 𝔫 ∉ CInftySet 𝔫 𝔫 := fun hC ↦ hg <| by
      rw [← cuspRepOfGL_toCusp P 𝔫 g]; intro v
      refine (hC v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
      rw [min_self, hpPart_𝔫]
      have hm := Modulus.exponent_mono (𝔪 := narrowRayModulus 𝔠) (𝔫 := narrowRayModulus 𝔫)
        (Modulus.dvd_iff.mpr ⟨hdiv, Finset.Subset.refl _⟩) v
      omega
    rw [cuspInftyCharVec_complex P hdiv h𝔫 ψφ hψφ_odd g]
    change 0 = _ * (deltaCInfty P 𝔫 𝔫 (cuspRepOfGL P 𝔫 g) * _)
    rw [show deltaCInfty P 𝔫 𝔫 (cuspRepOfGL P 𝔫 g) = 0 from by
      unfold deltaCInfty; exact ite_eq_right hnot]
    ring

/-- **Route C++ Contract `#7(b₂)` (`BS2 Theorem 5.2`)** restricted to an extension-closed
base-field class `C`. -/
theorem dyadicEisCuspCongruence_of_routeCpp_seamsFor (C : BaseFieldClass)
    (hEis : EisensteinConstTermProp)
    (hLat : IntegralLatticeFullFor C)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftFor C)
    (hOrd : OrdinaryCuspidalityProp)
    (hPow : Lib.BrumerStark.DyadicPowerTwoProp) :
    Lib.BrumerStark.DyadicEisCuspCongruenceFor C := by
  classical
  intro F H _ _ _ _ _ _ _ _ hC D Θ_sharp hΘ P 𝔠 hadm h𝔠
  by_cases hτ : D.τ = 1
  · exact dyadicEisCuspCongruence_of_tau_eq_one D hτ Θ_sharp P 𝔠 hadm
  have h𝔠_iff := (dyadicData_dvd_conductor_iff_of_tau_ne_one D hτ hadm h𝔠).1
  have h𝔠_ne1 := (dyadicData_dvd_conductor_iff_of_tau_ne_one D hτ hadm h𝔠).2
  have hS_supp : (narrowRayModulus 𝔠).support = D.S := by
    ext v; rw [Modulus.mem_support_iff]; exact h𝔠_iff v
  have h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal := fun v hv ↦
    D.hS_two v (hS_supp ▸ hv)
  have hT_p : ∀ v ∈ D.T, (2 : 𝓞 F) ∉ v.asIdeal := fun v hv h2 ↦
    Finset.disjoint_left.mp D.hST (D.hS_all v h2) hv
  set 𝔫 := wkLevel 𝔠 D.T ∅ .one
  have hpPart_𝔫 : pPartIdeal 2 𝔫 = 𝔠 := (pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).2
  have hdiv : 𝔠.1 ∣ 𝔫.1 := dvd_mul_right 𝔠.1 (prodIdeal D.T).1
  have h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ h𝔠_ne1 <| ideal0_eq_one_of_forall_not_dvd fun v hv ↦ by
    have hd := hv.trans hdiv
    rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
    exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, Module.Finite.self ℤ_[2],
    fun x hx ↦ ?_⟩
  let R₁ := dyadicHiRingOver F H ℤ_[2] D.τ
  have : IsReduced R₁ := isReduced_dyadicHiRingOver D ℤ_[2]
  have : Module.Finite ℤ_[2] R₁ := moduleFinite_dyadicHiRingOver_padicInt ℤ_[2] D.τ
  have : IsNoetherianRing R₁ := isNoetherianRing_of_finite_padicInt (p := 2) R₁
  have : Module.IsTorsionFree ℤ_[2] R₁ := isTorsionFree_dyadicHiRingOver_O D ℤ_[2]
  obtain ⟨x₀, hx₀_mul, hx₀_nzd⟩ := hPow F H D Θ_sharp hΘ
  have hbc_eq : dyadicHiRingBaseChange (F := F) (H := H) ℤ_[2] D.τ x₀ = x := by
    rw [← sub_eq_zero]
    refine complex_separates_dyadicHiRingOver D ℤ_[2] _ fun φ ↦ ?_
    apply mul_left_cancel₀ (pow_ne_zero (Module.finrank ℚ F) (by norm_num : (2 : ℂ) ≠ 0))
    rw [mul_zero, φ.map_sub, mul_sub]
    have hbc_c := congrArg (fun r ↦ φ (dyadicHiRingBaseChange (F := F) (H := H) ℤ_[2] D.τ r)) hx₀_mul
    rw [map_mul, map_pow, map_ofNat, dyadicHiRingBaseChange_algebraMap] at hbc_c
    have hx_c := congrArg φ hx
    rw [map_mul, map_pow, map_ofNat] at hx_c
    have h1 := hbc_c.trans hx_c.symm
    rw [map_mul, map_pow, map_ofNat] at h1
    exact sub_eq_zero.mpr h1
  have hx_nzd : x ∈ R₁⁰ := by
    rw [← hbc_eq]
    by_cases hu : IsUnit x₀
    · exact (hu.map (dyadicHiRingBaseChange (F := F) (H := H) ℤ_[2] D.τ).toRingHom).mem_nonZeroDivisors
    · exact (dyadicHiRingBaseChange_nzd_and_not_isUnit D ℤ_[2] hx₀_nzd hu).1
  obtain ⟨m, hm⟩ := exists_pow_p_mem_span_nzd (p := 2) hx_nzd
  have hm_span : (2 : R₁) ^ m ∈ Ideal.span {x} := by simpa using hm
  have h2m : algebraMap ℤ_[2] R₁ ((2 : ℤ_[2]) ^ m) ∈ Ideal.span {x} := by
    rw [map_pow, map_ofNat]; exact hm_span
  obtain ⟨M₀, N_V, hM₀, -, hN_V⟩ := hHasse 2 P m
  let ψR := canonicalHMFChar hadm R₁
  let ψ₀ : NarrowRayClassGroup (pPartIdeal 2 𝔫) →* R₁ˣ := castRayClassHom hpPart_𝔫 ψR
  obtain ⟨K₀, hK₀⟩ := hConst 2 hC P 𝔫 (primeToPSquarefree_wkLevel 2 D.T h𝔠_p) R₁ ψ₀
  let N : ℕ := max (max N_V (m + 1)) (Nat.log 2 K₀ + 2)
  let k' : ℕ := M₀ * 2 ^ N
  let k : ℕ := 1 + k'
  have hk'_pos : 0 < k' := Nat.mul_pos hM₀ (Nat.pow_pos (by decide))
  have hk_odd : Odd k := ⟨M₀ * 2 ^ (N - 1), by
    change 1 + M₀ * 2 ^ N = 2 * (M₀ * 2 ^ (N - 1)) + 1
    have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [h2N]; ring⟩
  have hk_ge3 : 3 ≤ k := by
    have hN_ge2 : 2 ≤ N := le_trans (by omega) (le_max_right _ _)
    have h2N_ge4 : 4 ≤ 2 ^ N := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hN_ge2)
    have hk'_ge4 : 4 ≤ k' := le_trans h2N_ge4 (Nat.le_mul_of_pos_left _ hM₀)
    omega
  have hk_geK₀ : K₀ ≤ k := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K₀
    have hpow : 2 ^ (Nat.log 2 K₀ + 1) ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by decide) (le_trans (by omega) (le_max_right _ _))
    have hle : 2 ^ N ≤ k' := Nat.le_mul_of_pos_left _ hM₀
    omega
  have hk_par : (1 + k') % 2 = 1 := by
    rcases hk_odd with ⟨r, hr⟩; change k % 2 = 1; omega
  have hunit (u : ℤ_[2]ˣ) : algebraMap ℤ_[2] R₁ ((u : ℤ_[2]) ^ (k - 1) - 1) ∈ Ideal.span {x} :=
    algebraMap_padicInt_two_unit_pow_sub_one_mem_span h2m
      (by
        rw [show k - 1 = k' by omega]
        exact (pow_dvd_pow 2 (le_trans (le_max_right N_V (m + 1)) (le_max_left _ _))).trans
          (dvd_mul_left _ _)) u
  obtain ⟨V, cV, hV_forms, hV_c, hV_0, hcV_Cpk, -, hcV_const⟩ :=
    hN_V k' hk'_pos (by
      show M₀ * (2 - 1) * 2 ^ N_V ∣ M₀ * 2 ^ N
      rw [show 2 - 1 = 1 by decide, mul_one]
      exact mul_dvd_mul_left M₀ (pow_dvd_pow 2 (le_trans (le_max_left N_V (m + 1)) (le_max_left _ _))))
  have hS_𝔠 : ∀ 𝔭 ∈ pPrimesOfLevel 2 𝔫, 𝔭.asIdeal ∣ 𝔠.1 := fun 𝔭 h𝔭 ↦
    (h𝔠_iff 𝔭).mpr (D.hS_all 𝔭 (Finset.mem_filter.mp h𝔭).2)
  have hS_T : ∀ 𝔭 ∈ pPrimesOfLevel 2 𝔫, 𝔭 ∉ D.T := fun 𝔭 h𝔭 hT ↦
    hT_p 𝔭 hT (Finset.mem_filter.mp h𝔭).2
  have hadmR₁ : IsAdmissibleWeight 2 (1 + k') 𝔫 R₁ :=
    isAdmissibleWeight_of_isAdmissibleModulus 2 (1 + k') hadm (by rw [hpPart_𝔫]) R₁
  obtain ⟨Fk, hFk_cusp, hFk_cong⟩ := cuspCongruence_of_W1_pure hOrd 2 P 𝔠 D.T
    hpPart_𝔫 hdiv h𝔫 hS_𝔠 hS_T R₁ (complex_separates_dyadicHiRingOver D ℤ_[2]) ψR hx_nzd
    hm_span k' hk'_pos hk_par (hLat F hC P (1 + (k' : ℤ)) (by omega) 𝔫).1 hadmR₁ K₀ hk_geK₀ hK₀
    V cV hV_forms hV_c hV_0 hcV_Cpk hcV_const
    (fun φ ↦ ⟨_, dyadic_W1_spec hEis D Θ_sharp hΘ P 𝔠 hadm hS_supp h𝔠_p h𝔠_ne1 hT_p hpPart_𝔫 hdiv h𝔫 hx φ⟩)
  exact ⟨k, hk_odd, hk_ge3, hunit, Fk, hFk_cusp, hFk_cong⟩

/-- **Route C++ Contract `#7(b₂)` (`BS2 Theorem 5.2`):** pure-algebra char-0 proof of
`DyadicEisCuspCongruenceProp` with `O₀ = ℤ_[2]`, zero `AlgHMFData`, zero `qexpAlg_descent`,
zero `flatBridge_to`, and zero `diamondIntegralCuspStable`. -/
theorem dyadicEisCuspCongruence_of_routeCpp_seams
    (hEis : EisensteinConstTermProp)
    (hLat : IntegralLatticeFullProp)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftProp)
    (hOrd : OrdinaryCuspidalityProp)
    (hPow : Lib.BrumerStark.DyadicPowerTwoProp) :
    Lib.BrumerStark.DyadicEisCuspCongruenceProp :=
  dyadicEisCuspCongruenceFor_all_iff.mp <|
    dyadicEisCuspCongruence_of_routeCpp_seamsFor .all hEis
      (integralLatticeFullFor_all_iff.mpr hLat) hHasse
      (routeCppConstTermLiftFor_all_iff.mpr hConst) hOrd hPow

end DyadicCongruencePure

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
