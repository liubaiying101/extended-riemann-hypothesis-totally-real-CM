module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.CongruenceCore
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.OddCase2W1Helper
import Lib.BrumerStark.GroupRingForms.OddRingProps
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.BrumerStark.Ribet.RingBridge
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.ConductorConverse
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.Data.Nat.Log
import TauCeti.NumberTheory.Padics.PadicIntegers
import Lib.BrumerStark.ClassNumber.PadicDVR

/-!
# Pure-Algebra Characteristic-0 Proof of `EisCuspCongruenceCase2Prop` (`DK Thm 8.18`)

Proves `eisCuspCongruenceCase2_of_routeCpp_seams` from `EisensteinConstTermProp`,
`IntegralLatticeFullProp`, `RouteCppHasseLiftProp`, `RouteCppConstTermLiftProp`, and
`OrdinaryCuspidalityProp`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section OddCase2Pure

private theorem oddCase2_W1_spec
    (hEis : EisensteinConstTermProp)
    {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H)
    (hS_supp : (narrowRayModulus S.𝔠).support = S.Sram)
    (h𝔠_p : ∀ v ∈ (narrowRayModulus S.𝔠).support, (ℓ : 𝓞 F) ∈ v.asIdeal)
    (h𝔠_ne1 : S.𝔠 ≠ 1)
    (hT_p : ∀ v ∈ S.D.T, (ℓ : 𝓞 F) ∉ v.asIdeal)
    (hpPart_𝔫 : pPartIdeal ℓ (wkLevel S.𝔠 S.D.T ∅ .one) = S.𝔠)
    (hdiv : S.𝔠.1 ∣ (wkLevel S.𝔠 S.D.T ∅ .one).1)
    (h𝔫 : wkLevel S.𝔠 S.D.T ∅ .one ≠ 1)
    {x' : S.R} (hx'_mul : 2 ^ Module.finrank ℚ F * x' = S.Θ) (φ : S.R →+* ℂ) :
    let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
    let ψₙ := wkChar S.𝔠 S.D.T ∅ .one S.ψ
    let qW₁ : QExpansion F S.R := (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one, fun _ ↦ x')
    let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
    let fW1 := analyticWk S.P 1 S.𝔠 S.D.T ∅ ψφ .one
    fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) ∧
    qExp S.P 1 fW1 = QExpansion.map φ qW₁ ∧
    ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      constTermMap S.P ℓ 1 𝔫 fW1 g =
        φ (x' * cuspInftyCharVec S.P hdiv h𝔫 S.R S.ψ g) := by
  classical
  let R := S.R
  let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
  let ψₙ : NarrowRayClassGroup 𝔫 →* Rˣ := wkChar S.𝔠 S.D.T ∅ .one S.ψ
  let qW₁ : QExpansion F R := (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one, fun _ ↦ x')
  intro 𝔫₀ ψₙ₀ qW₁₀ ψφ
  let G := H ≃ₐ[F] H
  let χC : G →* ℂˣ :=
    (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) R)).toMonoidHom).comp
      (MonoidAlgebra.of ℤ G).toHomUnits
  have hψφ_eq : ψφ = χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by
    ext a; rfl
  have hcG' : cmConjAut F H ∈ S.G' := Ribet.cmConjAut_mem_G' S.D.hℓ_odd S.hG'_index
  have hcm_R : algebraMap (MonoidAlgebra ℤ G) R (MonoidAlgebra.of ℤ G (cmConjAut F H)) = -1 := by
    let σ0 : G := cmConjAut F H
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
  have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by
    change φ (algebraMap (MonoidAlgebra ℤ G) R (MonoidAlgebra.of ℤ G (cmConjAut F H))) = -1
    rw [hcm_R, φ.map_neg, φ.map_one]
  have hψφ_odd : IsTotallyOddChar ψφ := by
    rw [hψφ_eq]; exact isTotallyOddChar_of_artin S.hadm hχC_odd
  have hhas : HasEisensteinVariant S.P 1 S.𝔠 ∅ ψφ .one :=
    hEis.hasEisenstein F S.P 1 le_rfl S.𝔠 1 ψφ 1
      (fun w ↦ by rw [hψφ_odd w]; simp [charSign, map_one]) (by omega)
  let fW1 := analyticWk S.P 1 S.𝔠 S.D.T ∅ ψφ .one
  have hfW1_char : fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) :=
    mem_modularFormsChar_unitsMap_wkChar φ S.ψ
      (analyticWk_mem_char S.P 1 S.𝔠 S.D.T ∅ ψφ .one hhas)
  have hθ_val : φ S.Θ = smoothedLValueT F H S.Sram S.D.T χC := by
    rw [← S.hΘ χC]
    have hsum : S.Θ_sharp = ∑ σ : G, (S.Θ_sharp.coeff σ) • MonoidAlgebra.of ℤ G σ := by
      ext τ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply]
    have hterm : ∀ σ : G,
        φ (algebraMap (MonoidAlgebra ℤ G) R ((S.Θ_sharp.coeff σ) • MonoidAlgebra.of ℤ G σ)) =
          (S.Θ_sharp.coeff σ : ℂ) * (χC σ : ℂ) := fun σ ↦ by
      rw [Algebra.smul_def, (algebraMap (MonoidAlgebra ℤ G) R).map_mul, φ.map_mul]
      have h1 : (algebraMap (MonoidAlgebra ℤ G) R) ((algebraMap ℤ (MonoidAlgebra ℤ G)) (S.Θ_sharp.coeff σ)) =
          ((S.Θ_sharp.coeff σ : ℤ) : R) := map_intCast (algebraMap (MonoidAlgebra ℤ G) R) _
      rw [h1, map_intCast]; rfl
    let fR : MonoidAlgebra ℤ G →+* ℂ := φ.comp (algebraMap (MonoidAlgebra ℤ G) R)
    change fR S.Θ_sharp = _
    rw [congrArg fR hsum, map_sum fR]
    exact Finset.sum_congr rfl fun σ _ ↦ hterm σ
  have hx'_val : φ x' = φ S.Θ / (2 : ℂ) ^ Module.finrank ℚ F := by
    have hx_c := congrArg φ hx'_mul
    rw [map_mul, map_pow, map_ofNat] at hx_c
    exact eq_div_of_mul_eq (pow_ne_zero _ (by norm_num)) (by rw [mul_comm]; exact hx_c)
  have hq_eq : qExp S.P 1 fW1 = QExpansion.map φ qW₁ := by
    refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
    · change (qExp S.P 1 fW1).coeff 𝔪 = φ (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪)
      rw [qExp_coeff_analyticWk S.P 1 S.𝔠 S.D.T ∅ ψφ .one hhas]
      exact (wkCoeff_map φ 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪).symm
    · change (qExp S.P 1 fW1).const c = φ x'
      rw [← normConstTerm_stdInftyCuspRep S.P (ModularFormsChar_le 1 𝔫 _ hfW1_char) c,
        analyticWk_constTerm_pUnram_general hEis S.P ℓ ψφ hψφ_odd h𝔠_p h𝔠_ne1 hT_p _
          (stdInftyCusp_mem_CuspPUnram S.P ℓ 𝔫 c),
        show deltaCInfty S.P 𝔫 𝔫 (stdInftyCuspRep c) = 1 from by
          unfold deltaCInfty; exact ite_eq_left (stdInftyCusp_mem_CInftySet S.P 𝔫 𝔫 c),
        evalSignedChar_stdInftyCuspRep, one_mul, one_mul, hS_supp, hψφ_eq,
        hEis.rayCharLValueST_eq_smoothedLValueT F H S.𝔠 S.hadm S.Sram S.D.T χC,
        ← hθ_val, ← hx'_val]
  refine ⟨hfW1_char, hq_eq, fun g ↦ ?_⟩
  rw [map_mul, hx'_val, cuspInftyCharVec_map S.P hdiv h𝔫 φ S.ψ g]
  unfold constTermMap
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram ℓ 𝔫
  · rw [ite_eq_left hg, normConstTermAdelic,
      analyticWk_constTerm_pUnram_general hEis S.P ℓ ψφ hψφ_odd h𝔠_p h𝔠_ne1 hT_p _
        (by rwa [cuspRepOfGL_toCusp]),
      hS_supp, hψφ_eq, hEis.rayCharLValueST_eq_smoothedLValueT F H S.𝔠 S.hadm S.Sram S.D.T χC,
      ← hθ_val, ← hψφ_eq, cuspInftyCharVec_complex S.P hdiv h𝔫 ψφ hψφ_odd g]
    ring
  · rw [ite_eq_right hg]
    have hnot : (cuspRepOfGL S.P 𝔫 g).toCusp S.P 𝔫 ∉ CInftySet 𝔫 𝔫 := fun hC ↦ hg <| by
      rw [← cuspRepOfGL_toCusp S.P 𝔫 g]; intro v
      refine (hC v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
      rw [min_self, hpPart_𝔫]
      have hm := Modulus.exponent_mono (𝔪 := narrowRayModulus S.𝔠) (𝔫 := narrowRayModulus 𝔫)
        (Modulus.dvd_iff.mpr ⟨hdiv, Finset.Subset.refl _⟩) v
      omega
    rw [cuspInftyCharVec_complex S.P hdiv h𝔫 ψφ hψφ_odd g]
    change 0 = _ * (deltaCInfty S.P 𝔫 𝔫 (cuspRepOfGL S.P 𝔫 g) * _)
    rw [show deltaCInfty S.P 𝔫 𝔫 (cuspRepOfGL S.P 𝔫 g) = 0 from by
      unfold deltaCInfty; exact ite_eq_right hnot]
    ring

/-- **Route C++ Contract `#7(b2)` (`DK Thm 8.18`)** restricted to an extension-closed
base-field class `C`. -/
theorem eisCuspCongruenceCase2_of_routeCpp_seamsFor (C : BaseFieldClass)
    (hEis : EisensteinConstTermProp)
    (hLat : IntegralLatticeFullFor C)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftFor C)
    (hOrd : OrdinaryCuspidalityProp) :
    Lib.BrumerStark.EisCuspCongruenceCase2For C := by
  classical
  intro ℓ _ F H _ _ _ _ _ _ _ _ hC S hSram
  by_cases hsub : Subsingleton S.R
  · refine ⟨1, 0, one_pos, fun k _ _ ↦ ⟨0, Submodule.zero_mem _, fun 𝔪 ↦ ?_⟩⟩
    rw [Subsingleton.elim ((0 : QExpansion F S.R).coeff 𝔪 - _) 0]; exact Ideal.zero_mem _
  have : Nontrivial S.R := not_subsingleton_iff_nontrivial.mp hsub
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have hℓ : ℓ.Prime := Fact.out
  have h𝔠_iff := oddHMFSetup_dvd_conductor_iff S
  have h𝔠_ne1 := oddHMFSetup_conductor_ne_one_of_Sram_nonempty S hSram
  have hS_supp : (narrowRayModulus S.𝔠).support = S.Sram := by
    ext v; rw [Modulus.mem_support_iff]; exact h𝔠_iff v
  have h𝔠_p : ∀ v ∈ (narrowRayModulus S.𝔠).support, (ℓ : 𝓞 F) ∈ v.asIdeal := fun v hv ↦ by
    by_contra hnot; exact (S.hSram v).mp (hS_supp ▸ hv) (S.D.hram v hnot)
  have hT_p : ∀ v ∈ S.D.T, (ℓ : 𝓞 F) ∉ v.asIdeal := S.D.hT_ℓ
  set 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
  have hpPart_𝔫 : pPartIdeal ℓ 𝔫 = S.𝔠 := (pPartIdeal_wkLevel_eq ℓ h𝔠_p hT_p).2
  have hdiv : S.𝔠.1 ∣ 𝔫.1 := dvd_mul_right S.𝔠.1 (prodIdeal S.D.T).1
  have h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ h𝔠_ne1 <| ideal0_eq_one_of_forall_not_dvd fun v hv ↦ by
    have hd := hv.trans hdiv
    rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
    exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
  let R := S.R
  have h2_unit : IsUnit ((2 : R) ^ Module.finrank ℚ F) := by
    have h2ndvd : ¬ ℓ ∣ 2 := fun h2 ↦ S.D.hℓ_odd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)
    have hu : IsUnit (2 : ℤ_[ℓ]) := by simpa using PadicInt.isUnit_natCast_iff.mpr h2ndvd
    simpa only [map_ofNat] using (hu.map (algebraMap ℤ_[ℓ] R)).pow (Module.finrank ℚ F)
  let x' : R := (h2_unit.unit⁻¹ : Rˣ) * S.Θ
  have hx'_mul : (2 : R) ^ Module.finrank ℚ F * x' = S.Θ := by
    dsimp only [x']; rw [← mul_assoc, h2_unit.mul_val_inv, one_mul]
  have hx'_nzd : x' ∈ R⁰ :=
    mul_mem (Units.isUnit _).mem_nonZeroDivisors (oddR_theta_mem_nonZeroDivisors_noOmega S)
  have hspan_x' : Ideal.span {x'} = Ideal.span {S.Θ} :=
    le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨_, hx'_mul.symm.trans (mul_comm _ _)⟩))
  have : Module.Finite ℤ_[ℓ] R := moduleFinite_oddR_padicInt S
  have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := ℓ) R
  have : IsReduced R := isReduced_oddR S
  have : Module.IsTorsionFree ℤ_[ℓ] R :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun c r hcr ↦ by
      rcases eq_or_ne c 0 with rfl | hc0
      · exact Or.inl rfl
      · right; refine (isTorsionFree_oddR_O S).isSMulRegular
          (IsRegular.of_ne_zero fun h0 ↦ hc0 (Ribet.algebraMap_padicInt_injective_of_dvr
            (h0.trans (map_zero _).symm))) ?_
        dsimp only; rw [smul_zero, algebraMap_smul]; exact hcr
  obtain ⟨m, hm⟩ := exists_pow_p_mem_span_nzd (p := ℓ) hx'_nzd
  have hm_span : (ℓ : R) ^ m ∈ Ideal.span {x'} := by simpa using hm
  obtain ⟨M₀, N_V, hM₀, -, hN_V⟩ := hHasse ℓ S.P m
  let ψ₀ : NarrowRayClassGroup (pPartIdeal ℓ 𝔫) →* Rˣ := castRayClassHom hpPart_𝔫 S.ψ
  obtain ⟨K₀, hK₀⟩ := hConst ℓ hC S.P 𝔫 (primeToPSquarefree_wkLevel ℓ S.D.T h𝔠_p) R ψ₀
  let N : ℕ := max N_V (Nat.log ℓ K₀ + 2)
  refine ⟨M₀, N, hM₀, fun k hk1 hdvd ↦ ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
  have hk'_pos : 0 < k' := by omega
  have hdvd' : M₀ * (ℓ - 1) * ℓ ^ N ∣ k' := by simpa using hdvd
  have hdvd_base : (ℓ - 1) * ℓ ^ N ∣ k' :=
    dvd_trans (by rw [mul_assoc]; exact dvd_mul_left _ _) hdvd'
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; have := S.D.hℓ_odd; omega
  have hk'_geK₀ : K₀ ≤ 1 + k' := by
    have hlog : K₀ < ℓ ^ (Nat.log ℓ K₀ + 1) := Nat.lt_pow_succ_log_self hℓ.one_lt K₀
    have hpow : ℓ ^ (Nat.log ℓ K₀ + 1) ≤ ℓ ^ N :=
      Nat.pow_le_pow_right hℓ.pos (le_trans (by omega) (le_max_right _ _))
    have hle : ℓ ^ N ≤ k' := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < ℓ - 1))
      (Nat.le_of_dvd hk'_pos hdvd_base)
    omega
  have hk'_even : Even k' := by
    have h2 : 2 ∣ ℓ - 1 := by
      obtain ⟨r, hr⟩ := hℓ.odd_of_ne_two S.D.hℓ_odd; exact ⟨r, by omega⟩
    exact even_iff_two_dvd.mpr (dvd_trans (dvd_mul_of_dvd_left h2 _) hdvd_base)
  have hk_par : (1 + k') % 2 = 1 := by
    rcases hk'_even with ⟨r, hr⟩; omega
  obtain ⟨V, cV, hV_forms, hV_c, hV_0, hcV_Cpk, -, hcV_const⟩ :=
    hN_V k' hk'_pos (dvd_trans (Nat.mul_dvd_mul_left (M₀ * (ℓ - 1)) (Nat.pow_dvd_pow ℓ (le_max_left _ _))) hdvd')
  have hS_𝔠 : ∀ 𝔭 ∈ pPrimesOfLevel ℓ 𝔫, 𝔭.asIdeal ∣ S.𝔠.1 := fun 𝔭 h𝔭 ↦
    (h𝔠_iff 𝔭).mpr (by
      have hdv := pPrimesOfLevel_dvd ℓ 𝔫 𝔭 h𝔭
      rw [show 𝔫.1 = S.𝔠.1 * (prodIdeal S.D.T).1 from rfl] at hdv
      rcases 𝔭.isPrime.mul_le.mp (Ideal.le_of_dvd hdv) with h | h
      · exact (h𝔠_iff 𝔭).mp (Ideal.dvd_iff_le.mpr h)
      · exact absurd (Finset.mem_filter.mp h𝔭).2
          (hT_p 𝔭 (prime_dvd_prodIdeal_iff.mp (Ideal.dvd_iff_le.mpr h))))
  have hS_T : ∀ 𝔭 ∈ pPrimesOfLevel ℓ 𝔫, 𝔭 ∉ S.D.T := fun 𝔭 h𝔭 hT ↦
    hT_p 𝔭 hT (Finset.mem_filter.mp h𝔭).2
  have hadmR : IsAdmissibleWeight ℓ (1 + k') 𝔫 R :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ (1 + k') S.hadm (by rw [hpPart_𝔫]) R
  obtain ⟨Fk, hFk_cusp, hFk_cong⟩ := cuspCongruence_of_W1_pure hOrd ℓ S.P S.𝔠 S.D.T
    hpPart_𝔫 hdiv h𝔫 hS_𝔠 hS_T R (complex_separates_oddR S) S.ψ hx'_nzd hm_span k' hk'_pos hk_par
    (hLat F hC S.P (1 + (k' : ℤ)) (by omega) 𝔫).1
    hadmR K₀ hk'_geK₀ hK₀ V cV hV_forms hV_c hV_0 hcV_Cpk hcV_const
    (fun φ ↦ ⟨_, oddCase2_W1_spec hEis S hS_supp h𝔠_p h𝔠_ne1 hT_p hpPart_𝔫 hdiv h𝔫 hx'_mul φ⟩)
  refine ⟨Fk, hFk_cusp, ?_⟩
  rwa [← hspan_x']

/-- **Route C++ Contract `#7(b2)` (`DK Thm 8.18`):** pure-algebra char-0 proof of
`EisCuspCongruenceCase2Prop` with zero `AlgHMFData`, zero `qexpAlg_descent`, zero
`flatBridge_to`, zero `diamondIntegralCuspStable`, and zero `ω`. -/
theorem eisCuspCongruenceCase2_of_routeCpp_seams
    (hEis : EisensteinConstTermProp)
    (hLat : IntegralLatticeFullProp)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftProp)
    (hOrd : OrdinaryCuspidalityProp) :
    Lib.BrumerStark.EisCuspCongruenceCase2Prop :=
  eisCuspCongruenceCase2For_all_iff.mp <|
    eisCuspCongruenceCase2_of_routeCpp_seamsFor .all hEis
      (integralLatticeFullFor_all_iff.mpr hLat) hHasse
      (routeCppConstTermLiftFor_all_iff.mpr hConst) hOrd

end OddCase2Pure

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
