module

public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.CongruenceCore
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1Complex
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SylowAndCPk
public import Lib.HilbertModularForms.Silliman.OddCase1WHelper
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.AnalyticConstTerm
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.CongruenceBase
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.MemFormsOverChar
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1Helpers
import Lib.HilbertModularForms.Silliman.OddCase1RatioHelper

/-!
# Opaque-`R` Engine for Case 1 (`Sram = ∅`)

Factors the cuspidality, Hasse-lift multiplication, and constant-term descent steps of
`EisCuspCongruenceCase1Prop` over an opaque finite flat reduced `ℤ_[p]`-algebra `R`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

section OddCase1Engine

private theorem case1_F_q_cusp
    (hOrd : OrdinaryCuspidalityProp) (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hPempty : pPrimesOfLevel p 𝔫 = ∅)
    (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψₙ : NarrowRayClassGroup 𝔫 →* Rˣ) {k : ℕ} (hk : 2 ≤ k) (F_q : QExpansion F R)
    (hF_forms : F_q ∈ formsOverChar P k 𝔫 R ψₙ)
    (hF_van : ∀ (φ : R →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) →
      qExp P k f = QExpansion.map φ F_q →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 →
        normConstTerm P k 𝔫 f 𝒜 = 0) :
    F_q ∈ cuspFormsOverChar P k 𝔫 R ψₙ := by
  classical
  let I : Ideal R := Ideal.span {(p : R)}
  have : IsAdicComplete I R := isAdicComplete_span_prime_of_finite (p := p) R
  have : Finite (R ⧸ I) := finite_quot_span_prime_of_finite (p := p) R
  have hF_cusp := hOrd.cuspidal_of_ordProjFormsOverChar p F P k (by omega) 𝔫 R I
    (Ideal.subset_span rfl) hsep ψₙ ⟨F_q, hF_forms⟩ hF_van
  have hord_eq : (ordProjForms P I (by omega : 1 ≤ (k : ℤ)) 𝔫 ψₙ (pPrimesOfLevel p 𝔫)
      (pPrimesOfLevel_dvd p 𝔫) ⟨F_q, hF_forms⟩).1 = F_q :=
    (show ∀ (T' : Finset (HeightOneSpectrum (𝓞 F))) (hT' : ∀ 𝔭 ∈ T', 𝔭.asIdeal ∣ 𝔫.1),
        T' = ∅ → (ordProjForms P I (by omega : 1 ≤ (k : ℤ)) 𝔫 ψₙ T' hT'
          ⟨F_q, hF_forms⟩).1 = F_q from by
      rintro T' hT' rfl; exact ordProjForms_empty_eq_self P I (by omega) 𝔫 ψₙ _) _ _ hPempty
  rwa [hord_eq] at hF_cusp

/-- Opaque-`R` Steps C–F engine for Case 1 (`Sram = ∅`), avoiding kernel `whnf` unfolding `S.R`. -/
theorem case1_cuspForm_of_spec
    (hOrd : OrdinaryCuspidalityProp)
    (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h𝔠1 : 𝔠 = 1) (hpPart_𝔫 : pPartIdeal p (wkLevel 𝔠 T ∅ .one) = 𝔠)
    (hdiv : 𝔠.1 ∣ (wkLevel 𝔠 T ∅ .one).1) (h𝔫 : wkLevel 𝔠 T ∅ .one ≠ 1)
    (hPempty : pPrimesOfLevel p (wkLevel 𝔠 T ∅ .one) = ∅)
    (hUnram : ∀ C : AdelicCusp F (wkLevel 𝔠 T ∅ .one), C ∈ CuspPUnram p (wkLevel 𝔠 T ∅ .one))
    (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψR : NarrowRayClassGroup 𝔠 →* Rˣ)
    (x' θR u₀ h2_inv : R) (r₀ m_Θ : ℕ) (t_Θ : R)
    (ht_Θ : θR * t_Θ = (p : R) ^ m_Θ)
    (hxθ_ne0 : ∀ φ : R →+* ℂ, φ (x' * θR) ≠ 0)
    (k' : ℕ) (hk'_pos : 0 < k') (hk_par : (1 + k') % 2 = 1)
    (hFull : IntegralLatticeFull P (1 + (k' : ℤ)) (wkLevel 𝔠 T ∅ .one))
    (hadmR : IsAdmissibleWeight p (1 + k') (wkLevel 𝔠 T ∅ .one) R)
    (K₀ : ℕ) (hK₀_le : K₀ ≤ 1 + k')
    (hK₀ : ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 → IsAdmissibleWeight p k (wkLevel 𝔠 T ∅ .one) R →
      let ψ := (castRayClassHom hpPart_𝔫 ψR).comp (TauCeti.GlobalNumberFields.classMap
        (narrowRayModulus_pPartIdeal_dvd p (wkLevel 𝔠 T ∅ .one)))
      ∀ v ∈ C_pkChar p k (wkLevel 𝔠 T ∅ .one) R ψ,
        ∃ G_k ∈ formsOverChar P k (wkLevel 𝔠 T ∅ .one) R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k (wkLevel 𝔠 T ∅ .one) ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k (wkLevel 𝔠 T ∅ .one) f = φ ∘ v)
    (V : QExpansion F ℤ_[p]) (cV : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p])
    (hV_forms : V ∈ formsOverChar P k' 1 ℤ_[p] 1)
    (hV_c : ∀ 𝔪, (p : ℤ_[p]) ^ (m_Θ + r₀) ∣ V.coeff 𝔪)
    (hV_0 : ∀ c, (p : ℤ_[p]) ^ (m_Θ + r₀) ∣ V.const c - 1)
    (hcV_Cpk : cV ∈ C_pkSpace p k' 1 ℤ_[p])
    (hcV_const : ∀ (φ : ℤ_[p] →+* ℂ), ∀ f ∈ ModularFormsChar k' 1 1,
      qExp P k' f = QExpansion.map φ V →
      ∀ 𝒜 : CuspRep F, normConstTerm P k' 1 f 𝒜 = φ (cV (cuspRepToGL P 𝒜)))
    (qg : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p])
    (hqg : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      (∏ w ∈ JSetCompl P (wkLevel 𝔠 T ∅ .one) (prodIdeal T) (cuspRepOfGL P (wkLevel 𝔠 T ∅ .one) g),
          ((1 : ℤ_[p]) - (Ideal.absNorm w.asIdeal : ℤ_[p]))) * cV g -
        ∏ w ∈ JSetCompl P (wkLevel 𝔠 T ∅ .one) (prodIdeal T) (cuspRepOfGL P (wkLevel 𝔠 T ∅ .one) g),
          ((1 : ℤ_[p]) - (Ideal.absNorm w.asIdeal : ℤ_[p]) ^ (1 + k')) =
        (p : ℤ_[p]) ^ (m_Θ + r₀) * qg g)
    (w0R : NarrowClassGroup F → R)
    (hW_spec : ∀ φ : R →+* ℂ,
      let 𝔫 := wkLevel 𝔠 T ∅ .one
      let ψₙ := wkChar 𝔠 T ∅ .one ψR
      let ψφₙ := (Units.map φ.toMonoidHom).comp ψₙ
      ∃ (fW1 fWk : AdelicFn F),
        fW1 ∈ ModularFormsChar 1 𝔫 ψφₙ ∧
        fWk ∈ ModularFormsChar (1 + k') 𝔫 ψφₙ ∧
        (∀ 𝔪, (qExp P 1 fW1).coeff 𝔪 = φ (wkCoeff 1 𝔠 T ∅ ψR .one 𝔪)) ∧
        (∀ c, (p : ℂ) ^ r₀ * (qExp P 1 fW1).const c = φ (w0R c)) ∧
        (∀ 𝔪, (qExp P (1 + k') fWk).coeff 𝔪 = φ (wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪)) ∧
        (∀ g, (p : ℂ) ^ r₀ * constTermMap P p 1 𝔫 fW1 g =
          φ (case1C0Term P h𝔠1 T 1 R ψR u₀ (cuspRepOfGL P 𝔫 g)) +
            (p : ℂ) ^ r₀ * φ (h2_inv * θR * cuspInftyCharVec P hdiv h𝔫 R ψR g)) ∧
        (∀ g, (p : ℂ) ^ r₀ * constTermMap P p (1 + k') 𝔫 fWk g =
          φ (x' * case1C0Term P h𝔠1 T (1 + k') R ψR u₀ (cuspRepOfGL P 𝔫 g)))) :
    ∃ Fk ∈ cuspFormsOverChar P (1 + k' : ℕ) (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR),
      QExpansion.CoeffModEq (Ideal.span {x' * θR}) Fk
        (coeffQExp fun 𝔪 ↦ x' * wkCoeff 1 𝔠 T ∅ ψR .one 𝔪 -
          wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪) := by
  classical
  let 𝔫 := wkLevel 𝔠 T ∅ .one
  let ψₙ : NarrowRayClassGroup 𝔫 →* Rˣ := wkChar 𝔠 T ∅ .one ψR
  let ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ := castRayClassHom hpPart_𝔫 ψR
  have hψₙ_factor : ψₙ = ψ₀.comp (TauCeti.GlobalNumberFields.classMap
      (narrowRayModulus_pPartIdeal_dvd p 𝔫)) :=
    wkChar_one_eq_castRayClassHom_comp hpPart_𝔫 (pPartIdeal_dvd_self p 𝔫) ψR
  let v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R := fun g ↦
    let 𝒜 := cuspRepOfGL P 𝔫 g
    (ψR (h𝔠1 ▸ rayClassMk (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))
      ⟨(P.t 𝒜.cl)⁻¹ * (cuspB P 𝒜)⁻¹, mem_idealsPrimeTo_narrowRayModulus_one _⟩) : R) * u₀ * t_Θ *
      (∏ w ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : R) - charOnIdeal ψR w.asIdeal)) *
      algebraMap ℤ_[p] R (qg g) +
    h2_inv * cuspInftyCharVec P hdiv h𝔫 R ψR g * algebraMap ℤ_[p] R (cV g)
  have hdiff_spec : ∀ φ : R →+* ℂ,
      ∃ fdiff ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ),
        ∃ (fW1 fV fWk : AdelicFn F),
          fW1 ∈ ModularFormsChar 1 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) ∧
          fV ∈ ModularFormsChar k' 𝔫 1 ∧
          fWk ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) ∧
          (∀ 𝔪, (qExp P 1 fW1).coeff 𝔪 = φ (wkCoeff 1 𝔠 T ∅ ψR .one 𝔪)) ∧
          (∀ c, (p : ℂ) ^ r₀ * (qExp P 1 fW1).const c = φ (w0R c)) ∧
          (∀ 𝔪, (qExp P (1 + k') fWk).coeff 𝔪 = φ (wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪)) ∧
          qExp P k' fV = QExpansion.map (φ.comp (algebraMap ℤ_[p] R)) V ∧
          fdiff = (φ x') • mulFn fW1 fV - fWk ∧
          constTermMap P p (1 + k') 𝔫 fdiff = φ (x' * θR) • (φ ∘ v) := by
    intro φ
    let φZ : ℤ_[p] →+* ℂ := φ.comp (algebraMap ℤ_[p] R)
    obtain ⟨fW1, fWk, hfW1, hfWk, hW1c, hW10, hWkc, hW1g, hWkg⟩ := hW_spec φ
    obtain ⟨fV, hfV, hfVq, hVconst⟩ := lift_levelOne_V P p k' 𝔫 V cV hV_forms hcV_const R φ
    let fdiff : AdelicFn F := (φ x') • mulFn fW1 fV - fWk
    have hmul_char : mulFn fW1 fV ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) := by
      simpa only [mul_one] using mulFn_mem_ModularFormsChar hfW1 hfV
    have hfdiff_char : fdiff ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) :=
      (ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ)).sub_mem
        ((ModularFormsChar (1 + k') 𝔫 _).smul_mem (φ x') hmul_char) hfWk
    have hct : constTermMap P p (1 + k') 𝔫 fdiff = φ (x' * θR) • (φ ∘ v) := by
      funext g
      have hp_ne : (p : ℂ) ^ r₀ ≠ 0 := pow_ne_zero r₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      apply mul_left_cancel₀ hp_ne
      have hsub : fdiff = (φ x') • mulFn fW1 fV + (-1 : ℂ) • fWk := by
        ext z h; simp [fdiff, sub_eq_add_neg]
      have hgun := hUnram (mkAdelicCusp 𝔫 g)
      have hcV_g : cV (cuspRepToGL P (cuspRepOfGL P 𝔫 g)) = cV g := by
        obtain ⟨_, hu, hg_eq⟩ := componentDecomp_spec P 𝔫 g
        have hrep : g = cuspRepToGL P (cuspRepOfGL P 𝔫 g) * (componentDecomp P 𝔫 g).2.2 := by
          simpa [cuspRepToGL, cuspRepOfGL] using hg_eq
        conv_rhs => rw [hrep]
        exact (hcV_Cpk.2.1 _ _ (K1_antitone_of_dvd (one_dvd 𝔫.1) hu)).symm
      have hmul_ct : constTermMap P p (1 + k') 𝔫 (mulFn fW1 fV) g =
          constTermMap P p 1 𝔫 fW1 g * φZ (cV g) := by
        unfold constTermMap
        rw [ite_eq_left hgun, ite_eq_left hgun, normConstTermAdelic, normConstTermAdelic,
          normConstTerm_mulFn P hfW1.1 hfV.1 (cuspRepOfGL P 𝔫 g), hVconst (cuspRepOfGL P 𝔫 g), hcV_g]
      have hlin : constTermMap P p (1 + k') 𝔫 fdiff g =
          φ x' * constTermMap P p (1 + k') 𝔫 (mulFn fW1 fV) g -
            constTermMap P p (1 + k') 𝔫 fWk g := by
        unfold constTermMap
        rw [ite_eq_left hgun, ite_eq_left hgun, ite_eq_left hgun, normConstTermAdelic,
          normConstTermAdelic, normConstTermAdelic, hsub,
          normConstTerm_add P ((ModularForms _ _).smul_mem _ hmul_char.1) ((ModularForms _ _).smul_mem _ hfWk.1),
          normConstTerm_smul P _ hmul_char.1, normConstTerm_smul P _ hfWk.1]
        ring
      have hqgC := congrArg φZ (hqg g)
      simp only [map_sub, map_mul, map_prod, map_one, map_pow, map_natCast, φZ, RingHom.comp_apply] at hqgC
      have htC := congrArg φ ht_Θ
      simp only [map_mul, map_pow, map_natCast] at htC
      have hlhs : (p : ℂ) ^ r₀ * constTermMap P p (1 + k') 𝔫 fdiff g =
          φ x' * (φ (case1C0Term P h𝔠1 T 1 R ψR u₀ (cuspRepOfGL P 𝔫 g)) * φ (algebraMap ℤ_[p] R (cV g))) +
            (p : ℂ) ^ r₀ * φ x' * φ (h2_inv * θR * cuspInftyCharVec P hdiv h𝔫 R ψR g) *
              φ (algebraMap ℤ_[p] R (cV g)) -
            φ (x' * case1C0Term P h𝔠1 T (1 + k') R ψR u₀ (cuspRepOfGL P 𝔫 g)) := by
        have hW1_g : (p : ℂ) ^ r₀ * constTermMap P p 1 𝔫 fW1 g =
            φ (case1C0Term P h𝔠1 T 1 R ψR u₀ (cuspRepOfGL P 𝔫 g)) +
              (p : ℂ) ^ r₀ * φ (h2_inv * θR * cuspInftyCharVec P hdiv h𝔫 R ψR g) := hW1g g
        have hWk_g : (p : ℂ) ^ r₀ * constTermMap P p (1 + k') 𝔫 fWk g =
            φ (x' * case1C0Term P h𝔠1 T (1 + k') R ψR u₀ (cuspRepOfGL P 𝔫 g)) := hWkg g
        rw [hlin, hmul_ct, mul_sub,
          show (p : ℂ) ^ r₀ * (φ x' * (constTermMap P p 1 𝔫 fW1 g * φZ (cV g))) =
            ((p : ℂ) ^ r₀ * constTermMap P p 1 𝔫 fW1 g) * φ x' * φZ (cV g) by ring,
          hW1_g, hWk_g]
        simp only [φZ, RingHom.comp_apply]; ring
      rw [hlhs]
      dsimp only [v, case1C0Term, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      simp only [φ.map_add, φ.map_mul, map_prod φ, φ.map_sub, φ.map_one, φ.map_pow, map_natCast,
        pow_one]
      have hpow_split : (p : ℂ) ^ (m_Θ + r₀) = (p : ℂ) ^ r₀ * (p : ℂ) ^ m_Θ := by rw [pow_add, mul_comm]
      have hsub_prod :
          (∏ x ∈ JSetCompl P 𝔫 (prodIdeal T) (cuspRepOfGL P 𝔫 g),
              ((1 : ℂ) - (Ideal.absNorm x.asIdeal : ℂ))) * φ (algebraMap ℤ_[p] R (cV g)) -
            ∏ x ∈ JSetCompl P 𝔫 (prodIdeal T) (cuspRepOfGL P 𝔫 g),
              ((1 : ℂ) - (Ideal.absNorm x.asIdeal : ℂ) ^ (1 + k')) =
            (p : ℂ) ^ r₀ * (φ θR * φ t_Θ) * φ (algebraMap ℤ_[p] R (qg g)) := by
        rw [hqgC, hpow_split, ← htC]
      rw [add_sub_right_comm, ← mul_sub (φ x'),
        mul_assoc _ (∏ x ∈ JSetCompl P 𝔫 (prodIdeal T) (cuspRepOfGL P 𝔫 g),
          ((1 : ℂ) - (Ideal.absNorm x.asIdeal : ℂ))) (φ (algebraMap ℤ_[p] R (cV g))),
        ← mul_sub, hsub_prod]
      ring
    exact ⟨fdiff, hfdiff_char, fW1, fV, fWk, hfW1, hfV, hfWk, hW1c, hW10, hWkc, hfVq, rfl, hct⟩
  have hv_Cpk : v ∈ C_pkChar p (1 + k') 𝔫 R ψₙ := by
    refine C_pkChar_of_complex_sep hsep fun φ ↦ ?_
    obtain ⟨fdiff, hfdiff_char, _, _, _, _, _, _, _, _, _, _, _, hct⟩ := hdiff_spec φ
    have hmem := constTermMap_mem_C_pkChar_pure (p := p) P hfdiff_char
    have hsmul := (C_pkChar p (1 + k') 𝔫 ℂ ((Units.map φ.toMonoidHom).comp ψₙ)).smul_mem
      (φ (x' * θR))⁻¹ hmem
    rwa [hct, smul_smul, inv_mul_cancel₀ (hxθ_ne0 φ), one_smul] at hsmul
  have hv_Cpk' : v ∈ C_pkChar p (1 + k' : ℕ) 𝔫 R (ψ₀.comp
      (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) := by
    simpa only [Nat.cast_add, Nat.cast_one, ← hψₙ_factor] using hv_Cpk
  obtain ⟨G_k, hGk_forms, hGk_const⟩ := hK₀ (1 + k') hK₀_le hk_par hadmR v hv_Cpk'
  rw [Nat.cast_add, Nat.cast_one, ← hψₙ_factor] at hGk_forms hGk_const
  change G_k ∈ formsOverChar P (1 + k') 𝔫 R ψₙ at hGk_forms
  obtain ⟨qR, hqR_mod, hqR_phi⟩ := qExp_mul_hasseLift_complex_spec P (wkCoeff 1 𝔠 T ∅ ψR .one) w0R hV_c hV_0
  let f_R : (Ideal (𝓞 F))⁰ → R := fun 𝔪 ↦
    x' * qR 𝔪 - wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪 - (x' * θR) * G_k.coeff 𝔪
  let F_q : QExpansion F R := (f_R, 0)
  have hF_C : ∀ φ : R →+* ℂ,
      ∃ fF ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ),
        qExp P (1 + k') fF = QExpansion.map φ F_q ∧
        constTermMap P p (1 + k') 𝔫 fF = 0 := fun φ ↦ by
    obtain ⟨fdiff, hfdiff_char, fW1, fV, fWk, hfW1, hfV, hfWk, hW1c, hW10, hWkc, hfVq, hfd_eq, hct⟩ :=
      hdiff_spec φ
    have hG_inf : G_k ∈ ⨅ φ : R →+* ℂ,
        Submodule.comap (QExpansion.mapSemilinear φ)
          (qExpImage P (1 + k') (ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ))) :=
      hGk_forms.2
    rw [Submodule.mem_iInf] at hG_inf
    have hG_C := hG_inf φ
    rw [Submodule.mem_comap, QExpansion.mapSemilinear_apply] at hG_C
    obtain ⟨fG_hol, hfG_char, hfG_q⟩ := Submodule.mem_map.mp hG_C
    let fG : AdelicFn F := fG_hol.1
    change fG ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) at hfG_char
    have hfG_q' : qExp P (1 + k') fG = QExpansion.map φ G_k := hfG_q
    let fF : AdelicFn F := fdiff - φ (x' * θR) • fG
    have hfF_char : fF ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) :=
      (ModularFormsChar (1 + k') 𝔫 _).sub_mem hfdiff_char
        ((ModularFormsChar (1 + k') 𝔫 _).smul_mem (φ (x' * θR)) hfG_char)
    have hct_F : constTermMap P p (1 + k') 𝔫 fF = 0 := by
      have hsub1 : fF = fdiff + (-φ (x' * θR)) • fG := by ext z g; simp [fF, sub_eq_add_neg]
      funext g
      have hgun := hUnram (mkAdelicCusp 𝔫 g)
      unfold constTermMap
      rw [ite_eq_left hgun, normConstTermAdelic, hsub1,
        normConstTerm_add P hfdiff_char.1 ((ModularForms _ _).smul_mem _ hfG_char.1),
        normConstTerm_smul P _ hfG_char.1]
      have h1 : normConstTerm P (1 + k') 𝔫 fdiff (cuspRepOfGL P 𝔫 g) =
          constTermMap P p (1 + k') 𝔫 fdiff g := by
        unfold constTermMap; rw [ite_eq_left hgun, normConstTermAdelic]
      have h2 : normConstTerm P (1 + k') 𝔫 fG (cuspRepOfGL P 𝔫 g) =
          constTermMap P p (1 + k') 𝔫 fG g := by
        unfold constTermMap; rw [ite_eq_left hgun, normConstTermAdelic]
      rw [h1, h2, hct, hGk_const φ fG hfG_char hfG_q']
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, neg_mul, add_neg_cancel, Pi.zero_apply]
    have hfF_q : qExp P (1 + k') fF = QExpansion.map φ F_q := by
      have hlin_q : ∀ {h₁ h₂ : AdelicFn F}, h₁ ∈ ModularForms (1 + k') (K1 𝔫) →
          h₂ ∈ ModularForms (1 + k') (K1 𝔫) → ∀ a : ℂ,
          qExp P (1 + k') (h₁ - a • h₂) = qExp P (1 + k') h₁ - a • qExp P (1 + k') h₂ := by
        intro h₁ h₂ hh₁ hh₂ a
        let x₁ : holomorphicSubmodule := ⟨h₁, ModularForms_le_holomorphic _ _ hh₁⟩
        let x₂ : holomorphicSubmodule := ⟨h₂, ModularForms_le_holomorphic _ _ hh₂⟩
        have hsub : (⟨h₁ - a • h₂, ModularForms_le_holomorphic _ _
            ((ModularForms (1 + k') (K1 𝔫)).sub_mem hh₁ ((ModularForms (1 + k') (K1 𝔫)).smul_mem a hh₂))⟩ :
            holomorphicSubmodule) = x₁ - a • x₂ := rfl
        simpa [qExpLinear, LinearMap.map_sub, LinearMap.map_smul] using congrArg (qExpLinear P (1 + k')) hsub
      refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
      · have hqmul := qExp_mulFn P hfW1.1 hfV.1
        have hqR_m := hqR_phi φ (qExp P 1 fW1) (fun 𝔪 ↦ (hW1c 𝔪).symm) (fun c ↦ (hW10 c).symm) 𝔪
        rw [← hfVq] at hqR_m
        have hqdiff_c : (qExp P (1 + k') fdiff).coeff 𝔪 =
            φ x' * φ (qR 𝔪) - φ (wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪) := by
          rw [hfd_eq, ← one_smul ℂ fWk,
            hlin_q ((ModularForms (1 + k') (K1 𝔫)).smul_mem _ (mulFn_mem_ModularForms hfW1.1 hfV.1)) hfWk.1 1]
          have hsm : qExp P (1 + k') ((φ x') • mulFn fW1 fV) =
              (φ x') • qExp P (1 + k') (mulFn fW1 fV) := by
            let y : holomorphicSubmodule := ⟨mulFn fW1 fV, ModularForms_le_holomorphic _ _ (mulFn_mem_ModularForms hfW1.1 hfV.1)⟩
            exact (qExpLinear P (1 + k')).map_smul (φ x') y
          change ((qExp P (1 + k') ((φ x') • mulFn fW1 fV) - (1 : ℂ) • qExp P (1 + k') fWk).coeff 𝔪) = _
          rw [hsm, one_smul]
          change φ x' * (qExp P (1 + k') (mulFn fW1 fV)).coeff 𝔪 - (qExp P (1 + k') fWk).coeff 𝔪 = _
          rw [hqmul, ← hqR_m, hWkc 𝔪]
        change (qExp P (1 + k') (fdiff - φ (x' * θR) • fG)).coeff 𝔪 = φ (f_R 𝔪)
        rw [hlin_q hfdiff_char.1 hfG_char.1 (φ (x' * θR))]
        change (qExp P (1 + k') fdiff).coeff 𝔪 - φ (x' * θR) * (qExp P (1 + k') fG).coeff 𝔪 = φ (f_R 𝔪)
        rw [hqdiff_c, hfG_q']
        change _ = φ (x' * qR 𝔪 - wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪 - (x' * θR) * G_k.coeff 𝔪)
        simp only [map_sub, map_mul]; rfl
      · change (qExp P (1 + k') fF).const c = φ 0
        rw [map_zero, ← normConstTerm_stdInftyCuspRep P (ModularFormsChar_le (1 + k') 𝔫 _ hfF_char) c]
        have hct0 : normConstTerm P (1 + k') 𝔫 fF (stdInftyCuspRep c) =
            constTermMap P p (1 + k') 𝔫 fF (cuspRepToGL P (stdInftyCuspRep c)) := by
          unfold constTermMap
          rw [ite_eq_left (hUnram (mkAdelicCusp 𝔫 (cuspRepToGL P (stdInftyCuspRep c)))), normConstTermAdelic]
          have hrep : cuspRepToGL P (stdInftyCuspRep c) =
              cuspRepToGL P (cuspRepOfGL P 𝔫 (cuspRepToGL P (stdInftyCuspRep c))) *
                (componentDecomp P 𝔫 (cuspRepToGL P (stdInftyCuspRep c))).2.2 := by
            simpa [cuspRepToGL, cuspRepOfGL] using
              (componentDecomp_spec P 𝔫 (cuspRepToGL P (stdInftyCuspRep c))).2.2
          rw [normConstTerm_eq_diff_mul_adelicNormConstTerm,
            normConstTerm_eq_diff_mul_adelicNormConstTerm]
          conv_lhs => rw [hrep]
          rw [adelicNormConstTerm_mul_K1 hfF_char.1
            (componentDecomp_spec P 𝔫 (cuspRepToGL P (stdInftyCuspRep c))).2.1]
        rw [hct0, hct_F]; rfl
    exact ⟨fF, hfF_char, hfF_q, hct_F⟩
  have hF_forms : F_q ∈ formsOverChar P (1 + k') 𝔫 R ψₙ := by
    refine mem_formsOverChar_of_integralLatticeFull P 𝔫 hFull hsep ψₙ F_q fun φ ↦ ?_
    obtain ⟨fF, hfF_char, hfF_q, _⟩ := hF_C φ
    exact Submodule.mem_map.mpr ⟨⟨fF, ModularForms_le_holomorphic _ _ hfF_char.1⟩, hfF_char, hfF_q⟩
  have hF_van : ∀ (φ : R →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) →
      qExp P (1 + k') f = QExpansion.map φ F_q →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 →
        normConstTerm P (1 + k') 𝔫 f 𝒜 = 0 := fun φ f hf_char hqf 𝒜 _ ↦ by
    obtain ⟨fF, hfF_char, hfF_q, hct_F⟩ := hF_C φ
    have heq : f = fF := qExp_injOn P (1 + k') 𝔫 hf_char.1 hfF_char.1 (hqf.trans hfF_q.symm)
    rw [heq]
    have h0 := congrFun hct_F (cuspRepToGL P 𝒜)
    dsimp only [constTermMap] at h0
    rw [ite_eq_left (hUnram (mkAdelicCusp 𝔫 (cuspRepToGL P 𝒜))), normConstTermAdelic,
      Pi.zero_apply] at h0
    have hrep : cuspRepToGL P 𝒜 =
        cuspRepToGL P (cuspRepOfGL P 𝔫 (cuspRepToGL P 𝒜)) *
          (componentDecomp P 𝔫 (cuspRepToGL P 𝒜)).2.2 := by
      simpa [cuspRepToGL, cuspRepOfGL] using
        (componentDecomp_spec P 𝔫 (cuspRepToGL P 𝒜)).2.2
    rw [← h0, normConstTerm_eq_diff_mul_adelicNormConstTerm,
      normConstTerm_eq_diff_mul_adelicNormConstTerm]
    conv_lhs => rw [hrep]
    rw [adelicNormConstTerm_mul_K1 hfF_char.1 (componentDecomp_spec P 𝔫 (cuspRepToGL P 𝒜)).2.1]
  have hk_cast : ((1 + k' : ℕ) : ℤ) = 1 + (k' : ℤ) := by push_cast; ring
  have hF_cusp : F_q ∈ cuspFormsOverChar P (1 + k' : ℕ) 𝔫 R ψₙ :=
    case1_F_q_cusp hOrd p P 𝔫 hPempty R hsep ψₙ (by omega : 2 ≤ 1 + k') F_q
      (by simpa only [hk_cast] using hF_forms)
      (by simpa only [hk_cast] using hF_van)
  refine ⟨F_q, hF_cusp, fun 𝔪 ↦ ?_⟩
  change f_R 𝔪 - (x' * wkCoeff 1 𝔠 T ∅ ψR .one 𝔪 - wkCoeff (1 + k') 𝔠 T ∅ ψR .one 𝔪) ∈
    Ideal.span {x' * θR}
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hqR_mod 𝔪)
  refine Ideal.mem_span_singleton.mpr ⟨t_Θ * u - G_k.coeff 𝔪, ?_⟩
  have hq : qR 𝔪 - wkCoeff 1 𝔠 T ∅ ψR .one 𝔪 = θR * (t_Θ * u) := by rw [hu, ← ht_Θ]; ring
  dsimp only [f_R]; linear_combination x' * hq

end OddCase1Engine

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
