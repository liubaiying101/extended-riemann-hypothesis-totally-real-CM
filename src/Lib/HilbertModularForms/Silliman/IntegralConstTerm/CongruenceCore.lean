module

public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
public import Lib.HilbertModularForms.Silliman.CuspInftyVec
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SylowAndCPk
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.CongruenceBase
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.MemFormsOverChar

/-!
# Shared Pure-Algebra Char-0 Congruence Engine (`OddCase2` & `DyadicCongruence`)

Factors Steps A–F of the char-0 Eisenstein–cusp-form congruence proof over an opaque
finite flat reduced `ℤ_[p]`-algebra `R`, so kernel `whnf` never unfolds `S.R` or `dyadicHiRingOver`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

section CongruenceCore

private theorem hv_mem_C_pkChar {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdiv : 𝔠.1 ∣ (wkLevel 𝔠 T ∅ .one).1) (h𝔫 : wkLevel 𝔠 T ∅ .one ≠ 1)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψR : NarrowRayClassGroup 𝔠 →* Rˣ) {x : R} {m : ℕ} (hm : (p : R) ^ m ∈ Ideal.span {x})
    {k' : ℕ} (cV : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p]) (P_q : QExpansion F R)
    (hspec_P : ∀ φ : R →+* ℂ,
      ∃ fP ∈ ModularFormsChar (1 + k') (wkLevel 𝔠 T ∅ .one)
          ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψR)),
        qExp P (1 + k') fP = QExpansion.map φ P_q ∧
        constTermMap P p (1 + k') (wkLevel 𝔠 T ∅ .one) fP =
          φ x • (φ ∘ fun g ↦ cuspInftyCharVec P hdiv h𝔫 R ψR g * algebraMap ℤ_[p] R (cV g))) :
    (fun g ↦ cuspInftyCharVec P hdiv h𝔫 R ψR g * algebraMap ℤ_[p] R (cV g)) ∈
      C_pkChar p (1 + k') (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR) := by
  refine C_pkChar_of_complex_sep hsep fun φ ↦ ?_
  obtain ⟨fP, hfP_char, _, hP_const⟩ := hspec_P φ
  have hmem := constTermMap_mem_C_pkChar_pure (p := p) P hfP_char
  have hx_ne0 : φ x ≠ 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
    intro h0
    have h1 := congrArg φ ht
    rw [map_pow, map_natCast, map_mul, h0, zero_mul] at h1
    exact pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h1
  have hsmul := (C_pkChar p (1 + k') (wkLevel 𝔠 T ∅ .one) ℂ
    ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψR))).smul_mem (φ x)⁻¹ hmem
  rwa [hP_const, smul_smul, inv_mul_cancel₀ hx_ne0, one_smul] at hsmul

private theorem F_q_mem_forms {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψR : NarrowRayClassGroup 𝔠 →* Rˣ) {x : R} {k' : ℕ}
    (hFull : IntegralLatticeFull P (1 + (k' : ℤ)) (wkLevel 𝔠 T ∅ .one))
    (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R) (P_q G_k : QExpansion F R)
    (hspec_P : ∀ φ : R →+* ℂ,
      ∃ fP ∈ ModularFormsChar (1 + k') (wkLevel 𝔠 T ∅ .one)
          ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψR)),
        qExp P (1 + k') fP = QExpansion.map φ P_q ∧
        constTermMap P p (1 + k') (wkLevel 𝔠 T ∅ .one) fP = φ x • (φ ∘ v))
    (hGk_forms : G_k ∈ formsOverChar P (1 + k') (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR)) :
    P_q - x • G_k ∈ formsOverChar P (1 + k') (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR) := by
  classical
  let 𝔫 := wkLevel 𝔠 T ∅ .one
  let ψₙ := wkChar 𝔠 T ∅ .one ψR
  have hP_forms : P_q ∈ formsOverChar P (1 + k') 𝔫 R ψₙ := by
    refine mem_formsOverChar_of_integralLatticeFull P 𝔫 hFull hsep ψₙ P_q fun φ ↦ ?_
    obtain ⟨fP, hfP_char, hqP, _⟩ := hspec_P φ
    exact Submodule.mem_map.mpr ⟨⟨fP, ModularForms_le_holomorphic _ _ hfP_char.1⟩, hfP_char, hqP⟩
  exact (formsOverChar P (1 + k') 𝔫 R ψₙ).sub_mem hP_forms
    ((formsOverChar P (1 + k') 𝔫 R ψₙ).smul_mem x hGk_forms)

private theorem F_q_cusp_and_cong {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hOrd : OrdinaryCuspidalityProp) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_𝔠 : ∀ 𝔭 ∈ pPrimesOfLevel p (wkLevel 𝔠 T ∅ .one), 𝔭.asIdeal ∣ 𝔠.1)
    (hS_T : ∀ 𝔭 ∈ pPrimesOfLevel p (wkLevel 𝔠 T ∅ .one), 𝔭 ∉ T)
    (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψR : NarrowRayClassGroup 𝔠 →* Rˣ) {x : R} {k : ℕ} (hk : 2 ≤ k)
    (F_q : QExpansion F R)
    (hF_forms : F_q ∈ formsOverChar P k (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR))
    (hF_van : ∀ (φ : R →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar k (wkLevel 𝔠 T ∅ .one)
          ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψR)) →
      qExp P k f = QExpansion.map φ F_q →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P (wkLevel 𝔠 T ∅ .one) ∈ CuspPUnram p (wkLevel 𝔠 T ∅ .one) →
        normConstTerm P k (wkLevel 𝔠 T ∅ .one) f 𝒜 = 0)
    (hF_cong : QExpansion.CoeffModEq (Ideal.span {x}) F_q (coeffQExp (wkCoeff 1 𝔠 T ∅ ψR .one))) :
    ∃ Fk ∈ cuspFormsOverChar P k (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR),
      QExpansion.CoeffModEq (Ideal.span {x}) Fk (coeffQExp (wkCoeff 1 𝔠 T ∅ ψR .one)) := by
  classical
  let 𝔫 := wkLevel 𝔠 T ∅ .one
  let ψₙ := wkChar 𝔠 T ∅ .one ψR
  let I : Ideal R := Ideal.span {(p : R)}
  have : IsAdicComplete I R := isAdicComplete_span_prime_of_finite (p := p) R
  have : Finite (R ⧸ I) := finite_quot_span_prime_of_finite (p := p) R
  let Fk := ordProjForms P I (by omega : 1 ≤ (k : ℤ)) 𝔫 ψₙ (pPrimesOfLevel p 𝔫)
    (pPrimesOfLevel_dvd p 𝔫) ⟨F_q, hF_forms⟩
  have hFk_cusp : Fk.1 ∈ cuspFormsOverChar P k 𝔫 R ψₙ :=
    hOrd.cuspidal_of_ordProjFormsOverChar p F P k (by omega) 𝔫 R I
      (Ideal.subset_span rfl) hsep ψₙ ⟨F_q, hF_forms⟩ hF_van
  refine ⟨Fk.1, hFk_cusp, ?_⟩
  exact ordProjForms_coeffModEq_wkCoeff_one P I (by omega : 1 ≤ (k : ℤ))
    (pPrimesOfLevel_dvd p 𝔫) hS_𝔠 hS_T ψR ψₙ ⟨F_q, hF_forms⟩ hF_cong

/-- Shared opaque-`R` congruence engine for `OddCase2` and `DyadicCongruence`. -/
theorem cuspCongruence_of_W1_pure
    (hOrd : OrdinaryCuspidalityProp)
    (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hpPart_𝔫 : pPartIdeal p (wkLevel 𝔠 T ∅ .one) = 𝔠)
    (hdiv : 𝔠.1 ∣ (wkLevel 𝔠 T ∅ .one).1) (h𝔫 : wkLevel 𝔠 T ∅ .one ≠ 1)
    (hS_𝔠 : ∀ 𝔭 ∈ pPrimesOfLevel p (wkLevel 𝔠 T ∅ .one), 𝔭.asIdeal ∣ 𝔠.1)
    (hS_T : ∀ 𝔭 ∈ pPrimesOfLevel p (wkLevel 𝔠 T ∅ .one), 𝔭 ∉ T)
    (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψR : NarrowRayClassGroup 𝔠 →* Rˣ)
    {x : R} (_hx_nzd : x ∈ R⁰) {m : ℕ} (hm : (p : R) ^ m ∈ Ideal.span {x})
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
    (hV_c : ∀ 𝔪, (p : ℤ_[p]) ^ m ∣ V.coeff 𝔪)
    (hV_0 : ∀ c, (p : ℤ_[p]) ^ m ∣ V.const c - 1)
    (hcV_Cpk : cV ∈ C_pkSpace p k' 1 ℤ_[p])
    (hcV_const : ∀ (φ : ℤ_[p] →+* ℂ), ∀ f ∈ ModularFormsChar k' 1 1,
      qExp P k' f = QExpansion.map φ V →
      ∀ 𝒜 : CuspRep F, normConstTerm P k' 1 f 𝒜 = φ (cV (cuspRepToGL P 𝒜)))
    (hW1_spec : ∀ φ : R →+* ℂ,
      ∃ fW1 ∈ ModularFormsChar 1 (wkLevel 𝔠 T ∅ .one)
          ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψR)),
        qExp P 1 fW1 = QExpansion.map φ (wkCoeff 1 𝔠 T ∅ ψR .one, fun _ ↦ x) ∧
        ∀ g, constTermMap P p 1 (wkLevel 𝔠 T ∅ .one) fW1 g =
          φ (x * cuspInftyCharVec P hdiv h𝔫 R ψR g)) :
    ∃ Fk ∈ cuspFormsOverChar P (1 + k' : ℕ) (wkLevel 𝔠 T ∅ .one) R (wkChar 𝔠 T ∅ .one ψR),
      QExpansion.CoeffModEq (Ideal.span {x}) Fk (coeffQExp (wkCoeff 1 𝔠 T ∅ ψR .one)) := by
  classical
  let 𝔫 := wkLevel 𝔠 T ∅ .one
  let ψₙ : NarrowRayClassGroup 𝔫 →* Rˣ := wkChar 𝔠 T ∅ .one ψR
  let ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ := castRayClassHom hpPart_𝔫 ψR
  have hψₙ_factor : ψₙ = ψ₀.comp (TauCeti.GlobalNumberFields.classMap
      (narrowRayModulus_pPartIdeal_dvd p 𝔫)) :=
    wkChar_one_eq_castRayClassHom_comp hpPart_𝔫 (pPartIdeal_dvd_self p 𝔫) ψR
  let qW₁ : QExpansion F R := (wkCoeff 1 𝔠 T ∅ ψR .one, fun _ ↦ x)
  let P_q : QExpansion F R := QExpansion.mul P qW₁ (QExpansion.map (algebraMap ℤ_[p] R) V)
  have hspec_P := prod_W1_V_spec P p hdiv h𝔫 ψR V cV hV_forms hcV_Cpk hcV_const hW1_spec
  let v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R := fun g ↦
    cuspInftyCharVec P hdiv h𝔫 R ψR g * algebraMap ℤ_[p] R (cV g)
  have hv_Cpk : v ∈ C_pkChar p (1 + k') 𝔫 R ψₙ :=
    hv_mem_C_pkChar P p 𝔠 T hdiv h𝔫 hsep ψR hm cV P_q hspec_P
  have hv_Cpk' : v ∈ C_pkChar p (1 + k' : ℕ) 𝔫 R (ψ₀.comp
      (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) := by
    simpa only [Nat.cast_add, Nat.cast_one, ← hψₙ_factor] using hv_Cpk
  obtain ⟨G_k, hGk_forms, hGk_const⟩ := hK₀ (1 + k') hK₀_le hk_par hadmR v hv_Cpk'
  rw [Nat.cast_add, Nat.cast_one, ← hψₙ_factor] at hGk_forms hGk_const
  change G_k ∈ formsOverChar P (1 + k') 𝔫 R ψₙ at hGk_forms
  have hk_cast : ((1 + k' : ℕ) : ℤ) = 1 + (k' : ℤ) := by push_cast; ring
  have hF_forms := F_q_mem_forms P p 𝔠 T R hsep ψR hFull v P_q G_k hspec_P hGk_forms
  have hF_van := diff_constTerm_vanish P p 𝔫 ψₙ x P_q G_k v hspec_P hGk_forms hGk_const
  have hF_cong := diff_coeffModEq P p 𝔠 T ψR hm V hV_c hV_0 G_k
  exact F_q_cusp_and_cong hOrd P p 𝔠 T hS_𝔠 hS_T R hsep ψR (by omega : 2 ≤ 1 + k') (P_q - x • G_k)
    (by simpa only [hk_cast] using hF_forms)
    (by simpa only [hk_cast] using hF_van)
    hF_cong

end CongruenceCore

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
