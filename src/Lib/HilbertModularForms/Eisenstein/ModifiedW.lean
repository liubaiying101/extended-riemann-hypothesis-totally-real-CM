module

public import Lib.HilbertModularForms.Eisenstein.Def
public import Lib.HilbertModularForms.Eisenstein.WkCoeff
import Mathlib.Tactic.TypeStar

/-!
# Modified Eisenstein series `W_k` (DK Definition 8.2, `dk.txt L2749–2752`)

This file defines the `T`-smoothing linear operators on formal `q`-expansions (`smoothTQ`) and on
adelic Hilbert modular forms (`analyticW`), as well as the analytic modified Eisenstein series
`analyticWk` for every `WkVariant`:

* `Lib.HilbertModularForms.smoothTQ`: `∑_{S ⊆ T} μ(S) ψ(S) (N S)^k • levelRaiseQ (∏ S)`.
* `Lib.HilbertModularForms.analyticW`: `∑_{S ⊆ T} μ(S) ψ(S) (N S)^k • levelRaise k (∏ S)`.
* `Lib.HilbertModularForms.eisensteinVariant`, `Lib.HilbertModularForms.analyticWk`: the
  unsmoothed and `T`-smoothed analytic Eisenstein series for each `WkVariant`.
* `Lib.HilbertModularForms.qExp_analyticW`: compatibility `qExp (analyticW f) = smoothTQ (qExp f)`.
* `Lib.HilbertModularForms.analyticWk_mem_char`, `Lib.HilbertModularForms.qExp_coeff_analyticWk`:
  level, nebentypus, and non-constant `q`-expansion `wkCoeff` of `analyticWk`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The `T`-smoothing operator on formal `q`-expansions over any commutative ring `A`
(DK Def 8.2, `dk.txt L2751`). -/
def smoothTQ {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    QExpansion F A →ₗ[A] QExpansion F A :=
  ∑ S ∈ T.powerset, smoothCoeff k ψ S • levelRaiseQ (prodIdeal S)

/-- The analytic `T`-smoothing operator `∑_{𝔪 ∣ 𝔱} μ(𝔪) ψ(𝔪) (N 𝔪)^k (· | 𝔪)` on adelic
functions (DK Def 8.2, `dk.txt L2751`). -/
def analyticW (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    AdelicFn F →ₗ[ℂ] AdelicFn F :=
  ∑ S ∈ T.powerset, smoothCoeff k ψ S • levelRaise k (prodIdeal S)

/-! ### Formal `q`-expansion properties of `smoothTQ` -/

theorem smoothTQ_coeff {A : Type*} [CommRing A] (k : ℤ) {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : QExpansion F A) (𝔪 : (Ideal (𝓞 F))⁰) :
    (smoothTQ k ψ T c).coeff 𝔪 = smoothT k ψ T c.coeff 𝔪 := by
  classical
  simp only [smoothTQ, smoothT, LinearMap.sum_apply, LinearMap.smul_apply,
    QExpansion.coeff, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
    levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp

theorem smoothTQ_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (c : QExpansion F A) :
    QExpansion.map φ (smoothTQ k ψ T c) =
      smoothTQ k ((Units.map φ.toMonoidHom).comp ψ) T (QExpansion.map φ c) := by
  simp only [smoothTQ, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
    QExpansion.mapSemilinear_apply, smoothCoeff_map, levelRaiseQ_map]

private theorem levelRaiseQ_heckeQ_comm {A : Type*} [CommRing A] (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {𝔮 𝔡 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hdvd : ¬ 𝔮.1 ∣ 𝔡.1) (c : QExpansion F A) :
    heckeQ k 𝔫 ψ 𝔮 (levelRaiseQ 𝔡 c) = levelRaiseQ 𝔡 (heckeQ k 𝔫 ψ 𝔮 c) := by
  classical
  have hmax : 𝔮.1.IsMaximal :=
    h𝔮.isMaximal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
  have hcop : IsCoprime 𝔮.1 𝔡.1 := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hnt
    exact hdvd (Ideal.dvd_iff_le.mpr (le_sup_right.trans (hmax.eq_of_le hnt le_sup_left).symm.le))
  have mc : ∀ {𝔭 a b : (Ideal (𝓞 F))⁰}, 𝔭 * a = 𝔭 * b → a = b := fun {𝔭 _ _} h ↦
    Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔭.2) (congrArg Subtype.val h))
  ext 𝔪
  · have hqm : ∀ {𝔞 : (Ideal (𝓞 F))⁰}, 𝔮.1 ∣ (𝔞 * 𝔡).1 ↔ 𝔮.1 ∣ 𝔞.1 := fun {𝔞} ↦ by
      rw [Submonoid.coe_mul, Ideal.dvd_iff_le, h𝔮.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le]
      simp [hdvd]
    have hdm : ∀ {𝔞 : (Ideal (𝓞 F))⁰}, 𝔡.1 ∣ (𝔞 * 𝔮).1 ↔ 𝔡.1 ∣ 𝔞.1 := fun {𝔞} ↦
      ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h 𝔮.1⟩
    simp only [heckeQ, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hdm]
    by_cases hd : 𝔡.1 ∣ 𝔪.1 <;> by_cases hq : 𝔮.1 ∣ 𝔪.1
    · have hq_d : 𝔮.1 ∣ (idealDiv 𝔪 𝔡).1 := by
        rw [← hqm, mul_comm, ← idealDiv_spec hd]; exact hq
      have hd_q : 𝔡.1 ∣ (idealDiv 𝔪 𝔮).1 := by
        rw [← hdm, mul_comm, ← idealDiv_spec hq]; exact hd
      have h1 : idealDiv (𝔪 * 𝔮) 𝔡 = idealDiv 𝔪 𝔡 * 𝔮 :=
        mc (by rw [← idealDiv_spec (hdm.mpr hd), ← mul_assoc, ← idealDiv_spec hd])
      have h2 : idealDiv (idealDiv 𝔪 𝔮) 𝔡 = idealDiv (idealDiv 𝔪 𝔡) 𝔮 :=
        mc (𝔭 := 𝔡 * 𝔮) <| by
          calc 𝔡 * 𝔮 * idealDiv (idealDiv 𝔪 𝔮) 𝔡
              = 𝔮 * (𝔡 * idealDiv (idealDiv 𝔪 𝔮) 𝔡) := by ac_rfl
            _ = 𝔮 * idealDiv 𝔪 𝔮 := by rw [← idealDiv_spec hd_q]
            _ = 𝔪 := (idealDiv_spec hq).symm
            _ = 𝔡 * idealDiv 𝔪 𝔡 := idealDiv_spec hd
            _ = 𝔡 * (𝔮 * idealDiv (idealDiv 𝔪 𝔡) 𝔮) := by rw [← idealDiv_spec hq_d]
            _ = 𝔡 * 𝔮 * idealDiv (idealDiv 𝔪 𝔡) 𝔮 := by ac_rfl
      simp [hd, hq, hd_q, hq_d, h1, h2]
    · have hq_d : ¬ 𝔮.1 ∣ (idealDiv 𝔪 𝔡).1 := by
        rwa [← hqm, mul_comm, ← idealDiv_spec hd]
      have h1 : idealDiv (𝔪 * 𝔮) 𝔡 = idealDiv 𝔪 𝔡 * 𝔮 :=
        mc (by rw [← idealDiv_spec (hdm.mpr hd), ← mul_assoc, ← idealDiv_spec hd])
      simp [hd, hq, hq_d, h1]
    · have hd_q : ¬ 𝔡.1 ∣ (idealDiv 𝔪 𝔮).1 := by
        rwa [← hdm, mul_comm, ← idealDiv_spec hq]
      simp [hd, hq, hd_q]
    · simp [hd, hq]
  · simp only [heckeQ, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.const,
      mul_right_comm _ _ (NarrowClassGroup.mk0 𝔡)]

/-- `smoothTQ` commutes with `heckeQ` at every prime `𝔮 ∉ T` on full `q`-expansions. -/
theorem smoothTQ_heckeQ_comm {A : Type*} [CommRing A] (k : ℤ) {𝔠 𝔫 : (Ideal (𝓞 F))⁰}
    (ψ₀ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hT : ∀ v ∈ T, v.asIdeal ≠ 𝔮.1) (c : QExpansion F A) :
    heckeQ k 𝔫 ψ 𝔮 (smoothTQ k ψ₀ T c) = smoothTQ k ψ₀ T (heckeQ k 𝔫 ψ 𝔮 c) := by
  simp only [smoothTQ, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun S hS ↦ congrArg (smoothCoeff k ψ₀ S • ·) ?_
  refine levelRaiseQ_heckeQ_comm k ψ h𝔮 (fun hd ↦ ?_) c
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨𝔮.1, h𝔮, by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2⟩
  exact hT v (Finset.mem_powerset.mp hS (prime_dvd_prodIdeal_iff.mp hd)) rfl

theorem K1_antitone_of_dvd {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h : 𝔫₁.1 ∣ 𝔫₂.1) :
    K1 𝔫₂ ≤ K1 𝔫₁ := by
  intro g hg
  rw [K1, IsDedekindDomain.FiniteAdeleRing.mem_level1_iff] at hg ⊢
  have hle : 𝔫₂.1 ≤ 𝔫₁.1 := Ideal.le_of_dvd h
  exact ⟨hg.1, hg.2.1,
    IsDedekindDomain.FiniteAdeleRing.completedIdeal_mono F hle hg.2.2.1,
    IsDedekindDomain.FiniteAdeleRing.completedIdeal_mono F hle hg.2.2.2⟩

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Unsmoothed Eisenstein series existence predicate for each `WkVariant`. -/
def HasEisensteinVariant (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) :
    WkVariant → Prop
  | .one  => HasEisensteinSeries P k 𝔠 1 ψ 1
  | .oneP => HasEisensteinSeries P k 𝔠 (prodIdeal P_dep) ψ 1
  | .psiP => HasEisensteinSeries P k (𝔠 * prodIdeal P_dep) 1
      (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 1
  | .dual => HasEisensteinSeries P k 1 𝔠 1 ψ

/-- Unsmoothed analytic Eisenstein series attached to each `WkVariant`. -/
def eisensteinVariant (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) :
    WkVariant → AdelicFn F
  | .one  => eisensteinSeries P k 𝔠 1 ψ 1
  | .oneP => eisensteinSeries P k 𝔠 (prodIdeal P_dep) ψ 1
  | .psiP => eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1
      (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 1
  | .dual => eisensteinSeries P k 1 𝔠 1 ψ

/-- The analytic modified Eisenstein series `W_k` for each `WkVariant` (DK Def 8.2). -/
def analyticWk (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (v : WkVariant) : AdelicFn F :=
  analyticW k ψ T (eisensteinVariant P k 𝔠 P_dep ψ v)

/-! ### Level monotonicity, modularity, and `q`-expansion of `analyticW` and `analyticWk` -/

theorem ModularFormsChar_mono_level {k : ℤ} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h : 𝔫₁.1 ∣ 𝔫₂.1)
    (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    ModularFormsChar k 𝔫₁ χ ≤
      ModularFormsChar k 𝔫₂
        (χ.comp (classMap (Modulus.dvd_iff.mpr ⟨h, Finset.Subset.refl _⟩))) := by
  intro f hf
  simp only [ModularFormsChar, Submodule.mem_inf, Submodule.mem_iInf] at hf ⊢
  refine ⟨ModularForms_antitone k (K1_antitone_of_dvd h) hf.1, fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero]
  let hdiv : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂ :=
    Modulus.dvd_iff.mpr ⟨h, Finset.Subset.refl _⟩
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫₁) :=
    TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdiv) 𝔞
  have hfd := hf.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfd
  rw [diamond, diamond_eq_rightTranslate_scalarGL 𝔞'
      (by rw [toFractionalIdeal_primeToIdele 𝔫₂ 𝔞]; simp [𝔞',
        TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫₂ 𝔞 (dvd_trans hv h)) hf.1,
    hfd]
  simp [classMap_rayClassMk, 𝔞']

theorem analyticW_mem {k : ℤ} {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    analyticW k ψ T f ∈ ModularForms k (K1 (𝔫 * prodIdeal T)) := by
  simp only [analyticW, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  have hdvd : (𝔫 * prodIdeal S).1 ∣ (𝔫 * prodIdeal T).1 :=
    mul_dvd_mul_left 𝔫.1 (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS))
  exact ModularForms_antitone k (K1_antitone_of_dvd hdvd) (levelRaise_mem hf)

theorem analyticW_mem_char {k : ℤ} {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    analyticW k ψ T f ∈
      ModularFormsChar k (𝔫 * prodIdeal T)
        (χ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 (prodIdeal T)))) := by
  simp only [analyticW, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  have hdvd : (𝔫 * prodIdeal S).1 ∣ (𝔫 * prodIdeal T).1 :=
    mul_dvd_mul_left 𝔫.1 (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS))
  have hmem := ModularFormsChar_mono_level hdvd _ (levelRaise_mem_char (𝔮 := prodIdeal S) hf)
  rwa [MonoidHom.comp_assoc, classMap_comp_classMap] at hmem

theorem qExp_analyticW (P : PolarizationData F) {k : ℤ} {𝔠 𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    qExp P k (analyticW k ψ T f) = smoothTQ k ψ T (qExp P k f) := by
  let g : Finset (HeightOneSpectrum (𝓞 F)) → holomorphicSubmodule (F := F) := fun S ↦
    ⟨levelRaise k (prodIdeal S) f, ModularForms_le_holomorphic k _ (levelRaise_mem hf)⟩
  have hval : analyticW k ψ T f = (∑ S ∈ T.powerset, smoothCoeff k ψ S • g S).1 := by
    simp [analyticW, g]
  rw [hval]
  change qExpLinear P k (∑ S ∈ T.powerset, smoothCoeff k ψ S • g S) = _
  simp only [map_sum, map_smul, smoothTQ, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (smoothCoeff k ψ S • ·) ?_
  exact qExp_levelRaise P hf

theorem analyticWk_mem_char (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (v : WkVariant) (h : HasEisensteinVariant P k 𝔠 P_dep ψ v) :
    analyticWk P k 𝔠 T P_dep ψ v ∈
      ModularFormsChar k (wkLevel 𝔠 T P_dep v) (wkChar 𝔠 T P_dep v ψ) := by
  cases v with
  | one =>
    have hf := ModularFormsChar_mono_level (𝔫₂ := wkLevel 𝔠 T P_dep .one) (by simp [wkLevel]) _
      (analyticW_mem_char ψ T (eisensteinSeries_mem P k 𝔠 1 ψ 1 h))
    dsimp [analyticWk, eisensteinVariant]
    convert hf using 2; ext x; simp [inducedProdChar, wkChar]
  | oneP =>
    have hf := ModularFormsChar_mono_level (𝔫₂ := wkLevel 𝔠 T P_dep .oneP)
      (by rw [wkLevel, mul_right_comm]) _
      (analyticW_mem_char ψ T (eisensteinSeries_mem P k 𝔠 (prodIdeal P_dep) ψ 1 h))
    dsimp [analyticWk, eisensteinVariant]
    convert hf using 2; ext x; simp [inducedProdChar, wkChar]
  | psiP =>
    have hf := ModularFormsChar_mono_level (𝔫₂ := wkLevel 𝔠 T P_dep .psiP)
      (by simp [wkLevel, mul_right_comm]) _
      (analyticW_mem_char ψ T (eisensteinSeries_mem P k (𝔠 * prodIdeal P_dep) 1
        (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 1 h))
    dsimp [analyticWk, eisensteinVariant]
    convert hf using 2; ext x; simp [inducedProdChar, wkChar]
  | dual =>
    have hf := ModularFormsChar_mono_level (𝔫₂ := wkLevel 𝔠 T P_dep .dual) (by simp [wkLevel]) _
      (analyticW_mem_char ψ T (eisensteinSeries_mem P k 1 𝔠 1 ψ h))
    dsimp [analyticWk, eisensteinVariant]
    convert hf using 2; ext x; simp [inducedProdChar, wkChar]

omit [IsTotallyReal F] in
private theorem charOnIdeal_one_nz {A : Type*} [CommRing A] (𝔞 : (Ideal (𝓞 F))⁰) :
    charOnIdeal (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* Aˣ) 𝔞.1 = 1 := by
  classical
  have ha : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
      ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2, fun v hv ↦ by
        have h1 := (Modulus.mem_support_iff (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) v).mp hv
        exact absurd (top_le_iff.mp (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using h1)))
          v.isPrime.ne_top⟩)
  simp [charOnIdeal, ha]

omit [IsTotallyReal F] in
private theorem charOnIdeal_one_prodIdeal {A : Type*} [CommRing A]
    (P_dep : Finset (HeightOneSpectrum (𝓞 F))) (𝔞 : (Ideal (𝓞 F))⁰) :
    charOnIdeal (1 : NarrowRayClassGroup (prodIdeal P_dep) →* Aˣ) 𝔞.1 =
      charDeplete P_dep (fun _ ↦ 1) 𝔞.1 := by
  classical
  by_cases h : ∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔞.1
  · have ha : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus (prodIdeal P_dep)) :=
      Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
        ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2, fun v hv ↦
          h v (prime_dvd_prodIdeal_iff.mp
            ((Modulus.mem_support_iff (narrowRayModulus (prodIdeal P_dep)) v).mp hv))⟩)
    simp only [charOnIdeal, charDeplete, ha, ↓reduceDIte, MonoidHom.one_apply, Units.val_one]
    split_ifs <;> rfl
  · push Not at h
    obtain ⟨v, hv, hva⟩ := h
    rw [charOnIdeal_eq_zero_of_dvd _ (prime_dvd_prodIdeal_iff.mpr hv) hva,
      charDeplete_eq_zero_of_mem hv _ hva]

omit [IsTotallyReal F] in
private theorem charOnIdeal_psiP {A : Type*} [CommRing A] {𝔠 : (Ideal (𝓞 F))⁰}
    (P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (𝔞 : Ideal (𝓞 F)) :
    charOnIdeal (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 𝔞 =
      charDeplete P_dep (charOnIdeal ψ) 𝔞 := by
  classical
  rw [charOnIdeal_comp_classMap]
  by_cases h : ∀ v ∈ P_dep, ¬ v.asIdeal ∣ 𝔞
  · unfold charDeplete
    split_ifs with hs
    · rfl
    · push Not at hs
      obtain ⟨v, hv, hva⟩ := hs
      have hvd : v.asIdeal ∣ (𝔠 * prodIdeal P_dep).1 :=
        (Modulus.mem_support_iff (narrowRayModulus (𝔠 * prodIdeal P_dep)) v).mp hv
      rcases v.isPrime.mul_le.mp (Ideal.le_of_dvd hvd) with hvc | hvp
      · exact (charOnIdeal_eq_zero_of_dvd ψ (Ideal.dvd_iff_le.mpr hvc) hva).symm
      · exact absurd hva (h v (prime_dvd_prodIdeal_iff.mp (Ideal.dvd_iff_le.mpr hvp)))
  · push Not at h
    obtain ⟨v, hv, hva⟩ := h
    have hv' : v ∈ (narrowRayModulus (𝔠 * prodIdeal P_dep)).support :=
      (Modulus.mem_support_iff _ v).mpr (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hv) 𝔠.1)
    rw [charDeplete_eq_zero_of_mem hv' _ hva, charDeplete_eq_zero_of_mem hv _ hva]

omit [IsTotallyReal F] in
private theorem eisSum_congr_nz {A : Type*} [CommRing A] (k : ℤ)
    {f₁ g₁ f₂ g₂ : Ideal (𝓞 F) → A} (h₁ : ∀ 𝔞 : (Ideal (𝓞 F))⁰, f₁ 𝔞.1 = g₁ 𝔞.1)
    (h₂ : ∀ 𝔞 : (Ideal (𝓞 F))⁰, f₂ 𝔞.1 = g₂ 𝔞.1) (𝔪 : (Ideal (𝓞 F))⁰) :
    eisSum k f₁ f₂ 𝔪 = eisSum k g₁ g₂ 𝔪 :=
  Finset.sum_congr rfl fun 𝔯 _ ↦ by rw [h₁ (idealDiv 𝔪 𝔯), h₂ 𝔯]

theorem qExp_coeff_analyticWk (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (v : WkVariant) (h : HasEisensteinVariant P k 𝔠 P_dep ψ v) :
    (qExp P k (analyticWk P k 𝔠 T P_dep ψ v)).coeff = wkCoeff k 𝔠 T P_dep ψ v := by
  ext 𝔪
  cases v with
  | one =>
    rw [analyticWk, eisensteinVariant,
      qExp_analyticW P ψ T (ModularFormsChar_le k _ _ (eisensteinSeries_mem P k 𝔠 1 ψ 1 h)),
      smoothTQ_coeff, qExp_coeff_eisensteinSeries P k 𝔠 1 ψ 1 h]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> [congr 1; rfl]
    exact eisSum_congr_nz k (fun _ ↦ (charDeplete_empty _ _).symm)
      (fun 𝔞 ↦ (charOnIdeal_one_nz 𝔞).trans (charDeplete_empty (fun _ ↦ (1 : ℂ)) 𝔞.1).symm) _
  | oneP =>
    rw [analyticWk, eisensteinVariant,
      qExp_analyticW P ψ T (ModularFormsChar_le k _ _
        (eisensteinSeries_mem P k 𝔠 (prodIdeal P_dep) ψ 1 h)),
      smoothTQ_coeff, qExp_coeff_eisensteinSeries P k 𝔠 (prodIdeal P_dep) ψ 1 h]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> [congr 1; rfl]
    exact eisSum_congr_nz k (fun _ ↦ (charDeplete_empty _ _).symm)
      (charOnIdeal_one_prodIdeal P_dep) _
  | psiP =>
    rw [analyticWk, eisensteinVariant,
      qExp_analyticW P ψ T (ModularFormsChar_le k _ _ (eisensteinSeries_mem P k
        (𝔠 * prodIdeal P_dep) 1
        (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 1 h)),
      smoothTQ_coeff, qExp_coeff_eisensteinSeries P k (𝔠 * prodIdeal P_dep) 1
        (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 1 h]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> [congr 1; rfl]
    exact eisSum_congr_nz k (fun 𝔞 ↦ charOnIdeal_psiP P_dep ψ 𝔞.1)
      (fun 𝔞 ↦ (charOnIdeal_one_nz 𝔞).trans (charDeplete_empty (fun _ ↦ (1 : ℂ)) 𝔞.1).symm) _
  | dual =>
    rw [analyticWk, eisensteinVariant,
      qExp_analyticW P ψ T (ModularFormsChar_le k _ _ (eisensteinSeries_mem P k 1 𝔠 1 ψ h)),
      smoothTQ_coeff, qExp_coeff_eisensteinSeries P k 1 𝔠 1 ψ h]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> [congr 1; rfl]
    exact eisSum_congr_nz k charOnIdeal_one_nz (fun _ ↦ rfl) _

end TotallyReal

end Lib.HilbertModularForms
