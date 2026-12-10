module

public import Lib.HilbertModularForms.Newforms.LocalUnipotentInvariance
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Hecke.Stabilization
import Lib.HilbertModularForms.Newforms.LocalDichotomy
import Mathlib.Tactic.TypeStar

/-!
# Coprime filter and `SupportAwayFromLevel`

Defines `coprimeFilter k 𝔫 𝔮 f := f - levelRaise k 𝔮 (heckeU k (𝔫 * 𝔮) 𝔮 f)` which kills all
Fourier coefficients at multiples of `𝔮` and preserves coefficients coprime to `𝔮`, together with
its iterated version `exists_iterCoprimeFilter` over a finite set of primes.

Also proves `SupportAwayFromLevel` (`eq_zero_of_isSupportedOnDvd_of_not_dvd` and
`qExp_coeff_eq_zero_drop_good_prime`) using `finiteDimensional_cuspFormsChar` (linear independence
of `{V_{𝔮^j} g}` inside the finite-dimensional space `CuspFormsChar k 𝔫 χ`), avoiding the 1-cusp
Sturm bound when `Cl⁺(F) ≠ 1`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### Coprime filter definitions -/

/-- Single-prime coprime filter `f ↦ f - levelRaise k 𝔮 (U_𝔮 f)` at level `𝔫 * 𝔮`, killing all
Fourier coefficients indexed by multiples of `𝔮`. -/
def coprimeFilter (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  LinearMap.id - (levelRaise k 𝔮).comp (heckeU k (𝔫 * 𝔮) 𝔮)

/-- Squarefree product `∏_{𝔮 ∈ M} 𝔮` in `(Ideal (𝓞 F))⁰`. -/
def idealFinsetProd (M : Finset (HeightOneSpectrum (𝓞 F))) : (Ideal (𝓞 F))⁰ :=
  ∏ 𝔮 ∈ M, primeIdeal0 𝔮

/-! ### Properties of `coprimeFilter` -/

private theorem cuspFormsChar_mono_level {k : ℤ} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (h : 𝔫₁.1 ∣ 𝔫₂.1) (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    CuspFormsChar (F := F) k 𝔫₁ χ ≤ CuspFormsChar k 𝔫₂ (χ.comp (narrowClassMap h)) := fun f hf ↦ by
  refine ⟨⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h)) hf.1.1,
    (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hf.2⟩
  let hdiv : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂ := Modulus.dvd_iff.mpr ⟨h, Finset.Subset.refl _⟩
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫₁) :=
    TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdiv) 𝔞
  have hfd := (Submodule.mem_iInf _).1 hf.1.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfd ⊢
  change diamond 𝔫₂ 𝔞 f = _
  rw [diamond, diamond_eq_rightTranslate_scalarGL 𝔞'
    (by rw [toFractionalIdeal_primeToIdele 𝔫₂ 𝔞]
        simp [𝔞', TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
    (fun v hv ↦ primeToIdele_apply_eq_one 𝔫₂ 𝔞 (dvd_trans hv h)) hf.1.1, hfd]
  simp [narrowClassMap, classMap_rayClassMk, 𝔞']

theorem CuspFormsChar_le_mul {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    CuspFormsChar (F := F) k 𝔫 χ ≤
      CuspFormsChar k (𝔫 * 𝔡) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1))) :=
  cuspFormsChar_mono_level (dvd_mul_right 𝔫.1 𝔡.1) χ

theorem coprimeFilter_mem_CuspFormsChar {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    coprimeFilter k 𝔫 𝔮 f ∈
      CuspFormsChar k (𝔫 * (𝔮 * 𝔮))
        (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (𝔮 * 𝔮).1))) := by
  have hu := heckeU_mem_CuspFormsChar (𝔮 := 𝔮) (CuspFormsChar_le_mul (𝔡 := 𝔮) χ hf)
  have hlr : levelRaise k 𝔮 (heckeU k (𝔫 * 𝔮) 𝔮 f) ∈ CuspFormsChar k ((𝔫 * 𝔮) * 𝔮) _ :=
    ⟨levelRaise_mem_char hu.1, (levelRaise_mem_CuspForms ⟨hu.1.1, hu.2⟩).2⟩
  have hlr' := cuspFormsChar_mono_level (by rw [mul_assoc]) _ hlr
  simp only [narrowClassMap, MonoidHom.comp_assoc, classMap_comp_classMap] at hlr'
  exact Submodule.sub_mem _ (CuspFormsChar_le_mul (𝔡 := 𝔮 * 𝔮) χ hf) hlr'

theorem qExp_coeff_coprimeFilter (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ) (𝔪 : (Ideal (𝓞 F))⁰) :
    (qExp P k (coprimeFilter k 𝔫 (primeIdeal0 𝔮) f)).coeff 𝔪 =
      open Classical in if 𝔮.asIdeal ∣ 𝔪.1 then 0 else (qExp P k f).coeff 𝔪 := by
  classical
  let _ := hk
  have hf' := (CuspFormsChar_le_CuspForms _ _ _ (CuspFormsChar_le_mul (𝔡 := primeIdeal0 𝔮) χ hf)).1
  have hu := heckeU_mem_ModularForms (𝔮 := primeIdeal0 𝔮) hf'
  have hsub : qExp P k (f - levelRaise k (primeIdeal0 𝔮) (heckeU k (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔮) f)) =
      qExp P k f - qExp P k (levelRaise k (primeIdeal0 𝔮) (heckeU k (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔮) f)) :=
    (qExpLinear P k).map_sub ⟨f, ModularForms_le_holomorphic k _ hf'⟩
      ⟨_, ModularForms_le_holomorphic k _ (levelRaise_mem hu)⟩
  change (qExp P k (f - levelRaise k (primeIdeal0 𝔮) (heckeU k (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔮) f))).coeff 𝔪 = _
  rw [hsub, qExp_levelRaise P hu, qExp_heckeU_of_dvd P 𝔮.isPrime (dvd_mul_left _ 𝔫.1) hf']
  by_cases hdvd : 𝔮.asIdeal ∣ 𝔪.1
  · have hm : idealDiv 𝔪 (primeIdeal0 𝔮) * primeIdeal0 𝔮 = 𝔪 :=
      (mul_comm _ _).trans (idealDiv_spec hdvd).symm
    simp [QExpansion.coeff, levelRaiseQ, hdvd, hm]
  · simp [QExpansion.coeff, levelRaiseQ, hdvd]

/-- Iterated coprime filter over a finite set of primes `M`: produces `h ∈ S_k(𝔫 · L², χ')` whose
`q`-expansion agrees with `f` on ideals coprime to `M` and vanishes elsewhere, and writes `f - h`
as a sum of `levelRaise 𝔮` terms for `𝔮 ∈ M`. -/
theorem exists_iterCoprimeFilter (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} (M : Finset (HeightOneSpectrum (𝓞 F)))
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    let L := idealFinsetProd M
    ∃ (h : AdelicFn F) (g : M → AdelicFn F),
      h ∈ CuspFormsChar k (𝔫 * (L * L))
        (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (L * L).1))) ∧
      (∀ 𝔮 : M, g 𝔮 ∈ CuspForms k (K1 (𝔫 * (L * L)))) ∧
      f = h + ∑ 𝔮 : M, levelRaise k (primeIdeal0 𝔮.1) (g 𝔮) ∧
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, (qExp P k h).coeff 𝔪 =
        open Classical in if ∀ 𝔮 ∈ M, ¬ 𝔮.asIdeal ∣ 𝔪.1 then (qExp P k f).coeff 𝔪 else 0) := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    refine ⟨f, fun 𝔮 ↦ (Finset.notMem_empty 𝔮.1 𝔮.2).elim, CuspFormsChar_le_mul (𝔡 := 1 * 1) χ hf,
      fun 𝔮 ↦ (Finset.notMem_empty 𝔮.1 𝔮.2).elim, by simp, by simp⟩
  | @insert 𝔮₀ M h𝔮₀ ih =>
    obtain ⟨h', g', hh', hg', hf_eq', hq'⟩ := ih
    let L' := idealFinsetProd M; let L := idealFinsetProd (insert 𝔮₀ M); let 𝔮₀' := primeIdeal0 𝔮₀
    have hL : L = 𝔮₀' * L' := Finset.prod_insert h𝔮₀
    have hLL : (𝔫 * (L' * L')) * (𝔮₀' * 𝔮₀') = 𝔫 * (L * L) := by rw [hL]; ac_rfl
    let h := coprimeFilter k (𝔫 * (L' * L')) 𝔮₀' h'
    let u₀ := heckeU k ((𝔫 * (L' * L')) * 𝔮₀') 𝔮₀' h'
    let g : ↥(insert 𝔮₀ M) → AdelicFn F := fun v ↦
      if hv : v.1 = 𝔮₀ then u₀ else g' ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩
    have hh_mem : h ∈ CuspFormsChar k (𝔫 * (L * L))
        (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (L * L).1))) := by
      have hc := cuspFormsChar_mono_level (by rw [hLL]) _ (coprimeFilter_mem_CuspFormsChar hh')
      simpa only [narrowClassMap, MonoidHom.comp_assoc, classMap_comp_classMap] using hc
    have hg_mem : ∀ v : ↥(insert 𝔮₀ M), g v ∈ CuspForms k (K1 (𝔫 * (L * L))) := fun v ↦ by
      dsimp only [g]; split_ifs with hv
      · have hu₀ := CuspFormsChar_le_CuspForms _ _ _
          (heckeU_mem_CuspFormsChar (𝔮 := 𝔮₀') (CuspFormsChar_le_mul (𝔡 := 𝔮₀') _ hh'))
        have hdvd : ((𝔫 * (L' * L')) * 𝔮₀').1 ∣ (𝔫 * (L * L)).1 := by
          rw [← hLL]; exact ⟨𝔮₀'.1, by simp [Submonoid.coe_mul, mul_assoc]⟩
        exact ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd hdvd)) hu₀.1, hu₀.2⟩
      · have hg'v := hg' ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩
        have hdvd : (𝔫 * (L' * L')).1 ∣ (𝔫 * (L * L)).1 := by rw [← hLL]; exact dvd_mul_right _ _
        exact ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd hdvd)) hg'v.1, hg'v.2⟩
    have hsum_eq : ∑ v : ↥(insert 𝔮₀ M), levelRaise k (primeIdeal0 v.1) (g v) =
        levelRaise k 𝔮₀' u₀ + ∑ v : ↥M, levelRaise k (primeIdeal0 v.1) (g' v) := by
      let Ffn : HeightOneSpectrum (𝓞 F) → AdelicFn F := fun x ↦
        if x = 𝔮₀ then levelRaise k 𝔮₀' u₀
        else if hx : x ∈ M then levelRaise k (primeIdeal0 x) (g' ⟨x, hx⟩) else 0
      have h1 : ∀ v : ↥(insert 𝔮₀ M), levelRaise k (primeIdeal0 v.1) (g v) = Ffn v.1 := fun v ↦ by
        dsimp only [g, Ffn]; split_ifs with hv hm
        · rw [hv]
        · rfl
        · exact absurd ((Finset.mem_insert.mp v.2).resolve_left hv) hm
      have h2 : ∀ v : ↥M, levelRaise k (primeIdeal0 v.1) (g' v) = Ffn v.1 := fun v ↦ by
        simp [Ffn, show v.1 ≠ 𝔮₀ from fun e ↦ h𝔮₀ (e ▸ v.2), v.2]
      simp_rw [h1, h2]
      rw [Finset.sum_coe_sort (insert 𝔮₀ M) Ffn, Finset.sum_insert h𝔮₀, Finset.sum_coe_sort M Ffn]
      simp [Ffn]
    refine ⟨h, g, hh_mem, hg_mem, ?_, fun 𝔪 ↦ ?_⟩
    · rw [hf_eq', hsum_eq, show h' = h + levelRaise k 𝔮₀' u₀ from by
        dsimp only [h, u₀, coprimeFilter]; simp [sub_add_cancel]]
      abel
    · change (qExp P k (coprimeFilter k (𝔫 * (L' * L')) 𝔮₀' h')).coeff 𝔪 = _
      rw [qExp_coeff_coprimeFilter P hk 𝔮₀ hh' 𝔪, hq' 𝔪]
      by_cases hdvd : 𝔮₀.asIdeal ∣ 𝔪.1 <;> simp [hdvd]

/-! ### `SupportAwayFromLevel` via `finiteDimensional_cuspFormsChar` -/

/-- Step lemma for `SupportAwayFromLevel`: for `𝔮 ∤ 𝔫`, if `f, g ∈ S_k(𝔫, χ)` satisfy
`f = levelRaise k 𝔮 g`, then `levelRaise k 𝔮 f ∈ S_k(𝔫, χ)` via `T_𝔮 f - g`. -/
theorem levelRaise_mem_CuspFormsChar_of_eq_levelRaise (P : PolarizationData F) {k : ℤ}
    (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {𝔮 : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f g : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) (hg : g ∈ CuspFormsChar k 𝔫 χ)
    (hfg : f = levelRaise k (primeIdeal0 𝔮) g) :
    levelRaise k (primeIdeal0 𝔮) f ∈ CuspFormsChar k 𝔫 χ := by
  let 𝔮₀ := primeIdeal0 𝔮
  let c : ℂ := charOnIdeal χ 𝔮₀.1 * (Ideal.absNorm 𝔮₀.1 : ℂ) ^ (k - 1).toNat
  have hchar_ne : charOnIdeal χ 𝔮₀.1 ≠ 0 := by
    simp only [charOnIdeal]; split_ifs with hm
    · exact Units.ne_zero _
    · exact absurd (mem_integralIdealsPrimeTo_of_not_dvd (𝔫 := 𝔫) (𝔮 := 𝔮₀) 𝔮.isPrime hndvd) hm
  have hc_ne : c ≠ 0 := mul_ne_zero hchar_ne (pow_ne_zero _ (by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮₀.2)))
  have hT_mem : heckeT k 𝔫 𝔮₀ f - g ∈ CuspFormsChar k 𝔫 χ :=
    Submodule.sub_mem _ (heckeT_mem_CuspFormsChar hf) hg
  have hT_mod := (CuspFormsChar_le_CuspForms _ _ _ (CuspFormsChar_le_mul (𝔡 := 𝔮₀) χ hT_mem)).1
  have hq_T : qExp P k (heckeT k 𝔫 𝔮₀ f - g) = qExp P k (heckeT k 𝔫 𝔮₀ f) - qExp P k g :=
    (qExpLinear P k).map_sub ⟨_, ModularForms_le_holomorphic k _ (heckeT_mem_ModularForms hf.1.1)⟩
      ⟨_, ModularForms_le_holomorphic k _ hg.1.1⟩
  have hq_R : qExp P k (c • levelRaise k 𝔮₀ f) = c • levelRaiseQ 𝔮₀ (qExp P k f) :=
    ((qExpLinear P k).map_smul c ⟨levelRaise k 𝔮₀ f,
      ModularForms_le_holomorphic k _ (levelRaise_mem hf.1.1)⟩).trans
      (congrArg (c • ·) (qExp_levelRaise P hf.1.1))
  have hq_eq : qExp P k (heckeT k 𝔫 𝔮₀ f - g) = qExp P k (c • levelRaise k 𝔮₀ f) := by
    rw [hq_T, hq_R, qExp_heckeT P hk 𝔮.isPrime hf.1,
      heckeQ_eq_heckeQ_mul_add_levelRaiseQ k (𝔭 := 𝔮₀) 𝔮.isPrime χ (qExp P k f),
      show heckeQ k (𝔫 * 𝔮₀) (χ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮₀))) 𝔮₀
          (qExp P k f) = qExp P k g from by
        rw [hfg, qExp_levelRaise P hg.1.1]
        exact heckeQ_levelRaiseQ_self k 𝔮.isPrime (dvd_mul_left 𝔮₀.1 𝔫.1) _ (qExp P k g)]
    abel
  have heq := qExp_injOn P k (𝔫 * 𝔮₀) hT_mod (Submodule.smul_mem _ c (levelRaise_mem hf.1.1)) hq_eq
  rw [show levelRaise k 𝔮₀ f = c⁻¹ • (heckeT k 𝔫 𝔮₀ f - g) by
    rw [heq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]]
  exact Submodule.smul_mem _ c⁻¹ hT_mem

private theorem exists_min_adic_coeff_of_ne_zero (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔫 χ) (hg0 : g ≠ 0) :
    ∃ (m₀ : ℕ) (𝔪₀ : (Ideal (𝓞 F))⁰),
      (qExp P k g).coeff 𝔪₀ ≠ 0 ∧ ¬ ((primeIdeal0 𝔮) ^ (m₀ + 1)).1 ∣ 𝔪₀.1 ∧
      ∀ 𝔪 : (Ideal (𝓞 F))⁰, (qExp P k g).coeff 𝔪 ≠ 0 → ((primeIdeal0 𝔮) ^ m₀).1 ∣ 𝔪.1 := by
  classical
  have hq0 : qExp P k g ≠ 0 := fun h ↦ hg0 <|
    qExp_injOn P k 𝔫 hg.1.1 (ModularForms k (K1 𝔫)).zero_mem (h.trans ((qExpLinear P k).map_zero).symm)
  obtain ⟨𝔪₁, h𝔪₁⟩ : ∃ 𝔪₁ : (Ideal (𝓞 F))⁰, (qExp P k g).coeff 𝔪₁ ≠ 0 := by
    by_contra! hall
    exact hq0 (Prod.ext (funext hall) (funext fun cl ↦
      qExp_const_eq_zero_of_mem_CuspForms P (CuspFormsChar_le_CuspForms k 𝔫 χ hg) cl))
  let 𝔮₀ := primeIdeal0 𝔮
  have hq_gt : 1 < Ideal.absNorm 𝔮₀.1 := by
    have h0 : Ideal.absNorm 𝔮₀.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮₀.2)
    have h1 : Ideal.absNorm 𝔮₀.1 ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr 𝔮.isPrime.ne_top
    omega
  have hex : ∃ n : ℕ, ∃ 𝔪 : (Ideal (𝓞 F))⁰,
      (qExp P k g).coeff 𝔪 ≠ 0 ∧ ¬ (𝔮₀ ^ (n + 1)).1 ∣ 𝔪.1 := by
    refine ⟨Ideal.absNorm 𝔪₁.1, 𝔪₁, h𝔪₁, fun hdvd ↦ ?_⟩
    have hle : (Ideal.absNorm 𝔮₀.1) ^ (Ideal.absNorm 𝔪₁.1 + 1) ≤ Ideal.absNorm 𝔪₁.1 := by
      have hdiv := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
      simp only [SubmonoidClass.coe_pow, map_pow] at hdiv
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪₁.2))) hdiv
    exact absurd hle ((Nat.lt_pow_self hq_gt).trans
      (Nat.pow_lt_pow_right hq_gt (Nat.lt_succ_self _))).not_ge
  obtain ⟨𝔪₀, h𝔪₀_ne, h𝔪₀_ndvd⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, 𝔪₀, h𝔪₀_ne, h𝔪₀_ndvd, fun 𝔪 h𝔪 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hm₀ | hm₀
  · rw [hm₀]; simp
  · have hlt := Nat.find_min hex (Nat.sub_lt hm₀ Nat.one_pos)
    push Not at hlt
    have hmem := hlt 𝔪 h𝔪
    rwa [Nat.sub_add_cancel hm₀] at hmem

/-- Finite-dimensionality kill (Audit A Gap 4): if `g ∈ S_k(𝔫, χ)` has `levelRaise k (𝔮^j) g ∈
S_k(𝔫, χ)` for every `j : ℕ`, then `g = 0` (the forms `{V_{𝔮^j} g}` have strictly increasing
minimal `𝔮`-adic support, contradicting `finiteDimensional_cuspFormsChar`). -/
theorem eq_zero_of_forall_levelRaise_pow_mem (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔫 χ)
    (hpow : ∀ j : ℕ, levelRaise k ((primeIdeal0 𝔮) ^ j) g ∈ CuspFormsChar k 𝔫 χ) :
    g = 0 := by
  by_contra hg0
  let 𝔮₀ := primeIdeal0 𝔮
  obtain ⟨m₀, 𝔪₀, h𝔪₀_ne, h𝔪₀_ndvd, hmin⟩ := exists_min_adic_coeff_of_ne_zero P 𝔮 hg hg0
  let V := CuspFormsChar (F := F) k 𝔫 χ; let d := Module.finrank ℂ V
  let v : Fin (d + 1) → V := fun j ↦ ⟨levelRaise k (𝔮₀ ^ j.1) g, hpow j.1⟩
  have hli : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    by_contra! hne; obtain ⟨j₀, hj₀⟩ := hne
    let ex : ∃ n : ℕ, ∃ hn : n < d + 1, c ⟨n, hn⟩ ≠ 0 := ⟨j₀.1, j₀.2, hj₀⟩
    classical
    let n₀ := Nat.find ex; obtain ⟨hn₀, hcn₀⟩ := Nat.find_spec ex
    let w : Fin (d + 1) → holomorphicSubmodule (F := F) := fun j ↦
      ⟨(v j).1, ModularForms_le_holomorphic k _ (hpow j.1).1.1⟩
    have hq_sum : ∑ j : Fin (d + 1), c j • qExp P k (v j).1 = 0 := by
      have hmap := congrArg (qExpLinear P k) (Subtype.ext (by
        simpa using congrArg Subtype.val hc) : ∑ j : Fin (d + 1), c j • w j = 0)
      rw [map_sum, (qExpLinear P k).map_zero] at hmap; simp_rw [map_smul] at hmap; exact hmap
    have hcoeff0 : ∑ j : Fin (d + 1), c j * (qExp P k (v j).1).coeff (𝔪₀ * 𝔮₀ ^ n₀) = 0 := by
      simpa [QExpansion.coeff, Prod.fst_sum, Finset.sum_apply] using
        congrArg (fun q : QExpansion F ℂ ↦ q.coeff (𝔪₀ * 𝔮₀ ^ n₀)) hq_sum
    have hterm : ∀ j : Fin (d + 1), j.1 ≠ n₀ →
        c j * (qExp P k (v j).1).coeff (𝔪₀ * 𝔮₀ ^ n₀) = 0 := fun j hj ↦ by
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · simp [not_not.mp fun h0 ↦ Nat.find_min ex hlt ⟨j.2, h0⟩]
      · have hqj : (qExp P k (v j).1).coeff (𝔪₀ * 𝔮₀ ^ n₀) = 0 := by
          change (qExp P k (levelRaise k (𝔮₀ ^ j.1) g)).coeff (𝔪₀ * 𝔮₀ ^ n₀) = 0
          rw [qExp_levelRaise P hg.1.1]
          simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
          split_ifs with hdvd
          · by_contra hne_c
            obtain ⟨𝔟, h𝔟⟩ := hmin (idealDiv (𝔪₀ * 𝔮₀ ^ n₀) (𝔮₀ ^ j.1)) hne_c
            have hid := congrArg Subtype.val (idealDiv_spec hdvd)
            simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow] at hid h𝔟
            rw [h𝔟, ← mul_assoc] at hid
            have hde : 𝔮₀.1 ^ j.1 * 𝔮₀.1 ^ m₀ =
                𝔮₀.1 ^ (m₀ + 1) * 𝔮₀.1 ^ (j.1 - (n₀ + 1)) * 𝔮₀.1 ^ n₀ := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            rw [hde, show 𝔮₀.1 ^ (m₀ + 1) * 𝔮₀.1 ^ (j.1 - (n₀ + 1)) * 𝔮₀.1 ^ n₀ * 𝔟 =
              (𝔮₀.1 ^ (m₀ + 1) * (𝔮₀.1 ^ (j.1 - (n₀ + 1)) * 𝔟)) * 𝔮₀.1 ^ n₀ by ac_rfl] at hid
            have hnz : 𝔮₀.1 ^ n₀ ≠ ⊥ := by
              simpa [SubmonoidClass.coe_pow, Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (𝔮₀ ^ n₀).2
            exact h𝔪₀_ndvd ⟨_, by simpa [𝔮₀, SubmonoidClass.coe_pow] using mul_right_cancel₀ hnz hid⟩
          · rfl
        simp [hqj]
    rw [Finset.sum_eq_single ⟨n₀, hn₀⟩ (fun j _ hj ↦ hterm j (fun h ↦ hj (Fin.ext h)))
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hcoeff0
    have hid : idealDiv (𝔪₀ * 𝔮₀ ^ n₀) (𝔮₀ ^ n₀) = 𝔪₀ := Subtype.ext (mul_left_cancel₀
      (nonZeroDivisors.ne_zero (𝔮₀ ^ n₀).2) ((congrArg Subtype.val (idealDiv_spec
        (show (𝔮₀ ^ n₀).1 ∣ (𝔪₀ * 𝔮₀ ^ n₀).1 from dvd_mul_left _ _))).symm.trans (mul_comm _ _)))
    have hn₀_coeff : (qExp P k (v ⟨n₀, hn₀⟩).1).coeff (𝔪₀ * 𝔮₀ ^ n₀) = (qExp P k g).coeff 𝔪₀ := by
      change (qExp P k (levelRaise k (𝔮₀ ^ n₀) g)).coeff (𝔪₀ * 𝔮₀ ^ n₀) = _
      rw [qExp_levelRaise P hg.1.1]; simp [levelRaiseQ, QExpansion.coeff, hid]
    rw [hn₀_coeff] at hcoeff0; exact (mul_ne_zero hcn₀ h𝔪₀_ne) hcoeff0
  have hcard := hli.fintype_card_le_finrank; simp [d] at hcard

private theorem levelRaise_one (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k 1 f = f := by
  classical
  have hq : levelRaiseQ (1 : (Ideal (𝓞 F))⁰) (qExp P k f) = qExp P k f := by
    ext 𝔞
    · have h1 := idealDiv_spec (show (1 : (Ideal (𝓞 F))⁰).1 ∣ 𝔞.1 from one_dvd _)
      rw [one_mul] at h1
      simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (show (1 : (Ideal (𝓞 F))⁰).1 ∣ 𝔞.1 from one_dvd _) h,
        ← h1]
    · simp [levelRaiseQ, QExpansion.const]
  exact qExp_injOn P k (𝔫 * 1) (levelRaise_mem hf) (by simpa using hf)
    ((qExp_levelRaise P hf).trans hq)

private theorem levelRaise_mul (P : PolarizationData F) {k : ℤ} {𝔫 𝔞 𝔟 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (𝔞 * 𝔟) f = levelRaise k 𝔞 (levelRaise k 𝔟 f) := by
  have hmem₂ : levelRaise k 𝔞 (levelRaise k 𝔟 f) ∈ ModularForms k (K1 (𝔫 * (𝔞 * 𝔟))) := by
    have h := levelRaise_mem (𝔮 := 𝔞) (levelRaise_mem (𝔮 := 𝔟) hf)
    rwa [show (𝔫 * 𝔟) * 𝔞 = 𝔫 * (𝔞 * 𝔟) by ac_rfl] at h
  exact qExp_injOn P k (𝔫 * (𝔞 * 𝔟)) (levelRaise_mem hf) hmem₂ <| by
    rw [qExp_levelRaise P hf, qExp_levelRaise P (levelRaise_mem hf), qExp_levelRaise P hf,
      ← levelRaiseQ_comp]

/-- **Support away from level:** if `𝔮 ∤ 𝔫`, a cusp form `f ∈ S_k(𝔫, χ)` supported on multiples of
`𝔮` is identically zero. -/
theorem eq_zero_of_isSupportedOnDvd_of_not_dvd (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔮 : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔮) f) :
    f = 0 := by
  let g := levelLower k 𝔮 f; let 𝔮₀ := primeIdeal0 𝔮
  obtain ⟨hg, hfg⟩ := levelLower_mem_CuspFormsChar_same_level P 𝔮 hf hsupp
  have hpow2 : ∀ j : ℕ, levelRaise k (𝔮₀ ^ j) g ∈ CuspFormsChar k 𝔫 χ ∧
      levelRaise k (𝔮₀ ^ (j + 1)) g ∈ CuspFormsChar k 𝔫 χ := fun j ↦ by
    induction j with
    | zero => exact ⟨by simpa [pow_zero] using (levelRaise_one P hg.1.1).symm ▸ hg,
        by simpa [pow_one] using hfg ▸ hf⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : levelRaise k (𝔮₀ ^ (j + 2)) g = levelRaise k 𝔮₀ (levelRaise k (𝔮₀ ^ (j + 1)) g) := by
        rw [pow_succ', levelRaise_mul P hg.1.1]
      have hprev : levelRaise k (𝔮₀ ^ (j + 1)) g = levelRaise k 𝔮₀ (levelRaise k (𝔮₀ ^ j) g) := by
        rw [pow_succ', levelRaise_mul P hg.1.1]
      rw [hstep]
      exact levelRaise_mem_CuspFormsChar_of_eq_levelRaise P hk hndvd ih.2 ih.1 hprev
  rw [eq_zero_of_forall_levelRaise_pow_mem P 𝔮 hg fun j ↦ (hpow2 j).1, map_zero] at hfg
  exact hfg

/-- Dropping a good prime `𝔮 ∤ 𝔫` from a coprimality vanishing hypothesis: if `f ∈ S_k(𝔫, χ)`
vanishes at all `𝔪` coprime to `insert 𝔮 M` (where `𝔮 ∤ 𝔫`), then `f` already vanishes at all `𝔪`
coprime to `M`. -/
theorem qExp_coeff_eq_zero_drop_good_prime (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔮 : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1)
    (M : Finset (HeightOneSpectrum (𝓞 F))) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (∀ v : HeightOneSpectrum (𝓞 F), v = 𝔮 ∨ v ∈ M → ¬ v.asIdeal ∣ 𝔪.1) →
      (qExp P k f).coeff 𝔪 = 0)
    (𝔪 : (Ideal (𝓞 F))⁰) (h𝔪 : ∀ v ∈ M, ¬ v.asIdeal ∣ 𝔪.1) :
    (qExp P k f).coeff 𝔪 = 0 := by
  classical
  by_cases hqM : 𝔮 ∈ M
  · exact hvan 𝔪 fun v hv ↦ hv.elim (fun e ↦ e ▸ h𝔪 𝔮 hqM) (h𝔪 v)
  · obtain ⟨h, _, hh, _, _, hq⟩ := exists_iterCoprimeFilter P hk M hf
    let L := idealFinsetProd M
    have hq_L : ¬ 𝔮.asIdeal ∣ L.1 := fun hd ↦ hqM (prime_dvd_prodIdeal_iff.mp hd)
    have hq_ndvd : ¬ 𝔮.asIdeal ∣ (𝔫 * (L * L)).1 := fun hd ↦ by
      simp only [Submonoid.coe_mul, Ideal.dvd_iff_le, 𝔮.isPrime.mul_le] at hd
      rcases hd with h1 | h1 | h1 <;> exact absurd (Ideal.dvd_iff_le.mpr h1)
        (by first | exact hndvd | exact hq_L)
    have hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔮) h := fun 𝔞 h𝔞 ↦ by
      rw [hq 𝔞]; split_ifs with hM
      · exact hvan 𝔞 fun v hv ↦ hv.elim (fun e ↦ e ▸ h𝔞) (hM v)
      · rfl
    have hh0 := eq_zero_of_isSupportedOnDvd_of_not_dvd P hk hq_ndvd hh hsupp
    have hcoeff0 : (qExp P k h).coeff 𝔪 = 0 := by
      rw [hh0]; exact congrArg (fun q : QExpansion F ℂ ↦ q.coeff 𝔪) (qExpLinear P k).map_zero
    rw [hq 𝔪, ite_eq_left_iff.mpr fun hne ↦ absurd h𝔪 hne] at hcoeff0
    exact hcoeff0
