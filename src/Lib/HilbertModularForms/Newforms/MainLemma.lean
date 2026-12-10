module

public import Lib.HilbertModularForms.Newforms.LocalUnipotentInvariance
import Lib.HilbertModularForms.Newforms.Descent
import Lib.HilbertModularForms.Newforms.LocalDichotomy
import Lib.LFunctions.Factorization
import Mathlib.Tactic.TypeStar

/-!
# Miyake–Atkin–Lehner–Li Main Lemma 4.6.8

Assembles the local conductor dichotomy (`LocalDichotomy`), coprime filter (`CoprimeFilter`), and
descent witness (`Descent`) into the inductive Miyake–Atkin–Lehner–Li Main Lemma: any cusp form
`f ∈ S_k(𝔫, χ)` whose Fourier coefficients vanish at all ideals `𝔪` coprime to a finite set `M` of
primes dividing `𝔫` (or coprime to `𝔫` outside any finite exceptional set `S`) lies in
`oldSpace k 𝔫 χ`, and is a sum of level-raised forms `levelRaise k 𝔮 g_𝔮` (`𝔮 ∣ 𝔫`).

Also defines the single-prime old subspace `oldSpaceAt k 𝔫 χ 𝔭` used in cross-level Strong
Multiplicity One.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### `𝔭`-old subspace and inclusions into `CuspFormsChar` -/

/-- The `𝔭`-old subspace `S_k^{\mathrm{old}, 𝔭}(𝔫, χ) ≤ S_k(𝔫, χ)` for a prime `𝔭 ∣ 𝔫`, spanned
by `S_k(𝔫 / 𝔭, χ₀)` and `levelRaise k 𝔭 (S_k(𝔫 / 𝔭, χ₀))` whenever `χ` factors through `𝔫 / 𝔭`. -/
def oldSpaceAt (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : Submodule ℂ (AdelicFn F) :=
  ⨆ (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    (χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ)
    (_hχ : χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ),
    CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀ ⊔
      (CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀).map (levelRaise k (primeIdeal0 𝔭))

private theorem CuspFormsChar_mono_level {k : ℤ} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h : 𝔫₁.1 ∣ 𝔫₂.1)
    (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    CuspFormsChar (F := F) k 𝔫₁ χ ≤ CuspFormsChar k 𝔫₂ (χ.comp (narrowClassMap h)) := by
  have hcast : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (hm : 𝔪 = 𝔫₁ * idealDiv 𝔫₂ 𝔫₁) (hd : 𝔫₁.1 ∣ 𝔪.1),
      CuspFormsChar (F := F) k 𝔫₁ χ ≤ CuspFormsChar k 𝔪 (χ.comp (narrowClassMap hd)) := by
    intro 𝔪 hm _; subst hm; exact CuspFormsChar_le_mul χ
  exact hcast (idealDiv_spec h) h

private theorem levelRaise_one {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k 1 f = f := by
  have hu : (idealIdele (FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰)))⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_inv, toFractionalIdeal_idealIdele, map_one, inv_one]
  ext z g; simp only [levelRaise, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  exact mem_invariantSubmodule_iff.mp hf.1.1.2 (diagGL _ 1) (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z g

private theorem levelRaise_mul {k : ℤ} {𝔫 a b : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  let ϖab := idealIdele (FractionalIdeal.mk0 F (a * b)); let ϖa := idealIdele (FractionalIdeal.mk0 F a)
  let ϖb := idealIdele (FractionalIdeal.mk0 F b); let u := ϖab * (ϖa⁻¹ * ϖb⁻¹)
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]; dsimp only [u, ϖab, ϖa, ϖb]
    simp only [map_mul, map_inv, toFractionalIdeal_idealIdele]; rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, mul_one]
  have hdm (x y : 𝔸ᶠ[𝓞 F, F]ˣ) : diagGL x 1 * diagGL y 1 = diagGL (x * y) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply]
  have hdiag : diagGL ϖa⁻¹ 1 * diagGL ϖb⁻¹ 1 = diagGL ϖab⁻¹ 1 * diagGL u 1 := by
    rw [hdm, hdm]; exact congrArg (diagGL · 1) (inv_mul_cancel_left ϖab (ϖa⁻¹ * ϖb⁻¹)).symm
  have hnorm : ((Ideal.absNorm (a * b).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) =
      (Ideal.absNorm a.1 : ℝ) ^ (-(k : ℝ) / 2) * (Ideal.absNorm b.1 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ext z g; simp only [levelRaise, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, hnorm, Complex.ofReal_mul]
  rw [mul_assoc g, hdiag, ← mul_assoc g, mem_invariantSubmodule_iff.mp hf.1.1.2 (diagGL u 1)
    (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z (g * diagGL ϖab⁻¹ 1)]; ring

omit [NumberField.IsTotallyReal F] in
private theorem exists_prime_dvd_of_ne_one {𝔡 : (Ideal (𝓞 F))⁰} (h : 𝔡 ≠ 1) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.asIdeal ∣ 𝔡.1 := by
  by_contra hno; push Not at hno
  exact h (Subtype.ext ((Ideal.eq_top_of_isUnit_mem _ ((narrowRayModulus 𝔡).mem_finitePart_of_forall_mem_pow_exponent
    fun v hv ↦ absurd hv (hno v)) isUnit_one).trans Ideal.one_eq_top.symm))

omit [NumberField.IsTotallyReal F] in
private theorem idealDiv_mul_right_of_dvd {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) : idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭) = idealDiv 𝔫 (primeIdeal0 𝔭) * 𝔡 := by
  apply Subtype.ext; apply mul_left_cancel₀ (nonZeroDivisors.ne_zero (primeIdeal0 𝔭).2)
  rw [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) (dvd_mul_of_dvd_left hdiv 𝔡.1)),
    Submonoid.coe_mul, congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv), Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc]

omit [NumberField.IsTotallyReal F] in
private theorem narrow_exponent_mul (a b : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (a * b)).exponent v = (narrowRayModulus a).exponent v + (narrowRayModulus b).exponent v := by
  simp only [Modulus.exponent_def, narrowRayModulus_finitePart, Submonoid.coe_mul, ← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero a.2))
    (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero b.2)) v.associates_irreducible

omit [NumberField.IsTotallyReal F] in
private theorem narrow_exponent_eq_zero_of_not_dvd {a : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)}
    (h : ¬ v.asIdeal ∣ a.1) : (narrowRayModulus a).exponent v = 0 := by
  by_contra hne; exact h ((Modulus.mem_support_iff (narrowRayModulus a) v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne))

theorem oldSpace_le_CuspFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    oldSpace (F := F) k 𝔫 χ ≤ CuspFormsChar k 𝔫 χ := by
  refine iSup₂_le fun 𝔪 _ ↦ iSup_le fun _ ↦ iSup₂_le fun χ₀ hχ ↦ iSup₂_le fun 𝔡 h𝔡 ↦ ?_
  rintro f ⟨g, hg, rfl⟩
  have hmem := CuspFormsChar_mono_level h𝔡 _ ⟨levelRaise_mem_char hg.1,
    (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hg)).2⟩
  rwa [MonoidHom.comp_assoc, show (classMap (narrowRayModulus_dvd_mul 𝔪 𝔡)).comp (narrowClassMap h𝔡) =
    narrowClassMap _ from classMap_comp_classMap _ _, hχ] at hmem

theorem oldSpaceAt_le_oldSpace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    oldSpaceAt (F := F) k 𝔫 χ 𝔭 ≤ oldSpace k 𝔫 χ := by
  refine iSup_le fun hdiv ↦ iSup₂_le fun χ₀ hχ ↦ ?_
  let 𝔪 := idealDiv 𝔫 (primeIdeal0 𝔭); have hm_dvd : 𝔪.1 ∣ 𝔫.1 := idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv
  have hne : 𝔪 ≠ 𝔫 := fun heq ↦ by
    have hsp : 𝔫.1 = 𝔭.asIdeal * 𝔪.1 := congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv)
    rw [heq] at hsp; exact 𝔭.isPrime.ne_top (by simpa [Ideal.one_eq_top] using (mul_eq_right₀ (nonZeroDivisors.ne_zero 𝔫.2)).mp hsp.symm)
  exact sup_le (fun f hf ↦ (le_iSup₂_of_le 𝔪 hm_dvd <| le_iSup_of_le hne <| le_iSup₂_of_le χ₀ hχ <|
      le_iSup₂_of_le (1 : (Ideal (𝓞 F))⁰) (by simpa using hm_dvd) le_rfl : (CuspFormsChar k 𝔪 χ₀).map (levelRaise k 1) ≤ oldSpace k 𝔫 χ)
      ⟨f, hf, levelRaise_one (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf).1⟩)
    (le_iSup₂_of_le 𝔪 hm_dvd <| le_iSup_of_le hne <| le_iSup₂_of_le χ₀ hχ <|
      le_iSup₂_of_le (primeIdeal0 𝔭) (by rw [mul_comm, ← idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv]) le_rfl)

theorem oldSpace_eq_iSup_oldSpaceAt (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    oldSpace (F := F) k 𝔫 χ =
      ⨆ (𝔭 : HeightOneSpectrum (𝓞 F)) (_ : 𝔭.asIdeal ∣ 𝔫.1), oldSpaceAt k 𝔫 χ 𝔭 := by
  refine le_antisymm ?_ (iSup₂_le fun 𝔭 _ ↦ oldSpaceAt_le_oldSpace k 𝔫 χ 𝔭)
  refine iSup₂_le fun 𝔪 hdiv ↦ iSup_le fun hne ↦ iSup₂_le fun χ₀ hχ ↦ iSup₂_le fun 𝔡 h𝔡 ↦ ?_
  rintro _ ⟨f, hf, rfl⟩
  by_cases hd1 : 𝔡 = 1
  · subst hd1
    have hqne : idealDiv 𝔫 𝔪 ≠ 1 := fun h1 ↦ hne (by have hs := (idealDiv_spec (𝔮 := 𝔪) hdiv).symm; rw [h1, mul_one] at hs; exact hs)
    obtain ⟨𝔭, h𝔭⟩ := exists_prime_dvd_of_ne_one hqne
    have hdiv_𝔭 : 𝔭.asIdeal ∣ 𝔫.1 := h𝔭.trans ⟨𝔪.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec hdiv)⟩
    have hm_dvd : 𝔪.1 ∣ (idealDiv 𝔫 (primeIdeal0 𝔭)).1 := by
      obtain ⟨r, hr⟩ := h𝔭; exact ⟨r, mul_right_cancel₀ (nonZeroDivisors.ne_zero (primeIdeal0 𝔭).2) <| by
        rw [mul_comm _ (primeIdeal0 𝔭).1, ← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv_𝔭),
          congrArg Subtype.val (idealDiv_spec hdiv), Submonoid.coe_mul, hr, show (primeIdeal0 𝔭).1 = 𝔭.asIdeal from rfl]; ring⟩
    let χ₁ := χ₀.comp (narrowClassMap hm_dvd)
    have hχ₁ : χ₁.comp (narrowClassMap (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv_𝔭)) = χ := by
      rw [MonoidHom.comp_assoc]; exact (congrArg (χ₀.comp ·) (classMap_comp_classMap _ _)).trans hχ
    exact (le_iSup₂_of_le 𝔭 hdiv_𝔭 <| le_iSup_of_le hdiv_𝔭 <| le_iSup₂_of_le χ₁ hχ₁ le_sup_left :
      CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₁ ≤ _)
      (by rw [levelRaise_one (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf).1]; exact CuspFormsChar_mono_level hm_dvd χ₀ hf)
  · obtain ⟨𝔭, h𝔭⟩ := exists_prime_dvd_of_ne_one hd1
    have hdiv_𝔭 : 𝔭.asIdeal ∣ 𝔫.1 := (dvd_mul_of_dvd_right h𝔭 𝔪.1).trans h𝔡
    let 𝔡' := idealDiv 𝔡 (primeIdeal0 𝔭)
    have hmd_dvd : (𝔪 * 𝔡').1 ∣ (idealDiv 𝔫 (primeIdeal0 𝔭)).1 := by
      obtain ⟨r, hr⟩ := h𝔡; exact ⟨r, mul_right_cancel₀ (nonZeroDivisors.ne_zero (primeIdeal0 𝔭).2) <| by
        rw [mul_comm _ (primeIdeal0 𝔭).1, ← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv_𝔭),
          hr, Submonoid.coe_mul, Submonoid.coe_mul, show 𝔡.1 = 𝔡'.1 * (primeIdeal0 𝔭).1 from by
            rw [mul_comm, ← Submonoid.coe_mul]; exact congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) h𝔭)]; ring⟩
    let χ₁ := χ₀.comp (narrowClassMap ((dvd_mul_right 𝔪.1 𝔡'.1).trans hmd_dvd))
    have hχ₁ : χ₁.comp (narrowClassMap (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv_𝔭)) = χ := by
      rw [MonoidHom.comp_assoc]; exact (congrArg (χ₀.comp ·) (classMap_comp_classMap _ _)).trans hχ
    have hf_n' : levelRaise k 𝔡' f ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₁ := by
      have hmem := CuspFormsChar_mono_level hmd_dvd _ ⟨levelRaise_mem_char hf.1,
        (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf)).2⟩
      rwa [MonoidHom.comp_assoc, show (classMap (narrowRayModulus_dvd_mul 𝔪 𝔡')).comp (narrowClassMap hmd_dvd) =
        narrowClassMap _ from classMap_comp_classMap _ _] at hmem
    have hlr : levelRaise k 𝔡 f = levelRaise k (primeIdeal0 𝔭) (levelRaise k 𝔡' f) := by
      conv_lhs => rw [idealDiv_spec (𝔮 := primeIdeal0 𝔭) h𝔭]; exact levelRaise_mul (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf).1
    rw [hlr]; exact (le_iSup₂_of_le 𝔭 hdiv_𝔭 <| le_iSup_of_le hdiv_𝔭 <| le_iSup₂_of_le χ₁ hχ₁ le_sup_right :
      (CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₁).map (levelRaise k (primeIdeal0 𝔭)) ≤ _) (Submodule.mem_map_of_mem hf_n')

/-! ### Inductive Main Lemma (Miyake Lemma 4.6.8) -/

/-- If `χ : G_𝔫⁺ →* ℂˣ` does not factor through `G_{𝔫/𝔭}⁺`, then for any `𝔡` coprime to `𝔭` its
pullback to `G_{𝔫·𝔡}⁺` does not factor through `G_{(𝔫·𝔡)/𝔭}⁺`. -/
theorem not_factors_mul_coprime {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hnot : ¬ ∃ χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ,
      χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ) :
    ¬ ∃ χ₀ : NarrowRayClassGroup (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) →* ℂˣ,
      χ₀.comp (narrowClassMap (idealDiv_dvd_self (dvd_mul_of_dvd_left hdiv 𝔡.1))) =
        χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1)) := by
  let _ := ‹NumberField.IsTotallyReal F›; classical
  rintro ⟨χ₁, hχ₁⟩; apply hnot
  set 𝔫' := idealDiv 𝔫 (primeIdeal0 𝔭); set 𝔪' := idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)
  have h𝔪' : 𝔪' = 𝔫' * 𝔡 := idealDiv_mul_right_of_dvd hdiv
  have hker : (narrowClassMap (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv)).ker ≤ χ.ker := by
    intro c hc; obtain ⟨I, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) c
    rw [MonoidHom.mem_ker, narrowClassMap, classMap_rayClassMk, rayClassMk_eq_one_iff, mem_ray_iff] at hc
    obtain ⟨x, hxn', hxI⟩ := hc; rw [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion] at hxI
    have hx_n : x ∈ primeToSubgroup (narrowRayModulus 𝔫) :=
      TauCeti.NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp (hxI ▸ I.property)
    have hc_eq : rayClassMk (narrowRayModulus 𝔫) I = principalRayClass (narrowRayModulus 𝔫) ⟨x, hx_n⟩ := by
      rw [principalRayClass_apply]; exact congrArg (rayClassMk _) (Subtype.ext (hxI.symm.trans
        (TauCeti.NumberFieldArithmetic.coe_principalIdealAway _ ⟨x, hx_n⟩).symm))
    let a : HeightOneSpectrum (𝓞 F) → F := fun v ↦ if v = 𝔭 then (x : F) else 1
    let γ : HeightOneSpectrum (𝓞 F) → WithZero (Multiplicative ℤ) := fun v ↦ if v = 𝔭 then
      WithZero.exp (-((narrowRayModulus 𝔫).exponent 𝔭 : ℤ)) else WithZero.exp (-((narrowRayModulus 𝔪').exponent v : ℤ))
    obtain ⟨y, hy_fin, hy_inf⟩ := exists_fieldUnit_valuation_sub_lt_and_signHom_eq (S := (narrowRayModulus (𝔫 * 𝔡)).support)
      a γ (fun v _ ↦ by dsimp [γ]; split_ifs <;> exact WithZero.exp_ne_zero) 1
    have hy_nd : y ∈ primeToSubgroup (narrowRayModulus (𝔫 * 𝔡)) := by
      rw [mem_primeToSubgroup]; intro v hv; have hvy := hy_fin v ((Modulus.mem_support_iff (narrowRayModulus (𝔫 * 𝔡)) v).mpr hv)
      by_cases hvp : v = 𝔭
      · rw [hvp]; simp only [a, γ, hvp, ↓reduceIte] at hvy; have hpx : 𝔭.valuation F (x : F) = 1 := mem_primeToSubgroup.mp hx_n 𝔭 hdiv
        rw [Valuation.map_eq_of_sub_lt (𝔭.valuation F) (hpx ▸ hvy.trans_le (WithZero.exp_le_one_iff.mpr (neg_nonpos.mpr (Int.natCast_nonneg _)))), hpx]
      · simp only [a, γ, hvp, ↓reduceIte] at hvy
        have hlt : v.valuation F ((y : F) - 1) < v.valuation F (1 : F) :=
          hvy.trans_le (by rw [map_one]; exact WithZero.exp_le_one_iff.mpr (neg_nonpos.mpr (Int.natCast_nonneg _)))
        rw [Valuation.map_eq_of_sub_lt (v.valuation F) hlt, map_one]
    have hy_m' : IsCongrOne (narrowRayModulus 𝔪') y := by
      rw [isCongrOne_iff]; refine ⟨fun v hv ↦ ?_, fun w _ ↦ by rw [← signHom_apply_eq_one_iff y w, hy_inf]; rfl⟩
      have hvy := hy_fin v ((Modulus.mem_support_iff (narrowRayModulus (𝔫 * 𝔡)) v).mpr
        (hv.trans (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) (dvd_mul_of_dvd_left hdiv 𝔡.1))))
      by_cases hvp : v = 𝔭
      · rw [hvp] at hv ⊢; simp only [a, γ, hvp, ↓reduceIte] at hvy
        have hpn' : 𝔭.asIdeal ∣ 𝔫'.1 := by rw [narrowRayModulus_finitePart, h𝔪', Submonoid.coe_mul] at hv; exact (𝔭.prime.dvd_or_dvd hv).resolve_right hndvd
        have hexp_eq : (narrowRayModulus 𝔪').exponent 𝔭 = (narrowRayModulus 𝔫').exponent 𝔭 := by
          rw [h𝔪', narrow_exponent_mul, narrow_exponent_eq_zero_of_not_dvd hndvd, add_zero]
        have hexp_le : (narrowRayModulus 𝔪').exponent 𝔭 ≤ (narrowRayModulus 𝔫).exponent 𝔭 := hexp_eq ▸
          Modulus.exponent_mono (Modulus.dvd_iff.mpr ⟨idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv, Finset.Subset.refl _⟩ :
            narrowRayModulus 𝔫' ∣ narrowRayModulus 𝔫) 𝔭
        simpa only [sub_add_sub_cancel] using ((𝔭.valuation F).map_add ((y : F) - (x : F)) ((x : F) - 1)).trans
          (max_le (hvy.le.trans (WithZero.exp_le_exp.mpr (by omega))) (hexp_eq ▸ hxn'.valuation_sub_one_le hpn'))
      · simpa only [a, γ, hvp, ↓reduceIte] using hvy.le
    have hy_n : IsCongrOne (narrowRayModulus 𝔫) (y * x⁻¹) := by
      rw [isCongrOne_iff]; refine ⟨fun v hv ↦ ?_, fun w _ ↦ ?_⟩
      · have hvy := hy_fin v ((Modulus.mem_support_iff (narrowRayModulus (𝔫 * 𝔡)) v).mpr (dvd_mul_of_dvd_left hv 𝔡.1))
        rw [Units.val_mul, Units.val_inv_eq_inv_val, show (y : F) * (x : F)⁻¹ - 1 = ((y : F) - (x : F)) / (x : F) by field_simp,
          map_div₀, mem_primeToSubgroup.mp hx_n v hv, div_one]
        by_cases hvp : v = 𝔭
        · rw [hvp]; simpa only [a, γ, hvp, ↓reduceIte] using hvy.le
        · simp only [a, γ, hvp, ↓reduceIte] at hvy
          have hvp_nd : ¬ v.asIdeal ∣ 𝔭.asIdeal := fun hd ↦ hvp (HeightOneSpectrum.ext
            ((𝔭.isPrime.isMaximal 𝔭.ne_bot).eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd))).symm
          have hexp_n' : (narrowRayModulus 𝔫).exponent v = (narrowRayModulus 𝔫').exponent v := by
            conv_lhs => rw [idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv]; rw [narrow_exponent_mul, narrow_exponent_eq_zero_of_not_dvd hvp_nd, zero_add]
          have hexp_le : (narrowRayModulus 𝔫).exponent v ≤ (narrowRayModulus 𝔪').exponent v := by
            rw [hexp_n', h𝔪', narrow_exponent_mul]; exact Nat.le_add_right _ _
          have hvn' : v.asIdeal ∣ 𝔫'.1 := by
            have hsp : 𝔫.1 = 𝔭.asIdeal * 𝔫'.1 := congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv)
            rw [narrowRayModulus_finitePart, hsp] at hv; exact (v.prime.dvd_or_dvd hv).resolve_left hvp_nd
          simpa only [sub_sub_sub_cancel_right] using ((v.valuation F).map_sub ((y : F) - 1) ((x : F) - 1)).trans
            (max_le (hvy.le.trans (WithZero.exp_le_exp.mpr (by omega))) (hexp_n' ▸ hxn'.valuation_sub_one_le hvn'))
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
        exact mul_pos (by rw [← signHom_apply_eq_one_iff y ⟨w, w.property⟩, hy_inf]; rfl)
          (inv_pos.mpr (hxn'.pos (w := ⟨w, w.property⟩) (by simp [narrowRayModulus])))
    have hp1 : narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1) (principalRayClass (narrowRayModulus (𝔫 * 𝔡)) ⟨y, hy_nd⟩) =
        rayClassMk (narrowRayModulus 𝔫) I := by
      rw [hc_eq, narrowClassMap, classMap_principalRayClass]
      have hmul_one := principalRayClass_eq_one_of_isCongrOne (x := Subgroup.inclusion
        (primeToSubgroup_le_of_dvd (Modulus.dvd_iff.mp (narrowRayModulus_dvd_mul 𝔫 𝔡)).1) ⟨y, hy_nd⟩ *
        (⟨x, hx_n⟩ : primeToSubgroup (narrowRayModulus 𝔫))⁻¹) hy_n
      rwa [map_mul, map_inv, mul_inv_eq_one] at hmul_one
    have hp2 : narrowClassMap (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) (dvd_mul_of_dvd_left hdiv 𝔡.1))
        (principalRayClass (narrowRayModulus (𝔫 * 𝔡)) ⟨y, hy_nd⟩) = 1 := by
      rw [narrowClassMap, classMap_principalRayClass]; exact principalRayClass_eq_one_of_isCongrOne hy_m'
    rw [MonoidHom.mem_ker, ← hp1, ← MonoidHom.comp_apply, ← hχ₁, MonoidHom.comp_apply, hp2, map_one]
  exact ⟨MonoidHom.liftOfSurjective (narrowClassMap (idealDiv_dvd_self hdiv)) (classMap_surjective _) ⟨χ, hker⟩,
    MonoidHom.ext fun c ↦ by rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]⟩

/-- **Inductive step of Main Lemma 4.6.8:** peeling one prime `𝔭 ∣ 𝔫` from a finite set `M`. -/
theorem mainLemma_inductive_step (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    (M : Finset (HeightOneSpectrum (𝓞 F))) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (∀ v : HeightOneSpectrum (𝓞 F), v = 𝔭 ∨ v ∈ M → ¬ v.asIdeal ∣ 𝔪.1) →
      (qExp P k f).coeff 𝔪 = 0) :
    ∃ g ∈ oldSpaceAt k 𝔫 χ 𝔭,
      IsSupportedOnDvd P k (primeIdeal0 𝔭) g ∧
      ∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v ∈ M, ¬ v.asIdeal ∣ 𝔪.1) →
        (qExp P k (f - g)).coeff 𝔪 = 0 := by
  classical
  have hq0 : qExp P k (0 : AdelicFn F) = 0 := (qExpLinear P k).map_zero
  by_cases hpM : 𝔭 ∈ M
  · exact ⟨0, Submodule.zero_mem _, fun 𝔪 _ ↦ by rw [hq0]; rfl, fun 𝔪 h𝔪 ↦ by rw [sub_zero]; exact hvan 𝔪 fun v hv ↦ hv.elim (fun hvp ↦ hvp ▸ h𝔪 𝔭 hpM) (h𝔪 v)⟩
  · by_cases hfac : ∃ χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ,
        χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ
    · obtain ⟨χ₀, hχ⟩ := hfac; obtain ⟨F₀, hF₀mem, hF₀coeff⟩ := exists_descent_witness P hk hdiv hpM hχ hf hvan
      have hqF₀ := qExp_levelRaise (𝔮 := primeIdeal0 𝔭) P (CuspForms_le_ModularForms _ _ (CuspFormsChar_le_CuspForms _ _ _ hF₀mem))
      refine ⟨levelRaise k (primeIdeal0 𝔭) F₀, (le_iSup_of_le hdiv <| le_iSup₂_of_le χ₀ hχ le_sup_right :
        (CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀).map (levelRaise k (primeIdeal0 𝔭)) ≤ oldSpaceAt k 𝔫 χ 𝔭)
        (Submodule.mem_map_of_mem hF₀mem), fun 𝔪 hndvd ↦ by rw [hqF₀]; simp [levelRaiseQ, QExpansion.coeff, show ¬ 𝔭.asIdeal ∣ 𝔪.1 from hndvd], fun 𝔪 h𝔪 ↦ ?_⟩
      have hsub := (qExpLinear P k).map_sub
        ⟨f, ModularForms_le_holomorphic _ _ (CuspForms_le_ModularForms _ _ (CuspFormsChar_le_CuspForms _ _ _ hf))⟩
        ⟨levelRaise k (primeIdeal0 𝔭) F₀, ModularForms_le_holomorphic _ _ (levelRaise_mem (CuspForms_le_ModularForms _ _ (CuspFormsChar_le_CuspForms _ _ _ hF₀mem)))⟩
      change qExp P k (f - levelRaise k (primeIdeal0 𝔭) F₀) = qExp P k f - qExp P k (levelRaise k (primeIdeal0 𝔭) F₀) at hsub
      rw [hsub, show (qExp P k f - qExp P k (levelRaise k (primeIdeal0 𝔭) F₀)).coeff 𝔪 =
        (qExp P k f).coeff 𝔪 - (qExp P k (levelRaise k (primeIdeal0 𝔭) F₀)).coeff 𝔪 from rfl, hqF₀]
      simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, show (primeIdeal0 𝔭).1 = 𝔭.asIdeal from rfl]
      by_cases hpm : 𝔭.asIdeal ∣ 𝔪.1
      · simp only [hpm, ↓reduceIte]; change (qExp P k f).coeff 𝔪 - (qExp P k F₀).coeff (idealDiv 𝔪 (primeIdeal0 𝔭)) = 0
        rw [hF₀coeff _ (fun v hv hd ↦ h𝔪 v hv (hd.trans (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hpm))),
          ← idealDiv_spec (𝔮 := primeIdeal0 𝔭) hpm, sub_self]
      · simp only [hpm, ↓reduceIte, sub_zero]; exact hvan 𝔪 fun v hv ↦ hv.elim (fun hvp ↦ hvp ▸ hpm) (h𝔪 v)
    · obtain ⟨h, _, hhmem, _, _, hhcoeff⟩ := exists_iterCoprimeFilter P hk M hf
      have hndvd_L : ¬ 𝔭.asIdeal ∣ (idealFinsetProd M * idealFinsetProd M).1 := fun hdivL ↦ by
        have hprod : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), 𝔭.asIdeal ∣ (∏ 𝔮 ∈ T, primeIdeal0 𝔮).1 → ∃ 𝔮 ∈ T, 𝔭 = 𝔮 := by
          intro T; induction T using Finset.induction_on with
          | empty => intro hb; simp only [Finset.prod_empty, Submonoid.coe_one, Ideal.one_eq_top] at hb
                     exact False.elim (𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.le_of_dvd hb Submodule.mem_top) isUnit_one))
          | @insert 𝔮 T hqT ih =>
            intro hins; rw [Finset.prod_insert hqT, Submonoid.coe_mul] at hins
            rcases 𝔭.prime.dvd_or_dvd hins with hq | hT
            · exact ⟨𝔮, Finset.mem_insert_self _ _, HeightOneSpectrum.ext ((𝔮.isPrime.isMaximal 𝔮.ne_bot).eq_of_le 𝔭.isPrime.ne_top (Ideal.le_of_dvd hq)).symm⟩
            · obtain ⟨𝔮', h𝔮'T, heq⟩ := ih hT; exact ⟨𝔮', Finset.mem_insert_of_mem h𝔮'T, heq⟩
        obtain ⟨𝔮, h𝔮M, rfl⟩ := hprod M ((𝔭.prime.dvd_or_dvd hdivL).elim id id); exact hpM h𝔮M
      have hh0 : h = 0 := (local_conductor_dichotomy P (dvd_mul_of_dvd_left hdiv _) hhmem fun 𝔪 hnp ↦ by
        rw [hhcoeff 𝔪]; split_ifs with h𝔪; exacts [hvan 𝔪 fun v hv ↦ hv.elim (fun hvp ↦ hvp ▸ hnp) (h𝔪 v), rfl]).elim
        id fun ⟨χ₀, hχ₀, _⟩ ↦ absurd ⟨χ₀, hχ₀⟩ (not_factors_mul_coprime hdiv hndvd_L hfac)
      refine ⟨0, Submodule.zero_mem _, fun 𝔪 _ ↦ by rw [hq0]; rfl, fun 𝔪 h𝔪 ↦ ?_⟩
      have h1 := hhcoeff 𝔪; rw [hh0, hq0] at h1; split_ifs at h1; rw [sub_zero, ← h1]; rfl

/-- **Main Lemma over an arbitrary finite set `M` of primes dividing `𝔫`:**
if `c(𝔪, f) = 0` for all `𝔪` coprime to `M`, then `f` is a sum of forms in `oldSpaceAt k 𝔫 χ 𝔮`
supported on multiples of `𝔮` (`𝔮 ∈ M`), hence `f ∈ oldSpace k 𝔫 χ`. -/
theorem exists_eq_sum_oldSpaceAt_of_forall_coprime (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} (M : Finset (HeightOneSpectrum (𝓞 F)))
    (hM : ∀ 𝔮 ∈ M, 𝔮.asIdeal ∣ 𝔫.1) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (∀ v ∈ M, ¬ v.asIdeal ∣ 𝔪.1) → (qExp P k f).coeff 𝔪 = 0) :
    ∃ g : M → AdelicFn F,
      (∀ 𝔮 : M, g 𝔮 ∈ oldSpaceAt k 𝔫 χ 𝔮.1 ∧ IsSupportedOnDvd P k (primeIdeal0 𝔮.1) (g 𝔮)) ∧
      f = ∑ 𝔮 : M, g 𝔮 := by
  classical
  induction M using Finset.induction_on generalizing f with
  | empty =>
    have hf0 : f = 0 := by
      refine qExp_injOn P k 𝔫 (CuspForms_le_ModularForms _ _ (CuspFormsChar_le_CuspForms _ _ _ hf)) (ModularForms k (K1 𝔫)).zero_mem ?_
      rw [show qExp P k (0 : AdelicFn F) = 0 from (qExpLinear P k).map_zero]; ext 𝔪 <;> [exact hvan 𝔪 fun _ hv ↦ absurd hv (Finset.notMem_empty _);
        exact qExp_const_eq_zero_of_mem_CuspForms P (CuspFormsChar_le_CuspForms _ _ _ hf) 𝔪]
    exact ⟨fun 𝔮 ↦ False.elim (Finset.notMem_empty 𝔮.1 𝔮.2), fun 𝔮 ↦ False.elim (Finset.notMem_empty 𝔮.1 𝔮.2), by simp [hf0]⟩
  | @insert 𝔭 M hpM ih =>
    obtain ⟨g𝔭, hg𝔭_mem, hg𝔭_supp, hg𝔭_van⟩ := mainLemma_inductive_step P hk
      (hM 𝔭 (Finset.mem_insert_self 𝔭 M)) M hf fun 𝔪 h𝔪 ↦ hvan 𝔪 fun v hv ↦ h𝔪 v (Finset.mem_insert.mp hv)
    obtain ⟨gM, hgM_prop, hgM_sum⟩ := ih (fun 𝔮 h𝔮 ↦ hM 𝔮 (Finset.mem_insert_of_mem h𝔮))
      ((CuspFormsChar k 𝔫 χ).sub_mem hf (oldSpace_le_CuspFormsChar k 𝔫 χ (oldSpaceAt_le_oldSpace k 𝔫 χ 𝔭 hg𝔭_mem))) hg𝔭_van
    let g : ↥(insert 𝔭 M) → AdelicFn F := fun 𝔮 ↦ if h : 𝔮.1 = 𝔭 then g𝔭 else gM ⟨𝔮.1, (Finset.mem_insert.mp 𝔮.2).resolve_left h⟩
    refine ⟨g, fun 𝔮 ↦ ?_, ?_⟩
    · by_cases h : 𝔮.1 = 𝔭 <;> simp only [g, h, ↓reduceDIte] <;>
        [exact ⟨hg𝔭_mem, hg𝔭_supp⟩; exact hgM_prop ⟨𝔮.1, (Finset.mem_insert.mp 𝔮.2).resolve_left h⟩]
    · let G : HeightOneSpectrum (𝓞 F) → AdelicFn F := fun 𝔮 ↦ if h : 𝔮 ∈ insert 𝔭 M then g ⟨𝔮, h⟩ else 0
      have h1 : ∑ 𝔮 : ↥(insert 𝔭 M), g 𝔮 = ∑ 𝔮 ∈ insert 𝔭 M, G 𝔮 :=
        (Finset.sum_congr rfl fun 𝔮 _ ↦ by simp only [G, 𝔮.2, ↓reduceDIte]).trans (Finset.sum_attach (insert 𝔭 M) G)
      have h2 : ∑ 𝔮 : ↥M, gM 𝔮 = ∑ 𝔮 ∈ M, G 𝔮 := (Finset.sum_congr rfl fun 𝔮 _ ↦ by
        simp only [G, g, Finset.mem_insert_of_mem 𝔮.2, ↓reduceDIte, show 𝔮.1 ≠ 𝔭 from fun h ↦ hpM (h ▸ 𝔮.2)]).trans (Finset.sum_attach M G)
      rw [h1, Finset.sum_insert hpM, show G 𝔭 = g𝔭 by simp only [G, g, Finset.mem_insert_self, ↓reduceDIte], ← h2, ← hgM_sum, add_sub_cancel]

/-- **Miyake–Atkin–Lehner–Li Main Lemma 4.6.8:**
if `f ∈ S_k(𝔫, χ)` (`k ≥ 1`) satisfies `c(𝔪, f) = 0` for all `𝔪` coprime to `𝔫`, then
`f ∈ oldSpace k 𝔫 χ`. -/
theorem mem_oldSpace_of_forall_coprime_coeff_eq_zero (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) →
      (qExp P k f).coeff 𝔪 = 0) :
    f ∈ oldSpace k 𝔫 χ := by
  obtain ⟨g, hg, rfl⟩ := exists_eq_sum_oldSpaceAt_of_forall_coprime P hk (narrowRayModulus 𝔫).support
    (fun 𝔮 h𝔮 ↦ (Modulus.mem_support_iff (narrowRayModulus 𝔫) 𝔮).mp h𝔮) hf
    fun 𝔪 h𝔪 ↦ hvan 𝔪 fun v hv ↦ h𝔪 v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)
  exact Submodule.sum_mem _ fun 𝔮 _ ↦ oldSpaceAt_le_oldSpace k 𝔫 χ 𝔮.1 (hg 𝔮).1

/-- **Main Lemma with finite exceptional prime set `S`:**
combining `SupportAwayFromLevel` (`qExp_coeff_eq_zero_drop_good_prime`) with Main Lemma 4.6.8,
vanishing outside `S ∪ {v ∣ 𝔫}` forces `f ∈ oldSpace k 𝔫 χ`. -/
theorem mem_oldSpace_of_forall_notMem_coeff_eq_zero (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔪.1) →
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) →
      (qExp P k f).coeff 𝔪 = 0) :
    f ∈ oldSpace k 𝔫 χ := by
  classical
  have hind : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔫.1) →
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔪.1) → (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) → (qExp P k f).coeff 𝔪 = 0) →
      ∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) → (qExp P k f).coeff 𝔪 = 0 := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ hT 𝔪 h𝔪n ↦ hT 𝔪 (fun _ hv ↦ absurd hv (Finset.notMem_empty _)) h𝔪n
    | @insert 𝔮 T _ ih =>
      intro hT_ndvd hT_van; refine ih (fun v hv ↦ hT_ndvd v (Finset.mem_insert_of_mem hv)) fun 𝔪 h𝔪T h𝔪n ↦
        qExp_coeff_eq_zero_drop_good_prime P hk (hT_ndvd 𝔮 (Finset.mem_insert_self 𝔮 T)) (T ∪ (narrowRayModulus 𝔫).support) hf
          (fun 𝔞 h𝔞 ↦ hT_van 𝔞 (fun v hv ↦ h𝔞 v ((Finset.mem_insert.mp hv).elim Or.inl (fun h ↦ Or.inr (Finset.mem_union_left _ h))))
            (fun v hv ↦ h𝔞 v (Or.inr (Finset.mem_union_right _ ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)))))
          𝔪 (fun v hv ↦ (Finset.mem_union.mp hv).elim (h𝔪T v) fun hvn ↦ h𝔪n v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp hvn))
  exact mem_oldSpace_of_forall_coprime_coeff_eq_zero P hk hf
    (hind (S.filter fun v ↦ ¬ v.asIdeal ∣ 𝔫.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2) fun 𝔪 h𝔪S' h𝔪n ↦
      hvan 𝔪 (fun v hvS ↦ by by_cases hvn : v.asIdeal ∣ 𝔫.1 <;> [exact h𝔪n v hvn; exact h𝔪S' v (Finset.mem_filter.mpr ⟨hvS, hvn⟩)]) h𝔪n)

end Lib.HilbertModularForms
