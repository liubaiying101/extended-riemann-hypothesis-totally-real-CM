module

public import Lib.HilbertModularForms.Newforms.MainLemma
public import Lib.HilbertModularForms.Petersson.Eigenbasis
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Petersson.Adjoint
import Mathlib.Tactic.TypeStar

/-!
# Newspace, good-Hecke invariance, and Multiplicity One

Defines `newSpace := oldSpaceᗮ` and `newSpaceAt 𝔭 := (oldSpaceAt 𝔭)ᗮ` inside `S_k(𝔫, χ)` with
respect to `peterssonInner k 𝔫`, proves orthogonal splitting (`inf_oldSpace_newSpace`,
`sup_oldSpace_newSpace`), good-Hecke invariance (`heckeT_mem_oldSpace`, `heckeT_mem_newSpace`),
and Multiplicity One (`coeff_one_ne_zero_of_mem_newSpace_eigenform`, `multiplicityOne_newSpace`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### `newSpace` and `newSpaceAt` -/

/-- The newspace `S_k^{\mathrm{new}}(𝔫, χ) := (S_k^{\mathrm{old}}(𝔫, χ))ᗮ ≤ S_k(𝔫, χ)` with
respect to the Petersson inner product `peterssonInner k 𝔫`. -/
def newSpace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    Submodule ℂ (AdelicFn F) where
  carrier := {f | f ∈ CuspFormsChar k 𝔫 χ ∧
    ∀ g ∈ oldSpace k 𝔫 χ, peterssonInnerLevel k (K1 𝔫) g f = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun g _ ↦ peterssonInnerLevel_zero_right k (K1 𝔫) g⟩
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨Submodule.add_mem _ h₁.1 h₂.1, fun g hg ↦ by
      have hg' : g ∈ CuspForms k (K1 𝔫) :=
        CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hg)
      have hadd := peterssonInner_add_right ⟨g, hg'⟩
        ⟨f₁, CuspFormsChar_le_CuspForms k 𝔫 χ h₁.1⟩ ⟨f₂, CuspFormsChar_le_CuspForms k 𝔫 χ h₂.1⟩
      change peterssonInner k 𝔫 ⟨g, hg'⟩
        (⟨f₁, CuspFormsChar_le_CuspForms k 𝔫 χ h₁.1⟩ + ⟨f₂, CuspFormsChar_le_CuspForms k 𝔫 χ h₂.1⟩) = 0
      rw [hadd, peterssonInner, peterssonInner, h₁.2 g hg, h₂.2 g hg, add_zero]⟩
  smul_mem' a {f} hf :=
    ⟨Submodule.smul_mem _ a hf.1, fun g hg ↦ by
      rw [peterssonInnerLevel_smul_right, hf.2 g hg, mul_zero]⟩

/-- The `𝔭`-new subspace `S_k^{\mathrm{new}, 𝔭}(𝔫, χ) := (S_k^{\mathrm{old}, 𝔭}(𝔫, χ))ᗮ`. -/
def newSpaceAt (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : Submodule ℂ (AdelicFn F) where
  carrier := {f | f ∈ CuspFormsChar k 𝔫 χ ∧
    ∀ g ∈ oldSpaceAt k 𝔫 χ 𝔭, peterssonInnerLevel k (K1 𝔫) g f = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun g _ ↦ peterssonInnerLevel_zero_right k (K1 𝔫) g⟩
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨Submodule.add_mem _ h₁.1 h₂.1, fun g hg ↦ by
      have hg' : g ∈ CuspForms k (K1 𝔫) :=
        CuspFormsChar_le_CuspForms k 𝔫 χ
          (oldSpace_le_CuspFormsChar k 𝔫 χ (oldSpaceAt_le_oldSpace k 𝔫 χ 𝔭 hg))
      have hadd := peterssonInner_add_right ⟨g, hg'⟩
        ⟨f₁, CuspFormsChar_le_CuspForms k 𝔫 χ h₁.1⟩ ⟨f₂, CuspFormsChar_le_CuspForms k 𝔫 χ h₂.1⟩
      change peterssonInner k 𝔫 ⟨g, hg'⟩
        (⟨f₁, CuspFormsChar_le_CuspForms k 𝔫 χ h₁.1⟩ + ⟨f₂, CuspFormsChar_le_CuspForms k 𝔫 χ h₂.1⟩) = 0
      rw [hadd, peterssonInner, peterssonInner, h₁.2 g hg, h₂.2 g hg, add_zero]⟩
  smul_mem' a {f} hf :=
    ⟨Submodule.smul_mem _ a hf.1, fun g hg ↦ by
      rw [peterssonInnerLevel_smul_right, hf.2 g hg, mul_zero]⟩

/-! ### Orthogonal splitting and good-Hecke invariance -/

omit [NumberField.IsTotallyReal F] in
theorem charOnIdeal_comp_narrowClassMap {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) :
    charOnIdeal (χ₀.comp (narrowClassMap hdiv)) v.asIdeal = charOnIdeal χ₀ v.asIdeal := by
  have hn : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v) v.isPrime hndvd
  have hm : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔪) :=
    mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v) v.isPrime
      (fun hd ↦ hndvd (dvd_trans hd hdiv))
  simp only [charOnIdeal, hn, hm, ↓reduceDIte, MonoidHom.comp_apply, narrowClassMap]
  congr 2; rw [classMap_idealClass]
  exact congrArg (idealClass (narrowRayModulus 𝔪))
    (Subtype.ext (coe_integralIdealsPrimeToInclusion _ _))

omit [NumberField.IsTotallyReal F] in
theorem heckeQ_levelRaiseQ_comm_of_not_dvd {A : Type*} [CommRing A] (k : ℤ)
    {𝔫 𝔪 𝔡 : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ 𝔡.1)
    {ψ₁ : NarrowRayClassGroup 𝔫 →* Aˣ} {ψ₀ : NarrowRayClassGroup 𝔪 →* Aˣ}
    (hchar : charOnIdeal ψ₁ v.asIdeal = charOnIdeal ψ₀ v.asIdeal) (c : QExpansion F A) :
    heckeQ k 𝔫 ψ₁ (primeIdeal0 v) (levelRaiseQ 𝔡 c) =
      levelRaiseQ 𝔡 (heckeQ k 𝔪 ψ₀ (primeIdeal0 v) c) := by
  classical
  have hcop : IsCoprime 𝔡.1 v.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    by_contra htop
    exact hndvd (Ideal.dvd_iff_le.mpr
      (le_sup_right.trans ((v.isPrime.isMaximal v.ne_bot).eq_of_le htop le_sup_left).ge))
  have pd : ∀ {a b : Ideal (𝓞 F)}, v.asIdeal ∣ a * b ↔ v.asIdeal ∣ a ∨ v.asIdeal ∣ b := fun {a b} ↦ by
    simp only [Ideal.dvd_iff_le]; exact v.isPrime.mul_le
  have mc : ∀ {𝔯 a b : (Ideal (𝓞 F))⁰}, 𝔯 * a = 𝔯 * b → a = b := fun {𝔯 _ _} h ↦
    Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔯.2) (congrArg Subtype.val h))
  ext 𝔞
  · have hda : 𝔡.1 ∣ 𝔞.1 * v.asIdeal ↔ 𝔡.1 ∣ 𝔞.1 :=
      ⟨hcop.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h v.asIdeal⟩
    have hqa (hd : 𝔡.1 ∣ 𝔞.1) : v.asIdeal ∣ (idealDiv 𝔞 𝔡).1 ↔ v.asIdeal ∣ 𝔞.1 := by
      conv_rhs => rw [congrArg Subtype.val (idealDiv_spec hd), Submonoid.coe_mul, pd]
      exact ⟨Or.inr, fun h ↦ Or.elim h (fun hc ↦ absurd hc hndvd) id⟩
    have hdq (hq : v.asIdeal ∣ 𝔞.1) : 𝔡.1 ∣ (idealDiv 𝔞 (primeIdeal0 v)).1 ↔ 𝔡.1 ∣ 𝔞.1 := by
      conv_rhs => rw [congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 v) hq), Submonoid.coe_mul]
      exact ⟨fun h ↦ dvd_mul_of_dvd_right h _, hcop.dvd_of_dvd_mul_left⟩
    simp only [heckeQ, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff,
      primeIdeal0_val, Submonoid.coe_mul, hda, hchar]
    by_cases hd : 𝔡.1 ∣ 𝔞.1 <;> by_cases hq : v.asIdeal ∣ 𝔞.1
    · have ha : idealDiv (𝔞 * primeIdeal0 v) 𝔡 = idealDiv 𝔞 𝔡 * primeIdeal0 v :=
        mc (by rw [← idealDiv_spec (𝔮 := 𝔡) (by simpa [Submonoid.coe_mul] using hda.mpr hd),
          ← mul_assoc, ← idealDiv_spec hd])
      have hb : idealDiv (idealDiv 𝔞 (primeIdeal0 v)) 𝔡 = idealDiv (idealDiv 𝔞 𝔡) (primeIdeal0 v) :=
        mc (𝔯 := primeIdeal0 v * 𝔡) (by rw [mul_assoc,
          ← idealDiv_spec (𝔮 := 𝔡) ((hdq hq).mpr hd),
          ← idealDiv_spec (𝔮 := primeIdeal0 v) hq, mul_comm (primeIdeal0 v) 𝔡, mul_assoc,
          ← idealDiv_spec (𝔮 := primeIdeal0 v) ((hqa hd).mpr hq), ← idealDiv_spec hd])
      simp [hd, hq, (hdq hq).mpr hd, (hqa hd).mpr hq, ha, hb]
    · have ha : idealDiv (𝔞 * primeIdeal0 v) 𝔡 = idealDiv 𝔞 𝔡 * primeIdeal0 v :=
        mc (by rw [← idealDiv_spec (𝔮 := 𝔡) (by simpa [Submonoid.coe_mul] using hda.mpr hd),
          ← mul_assoc, ← idealDiv_spec hd])
      simp [hd, hq, (hqa hd).not.mpr hq, ha]
    · simp [hd, hq, (hdq hq).not.mpr hd]
    · simp [hd, hq]
  · simp only [heckeQ, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.const, primeIdeal0_val]
    rw [hchar, mul_right_comm _ (NarrowClassGroup.mk0 (primeIdeal0 v))⁻¹ (NarrowClassGroup.mk0 𝔡),
      mul_right_comm _ (NarrowClassGroup.mk0 (primeIdeal0 v)) (NarrowClassGroup.mk0 𝔡)]

theorem heckeT_levelRaise_eq {k : ℤ} (hk : 1 ≤ k) {𝔫 𝔪 𝔡 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔪.1 ∣ 𝔫.1) (h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ : χ₀.comp (narrowClassMap hdiv) = χ)
    {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {g : AdelicFn F}
    (hg : g ∈ CuspFormsChar k 𝔪 χ₀) (hlr : levelRaise k 𝔡 g ∈ CuspFormsChar k 𝔫 χ) :
    heckeT k 𝔫 (primeIdeal0 v) (levelRaise k 𝔡 g) = levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 v) g) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  refine qExp_injOn P k 𝔫 (CuspFormsChar_le_ModularFormsChar k 𝔫 χ (heckeT_mem_CuspFormsChar hlr)).1
    (ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h𝔡))
      (levelRaise_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ (heckeT_mem_CuspFormsChar hg)).1)) ?_
  rw [qExp_heckeT P hk (𝔮 := primeIdeal0 v) v.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hlr),
    qExp_levelRaise P (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg).1,
    qExp_levelRaise P (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ (heckeT_mem_CuspFormsChar hg)).1,
    qExp_heckeT P hk (𝔮 := primeIdeal0 v) v.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg)]
  exact heckeQ_levelRaiseQ_comm_of_not_dvd k
    (fun hd ↦ hndvd (dvd_trans (dvd_mul_of_dvd_right hd 𝔪.1) h𝔡))
    (hχ ▸ charOnIdeal_comp_narrowClassMap hdiv hndvd) (qExp P k g)

private theorem sup_orthogonal_of_submodule {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} :
    ∀ (n : ℕ) (V : Submodule ℂ (CuspForms (F := F) k (K1 𝔫))), Module.finrank ℂ V = n →
      ∀ f : CuspForms (F := F) k (K1 𝔫), ∃ w ∈ V, ∀ g ∈ V, peterssonInner k 𝔫 g (f - w) = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hn f
    by_cases hbot : V = ⊥
    · exact ⟨0, V.zero_mem, fun g hg ↦ by
        rw [hbot, Submodule.mem_bot] at hg; subst hg; simp [peterssonInner, peterssonInnerLevel_zero_left]⟩
    · obtain ⟨e, heV, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let φ : CuspForms (F := F) k (K1 𝔫) →ₗ[ℂ] ℂ :=
        ⟨⟨fun g ↦ peterssonInner k 𝔫 e g, peterssonInner_add_right e⟩,
          fun a g ↦ peterssonInner_smul_right a e g⟩
      have hee : φ e ≠ 0 := fun h ↦ he0 (peterssonInner_definite h)
      let V' := V ⊓ LinearMap.ker φ
      have hlt : V' < V := lt_of_le_of_ne inf_le_left fun heq ↦
        hee (LinearMap.mem_ker.mp ((heq ▸ heV : e ∈ V').2))
      obtain ⟨w', hw'V', hw'⟩ := ih (Module.finrank ℂ V')
        (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) V' rfl (f - (φ f / φ e) • e)
      refine ⟨(φ f / φ e) • e + w', V.add_mem (V.smul_mem _ heV) hw'V'.1, fun g hgV ↦ ?_⟩
      have h_e : peterssonInner k 𝔫 e (f - ((φ f / φ e) • e + w')) = 0 := by
        rw [show f - ((φ f / φ e) • e + w') = (f - (φ f / φ e) • e) - w' by rw [sub_sub]]
        change φ ((f - (φ f / φ e) • e) - w') = 0
        rw [map_sub, LinearMap.mem_ker.mp hw'V'.2, sub_zero]; simp [div_mul_cancel₀ _ hee]
      have h_g' : peterssonInner k 𝔫 (g - (φ g / φ e) • e) (f - ((φ f / φ e) • e + w')) = 0 := by
        simpa [sub_sub] using hw' _ ⟨V.sub_mem hgV (V.smul_mem _ heV),
          LinearMap.mem_ker.mpr (by simp [div_mul_cancel₀ _ hee])⟩
      rw [show g = (φ g / φ e) • e + (g - (φ g / φ e) • e) by simp, peterssonInner_add_left,
        peterssonInner_smul_left, h_e, h_g', mul_zero, add_zero]

theorem exists_orth_decomp {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (W : Submodule ℂ (AdelicFn F)) (hW : W ≤ CuspFormsChar k 𝔫 χ) {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    ∃ w ∈ W, ∃ u ∈ CuspFormsChar k 𝔫 χ,
      (∀ g ∈ W, peterssonInnerLevel k (K1 𝔫) g u = 0) ∧ f = w + u := by
  let f₀ : CuspForms (F := F) k (K1 𝔫) := ⟨f, CuspFormsChar_le_CuspForms k 𝔫 χ hf⟩
  obtain ⟨w₀, hw₀, hw₀_orth⟩ :=
    sup_orthogonal_of_submodule _ (W.comap (CuspForms (F := F) k (K1 𝔫)).subtype) rfl f₀
  exact ⟨w₀.1, hw₀, (f₀ - w₀).1, (CuspFormsChar k 𝔫 χ).sub_mem hf (hW hw₀),
    fun g hgW ↦ hw₀_orth ⟨g, CuspFormsChar_le_CuspForms k 𝔫 χ (hW hgW)⟩ hgW,
    (add_sub_cancel w₀.1 f).symm⟩

theorem newSpace_le_CuspFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    newSpace (F := F) k 𝔫 χ ≤ CuspFormsChar k 𝔫 χ :=
  fun _ h ↦ h.1

theorem inf_oldSpace_newSpace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    oldSpace (F := F) k 𝔫 χ ⊓ newSpace k 𝔫 χ = ⊥ :=
  eq_bot_iff.mpr fun f ⟨h1, h2⟩ ↦ congrArg Subtype.val
    (peterssonInner_definite (f := ⟨f, CuspFormsChar_le_CuspForms k 𝔫 χ h2.1⟩) (h2.2 f h1))

theorem sup_oldSpace_newSpace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    oldSpace (F := F) k 𝔫 χ ⊔ newSpace k 𝔫 χ = CuspFormsChar k 𝔫 χ := by
  refine le_antisymm (sup_le (oldSpace_le_CuspFormsChar k 𝔫 χ) (newSpace_le_CuspFormsChar k 𝔫 χ))
    fun f hf ↦ ?_
  obtain ⟨w, hw, u, huC, hu_orth, rfl⟩ :=
    exists_orth_decomp (oldSpace k 𝔫 χ) (oldSpace_le_CuspFormsChar k 𝔫 χ) hf
  exact Submodule.add_mem_sup hw ⟨huC, hu_orth⟩

theorem heckeT_mem_oldSpace {k : ℤ} (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {f : AdelicFn F} (hf : f ∈ oldSpace k 𝔫 χ) :
    heckeT k 𝔫 (primeIdeal0 v) f ∈ oldSpace k 𝔫 χ := by
  change f ∈ (oldSpace k 𝔫 χ).comap (heckeT k 𝔫 (primeIdeal0 v))
  refine (iSup_le fun 𝔪 ↦ iSup_le fun hdiv ↦ iSup_le fun hne ↦ iSup_le fun χ₀ ↦ iSup_le fun hχ ↦
    iSup_le fun 𝔡 ↦ iSup_le fun h𝔡 ↦ ?_ :
      oldSpace k 𝔫 χ ≤ (oldSpace k 𝔫 χ).comap (heckeT k 𝔫 (primeIdeal0 v))) hf
  rintro _ ⟨g, hg, rfl⟩
  have hlr : levelRaise k 𝔡 g ∈ oldSpace k 𝔫 χ := Submodule.mem_iSup_of_mem 𝔪 <|
    Submodule.mem_iSup_of_mem hdiv <| Submodule.mem_iSup_of_mem hne <|
    Submodule.mem_iSup_of_mem χ₀ <| Submodule.mem_iSup_of_mem hχ <|
    Submodule.mem_iSup_of_mem 𝔡 <| Submodule.mem_iSup_of_mem h𝔡 <| Submodule.mem_map_of_mem hg
  rw [Submodule.mem_comap, heckeT_levelRaise_eq hk hdiv h𝔡 hχ hndvd hg
    (oldSpace_le_CuspFormsChar k 𝔫 χ hlr)]
  exact Submodule.mem_iSup_of_mem 𝔪 <| Submodule.mem_iSup_of_mem hdiv <|
    Submodule.mem_iSup_of_mem hne <| Submodule.mem_iSup_of_mem χ₀ <|
    Submodule.mem_iSup_of_mem hχ <| Submodule.mem_iSup_of_mem 𝔡 <|
    Submodule.mem_iSup_of_mem h𝔡 <| Submodule.mem_map_of_mem (heckeT_mem_CuspFormsChar hg)

theorem heckeT_mem_newSpace {k : ℤ} (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {f : AdelicFn F} (hf : f ∈ newSpace k 𝔫 χ) :
    heckeT k 𝔫 (primeIdeal0 v) f ∈ newSpace k 𝔫 χ := by
  refine ⟨heckeT_mem_CuspFormsChar hf.1, fun g hg ↦ ?_⟩
  have h1 := heckeT_adjoint χ v hndvd g f (oldSpace_le_CuspFormsChar k 𝔫 χ hg) hf.1
  rw [show peterssonInner k 𝔫 ⟨heckeT k 𝔫 (primeIdeal0 v) g,
      heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hg))⟩
    ⟨f, CuspFormsChar_le_CuspForms k 𝔫 χ hf.1⟩ = 0 from hf.2 _ (heckeT_mem_oldSpace hk hndvd hg)] at h1
  have hmem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v) v.isPrime hndvd
  exact (mul_eq_zero.mp h1.symm).resolve_left
    (inv_ne_zero (by simp only [charOnIdeal, hmem, ↓reduceDIte, ne_eq, Units.ne_zero, not_false_eq_true]))

/-! ### Eigenform coefficient vanishing & Multiplicity One -/

/-- If `f ∈ S_k(𝔫, χ)` is a `T_v`-eigenform for all `v ∉ S` (`v ∤ 𝔫`) with `c(1, f) = 0`, then
`c(𝔪, f) = 0` for all `𝔪` coprime to `S ∪ {v ∣ 𝔫}`. -/
theorem coeff_eq_zero_of_coeff_one_eq_zero_of_eigenform (P : PolarizationData F) {k : ℤ}
    (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hc1 : (qExp P k f).coeff 1 = 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (𝔪 : (Ideal (𝓞 F))⁰) (hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔪.1)
    (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) :
    (qExp P k f).coeff 𝔪 = 0 := by
  classical
  have hmain : ∀ (N : ℕ) (𝔪 : (Ideal (𝓞 F))⁰), Ideal.absNorm 𝔪.1 = N →
      (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔪.1) →
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) →
      (qExp P k f).coeff 𝔪 = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro 𝔪 rfl hS h𝔫
      by_cases htop : 𝔪.1 = ⊤
      · rw [show 𝔪 = 1 from Subtype.ext (by simpa using htop)]; exact hc1
      · obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal 𝔪.1 htop
        have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
        let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭.isPrime, fun hb ↦ h𝔪0 (le_bot_iff.mp (hb ▸ hle))⟩
        have hvm : v.asIdeal ∣ 𝔪.1 := Ideal.dvd_iff_le.mpr hle
        obtain ⟨a, ha⟩ := heig v (fun hv ↦ hS v hv hvm) (fun hv ↦ h𝔫 v hv hvm)
        let 𝔪₀ := idealDiv 𝔪 (primeIdeal0 v)
        have hm_eq : 𝔪 = primeIdeal0 v * 𝔪₀ := idealDiv_spec hvm
        have hv1 : 1 < Ideal.absNorm v.asIdeal := by
          have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
          have := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top; omega
        have hlt_mul : ∀ {𝔟 : (Ideal (𝓞 F))⁰},
            Ideal.absNorm 𝔟.1 < Ideal.absNorm (primeIdeal0 v * 𝔟).1 := fun {𝔟} ↦ by
          rw [Submonoid.coe_mul, map_mul]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
            (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔟.2))) hv1
        have hlt0 : Ideal.absNorm 𝔪₀.1 < Ideal.absNorm 𝔪.1 := by rw [hm_eq]; exact hlt_mul
        have hS0 (w) (hw : w ∈ S) : ¬ w.asIdeal ∣ 𝔪₀.1 :=
          fun hwm ↦ hS w hw (dvd_trans hwm (by rw [hm_eq]; exact dvd_mul_left _ _))
        have h𝔫0 (w : HeightOneSpectrum (𝓞 F)) (hw : w.asIdeal ∣ 𝔫.1) : ¬ w.asIdeal ∣ 𝔪₀.1 :=
          fun hwm ↦ h𝔫 w hw (dvd_trans hwm (by rw [hm_eq]; exact dvd_mul_left _ _))
        have hc0 : (qExp P k f).1 𝔪₀ = 0 := ih _ hlt0 𝔪₀ rfl hS0 h𝔫0
        have hq := congrArg (fun c : QExpansion F ℂ ↦ c.coeff 𝔪₀)
          (qExp_heckeT P hk (𝔮 := primeIdeal0 v) v.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf))
        rw [show qExp P k (heckeT k 𝔫 (primeIdeal0 v) f) = a • qExp P k f from by
          rw [ha]; exact (qExpLinear P k).map_smul a
            ⟨f, ModularForms_le_holomorphic k (K1 𝔫) (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf).1⟩] at hq
        simp only [QExpansion.coeff, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, heckeQ,
          LinearMap.coe_mk, AddHom.coe_mk] at hq
        rw [hc0, mul_zero, show 𝔪₀ * primeIdeal0 v = 𝔪 by rw [mul_comm, ← hm_eq]] at hq
        by_cases hv0 : (primeIdeal0 v).1 ∣ 𝔪₀.1
        · let 𝔪₁ := idealDiv 𝔪₀ (primeIdeal0 v)
          have hm0_eq : 𝔪₀ = primeIdeal0 v * 𝔪₁ := idealDiv_spec hv0
          have hc1' : (qExp P k f).1 𝔪₁ = 0 := ih _ (lt_trans (by rw [hm0_eq]; exact hlt_mul) hlt0) 𝔪₁ rfl
            (fun w hw hwm ↦ hS0 w hw (dvd_trans hwm (by rw [hm0_eq]; exact dvd_mul_left _ _)))
            (fun w hw hwm ↦ h𝔫0 w hw (dvd_trans hwm (by rw [hm0_eq]; exact dvd_mul_left _ _)))
          rw [ite_eq_left hv0, hc1', mul_zero, add_zero] at hq; exact hq.symm
        · rw [ite_eq_right hv0, add_zero] at hq; exact hq.symm
  exact hmain (Ideal.absNorm 𝔪.1) 𝔪 rfl hS h𝔫

/-- **Multiplicity One (`c(1, f) ≠ 0`):** every nonzero good-Hecke eigenform in `newSpace k 𝔫 χ`
has nonzero first Fourier coefficient `c(1, f) ≠ 0`. -/
theorem coeff_one_ne_zero_of_mem_newSpace_eigenform (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ newSpace k 𝔫 χ) (heig : IsGoodHeckeEigenform k 𝔫 χ f) :
    (qExp P k f).coeff 1 ≠ 0 := by
  intro hc1
  have hold := mem_oldSpace_of_forall_coprime_coeff_eq_zero P hk hf.1 fun 𝔪 h𝔪 ↦
    coeff_eq_zero_of_coeff_one_eq_zero_of_eigenform P hk ∅ hf.1 hc1
      (fun v _ hv ↦ heig.2.2 v hv) 𝔪 (fun _ h ↦ absurd h (Finset.notMem_empty _)) h𝔪
  exact heig.2.1 (by
    have h : f ∈ oldSpace k 𝔫 χ ⊓ newSpace k 𝔫 χ := ⟨hold, hf⟩
    rwa [inf_oldSpace_newSpace, Submodule.mem_bot] at h)

/-- **Multiplicity One (uniqueness up to scalar):** two good-Hecke eigenforms in `newSpace k 𝔫 χ`
with the same eigenvalues outside a finite set `S` are scalar multiples of each other. -/
theorem multiplicityOne_newSpace (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ newSpace k 𝔫 χ) (hf₂ : f₂ ∈ newSpace k 𝔫 χ)
    (heig₁ : IsGoodHeckeEigenform k 𝔫 χ f₁) (heig₂ : IsGoodHeckeEigenform k 𝔫 χ f₂)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hagree : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f₁ = a • f₁ ∧
        heckeT k 𝔫 (primeIdeal0 v) f₂ = a • f₂) :
    ∃ c : ℂ, c ≠ 0 ∧ f₁ = c • f₂ := by
  have hc1 := coeff_one_ne_zero_of_mem_newSpace_eigenform P hk hf₁ heig₁
  have hc2 := coeff_one_ne_zero_of_mem_newSpace_eigenform P hk hf₂ heig₂
  let c : ℂ := (qExp P k f₁).coeff 1 / (qExp P k f₂).coeff 1
  let d : AdelicFn F := f₁ - c • f₂
  have hd_new : d ∈ newSpace k 𝔫 χ :=
    (newSpace k 𝔫 χ).sub_mem hf₁ ((newSpace k 𝔫 χ).smul_mem c hf₂)
  have hd1 : (qExp P k d).coeff 1 = 0 := by
    have hsub : qExp P k d = qExp P k f₁ - c • qExp P k f₂ :=
      (show (qExpLinear P k) ⟨d, ModularForms_le_holomorphic k (K1 𝔫)
          (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hd_new.1).1⟩ =
        (qExpLinear P k) (⟨f₁, ModularForms_le_holomorphic k (K1 𝔫)
          (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf₁.1).1⟩ -
          c • ⟨f₂, ModularForms_le_holomorphic k (K1 𝔫)
            (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf₂.1).1⟩) from rfl).trans
        (by rw [map_sub, map_smul]; rfl)
    rw [hsub]; change (qExp P k f₁).coeff 1 - c * (qExp P k f₂).coeff 1 = 0
    rw [show c * (qExp P k f₂).coeff 1 = (qExp P k f₁).coeff 1 from div_mul_cancel₀ _ hc2, sub_self]
  have hd_old : d ∈ oldSpace k 𝔫 χ :=
    mem_oldSpace_of_forall_notMem_coeff_eq_zero P hk hd_new.1 S fun 𝔪 hS h𝔫 ↦
      coeff_eq_zero_of_coeff_one_eq_zero_of_eigenform P hk S hd_new.1 hd1
        (fun v hvS hv𝔫 ↦ let ⟨a, ha₁, ha₂⟩ := hagree v hvS hv𝔫
          ⟨a, by simp only [d, map_sub, map_smul, ha₁, ha₂, smul_sub, smul_comm a c]⟩) 𝔪 hS h𝔫
  have hbot : d ∈ oldSpace k 𝔫 χ ⊓ newSpace k 𝔫 χ := ⟨hd_old, hd_new⟩
  rw [inf_oldSpace_newSpace, Submodule.mem_bot] at hbot
  exact ⟨c, div_ne_zero hc1 hc2, sub_eq_zero.mp hbot⟩

end Lib.HilbertModularForms
