module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

/-!
# Generalized `W₁` `p`-Unramified Constant Terms

Removes the `Squarefree (imprimitivePart ψ)` / `IsCoprime` restriction from
`EisensteinConstTermProp.constTerm_W1_pUnram`, giving a uniform constant-term formula for
`analyticWk P 1 𝔠 T ∅ ψ .one` on `CuspPUnram p 𝔫` whenever `supp(𝔠) ⊆ S_p`, `𝔠 ≠ 1`,
and `T ∩ S_p = ∅`. Also bridges `rayCharToMathlibHecke` and `galCharToHecke`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix nonZeroDivisors NumberField

section HeckeBridge

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

theorem rayCharToMathlibHecke_comp_artin [IsAbelianGalois F H] {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    rayCharToMathlibHecke (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)) =
      galCharToHecke F H χ := by
  ext c
  simp [rayCharToMathlibHecke, galCharToHecke, HeckeCharacter.ofRayClassCharacter_apply,
    rayClassArtinMap_rayClassQuotient]

theorem rayCharLValue_comp_artin [IsAbelianGalois F H] {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) (χ : (H ≃ₐ[F] H) →* ℂˣ) (s : ℂ) :
    rayCharLValue (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)) s =
      New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) s := by
  dsimp only [rayCharLValue]; congr 1; exact rayCharToMathlibHecke_comp_artin hadm χ

theorem rayCharPrimEval_eq_zero_of_mem_conductor {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ (narrowRayModulus (finiteConductor0 ψ)).support) :
    rayCharPrimEval ψ v = 0 := by
  classical
  dsimp only [rayCharPrimEval]; rw [ite_eq_right]; intro hunr
  let hψ := HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) ψ
  have hfin : hψ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ
  have hcond_eq : hψ.conductor hfin = RayClassCharacter.conductor ψ :=
    HeckeCharacter.conductor_ofRayClassCharacter ψ hfin
  have hpos : 0 < hψ.conductorExponent v := by
    rw [← HeckeCharacter.exponent_conductor hfin v, hcond_eq]
    exact Modulus.exponent_pos_of_mem_support (by rw [Modulus.mem_support_iff] at hv ⊢; exact hv)
  have hzero : hψ.conductorExponent v = 0 := by
    rw [HeckeCharacter.conductorExponent_eq_zero_iff]; intro u hu
    have hval1 : Valued.v (u : v.adicCompletion F) = 1 :=
      ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp hu).1
    have hu_mem : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr hval1.le
    have huinv_mem : u.inv ∈ v.adicCompletionIntegers F := by
      change ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hval1, inv_one]
    let u₀ : (v.adicCompletionIntegers F)ˣ :=
      ⟨⟨u.val, hu_mem⟩, ⟨u.inv, huinv_mem⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
    have hu_eq : Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u₀ = u := Units.ext rfl
    have h1 := NumberField.HeckeCharacter.isUnramifiedAt_iff.mp hunr u₀
    apply Units.ext
    simpa [rayCharToMathlibHecke, hψ, HeckeCharacter.finiteComponent_apply, hu_eq] using h1
  omega

end HeckeBridge

section W1PUnram

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem evalSignedChar_congr_of_hecke {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h𝔫 : 𝔫₁ = 𝔫₂)
    {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}
    (hχ : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁ =
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₂) χ₂)
    (x : F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar χ₁ x I = evalSignedChar χ₂ x I := by
  subst h𝔫
  have hχeq : χ₁ = χ₂ := MonoidHom.ext fun c ↦ by
    obtain ⟨y, rfl⟩ := rayClassQuotient_surjective (narrowRayModulus 𝔫₁) c
    have := congrArg (fun f : HeckeCharacter F ↦ f y) hχ
    simpa [HeckeCharacter.ofRayClassCharacter_apply] using this
  subst hχeq; rfl

private theorem analyticWk_eq_of_same_support (hEis : EisensteinConstTermProp)
    (P : PolarizationData F) {𝔠 𝔠_ψ : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    {ψ : NarrowRayClassGroup 𝔠 →* ℂˣ} {ψ_red : NarrowRayClassGroup 𝔠_ψ →* ℂˣ}
    (hψ : IsTotallyOddChar ψ) (hodd_red : IsTotallyOddChar ψ_red)
    (hdiv_ψ : narrowRayModulus 𝔠_ψ ∣ narrowRayModulus 𝔠)
    (hsupp_eq : (narrowRayModulus 𝔠_ψ).support = (narrowRayModulus 𝔠).support)
    (hψ_eq : ψ = RayClassCharacter.induced hdiv_ψ ψ_red) :
    analyticWk P 1 𝔠 T ∅ ψ .one = analyticWk P 1 𝔠_ψ T ∅ ψ_red .one := by
  classical
  have hsign1 (w : {w : InfinitePlace F // w.IsReal}) :
      charSign (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) w = 0 := by
    simp [charSign, map_one]
  have hhas1 : HasEisensteinVariant P 1 𝔠 ∅ ψ .one :=
    hEis.hasEisenstein F P 1 le_rfl 𝔠 1 ψ 1 (fun w ↦ by simp [hψ w, hsign1 w]) (by omega)
  have hhas_red : HasEisensteinVariant P 1 𝔠_ψ ∅ ψ_red .one :=
    hEis.hasEisenstein F P 1 le_rfl 𝔠_ψ 1 ψ_red 1 (fun w ↦ by simp [hodd_red w, hsign1 w]) (by omega)
  have h𝔫_dvd : (wkLevel 𝔠_ψ T ∅ .one).1 ∣ (wkLevel 𝔠 T ∅ .one).1 :=
    mul_dvd_mul_right (Modulus.dvd_iff.mp hdiv_ψ).1 _
  refine eq_of_qExp_coeff_eq P one_ne_zero (wkLevel 𝔠 T ∅ .one)
    (ModularFormsChar_le 1 _ _ (analyticWk_mem_char P 1 𝔠 T ∅ ψ .one hhas1))
    (ModularForms_antitone 1 (K1_antitone_of_dvd h𝔫_dvd)
      (ModularFormsChar_le 1 _ _ (analyticWk_mem_char P 1 𝔠_ψ T ∅ ψ_red .one hhas_red))) ?_
  rw [qExp_coeff_analyticWk P 1 𝔠 T ∅ ψ .one hhas1,
    qExp_coeff_analyticWk P 1 𝔠_ψ T ∅ ψ_red .one hhas_red]
  have hchar (I : Ideal (𝓞 F)) : charOnIdeal ψ I = charOnIdeal ψ_red I := by
    have hψc : ψ = ψ_red.comp (classMap hdiv_ψ) :=
      MonoidHom.ext fun x ↦ by rw [hψ_eq, RayClassCharacter.induced_apply, MonoidHom.comp_apply]
    rw [hψc, charOnIdeal_comp_classMap]
    unfold charDeplete; split_ifs with hcop
    · rfl
    · symm; apply charOnIdeal_eq_zero_of_not_coprime; intro hmem
      exact hcop fun v hv hd ↦ (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hmem)).2
        v (hsupp_eq.symm ▸ hv) hd
  funext 𝔪
  simp only [wkCoeff, wkCoeffGen, smoothT, smoothCoeff, eisSum, charDeplete_empty, hchar]

omit [NumberField.IsTotallyReal F] in
private theorem jset_and_delta_pUnram (P : PolarizationData F) (p : ℕ)
    {𝔠 𝔠₀ 𝔠_ψ : (Ideal (𝓞 F))⁰} {T S₁ : Finset (HeightOneSpectrum (𝓞 F))}
    (hS₁ : ∀ v, v ∈ S₁ ↔ v ∈ (narrowRayModulus 𝔠).support ∧ v ∉ (narrowRayModulus 𝔠₀).support)
    (h𝔠₀_dvd_𝔠 : 𝔠₀.1 ∣ 𝔠.1) (h𝔠_ψ_dvd_𝔠 : 𝔠_ψ.1 ∣ 𝔠.1)
    (hsupp_eq : (narrowRayModulus 𝔠_ψ).support = (narrowRayModulus 𝔠).support)
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (p : 𝓞 F) ∈ v.asIdeal)
    (hT_p : ∀ v ∈ T, (p : 𝓞 F) ∉ v.asIdeal)
    {𝒜 : CuspRep F} (h𝒜_unram : 𝒜.toCusp P (wkLevel 𝔠 T ∅ .one) ∈ CuspPUnram p (wkLevel 𝔠 T ∅ .one)) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    let 𝔫_ψ := wkLevel 𝔠_ψ T ∅ .one
    JSet P 𝔫_ψ (prodIdeal S₁) 𝒜 = ∅ ∧
    JSetCompl P 𝔫_ψ (prodIdeal S₁) 𝒜 = S₁ ∧
    deltaCInfty P (𝔠₀ * prodIdeal T) 𝔫_ψ 𝒜 = deltaCInfty P 𝔫 𝔫 𝒜 := by
  classical
  intro 𝔫 𝔫_ψ
  have hpPart_𝔫 : pPartIdeal p 𝔫 = 𝔠 := (pPartIdeal_wkLevel_eq p h𝔠_p hT_p).2
  have hS₀_sub : (narrowRayModulus 𝔠₀).support ⊆ (narrowRayModulus 𝔠).support := fun v hv ↦
    (Modulus.mem_support_iff _ v).mpr (((Modulus.mem_support_iff _ v).mp hv).trans h𝔠₀_dvd_𝔠)
  have h𝔫_ψ_dvd : 𝔫_ψ.1 ∣ 𝔫.1 := mul_dvd_mul_right h𝔠_ψ_dvd_𝔠 _
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    rw [JSet, Finset.mem_filter] at hv
    have hvS : v ∈ (narrowRayModulus 𝔠).support :=
      ((hS₁ v).mp (prime_dvd_prodIdeal_iff.mp ((Modulus.mem_support_iff _ v).mp hv.1))).1
    have hle0 := hv.2 v dvd_rfl (dvd_mul_of_dvd_left
      ((Modulus.mem_support_iff _ v).mp (hsupp_eq.symm ▸ hvS)) _)
    have hinf := h𝒜_unram v; rw [hpPart_𝔫] at hinf
    have hexp_pos : 0 < min ((narrowRayModulus 𝔠).exponent v) ((narrowRayModulus 𝔫).exponent v) :=
      lt_min (Modulus.exponent_pos_of_mem_support hvS)
        (Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v).mpr
          (dvd_mul_of_dvd_left ((Modulus.mem_support_iff _ v).mp hvS) _)))
    have hlt1 : WithZero.exp (-((min ((narrowRayModulus 𝔠).exponent v)
        ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
    rw [max_eq_right hle0] at hinf
    have h1ne : invCol (cuspRepToGL P 𝒜) 1 v ≠ 0 := fun h10 ↦ by
      have h00 : invCol (cuspRepToGL P 𝒜) 0 v = 0 :=
        Valued.v.zero_iff.mp (le_antisymm (by simpa [h10] using hle0) zero_le)
      have hdet0 : ((↑(cuspRepToGL P 𝒜)⁻¹.det : 𝔸ᶠ[𝓞 F, F]) v) = 0 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        change invCol (cuspRepToGL P 𝒜) 0 v * _ - _ * invCol (cuspRepToGL P 𝒜) 1 v = 0
        simp [h00, h10]
      exact coe_units_apply_ne_zero (cuspRepToGL P 𝒜)⁻¹.det v hdet0
    exact not_lt.mpr hinf (by simpa using mul_lt_mul_of_pos_right hlt1 (Valued.v.pos_iff.mpr h1ne))
  · ext v; rw [JSetCompl, Finset.mem_filter, Modulus.mem_support_iff]
    change v.asIdeal ∣ (prodIdeal S₁).1 ∧ _ ↔ _
    rw [prime_dvd_prodIdeal_iff]
    refine ⟨fun h ↦ h.1, fun hv1 ↦ ⟨hv1, fun w ↦ ?_⟩⟩
    by_cases hw : w = v
    · subst hw; have hvS : w ∈ (narrowRayModulus 𝔠).support := ((hS₁ w).mp hv1).1
      have h := h𝒜_unram w; rw [hpPart_𝔫] at h
      refine h.trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
      have he1 : (narrowRayModulus (primeIdeal0 w)).exponent w = 1 := by
        simp [narrowRayModulus_exponent_primeIdeal0]
      have hec := Modulus.exponent_pos_of_mem_support hvS
      have hen := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff (narrowRayModulus 𝔫) w).mpr
        (dvd_mul_of_dvd_left ((Modulus.mem_support_iff _ w).mp hvS) _))
      have henψ := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff (narrowRayModulus 𝔫_ψ) w).mpr
        (dvd_mul_of_dvd_left ((Modulus.mem_support_iff _ w).mp (hsupp_eq.symm ▸ hvS)) _))
      have hmin1 : 1 ≤ min ((narrowRayModulus 𝔠).exponent w) ((narrowRayModulus 𝔫).exponent w) :=
        le_min hec hen
      have hmin2 : min 1 ((narrowRayModulus 𝔫_ψ).exponent w) = 1 := min_eq_left henψ
      rw [he1, hmin2]
      exact Int.neg_le_neg (Int.ofNat_le.mpr hmin1)
    · have he0 : (narrowRayModulus (primeIdeal0 v)).exponent w = 0 := by
        simp [narrowRayModulus_exponent_primeIdeal0, hw]
      simp [he0]
  · simp only [deltaCInfty]; congr 1; apply propext; constructor
    · intro h v
      by_cases hvS : v ∈ (narrowRayModulus 𝔠).support
      · have hu := h𝒜_unram v; rw [hpPart_𝔫] at hu
        have hle : (narrowRayModulus 𝔫).exponent v ≤ (narrowRayModulus 𝔠).exponent v := by
          have hvT : v ∉ T := fun hT ↦ hT_p v hT (h𝔠_p v hvS)
          simp [𝔫, wkLevel, narrowRayModulus_exponent_mul, narrowRayModulus_exponent_prodIdeal, hvT]
        refine hu.trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
        rw [min_self]; change -((min ((narrowRayModulus 𝔠).exponent v) ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ) ≤
          -((narrowRayModulus 𝔫).exponent v : ℤ)
        omega
      · refine (h v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
        have hec : (narrowRayModulus 𝔠).exponent v = 0 :=
          not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hvS)
        have hec0 : (narrowRayModulus 𝔠₀).exponent v = 0 :=
          not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp fun h0 ↦ hvS (hS₀_sub h0))
        have hecp : (narrowRayModulus 𝔠_ψ).exponent v = 0 :=
          not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp (hsupp_eq.symm ▸ hvS))
        simp only [𝔫, 𝔫_ψ, wkLevel, narrowRayModulus_exponent_mul, hec, hec0, hecp, zero_add]; omega
    · intro h v
      refine (h v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
      have h1 : (𝔠₀ * prodIdeal T).1 ∣ 𝔫.1 := mul_dvd_mul_right h𝔠₀_dvd_𝔠 _
      have hm1 := Modulus.exponent_mono (𝔪 := narrowRayModulus (𝔠₀ * prodIdeal T))
        (𝔫 := narrowRayModulus 𝔫) (Modulus.dvd_iff.mpr ⟨h1, Finset.Subset.refl _⟩) v
      have hm2 := Modulus.exponent_mono (𝔪 := narrowRayModulus 𝔫_ψ) (𝔫 := narrowRayModulus 𝔫)
        (Modulus.dvd_iff.mpr ⟨h𝔫_ψ_dvd, Finset.Subset.refl _⟩) v
      omega

/-- Removes `Squarefree (imprimitivePart ψ)` / `IsCoprime` from `hEis.constTerm_W1_pUnram` and
simplifies `normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T ∅ ψ .one) 𝒜` on `CuspPUnram p 𝔫`. -/
theorem analyticWk_constTerm_pUnram_general (hEis : EisensteinConstTermProp)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] {𝔠 : (Ideal (𝓞 F))⁰}
    {T : Finset (HeightOneSpectrum (𝓞 F))} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (hψ : IsTotallyOddChar ψ) (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (p : 𝓞 F) ∈ v.asIdeal)
    (h𝔠_ne1 : 𝔠 ≠ 1) (hT_p : ∀ v ∈ T, (p : 𝓞 F) ∉ v.asIdeal) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 →
      normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T ∅ ψ .one) 𝒜 =
        deltaCInfty P 𝔫 𝔫 𝒜 *
          evalSignedChar (rayCharPrimFin ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
          (rayCharLValueST ψ (narrowRayModulus 𝔠).support T 0 / (2 : ℂ) ^ Module.finrank ℚ F) := by
  classical
  intro 𝔫 𝒜 h𝒜_unram
  have hpPart_𝔫 : pPartIdeal p 𝔫 = 𝔠 := (pPartIdeal_wkLevel_eq p h𝔠_p hT_p).2
  set 𝔠₀ := finiteConductor0 ψ
  set S := (narrowRayModulus 𝔠).support
  set S₀ := (narrowRayModulus 𝔠₀).support
  set S₁ := S \ S₀
  set 𝔠_ψ : (Ideal (𝓞 F))⁰ := 𝔠₀ * prodIdeal S₁
  have h𝔠₀_dvd_𝔠 : 𝔠₀.1 ∣ 𝔠.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψ)).1
  have hS₀_sub : S₀ ⊆ S := fun v hv ↦
    (Modulus.mem_support_iff _ v).mpr (((Modulus.mem_support_iff _ v).mp hv).trans h𝔠₀_dvd_𝔠)
  have h𝔠_ψ_dvd_𝔠 : 𝔠_ψ.1 ∣ 𝔠.1 := narrowRayModulus_dvd_of_exponent_le fun v ↦ by
    rw [narrowRayModulus_exponent_mul, narrowRayModulus_exponent_prodIdeal]
    by_cases hv : v ∈ S₁
    · have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
      have he0 : (narrowRayModulus 𝔠₀).exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp (Finset.mem_sdiff.mp hv).2)
      have heS := Modulus.exponent_pos_of_mem_support hvS
      simp [hv, he0]; omega
    · simp only [hv, ↓reduceIte, add_zero]
      exact Modulus.exponent_mono (𝔪 := narrowRayModulus 𝔠₀) (𝔫 := narrowRayModulus 𝔠)
        (Modulus.dvd_iff.mpr ⟨h𝔠₀_dvd_𝔠, Finset.Subset.refl _⟩) v
  have hsupp_eq : (narrowRayModulus 𝔠_ψ).support = S := by
    ext v; rw [Modulus.mem_support_iff_exponent_ne_zero, narrowRayModulus_exponent_mul,
      narrowRayModulus_exponent_prodIdeal]
    by_cases hv0 : v ∈ S₀
    · have hvS : v ∈ S := hS₀_sub hv0
      have hv1 : v ∉ S₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hv0
      have hpos := Modulus.exponent_pos_of_mem_support hv0
      simp only [hv1, ↓reduceIte, add_zero, hvS, iff_true]; omega
    · have he0 : (narrowRayModulus 𝔠₀).exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hv0)
      by_cases hvS : v ∈ S
      · have hv1 : v ∈ S₁ := Finset.mem_sdiff.mpr ⟨hvS, hv0⟩; simp [he0, hv1, hvS]
      · have hv1 : v ∉ S₁ := fun h ↦ hvS (Finset.mem_sdiff.mp h).1; simp [he0, hv1, hvS]
  have hdiv_ψ : narrowRayModulus 𝔠_ψ ∣ narrowRayModulus 𝔠 :=
    Modulus.dvd_iff.mpr ⟨h𝔠_ψ_dvd_𝔠, Finset.Subset.refl _⟩
  set ψ_red : NarrowRayClassGroup 𝔠_ψ →* ℂˣ :=
    RayClassCharacter.induced (narrowRayModulus_dvd_mul 𝔠₀ (prodIdeal S₁)) (rayCharPrimFin ψ)
  have hψ_eq : ψ = RayClassCharacter.induced hdiv_ψ ψ_red := by
    have h1 := RayClassCharacter.induced_primitiveCharacter ψ
    rw [← h1]
    apply MonoidHom.ext; intro x
    simp only [ψ_red, rayCharPrimFin, RayClassCharacter.induced_apply]
    congr 1
    rw [← MonoidHom.comp_apply, classMap_comp_classMap, ← MonoidHom.comp_apply, classMap_comp_classMap]
  have h𝔠₀_red : finiteConductor0 ψ_red = 𝔠₀ :=
    Subtype.ext (congrArg Modulus.finitePart (by rw [← RayClassCharacter.conductor_induced hdiv_ψ ψ_red, ← hψ_eq]))
  have himp_red : imprimitivePart ψ_red = prodIdeal S₁ := by
    rw [imprimitivePart, h𝔠₀_red]
    apply ideal0_eq_of_forall_exponent_eq; intro v
    have hmul : 𝔠_ψ = 𝔠₀ * idealDiv 𝔠_ψ 𝔠₀ := idealDiv_spec (dvd_mul_right 𝔠₀.1 (prodIdeal S₁).1)
    have hexp := congrArg (fun I ↦ (narrowRayModulus I).exponent v) hmul
    rw [narrowRayModulus_exponent_mul, narrowRayModulus_exponent_mul] at hexp; omega
  have hof_red : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠_ψ) ψ_red =
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ :=
    (HeckeCharacter.ofRayClassCharacter_induced hdiv_ψ ψ_red).symm.trans
      (congrArg (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠)) hψ_eq.symm)
  have hhecke_red : rayCharToMathlibHecke ψ_red = rayCharToMathlibHecke ψ := by
    ext c; exact congrArg (fun f : HeckeCharacter F ↦ (f c : ℂ)) hof_red
  have hodd_red : IsTotallyOddChar ψ_red := fun w ↦ by
    change (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠_ψ) ψ_red).infinityType.realParity w = 1
    rw [hof_red]; exact hψ w
  have hcop_red : IsCoprime (finiteConductor0 ψ_red).1 (imprimitivePart ψ_red).1 := by
    rw [h𝔠₀_red, himp_red]
    refine isCoprime_of_disjoint_support (Finset.disjoint_left.mpr fun v hv0 hv1 ↦ ?_)
    exact (Finset.mem_sdiff.mp (prime_dvd_prodIdeal_iff.mp ((Modulus.mem_support_iff _ v).mp hv1))).2 hv0
  set 𝔫_ψ := wkLevel 𝔠_ψ T ∅ .one
  have h𝔫_ψ_dvd : 𝔫_ψ.1 ∣ 𝔫.1 := mul_dvd_mul_right h𝔠_ψ_dvd_𝔠 _
  have h𝔠_ψ_p : ∀ v ∈ (narrowRayModulus 𝔠_ψ).support, (p : 𝓞 F) ∈ v.asIdeal := by
    rw [hsupp_eq]; exact h𝔠_p
  have hpPart_ψ : pPartIdeal p 𝔫_ψ = 𝔠_ψ := (pPartIdeal_wkLevel_eq p h𝔠_ψ_p hT_p).2
  have h𝔠_ψ_ne1 : 𝔠_ψ ≠ 1 := fun h1 ↦ h𝔠_ne1 <| ideal0_eq_of_forall_exponent_eq fun v ↦ by
    rw [narrowRayModulus_exponent_one]; by_contra hne
    have hvS : v ∈ S := (Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne
    rw [← hsupp_eq, h1] at hvS
    exact absurd ((Modulus.mem_support_iff_exponent_ne_zero _ v).mp hvS)
      (by simp [narrowRayModulus_exponent_one])
  have hW_eq := analyticWk_eq_of_same_support hEis P (T := T) hψ hodd_red hdiv_ψ hsupp_eq hψ_eq
  have hhas_red : HasEisensteinVariant P 1 𝔠_ψ ∅ ψ_red .one :=
    hEis.hasEisenstein F P 1 le_rfl 𝔠_ψ 1 ψ_red 1
      (fun w ↦ by rw [hodd_red w]; simp [charSign, map_one]) (by omega)
  have h𝒜_unram_ψ : 𝒜.toCusp P 𝔫_ψ ∈ CuspPUnram p 𝔫_ψ := by
    change cuspInftyPred (pPartIdeal p 𝔫_ψ) 𝔫_ψ (cuspRepToGL P 𝒜); rw [hpPart_ψ]; intro v
    have h := h𝒜_unram v; rw [hpPart_𝔫] at h
    refine h.trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le)
    have h1 := Modulus.exponent_mono hdiv_ψ v
    have h2 := Modulus.exponent_mono (𝔪 := narrowRayModulus 𝔫_ψ) (𝔫 := narrowRayModulus 𝔫)
      (Modulus.dvd_iff.mpr ⟨h𝔫_ψ_dvd, Finset.Subset.refl _⟩) v
    omega
  rw [hW_eq, normConstTerm_eq_of_dvd P h𝔫_ψ_dvd
    (ModularFormsChar_le 1 𝔫_ψ _ (analyticWk_mem_char P 1 𝔠_ψ T ∅ ψ_red .one hhas_red)) 𝒜]
  have hct := hEis.constTerm_W1_pUnram F P p 𝔠_ψ T ψ_red hodd_red
    (himp_red ▸ squarefree_prodIdeal S₁) hcop_red (pPartIdeal_wkLevel_eq p h𝔠_ψ_p hT_p).1
    (by rwa [hpPart_ψ]) (by rw [hpPart_ψ]) 𝒜 h𝒜_unram_ψ
  obtain ⟨hJ_empty, hJc_eq, hdelta_eq⟩ :=
    jset_and_delta_pUnram P p (fun v ↦ Finset.mem_sdiff) h𝔠₀_dvd_𝔠 h𝔠_ψ_dvd_𝔠 hsupp_eq h𝔠_p hT_p h𝒜_unram
  have hof_prim : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 ψ_red))
      (rayCharPrimFin ψ_red)⁻¹ =
      HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠₀) (rayCharPrimFin ψ)⁻¹ := by
    rw [map_inv, map_inv]; congr 1
    have h1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠₀) (rayCharPrimFin ψ) =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ := by
      rw [rayCharPrimFin, HeckeCharacter.ofRayClassCharacter_induced,
        ← HeckeCharacter.ofRayClassCharacter_induced (RayClassCharacter.conductor_dvd ψ),
        RayClassCharacter.induced_primitiveCharacter]
    have h2 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 ψ_red))
        (rayCharPrimFin ψ_red) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠_ψ) ψ_red := by
      rw [rayCharPrimFin, HeckeCharacter.ofRayClassCharacter_induced,
        ← HeckeCharacter.ofRayClassCharacter_induced (RayClassCharacter.conductor_dvd ψ_red),
        RayClassCharacter.induced_primitiveCharacter]
    exact h2.trans (hof_red.trans h1.symm)
  have heval_eq := evalSignedChar_congr_of_hecke h𝔠₀_red hof_prim 𝒜.a (cuspB P 𝒜)⁻¹
  have hprod_S : ∏ v ∈ S₁, ((1 : ℂ) - rayCharPrimEval ψ_red v) =
      ∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval ψ v) := by
    have hev (v : HeightOneSpectrum (𝓞 F)) : rayCharPrimEval ψ_red v = rayCharPrimEval ψ v := by
      simp [rayCharPrimEval, hhecke_red]
    simp_rw [hev]; rw [← Finset.prod_sdiff hS₀_sub]
    have h1 : ∏ v ∈ S₀, ((1 : ℂ) - rayCharPrimEval ψ v) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by rw [rayCharPrimEval_eq_zero_of_mem_conductor ψ hv, sub_zero]
    rw [h1, mul_one]
  have hL_eq : rayCharLValueST ψ_red ∅ T 0 = rayCharLValueST ψ ∅ T 0 := by
    simp only [rayCharLValueST, rayCharLValue, rayCharPrimEval, hhecke_red]
  rw [hct, heval_eq, himp_red, h𝔠₀_red, hJ_empty, Finset.prod_empty, mul_one, hJc_eq, hdelta_eq,
    hprod_S, hL_eq]
  simp only [rayCharLValueST, Finset.prod_empty, mul_one, neg_zero, cpow_zero, mul_one]
  ring

end W1PUnram

end Lib.HilbertModularForms.Silliman
