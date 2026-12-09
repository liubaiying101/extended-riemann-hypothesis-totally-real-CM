module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelDepletion
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaisedPrim
import Lib.HilbertModularForms.Eisenstein.Analytic.NormConstTerm

/-! Constant terms of level-raised imprimitive Eisenstein series (`DK21 Thm 4.7/4.8`). -/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms
section Helpers
open Classical TauCeti.ClassFieldTheory
section
variable {F : Type} [Field F] [NumberField F]

private theorem prodIdeal_primesDivNotDiv_eq {𝔫₂ : (Ideal (𝓞 F))⁰} (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsq : Squarefree (imprimitivePart χ₂).1) (hcop : IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1) :
    prodIdeal (primesDivNotDiv 𝔫₂ (finiteConductor0 χ₂)) = imprimitivePart χ₂ := by
  let 𝔟₀ := finiteConductor0 χ₂; let 𝔟₁ := imprimitivePart χ₂; let S := primesDivNotDiv 𝔫₂ 𝔟₀
  have hspec : 𝔟₀ * 𝔟₁ = 𝔫₂ := (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1).symm
  have hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ 𝔟₁.1 := fun v ↦ by
    simp only [S, primesDivNotDiv, Finset.mem_sdiff, Modulus.mem_support_iff, narrowRayModulus_finitePart]
    rw [← congrArg Subtype.val hspec, Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le]
    exact ⟨fun ⟨h, hn0⟩ ↦ h.resolve_left hn0, fun h1 ↦ ⟨Or.inr h1, fun h0 ↦ v.isPrime.ne_top <|
      top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop).symm.trans_le (sup_le (Ideal.le_of_dvd h0) (Ideal.le_of_dvd h1)))⟩⟩
  obtain ⟨b, hb⟩ := prodIdeal_dvd_iff.mpr fun v hv ↦ (hS v).mp hv
  have hb_top : b = ⊤ := by
    by_contra hbne; obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal b hbne
    let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, fun hb_bot ↦
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔟₁.2 : 𝔟₁.1 ≠ ⊥) (by simp [hb, bot_unique (hb_bot ▸ hm_le)])⟩
    exact v.isPrime.ne_top (Ideal.isUnit_iff.mp (hsq v.asIdeal (hb ▸ mul_dvd_mul
      (prime_dvd_prodIdeal_iff.mpr ((hS v).mpr (hb ▸ dvd_mul_of_dvd_right (Ideal.dvd_iff_le.mpr hm_le) _))) (Ideal.dvd_iff_le.mpr hm_le))))
  exact Subtype.ext (by rw [hb, hb_top, ← Ideal.one_eq_top, mul_one])

private theorem prod_filter_support_mul (a b : (Ideal (𝓞 F))⁰) (hcop : IsCoprime a.1 b.1)
    (p : HeightOneSpectrum (𝓞 F) → Prop) (f : HeightOneSpectrum (𝓞 F) → ℂ) :
    ∏ v ∈ (narrowRayModulus (a * b)).support.filter p, f v =
      (∏ v ∈ (narrowRayModulus a).support.filter p, f v) * (∏ v ∈ (narrowRayModulus b).support.filter p, f v) := by
  have hd : Disjoint (narrowRayModulus a).support (narrowRayModulus b).support :=
    Finset.disjoint_left.mpr fun v ha hb ↦ v.isPrime.ne_top (top_le_iff.mp <| (Ideal.isCoprime_iff_sup_eq.mp hcop).symm.trans_le
      (sup_le (Ideal.le_of_dvd ((Modulus.mem_support_iff _ v).mp ha)) (Ideal.le_of_dvd ((Modulus.mem_support_iff _ v).mp hb))))
  have hu : (narrowRayModulus (a * b)).support = (narrowRayModulus a).support ∪ (narrowRayModulus b).support := by
    ext v; simp [Modulus.mem_support_iff, Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le]
  rw [hu, Finset.filter_union]; exact Finset.prod_union (Finset.disjoint_filter_filter hd)

private theorem prod_jSet_mul (P : PolarizationData F) (𝔫 a b : (Ideal (𝓞 F))⁰) (hcop : IsCoprime a.1 b.1) (𝒜 : CuspRep F) (f : HeightOneSpectrum (𝓞 F) → ℂ) :
    ∏ v ∈ JSet P 𝔫 (a * b) 𝒜, f v = (∏ v ∈ JSet P 𝔫 a 𝒜, f v) * (∏ v ∈ JSet P 𝔫 b 𝒜, f v) := prod_filter_support_mul a b hcop _ f

private theorem prod_jSetCompl_mul (P : PolarizationData F) (𝔫 a b : (Ideal (𝓞 F))⁰) (hcop : IsCoprime a.1 b.1) (𝒜 : CuspRep F) (f : HeightOneSpectrum (𝓞 F) → ℂ) :
    ∏ v ∈ JSetCompl P 𝔫 (a * b) 𝒜, f v = (∏ v ∈ JSetCompl P 𝔫 a 𝒜, f v) * (∏ v ∈ JSetCompl P 𝔫 b 𝒜, f v) := prod_filter_support_mul a b hcop _ f

private theorem charOnIdeal_primFin_eq {𝔫₂ : (Ideal (𝓞 F))⁰} (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔫₂.1) :
    charOnIdeal (rayCharPrimFin χ₂) v.asIdeal = charOnIdeal χ₂ v.asIdeal := by
  have h0 : ¬ v.asIdeal ∣ (finiteConductor0 χ₂).1 := fun hd ↦ hv (dvd_trans hd (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1)
  rw [← rayCharPrimEval_eq_charOnIdeal (rayCharPrimFin χ₂) h0, rayCharPrimEval_eq_of_hecke (hecke_primFin χ₂) v, rayCharPrimEval_eq_charOnIdeal χ₂ hv]

private theorem charOnIdeal_prodIdeal {𝔠 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    charOnIdeal ψ (prodIdeal T).1 = ∏ v ∈ T, charOnIdeal ψ v.asIdeal := by
  induction T using Finset.induction with
  | empty => rw [prodIdeal_empty, OneMemClass.coe_one, charOnIdeal_one, Finset.prod_empty]
  | @insert v s hv ih => rw [prodIdeal_insert hv, Submonoid.coe_mul, primeIdeal0_val, charOnIdeal_mul, Finset.prod_insert hv, ih]

private theorem absNorm_prodIdeal_zpow {k : ℤ} (hk : 1 ≤ k) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat = ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1) := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  induction T using Finset.induction with
  | empty => simp [prodIdeal]
  | @insert v s hv ih => rw [prodIdeal_insert hv, Submonoid.coe_mul, primeIdeal0_val, map_mul, Nat.cast_mul, mul_zpow, Finset.prod_insert hv, ih]

private theorem idealMemPrimeTo {𝔫 : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔫.1) :
    v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
  Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw hd ↦
    hv ((HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd))).symm ▸ ((Modulus.mem_support_iff _ w).mp hw))⟩)

private theorem charOnIdeal_inducedProdChar_eval {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    {v : HeightOneSpectrum (𝓞 F)} (hv1 : ¬ v.asIdeal ∣ 𝔫₁.1) (hv2 : ¬ v.asIdeal ∣ 𝔫₂.1) :
    charOnIdeal (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂) v.asIdeal = charOnIdeal χ₁ v.asIdeal * charOnIdeal χ₂ v.asIdeal := by
  have h12 : ¬ v.asIdeal ∣ (𝔫₁ * 𝔫₂).1 := fun h ↦ by
    rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le] at h; exact h.elim (fun h' ↦ hv1 (Ideal.dvd_iff_le.mpr h')) (fun h' ↦ hv2 (Ideal.dvd_iff_le.mpr h'))
  simp only [charOnIdeal, idealMemPrimeTo hv1, idealMemPrimeTo hv2, idealMemPrimeTo h12, ↓reduceDIte, inducedProdChar, MonoidHom.mul_apply, MonoidHom.comp_apply, classMap_idealClass, Units.val_mul]
  exact congrArg₂ (· * ·) (congrArg (fun y ↦ (χ₁ (idealClass _ y) : ℂ)) (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion])))
    (congrArg (fun y ↦ (χ₂ (idealClass _ y) : ℂ)) (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion])))

private theorem charOnIdeal_inv_of_not_dvd {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔫.1) :
    charOnIdeal χ⁻¹ v.asIdeal = (charOnIdeal χ v.asIdeal)⁻¹ := by simp [charOnIdeal, idealMemPrimeTo hv]

private theorem hecke_inducedProdChar_right {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) :
    rayCharToMathlibHecke (inducedProdChar 𝔫₁ (finiteConductor0 χ₂) χ₁ (rayCharPrimFin χ₂)⁻¹) = rayCharToMathlibHecke (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) := by
  let hmod : narrowRayModulus (𝔫₁ * finiteConductor0 χ₂) ∣ narrowRayModulus (𝔫₁ * 𝔫₂) :=
    Modulus.dvd_iff.mpr ⟨mul_dvd_mul_left _ (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1, Finset.Subset.rfl⟩
  have hind : inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹ = (inducedProdChar 𝔫₁ (finiteConductor0 χ₂) χ₁ (rayCharPrimFin χ₂)⁻¹).comp (classMap hmod) := by
    ext x; have hc := congrArg (fun f : NarrowRayClassGroup 𝔫₂ →* ℂˣ ↦ (f (idealClass (narrowRayModulus 𝔫₂) (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) x)) : ℂ)) (rayCharPrimFin_comp_classMap χ₂)
    simp only [RayClassCharacter.onIdeals_apply, MonoidHom.comp_apply, classMap_idealClass, inducedProdChar, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val] at hc ⊢
    rw [← hc]; exact congrArg₂ (· * ·) (congrArg (fun y ↦ (χ₁ (idealClass _ y) : ℂ)) (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion])))
      (congrArg (·⁻¹) (congrArg (fun y ↦ (rayCharPrimFin χ₂ (idealClass _ y) : ℂ)) (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion]))))
  rw [hind, hecke_comp_classMap]

private theorem hecke_inducedProdChar_left {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) :
    rayCharToMathlibHecke (inducedProdChar (finiteConductor0 χ₂) 𝔫₁ (rayCharPrimFin χ₂) χ₁⁻¹) = rayCharToMathlibHecke (inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹) := by
  let hmod : narrowRayModulus (finiteConductor0 χ₂ * 𝔫₁) ∣ narrowRayModulus (𝔫₂ * 𝔫₁) :=
    Modulus.dvd_iff.mpr ⟨mul_dvd_mul_right (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1 _, Finset.Subset.rfl⟩
  have hind : inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹ = (inducedProdChar (finiteConductor0 χ₂) 𝔫₁ (rayCharPrimFin χ₂) χ₁⁻¹).comp (classMap hmod) := by
    ext x; have hc := congrArg (fun f : NarrowRayClassGroup 𝔫₂ →* ℂˣ ↦ (f (idealClass (narrowRayModulus 𝔫₂) (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_mul 𝔫₂ 𝔫₁) x)) : ℂ)) (rayCharPrimFin_comp_classMap χ₂)
    simp only [RayClassCharacter.onIdeals_apply, MonoidHom.comp_apply, classMap_idealClass, inducedProdChar, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val] at hc ⊢
    rw [← hc]; exact congrArg₂ (· * ·) (congrArg (fun y ↦ (rayCharPrimFin χ₂ (idealClass _ y) : ℂ)) (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion])))
      (congrArg (·⁻¹) (congrArg (fun y ↦ (χ₁ (idealClass _ y) : ℂ)) (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion]))))
  rw [hind, hecke_comp_classMap]

end

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem evalSignedChar_eq_of_hecke {c₁ c₂ : (Ideal (𝓞 F))⁰} (h : c₁ = c₂) {f₁ : NarrowRayClassGroup c₁ →* ℂˣ} {f₂ : NarrowRayClassGroup c₂ →* ℂˣ}
    (hf : rayCharToMathlibHecke f₁ = rayCharToMathlibHecke f₂) (x : F) (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : evalSignedChar f₁ x J = evalSignedChar f₂ x J := by
  subst h; have hfeq : f₁ = f₂ := HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus c₁)
    (by ext y; exact congrArg (fun g : NumberField.HeckeCharacter (𝓞 F) F ↦ g y) hf)
  rw [hfeq]

private theorem eisPVal_primFin_right (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜 : CuspRep F) (S' T : Finset (HeightOneSpectrum (𝓞 F))) :
    eisPVal P k χ₁ χ₂ 𝒜 S' T = eisPVal P k χ₁ (rayCharPrimFin χ₂) 𝒜 ∅ T *
      ∏ v ∈ S', ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹))⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1)) := by
  have hfc : finiteConductor0 (rayCharPrimFin χ₂) = finiteConductor0 χ₂ := Subtype.ext (congrArg Modulus.finitePart (conductor_rayCharPrimFin χ₂))
  have hh := hecke_inducedProdChar_right χ₁ χ₂; have hh_prim := (hecke_primFin _).trans (hh.trans (hecke_primFin (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)).symm)
  have hTp : (∏ v ∈ T, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-k))) =
      ∏ v ∈ T, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₁ (finiteConductor0 χ₂) χ₁ (rayCharPrimFin χ₂)⁻¹)) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-k)) :=
    Finset.prod_congr rfl fun v _ ↦ by rw [rayCharPrimEval_eq_of_hecke hh_prim v]
  simp only [eisPVal]
  rw [evalSignedChar_eq_of_hecke hfc (hecke_inv_congr (hecke_primFin _)) 𝒜.a (cuspB P 𝒜)⁻¹, rayCharGaussSum_eq_of_hecke hh,
    rayCharGaussSum_eq_of_hecke (hecke_inv_congr (hecke_primFin χ₂)), rayCharLValue_eq_of_hecke (hecke_inv_congr hh_prim),
    hTp, hfc, congrArg (fun c : (Ideal (𝓞 F))⁰ ↦ (Ideal.absNorm c.1 : ℂ)) (finCond_eq_of_hecke hh), Finset.prod_empty, mul_one]; ring

private theorem eisPVal_primFin_left_of_C0Set (P : PolarizationData F) {𝔫 𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (hdvd : 𝔫₂.1 ∣ 𝔫.1) (hcop : IsCoprime 𝔫₁.1 𝔫₂.1) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    {𝒜 : CuspRep F} (h0 : 𝒜.toCusp P 𝔫 ∈ C0Set 𝔫₂ 𝔫) (S' T' : Finset (HeightOneSpectrum (𝓞 F))) :
    eisPVal P 1 χ₂ χ₁ 𝒜 S' T' = eisPVal P 1 (rayCharPrimFin χ₂) χ₁ 𝒜 S' ∅ *
      ∏ v ∈ T', ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹)) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 : ℤ))) := by
  let 𝔞₀ := finiteConductor0 χ₁; let J := periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔞₀)⁻¹
  have hev : evalSignedChar (rayCharPrimFin χ₂) (-𝒜.c) J = evalSignedChar χ₂ (-𝒜.c) J := by
    by_cases hn2 : 𝔫₂ = 1
    · have hb0 : finiteConductor0 χ₂ = 1 := Subtype.ext ((Ideal.isUnit_iff.mp (isUnit_of_dvd_one
        ((Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1.trans (by rw [hn2]; exact dvd_refl _)))).trans Ideal.one_eq_top.symm)
      exact evalSignedChar_eq_of_hecke (hb0.trans hn2.symm) (hecke_primFin χ₂) (-𝒜.c) J
    · have hc0 : 𝒜.c ≠ 0 := fun hc0_eq ↦ by
        obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ fun ht ↦ hn2 (Subtype.ext (ht.trans Ideal.one_eq_top.symm))
        let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, fun hbot ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (bot_unique (hbot ▸ hm_le))⟩
        have hvn2 : v.asIdeal ∣ 𝔫₂.1 := Ideal.dvd_iff_le.mpr hm_le
        exact (invCol_ne_zero_pair (cuspRepToGL P 𝒜) v).elim (· (Valued.v.zero_iff.mp (le_antisymm (by simpa [(invCol_cuspRepToGL P 𝒜 v).2, hc0_eq] using h0 v hvn2 (dvd_trans hvn2 hdvd)) zero_le))) (fun h ↦ h (by rw [(invCol_cuspRepToGL P 𝒜 v).2, hc0_eq, map_zero]))
      have hnc0 : -𝒜.c ≠ 0 := neg_ne_zero.mpr hc0
      let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 (-𝒜.c) hnc0) * J
      have hI_coe : (I : FractionalIdeal (𝓞 F)⁰ F) = (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * ((FractionalIdeal.mk0 F 𝔞₀ : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
        simp only [I, J, Units.val_mul, cuspC_coe_eq, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val, spanSingleton_neg_eq, mul_assoc]
      have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ Units.ne_zero I (by simp [hI_coe, hbot])
      have hI_n2 : I ∈ idealsPrimeTo (narrowRayModulus 𝔫₂) := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
        have hvn2 : v.asIdeal ∣ 𝔫₂.1 := (Modulus.mem_support_iff _ v).mp hv
        have ha0_cop : IsCoprime 𝔞₀.1 𝔫₂.1 := hcop.of_isCoprime_of_dvd_left (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1
        have hndvd_a : ¬ v.asIdeal ∣ 𝔞₀.1 := fun ha ↦ v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp ha0_cop).symm.trans_le (sup_le (Ideal.le_of_dvd ha) (Ideal.le_of_dvd hvn2))))
        have hndvd_c : ¬ v.asIdeal ∣ cuspC P 𝒜 := fun hdc ↦ not_le_of_gt ((cuspC_dvd_iff_val_lt P 𝒜 hc0 v).mp hdc) (h0 v hvn2 (dvd_trans hvn2 hdvd))
        rw [hI_coe, FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr hc_ne) (inv_ne_zero (Units.ne_zero (FractionalIdeal.mk0 F 𝔞₀))),
          FractionalIdeal.count_inv F v (FractionalIdeal.mk0 F 𝔞₀ : FractionalIdeal (𝓞 F)⁰ F), (FractionalIdeal.count_coeIdeal_eq_zero_iff hc_ne).mpr hndvd_c,
          FractionalIdeal.coe_mk0, (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔞₀.2)).mpr hndvd_a, neg_zero, add_zero]
      have hI_b0 : I ∈ idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₂)) := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦
        TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI_n2 v (Modulus.support_mono (narrowRayModulus_dvd_finiteConductor0 χ₂) hv)
      simp only [evalSignedChar, hnc0, ↓reduceDIte]; congr 1
      · refine Finset.prod_congr rfl fun w _ ↦ ?_; split_ifs <;> [rfl; rw [charSign_rayCharPrimFin]]
      · change charOnFracIdeal (rayCharPrimFin χ₂) I = charOnFracIdeal χ₂ I; simp only [charOnFracIdeal, hI_b0, hI_n2, ↓reduceDIte]
        have hc := congrArg (fun f : NarrowRayClassGroup 𝔫₂ →* ℂˣ ↦ (f (rayClassMk (narrowRayModulus 𝔫₂) ⟨I, hI_n2⟩) : ℂ)) (rayCharPrimFin_comp_classMap χ₂)
        rw [← hc, MonoidHom.comp_apply, classMap_rayClassMk]
        exact congrArg (fun x ↦ (rayCharPrimFin χ₂ (rayClassMk (narrowRayModulus (finiteConductor0 χ₂)) x) : ℂ))
          (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ ⟨I, hI_n2⟩).symm)
  have hh := hecke_inducedProdChar_left χ₁ χ₂; have hh_prim := (hecke_primFin _).trans (hh.trans (hecke_primFin (inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹)).symm)
  have hS' : (∏ v ∈ S', ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹))⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1))) =
      ∏ v ∈ S', ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar (finiteConductor0 χ₂) 𝔫₁ (rayCharPrimFin χ₂) χ₁⁻¹))⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1)) :=
    Finset.prod_congr rfl fun v _ ↦ by rw [rayCharPrimEval_eq_of_hecke (hecke_inv_congr hh_prim) v]
  simp only [eisPVal]
  rw [rayCharGaussSum_eq_of_hecke hh, hev, rayCharLValue_eq_of_hecke (hecke_inv_congr hh_prim),
    hS', congrArg (fun c : (Ideal (𝓞 F))⁰ ↦ (Ideal.absNorm c.1 : ℂ)) (finCond_eq_of_hecke hh), Finset.prod_empty, mul_one]

private theorem normConstTerm_levelRaised_deplete (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hsq2 : Squarefree (imprimitivePart χ₂).1) (hcop2 : IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1) (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧ RayClassCharacter.conductor χ₁ = Modulus.one F ∧ RayClassCharacter.conductor χ₂ = Modulus.one F)) (𝒜 : CuspRep F) :
    let 𝔟₀ := finiteConductor0 χ₂; let 𝔟₁ := imprimitivePart χ₂; let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩; let χ₂p := rayCharPrimFin χ₂; let S := primesDivNotDiv 𝔫₂ 𝔟₀
    (prodIdeal S = 𝔟₁) ∧ (𝔟₀ * 𝔟₁ = 𝔫₂) ∧ (𝔟₁.1 ∣ 𝔫₂.1) ∧ (IsCoprime 𝔟₁.1 𝔩.1) ∧ (Squarefree (𝔟₁ * 𝔩).1) ∧ (𝔫₁ * 𝔟₀ * (𝔟₁ * 𝔩) = 𝔫) ∧
    (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔪.1 → ¬ v.asIdeal ∣ 𝔫₂.1) ∧ (∀ T ∈ S.powerset, IsCoprime (prodIdeal T).1 𝔪.1) ∧
    normConstTerm P k 𝔫 (levelRaise k 𝔪 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
      ∑ T ∈ S.powerset, ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat) *
        normConstTerm P k 𝔫 (levelRaise k (prodIdeal T * 𝔪) (eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p)) 𝒜 := by
  intro 𝔟₀ 𝔟₁ 𝔫 χ₂p S
  have hspec : 𝔟₀ * 𝔟₁ = 𝔫₂ := (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1).symm
  have h𝔟₁ : 𝔟₁.1 ∣ 𝔫₂.1 := ⟨𝔟₀.1, by rw [mul_comm]; exact congrArg Subtype.val hspec.symm⟩
  have hprodS : prodIdeal S = 𝔟₁ := prodIdeal_primesDivNotDiv_eq χ₂ hsq2 hcop2
  have hcopl_b1 : IsCoprime 𝔟₁.1 𝔩.1 := hcopl.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_right h𝔟₁ 𝔫₁.1)
  have hneq : 𝔫₁ * 𝔟₀ * (𝔟₁ * 𝔩) = 𝔫 := by rw [show 𝔫 = 𝔫₁ * 𝔫₂ * 𝔩 from rfl, ← hspec]; ac_rfl
  have hEmem := ModularFormsChar_le k _ _ (eisensteinSeries_mem P k 𝔫₁ 𝔟₀ χ₁ χ₂p (hasEisenstein_all P k hk 𝔫₁ 𝔟₀ χ₁ χ₂p
    (fun w ↦ by dsimp only [χ₂p]; rw [charSign_rayCharPrimFin]; exact hsgn w) (by dsimp only [χ₂p]; rw [conductor_rayCharPrimFin]; exact hnotex)))
  have hlev : ∀ T ∈ S.powerset, levelRaise k (prodIdeal T * 𝔪) (eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p) ∈ ModularForms k (K1 𝔫) := fun T hT ↦
    ModularForms_antitone k (K1_antitone_of_dvd (by rw [← hneq, Submonoid.coe_mul, Submonoid.coe_mul]; exact mul_dvd_mul_left _ (mul_dvd_mul (hprodS ▸ prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hT)) hml))) (levelRaise_mem hEmem)
  refine ⟨hprodS, hspec, h𝔟₁, hcopl_b1, by rw [Submonoid.coe_mul]; exact squarefree_mul_iff.mpr ⟨hcopl_b1.isRelPrime, hsq2, hsql⟩, hneq,
    fun v hv h2 ↦ v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp ((hcopl.of_isCoprime_of_dvd_left (dvd_mul_left _ _)).of_isCoprime_of_dvd_right hml)).symm.trans_le (sup_le (Ideal.le_of_dvd h2) (Ideal.le_of_dvd hv)))),
    fun T hT ↦ hcopl_b1.of_isCoprime_of_dvd_left (hprodS ▸ prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hT)) |>.of_isCoprime_of_dvd_right hml, ?_⟩
  have hdep := eisensteinSeries_deplete_right P hk χ₁ χ₂ hsgn hnotex; dsimp only at hdep
  have hform : levelRaise k 𝔪 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂) = ∑ T ∈ S.powerset, ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat) •
      levelRaise k (prodIdeal T * 𝔪) (eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p) := by
    rw [hdep, map_sum]; exact Finset.sum_congr rfl fun T _ ↦ by rw [map_smul, ← levelRaise_mul hEmem]
  rw [hform, normConstTerm_sum P S.powerset _ (fun T hT ↦ Submodule.smul_mem _ _ (hlev T hT)) 𝒜]
  exact Finset.sum_congr rfl fun T hT ↦ normConstTerm_smul P _ (hlev T hT) 𝒜

private theorem levelRaised_term1_collapse (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ 𝔩 𝔫 : (Ideal (𝓞 F))⁰} (hspec_n : 𝔫 = 𝔫₁ * 𝔫₂ * 𝔩) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsq2 : Squarefree (imprimitivePart χ₂).1) (hcop2 : IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1) (hcop21 : IsCoprime (imprimitivePart χ₂).1 𝔫₁.1) (𝒜 : CuspRep F) :
    let 𝔟₀ := finiteConductor0 χ₂; let 𝔟₁ := imprimitivePart χ₂; let χ₂p := rayCharPrimFin χ₂; let S := primesDivNotDiv 𝔫₂ 𝔟₀
    eisPVal P k χ₁ χ₂p 𝒜 ∅ (JSet P 𝔫 (imprimitivePart χ₁) 𝒜) *
      (∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat *
        (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) * (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹)) =
      eisPVal P k χ₁ χ₂ 𝒜 (JSetCompl P 𝔫 𝔟₁ 𝒜) (JSet P 𝔫 (imprimitivePart χ₁) 𝒜) * (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) := by
  intro 𝔟₀ 𝔟₁ χ₂p S
  have h𝔟₁ : 𝔟₁.1 ∣ 𝔫₂.1 := ⟨𝔟₀.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1)⟩
  have hprodS : prodIdeal S = 𝔟₁ := prodIdeal_primesDivNotDiv_eq χ₂ hsq2 hcop2
  have hS_b1 : ∀ v ∈ S, v.asIdeal ∣ 𝔟₁.1 := fun v hv ↦ by rw [← hprodS]; exact prime_dvd_prodIdeal_iff.mpr hv
  have hS_n2 : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔟₀.1 := fun v hv ↦ (Modulus.mem_support_iff (narrowRayModulus 𝔟₀) v).not.mp (Finset.mem_sdiff.mp hv).2
  have hpart : ∀ v ∈ S, v.asIdeal ∣ 𝔫.1 := fun v hv ↦ by rw [hspec_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (hS_b1 v hv) h𝔟₁) _) _
  have hrw : ∀ T ∈ S.powerset, (-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat *
      (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) * (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) =
      (-1 : ℂ) ^ T.card * (∏ v ∈ T, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1))) *
      (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) * (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) :=
    fun T _ ↦ by rw [charOnIdeal_prodIdeal, absNorm_prodIdeal_zpow hk, Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl hrw, powerset_jSet_sum P 𝔫 S 𝒜 hpart (fun v ↦ charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1))
      (fun v ↦ (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) (fun v ↦ (charOnIdeal χ₁ v.asIdeal)⁻¹), hprodS]
  have hJ0 : (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1) * (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹)) =
      ∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := Finset.prod_congr rfl fun v hv ↦ by
    have hvS : v ∈ S := prime_dvd_prodIdeal_iff.mp <| by rw [hprodS]; exact (Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (charOnIdeal_ne_zero χ₂p (hS_n2 v hvS)), one_mul, ← zpow_neg, ← zpow_add₀ (absNorm_ne_zero_C v), show k - 1 + -k = -1 by ring, zpow_neg_one]
  have hJinf : (∏ v ∈ JSetCompl P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1) * (charOnIdeal χ₁ v.asIdeal)⁻¹)) =
      ∏ v ∈ JSetCompl P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹))⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1)) := Finset.prod_congr rfl fun v hv ↦ by
    have hvS : v ∈ S := prime_dvd_prodIdeal_iff.mp <| by rw [hprodS]; exact (Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1
    have hvn1 : ¬ v.asIdeal ∣ 𝔫₁.1 := fun h1 ↦ v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop21).symm.trans_le (sup_le (Ideal.le_of_dvd (hS_b1 v hvS)) (Ideal.le_of_dvd h1))))
    have hvn1b0 : ¬ v.asIdeal ∣ (𝔫₁ * 𝔟₀).1 := fun h ↦ by
      rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le] at h; exact h.elim (fun h' ↦ hvn1 (Ideal.dvd_iff_le.mpr h')) (fun h' ↦ hS_n2 v hvS (Ideal.dvd_iff_le.mpr h'))
    rw [rayCharPrimEval_eq_of_hecke (hecke_inv_congr ((hecke_primFin _).trans (hecke_inducedProdChar_right χ₁ χ₂).symm)) v, rayCharPrimEval_eq_charOnIdeal _ hvn1b0,
      charOnIdeal_inv_of_not_dvd _ hvn1b0, charOnIdeal_inducedProdChar_eval χ₁ χ₂p⁻¹ hvn1 (hS_n2 v hvS), charOnIdeal_inv_of_not_dvd χ₂p (hS_n2 v hvS), mul_inv, inv_inv]; ring
  rw [hJ0, hJinf, eisPVal_primFin_right P k χ₁ χ₂ 𝒜 (JSetCompl P 𝔫 𝔟₁ 𝒜) (JSet P 𝔫 (imprimitivePart χ₁) 𝒜)]; ring

end Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- DK21 Theorem 4.7(1) / published Theorem 4.8 (`k ≥ 2`, level-raised imprimitive
`E_k(χ₁, χ₂)|_𝔪`), matching `EisensteinConstTermProp.constTerm_levelRaised_gt_one`. -/
theorem constTerm_levelRaised_gt_one (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k)
    (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hcop0 : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1)
    (hsq1 : Squarefree (imprimitivePart χ₁).1)
    (hcop1 : IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1)
    (hsq2 : Squarefree (imprimitivePart χ₂).1)
    (hcop2 : IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1)
    (hcop21 : IsCoprime (imprimitivePart χ₂).1 𝔫₁.1)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
    let 𝔞₁ := imprimitivePart χ₁
    let 𝔟₀ := finiteConductor0 χ₂
    let 𝔟₁ := imprimitivePart χ₂
    normConstTerm P k 𝔫 (levelRaise k 𝔪 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
      deltaCInfty P 𝔟₀ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 (JSetCompl P 𝔫 𝔟₁ 𝒜) (JSet P 𝔫 𝔞₁ 𝒜) *
        (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
        (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) := by
  classical
  intro 𝔫 𝔞₁ 𝔟₀ 𝔟₁; let χ₂p := rayCharPrimFin χ₂; let S := primesDivNotDiv 𝔫₂ 𝔟₀
  obtain ⟨hprodS, _, _, _, hsq_b1l, hneq, hm_n2, hm_cop_S, hdep⟩ := normConstTerm_levelRaised_deplete P (by omega) χ₁ χ₂ hsgn hsq2 hcop2 hsql hcopl hml hnotex 𝒜
  change prodIdeal S = 𝔟₁ at hprodS
  have hcop_b1l : IsCoprime (𝔫₁ * 𝔟₀).1 (𝔟₁ * 𝔩).1 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact (hcop21.symm.mul_right (hcopl.of_isCoprime_of_dvd_left (dvd_mul_right _ _))).mul_left
      (hcop2.mul_right (hcopl.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_right (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1 _)))
  have hfc' : finiteConductor0 χ₂p = 𝔟₀ := Subtype.ext (congrArg Modulus.finitePart (conductor_rayCharPrimFin χ₂))
  have hterm : ∀ T ∈ S.powerset, ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat) *
        normConstTerm P k 𝔫 (levelRaise k (prodIdeal T * 𝔪) (eisensteinSeries P k 𝔫₁ 𝔟₀ χ₁ χ₂p)) 𝒜 =
      (deltaCInfty P 𝔟₀ 𝔫 𝒜 * (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) * (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹)) *
        (eisPVal P k χ₁ χ₂p 𝒜 ∅ (JSet P 𝔫 𝔞₁ 𝒜) * ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat *
            (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) * (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹))) := fun T hT ↦ by
    have hct := constTerm_levelRaised_prim_gt_one P hk 𝔫₁ 𝔟₀ (𝔟₁ * 𝔩) (prodIdeal T * 𝔪) χ₁ χ₂p
      (fun w ↦ by dsimp only [χ₂p]; rw [charSign_rayCharPrimFin]; exact hsgn w)
      (by change (RayClassCharacter.conductor χ₂p).finitePart = 𝔟₀.1; rw [conductor_rayCharPrimFin]; rfl) (hfc'.symm ▸ hcop0)
      hsq1 hcop1 hsq_b1l hcop_b1l (mul_dvd_mul (hprodS ▸ prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hT)) hml) (by dsimp only [χ₂p]; rw [conductor_rayCharPrimFin]; exact hnotex) 𝒜
    dsimp only at hct; rw [hneq] at hct
    rw [hct, prod_jSet_mul P _ (prodIdeal T) 𝔪 (hm_cop_S T hT), prod_jSetCompl_mul P _ (prodIdeal T) 𝔪 (hm_cop_S T hT),
      show (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) = ∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹ from
        Finset.prod_congr rfl fun v hv ↦ by rw [charOnIdeal_primFin_eq χ₂ (hm_n2 v ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))]]; ring
  rw [hdep, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, levelRaised_term1_collapse P (by omega) rfl χ₁ χ₂ hsq2 hcop2 hcop21 𝒜]; ring

/-- DK21 Theorem 4.7(2) / published Theorem 4.8 (`k = 1`, level-raised imprimitive
`E_1(χ₁, χ₂)|_𝔪`), matching `EisensteinConstTermProp.constTerm_levelRaised_eq_one`. -/
theorem constTerm_levelRaised_eq_one (P : PolarizationData F)
    (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign 1 χ₁ χ₂)
    (hcop : IsCoprime 𝔫₁.1 𝔫₂.1) (hsq1 : Squarefree (imprimitivePart χ₁).1)
    (hcop1 : IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1)
    (hsq2 : Squarefree (imprimitivePart χ₂).1)
    (hcop2 : IsCoprime (finiteConductor0 χ₂).1 (imprimitivePart χ₂).1)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    let 𝔟₀ := finiteConductor0 χ₂
    let 𝔟₁ := imprimitivePart χ₂
    normConstTerm P 1 𝔫 (levelRaise 1 𝔪 (eisensteinSeries P 1 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
      deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔟₀ 𝔫 𝒜 *
        eisPVal P 1 χ₁ χ₂ 𝒜 (JSetCompl P 𝔫 𝔟₁ 𝒜) (JSet P 𝔫 𝔞₁ 𝒜) *
        (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
        (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) +
      deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
        eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) (JSet P 𝔫 𝔟₁ 𝒜) *
        (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
        (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹) := by
  classical
  intro 𝔫 𝔞₀ 𝔞₁ 𝔟₀ 𝔟₁; let χ₂p := rayCharPrimFin χ₂; let S := primesDivNotDiv 𝔫₂ 𝔟₀
  obtain ⟨hprodS, hspec, h𝔟₁, _, hsq_b1l, hneq, hm_n2, hm_cop_S, hdep⟩ := normConstTerm_levelRaised_deplete P le_rfl χ₁ χ₂ hsgn hsq2 hcop2 hsql hcopl hml (fun ⟨_, h, _⟩ ↦ by norm_num at h) 𝒜
  change prodIdeal S = 𝔟₁ at hprodS; change 𝔟₀ * 𝔟₁ = 𝔫₂ at hspec
  have h𝔟₀ : 𝔟₀.1 ∣ 𝔫₂.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1
  have hcop_1b1 : IsCoprime 𝔫₁.1 𝔟₁.1 := hcop.of_isCoprime_of_dvd_right h𝔟₁
  have hcop_b1l : IsCoprime (𝔫₁ * 𝔟₀).1 (𝔟₁ * 𝔩).1 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact (hcop_1b1.mul_right (hcopl.of_isCoprime_of_dvd_left (dvd_mul_right _ _))).mul_left (hcop2.mul_right (hcopl.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_right h𝔟₀ _)))
  have hS_b1 : ∀ v ∈ S, v.asIdeal ∣ 𝔟₁.1 := fun v hv ↦ by rw [← hprodS]; exact prime_dvd_prodIdeal_iff.mpr hv
  have hS_n2 : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔟₀.1 := fun v hv ↦ (Modulus.mem_support_iff (narrowRayModulus 𝔟₀) v).not.mp (Finset.mem_sdiff.mp hv).2
  let A₂ := deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔟₀ 𝔫 𝒜 * eisPVal P 1 χ₂p χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
    (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) * (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) * (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹)
  have hterm : ∀ T ∈ S.powerset, ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (1 - 1 : ℤ).toNat) *
        normConstTerm P 1 𝔫 (levelRaise 1 (prodIdeal T * 𝔪) (eisensteinSeries P 1 𝔫₁ 𝔟₀ χ₁ χ₂p)) 𝒜 =
      (deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔟₀ 𝔫 𝒜 * (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) * (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹)) *
        (eisPVal P 1 χ₁ χ₂p 𝒜 ∅ (JSet P 𝔫 𝔞₁ 𝒜) * ((-1 : ℂ) ^ T.card * charOnIdeal χ₂p (prodIdeal T).1 * (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (1 - 1 : ℤ).toNat *
            (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (1 : ℤ))⁻¹) * (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹))) +
      A₂ * ((-1 : ℂ) ^ T.card * (∏ v ∈ T, charOnIdeal χ₂p v.asIdeal) * (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) * (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, (charOnIdeal χ₂p v.asIdeal)⁻¹)) := fun T hT ↦ by
    have hct := constTerm_levelRaised_prim_eq_one P 𝔫₁ 𝔟₀ (𝔟₁ * 𝔩) (prodIdeal T * 𝔪) χ₁ χ₂p
      (fun w ↦ by dsimp only [χ₂p]; rw [charSign_rayCharPrimFin]; exact hsgn w)
      (by change (RayClassCharacter.conductor χ₂p).finitePart = 𝔟₀.1; rw [conductor_rayCharPrimFin]; rfl)
      (hcop.of_isCoprime_of_dvd_right h𝔟₀) hsq1 hcop1 hsq_b1l hcop_b1l (mul_dvd_mul (hprodS ▸ prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hT)) hml) 𝒜
    dsimp only at hct; rw [hneq] at hct
    rw [hct, prod_jSet_mul P _ (prodIdeal T) 𝔪 (hm_cop_S T hT), prod_jSetCompl_mul P _ (prodIdeal T) 𝔪 (hm_cop_S T hT),
      prod_jSet_mul P _ (prodIdeal T) 𝔪 (hm_cop_S T hT), prod_jSetCompl_mul P _ (prodIdeal T) 𝔪 (hm_cop_S T hT),
      show (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂p v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) = ∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹ from
        Finset.prod_congr rfl fun v hv ↦ by rw [charOnIdeal_primFin_eq χ₂ (hm_n2 v ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))],
      show (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂p v.asIdeal)⁻¹) = ∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹ from
        Finset.prod_congr rfl fun v hv ↦ by rw [charOnIdeal_primFin_eq χ₂ (hm_n2 v ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))],
      charOnIdeal_prodIdeal]; simp only [sub_self, Int.toNat_zero, zpow_one, pow_zero, mul_one, A₂]; ring
  rw [hdep, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, levelRaised_term1_collapse P le_rfl rfl χ₁ χ₂ hsq2 hcop2 hcop_1b1.symm 𝒜]
  have hpart : ∀ v ∈ S, v.asIdeal ∣ 𝔫.1 := fun v hv ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (hS_b1 v hv) h𝔟₁) _) _
  rw [powerset_jSet_sum P 𝔫 S 𝒜 hpart (fun v ↦ charOnIdeal χ₂p v.asIdeal) (fun v ↦ (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) (fun v ↦ (charOnIdeal χ₂p v.asIdeal)⁻¹), hprodS]
  have hS2 : A₂ * ((∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - charOnIdeal χ₂p v.asIdeal * (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)) *
      (∏ v ∈ JSetCompl P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - charOnIdeal χ₂p v.asIdeal * (charOnIdeal χ₂p v.asIdeal)⁻¹))) =
      deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 * eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) (JSet P 𝔫 𝔟₁ 𝒜) *
        (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) * (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) * (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹) := by
    by_cases hJinf : JSetCompl P 𝔫 𝔟₁ 𝒜 = ∅
    · have hdelta : deltaC0 P 𝔟₀ 𝔫 𝒜 = deltaC0 P 𝔫₂ 𝔫 𝒜 := by
        simp only [deltaC0]; congr 1; refine propext ⟨fun h0 v hvn2 hvn ↦ ?_, fun h0 ↦ cuspZeroPred_antitone_left h𝔟₀ h0⟩
        rw [← congrArg Subtype.val hspec, Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le] at hvn2
        exact hvn2.elim (fun hvb0 ↦ h0 v hvb0 hvn) (fun hvb1 ↦ not_not.mp ((cInftySet_iff_not_c0Set_primeIdeal0 P hvn 𝒜).not.mp
          fun hinf ↦ Finset.notMem_empty v (hJinf ▸ Finset.mem_filter.mpr ⟨(Modulus.mem_support_iff _ v).mpr hvb1, hinf⟩)) v (dvd_refl _) hvn)
      rw [hJinf, Finset.prod_empty, mul_one]
      by_cases h0 : 𝒜.toCusp P 𝔫 ∈ C0Set 𝔫₂ 𝔫
      · have h0' : (∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - charOnIdeal χ₂p v.asIdeal * (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)) =
            ∏ v ∈ JSet P 𝔫 𝔟₁ 𝒜, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin (inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹)) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 : ℤ))) := Finset.prod_congr rfl fun v hv ↦ by
          have hvS : v ∈ S := prime_dvd_prodIdeal_iff.mp <| by rw [hprodS]; exact (Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1
          have hvn1 : ¬ v.asIdeal ∣ 𝔫₁.1 := fun h1 ↦ v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop_1b1).symm.trans_le (sup_le (Ideal.le_of_dvd h1) (Ideal.le_of_dvd (hS_b1 v hvS)))))
          have hvb0n1 : ¬ v.asIdeal ∣ (𝔟₀ * 𝔫₁).1 := fun h ↦ by
            rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le] at h; exact h.elim (fun h' ↦ hS_n2 v hvS (Ideal.dvd_iff_le.mpr h')) (fun h' ↦ hvn1 (Ideal.dvd_iff_le.mpr h'))
          rw [zpow_neg, zpow_one, rayCharPrimEval_eq_of_hecke ((hecke_primFin _).trans (hecke_inducedProdChar_left χ₁ χ₂).symm) v,
            rayCharPrimEval_eq_charOnIdeal _ hvb0n1, charOnIdeal_inducedProdChar_eval χ₂p χ₁⁻¹ (hS_n2 v hvS) hvn1, charOnIdeal_inv_of_not_dvd χ₁ hvn1, mul_inv, mul_assoc]
        dsimp only [A₂]; rw [hdelta, h0', eisPVal_primFin_left_of_C0Set P (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hcop χ₁ χ₂ h0 (JSetCompl P 𝔫 𝔞₁ 𝒜) (JSet P 𝔫 𝔟₁ 𝒜)]; ring
      · dsimp only [A₂]; rw [hdelta]; simp [deltaC0, h0]
    · obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hJinf
      have hv₀S : v₀ ∈ S := prime_dvd_prodIdeal_iff.mp <| by rw [hprodS]; exact (Modulus.mem_support_iff _ v₀).mp (Finset.mem_filter.mp hv₀).1
      have hnot_0 : 𝒜.toCusp P 𝔫 ∉ C0Set 𝔫₂ 𝔫 := fun h0 ↦ (cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v₀ hv₀S) 𝒜).mp (Finset.mem_filter.mp hv₀).2 (cuspZeroPred_antitone_left (dvd_trans (hS_b1 v₀ hv₀S) h𝔟₁) h0)
      rw [Finset.prod_eq_zero hv₀ (by rw [mul_inv_cancel₀ (charOnIdeal_ne_zero χ₂p (hS_n2 v₀ hv₀S)), sub_self])]; simp [deltaC0, hnot_0]
  rw [hS2]; ring

end Lib.HilbertModularForms
