module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaLValue
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Analytic continuation and `s = 0` evaluation of `cuspSlashedU0` (`DK21` L900–940)

Proves `exists_cuspSlashedU0_continuation` for all `k ≥ 1` via `cInftySet_iff_dvd_cuspC`,
`evalSignedChar_mul`, `evalSignedChar_inducedProdChar`, `orbitZetaSum_charWeighted_eq_rayCharLValue`,
and `GaussSumFE`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma cuspSlashedU0_eq_zero_of_not_dvd (P : PolarizationData F) (k : ℤ)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (𝒜 : CuspRep F)
    (hndvd : ¬ 𝔫₂.1 ∣ cuspC P 𝒜) (s : ℂ) :
    cuspSlashedU0 P k χ₁ χ₂ 𝒜 s = 0 := by
  classical
  set 𝔤 := cuspG P 𝔫₂ 𝒜
  have hgne : 𝔤.1 ≠ 𝔫₂.1 := fun h ↦ hndvd (Ideal.dvd_iff_le.mpr (h ▸ le_sup_right))
  obtain ⟨𝔡, h𝔡⟩ := show 𝔤.1 ∣ 𝔫₂.1 from Ideal.dvd_iff_le.mpr le_sup_left
  have h𝔡_top : 𝔡 ≠ ⊤ := fun h ↦ hgne (by simpa [h] using h𝔡.symm)
  have h𝔡_bot : 𝔡 ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (by simpa [Ideal.zero_eq_bot, h] using h𝔡)
  obtain ⟨M₀, hM₀, h𝔡M₀⟩ := Ideal.exists_le_maximal 𝔡 h𝔡_top
  let v : HeightOneSpectrum (𝓞 F) := ⟨M₀, hM₀.isPrime, fun hb ↦ h𝔡_bot (bot_unique (hb ▸ h𝔡M₀))⟩
  have hv_d : v.asIdeal ∣ 𝔡 := Ideal.dvd_iff_le.mpr h𝔡M₀
  have hv_n2 : v.asIdeal ∣ 𝔫₂.1 := h𝔡 ▸ dvd_mul_of_dvd_right hv_d _
  have hn2_ne1 : 𝔫₂ ≠ 1 := fun h ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [h, Ideal.one_eq_top] using hv_n2)))
  unfold cuspSlashedU0; dsimp only
  refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun c ↦
    mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_))
  by_cases hx0 : -fracQuotRep q * 𝒜.a = 0
  · simp [evalSignedChar, hx0, hn2_ne1]
  · let M₂' := wideClassRep c * periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
    let J := FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜.cl)⁻¹ * (wideClassRep c)⁻¹
    let A := toPrincipalIdeal (𝓞 F) F (Units.mk0 (-fracQuotRep q * 𝒜.a) hx0) * J
    have ha_mem : -𝒜.a ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ (FractionalIdeal.spanSingleton_le_iff_mem.mp le_sup_left)
    have hMJ : (M₂' * cuspB P 𝒜) * J = FractionalIdeal.mk0 F 𝔫₂ * (FractionalIdeal.mk0 F 𝔤)⁻¹ := by
      apply Units.ext; simp only [M₂', J, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [show ∀ a b c d e : FractionalIdeal (𝓞 F)⁰ F, a * b * c⁻¹ * d⁻¹ * c * (e * b⁻¹ * a⁻¹) = (a * a⁻¹) * (b * b⁻¹) * (c⁻¹ * c) * (e * d⁻¹) by intros; ring,
        mul_inv_cancel₀ (Units.ne_zero _), mul_inv_cancel₀ (Units.ne_zero _), inv_mul_cancel₀ (Units.ne_zero _), one_mul, one_mul, one_mul]
    have hnd_eq : ((FractionalIdeal.mk0 F 𝔫₂ * (FractionalIdeal.mk0 F 𝔤)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = (𝔡 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, h𝔡, FractionalIdeal.coeIdeal_mul,
        mul_comm (𝔤.1 : FractionalIdeal (𝓞 F)⁰ F) _, mul_assoc, mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔤.2)), mul_one]
    have hprod_mem : -fracQuotRep q * 𝒜.a ∈ ((M₂' * cuspB P 𝒜 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show -fracQuotRep q * 𝒜.a = fracQuotRep q * (-𝒜.a) by ring, Units.val_mul]
      exact FractionalIdeal.mul_mem_mul (Quotient.out q).2 ha_mem
    have hA_le : (A : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔡 : FractionalIdeal (𝓞 F)⁰ F) := calc
      (A : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (-fracQuotRep q * 𝒜.a) * (J : FractionalIdeal (𝓞 F)⁰ F) := by
        simp only [A, Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0]
      _ ≤ ((M₂' * cuspB P 𝒜 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) * (J : FractionalIdeal (𝓞 F)⁰ F) :=
        mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hprod_mem) (FractionalIdeal.zero_le _)
      _ = (𝔡 : FractionalIdeal (𝓞 F)⁰ F) := by rw [← Units.val_mul, hMJ, hnd_eq]
    have hcd : 1 ≤ FractionalIdeal.count F v (𝔡 : FractionalIdeal (𝓞 F)⁰ F) := by
      by_contra! hle; exact ((FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔡_bot).mp (le_antisymm (by omega) (FractionalIdeal.count_coeIdeal_nonneg F v 𝔡))) hv_d
    have hcnt := hcd.trans (FractionalIdeal.count_mono F v (Units.ne_zero A) hA_le)
    have hnot : A ∉ idealsPrimeTo (narrowRayModulus 𝔫₂) := fun hm ↦ by
      have hz := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hm v ((Modulus.mem_support_iff (narrowRayModulus 𝔫₂) v).mpr hv_n2); omega
    have hz : evalSignedChar χ₂⁻¹ (-fracQuotRep q * 𝒜.a) J = 0 := by rw [evalSignedChar, dite_eq_right hx0, charOnFracIdeal, dite_eq_right hnot, mul_zero]
    rw [hz, mul_zero, zero_mul]

private lemma evalSignedChar_primFin_inv_eq {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hprim : IsFinitePrimitive χ) (x : F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar (rayCharPrimFin χ)⁻¹ x I = evalSignedChar χ⁻¹ x I := by
  have aux : ∀ {c : (Ideal (𝓞 F))⁰} (hc : c = 𝔫) (p : NarrowRayClassGroup c →* ℂˣ),
      rayCharToMathlibHecke p = rayCharToMathlibHecke χ → evalSignedChar p⁻¹ x I = evalSignedChar χ⁻¹ x I := by
    intro c hc p hp; subst hc
    have hpeq : p = χ := HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus c)
      (by ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) hp)
    rw [hpeq]
  exact aux (show finiteConductor0 χ = 𝔫 from Subtype.ext hprim) (rayCharPrimFin χ) (hecke_primFin χ)

private lemma evalSignedChar_inv_neg_one {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    open Classical in evalSignedChar χ⁻¹ (-1 : F) 1⁻¹ = ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ w).val := by
  classical
  have hneg1 : (-1 : F) ≠ 0 := by norm_num
  have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (-1 : F) hneg1) = 1 := Units.ext <| by simp [coe_toPrincipalIdeal, spanSingleton_neg_eq]
  have hc1 : charOnFracIdeal χ⁻¹ 1 = 1 := by simp only [charOnFracIdeal, one_mem, ↓reduceDIte]; change (χ⁻¹ (rayClassMk (narrowRayModulus 𝔫) 1) : ℂ) = 1; simp
  have hlt : ∀ w : {w : InfinitePlace F // w.IsReal}, ¬ (0 : ℝ) < realEmb w.1 (-1) := fun _ ↦ by rw [map_neg, map_one]; norm_num
  simp only [evalSignedChar, hneg1, ↓reduceDIte, inv_one, mul_one, htp, hc1, hlt, ↓reduceIte]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [charSign_inv]

private lemma card_realPlaces_eq_finrank : open Classical in Fintype.card {w : InfinitePlace F // w.IsReal} = Module.finrank ℚ F := by
  classical
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun w ↦ (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
  have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)]; omega

private def cuspSlashedU0Cont (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (𝒜 : CuspRep F) (s : ℂ) : ℂ :=
  open Classical in let χprod := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
  heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜.cl * ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + s)) *
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
    ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) *
    (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * rayCharGaussSum χ₂ *
    evalSignedChar χ₁ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔫₂)⁻¹) *
    (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ₂ w).val) *
    evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ * ((eisUnits (𝔫₁ * 𝔫₂) k).index : ℂ) * rayCharLValue χprod ((k : ℂ) + 2 * s) *
    ∏ v ∈ primesDivNotDiv (𝔫₁ * 𝔫₂) (finiteConductor0 χprod), ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((k : ℂ) + 2 * s)))

private lemma cuspSlashedU0_eq_of_dvd (P : PolarizationData F) {k : ℤ}
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (𝒜 : CuspRep F)
    (hdvd : 𝔫₂.1 ∣ cuspC P 𝒜) {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    cuspSlashedU0 P k χ₁ χ₂ 𝒜 s = cuspSlashedU0Cont P k χ₁ χ₂ 𝒜 s := by
  classical
  let χprod := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
  let M := periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let s₂ : ℂ := ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ₂ w).val
  let C₀ : ℂ := evalSignedChar χ₁ (-𝒜.c) M * s₂ * evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹
  have hc_mem : -𝒜.c ∈ ((M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hcle : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coe_mk0]; intro _ hx; rw [FractionalIdeal.mem_coeIdeal] at hx ⊢
      obtain ⟨r, hr, rfl⟩ := hx; exact ⟨r, Ideal.dvd_iff_le.mp hdvd hr, rfl⟩
    have hm := mul_le_mul_of_nonneg_right hcle (FractionalIdeal.zero_le (((periodIdeal P 𝒜.cl)⁻¹ * cuspB P 𝒜 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    rw [cuspC_coe_eq, ← spanSingleton_neg_eq] at hm; simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hm
    rw [show (FractionalIdeal.spanSingleton (𝓞 F)⁰ (-𝒜.c) * ↑(periodIdeal P 𝒜.cl) * (↑(cuspB P 𝒜))⁻¹ * ((↑(periodIdeal P 𝒜.cl))⁻¹ * ↑(cuspB P 𝒜)) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (-𝒜.c) by
        calc _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (-𝒜.c) * (↑(periodIdeal P 𝒜.cl) * (↑(periodIdeal P 𝒜.cl))⁻¹) * ((↑(cuspB P 𝒜))⁻¹ * ↑(cuspB P 𝒜)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (Units.ne_zero _), inv_mul_cancel₀ (Units.ne_zero _), mul_one, mul_one]] at hm
    rw [show (↑(FractionalIdeal.mk0 F 𝔫₂) * ((↑(periodIdeal P 𝒜.cl))⁻¹ * ↑(cuspB P 𝒜)) : FractionalIdeal (𝓞 F)⁰ F) = ↑M⁻¹ by
      rw [show (M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = FractionalIdeal.mk0 F 𝔫₂ * ((periodIdeal P 𝒜.cl)⁻¹ * cuspB P 𝒜) by
        dsimp only [M]; rw [mul_inv, mul_inv, inv_inv, inv_inv]; ac_rfl]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]] at hm
    exact FractionalIdeal.spanSingleton_le_iff_mem.mp hm
  have ha_mem : -𝒜.a ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ (FractionalIdeal.spanSingleton_le_iff_mem.mp le_sup_left)
  have ha_mem' : 𝒜.a ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.spanSingleton_le_iff_mem.mp le_sup_left
  have hm1_mem : (-1 : F) ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ (FractionalIdeal.one_mem_one _)
  have ht_ne : (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
  have hd_ne : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
  have hb_ne : (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
  have hn_ne : (Ideal.absNorm 𝔫₂.1 : ℚ) ≠ 0 := by exact_mod_cast Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2
  let P_pre : ℂ := (((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
    ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) *
    (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)
  have haux : ∀ 𝔤 : (Ideal (𝓞 F))⁰, 𝔤 = 𝔫₂ →
      (∑ᶠ c : ClassGroup (𝓞 F),
        let 𝔯 := wideClassRep c; let M₂' := 𝔯 * periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
        let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
        ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) *
          ∑ᶠ q : fracQuot M₂' L₂', evalSignedChar χ₁ (-fracQuotRep q * 𝒜.c) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (-fracQuotRep q * 𝒜.a) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜.cl)⁻¹ * 𝔯⁻¹) *
            orbitZetaSum k U L₂' (fracQuotRep q) s) =
      (P_pre * C₀) * ∑ᶠ c : ClassGroup (𝓞 F),
        ((((FractionalIdeal.absNorm ((M * wideClassRep c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
          ∑ᶠ q : fracQuot (M * wideClassRep c) ((M * wideClassRep c) * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)),
            evalSignedChar χprod (fracQuotRep q) (M * wideClassRep c)⁻¹ *
              orbitZetaSum k U ((M * wideClassRep c) * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) (fracQuotRep q) s) := by
    rintro 𝔤 h𝔤eq; subst 𝔤; let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    set 𝔯 := wideClassRep c; set M₂' := M * 𝔯
    have hM₂'_eq : 𝔯 * periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ = M₂' := by dsimp only [M₂', M]; ac_rfl
    dsimp only; rw [hM₂'_eq]; set L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
    have hq_term : ∀ q : fracQuot M₂' L₂',
        evalSignedChar χ₁ (-fracQuotRep q * 𝒜.c) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-fracQuotRep q * 𝒜.a) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜.cl)⁻¹ * 𝔯⁻¹) *
          orbitZetaSum k U L₂' (fracQuotRep q) s =
        C₀ * (evalSignedChar χprod (fracQuotRep q) M₂'⁻¹ * orbitZetaSum k U L₂' (fracQuotRep q) s) := fun q ↦ by
      have hqmem : fracQuotRep q ∈ (M₂' : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q).2
      have h1 : evalSignedChar χ₁ (-fracQuotRep q * 𝒜.c) 𝔯⁻¹ = evalSignedChar χ₁ (-𝒜.c) M * evalSignedChar χ₁ (fracQuotRep q) M₂'⁻¹ := by
        rw [show -fracQuotRep q * 𝒜.c = (-𝒜.c) * fracQuotRep q by ring, show 𝔯⁻¹ = (M⁻¹ * M₂')⁻¹ by dsimp only [M₂']; rw [← mul_assoc, inv_mul_cancel, one_mul],
          evalSignedChar_mul χ₁ hc_mem hqmem, inv_inv]
      have hJ_eq : (cuspB P 𝒜 * M₂')⁻¹ = FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜.cl)⁻¹ * 𝔯⁻¹ := by
        have hBM : cuspB P 𝒜 * M₂' = periodIdeal P 𝒜.cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 := by
          dsimp only [M₂', M]; calc _ = (cuspB P 𝒜 * (cuspB P 𝒜)⁻¹) * (periodIdeal P 𝒜.cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯) := by ac_rfl
            _ = _ := by rw [mul_inv_cancel, one_mul]
        rw [hBM, mul_inv, mul_inv, inv_inv]; ac_rfl
      have h2 : evalSignedChar χ₂⁻¹ (-fracQuotRep q * 𝒜.a) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜.cl)⁻¹ * 𝔯⁻¹) =
          s₂ * evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ * evalSignedChar χ₂⁻¹ (fracQuotRep q) M₂'⁻¹ := by
        rw [show -fracQuotRep q * 𝒜.a = (-𝒜.a) * fracQuotRep q by ring, ← hJ_eq, evalSignedChar_mul χ₂⁻¹ ha_mem hqmem,
          show -𝒜.a = (-1 : F) * 𝒜.a by ring, show (cuspB P 𝒜)⁻¹ = ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * cuspB P 𝒜)⁻¹ by rw [one_mul],
          evalSignedChar_mul χ₂⁻¹ hm1_mem ha_mem', evalSignedChar_inv_neg_one χ₂, one_mul, evalSignedChar_primFin_inv_eq χ₂ hprim]
      rw [h1, h2, ← evalSignedChar_inducedProdChar χ₁ χ₂]; dsimp only [C₀]; ring
    have _ : Finite (fracQuot M₂' L₂') := finite_fracQuot (by
      rw [show L₂' = M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) from rfl, Units.val_mul, FractionalIdeal.coe_mk0]
      simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := (𝔫₁ * 𝔫₂).1)) (FractionalIdeal.zero_le _))
    let _ : Fintype (fracQuot M₂' L₂') := Fintype.ofFinite _
    have hq_pull : (∑ᶠ q : fracQuot M₂' L₂', C₀ * (evalSignedChar χprod (fracQuotRep q) M₂'⁻¹ * orbitZetaSum k U L₂' (fracQuotRep q) s)) =
        C₀ * ∑ᶠ q : fracQuot M₂' L₂', evalSignedChar χprod (fracQuotRep q) M₂'⁻¹ * orbitZetaSum k U L₂' (fracQuotRep q) s := by
      simp_rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    have hnorm_r : (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
        ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) *
          ((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) *
          ((FractionalIdeal.absNorm (M₂' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
      have hM₂_norm : (FractionalIdeal.absNorm (M₂' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) =
          (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ)⁻¹ * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ)⁻¹ *
            (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ)⁻¹ * (Ideal.absNorm 𝔫₂.1 : ℚ)⁻¹ * (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
        dsimp only [M₂', M]; rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
          map_mul, map_mul, map_mul, map_inv₀, map_inv₀, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_periodIdeal]
      exact_mod_cast (by field_simp [ht_ne, hd_ne, hb_ne, hn_ne] at hM₂_norm ⊢; linarith :
        (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) =
          (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) *
            (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) * (Ideal.absNorm 𝔫₂.1 : ℚ) * (FractionalIdeal.absNorm (M₂' : FractionalIdeal (𝓞 F)⁰ F) : ℚ))
    have ht_nn : (0 : ℝ) ≤ (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by exact_mod_cast FractionalIdeal.absNorm_nonneg _
    have hb_nn : (0 : ℝ) ≤ (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by exact_mod_cast FractionalIdeal.absNorm_nonneg _
    have hcpow_r : ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) =
        P_pre * (((FractionalIdeal.absNorm (M₂' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) := by
      dsimp only [P_pre]
      rw [hnorm_r, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by positivity), Complex.ofReal_mul,
        Complex.ofReal_mul_cpow (mul_nonneg (mul_nonneg ht_nn (by positivity)) hb_nn),
        Complex.ofReal_mul, Complex.ofReal_mul_cpow (mul_nonneg ht_nn (by positivity)), Complex.ofReal_mul, Complex.ofReal_mul_cpow ht_nn]
    rw [finsum_congr hq_term, hq_pull, hcpow_r]; ring
  unfold cuspSlashedU0; dsimp only
  rw [haux (cuspG P 𝔫₂ 𝒜) (Subtype.ext (sup_eq_left.mpr (Ideal.dvd_iff_le.mp hdvd))), orbitZetaSum_charWeighted_eq_rayCharLValue χprod
    (fun w ↦ (charSign_inducedProdChar χ₁ χ₂ w).trans (hsgn w)) (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) le_rfl M hs]
  have htp : (((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s) *
      ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) =
      (((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + s) := by
    rw [← Complex.cpow_add _ _ (by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact ht_ne)]; congr 1; ring
  unfold cuspSlashedU0Cont; dsimp only [P_pre, C₀]
  simp_rw [mul_assoc ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s))]
  rw [show ∀ h t1 g t2 r : ℂ, h * t1 * g * (t2 * r) = h * (t1 * t2) * g * r from fun _ _ _ _ _ ↦ by ring, htp]; ring

private lemma cuspSlashedU0Cont_diff (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂) (𝒜 : CuspRep F) :
    DifferentiableOn ℂ (cuspSlashedU0Cont P k χ₁ χ₂ 𝒜) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  classical
  let χprod := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
  let M := periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  have hcpow : ∀ (c : ℂ) (hc : c ≠ 0) (b : ℂ), DifferentiableOn ℂ (fun s : ℂ ↦ c ^ ((k : ℂ) + b * s)) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    fun c hc b ↦ (((differentiable_id.const_mul b).const_add (k : ℂ)).const_cpow (Or.inl hc)).differentiableOn
  have ht_ne : (((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
  have hd_ne : (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero, Nat.cast_ne_zero]; exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
  have hb_ne : (((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
  have hn_ne : (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero, Nat.cast_ne_zero]; exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2
  have hL_diff : DifferentiableOn ℂ (fun s : ℂ ↦ rayCharLValue χprod ((k : ℂ) + 2 * s)) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
    have hlin : Differentiable ℂ (fun s : ℂ ↦ (k : ℂ) + 2 * s) := (differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)
    by_cases hk1 : k = 1
    · subst hk1
      have hne1 : rayCharToMathlibHecke χprod ≠ 1 := fun h1 ↦ by
        let w : {w : InfinitePlace F // w.IsReal} := ⟨Classical.arbitrary _, NumberField.IsTotallyReal.isReal _⟩
        have hs1 : charSign χprod w = (1 : ZMod 2) := by rw [charSign_inducedProdChar, hsgn w]; rfl
        have hof1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (𝔫₁ * 𝔫₂)) χprod = 1 := by
          ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) h1
        have hs0 : charSign χprod w = 0 := by simp [charSign, hof1]
        rw [hs0] at hs1; exact one_ne_zero hs1.symm
      exact ((New.Tower.heckeLContinued_differentiable _ _ hne1).comp hlin).differentiableOn
    · have hk2 : (2 : ℤ) ≤ k := by omega
      refine (New.Tower.heckeLContinued_differentiableOn _ _).comp hlin.differentiableOn fun s hs h1 ↦ ?_
      have hre := congrArg Complex.re h1
      simp only [add_re, intCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hre
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hsR : -(1 / 4 : ℝ) < s.re := hs; linarith
  have hprod_diff : DifferentiableOn ℂ (fun s : ℂ ↦ ∏ v ∈ primesDivNotDiv (𝔫₁ * 𝔫₂) (finiteConductor0 χprod),
        ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((k : ℂ) + 2 * s)))) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
    induction (primesDivNotDiv (𝔫₁ * 𝔫₂) (finiteConductor0 χprod)) using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | @insert v S hv ih =>
      simp_rw [Finset.prod_insert hv]
      have hv_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)))
      exact (DifferentiableOn.const_sub (DifferentiableOn.const_mul (((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).neg.const_cpow (Or.inl hv_ne)).differentiableOn _) _).mul ih
  let s₂ : ℂ := ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ₂ w).val
  have h_t : DifferentiableOn ℂ (fun s : ℂ ↦ heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜.cl * ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + s))) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    (((differentiable_id.const_add (k : ℂ)).const_cpow (Or.inl ht_ne)).const_mul _).differentiableOn
  exact (((((((((h_t.mul (hcpow _ hd_ne 2)).mul (hcpow _ hb_ne 2)).mul (hcpow _ hn_ne 2)).mul_const (rayCharGaussSum χ₂)).mul_const
    (evalSignedChar χ₁ (-𝒜.c) M)).mul_const s₂).mul_const (evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹)).mul_const
    ((eisUnits (𝔫₁ * 𝔫₂) k).index : ℂ)).mul hL_diff).mul hprod_diff

/-- Analytic continuation and `s = 0` evaluation of `cuspSlashedU0` for all `k ≥ 1` (`DK21` L900–940). -/
theorem exists_cuspSlashedU0_continuation (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    ∃ U0 : ℂ → ℂ,
      DifferentiableOn ℂ U0 {s : ℂ | -(1 / 4 : ℝ) < s.re} ∧
      (∀ s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → U0 s = cuspSlashedU0 P k χ₁ χ₂ 𝒜 s) ∧
      U0 0 =
        deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) *
          (normFactor P k 𝒜.cl)⁻¹ *
          ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (k : ℝ) : ℝ) : ℂ) := by
  classical
  intro 𝔫 𝔣
  by_cases hdvd : 𝔫₂.1 ∣ cuspC P 𝒜
  · refine ⟨cuspSlashedU0Cont P k χ₁ χ₂ 𝒜, cuspSlashedU0Cont_diff P hk χ₁ χ₂ hsgn 𝒜,
      fun s _ hks ↦ (cuspSlashedU0_eq_of_dvd P χ₁ χ₂ hsgn hprim 𝒜 hdvd (by linarith)).symm, ?_⟩
    let χprod := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
    let M := periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
    let g : ℕ := Module.finrank ℚ F
    let s₂ : ℂ := ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ₂ w).val
    let aT : ℂ := (((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)
    let aD : ℂ := (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ)
    let aB : ℂ := (((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)
    let aN : ℂ := (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ)
    have hδ : deltaCInfty P 𝔫₂ 𝔫 𝒜 = 1 := by simp only [deltaCInfty]; exact ite_eq_left ((cInftySet_iff_dvd_cuspC P 𝔫₁ 𝔫₂ 𝒜).mpr hdvd)
    have h𝔟₀ : finiteConductor0 χ₂ = 𝔫₂ := Subtype.ext hprim
    have hsgn_prod : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χprod w = (k : ZMod 2) := fun w ↦ (charSign_inducedProdChar χ₁ χ₂ w).trans (hsgn w)
    have hfe := rayCharLValue_functional_equation hk χprod hsgn_prod
    have hgs2 := rayCharGaussSum_mul_inv χ₂; rw [h𝔟₀] at hgs2
    have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w _ ↦ by rw [← mul_pow]; norm_num
    have hgs2' : rayCharGaussSum χ₂ * s₂ = (Ideal.absNorm 𝔫₂.1 : ℂ) / rayCharGaussSum χ₂⁻¹ := by
      rw [eq_div_iff (rayCharGaussSum_ne_zero χ₂⁻¹)]
      calc _ = s₂ * (rayCharGaussSum χ₂ * rayCharGaussSum χ₂⁻¹) := by ring
        _ = s₂ * s₂ * (Ideal.absNorm 𝔫₂.1 : ℂ) := by dsimp only [s₂]; rw [hgs2]; ring
        _ = (Ideal.absNorm 𝔫₂.1 : ℂ) := by rw [hs₂_sq, one_mul]
    have hgs_prod := rayCharGaussSum_mul_inv χprod
    have hs_prod_val : (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χprod w).val) = (-1 : ℂ) ^ (k * (g : ℤ)) := by
      have hterm : ∀ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χprod w).val = (-1 : ℂ) ^ k := fun w ↦ by
        rw [hsgn_prod w]; rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [ZMod.intCast_eq_zero_iff_even.mpr ⟨m, hm⟩, ZMod.val_zero, pow_zero, hm, show m + m = 2 * m by ring, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
        · rw [ZMod.intCast_eq_one_iff_odd.mpr ⟨m, hm⟩, ZMod.val_one, pow_one, hm, zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, one_mul, zpow_one]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, card_realPlaces_eq_finrank, ← zpow_natCast, ← zpow_mul]; rfl
    rw [hs_prod_val] at hgs_prod
    have hgs_prod' : (rayCharGaussSum χprod⁻¹)⁻¹ = rayCharGaussSum χprod / ((-1 : ℂ) ^ (k * (g : ℤ)) * (Ideal.absNorm 𝔣.1 : ℂ)) := by
      rw [inv_eq_iff_eq_inv, inv_div]; exact eq_div_of_mul_eq (rayCharGaussSum_ne_zero χprod) (by rw [mul_comm, hgs_prod])
    have hL_inv : rayCharLValue (rayCharPrimFin χprod)⁻¹ (1 - (k : ℂ)) = rayCharLValue χprod⁻¹ (1 - (k : ℂ)) :=
      rayCharLValue_eq_of_hecke (hecke_inv_congr (hecke_primFin χprod)) _
    have hprod_euler : (∏ v ∈ primesDivNotDiv 𝔫 𝔣, ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(k : ℂ)))) =
        ∏ v ∈ primesDivNotDiv 𝔫 𝔣, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin χprod) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-k)) :=
      Finset.prod_congr rfl fun v _ ↦ by rw [← Int.cast_neg, cpow_intCast, rayCharPrimEval_eq_of_hecke (hecke_primFin χprod)]
    have hdisc_diff : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) = ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) := by
      have hr : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℝ) = |(NumberField.discr F : ℝ)| := by rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast hr
    have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
    have hm1 : normFactor P k 𝒜.cl * aT ^ (k : ℂ) = (normFactor P k 𝒜.cl)⁻¹ := by
      dsimp only [aT]; rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_cpow ht_pos.le]
      simp only [normFactor, ← Complex.ofReal_mul, ← Complex.ofReal_inv]; congr 1
      rw [← Real.rpow_add ht_pos, show -(k : ℝ) / 2 + (k : ℝ) = -(-(k : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le]
    have hb_pow : aB ^ (k : ℂ) = ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k : ℝ) : ℝ) : ℂ) := by
      dsimp only [aB]; rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_cpow (by exact_mod_cast FractionalIdeal.absNorm_nonneg _)]
    have hDpos : (0 : ℝ) < |(NumberField.discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
    have hD_pow : ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) / (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) *
        aD ^ (k : ℂ) * ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ)) = 1 := by
      have hsqrt : ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) = ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
        rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hDpos.le]
      have hD_ne : ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDpos.ne'
      have hcast : aD = ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) := by simpa [aD] using hdisc_diff
      rw [hdisc_diff, hcast, hsqrt, div_eq_mul_inv, ← cpow_neg_one, mul_assoc, mul_assoc, ← cpow_add _ _ hD_ne,
        ← cpow_add _ _ hD_ne, ← cpow_add _ _ hD_ne, show (1 / 2 : ℂ) + (-1 + ((k : ℂ) + (1 / 2 - (k : ℂ)))) = 0 by ring, Complex.cpow_zero]
    have hn2_ne : (Ideal.absNorm 𝔫₂.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2)
    have hf_ne : (Ideal.absNorm 𝔣.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔣.2)
    have hU_ne : (((eisUnits 𝔫 k).index : ℂ)) ≠ 0 := by have := eisUnits_finiteIndex 𝔫 k; exact Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
    have hG_ne : (Complex.Gamma (k : ℂ)) ^ g ≠ 0 := pow_ne_zero g (Complex.Gamma_ne_zero_of_re_pos (by rw [intCast_re]; exact_mod_cast hk))
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) ≠ 0 := zpow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    have hm2pi_pow : (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) = (-1 : ℂ) ^ (k * (g : ℤ)) * (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) := by
      rw [show (-2 * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, mul_zpow]
    have hn2_pow : aN ^ (k : ℂ) = (Ideal.absNorm 𝔫₂.1 : ℂ) ^ k := by dsimp only [aN]; rw [cpow_intCast, Rat.cast_natCast, Complex.ofReal_natCast]
    have hf_pow : (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 - k) * (Ideal.absNorm 𝔣.1 : ℂ)⁻¹ = ((Ideal.absNorm 𝔣.1 : ℂ) ^ k)⁻¹ := by rw [← zpow_neg_one, ← zpow_add₀ hf_ne, show 1 - k + -1 = -k by ring, zpow_neg]
    have hm1_sq : (-1 : ℂ) ^ (k * (g : ℤ)) * (-1 : ℂ) ^ (k * (g : ℤ)) = 1 := by rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    let tail : ℂ := evalSignedChar χ₁ (-𝒜.c) M * evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ * rayCharLValue χprod⁻¹ (1 - (k : ℂ)) *
      (∏ v ∈ primesDivNotDiv 𝔫 𝔣, ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(k : ℂ)))) *
      ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (k : ℝ) : ℝ) : ℂ)
    unfold cuspSlashedU0Cont; rw [hδ, one_mul, eisPVal]; dsimp only
    rw [hL_inv, Finset.prod_empty, mul_one, ← hprod_euler, heckeEisConst]; dsimp only; simp only [mul_zero, add_zero]
    change _ * aT ^ (k : ℂ) * aD ^ (k : ℂ) * aB ^ (k : ℂ) * aN ^ (k : ℂ) * rayCharGaussSum χ₂ * evalSignedChar χ₁ (-𝒜.c) M * s₂ *
        evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ * ((eisUnits 𝔫 k).index : ℂ) * rayCharLValue χprod (k : ℂ) * _ = _
    rw [hfe, hb_pow, hn2_pow, hm2pi_pow]
    calc _ = (normFactor P k 𝒜.cl * aT ^ (k : ℂ)) * (((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) / (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) *
              aD ^ (k : ℂ) * ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ))) *
            ((Complex.Gamma (k : ℂ)) ^ g / (Complex.Gamma (k : ℂ)) ^ g) * (((eisUnits 𝔫 k).index : ℂ) / ((eisUnits 𝔫 k).index : ℂ)) *
            ((2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) / (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ))) * ((rayCharGaussSum χ₂ * s₂) / (Ideal.absNorm 𝔫₂.1 : ℂ)) *
            ((Ideal.absNorm 𝔫₂.1 : ℂ) ^ k * ((Ideal.absNorm 𝔣.1 : ℂ) ^ (1 - k) * ((rayCharGaussSum χprod⁻¹)⁻¹ / (-1 : ℂ) ^ (k * (g : ℤ))))) * ((2 : ℂ) ^ g)⁻¹ * tail := by
              dsimp only [tail, χprod, 𝔣, 𝔫, g]; ring
      _ = (normFactor P k 𝒜.cl)⁻¹ * 1 * 1 * 1 * 1 * (rayCharGaussSum χ₂⁻¹)⁻¹ *
            ((Ideal.absNorm 𝔫₂.1 : ℂ) ^ k * (rayCharGaussSum χprod * ((Ideal.absNorm 𝔣.1 : ℂ) ^ (1 - k) * (Ideal.absNorm 𝔣.1 : ℂ)⁻¹) /
              ((-1 : ℂ) ^ (k * (g : ℤ)) * (-1 : ℂ) ^ (k * (g : ℤ))))) * ((2 : ℂ) ^ g)⁻¹ * tail := by
            rw [hm1, hD_pow, div_self hG_ne, div_self hU_ne, div_self h2pi_ne, hgs2', div_right_comm, div_self hn2_ne, one_div, hgs_prod']; congr 1; ring
      _ = _ := by
            rw [hf_pow, hm1_sq, div_one, div_zpow, show (Ideal.absNorm (finiteConductor0 χ₂).1 : ℂ) = (Ideal.absNorm 𝔫₂.1 : ℂ) from by rw [h𝔟₀],
              show FractionalIdeal.mk0 F (finiteConductor0 χ₂) = FractionalIdeal.mk0 F 𝔫₂ from by rw [h𝔟₀]]
            dsimp only [tail, χprod, 𝔣, 𝔫, g, M]; ring
  · refine ⟨fun _ ↦ 0, differentiableOn_const _, fun s _ _ ↦ (cuspSlashedU0_eq_zero_of_not_dvd P k χ₁ χ₂ 𝒜 hdvd s).symm, ?_⟩
    dsimp only [𝔫]; rw [deltaCInfty, ite_eq_right ((cInftySet_iff_dvd_cuspC P 𝔫₁ 𝔫₂ 𝒜).not.mpr hdvd)]; ring

end Lib.HilbertModularForms
