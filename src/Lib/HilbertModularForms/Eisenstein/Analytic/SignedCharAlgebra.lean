module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Algebraic identities for `evalSignedChar` and finiteness of `fracQuot`

Proves `evalSignedChar_one_eq`, `charSign_prod_neg_one_eq_one`, `evalSignedChar_mul`,
`evalSignedChar_inducedProdChar`, and `finite_fracQuot`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem evalSignedChar_one_eq {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : 𝔫 = 1)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (x : F)
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    evalSignedChar χ x I⁻¹ = charOnFracIdeal χ I⁻¹ := by
  have h1 := evalSignedChar_add_mem χ (FractionalIdeal.zero_mem _)
    (show x ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) by simpa [h𝔫] using hx)
  rw [zero_add] at h1; simpa [evalSignedChar, h𝔫] using h1

theorem charSign_prod_neg_one_eq_one {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : 𝔫 = 1)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    open Classical in (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χ w).val) = 1 := by
  have h1 := evalSignedChar_one_eq h𝔫 χ (I := 1) (-1)
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨(-1 : 𝓞 F), by rw [RingHom.map_neg, RingHom.map_one]⟩)
  have h2 : (-1 : F) ≠ 0 := by norm_num
  have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (-1 : F) h2) = 1 :=
    Units.ext <| by simp [coe_toPrincipalIdeal, spanSingleton_neg_eq]
  have hmem := mem_idealsPrimeTo_one h𝔫 1
  have h1eq : (⟨1, hmem⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) = 1 := rfl
  have hc1 : charOnFracIdeal χ 1 = 1 := by
    simp only [charOnFracIdeal, hmem, ↓reduceDIte, h1eq, map_one, Units.val_one]
  have hlt : ∀ w : {w : InfinitePlace F // w.IsReal}, ¬ (0 : ℝ) < realEmb w.1 (-1) := fun _ ↦ by
    rw [map_neg, map_one]; norm_num
  simp only [evalSignedChar, h2, ↓reduceDIte, inv_one, mul_one, htp, hc1, hlt, ↓reduceIte] at h1
  exact h1

theorem evalSignedChar_mul {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {a b : F}
    (ha : a ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hb : b ∈ (J : FractionalIdeal (𝓞 F)⁰ F)) :
    evalSignedChar χ (a * b) (I * J)⁻¹ = evalSignedChar χ a I⁻¹ * evalSignedChar χ b J⁻¹ := by
  classical
  by_cases h𝔫 : 𝔫 = 1
  · have hab : a * b ∈ ((I * J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul]; exact FractionalIdeal.mul_mem_mul ha hb
    rw [evalSignedChar_one_eq h𝔫 χ _ hab, evalSignedChar_one_eq h𝔫 χ _ ha, evalSignedChar_one_eq h𝔫 χ _ hb]
    have hmem := mem_idealsPrimeTo_one h𝔫
    simp only [charOnFracIdeal, hmem, ↓reduceDIte]
    rw [show rayClassMk (narrowRayModulus 𝔫) ⟨(I * J)⁻¹, hmem _⟩ =
        rayClassMk (narrowRayModulus 𝔫) ⟨I⁻¹, hmem _⟩ * rayClassMk (narrowRayModulus 𝔫) ⟨J⁻¹, hmem _⟩ from by
          rw [← map_mul]; exact congrArg (rayClassMk (narrowRayModulus 𝔫))
            (Subtype.ext (show ((I * J)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = I⁻¹ * J⁻¹ by rw [mul_inv, mul_comm]))]
    rw [map_mul, Units.val_mul]
  · by_cases ha0 : a = 0; · simp [evalSignedChar, ha0, h𝔫]
    by_cases hb0 : b = 0; · simp [evalSignedChar, hb0, h𝔫]
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    let A : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹
    let B : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * J⁻¹
    have hle : ∀ {x : F} {hx0 : x ≠ 0} {K : (FractionalIdeal (𝓞 F)⁰ F)ˣ}, x ∈ (K : FractionalIdeal (𝓞 F)⁰ F) →
        ((toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * K⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
      fun {x hx0 K} hx ↦ by
        rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val]
        exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx) (FractionalIdeal.zero_le _)).trans_eq
          (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
    obtain ⟨MA, hMA⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle ha)
    obtain ⟨MB, hMB⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle hb)
    have hm : A * B ∈ idealsPrimeTo (narrowRayModulus 𝔫) ↔
        A ∈ idealsPrimeTo (narrowRayModulus 𝔫) ∧ B ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
      simp only [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, Units.val_mul,
        FractionalIdeal.count_mul F _ (Units.ne_zero A) (Units.ne_zero B)]
      have hAn := fun v ↦ hMA ▸ FractionalIdeal.count_coeIdeal_nonneg F v MA
      have hBn := fun v ↦ hMB ▸ FractionalIdeal.count_coeIdeal_nonneg F v MB
      exact ⟨fun h ↦ ⟨fun v hv ↦ by linarith [h v hv, hAn v, hBn v], fun v hv ↦ by linarith [h v hv, hAn v, hBn v]⟩,
        fun ⟨ha', hb'⟩ v hv ↦ by rw [ha' v hv, hb' v hv, add_zero]⟩
    have hAB : toPrincipalIdeal (𝓞 F) F (Units.mk0 (a * b) hab0) * (I * J)⁻¹ = A * B :=
      Units.ext <| by simp [A, B, coe_toPrincipalIdeal]; ring
    have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 (a * b) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) =
        (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 a then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) *
        (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 b then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [map_mul]
      rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w.1)).mpr ha0) with han | hap <;>
        rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w.1)).mpr hb0) with hbn | hbp
      · simp [han.not_gt, hbn.not_gt, mul_pos_of_neg_of_neg han hbn, ← pow_add,
          show (charSign χ w).val + (charSign χ w).val = 2 * (charSign χ w).val by ring, pow_mul]
      · simp [han.not_gt, hbp, (mul_neg_of_neg_of_pos han hbp).not_gt]
      · simp [hap, hbn.not_gt, (mul_neg_of_pos_of_neg hap hbn).not_gt]
      · simp [hap, hbp, mul_pos hap hbp]
    have hcf : charOnFracIdeal χ (A * B) = charOnFracIdeal χ A * charOnFracIdeal χ B := by
      by_cases ha' : A ∈ idealsPrimeTo (narrowRayModulus 𝔫) <;> by_cases hb' : B ∈ idealsPrimeTo (narrowRayModulus 𝔫)
      · have hab' := hm.mpr ⟨ha', hb'⟩
        simp only [charOnFracIdeal, ha', hb', hab', ↓reduceDIte]
        rw [show rayClassMk (narrowRayModulus 𝔫) ⟨A * B, hab'⟩ =
          rayClassMk (narrowRayModulus 𝔫) ⟨A, ha'⟩ * rayClassMk (narrowRayModulus 𝔫) ⟨B, hb'⟩ from by rw [← map_mul]; rfl, map_mul, Units.val_mul]
      · simp [charOnFracIdeal, ha', hb', show A * B ∉ idealsPrimeTo (narrowRayModulus 𝔫) from fun h ↦ hb' (hm.mp h).2]
      · simp [charOnFracIdeal, ha', hb', show A * B ∉ idealsPrimeTo (narrowRayModulus 𝔫) from fun h ↦ ha' (hm.mp h).1]
      · simp [charOnFracIdeal, ha', hb', show A * B ∉ idealsPrimeTo (narrowRayModulus 𝔫) from fun h ↦ ha' (hm.mp h).1]
    simp only [evalSignedChar, hab0, ha0, hb0, ↓reduceDIte, hAB, hcf, hsgn]; ring

theorem evalSignedChar_inducedProdChar {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (v₀ : F) :
    evalSignedChar χ₁ v₀ I⁻¹ * evalSignedChar χ₂⁻¹ v₀ I⁻¹ =
      evalSignedChar (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) v₀ I⁻¹ := by
  classical
  by_cases hv : v₀ = 0
  · subst hv; simp only [evalSignedChar, ↓reduceDIte]
    have hmul1 : 𝔫₁ * 𝔫₂ = 1 ↔ 𝔫₁ = 1 ∧ 𝔫₂ = 1 :=
      ⟨fun h ↦ by
        have h' : 𝔫₁.1 * 𝔫₂.1 = ⊤ := by rw [← Submonoid.coe_mul, h]; exact Ideal.one_eq_top
        exact ⟨Subtype.ext ((top_le_iff.mp (h' ▸ Ideal.mul_le_left)).trans Ideal.one_eq_top.symm),
          Subtype.ext ((top_le_iff.mp (h' ▸ Ideal.mul_le_right)).trans Ideal.one_eq_top.symm)⟩,
       fun ⟨h1, h2⟩ ↦ by rw [h1, h2, one_mul]⟩
    by_cases h1 : 𝔫₁ = 1 <;> by_cases h2 : 𝔫₂ = 1
    · subst h1 h2
      have hm1 := mem_idealsPrimeTo_one rfl I⁻¹
      simp only [one_mul, ↓reduceIte, charOnFracIdeal, hm1, ↓reduceDIte,
        inducedProdChar, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, classMap_rayClassMk]
      congr 1
      · exact congrArg (fun x : idealsPrimeTo (narrowRayModulus 1) ↦
          (χ₁ (rayClassMk (narrowRayModulus 1) x) : ℂ))
          (Subtype.ext (by rw [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion]))
      · exact congrArg (fun x : idealsPrimeTo (narrowRayModulus 1) ↦
          (χ₂⁻¹ (rayClassMk (narrowRayModulus 1) x) : ℂ))
          (Subtype.ext (by rw [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion]))
    · have _ : 𝔫₁ * 𝔫₂ ≠ 1 := fun h ↦ h2 (hmul1.mp h).2; simp [h1, h2]
    · have _ : 𝔫₁ * 𝔫₂ ≠ 1 := fun h ↦ h1 (hmul1.mp h).1; simp [h1, h2]
    · have _ : 𝔫₁ * 𝔫₂ ≠ 1 := fun h ↦ h1 (hmul1.mp h).1; simp [h1, h2]
  · let A : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹
    have hm_iff : A ∈ idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)) ↔
        A ∈ idealsPrimeTo (narrowRayModulus 𝔫₁) ∧ A ∈ idealsPrimeTo (narrowRayModulus 𝔫₂) := by
      simp only [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, narrowRayModulus, Modulus.mem_support_iff, Submonoid.coe_mul]
      exact ⟨fun h ↦ ⟨fun v hvd ↦ h v (dvd_mul_of_dvd_left hvd _), fun v hvd ↦ h v (dvd_mul_of_dvd_right hvd _)⟩,
        fun ⟨h1, h2⟩ v hvd ↦ (v.isPrime.mul_le.mp (Ideal.le_of_dvd hvd)).elim
          (fun h ↦ h1 v (Ideal.dvd_iff_le.mpr h)) (fun h ↦ h2 v (Ideal.dvd_iff_le.mpr h))⟩
    have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 v₀ then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₁ w).val) *
        (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 v₀ then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₂⁻¹ w).val) =
        (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 v₀ then (1 : ℂ) else (-1 : ℂ) ^ (charSign (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) w).val) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [charSign_inducedProdChar, charSign_inv]; split_ifs with hpos
      · simp
      · rw [← pow_add, ZMod.val_add]
        conv_lhs => rw [← Nat.div_add_mod ((charSign χ₁ w).val + (charSign χ₂ w).val) 2, pow_add, pow_mul]
        norm_num
    simp only [evalSignedChar, hv, ↓reduceDIte]
    change _ * charOnFracIdeal _ A * (_ * charOnFracIdeal _ A) = _ * charOnFracIdeal _ A
    by_cases h1 : A ∈ idealsPrimeTo (narrowRayModulus 𝔫₁) <;> by_cases h2 : A ∈ idealsPrimeTo (narrowRayModulus 𝔫₂)
    · have h12 := hm_iff.mpr ⟨h1, h2⟩
      simp only [charOnFracIdeal, h1, h2, h12, ↓reduceDIte]
      have hmul : (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) ⟨A, h12⟩) : ℂ) =
          (χ₁ (rayClassMk (narrowRayModulus 𝔫₁) ⟨A, h1⟩) : ℂ) * (χ₂⁻¹ (rayClassMk (narrowRayModulus 𝔫₂) ⟨A, h2⟩) : ℂ) := by
        simp only [inducedProdChar, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, classMap_rayClassMk]
        congr 1
        · exact congrArg (fun x : idealsPrimeTo (narrowRayModulus 𝔫₁) ↦
            (χ₁ (rayClassMk (narrowRayModulus 𝔫₁) x) : ℂ))
            (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
        · exact congrArg (fun x : idealsPrimeTo (narrowRayModulus 𝔫₂) ↦
            (χ₂⁻¹ (rayClassMk (narrowRayModulus 𝔫₂) x) : ℂ))
            (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
      rw [hmul, show ∀ x y z w : ℂ, x * y * (z * w) = (x * z) * (y * w) from fun _ _ _ _ ↦ by ring, hsgn]
    · simp [charOnFracIdeal, h1, h2, show A ∉ idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)) from fun h ↦ h2 (hm_iff.mp h).2]
    · simp [charOnFracIdeal, h1, h2, show A ∉ idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)) from fun h ↦ h1 (hm_iff.mp h).1]
    · simp [charOnFracIdeal, h1, h2, show A ∉ idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)) from fun h ↦ h1 (hm_iff.mp h).1]

omit [NumberField.IsTotallyReal F] in
theorem finite_fracQuot {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    Finite (fracQuot I J) := by
  have hle1 : (J * I⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hJI (FractionalIdeal.zero_le _)).trans_eq
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  obtain ⟨M, hM⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hM0 : M ≠ ⊥ := fun h ↦ Units.ne_zero (J * I⁻¹) (by rw [Units.val_mul, ← hM, h, FractionalIdeal.coeIdeal_bot])
  have hN0 : Ideal.absNorm M ≠ 0 := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hM0)
  have hNm : ((Ideal.absNorm M : ℤ) : 𝓞 F) ∈ M := by simpa using Ideal.absNorm_mem M
  have hsmul : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), (Ideal.absNorm M : ℤ) • x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    have hm1 : algebraMap (𝓞 F) F ((Ideal.absNorm M : ℤ) : 𝓞 F) ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_coeIdeal]; exact ⟨_, hNm, rfl⟩
    have h1 := FractionalIdeal.mul_mem_mul hm1 hx
    rw [hM, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at h1
    simpa [zsmul_eq_mul] using h1
  let bI := basisOfFractionalIdeal F I
  have hbI : ∀ j, bI j ∈ ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := fun j ↦
    (mem_span_basisOfFractionalIdeal (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩)
  let f : (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ZMod (Ideal.absNorm M)) → fracQuot I J :=
    fun c ↦ Submodule.Quotient.mk (Subtype.mk (∑ j, (c j).val • bI j)
      (Submodule.sum_mem _ fun j _ ↦ by
        rw [← Nat.cast_smul_eq_nsmul (𝓞 F) (c j).val (bI j)]
        exact Submodule.smul_mem _ _ (hbI j)))
  have : NeZero (Ideal.absNorm M) := ⟨hN0⟩
  refine Finite.of_surjective f fun q ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx' : x ∈ Submodule.span ℤ (Set.range bI) := by
    change x ∈ (I : Set F) at hx; rwa [← mem_span_basisOfFractionalIdeal] at hx
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
  refine ⟨fun j ↦ (c j : ZMod (Ideal.absNorm M)), ?_⟩
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  simp only [← Nat.cast_smul_eq_nsmul ℤ]
  change (∑ j, ((c j : ZMod (Ideal.absNorm M)).val : ℤ) • bI j) - x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)
  have hdiff : (∑ j, ((c j : ZMod (Ideal.absNorm M)).val : ℤ) • bI j) - x =
      (Ideal.absNorm M : ℤ) • (∑ j, (-(c j / (Ideal.absNorm M : ℤ))) • bI j) := by
    rw [← hc, Finsupp.sum, Finset.sum_subset (Finset.subset_univ c.support)
        (fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]),
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : NeZero (Ideal.absNorm M) := ⟨hN0⟩
    rw [ZMod.val_intCast, ← smul_assoc, smul_eq_mul, ← sub_smul]
    congr 1; linarith [Int.mul_ediv_add_emod (c j) (Ideal.absNorm M : ℤ)]
  rw [hdiff]
  exact hsmul _ (Submodule.sum_mem _ fun j _ ↦ by
    rw [← Int.cast_smul_eq_zsmul (𝓞 F)]
    exact Submodule.smul_mem _ _ (hbI j))

end Lib.HilbertModularForms
