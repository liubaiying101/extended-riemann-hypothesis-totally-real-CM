module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.ConstTermBasic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaiseChar
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaiseCuspShift
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge

/-!
# Level-raised constant-term base cases (`χ₂` finitely primitive, `DK21 Thm 4.7/4.8`)

Assembles `constTerm_levelRaised_prim_gt_one` and `constTerm_levelRaised_prim_eq_one` from
`exists_levelRaise_shiftedCusp`, `normConstTerm_levelRaise_eq_shifted`, `ConstTermBasic`,
`cuspSets_shiftedCusp`, and `eisPVal_shiftedCusp`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem toAlpoge_inducedProdChar {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) :
    toAlpoge (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) = toAlpoge χ₁ * toAlpoge χ₂⁻¹ := by
  ext c
  change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus (𝔫₁ * 𝔫₂))
      (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) (New.Tower.alpogeIdeleClassEquiv F c) : ℂˣ) : ℂ) =
    ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₁) χ₁
        (New.Tower.alpogeIdeleClassEquiv F c) : ℂˣ) : ℂ) *
      ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫₂) χ₂⁻¹
        (New.Tower.alpogeIdeleClassEquiv F c) : ℂˣ) : ℂ)
  rw [inducedProdChar, map_mul, ContinuousMonoidHom.mul_apply, Units.val_mul]
  congr 1
  · have h1 : χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂)) =
        RayClassCharacter.induced (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂) χ₁ := by ext x; simp
    rw [h1, HeckeCharacter.ofRayClassCharacter_induced]
  · have h2 : χ₂⁻¹.comp (classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂)) =
        RayClassCharacter.induced (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) χ₂⁻¹ := by ext x; simp
    rw [h2, HeckeCharacter.ofRayClassCharacter_induced]

omit [NumberField.IsTotallyReal F] in
private theorem dvd_finiteConductor0_inducedProdChar_iff {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hcop0 : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ (finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)).1 ↔
      v.asIdeal ∣ (finiteConductor0 χ₁).1 ∨ v.asIdeal ∣ (finiteConductor0 χ₂).1 := by
  set χp := inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹
  rw [← not_iff_not, not_or, ← toAlpoge_conductor_eq χp, ← toAlpoge_conductor_eq χ₁,
    ← finCond_inv χ₂, ← toAlpoge_conductor_eq χ₂⁻¹]
  have h1 := (toAlpoge χ₁).not_dvd_conductor_iff v
  have h2 := (toAlpoge χ₂⁻¹).not_dvd_conductor_iff v
  have hp := (toAlpoge χp).not_dvd_conductor_iff v
  have hloc : ∀ u : (v.adicCompletion F)ˣ,
      (toAlpoge χp).localComponent v u =
        (toAlpoge χ₁).localComponent v u * (toAlpoge χ₂⁻¹).localComponent v u := fun u ↦
    congrArg (fun f : GroundTheory.Global.HeckeCharacter F ↦
      f (GroundTheory.Global.IdeleClassGroup.mk F (GroundTheory.Global.IdeleGroup.finiteEmbedding v u)))
      (toAlpoge_inducedProdChar χ₁ χ₂)
  have hnot_both : ¬ (v.asIdeal ∣ (toAlpoge χ₁).conductor ∧ v.asIdeal ∣ (toAlpoge χ₂⁻¹).conductor) := by
    rintro ⟨ha, hb⟩
    rw [toAlpoge_conductor_eq χ₁] at ha; rw [toAlpoge_conductor_eq χ₂⁻¹, finCond_inv χ₂] at hb
    exact v.isPrime.ne_top (top_le_iff.mp
      (Ideal.isCoprime_iff_sup_eq.mp hcop0 ▸ sup_le (Ideal.le_of_dvd ha) (Ideal.le_of_dvd hb)))
  constructor
  · intro hvp
    have hUp := hp.mp hvp
    by_contra hnot
    rw [not_and_or, not_not, not_not] at hnot
    rcases hnot with ha | hb
    · have hU2 := h2.mp (fun hb' ↦ hnot_both ⟨ha, hb'⟩)
      refine (h1.mpr fun u hu ↦ ?_) ha
      have hpu : (toAlpoge χp).localComponent v u = 1 := hUp hu
      have h2u : (toAlpoge χ₂⁻¹).localComponent v u = 1 := hU2 hu
      have heq := hloc u
      rw [hpu, h2u, mul_one] at heq
      rw [MonoidHom.mem_ker]; exact heq.symm
    · have hU1 := h1.mp (fun ha' ↦ hnot_both ⟨ha', hb⟩)
      refine (h2.mpr fun u hu ↦ ?_) hb
      have hpu : (toAlpoge χp).localComponent v u = 1 := hUp hu
      have h1u : (toAlpoge χ₁).localComponent v u = 1 := hU1 hu
      have heq := hloc u
      rw [hpu, h1u, one_mul] at heq
      rw [MonoidHom.mem_ker]; exact heq.symm
  · rintro ⟨ha, hb⟩
    refine hp.mpr fun u hu ↦ ?_
    have h1u : (toAlpoge χ₁).localComponent v u = 1 := h1.mp ha hu
    have h2u : (toAlpoge χ₂⁻¹).localComponent v u = 1 := h2.mp hb hu
    rw [MonoidHom.mem_ker]
    change (toAlpoge χp).localComponent v u = 1
    rw [hloc, h1u, h2u, mul_one]

omit [NumberField.IsTotallyReal F] in
private theorem mem_primesDivNotDiv_iff {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hprim : IsFinitePrimitive χ₂)
    (hcop0 : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1)
    (hcop1 : IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1)
    (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ primesDivNotDiv (𝔫₁ * 𝔫₂) (finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)) ↔
      v.asIdeal ∣ (imprimitivePart χ₁).1 ∧ ¬ v.asIdeal ∣ 𝔫₂.1 := by
  have hprim' : (finiteConductor0 χ₂).1 = 𝔫₂.1 := hprim
  have h𝔫₁ : 𝔫₁.1 = (finiteConductor0 χ₁).1 * (imprimitivePart χ₁).1 :=
    congrArg Subtype.val (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1)
  simp only [primesDivNotDiv, Finset.mem_sdiff, Modulus.mem_support_iff]
  change v.asIdeal ∣ (𝔫₁ * 𝔫₂).1 ∧ ¬ v.asIdeal ∣ (finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)).1 ↔ _
  rw [Submonoid.coe_mul, h𝔫₁, Ideal.dvd_iff_le, v.isPrime.mul_le, v.isPrime.mul_le,
    ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le,
    dvd_finiteConductor0_inducedProdChar_iff χ₁ χ₂ hcop0 v, hprim', not_or]
  constructor
  · rintro ⟨(h0 | h1) | h2, hn0, hn2⟩
    · exact absurd h0 hn0
    · exact ⟨h1, hn2⟩
    · exact absurd h2 hn2
  · rintro ⟨h1, hn2⟩
    refine ⟨Or.inl (Or.inr h1), fun h0 ↦ ?_, hn2⟩
    exact v.isPrime.ne_top (top_le_iff.mp
      (Ideal.isCoprime_iff_sup_eq.mp hcop1 ▸ sup_le (Ideal.le_of_dvd h0) (Ideal.le_of_dvd h1)))

omit [NumberField.IsTotallyReal F] in
private theorem cInftySet_antitone_left (P : PolarizationData F) {𝔞 𝔟 𝔫 : (Ideal (𝓞 F))⁰}
    (h : 𝔞.1 ∣ 𝔟.1) {𝒜 : CuspRep F} (hmem : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔟 𝔫) :
    𝒜.toCusp P 𝔫 ∈ CInftySet 𝔞 𝔫 := by
  intro v
  have hmod : narrowRayModulus 𝔞 ∣ narrowRayModulus 𝔟 :=
    Modulus.dvd_iff.mpr ⟨h, Finset.Subset.refl _⟩
  have hmin : min ((narrowRayModulus 𝔞).exponent v) ((narrowRayModulus 𝔫).exponent v) ≤
      min ((narrowRayModulus 𝔟).exponent v) ((narrowRayModulus 𝔫).exponent v) :=
    min_le_min_right _ (Modulus.exponent_mono hmod v)
  have hle : WithZero.exp (-((min ((narrowRayModulus 𝔟).exponent v)
        ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) ≤
      WithZero.exp (-((min ((narrowRayModulus 𝔞).exponent v)
        ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) :=
    WithZero.exp_le_exp.mpr (by omega)
  exact (hmem v).trans (mul_le_mul_of_nonneg_right hle zero_le)

omit [NumberField.IsTotallyReal F] in
private theorem cInftySet_primeIdeal0_iff_dvd_cuspC (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)} (hvn : v.asIdeal ∣ 𝔫.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 ↔ v.asIdeal ∣ cuspC P 𝒜 := by
  have hmul : idealDiv 𝔫 (primeIdeal0 v) * primeIdeal0 v = 𝔫 := by
    rw [mul_comm]; exact (idealDiv_spec hvn).symm
  have hiff := cInftySet_iff_dvd_cuspC P (idealDiv 𝔫 (primeIdeal0 v)) (primeIdeal0 v) 𝒜
  rwa [hmul] at hiff

private theorem evalSignedChar_neg_c_eq_zero (P : PolarizationData F) {𝔫₁ 𝔟₀ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (𝒜 : CuspRep F) {v : HeightOneSpectrum (𝓞 F)}
    (hv1 : v.asIdeal ∣ 𝔫₁.1) (hv0 : ¬ v.asIdeal ∣ 𝔟₀.1) (hvc : v.asIdeal ∣ cuspC P 𝒜) :
    evalSignedChar χ₁ (-𝒜.c)
      (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔟₀)⁻¹) = 0 := by
  classical
  have hne1 : 𝔫₁ ≠ 1 := fun h ↦ by
    rw [h, OneMemClass.coe_one, Ideal.one_eq_top] at hv1
    exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hv1))
  by_cases hc0 : 𝒜.c = 0
  · simp [evalSignedChar, hc0, hne1]
  have hnc0 : -𝒜.c ≠ 0 := neg_ne_zero.mpr hc0
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔟₀)⁻¹
  let A : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 (-𝒜.c) hnc0) * I
  have hnot : A ∉ idealsPrimeTo (narrowRayModulus 𝔫₁) := by
    intro hmem
    have hcnt0 := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v
      ((Modulus.mem_support_iff (narrowRayModulus 𝔫₁) v).mpr hv1)
    have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
      have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
      rw [cuspC_coe_eq] at hJ0; simp [hc0, Units.ne_zero] at hJ0
    have hA_eq : (A : FractionalIdeal (𝓞 F)⁰ F) =
        (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
          ((FractionalIdeal.mk0 F 𝔟₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
      simp only [A, I, Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, spanSingleton_neg_eq,
        Units.val_inv_eq_inv_val]
      rw [cuspC_coe_eq]; ring
    have hcntA : FractionalIdeal.count F v (A : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) -
          FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔟₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hA_eq, FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr hc_ne)
          (inv_ne_zero (Units.ne_zero _)), FractionalIdeal.count_inv]
      ring
    have hcnt_b : FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔟₀ : FractionalIdeal (𝓞 F)⁰ F) = 0 :=
      (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔟₀.2)).mpr hv0
    have hcnt_c : FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h0 ↦ absurd ((FractionalIdeal.count_coeIdeal_eq_zero_iff hc_ne).mp h0) (not_not.mpr hvc)
    omega
  rw [evalSignedChar, dite_eq_right hnc0, charOnFracIdeal, dite_eq_right hnot, mul_zero]

private theorem deltaCInfty_mul_eisPVal_primesDivNotDiv_eq (P : PolarizationData F) (k : ℤ)
    (𝔫₁ 𝔫₂ 𝔩 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hprim : IsFinitePrimitive χ₂)
    (hcop0 : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1)
    (hcop1 : IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
    let 𝔞₁ := imprimitivePart χ₁
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv (𝔫₁ * 𝔫₂) 𝔣) =
      deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (JSet P 𝔫 𝔞₁ 𝒜) := by
  intro 𝔫 𝔞₁ 𝔣
  by_cases hinf : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔫₂ 𝔫
  · simp only [deltaCInfty, hinf, ↓reduceIte, one_mul]
    by_cases heq : primesDivNotDiv (𝔫₁ * 𝔫₂) 𝔣 = JSet P 𝔫 𝔞₁ 𝒜
    · rw [heq]
    have hsub : JSet P 𝔫 𝔞₁ 𝒜 ⊆ primesDivNotDiv (𝔫₁ * 𝔫₂) 𝔣 := fun v hv ↦ by
      simp only [JSet, Finset.mem_filter, Modulus.mem_support_iff] at hv
      refine (mem_primesDivNotDiv_iff χ₁ χ₂ hprim hcop0 hcop1 v).mpr ⟨hv.1, fun hv2 ↦ ?_⟩
      have hvn : v.asIdeal ∣ 𝔫.1 := dvd_trans hv2 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have hinfv := cInftySet_antitone_left P (𝔞 := primeIdeal0 v) (𝔟 := 𝔫₂) hv2 hinf
      exact ((cInftySet_iff_not_c0Set_primeIdeal0 P hvn 𝒜).mp hinfv) hv.2
    have hex : ∃ v ∈ primesDivNotDiv (𝔫₁ * 𝔫₂) 𝔣, v ∉ JSet P 𝔫 𝔞₁ 𝒜 := by
      by_contra hno; push Not at hno
      exact heq (Finset.Subset.antisymm (fun v hv ↦ hno v hv) hsub)
    obtain ⟨v, hvT, hvJ⟩ := hex
    obtain ⟨hva1, hvn2⟩ := (mem_primesDivNotDiv_iff χ₁ χ₂ hprim hcop0 hcop1 v).mp hvT
    have hnot0 : 𝒜.toCusp P 𝔫 ∉ C0Set (primeIdeal0 v) 𝔫 := fun h0 ↦ by
      simp only [JSet, Finset.mem_filter, Modulus.mem_support_iff] at hvJ
      exact hvJ ⟨hva1, h0⟩
    have hva1_dvd_n1 : v.asIdeal ∣ 𝔫₁.1 := dvd_trans hva1 ⟨(finiteConductor0 χ₁).1,
      (congrArg Subtype.val
        (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1)).trans
        (by rw [Submonoid.coe_mul, mul_comm]; rfl)⟩
    have hvn : v.asIdeal ∣ 𝔫.1 := dvd_trans hva1_dvd_n1 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hvc := (cInftySet_primeIdeal0_iff_dvd_cuspC P hvn 𝒜).mp
      ((cInftySet_iff_not_c0Set_primeIdeal0 P hvn 𝒜).mpr hnot0)
    have hb0 : finiteConductor0 χ₂ = 𝔫₂ := Subtype.ext hprim
    have hzero := evalSignedChar_neg_c_eq_zero P χ₁ 𝒜 hva1_dvd_n1 (hb0 ▸ hvn2) hvc
    simp [eisPVal, hzero]
  · simp [deltaCInfty, hinf]

/-- Base case (`χ₂` finitely primitive) of `constTerm_levelRaised_gt_one`. -/
theorem constTerm_levelRaised_prim_gt_one (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hcop0 : IsCoprime (finiteConductor0 χ₁).1 (finiteConductor0 χ₂).1)
    (hsq1 : Squarefree (imprimitivePart χ₁).1)
    (hcop1 : IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
    let 𝔞₁ := imprimitivePart χ₁
    normConstTerm P k 𝔫 (levelRaise k 𝔪 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
      deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (JSet P 𝔫 𝔞₁ 𝒜) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
        (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) := by
  let _ := hsq1
  intro 𝔫 𝔞₁
  have hf : eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ ∈ ModularForms k (K1 (𝔫₁ * 𝔫₂)) :=
    ModularFormsChar_le k _ _
      (eisensteinSeries_mem P k 𝔫₁ 𝔫₂ χ₁ χ₂ (hasEisenstein_all P k (by omega) 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hnotex))
  obtain ⟨t, 𝒜', u, ht, hu, hcl, hmat, htP, hper, hgl, hm, hB, hC⟩ :=
    exists_levelRaise_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 hsql hcopl hml 𝒜
  rw [normConstTerm_levelRaise_eq_shifted P k (𝔫₁ * 𝔫₂) 𝔩 𝔪 hsql hcopl hml hf 𝒜 𝒜' t u ht hu hcl
      hmat htP hgl hB,
    constTerm_gt_one P k hk 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hprim hnotex 𝒜',
    (cuspSets_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 𝔫₂ hsql hcopl hml (dvd_mul_left _ _) 𝒜 𝒜' hC).1,
    eisPVal_shiftedCusp P k 𝔫₁ 𝔫₂ 𝔩 𝔪 χ₁ χ₂ hsql hcopl hml 𝒜 𝒜' t ht hmat hper hm hB]
  have hprod : (∏ v ∈ JSet P 𝔫 𝔪 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
      (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹) =
      ∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [mul_inv, mul_comm]
  rw [← deltaCInfty_mul_eisPVal_primesDivNotDiv_eq P k 𝔫₁ 𝔫₂ 𝔩 χ₁ χ₂ hprim hcop0 hcop1 𝒜,
    ← hprod]
  ring

/-- Base case (`χ₂` finitely primitive) of `constTerm_levelRaised_eq_one`. -/
theorem constTerm_levelRaised_prim_eq_one (P : PolarizationData F)
    (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign 1 χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (hcop : IsCoprime 𝔫₁.1 𝔫₂.1)
    (hsq1 : Squarefree (imprimitivePart χ₁).1)
    (hcop1 : IsCoprime (finiteConductor0 χ₁).1 (imprimitivePart χ₁).1)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂ * 𝔩
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    normConstTerm P 1 𝔫 (levelRaise 1 𝔪 (eisensteinSeries P 1 𝔫₁ 𝔫₂ χ₁ χ₂)) 𝒜 =
      deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P 1 χ₁ χ₂ 𝒜 ∅ (JSet P 𝔫 𝔞₁ 𝒜) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
        (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) +
      deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 * eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
        (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
        (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹) := by
  let _ := hsq1
  intro 𝔫 𝔞₀ 𝔞₁
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (1 : ℤ) = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F) := fun ⟨_, h, _⟩ ↦ by norm_num at h
  have hf : eisensteinSeries P 1 𝔫₁ 𝔫₂ χ₁ χ₂ ∈ ModularForms 1 (K1 (𝔫₁ * 𝔫₂)) :=
    ModularFormsChar_le 1 _ _
      (eisensteinSeries_mem P 1 𝔫₁ 𝔫₂ χ₁ χ₂ (hasEisenstein_all P 1 le_rfl 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hnotex))
  have ha0_dvd : 𝔞₀.1 ∣ 𝔫₁.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1
  have ha1_dvd : 𝔞₁.1 ∣ 𝔫₁.1 := ⟨𝔞₀.1,
    (congrArg Subtype.val (idealDiv_spec ha0_dvd)).trans
      (by rw [Submonoid.coe_mul, mul_comm]; rfl)⟩
  have hcop0 : IsCoprime 𝔞₀.1 (finiteConductor0 χ₂).1 := by
    obtain ⟨x, y, hxy⟩ := hcop
    obtain ⟨u, hu⟩ := ha0_dvd
    obtain ⟨w, hw⟩ := show (finiteConductor0 χ₂).1 ∣ 𝔫₂.1 from
      (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1
    exact ⟨x * u, y * w, calc x * u * 𝔞₀.1 + y * w * (finiteConductor0 χ₂).1
        = x * (𝔞₀.1 * u) + y * ((finiteConductor0 χ₂).1 * w) := by ring
      _ = x * 𝔫₁.1 + y * 𝔫₂.1 := by rw [← hu, ← hw]
      _ = 1 := hxy⟩
  obtain ⟨t, 𝒜', u, ht, hu, hcl, hmat, htP, hper, hgl, hm, hB, hC⟩ :=
    exists_levelRaise_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 hsql hcopl hml 𝒜
  have hcopl' : IsCoprime (𝔫₂ * 𝔫₁).1 𝔩.1 := by rwa [mul_comm 𝔫₂ 𝔫₁]
  have hm' : 𝔪 = prodIdeal (JSet P (𝔫₂ * 𝔫₁ * 𝔩) 𝔪 𝒜) *
      prodIdeal (JSetCompl P (𝔫₂ * 𝔫₁ * 𝔩) 𝔪 𝒜) := by rwa [mul_comm 𝔫₂ 𝔫₁]
  have hB' : cuspB P 𝒜' = (toPrincipalIdeal (𝓞 F) F t)⁻¹ * cuspB P 𝒜 *
      (FractionalIdeal.mk0 F (prodIdeal (JSet P (𝔫₂ * 𝔫₁ * 𝔩) 𝔪 𝒜)))⁻¹ := by
    rwa [mul_comm 𝔫₂ 𝔫₁]
  have hs1 := cuspSets_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 𝔫₁ hsql hcopl hml (dvd_mul_right _ _) 𝒜 𝒜' hC
  have hs2 := cuspSets_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 𝔫₂ hsql hcopl hml (dvd_mul_left _ _) 𝒜 𝒜' hC
  have hs0 := cuspSets_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 𝔞₀ hsql hcopl hml
    (dvd_trans ha0_dvd (dvd_mul_right _ _)) 𝒜 𝒜' hC
  have hs1' := cuspSets_shiftedCusp P (𝔫₁ * 𝔫₂) 𝔩 𝔪 𝔞₁ hsql hcopl hml
    (dvd_trans ha1_dvd (dvd_mul_right _ _)) 𝒜 𝒜' hC
  rw [normConstTerm_levelRaise_eq_shifted P 1 (𝔫₁ * 𝔫₂) 𝔩 𝔪 hsql hcopl hml hf 𝒜 𝒜' t u ht hu hcl
      hmat htP hgl hB,
    constTerm_eq_one P 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hprim hcop 𝒜',
    hs1.2.1, hs2.1, hs0.1, hs2.2.1, hs1'.2.2.2, hs1'.2.2.1,
    eisPVal_shiftedCusp P 1 𝔫₁ 𝔫₂ 𝔩 𝔪 χ₁ χ₂ hsql hcopl hml 𝒜 𝒜' t ht hmat hper hm hB,
    eisPVal_shiftedCusp P 1 𝔫₂ 𝔫₁ 𝔩 𝔪 χ₂ χ₁ hsql hcopl' hml 𝒜 𝒜' t ht hmat hper hm' hB']
  simp only [mul_comm 𝔫₂ 𝔫₁]
  have hswap := deltaCInfty_mul_eisPVal_primesDivNotDiv_eq P 1 𝔫₁ 𝔫₂ 𝔩 χ₁ χ₂ hprim hcop0 hcop1 𝒜
  have hprod (g : HeightOneSpectrum (𝓞 F) → ℂ) :
      (∏ v ∈ JSet P 𝔫 𝔪 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ (1 : ℤ))⁻¹) *
        (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (g v)⁻¹) =
      ∏ v ∈ JSet P 𝔫 𝔪 𝒜, (g v * (Ideal.absNorm v.asIdeal : ℂ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [zpow_one, mul_inv, mul_comm]
  rw [mul_add, ← hprod (fun v ↦ charOnIdeal χ₂ v.asIdeal),
    ← hprod (fun v ↦ charOnIdeal χ₁ v.asIdeal)]
  congr 1
  · linear_combination (deltaC0 P 𝔫₁ 𝔫 𝒜 *
      (∏ v ∈ JSet P 𝔫 𝔪 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ (1 : ℤ))⁻¹) *
      (∏ v ∈ JSet P 𝔫 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹) *
      (∏ v ∈ JSetCompl P 𝔫 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹)) * hswap
  · ring

end Lib.HilbertModularForms
