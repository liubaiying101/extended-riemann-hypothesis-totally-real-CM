module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Double-quotient splitting and character-sum vanishing on `fracQuot`

Proves `finsum_fracQuot_mul_eq_double` (splitting a sum over `I / (I 𝔞 𝔟)` into `I / (I 𝔞)` and
`(I 𝔞) / (I 𝔞 𝔟)`) and `finsum_evalSignedChar_coset_eq_zero` (vanishing of `evalSignedChar χ`
summed over a coset `a₀ + (I 𝔟) / (I 𝔫)` whenever `finiteConductor0 χ ∤ 𝔟`).
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

private lemma fracQuot_mul_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      (I : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]
  simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔞.1))
    (FractionalIdeal.zero_le _)

private lemma fracQuot_mul_mul_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 𝔟 : (Ideal (𝓞 F))⁰) :
    ((I * FractionalIdeal.mk0 F (𝔞 * 𝔟) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [map_mul, ← mul_assoc]
  simpa [Units.val_mul] using fracQuot_mul_le (I * FractionalIdeal.mk0 F 𝔞) 𝔟

omit [NumberField F] in
private lemma fracQuotRep_mem {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q : fracQuot I J) :
    fracQuotRep q ∈ (I : FractionalIdeal (𝓞 F)⁰ F) :=
  (Quotient.out q).2

omit [NumberField F] in
private lemma fracQuotRep_mk_sub_mem {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (x : F) (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    fracQuotRep (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) - x ∈
      (J : FractionalIdeal (𝓞 F)⁰ F) := by
  have h : Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J)) =
      (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) := Quotient.out_eq _
  rw [Submodule.Quotient.eq] at h
  exact h

omit [NumberField F] in
private lemma fracQuotRep_eq_iff {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q₁ q₂ : fracQuot I J) :
    q₁ = q₂ ↔ fracQuotRep q₁ - fracQuotRep q₂ ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
  have h1 : (Submodule.Quotient.mk (Quotient.out q₁) : fracQuot I J) = q₁ := Quotient.out_eq q₁
  have h2 : (Submodule.Quotient.mk (Quotient.out q₂) : fracQuot I J) = q₂ := Quotient.out_eq q₂
  have h : q₁ = q₂ ↔
      (Submodule.Quotient.mk (Quotient.out q₁) : fracQuot I J) =
        Submodule.Quotient.mk (Quotient.out q₂) := by rw [h1, h2]
  rw [h, Submodule.Quotient.eq]
  rfl

/-- Splitting a finite sum over `fracQuot I (I * (𝔞 * 𝔟))` into a double sum over
`fracQuot I (I * 𝔞)` and `fracQuot (I * 𝔞) (I * (𝔞 * 𝔟))` when the summand is invariant
modulo `I * (𝔞 * 𝔟)`. -/
theorem finsum_fracQuot_mul_eq_double (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (𝔞 𝔟 : (Ideal (𝓞 F))⁰) (f : F → ℂ)
    (hf : ∀ x y : F, x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) →
      y ∈ (I * FractionalIdeal.mk0 F (𝔞 * 𝔟) : FractionalIdeal (𝓞 F)⁰ F) → f (x + y) = f x) :
    (∑ᶠ q : fracQuot I (I * FractionalIdeal.mk0 F (𝔞 * 𝔟)), f (fracQuotRep q)) =
      ∑ᶠ q₁ : fracQuot I (I * FractionalIdeal.mk0 F 𝔞),
        ∑ᶠ q₂ : fracQuot (I * FractionalIdeal.mk0 F 𝔞) (I * FractionalIdeal.mk0 F (𝔞 * 𝔟)),
          f (fracQuotRep q₁ + fracQuotRep q₂) := by
  let J := I * FractionalIdeal.mk0 F 𝔞
  let K := I * FractionalIdeal.mk0 F (𝔞 * 𝔟)
  have hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := fracQuot_mul_le I 𝔞
  have hKJ : (K : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F) := fracQuot_mul_mul_le I 𝔞 𝔟
  have : Finite (fracQuot I K) := finite_fracQuot (hKJ.trans hJI)
  have : Finite (fracQuot I J) := finite_fracQuot hJI
  have : Finite (fracQuot J K) := finite_fracQuot hKJ
  let : Fintype (fracQuot I K) := Fintype.ofFinite _
  let : Fintype (fracQuot I J) := Fintype.ofFinite _
  let : Fintype (fracQuot J K) := Fintype.ofFinite _
  let φ : fracQuot I J × fracQuot J K → fracQuot I K := fun p ↦
    Submodule.Quotient.mk ⟨fracQuotRep p.1 + fracQuotRep p.2,
      Submodule.add_mem _ (fracQuotRep_mem p.1) (hJI (fracQuotRep_mem p.2))⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun ⟨q₁, q₂⟩ ⟨q₁', q₂'⟩ heq ↦ ?_, fun q ↦ ?_⟩
    · have hsubK : (fracQuotRep q₁ + fracQuotRep q₂) - (fracQuotRep q₁' + fracQuotRep q₂') ∈
          (K : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [Submodule.Quotient.eq] at heq; exact heq
      have hsubJ : (fracQuotRep q₁ - fracQuotRep q₁') + (fracQuotRep q₂ - fracQuotRep q₂') ∈
          (J : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← add_sub_add_comm]; exact hKJ hsubK
      have hq2J : fracQuotRep q₂ - fracQuotRep q₂' ∈ (J : FractionalIdeal (𝓞 F)⁰ F) :=
        Submodule.sub_mem _ (fracQuotRep_mem q₂) (fracQuotRep_mem q₂')
      have hq1 : q₁ = q₁' := (fracQuotRep_eq_iff q₁ q₁').mpr (by simpa using Submodule.sub_mem _ hsubJ hq2J)
      subst hq1
      have hq2 : q₂ = q₂' := (fracQuotRep_eq_iff q₂ q₂').mpr (by simpa using hsubK)
      subst hq2; rfl
    · let q₁ : fracQuot I J := Submodule.Quotient.mk ⟨fracQuotRep q, fracQuotRep_mem q⟩
      have hyJ : fracQuotRep q - fracQuotRep q₁ ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa using Submodule.neg_mem _ (fracQuotRep_mk_sub_mem (J := J) (fracQuotRep q) (fracQuotRep_mem q))
      let q₂ : fracQuot J K := Submodule.Quotient.mk ⟨fracQuotRep q - fracQuotRep q₁, hyJ⟩
      refine ⟨(q₁, q₂), ?_⟩
      have hsubK : (fracQuotRep q₁ + fracQuotRep q₂) - fracQuotRep q ∈
          (K : FractionalIdeal (𝓞 F)⁰ F) := by
        convert fracQuotRep_mk_sub_mem (J := K) (fracQuotRep q - fracQuotRep q₁) hyJ using 1; ring
      have hq' : (Submodule.Quotient.mk ⟨fracQuotRep q, fracQuotRep_mem q⟩ : fracQuot I K) = q :=
        Quotient.out_eq q
      rw [← hq', Submodule.Quotient.eq]; exact hsubK
  have hφ_val : ∀ p : fracQuot I J × fracQuot J K,
      f (fracQuotRep p.1 + fracQuotRep p.2) = f (fracQuotRep (φ p)) := fun p ↦ by
    have hmem : fracQuotRep (φ p) - (fracQuotRep p.1 + fracQuotRep p.2) ∈
        (K : FractionalIdeal (𝓞 F)⁰ F) :=
      fracQuotRep_mk_sub_mem _ (Submodule.add_mem _ (fracQuotRep_mem p.1) (hJI (fracQuotRep_mem p.2)))
    rw [← add_sub_cancel (fracQuotRep p.1 + fracQuotRep p.2) (fracQuotRep (φ p))]
    exact (hf _ _ (Submodule.add_mem _ (fracQuotRep_mem p.1) (hJI (fracQuotRep_mem p.2))) hmem).symm
  simp only [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective φ hφ_bij _ _ hφ_val).symm

private lemma coprime_of_ne_prime {v 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (h : v ≠ 𝔭) :
    IsCoprime v.asIdeal 𝔭.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.mpr
    (v.isMaximal.coprime_of_ne 𝔭.isMaximal (fun heq ↦ h (IsDedekindDomain.HeightOneSpectrum.ext heq)))

private lemma exists_coset_shift_witness [NumberField.IsTotallyReal F]
    {𝔫 𝔟 : (Ideal (𝓞 F))⁰} (h𝔟 : 𝔟.1 ∣ 𝔫.1) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hndvd : ¬ (finiteConductor0 χ).1 ∣ 𝔟.1) :
    ∃ u : 𝓞 F, u ≠ 0 ∧ NumberField.IsTotallyPositive (u : F) ∧
      u - 1 ∈ 𝔟.1 ∧ Ideal.span {u} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) ∧
      charOnIdeal χ (Ideal.span {u}) ≠ 1 := by
  classical
  let 𝔞 := finiteConductor0 χ
  have h𝔞𝔫 : 𝔞.1 ∣ 𝔫.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ)).1
  have hex_p : ∃ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      (narrowRayModulus 𝔟).exponent 𝔭 < (narrowRayModulus 𝔞).exponent 𝔭 := by
    by_contra hle; push Not at hle
    exact hndvd (Ideal.dvd_iff_le.mpr fun y hy ↦
      (narrowRayModulus 𝔞).mem_finitePart_of_forall_mem_pow_exponent fun v _ ↦
        (Ideal.pow_le_pow_right (hle v))
          (Ideal.dvd_iff_le.mp ((narrowRayModulus 𝔟).pow_exponent_dvd_finitePart v) hy))
  obtain ⟨𝔭, h𝔭_lt⟩ := hex_p
  have h𝔭_pos : 0 < (narrowRayModulus 𝔞).exponent 𝔭 := by omega
  have h𝔭 : 𝔭.asIdeal ∣ 𝔞.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔞) 𝔭).mp
    ((Modulus.mem_support_iff_exponent_ne_zero _ 𝔭).mpr h𝔭_pos.ne')
  obtain ⟨u₀, _, hu₀pos, hu₀sub, hu₀mem, hu₀ne⟩ := exists_totallyPositive_sub_one_mem_and_char_ne_one
    (rayCharPrimFin χ) (congrArg Modulus.finitePart (conductor_rayCharPrimFin χ)) h𝔭
  let m₁ : Ideal (𝓞 F) := 𝔭.asIdeal ^ (narrowRayModulus 𝔞).exponent 𝔭
  let m₂ : Ideal (𝓞 F) :=
    ∏ v ∈ (narrowRayModulus 𝔫).support.erase 𝔭, v.asIdeal ^ (narrowRayModulus 𝔫).exponent v
  have hm₁₂_ne : m₁ * m₂ ≠ ⊥ := by
    change m₁ * m₂ ≠ 0
    exact mul_ne_zero (pow_ne_zero _ (by simpa [Ideal.zero_eq_bot] using 𝔭.ne_bot))
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (by simpa [Ideal.zero_eq_bot] using v.ne_bot))
  have hcop : IsCoprime m₁ m₂ := IsCoprime.prod_right fun v hv ↦
    ((coprime_of_ne_prime (Finset.mem_erase.mp hv).1).symm.pow_left).pow_right
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
  let r : 𝓞 F := a + b * u₀
  have hr₁ : r - u₀ ∈ m₁ := by
    have h : r - u₀ = a * (1 - u₀) := by dsimp [r]; linear_combination u₀ * hab
    rw [h]; exact m₁.mul_mem_right _ ha
  have hr₂ : r - 1 ∈ m₂ := by
    have h : r - 1 = b * (u₀ - 1) := by dsimp [r]; linear_combination hab
    rw [h]; exact m₂.mul_mem_right _ hb
  obtain ⟨u, hu0, hur, hupos⟩ := NumberField.exists_isTotallyPositive_sub_mem hm₁₂_ne r
  have hu_u₀ : u - u₀ ∈ m₁ := by
    simpa [sub_add_sub_cancel] using m₁.add_mem (Ideal.mul_le_left hur) hr₁
  have hu_1 : u - 1 ∈ m₂ := by
    simpa [sub_add_sub_cancel] using m₂.add_mem (Ideal.mul_le_right hur) hr₂
  let 𝔞' := idealDiv 𝔞 (primeIdeal0 𝔭)
  have h𝔞_eq : 𝔭.asIdeal * 𝔞'.1 = 𝔞.1 := by
    have hspec := idealDiv_spec (𝔪 := 𝔞) (𝔮 := primeIdeal0 𝔭) (primeIdeal0_val 𝔭 ▸ h𝔭)
    simpa [Submonoid.coe_mul, primeIdeal0_val] using congrArg Subtype.val hspec.symm
  have hpow_𝔞' : 𝔭.asIdeal ^ ((narrowRayModulus 𝔞).exponent 𝔭 - 1) ∣ 𝔞'.1 := by
    have hdvd := (narrowRayModulus 𝔞).pow_exponent_dvd_finitePart 𝔭
    rw [narrowRayModulus_finitePart, ← h𝔞_eq, ← Nat.sub_add_cancel h𝔭_pos, pow_succ'] at hdvd
    exact (mul_dvd_mul_iff_left 𝔭.ne_bot).mp hdvd
  have hu₀_sub_pow : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v ≠ 𝔭 →
      u₀ - 1 ∈ v.asIdeal ^ (narrowRayModulus 𝔞).exponent v := fun v hv ↦ by
    have hdvd := (narrowRayModulus 𝔞).pow_exponent_dvd_finitePart v
    rw [narrowRayModulus_finitePart, ← h𝔞_eq] at hdvd
    exact Ideal.dvd_iff_le.mp ((coprime_of_ne_prime hv).pow_left.dvd_of_dvd_mul_left hdvd) hu₀sub
  have hu_mem_b : u - 1 ∈ 𝔟.1 := (narrowRayModulus 𝔟).mem_finitePart_of_forall_mem_pow_exponent
    fun v _ ↦ by
      by_cases hv : v = 𝔭
      · subst hv
        simpa [sub_add_sub_cancel] using (v.asIdeal ^ (narrowRayModulus 𝔟).exponent v).add_mem
          ((Ideal.pow_le_pow_right h𝔭_lt.le) hu_u₀)
          (((Ideal.le_of_dvd hpow_𝔞').trans (Ideal.pow_le_pow_right (by omega))) hu₀sub)
      · by_cases hv0 : (narrowRayModulus 𝔟).exponent v = 0
        · simp [hv0]
        · have hv_sup : v ∈ (narrowRayModulus 𝔫).support.erase 𝔭 := Finset.mem_erase.mpr
            ⟨hv, (Modulus.mem_support_iff _ v).mpr (dvd_trans
              ((Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hv0)) h𝔟)⟩
          have hle_exp : (narrowRayModulus 𝔟).exponent v ≤ (narrowRayModulus 𝔫).exponent v :=
            Modulus.exponent_mono
              ((Modulus.dvd_iff (𝔪 := narrowRayModulus 𝔟) (𝔫 := narrowRayModulus 𝔫)).mpr
                ⟨h𝔟, Finset.Subset.refl _⟩) v
          exact ((Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv_sup)).trans
            (Ideal.pow_le_pow_right hle_exp)) hu_1
  have hu_sub_𝔞 : u - u₀ ∈ 𝔞.1 := (narrowRayModulus 𝔞).mem_finitePart_of_forall_mem_pow_exponent
    fun v _ ↦ by
      by_cases hv : v = 𝔭
      · subst hv; exact hu_u₀
      · by_cases hv0 : (narrowRayModulus 𝔞).exponent v = 0
        · simp [hv0]
        · have hv_sup : v ∈ (narrowRayModulus 𝔫).support.erase 𝔭 := Finset.mem_erase.mpr
            ⟨hv, (Modulus.mem_support_iff _ v).mpr (dvd_trans
              ((Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hv0)) h𝔞𝔫)⟩
          have hle_exp : (narrowRayModulus 𝔞).exponent v ≤ (narrowRayModulus 𝔫).exponent v :=
            Modulus.exponent_mono (narrowRayModulus_dvd_finiteConductor0 χ) v
          have hu1_v : u - 1 ∈ v.asIdeal ^ (narrowRayModulus 𝔞).exponent v :=
            ((Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv_sup)).trans
              (Ideal.pow_le_pow_right hle_exp)) hu_1
          simpa using (v.asIdeal ^ (narrowRayModulus 𝔞).exponent v).sub_mem hu1_v (hu₀_sub_pow v hv)
  have hu_primeTo_𝔫 : Ideal.span {u} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨Ideal.span_singleton_eq_bot.not.mpr hu0, fun v hv hvd ↦ ?_⟩
    have huv : u ∈ v.asIdeal := (Ideal.le_of_dvd hvd) (Ideal.subset_span (Set.mem_singleton u))
    by_cases hv𝔭 : v = 𝔭
    · subst hv𝔭
      have hu₀_v : u₀ ∈ v.asIdeal := by
        simpa using v.asIdeal.sub_mem huv ((Ideal.pow_le_self h𝔭_pos.ne') hu_u₀)
      have hcop0 := (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hu₀mem)).2
        v ((Modulus.mem_support_iff _ v).mpr h𝔭)
      exact hcop0 (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_v)))
    · have hm₂_le : m₂ ≤ v.asIdeal :=
        (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hv𝔭, hv⟩))).trans
          (Ideal.pow_le_self (Modulus.exponent_pos_of_mem_support hv).ne')
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr
        (by simpa using v.asIdeal.sub_mem huv (hm₂_le hu_1)))
  have hu_primeTo_𝔞 : Ideal.span {u} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔞) := by
    simpa only [coe_integralIdealsPrimeToInclusion] using
      (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_finiteConductor0 χ)
        ⟨Ideal.span {u}, hu_primeTo_𝔫⟩).2
  have hchar_eq : charOnIdeal χ (Ideal.span {u}) = charOnIdeal (rayCharPrimFin χ) (Ideal.span {u}) := by
    conv_lhs => rw [charOnIdeal, dite_eq_left hu_primeTo_𝔫, ← rayCharPrimFin_comp_classMap χ]
    conv_rhs => rw [charOnIdeal, dite_eq_left hu_primeTo_𝔞]
    simp only [MonoidHom.comp_apply, classMap_idealClass]
    exact congrArg (fun y ↦ ((rayCharPrimFin χ) (idealClass (narrowRayModulus 𝔞) y) : ℂ))
      (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion]))
  have hchar_u_u₀ : charOnIdeal (rayCharPrimFin χ) (Ideal.span {u}) =
      charOnIdeal (rayCharPrimFin χ) (Ideal.span {u₀}) := by
    obtain ⟨x, hx, hcls⟩ := exists_idealClass_eq_principalRayClass (𝔪 := narrowRayModulus 𝔞)
      (J := ⟨Ideal.span {u}, hu_primeTo_𝔞⟩) rfl
    obtain ⟨x₀, hx₀, hcls₀⟩ := exists_idealClass_eq_principalRayClass (𝔪 := narrowRayModulus 𝔞)
      (J := ⟨Ideal.span {u₀}, hu₀mem⟩) rfl
    have hres : residueSignHom (narrowRayModulus 𝔞) x = residueSignHom (narrowRayModulus 𝔞) x₀ := by
      refine Prod.ext ?_ ?_
      · rw [residueSignHom_fst, residueSignHom_fst]
        apply Units.ext
        rw [coe_residueHom, coe_residueHom,
          residue_eq x (a := u) (b := 1) (by simp) (by simpa using hx.symm),
          residue_eq x₀ (a := u₀) (b := 1) (by simp) (by simpa using hx₀.symm)]
        exact Ideal.Quotient.eq.mpr hu_sub_𝔞
      · funext w
        rw [residueSignHom_snd, residueSignHom_snd, modulusSignHom_apply, modulusSignHom_apply,
          (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff (x : Fˣ) w).mpr
            (hx ▸ NumberField.isTotallyPositive_iff.mp hupos w.1.1 w.1.2),
          (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff (x₀ : Fˣ) w).mpr
            (hx₀ ▸ NumberField.isTotallyPositive_iff.mp hu₀pos w.1.1 w.1.2)]
    rw [charOnIdeal, dite_eq_left hu_primeTo_𝔞, charOnIdeal, dite_eq_left hu₀mem, hcls, hcls₀,
      ← residueSignRayClass_residueSignHom, ← residueSignRayClass_residueSignHom, hres]
  exact ⟨u, hu0, hupos, hu_mem_b, hu_primeTo_𝔫, by rw [hchar_eq, hchar_u_u₀]; exact hu₀ne⟩

private lemma evalSignedChar_int_eq_charOnIdeal [NumberField.IsTotallyReal F]
    {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {u : 𝓞 F}
    (hu0 : u ≠ 0) (hupos : NumberField.IsTotallyPositive (u : F)) :
    evalSignedChar χ (u : F) 1 = charOnIdeal χ (Ideal.span {u}) := by
  classical
  have huF0 : (u : F) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hu0
  have hpos : ∀ w : {w : InfinitePlace F // w.IsReal}, 0 < realEmb w.1 (u : F) := fun w ↦
    NumberField.isTotallyPositive_iff.mp hupos w.1 w.2
  have hpr : (toPrincipalIdeal (𝓞 F) F (Units.mk0 (u : F) huF0) * 1 :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
      FractionalIdeal.mk0 F ⟨Ideal.span {u}, mem_nonZeroDivisors_of_ne_zero
        (Ideal.span_singleton_eq_bot.not.mpr hu0)⟩ := Units.ext <| by
    rw [Units.val_mul, Units.val_one, mul_one, coe_toPrincipalIdeal, Units.val_mk0,
      FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_span_singleton]
  have hm_iff : (FractionalIdeal.mk0 F ⟨Ideal.span {u}, mem_nonZeroDivisors_of_ne_zero
      (Ideal.span_singleton_eq_bot.not.mpr hu0)⟩ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈
        idealsPrimeTo (narrowRayModulus 𝔫) ↔
      Ideal.span {u} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, Modulus.mem_integralIdealsPrimeTo,
      Modulus.isCoprimeTo_iff]
    simp only [FractionalIdeal.coe_mk0, Ideal.span_singleton_eq_bot.not.mpr hu0, ne_eq,
      not_false_eq_true, true_and, Modulus.mem_support_iff]
    refine forall₂_congr fun v _ ↦ ?_
    rw [FractionalIdeal.count_coeIdeal_eq_zero_iff (Ideal.span_singleton_eq_bot.not.mpr hu0)]
  rw [evalSignedChar, dite_eq_right huF0, hpr]
  simp only [hpos, ↓reduceIte, Finset.prod_const_one, one_mul]
  by_cases hmem : Ideal.span {u} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
  · rw [charOnFracIdeal, dite_eq_left (hm_iff.mpr hmem), charOnIdeal, dite_eq_left hmem,
      idealClass_apply]
    refine congrArg (fun x ↦ (χ (rayClassMk (narrowRayModulus 𝔫) x) : ℂ)) (Subtype.ext (Units.ext ?_))
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (narrowRayModulus 𝔫).support
      ⟨Ideal.span {u}, hmem⟩]; rfl
  · rw [charOnFracIdeal, dite_eq_right (mt hm_iff.mp hmem), charOnIdeal, dite_eq_right hmem]

/-- Vanishing of `evalSignedChar χ` summed over a coset `a₀ + (I 𝔟) / (I 𝔫)` when
`finiteConductor0 χ ∤ 𝔟`. -/
theorem finsum_evalSignedChar_coset_eq_zero [NumberField.IsTotallyReal F]
    {𝔫 𝔟 : (Ideal (𝓞 F))⁰} (h𝔟 : 𝔟.1 ∣ 𝔫.1) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hndvd : ¬ (finiteConductor0 χ).1 ∣ 𝔟.1)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {a₀ : F} (ha₀ : a₀ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    (∑ᶠ q : fracQuot (I * FractionalIdeal.mk0 F 𝔟) (I * FractionalIdeal.mk0 F 𝔫),
      evalSignedChar χ (a₀ + fracQuotRep q) I⁻¹) = 0 := by
  obtain ⟨u, hu0, hupos, hu_sub, hu_mem, hcne⟩ := exists_coset_shift_witness h𝔟 χ hndvd
  let J := I * FractionalIdeal.mk0 F 𝔟
  let K := I * FractionalIdeal.mk0 F 𝔫
  have hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := fracQuot_mul_le I 𝔟
  have hKJ : (K : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    rw [Units.val_mul, FractionalIdeal.coe_mk0] at hx ⊢
    refine (mul_le_mul_of_nonneg_left (fun y hy ↦ ?_) (FractionalIdeal.zero_le _)) hx
    rw [FractionalIdeal.mem_coeIdeal] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, Ideal.le_of_dvd h𝔟 hz, rfl⟩
  have : Finite (fracQuot J K) := finite_fracQuot hKJ
  let : Fintype (fracQuot J K) := Fintype.ofFinite _
  have hu_mem_1 : (u : F) ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨u, rfl⟩
  have husub_mem : ((u - 1 : 𝓞 F) : F) * a₀ ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Units.val_mul, mul_comm, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨u - 1, hu_sub, rfl⟩) ha₀
  have hmul_J : ∀ x ∈ (J : FractionalIdeal (𝓞 F)⁰ F), (u : F) * x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) :=
    fun x hx ↦ by simpa [Algebra.smul_def] using Submodule.smul_mem _ u hx
  let ψ : fracQuot J K → fracQuot J K := fun q ↦
    Submodule.Quotient.mk ⟨((u - 1 : 𝓞 F) : F) * a₀ + (u : F) * fracQuotRep q,
      Submodule.add_mem _ husub_mem (hmul_J _ (fracQuotRep_mem q))⟩
  have hcop : IsCoprime (Ideal.span {u}) 𝔫.1 :=
    Ideal.isCoprime_iff_sup_eq.mpr (by
      by_contra hnt
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hnt
      let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
        ⟨M, hM.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫.2
          (bot_unique (hb ▸ le_sup_right.trans hle))⟩
      exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hu_mem)).2
        v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr
          (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)))
        (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)))
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ hq ↦ by
    have hsub : ((u : F) * (fracQuotRep q₁ - fracQuotRep q₂)) ∈ (K : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := hq; rw [Submodule.Quotient.eq] at h1
      change (((u - 1 : 𝓞 F) : F) * a₀ + (u : F) * fracQuotRep q₁) -
        (((u - 1 : 𝓞 F) : F) * a₀ + (u : F) * fracQuotRep q₂) ∈ (K : FractionalIdeal (𝓞 F)⁰ F) at h1
      simpa [mul_sub] using h1
    obtain ⟨r₀, hr₀, t, ht, hrt⟩ := Ideal.isCoprime_iff_exists.mp hcop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr₀
    have hz_eq : fracQuotRep q₁ - fracQuotRep q₂ =
        (c : F) * ((u : F) * (fracQuotRep q₁ - fracQuotRep q₂)) +
        (fracQuotRep q₁ - fracQuotRep q₂) * (t : F) := by
      have h1 : (c : F) * (u : F) + (t : F) = 1 := by
        exact_mod_cast congrArg (algebraMap (𝓞 F) F) (by rw [mul_comm, ← hc, hrt])
      linear_combination -(fracQuotRep q₁ - fracQuotRep q₂) * h1
    have h1 : (c : F) * ((u : F) * (fracQuotRep q₁ - fracQuotRep q₂)) ∈ (K : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [Algebra.smul_def] using Submodule.smul_mem _ c hsub
    have h2 : (fracQuotRep q₁ - fracQuotRep q₂) * (t : F) ∈ (K : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, FractionalIdeal.coe_mk0]
      exact FractionalIdeal.mul_mem_mul
        (hJI (Submodule.sub_mem _ (fracQuotRep_mem q₁) (fracQuotRep_mem q₂)))
        ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨t, ht, rfl⟩)
    exact (fracQuotRep_eq_iff q₁ q₂).mpr (hz_eq ▸ Submodule.add_mem _ h1 h2)
  have hψ_bij : Function.Bijective ψ := Finite.injective_iff_bijective.mp hψ_inj
  have hterm : ∀ q : fracQuot J K,
      charOnIdeal χ (Ideal.span {u}) * evalSignedChar χ (a₀ + fracQuotRep q) I⁻¹ =
        evalSignedChar χ (a₀ + fracQuotRep (ψ q)) I⁻¹ := fun q ↦ by
    have hdiff : (a₀ + fracQuotRep (ψ q)) - (u : F) * (a₀ + fracQuotRep q) ∈
        (K : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := fracQuotRep_mk_sub_mem (J := K) (((u - 1 : 𝓞 F) : F) * a₀ + (u : F) * fracQuotRep q)
        (Submodule.add_mem _ husub_mem (hmul_J _ (fracQuotRep_mem q)))
      change fracQuotRep (ψ q) - (((u - 1 : 𝓞 F) : F) * a₀ + (u : F) * fracQuotRep q) ∈
        (K : FractionalIdeal (𝓞 F)⁰ F) at h1
      have heq : (a₀ + fracQuotRep (ψ q)) - (u : F) * (a₀ + fracQuotRep q) =
          fracQuotRep (ψ q) - (((u - 1 : 𝓞 F) : F) * a₀ + (u : F) * fracQuotRep q) := by
        push_cast; ring
      rwa [heq]
    have hux : (u : F) * (a₀ + fracQuotRep q) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [Algebra.smul_def] using Submodule.smul_mem _ u
        (Submodule.add_mem _ ha₀ (hJI (fracQuotRep_mem q)))
    rw [← add_sub_cancel ((u : F) * (a₀ + fracQuotRep q)) (a₀ + fracQuotRep (ψ q)),
      evalSignedChar_add_mem χ hux hdiff]
    have hmul := evalSignedChar_mul χ hu_mem_1
      (Submodule.add_mem _ ha₀ (hJI (fracQuotRep_mem q)))
    rw [one_mul, inv_one] at hmul
    rw [hmul, evalSignedChar_int_eq_charOnIdeal χ hu0 hupos]
  set S := ∑ᶠ q : fracQuot J K, evalSignedChar χ (a₀ + fracQuotRep q) I⁻¹
  have hS : charOnIdeal χ (Ideal.span {u}) * S = S := by
    simp only [S, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Fintype.sum_bijective ψ hψ_bij _ _ hterm
  have hmul0 : (1 - charOnIdeal χ (Ideal.span {u})) * S = 0 := by
    rw [sub_mul, one_mul, hS, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hcne.symm)

end Lib.HilbertModularForms
