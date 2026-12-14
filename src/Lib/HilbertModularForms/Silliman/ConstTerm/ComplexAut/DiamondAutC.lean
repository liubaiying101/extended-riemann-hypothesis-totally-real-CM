module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AutCRightTranslate
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormChar
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicConjHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CoprimeOddShiftChar
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormEvenChar
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum

/-!
# `Aut(ℂ)` Diamond Compatibility for `g ≥ 2` (`WP-A2`, `DiamondAutC`)

1. `qExp_diamond_autC_geTwo` (`2 ≤ [F : ℚ]`, `k ≥ 2`): proves
   `qExp P k (diamond 𝔫 𝔞 f_τ) = QExpansion.map τ.toRingHom (qExp P k (diamond 𝔫 𝔞 f))`
   via `AutCRightTranslate.qExp_rightTranslate_autC_of_shift` and `ShiftFormEvenChar`/`ShiftFormChar`.
2. `exists_autC_form_geTwo` (`2 ≤ [F : ℚ]`, `k ≥ 2`): `ModularFormsChar` lift for `τ : ℂ ≃+* ℂ`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section DiamondAutC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_shiftForm_for_diamond (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    ∃ (𝔫' : (Ideal (𝓞 F))⁰) (d_glob : ℕ) (H_sh : AdelicFn F) (ε : ℂ),
      𝔫.1 ∣ 𝔫'.1 ∧ 0 < d_glob ∧ 𝔞.1 ∈ idealsPrimeTo (narrowRayModulus 𝔫') ∧
      H_sh ∈ ModularForms (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) (K1 𝔫') ∧
      (qExp P (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) H_sh).const = (fun _ ↦ 1) ∧
      (∀ τ : ℂ ≃+* ℂ,
        QExpansion.map τ.toRingHom (qExp P (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) H_sh) =
          qExp P (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) H_sh) ∧
      (∀ x : 𝔸ᶠ[𝓞 F, F]ˣ,
        toFractionalIdeal x = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) →
        (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫'.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1) →
        rightTranslate (scalarGL x) H_sh = ε • H_sh) ∧
      ε ≠ 0 ∧ (∀ τ : ℂ ≃+* ℂ, τ ε = ε) := by
  by_cases hke : Even k
  · let d_glob := k.toNat + 4
    let w_sh : ℤ := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) - k
    have hw4 : 4 ≤ w_sh := by
      have h1 : k.toNat + 4 ≤ (k.toNat + 4) * W_tot P 𝔫 :=
        Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) (two_le_W_tot P 𝔫))
      have hkN : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      dsimp only [w_sh, d_glob]; omega
    have hwe : Even w_sh :=
      ((Int.even_natCast _).mpr ((even_W_tot P 𝔫).mul_left d_glob)).sub hke
    obtain ⟨H_sh, hHc, hHconst, hHmap, -⟩ := exists_eisensteinShiftOne_char P hw4 hwe
    have hH𝔫 := ModularForms_antitone w_sh (K1_antitone_of_dvd (one_dvd 𝔫.1)) (ModularFormsChar_le _ _ _ hHc)
    refine ⟨𝔫, d_glob, H_sh, 1, dvd_rfl, Nat.succ_pos _, 𝔞.2, hH𝔫, hHconst, hHmap, ?_, one_ne_zero,
      fun _ ↦ map_one _⟩
    intro x hx hx1
    have hdia := (Submodule.mem_iInf _).1 hHc.2 ⟨𝔞.1, mem_idealsPrimeTo_one rfl 𝔞.1⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hdia
    simp only [MonoidHom.one_apply, Units.val_one] at hdia
    rw [← diamond_eq_rightTranslate_scalarGL ⟨𝔞.1, mem_idealsPrimeTo_one rfl 𝔞.1⟩ hx
        (fun v hv ↦ hx1 v (hv.trans (one_dvd 𝔫.1))) hHc.1] at hdia
    exact hdia
  · have hko : Odd k := Int.not_even_iff_odd.mp hke
    obtain ⟨D₁, hD1, hD1_mem⟩ := exists_pos_nat_clear_frac (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F)
    obtain ⟨D₂, hD2, hD2_mem⟩ :=
      exists_pos_nat_clear_frac ((𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
    let I_a : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {((D₁ * D₂ : ℕ) : 𝓞 F)}, mem_nonZeroDivisors_of_ne_zero
      (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (mul_pos hD1 hD2).ne'))⟩
    obtain ⟨c, hcop_prod⟩ := exists_oddQuadShiftChar_coprime (𝔫 * I_a)
    have hcop_I : IsCoprime c.𝔠.1 I_a.1 := (IsCoprime.mul_right_iff.mp hcop_prod).2
    have ha_c : 𝔞.1 ∈ idealsPrimeTo (narrowRayModulus c.𝔠) := by
      rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
      intro v hv
      have hvc : v.asIdeal ∣ c.𝔠.1 := (Modulus.mem_support_iff _ v).mp hv
      have hv_not_I : ¬ v.asIdeal ∣ I_a.1 := fun hvI ↦ by
        have htop : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal :=
          Ideal.isCoprime_iff_sup_eq.mp hcop_I ▸ sup_le (Ideal.le_of_dvd hvc) (Ideal.le_of_dvd hvI)
        exact v.isPrime.ne_top (top_le_iff.mp htop)
      have hnotD12 : ((D₁ * D₂ : ℕ) : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
        hv_not_I (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
      have hv1 : v.valuation F (D₁ : F) = 1 :=
        (v.valuedAdicCompletion_eq_valuation' (D₁ : F)).symm.trans <|
          nat_val_eq_one_of_not_mem hD1.ne' fun hmem ↦
            hnotD12 (by push_cast; exact v.asIdeal.mul_mem_right _ hmem)
      have hv2 : v.valuation F (D₂ : F) = 1 :=
        (v.valuedAdicCompletion_eq_valuation' (D₂ : F)).symm.trans <|
          nat_val_eq_one_of_not_mem hD2.ne' fun hmem ↦
            hnotD12 (by push_cast; exact v.asIdeal.mul_mem_left _ hmem)
      have hc_le (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {D : ℕ} (hD0 : D ≠ 0)
          (hmem : ∀ y ∈ (J : FractionalIdeal (𝓞 F)⁰ F), (D : F) * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
          (hvD : v.valuation F (D : F) = 1) :
          0 ≤ FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) := by
        have hmul_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (D : F) * (J : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
          FractionalIdeal.mul_le.mpr fun a ha b hb ↦ by
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
            rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
            exact Submodule.smul_mem _ r (hmem b hb)
        have hsp_ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (D : F) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hD0)
        have hcnt_sp : FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ (D : F)) = 0 := by
          have hvexp := valuation_eq_exp_neg_count v (Nat.cast_ne_zero.mpr hD0)
          rw [hvD, ← WithZero.exp_zero, WithZero.exp_inj] at hvexp
          simpa using hvexp.symm
        have hm := FractionalIdeal.count_mono F v (mul_ne_zero hsp_ne (Units.ne_zero J)) hmul_le
        rw [FractionalIdeal.count_one, FractionalIdeal.count_mul F v hsp_ne (Units.ne_zero J), hcnt_sp,
          zero_add] at hm
        exact hm
      have h0le : 0 ≤ FractionalIdeal.count F v (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) :=
        hc_le 𝔞.1 hD1.ne' hD1_mem hv1
      have h0lei : 0 ≤ FractionalIdeal.count F v ((𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :=
        hc_le 𝔞.1⁻¹ hD2.ne' hD2_mem hv2
      have hsum : FractionalIdeal.count F v (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) +
          FractionalIdeal.count F v ((𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
        rw [← FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
          ← Units.val_mul, mul_inv_cancel, Units.val_one, FractionalIdeal.count_one]
      omega
    let 𝔫' : (Ideal (𝓞 F))⁰ := 𝔫 * c.𝔠
    have ha_n' : 𝔞.1 ∈ idealsPrimeTo (narrowRayModulus 𝔫') :=
      TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
        rw [Modulus.mem_support_iff] at hv
        have hdvd : v.asIdeal ∣ 𝔫.1 ∨ v.asIdeal ∣ c.𝔠.1 :=
          (v.isPrime.mul_le.mp (Ideal.le_of_dvd hv)).imp Ideal.dvd_iff_le.mpr Ideal.dvd_iff_le.mpr
        rcases hdvd with hvn | hvc
        · exact (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp 𝔞.2) v ((Modulus.mem_support_iff _ v).mpr hvn)
        · exact (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp ha_c) v ((Modulus.mem_support_iff _ v).mpr hvc)
    let d_glob := k.toNat + 4
    let w_sh : ℤ := ((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k
    have hw4 : 4 ≤ w_sh := by
      have h1 : k.toNat + 4 ≤ (k.toNat + 4) * W_tot P 𝔫' :=
        Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) (two_le_W_tot P 𝔫'))
      have hkN : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      dsimp only [w_sh, d_glob]; omega
    have hwo : Odd w_sh :=
      ((Int.even_natCast _).mpr ((even_W_tot P 𝔫').mul_left d_glob)).sub_odd hko
    obtain ⟨H_sh, hHc, hHconst, hHmap, -⟩ := exists_eisensteinShiftOdd_char P (by omega) hwo c
    have hH𝔫' : H_sh ∈ ModularForms w_sh (K1 𝔫') :=
      ModularForms_antitone w_sh (K1_antitone_of_dvd (dvd_mul_left c.𝔠.1 𝔫.1))
        (ModularFormsChar_le _ _ _ hHc)
    let ε : ℂ := (c.ψ (rayClassMk (narrowRayModulus c.𝔠) ⟨𝔞.1, ha_c⟩) : ℂ)
    have hε_pm : ε = 1 ∨ ε = -1 := by
      have h2 : ε ^ 2 = 1 := by
        dsimp only [ε]; rw [← Units.val_pow_eq_pow_val, c.hsq, Units.val_one]
      exact sq_eq_one_iff.mp h2
    refine ⟨𝔫', d_glob, H_sh, ε, dvd_mul_right 𝔫.1 c.𝔠.1, Nat.succ_pos _, ha_n', hH𝔫',
      hHconst, hHmap, ?_, Units.ne_zero _,
      fun τ ↦ match hε_pm with
        | Or.inl h1 => by rw [h1, map_one]
        | Or.inr hm1 => by rw [hm1, map_neg, map_one]⟩
    intro x hx hx1
    have hdia := (Submodule.mem_iInf _).1 hHc.2 ⟨𝔞.1, ha_c⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hdia
    rw [← diamond_eq_rightTranslate_scalarGL ⟨𝔞.1, ha_c⟩ hx
        (fun v hv ↦ hx1 v (hv.trans (dvd_mul_left c.𝔠.1 𝔫.1))) hHc.1] at hdia
    exact hdia

/-- **WP-A2 (`g ≥ 2`, `k ≥ 2`)**: `qExp` of `diamond 𝔫 𝔞` commutes with every `τ : ℂ ≃+* ℂ`. -/
theorem qExp_diamond_autC_geTwo (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {f f_τ : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (hf_τ : f_τ ∈ ModularForms k (K1 𝔫))
    (τ : ℂ ≃+* ℂ) (hq : qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f)) :
    qExp P k (diamond 𝔫 𝔞 f_τ) = QExpansion.map τ.toRingHom (qExp P k (diamond 𝔫 𝔞 f)) := by
  obtain ⟨𝔫', d_glob, H_sh, ε, h𝔫_dvd, hd_pos, ha_n', hH_mem, hH_const, hH_map, hH_rt, hε_ne,
    hε_fix⟩ := exists_shiftForm_for_diamond P hk 𝔫 𝔞
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫') := ⟨𝔞.1, ha_n'⟩
  let x := primeToIdele 𝔫' 𝔞'
  have hx : toFractionalIdeal x = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := toFractionalIdeal_primeToIdele 𝔫' 𝔞'
  have hx1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫'.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
    fun v hv ↦ primeToIdele_apply_eq_one 𝔫' 𝔞' hv
  have hdia_f : diamond 𝔫 𝔞 f = rightTranslate (scalarGL x) f :=
    (diamond_eq_rightTranslate_scalarGL 𝔞 hx (fun v hv ↦ hx1 v (hv.trans h𝔫_dvd)) hf).symm
  have hdia_fτ : diamond 𝔫 𝔞 f_τ = rightTranslate (scalarGL x) f_τ :=
    (diamond_eq_rightTranslate_scalarGL 𝔞 hx (fun v hv ↦ hx1 v (hv.trans h𝔫_dvd)) hf_τ).symm
  have hdia_mem : diamond 𝔫 𝔞 f ∈ ModularForms k (K1 𝔫') :=
    ModularForms_antitone k (K1_antitone_of_dvd h𝔫_dvd)
      (by simpa [diamond] using rightTranslate_scalarGL_mem_ModularForms (primeToIdele 𝔫 𝔞) hf)
  have hdiaτ_mem : diamond 𝔫 𝔞 f_τ ∈ ModularForms k (K1 𝔫') :=
    ModularForms_antitone k (K1_antitone_of_dvd h𝔫_dvd)
      (by simpa [diamond] using rightTranslate_scalarGL_mem_ModularForms (primeToIdele 𝔫 𝔞) hf_τ)
  exact qExp_rightTranslate_autC_of_shift hF P h𝔫_dvd hd_pos 𝔞' hH_mem hH_const hH_map
    (hH_rt x hx hx1) hε_ne hε_fix hf hf_τ hdia_mem hdiaτ_mem hdia_f hdia_fτ τ hq

/-- Unconditional `Aut(ℂ)` lift inside `ModularFormsChar k 𝔫 ((Units.map τ) ∘ χ)` for `g ≥ 2`. -/
theorem exists_autC_form_geTwo (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {f : AdelicFn F} (hf : f ∈ ModularFormsChar k 𝔫 χ) (τ : ℂ ≃+* ℂ) :
    ∃ f_τ ∈ ModularFormsChar k 𝔫 ((Units.map τ.toMonoidHom).comp χ),
      qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f) := by
  obtain ⟨f_τ, hf_τ, hq⟩ := exists_autC_modularForm hF P hk 𝔫 hf.1 τ
  refine ⟨f_τ, ⟨hf_τ, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hq⟩
  have hdia := (Submodule.mem_iInf _).1 hf.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hdia ⊢
  let c : ℂ := (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ)
  have hdia_mem : diamond 𝔫 𝔞 f_τ ∈ ModularForms k (K1 𝔫) := by
    simpa [diamond] using rightTranslate_scalarGL_mem_ModularForms (primeToIdele 𝔫 𝔞) hf_τ
  have hq_dia : qExp P k (diamond 𝔫 𝔞 f_τ) = qExp P k ((τ c) • f_τ) := by
    rw [qExp_diamond_autC_geTwo hF P hk 𝔫 𝔞 hf.1 hf_τ τ hq, hdia, qExp_smul',
      qexp_map_smul, ← hq, ← qExp_smul']; rfl
  exact qExp_injOn P k 𝔫 hdia_mem ((ModularForms k (K1 𝔫)).smul_mem (τ c) hf_τ) hq_dia

end DiamondAutC

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
