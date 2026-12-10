module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Tactic.Lemma

/-!
# 2-Adically Even Cusp Reduction via Elementary Matrices

Under `hsqf : PrimeToPSquarefreeProp F p 𝔫`, proves `exists_even_cusp_elem_of_pUnram`: every
`p`-unramified cusp matrix `γ` can be moved to an `IsEvenCuspMat` by left multiplication with
`E21 c_e * E12 b_e ∈ Gamma P 𝔫 c`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section EvenCuspCRT

variable {F : Type} [Field F] [NumberField F]

private lemma toFractionalIdeal_ϖ_eq_periodIdeal (P : PolarizationData F) (c : NarrowClassGroup F) :
    toFractionalIdeal (P.ϖ c) = periodIdeal P c :=
  P.toFractionalIdeal_ϖ c

lemma e12_mem_Gamma [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {b : F}
    (hb : b ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    E12 b ∈ Gamma P 𝔫 c := by
  rw [mem_Gamma_iff]
  refine ⟨E12_mem_GL2Plus b, by simp [E12_coe], by simpa [E12_coe] using hb,
    by simp [E12_coe, FractionalIdeal.zero_mem], by simp [E12_coe],
    by simp [E12_coe, FractionalIdeal.zero_mem],
    ⟨1, Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, E12_coe])⟩⟩

lemma e21_mem_Gamma [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {ce : F}
    (hc : ce ∈ ((periodIdeal P c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) :
    E21 ce ∈ Gamma P 𝔫 c := by
  rw [mem_Gamma_iff]
  refine ⟨E21_mem_GL2Plus ce, by simp [E21_coe], by simp [E21_coe, FractionalIdeal.zero_mem],
    by simpa [E21_coe] using hc, by simp [E21_coe],
    by simp [E21_coe, FractionalIdeal.zero_mem],
    ⟨1, Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, E21_coe])⟩⟩

private lemma exponent_pPartIdeal_of_mem {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {v : HeightOneSpectrum (𝓞 F)} (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = (narrowRayModulus 𝔫).exponent v := by
  classical
  rw [pPartIdeal, narrowRayModulus_exponent_prod_pow (F := F)]
  split_ifs with hmem
  · rfl
  · by_cases hsupp : v ∈ (narrowRayModulus 𝔫).support
    · exact absurd (Finset.mem_filter.mpr ⟨hsupp, hv⟩) hmem
    · exact (not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hsupp)).symm

private lemma conj_e21_e12_mat (P : PolarizationData F) (c : NarrowClassGroup F) (ce be : F) :
    let bT : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] be
    let cT : 𝔸ᶠ[𝓞 F, F] := (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ce
    (((componentRep P c)⁻¹ * diagEmb (E21 ce * E12 be) * componentRep P c :
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![1, bT; cT, cT * bT + 1] := by
  intro bT cT
  apply Matrix.ext; intro i j
  rw [Units.val_mul, Units.val_mul, componentRep_inv_eq P c, map_mul, Units.val_mul]
  have h21 (r s : Fin 2) : (diagEmb (E21 ce) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((E21 ce : Matrix (Fin 2) (Fin 2) F) r s) := rfl
  have h12 (r s : Fin 2) : (diagEmb (E12 be) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((E12 be : Matrix (Fin 2) (Fin 2) F) r s) := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, h21, h12,
      E21_coe, E12_coe, bT, cT, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, map_one, Units.val_one, TauCeti.diagGL_apply,
      ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  · exact mul_comm _ _
  · congr 1
    calc algebraMap F 𝔸ᶠ[𝓞 F, F] ce * algebraMap F 𝔸ᶠ[𝓞 F, F] be
        = ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) *
            (algebraMap F 𝔸ᶠ[𝓞 F, F] ce * algebraMap F 𝔸ᶠ[𝓞 F, F] be) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      _ = (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ce *
            ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] be) := by ring

/-- **Even-cusp CRT reduction under `hsqf`:** for any `p`-unramified cusp matrix `γ`, there exists
`γ_ev = E21 c_e * E12 b_e ∈ Gamma P 𝔫 c` such that `IsEvenCuspMat P c (γ_ev * γ)`. -/
theorem exists_even_cusp_elem_of_pUnram [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {γ : GL (Fin 2) F}
    (hγ : IsPUnramCuspMat P p 𝔫 c γ) :
    ∃ γ_ev ∈ Gamma P 𝔫 c, IsEvenCuspMat P c (γ_ev * γ) := by
  classical
  obtain ⟨hγ_pos, M, x₁, x₂, hfac, hMint, hMdet, h10int, h10c⟩ := hγ
  have hϖ := toFractionalIdeal_ϖ_eq_periodIdeal P c
  let m₀₀ : 𝔸ᶠ[𝓞 F, F] := (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0
  let m₁₀ : 𝔸ᶠ[𝓞 F, F] := (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0
  have hv_m₀₀ (v : HeightOneSpectrum (𝓞 F)) : Valued.v (m₀₀ v) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (hMint 0 0) v)
  have hv_m₁₀ (v : HeightOneSpectrum (𝓞 F)) : Valued.v (m₁₀ v) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (hMint 1 0) v)
  let bFun : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun v ↦
    if (2 : 𝓞 F) ∈ v.asIdeal ∧ Valued.v (m₁₀ v) = 1 then -(m₀₀ v) / (m₁₀ v) else 0
  have hbFun_int (v : HeightOneSpectrum (𝓞 F)) : bFun v ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers]; dsimp only [bFun]
    split_ifs with hv
    · rw [map_div₀, Valuation.map_neg, hv.2, div_one]; exact hv_m₀₀ v
    · rw [map_zero]; exact zero_le
  let b₀ : 𝔸ᶠ[𝓞 F, F] := RestrictedProduct.mk bFun (Filter.Eventually.of_forall hbFun_int)
  have hy_mem : ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * b₀) ∈ finiteAdelicIdeal (periodIdeal P c) := by
    rw [mem_finiteAdelicIdeal_iff (P.ϖ c) hϖ, ← mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
    exact mem_integralAdeles.mpr hbFun_int
  obtain ⟨b_e, hb_e, hb_sub⟩ := exists_mem_sub_mem_two_mul_finiteAdelicIdeal (periodIdeal P c) hy_mem
  let bT : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] b_e
  have hbT_int : bT ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff (P.ϖ c) hϖ).mp
      ((algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P c) b_e).mpr hb_e)
  let u₂ : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero)
  have hbT_sub (v : HeightOneSpectrum (𝓞 F)) :
      Valued.v ((bT - b₀) v) ≤ v.valuation F (2 : F) := by
    have htf : toFractionalIdeal (u₂ * P.ϖ c) =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) * periodIdeal P c := by
      rw [map_mul, toFractionalIdeal_unitEmbedding, hϖ]
    have hle := valued_le_of_mem_finiteAdelicIdeal htf hb_sub v
    have heq : bT - b₀ = (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        (algebraMap F 𝔸ᶠ[𝓞 F, F] b_e - (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * b₀) := by
      dsimp only [bT]; rw [mul_sub, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    rw [heq, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply]
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_two_eq] at hle
    have hϖ0 : Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero (P.ϖ c) v)
    exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq
      (by rw [mul_left_comm, inv_mul_cancel₀ hϖ0, mul_one])
  let m'₀₀ : 𝔸ᶠ[𝓞 F, F] := m₀₀ + bT * m₁₀
  have hm'₀₀_unit {v : HeightOneSpectrum (𝓞 F)} (h10 : Valued.v (m₁₀ v) < 1) :
      Valued.v (m'₀₀ v) = 1 := by
    have h00_one := (valued_col0_unit_of_lt_one hMint hMdet v).1 h10
    have hbt : Valued.v (bT v) ≤ 1 :=
      (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp hbT_int v)
    have hbm : Valued.v ((bT * m₁₀) v) < 1 := by
      rw [FiniteAdeleRing.mul_apply, map_mul]
      exact (mul_le_mul_of_nonneg_right hbt zero_le).trans_lt (by rwa [one_mul])
    change Valued.v ((m₀₀ + bT * m₁₀) v) = 1
    rw [FiniteAdeleRing.add_apply]
    exact valued_eq_one_of_add_lt_one h00_one hbm
  obtain ⟨tP, htP⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (pPartIdeal p 𝔫))
  have hP0 : (pPartIdeal p 𝔫).1 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2
  have hm₁₀_P : m₁₀ ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F (pPartIdeal p 𝔫)) :=
    (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hP0 ⟨m₁₀, h10int⟩).mpr h10c
  obtain ⟨t𝔫, ht𝔫⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  have hm₁₀_le_𝔫 {v : HeightOneSpectrum (𝓞 F)} (h10 : Valued.v (m₁₀ v) < 1) :
      Valued.v (m₁₀ v) ≤ Valued.v ((t𝔫 : 𝔸ᶠ[𝓞 F, F]) v) := by
    rw [valued_idele_of_mk0 𝔫 ht𝔫 v]
    by_cases hvp : (p : 𝓞 F) ∈ v.asIdeal
    · have hle := valued_le_of_mem_finiteAdelicIdeal htP hm₁₀_P v
      rwa [valued_idele_of_mk0 (pPartIdeal p 𝔫) htP v, exponent_pPartIdeal_of_mem hvp] at hle
    · have hexp_le : (narrowRayModulus 𝔫).exponent v ≤ 1 := hsqf v hvp
      by_cases h0 : Valued.v (m₁₀ v) = 0
      · rw [h0]; exact zero_le
      · rw [← WithZero.exp_log h0]
        have hlt : WithZero.log (Valued.v (m₁₀ v)) < 0 :=
          WithZero.exp_lt_one_iff.mp (by rwa [WithZero.exp_log h0])
        exact WithZero.exp_le_exp.mpr (by omega)
  let cFun : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun v ↦
    if (2 : 𝓞 F) ∈ v.asIdeal ∧ Valued.v (m₁₀ v) < 1 then -(m₁₀ v) / (m'₀₀ v) else 0
  have hcFun_le_𝔫 (v : HeightOneSpectrum (𝓞 F)) :
      Valued.v (cFun v) ≤ Valued.v ((t𝔫 : 𝔸ᶠ[𝓞 F, F]) v) := by
    dsimp only [cFun]
    split_ifs with hv
    · rw [map_div₀, Valuation.map_neg, hm'₀₀_unit hv.2, div_one]; exact hm₁₀_le_𝔫 hv.2
    · rw [map_zero]; exact zero_le
  have hcFun_int (v : HeightOneSpectrum (𝓞 F)) : cFun v ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers]
    refine (hcFun_le_𝔫 v).trans ?_
    rw [valued_idele_of_mk0 𝔫 ht𝔫 v, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by omega)
  let c₀_ad : 𝔸ᶠ[𝓞 F, F] := RestrictedProduct.mk cFun (Filter.Eventually.of_forall hcFun_int)
  let J' : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (periodIdeal P c)⁻¹ * FractionalIdeal.mk0 F 𝔫
  have htJ' : toFractionalIdeal ((P.ϖ c)⁻¹ * t𝔫) = J' := by rw [map_mul, map_inv, hϖ, ht𝔫]
  have hz_mem : ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * c₀_ad) ∈ finiteAdelicIdeal J' := by
    refine mem_finiteAdelicIdeal_of_forall_valued_le htJ' fun v ↦ ?_
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (hcFun_le_𝔫 v) zero_le
  obtain ⟨c_e, hc_e, hc_sub⟩ := exists_mem_sub_mem_two_mul_finiteAdelicIdeal J' hz_mem
  have hc_e' : c_e ∈ ((periodIdeal P c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by simpa [J'] using hc_e
  let cT : 𝔸ᶠ[𝓞 F, F] := (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] c_e
  have ht𝔫_int : (t𝔫 : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    rw [← toFractionalIdeal_le_one_iff, ht𝔫]; exact FractionalIdeal.coeIdeal_le_one
  have hcT_int : cT ∈ integralAdeles (𝓞 F) F := by
    refine mem_integralAdeles.mpr fun v ↦ ?_
    rw [mem_adicCompletionIntegers]
    have hle := valued_le_of_mem_finiteAdelicIdeal htJ'
      ((algebraMap_mem_finiteAdelicIdeal_iff J' c_e).mpr hc_e) v
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply] at hle
    have hϖ0 : Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero (P.ϖ c) v)
    have ht_le : Valued.v ((t𝔫 : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 :=
      (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp ht𝔫_int v)
    change Valued.v (((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] c_e) v) ≤ 1
    rw [FiniteAdeleRing.mul_apply, map_mul]
    exact ((mul_le_mul_of_nonneg_left hle zero_le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul])).trans ht_le
  have hcT_sub (v : HeightOneSpectrum (𝓞 F)) :
      Valued.v ((cT - c₀_ad) v) ≤ v.valuation F (2 : F) := by
    have htf : toFractionalIdeal (u₂ * ((P.ϖ c)⁻¹ * t𝔫)) =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) * J' := by
      rw [map_mul, toFractionalIdeal_unitEmbedding, htJ']
    have hle := valued_le_of_mem_finiteAdelicIdeal htf hc_sub v
    have heq : cT - c₀_ad = (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
        (algebraMap F 𝔸ᶠ[𝓞 F, F] c_e - (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * c₀_ad) := by
      dsimp only [cT]; rw [mul_sub, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
    rw [heq, FiniteAdeleRing.mul_apply, map_mul]
    rw [Units.val_mul, Units.val_mul, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
      map_mul, map_mul, valued_two_eq, valued_coe_units_inv_apply] at hle
    have hϖ0 : Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero (P.ϖ c) v)
    have ht_le : Valued.v ((t𝔫 : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 :=
      (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp ht𝔫_int v)
    have hcancel : Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) *
        (v.valuation F (2 : F) * ((Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ *
          Valued.v ((t𝔫 : 𝔸ᶠ[𝓞 F, F]) v))) =
        v.valuation F (2 : F) * Valued.v ((t𝔫 : 𝔸ᶠ[𝓞 F, F]) v) := by
      rw [mul_left_comm, mul_inv_cancel_left₀ hϖ0]
    exact ((mul_le_mul_of_nonneg_left hle zero_le).trans_eq hcancel).trans
      ((mul_le_mul_of_nonneg_left ht_le zero_le).trans_eq (mul_one _))
  let γ_ev : GL (Fin 2) F := E21 c_e * E12 b_e
  have hγ_ev : γ_ev ∈ Gamma P 𝔫 c :=
    mul_mem (e21_mem_Gamma P 𝔫 c hc_e') (e12_mem_Gamma P 𝔫 c hb_e)
  let u_ev : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * diagEmb γ_ev * componentRep P c
  have hu_mat : (u_ev : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![1, bT; cT, cT * bT + 1] :=
    conj_e21_e12_mat P c c_e b_e
  have hu_int (i j : Fin 2) :
      (u_ev : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hu_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · exact hbT_int
    · exact hcT_int
    · exact add_mem (mul_mem hcT_int hbT_int) (one_mem _)
  have hu_det : u_ev.det = 1 := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hu_mat, Matrix.det_fin_two]; simp; ring
  refine ⟨γ_ev, hγ_ev, mul_mem hγ_ev.1 hγ_pos, u_ev * M, x₁, x₂, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hfac]; dsimp only [u_ev]; group
  · intro i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMint 0 j)) (mul_mem (hu_int i 1) (hMint 1 j))
  · rw [map_mul, hu_det, one_mul]; exact hMdet
  · intro v hv2
    have hM00 : ((u_ev * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
        m'₀₀ := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simp [m'₀₀, m₀₀, m₁₀]
    have hM10 : ((u_ev * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
        cT * m'₀₀ + m₁₀ := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simp [m'₀₀, m₀₀, m₁₀]; ring
    rcases eq_or_lt_of_le (hv_m₁₀ v) with h1 | hlt
    · left; rw [hM00]
      have hm10_ne : m₁₀ v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← h1, h0, map_zero])
      have hb0v : b₀ v = -(m₀₀ v) / (m₁₀ v) := by
        change bFun v = _; simp only [bFun, hv2, h1, and_self, ↓reduceIte]
      have hfac0 : m'₀₀ v = (bT - b₀) v * m₁₀ v := by
        simp only [m'₀₀, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
          FiniteAdeleRing.sub_apply, hb0v]
        field_simp [hm10_ne]; ring
      rw [hfac0, map_mul, h1, mul_one]; exact hbT_sub v
    · right; rw [hM10]
      have hm00_one := hm'₀₀_unit hlt
      have hm00_ne : m'₀₀ v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hm00_one, h0, map_zero])
      have hc0v : c₀_ad v = -(m₁₀ v) / (m'₀₀ v) := by
        change cFun v = _; simp only [cFun, hv2, hlt, and_self, ↓reduceIte]
      have hfac1 : (cT * m'₀₀ + m₁₀) v = (cT - c₀_ad) v * m'₀₀ v := by
        simp only [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
          FiniteAdeleRing.sub_apply, hc0v]
        field_simp [hm00_ne]; ring
      rw [hfac1, map_mul, hm00_one, mul_one]; exact hcT_sub v

end EvenCuspCRT

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
