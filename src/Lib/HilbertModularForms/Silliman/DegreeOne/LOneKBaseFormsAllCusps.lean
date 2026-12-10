module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# All-Cusp Integrality of Explicit Odd-Weight Base Forms (`g = 1`)

Proves `TauCeti.ModularForm.integralAtCusps` membership for `(s : ℂ) •
normalizedCharEisensteinSeriesMF (N := v) 1 φ hk (by rw [one_mul])` when `v = 4` or `v.Prime`,
`(s : ℂ) / v ∈ R`, and the `∞`-constant term lies in `R`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AllCuspsIntegrality

private lemma inv_gaussSum_eq {v : ℕ} [NeZero v] {φ : DirichletCharacter ℂ v}
    (hφ : φ.IsPrimitive) :
    (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ =
      φ (-1) * gaussSum φ ZMod.stdAddChar / (v : ℂ) := by
  have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
    hφ (ZMod.isPrimitive_stdAddChar v)
  have hcard : (Fintype.card (ZMod v) : ℂ) = v := by simp [ZMod.card]
  rw [hcard] at hprod
  have hg_ne0 : gaussSum φ⁻¹ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hφ.inv (ZMod.isPrimitive_stdAddChar v)
  have hsq : φ (-1) * φ (-1) = 1 := by
    rw [← map_mul, show (-1 : ZMod v) * -1 = 1 from by ring, map_one]
  apply eq_div_of_mul_eq hv0
  calc (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ * (v : ℂ)
      = (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ * ((φ (-1) * φ (-1)) * (v : ℂ)) := by
        rw [hsq, one_mul]
    _ = (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ * (φ (-1) * (φ (-1) * (v : ℂ))) := by ring
    _ = (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ *
          (φ (-1) * (gaussSum φ ZMod.stdAddChar * gaussSum φ⁻¹ ZMod.stdAddChar)) := by
        rw [← hprod]
    _ = (φ (-1) * gaussSum φ ZMod.stdAddChar) *
          ((gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ * gaussSum φ⁻¹ ZMod.stdAddChar) := by ring
    _ = φ (-1) * gaussSum φ ZMod.stdAddChar := by
        rw [inv_mul_cancel₀ hg_ne0, mul_one]

private lemma gaussSum_mem_subring {v : ℕ} [NeZero v] {R : Subring ℂ}
    (hR_zeta : ∀ ζ : ℂ, ζ ^ v = 1 → ζ ∈ R) {φ : DirichletCharacter ℂ v}
    (hR_φ : ∀ a : ZMod v, φ a ∈ R) :
    gaussSum φ ZMod.stdAddChar ∈ R := by
  rw [gaussSum]
  refine R.sum_mem fun a _ ↦ R.mul_mem (hR_φ a) (hR_zeta _ ?_)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

private lemma charWeight_neg {v : ℕ} [NeZero v] (φ : DirichletCharacter ℂ v)
    (a : Fin 2 → ZMod v) :
    charWeight v (1 : DirichletCharacter ℂ 1) φ (-a) =
      φ (-1) * charWeight v (1 : DirichletCharacter ℂ 1) φ a := by
  obtain ⟨x, rfl⟩ : ∃ x : Fin 2 → ℤ, (↑) ∘ x = a := ⟨fun i ↦ ((a i).val : ℤ), by ext i; simp⟩
  have hneg : ((↑) : ℤ → ZMod v) ∘ (-x) = -((↑) ∘ x) := by ext i; simp
  rw [← hneg, charWeight_intCast _ _ (by rw [one_mul]) (-x),
    charWeight_intCast _ _ (by rw [one_mul]) x]
  have h0 : (-x) 0 = -(x 0) := rfl
  have h1 : (-x) 1 = -(x 1) := rfl
  simp only [h0, h1, dvd_neg]
  split_ifs with h
  · simp only [show ((-x 0 / v : ℤ) : ZMod 1) = 1 from Subsingleton.elim _ _,
      show ((x 0 / v : ℤ) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul, Int.cast_neg]
    rw [show -(x 1 : ZMod v) = (-1 : ZMod v) * (x 1 : ZMod v) from by ring, map_mul,
      MulChar.inv_apply_eq_inv', inv_eq_of_mul_eq_one_right (by
        rw [← map_mul, show (-1 : ZMod v) * -1 = 1 from by ring, map_one])]
  · simp

private lemma charWeight_row0_eq_zero_of_not_dvd {v : ℕ} [NeZero v]
    (hv_case : v = 4 ∨ v.Prime) (φ : DirichletCharacter ℂ v)
    {γ : SL(2, ℤ)} (hγ_ndvd : ¬ (v : ℤ) ∣ γ 1 0) (d : ℤ) :
    charWeight v (1 : DirichletCharacter ℂ 1) φ ((![0, (d : ZMod v)] : Fin 2 → ZMod v) ᵥ*
      (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) = 0 := by
  have hvec : (![0, (d : ZMod v)] : Fin 2 → ZMod v) ᵥ*
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)) =
      ((↑) : ℤ → ZMod v) ∘ ![-d * γ 1 0, d * γ 0 0] := by
    have hmap : (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)) =
        (((γ : SL(2, ZMod v))⁻¹ : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)) := by
      simp [map_inv]
    rw [hmap, Matrix.SpecialLinearGroup.SL2_inv_expl]
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct]
  rw [hvec, charWeight_intCast _ _ (by rw [one_mul])]
  split_ifs with hdvd
  · change (v : ℤ) ∣ (-d * γ 1 0) at hdvd
    rw [show (-d * γ 1 0 : ℤ) = -(d * γ 1 0) from by ring, dvd_neg] at hdvd
    have hnu : ¬ IsUnit ((d * γ 0 0 : ℤ) : ZMod v) := by
      rcases hv_case with rfl | hv_prime
      · have h2d : (2 : ℤ) ∣ d := by
          by_contra h2nd
          have hcop2 : IsCoprime d (4 : ℤ) := by
            have hmod : d % 2 = 1 := by omega
            have hcop1 : IsCoprime d (2 : ℤ) := ⟨1, -(d / 2), by omega⟩
            simpa [show (2 : ℤ) ^ 2 = 4 from rfl] using hcop1.pow_right (n := 2)
          exact hγ_ndvd (hcop2.symm.dvd_of_dvd_mul_left hdvd)
        intro hu
        have h2d0 : (2 : ℤ) ∣ d * γ 0 0 := dvd_mul_of_dvd_left h2d _
        obtain ⟨t, ht⟩ := h2d0
        have hmul : ((2 : ℤ) : ZMod 4) * (t : ZMod 4) = ((d * γ 0 0 : ℤ) : ZMod 4) := by
          push_cast [ht]; ring
        have : ¬ IsUnit ((2 : ℤ) : ZMod 4) := by decide
        exact this (isUnit_of_mul_isUnit_left (hmul ▸ hu))
      · have : Fact v.Prime := ⟨hv_prime⟩
        have hvd : (v : ℤ) ∣ d :=
          ((Int.prime_iff_natAbs_prime.mpr (by simpa using hv_prime)).dvd_or_dvd hdvd).resolve_right
            hγ_ndvd
        have hvd0 : (v : ℤ) ∣ d * γ 0 0 := dvd_mul_of_dvd_left hvd _
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hvd0]
        exact not_isUnit_zero
    rw [show (![-d * γ 1 0, d * γ 0 0] 1 : ℤ) = d * γ 0 0 from rfl,
      MulChar.inv_apply_eq_inv', φ.map_nonunit hnu, inv_zero, mul_zero]
  · rfl

theorem normalizedCharEis_smul_mem_integralAtCusps {v k : ℕ} [NeZero v]
    (hv_case : v = 4 ∨ v.Prime) (hk : 3 ≤ k) (hk_odd : (-1 : ℂ) ^ k = -1)
    {φ : DirichletCharacter ℂ v} (hφ_odd : φ (-1) = -1) (hφ_prim : φ.IsPrimitive)
    {R : Subring ℂ} (hR_zeta : ∀ ζ : ℂ, ζ ^ v = 1 → ζ ∈ R) (hR_φ : ∀ a : ZMod v, φ a ∈ R)
    (s : ℤ) (hs_div : (s : ℂ) / (v : ℂ) ∈ R)
    (hs_const0 : (qExpansion 1 ((s : ℂ) • normalizedCharEisensteinSeriesMF (N := v) (k := k)
      (1 : DirichletCharacter ℂ 1) φ (by exact_mod_cast hk) (by rw [one_mul]))).coeff 0 ∈ R) :
    (s : ℂ) • normalizedCharEisensteinSeriesMF (N := v) (k := k) (1 : DirichletCharacter ℂ 1) φ
        (by exact_mod_cast hk) (by rw [one_mul]) ∈
      integralAtCusps R ((Gamma1 v).map (mapGL ℝ)) k := by
  have hkZ : 3 ≤ (k : ℤ) := by exact_mod_cast hk
  have huv : 1 * v ∣ v := by rw [one_mul]
  rw [mem_integralAtCusps_iff_qExpansion_coeff_mem (N := v) (Subgroup.map_mono (Gamma_le_Gamma1 v))]
  intro γ n
  let f := normalizedCharEisensteinSeriesMF (N := v) (k := k) (1 : DirichletCharacter ℂ 1) φ hkZ huv
  let C : ℂ := (-2 * π * Complex.I) ^ k / ((k - 1).factorial * v ^ k)
  let W' : (Fin 2 → ZMod v) → ℂ := fun a ↦ charWeight v (1 : DirichletCharacter ℂ 1) φ
    (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)))
  have hW'_mem (a : Fin 2 → ZMod v) : W' a ∈ R := by
    dsimp only [W']
    rw [charWeight_def]
    split_ifs
    · refine R.mul_mem ?_ ?_
      · have h1_1 : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := fun x ↦ by
          rw [Subsingleton.elim x 1, map_one]
        rw [h1_1]
        exact R.one_mem
      · have h1val : ((((a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) :
            Matrix (Fin 2) (Fin 2) (ZMod v))) 1).val : ℕ) : ZMod v) =
            (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) 1 :=
          ZMod.natCast_zmod_val _
        rw [h1val, MulChar.inv_apply_eq_inv']
        by_cases hu : IsUnit ((a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) :
            Matrix (Fin 2) (Fin 2) (ZMod v))) 1)
        · obtain ⟨u, hu_eq⟩ := hu
          rw [← hu_eq]
          have hmul : φ (u : ZMod v) * φ ((u⁻¹ : (ZMod v)ˣ) : ZMod v) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [inv_eq_of_mul_eq_one_right hmul]
          exact hR_φ _
        · rw [φ.map_nonunit hu, inv_zero]
          exact R.zero_mem
    · exact R.zero_mem
  let fRaw := charEisensteinSeriesMF (N := v) (1 : DirichletCharacter ℂ 1) φ hkZ huv
  have hf_eq : f = (2 * C * gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ • fRaw := by
    dsimp only [f, C, fRaw]
    rw [mul_div_assoc']
    exact normalizedCharEisensteinSeriesMF_def (1 : DirichletCharacter ℂ 1) φ hkZ huv
  have htr_f : translate ((s : ℂ) • f) (mapGL ℝ γ) =
      ((s : ℂ) / (2 * C * gaussSum φ⁻¹ ZMod.stdAddChar)) •
        translate fRaw (mapGL ℝ γ) := by
    have h1 := (translateₗ (k := (k : ℤ)) (mapGL ℝ γ) (by simp)).map_smul (s : ℂ) f
    have h2 := (translateₗ (k := (k : ℤ)) (mapGL ℝ γ) (by simp)).map_smul
      (2 * C * gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ fRaw
    rw [translateₗ_apply, translateₗ_apply] at h1 h2
    rw [h1, hf_eq, h2, smul_smul, div_eq_mul_inv]
  have hfRaw_γ : ⇑(translate fRaw (mapGL ℝ γ)) = weightedEisensteinSeries W' k := by
    rw [coe_translate, coe_charEisensteinSeriesMF]
    exact (ModularForm.SL_slash _ γ).symm.trans (weightedEisensteinSeries_slash_apply _ k γ)
  have hvγ := natCast_mem_strictPeriods_conjAct_of_Gamma_le
    (Subgroup.map_mono (Gamma_le_Gamma1 v)) γ
  by_cases hn : n = 0
  · subst hn
    by_cases hv_dvd : (v : ℤ) ∣ γ 1 0
    · have hγ0 : γ ∈ Gamma0 v :=
        Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) v).mpr hv_dvd)
      have hf_mem := normalizedCharEisensteinSeriesMF_mem_modFormCharSpace
        (N := v) (1 : DirichletCharacter ℂ 1) φ hkZ huv
      have hchar : (1 : DirichletCharacter ℂ 1).changeLevel ((dvd_mul_right 1 v).trans huv) *
          φ.changeLevel ((dvd_mul_left v 1).trans huv) = φ := by
        ext x; simp [DirichletCharacter.changeLevel]
      rw [hchar] at hf_mem
      have hfl : (f : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ γ =
          (φ.toUnitHom ((Gamma0Map v).toHomUnits ⟨γ, hγ0⟩) : ℂ) • (f : ℍ → ℂ) :=
        (mem_modFormCharSpace_iff_nebentypus (k : ℤ) φ.toUnitHom f).mp hf_mem ⟨γ, hγ0⟩
      have hunit : (φ.toUnitHom ((Gamma0Map v).toHomUnits ⟨γ, hγ0⟩) : ℂ) = φ (γ 1 1 : ZMod v) := by
        simp [Gamma0Map_apply]
      have hsf_sl : ((translate ((s : ℂ) • f) (mapGL ℝ γ) :
            ModularForm _ (k : ℤ)) : ℍ → ℂ) =
          φ (γ 1 1 : ZMod v) • (((s : ℂ) • f : ModularForm _ (k : ℤ)) : ℍ → ℂ) := by
        ext τ
        have hσ : UpperHalfPlane.σ (mapGL ℝ γ) (s : ℂ) = s := by simp [UpperHalfPlane.σ]
        have hsmul : ((s : ℂ) • (f : ℍ → ℂ)) ∣[(k : ℤ)] mapGL ℝ γ =
            (s : ℂ) • ((f : ℍ → ℂ) ∣[(k : ℤ)] mapGL ℝ γ) := by
          ext τ'
          simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ, mul_assoc]
        rw [coe_translate, FunLike.coe_smul, hsmul, hfl, hunit]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hq_exp : qExpansion v (translate ((s : ℂ) • f) (mapGL ℝ γ)) =
          PowerSeries.expand v (NeZero.ne v) (qExpansion 1 (translate ((s : ℂ) • f) (mapGL ℝ γ))) := by
        let g1 : ModularForm ((Gamma1 v).map (mapGL ℝ)) (k : ℤ) :=
          φ (γ 1 1 : ZMod v) • ((s : ℂ) • f)
        have hcoe : ⇑(translate ((s : ℂ) • f) (mapGL ℝ γ)) = ⇑g1 := hsf_sl
        rw [hcoe]
        have hper : Function.Periodic ((g1 : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) := by
          simpa using SlashInvariantFormClass.periodic_comp_ofComplex g1
            (one_mem_strictPeriods_Gamma1_map v)
        have hana : AnalyticAt ℂ (cuspFunction (1 : ℝ) (g1 : ℍ → ℂ)) 0 :=
          ModularFormClass.analyticAt_cuspFunction_zero g1 one_pos
            (one_mem_strictPeriods_Gamma1_map v)
        simpa only [mul_one] using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos v) hper hana
      have hq1_eq : qExpansion 1 (translate ((s : ℂ) • f) (mapGL ℝ γ)) =
          φ (γ 1 1 : ZMod v) • qExpansion 1 ((s : ℂ) • f) := by
        have hcoe : ⇑(translate ((s : ℂ) • f) (mapGL ℝ γ)) = φ (γ 1 1 : ZMod v) • ⇑((s : ℂ) • f) :=
          hsf_sl
        rw [hcoe]
        exact ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map v)
          (φ (γ 1 1 : ZMod v)) ((s : ℂ) • f)
      rw [hq_exp, PowerSeries.coeff_expand]
      simp only [dvd_zero, ↓reduceIte, Nat.zero_div, hq1_eq, PowerSeries.coeff_smul, smul_eq_mul]
      exact R.mul_mem (hR_φ _) hs_const0
    · rw [htr_f, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos v)) hvγ,
        PowerSeries.coeff_smul, smul_eq_mul,
        qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' hvγ hk hfRaw_γ 0]
      simp only [↓reduceIte]
      have hzero : ∀ d : ℤ, W' ![0, (d : ZMod v)] * ((d : ℂ) ^ k)⁻¹ = 0 := fun d ↦ by
        dsimp only [W']
        rw [charWeight_row0_eq_zero_of_not_dvd hv_case φ hv_dvd d, zero_mul]
      simp [hzero, R.zero_mem]
  · rw [htr_f, FunLike.coe_smul, ModularForm.qExpansion_smul (Nat.cast_pos.mpr (NeZero.pos v)) hvγ,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_of_coe_eq_weightedEisensteinSeries W' hvγ hk hfRaw_γ n]
    simp only [hn, ↓reduceIte]
    have hC_ne0 : C ≠ 0 := by
      have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
      have hπ0 : (-2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hfac0 : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact div_ne_zero (pow_ne_zero k hπ0) (mul_ne_zero hfac0 (pow_ne_zero k hv0))
    have hW'_neg (a : Fin 2 → ZMod v) : W' (-a) = -W' a := by
      dsimp only [W']
      have hvec : (-a) ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v)) =
          -(a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod v)) : Matrix (Fin 2) (Fin 2) (ZMod v))) := by
        rw [Matrix.neg_vecMul]
      rw [hvec, charWeight_neg, hφ_odd, neg_one_mul]
    have hfold_eq (c : ℕ) : (fun d : ZMod v ↦ W' ![(c : ZMod v), d] +
          (-1) ^ k * W' ![-(c : ZMod v), -d]) =
        fun d : ZMod v ↦ (2 : ℂ) • W' ![(c : ZMod v), d] := by
      ext d
      have hneg : ![-(c : ZMod v), -d] = -![(c : ZMod v), d] := by ext i; fin_cases i <;> rfl
      rw [hneg, hW'_neg, hk_odd]
      simp only [smul_eq_mul]
      ring
    have hdft_eq (c : ℕ) (m : ZMod v) :
        ZMod.dft (fun d : ZMod v ↦ W' ![(c : ZMod v), d] +
            (-1) ^ k * W' ![-(c : ZMod v), -d]) m =
          2 * ZMod.dft (fun d : ZMod v ↦ W' ![(c : ZMod v), d]) m := by
      rw [hfold_eq c]
      change ZMod.dft ((2 : ℂ) • fun d : ZMod v ↦ W' ![(c : ZMod v), d]) m = _
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hg_inv := inv_gaussSum_eq hφ_prim
    have hs_inv : (s : ℂ) / (2 * C * gaussSum φ⁻¹ ZMod.stdAddChar) * (C * 2) =
        ((s : ℂ) / (v : ℂ)) * (φ (-1) * gaussSum φ ZMod.stdAddChar) := by
      calc (s : ℂ) / (2 * C * gaussSum φ⁻¹ ZMod.stdAddChar) * (C * 2)
          = (s : ℂ) * (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ * ((2 * C) / (2 * C)) := by ring
        _ = (s : ℂ) * (gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹ * 1 := by
              rw [div_self (mul_ne_zero (by norm_num) hC_ne0)]
        _ = (s : ℂ) / (v : ℂ) * (φ (-1) * gaussSum φ ZMod.stdAddChar) := by
              rw [mul_one, hg_inv]; ring
    have hcalc : (s : ℂ) / (2 * C * gaussSum φ⁻¹ ZMod.stdAddChar) *
          (C * ∑ x ∈ n.divisorsAntidiagonal,
            ZMod.dft (fun d ↦ W' ![(x.1 : ZMod v), d] +
              (-1) ^ k * W' ![-(x.1 : ZMod v), -d]) (-(x.2 : ZMod v)) *
            (x.2 : ℂ) ^ (k - 1)) =
        (((s : ℂ) / (v : ℂ)) * (φ (-1) * gaussSum φ ZMod.stdAddChar)) *
          ∑ x ∈ n.divisorsAntidiagonal,
            ZMod.dft (fun d ↦ W' ![(x.1 : ZMod v), d]) (-(x.2 : ZMod v)) *
              (x.2 : ℂ) ^ (k - 1) := by
      rw [← hs_inv]
      simp_rw [hdft_eq, mul_assoc, ← Finset.mul_sum]
    dsimp only [C] at hcalc ⊢
    rw [hcalc]
    refine R.mul_mem (R.mul_mem hs_div (R.mul_mem (hR_φ (-1))
      (gaussSum_mem_subring hR_zeta hR_φ))) ?_
    refine R.sum_mem fun x _ ↦ R.mul_mem
      (ZMod.dft_apply_mem hR_zeta (fun d ↦ hW'_mem _) _)
      (R.pow_mem (natCast_mem R _) _)

theorem intQExp_SL2Z_mem_integralAtCusps {N : ℕ} [NeZero N] {k : ℤ} {R : Subring ℂ}
    (U : ModularForm 𝒮ℒ k)
    (hU : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 U).coeff n = z) :
    ModularForm.restrict ((Subgroup.map_mono le_top).trans_eq (Subgroup.map_top (mapGL ℝ))) U ∈
      integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k := by
  rw [restrict_mem_integralAtCusps_iff, mem_integralAtCusps_SL2Z_iff]
  intro n
  obtain ⟨z, hz⟩ := hU n
  rw [hz]
  exact intCast_mem R z

theorem mcast_mem_integralAtCusps_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Γ.IsArithmetic] {R : Subring ℂ} {k₁ k₂ : ℤ} (hk : k₁ = k₂) (f : ModularForm Γ k₁) :
    ModularForm.mcast hk f ∈ integralAtCusps R Γ k₂ ↔ f ∈ integralAtCusps R Γ k₁ := by
  subst hk; rfl

theorem eq_SL2Z_mem_integralAtCusps {N : ℕ} [NeZero N] {k : ℤ} {R : Subring ℂ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (U : ModularForm 𝒮ℒ k)
    (hfU : (f : ℍ → ℂ) = (U : ℍ → ℂ))
    (hU : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 U).coeff n = z) :
    f ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k := by
  have hsub : (Gamma1 N).map (mapGL ℝ) ≤ 𝒮ℒ :=
    (Subgroup.map_mono le_top).trans_eq (Subgroup.map_top (mapGL ℝ))
  have hfeq : f = ModularForm.restrict hsub U := by
    ext τ; exact congrFun hfU τ
  rw [hfeq]
  exact intQExp_SL2Z_mem_integralAtCusps U hU

end AllCuspsIntegrality

end Lib.HilbertModularForms.Silliman.DegreeOne
