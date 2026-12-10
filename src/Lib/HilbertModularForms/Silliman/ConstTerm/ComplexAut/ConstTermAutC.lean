module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ConstTermAutCHelpers
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicSqfCuspInv
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CoprimeOddShiftChar
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CuspK1Conj
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.DiamondAutC
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GalTensorAction
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatGal
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormChar
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Unconditional `Aut(ℂ)` Transport for Odd-Weight Constant Terms

Establishes `constTermMap_autC` and `exists_autC_constTerm_geTwo` for `g = [F : ℚ] ≥ 2`,
odd weight `k ≥ 3`, and every level `𝔫` whose prime-to-`p` part is squarefree (`hsqf`):
- `constTermMap_autC`: if `f ∈ ModularFormsChar k 𝔫 (ψ₀ ∘ classMap)`, `f_τ ∈ ModularForms k (K1 𝔫)`,
  and `qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f)`, then for every `g : GL₂(𝔸ᶠ)`,
  `τ (constTermMap P p k 𝔫 f g) = constTermMap P p k 𝔫 f_τ g`.
- `exists_autC_constTerm_geTwo`: unconditional existence of `f_τ` in the `τ`-twisted eigenform space
  matching both `qExp` and `constTermMap` under `τ`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section ConstTermAutC

variable {F : Type} [Field F] [NumberField F]

private lemma invCol_mul_diagGL_one_of_eq_one {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} {v : HeightOneSpectrum (𝓞 F)} (hu : (u : 𝔸ᶠ[𝓞 F, F]) v = 1) (i : Fin 2) :
    invCol (h * diagGL (F := F) 1 u) i v = invCol h i v := by
  have hinv : (diagGL (F := F) 1 u)⁻¹ = diagGL (F := F) 1 u⁻¹ :=
    inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hui : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    have hmul : (u : 𝔸ᶠ[𝓞 F, F]) v * ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
      rw [← FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
    rw [hu, one_mul] at hmul; exact hmul
  have hm : (↑(h * diagGL (F := F) 1 u)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑(diagGL (F := F) 1 u⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (↑h⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by rw [mul_inv_rev, hinv]; rfl
  change (((↑(h * diagGL (F := F) 1 u)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
  rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [diagGL, hui, invCol]

private lemma mem_CuspPUnram_mul_diagGL_one_of_pTrivial (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hh : mkAdelicCusp 𝔫 h ∈ CuspPUnram p 𝔫)
    {u : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hu_p : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → (u : 𝔸ᶠ[𝓞 F, F]) v = 1) :
    mkAdelicCusp 𝔫 (h * diagGL (F := F) 1 u) ∈ CuspPUnram p 𝔫 := by
  intro v; classical
  by_cases hvp : (p : 𝓞 F) ∈ v.asIdeal
  · simpa only [invCol_mul_diagGL_one_of_eq_one (hu_p v hvp)] using hh v
  · have hexp0 : (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = 0 := by
      rw [pPartIdeal, narrowRayModulus_exponent_prod_pow]
      split_ifs with hm
      · exact absurd (Finset.mem_filter.mp hm).2 hvp
      · rfl
    simp [hexp0]

private lemma diffNorm_mul_adelicConstWeight_add (k₁ k₂ : ℤ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    diffNormFactor F (k₁ + k₂) * (adelicConstWeight (k₁ + k₂) g : ℂ) =
      (diffNormFactor F k₁ * (adelicConstWeight k₁ g : ℂ)) *
        (diffNormFactor F k₂ * (adelicConstWeight k₂ g : ℂ)) := by
  have hD : (0 : ℝ) < FractionalIdeal.absNorm
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)))
  have hdiff : diffNormFactor F (k₁ + k₂) = diffNormFactor F k₁ * diffNormFactor F k₂ := by
    simp only [diffNormFactor, ← Complex.ofReal_mul]; congr 1; rw [← Real.rpow_add hD]; congr 1; push_cast; ring
  have hwt : adelicConstWeight (k₁ + k₂) g = adelicConstWeight k₁ g * adelicConstWeight k₂ g := by
    unfold adelicConstWeight
    rw [zpow_add₀ (absNorm_toFractionalIdeal_pos _).ne',
      show -((k₁ + k₂ : ℤ) : ℝ) / 2 = -(k₁ : ℝ) / 2 + -(k₂ : ℝ) / 2 by push_cast; ring,
      Real.rpow_add (absNorm_toFractionalIdeal_pos _)]; ring
  rw [hdiff, hwt, Complex.ofReal_mul]; ring

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- **WP-A3 (`g ≥ 2`, odd `k ≥ 3`, `hsqf`)**: `constTermMap P p k 𝔫` commutes with every
`τ : ℂ ≃+* ℂ` on `ModularFormsChar k 𝔫 (ψ₀ ∘ classMap)`. -/
theorem constTermMap_autC (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (p : ℕ) {k : ℤ} (hk3 : 3 ≤ k) (hko : Odd k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (p : 𝓞 F) ∈ v.asIdeal →
      (narrowRayModulus 𝔫).exponent v ≤ 1)
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ) {f f_τ : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))))
    (hf_τ : f_τ ∈ ModularForms k (K1 𝔫))
    (τ : ℂ ≃+* ℂ) (hq : qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    τ (constTermMap P p k 𝔫 f g) = constTermMap P p k 𝔫 f_τ g := by
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hf_τ_char : f_τ ∈ ModularFormsChar k 𝔫
        (((Units.map τ.toMonoidHom).comp ψ₀).comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :=
      modularFormsChar_autC_of_qExp hF P (by omega) 𝔫 _ hf hf_τ τ hq
    obtain ⟨c, hcop_c⟩ := exists_oddQuadShiftChar_coprime 𝔫
    obtain ⟨𝒜, h𝒜⟩ := exists_good_cuspRep_of_unram P p 𝔫 c hcop_c hg
    let 𝔫' := 𝔫 * c.𝔠
    let d_glob := k.toNat + 4
    let W : ℤ := ((d_glob * W_tot P 𝔫' : ℕ) : ℤ)
    let w_sh : ℤ := W - k
    have hd_pos : 0 < d_glob := Nat.succ_pos _
    have hw_eq : k + w_sh = W := add_sub_cancel k W
    have hw3 : 3 ≤ w_sh := by
      have h1 : k.toNat + 4 ≤ (k.toNat + 4) * W_tot P 𝔫' :=
        Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) (two_le_W_tot P 𝔫'))
      have hkN : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      dsimp only [w_sh, W, d_glob]; omega
    have hwo : Odd w_sh :=
      ((Int.even_natCast _).mpr ((even_W_tot P 𝔫').mul_left d_glob)).sub_odd hko
    have hWev : Even W := (Int.even_natCast _).mpr ((even_W_tot P 𝔫').mul_left d_glob)
    obtain ⟨H_sh, hHc, -, hH_map, hH_pm⟩ := exists_eisensteinShiftOdd_char P hw3 hwo c
    have hH_n' : H_sh ∈ ModularForms w_sh (K1 𝔫') :=
      ModularForms_antitone w_sh (K1_antitone_of_dvd (dvd_mul_left c.𝔠.1 𝔫.1)) hHc.1
    have hf_n' : f ∈ ModularForms k (K1 𝔫') :=
      ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right 𝔫.1 c.𝔠.1)) hf.1
    have hfτ_n' : f_τ ∈ ModularForms k (K1 𝔫') :=
      ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right 𝔫.1 c.𝔠.1)) hf_τ
    let F₀ := mulFn f H_sh
    let F₀_τ := mulFn f_τ H_sh
    have hF₀ : F₀ ∈ ModularForms W (K1 𝔫') := hw_eq ▸ mulFn_mem_ModularForms hf_n' hH_n'
    have hF₀_τ : F₀_τ ∈ ModularForms W (K1 𝔫') := hw_eq ▸ mulFn_mem_ModularForms hfτ_n' hH_n'
    have hq_F₀ : qExp P W F₀_τ = QExpansion.map τ.toRingHom (qExp P W F₀) := by
      have h1 := qExp_mulFn P hf_n' hH_n'
      have h2 := qExp_mulFn P hfτ_n' hH_n'
      rw [hw_eq] at h1 h2; rw [h2, h1, QExpansion.map_mul, hq, hH_map τ]
    obtain ⟨N_extra, hN_pos, h_conj⟩ := exists_cusp_k1_conj P p 𝔫 hsqf c hcop_c 𝒜 h𝒜
    have h𝒜pos : 𝒜.mat ∈ GL2Plus F :=
      mem_GL2Plus_iff.mpr (by rw [h𝒜.det_one, Units.val_one]; exact NumberField.isTotallyPositive_one)
    obtain ⟨D, hmod⟩ := exists_generalA_modSpec P 𝔫' d_glob 𝒜.cl 𝒜.mat N_extra hN_pos
    obtain ⟨σ_gal, hcompat⟩ := exists_gal_compat_K_glob P 𝔫' τ
    obtain ⟨c_σ, _, hc_pos, hcopD, _, hζσ, hc_mod_all⟩ :=
      exists_cycloChar_coprime hcompat hmod.hD_pos hmod.hmD
    obtain ⟨s, r, hs, hr, hA₁, hA_σ, hu_bez, h_gal⟩ :=
      slash_generalA_gal_qExp hF P 𝔫' hd_pos 𝒜.cl hcompat hF₀ hF₀_τ hq_F₀ h𝒜pos hmod
        hc_pos hcopD hζσ hc_mod_all
    obtain ⟨u_away, k_full, hu_int, hu_p, hu_c, hk_full, hfac_σ⟩ :=
      h_conj hc_pos (Nat.Coprime.coprime_dvd_right hmod.hND hcopD) hs hr hu_bez
    let h₁ := cuspRepToGL P 𝒜
    let g_σ := diagEmb (conjDiagCσ c_σ hc_pos.ne' (E21 r * (E12 s * 𝒜.mat)))⁻¹ * componentRep P 𝒜.cl
    obtain ⟨I, U, hU, hPU1, hPU2⟩ := exists_joint_principal_lattice 𝔫' h₁ g_σ
    have hcomp1 : slash W (E21 r * (E12 s * 𝒜.mat)) (component P 𝒜.cl F₀) = fun z ↦ F₀ z h₁ :=
      slash_A1_component_eq P hF₀ 𝒜 hs hr hA₁
    have hcomp2 : slash W (conjDiagCσ c_σ hc_pos.ne' (E21 r * (E12 s * 𝒜.mat)))
        (component P 𝒜.cl F₀_τ) = fun z ↦ F₀_τ z g_σ := by
      ext z; exact (apply_eq_slash_inv_component P hF₀_τ (inv_mem hA_σ) (one_mem _) (by simp [g_σ]) z).symm
    have h_fc0 := congrArg (fun S : FormalQSeries F (dualFracUnit I) ℂ ↦
        S.coeff ⟨0, Submodule.zero_mem _, Or.inl rfl⟩)
      (h_gal I hU (hcomp1 ▸ (hPU1 hF₀).1) (hcomp2 ▸ (hPU2 hF₀_τ).1)
        (fun u hu z ↦ by
          rw [show slash (↑(d_glob * W_tot P 𝔫')) (E21 r * (E12 s * 𝒜.mat)) (component P 𝒜.cl F₀) =
            fun w ↦ F₀ w h₁ from hcomp1]
          exact (hPU1 hF₀).2 u hu z)
        (fun u hu z ↦ by
          rw [show slash (↑(d_glob * W_tot P 𝔫')) (conjDiagCσ c_σ hc_pos.ne' (E21 r * (E12 s * 𝒜.mat)))
            (component P 𝒜.cl F₀_τ) = fun w ↦ F₀_τ w g_σ from hcomp2]
          exact (hPU2 hF₀_τ).2 u hu z))
    change τ (fourierCoeff I (slash W (E21 r * (E12 s * 𝒜.mat)) (component P 𝒜.cl F₀)) 0) =
      fourierCoeff I (slash W (conjDiagCσ c_σ hc_pos.ne' (E21 r * (E12 s * 𝒜.mat)))
        (component P 𝒜.cl F₀_τ)) 0 at h_fc0
    rw [hcomp1, hcomp2] at h_fc0
    have hraw_eq : τ (rawConstTerm 𝔫' F₀ h₁) = rawConstTerm 𝔫' F₀_τ g_σ := by
      have h1 := rawConstTerm_eq_of_tendsto hF₀ (tendsto_atImInfty_fourierCoeff_zero (hF₀.1.2 h₁) (hPU1 hF₀).1 (hF₀.2 h₁))
      have h2 := rawConstTerm_eq_of_tendsto hF₀_τ
        (tendsto_atImInfty_fourierCoeff_zero (hF₀_τ.1.2 g_σ) (hPU2 hF₀_τ).1 (hF₀_τ.2 g_σ))
      rw [h1, h2]; exact h_fc0
    have hraw1 : rawConstTerm 𝔫' F₀ h₁ = rawConstTerm 𝔫 f h₁ * rawConstTerm c.𝔠 H_sh h₁ :=
      rawConstTerm_eq_of_tendsto hF₀ ((tendsto_rawConstTerm hf.1 h₁).mul (tendsto_rawConstTerm hHc.1 h₁))
    have hraw2 : rawConstTerm 𝔫' F₀_τ g_σ =
        rawConstTerm 𝔫 f_τ (h₁ * diagGL (F := F) 1 u_away) * rawConstTerm c.𝔠 H_sh h₁ := by
      rw [show g_σ = (h₁ * diagGL (F := F) 1 u_away) * k_full from hfac_σ,
        rawConstTerm_mul_K1 hF₀_τ hk_full,
        rawConstTerm_eq_of_tendsto hF₀_τ ((tendsto_rawConstTerm hf_τ _).mul (tendsto_rawConstTerm hHc.1 _)),
        rawConstTerm_mul_K1 hHc.1 hu_c]
    let Q_W := diffNormFactor F W * (adelicConstWeight W h₁ : ℂ)
    let Q_k := diffNormFactor F k * (adelicConstWeight k h₁ : ℂ)
    let Q_w := diffNormFactor F w_sh * (adelicConstWeight w_sh h₁ : ℂ)
    let c_H := normConstTerm P w_sh c.𝔠 H_sh 𝒜
    have hcH_pm : c_H = 1 ∨ c_H = -1 := by
      have hc_mem := (cInftySet_iff_dvd_cuspC P 1 c.𝔠 𝒜).mpr h𝒜.c_dvd_C
      rw [one_mul] at hc_mem; exact hH_pm 𝒜 hc_mem
    have hcH_ne : c_H ≠ 0 := by rcases hcH_pm with h1' | hm1 <;> [simp [h1']; simp [hm1]]
    have hcH_fix : τ c_H = c_H := by rcases hcH_pm with h1' | hm1 <;> [simp [h1']; simp [hm1]]
    have hcH_eq : c_H = Q_w * rawConstTerm c.𝔠 H_sh h₁ := by
      dsimp only [c_H]; rw [normConstTerm_eq_diffNorm_mul_adelicNormConstTerm P 𝒜]
      simp [Q_w, h₁, adelicNormConstTerm, mul_assoc]
    have hQW_fix : τ Q_W = Q_W := (diffNorm_mul_adelicConstWeight_even_fix hWev h₁).2 τ
    have hQW_split : Q_W = Q_k * Q_w := by
      dsimp only [Q_W, Q_k, Q_w]; rw [← hw_eq]; exact diffNorm_mul_adelicConstWeight_add k w_sh h₁
    have hQku_eq : diffNormFactor F k * (adelicConstWeight k (h₁ * diagGL (F := F) 1 u_away) : ℂ) = Q_k := by
      simp [Q_k, adelicConstWeight_mul_K1 hu_c h₁]
    have hcancel : τ (Q_k * rawConstTerm 𝔫 f h₁) =
        (diffNormFactor F k * (adelicConstWeight k (h₁ * diagGL (F := F) 1 u_away) : ℂ)) *
          rawConstTerm 𝔫 f_τ (h₁ * diagGL (F := F) 1 u_away) := by
      have hmul := congrArg (Q_W * ·) hraw_eq
      rw [← hQW_fix, ← map_mul, hQW_fix] at hmul
      rw [hraw1, hraw2, hQW_split] at hmul
      have hL : Q_k * Q_w * (rawConstTerm 𝔫 f h₁ * rawConstTerm c.𝔠 H_sh h₁) =
          (Q_k * rawConstTerm 𝔫 f h₁) * c_H := by rw [hcH_eq]; ring
      have hR : Q_k * Q_w * (rawConstTerm 𝔫 f_τ (h₁ * diagGL (F := F) 1 u_away) * rawConstTerm c.𝔠 H_sh h₁) =
          ((diffNormFactor F k * (adelicConstWeight k (h₁ * diagGL (F := F) 1 u_away) : ℂ)) *
            rawConstTerm 𝔫 f_τ (h₁ * diagGL (F := F) 1 u_away)) * c_H := by
        rw [hcH_eq, hQku_eq]; ring
      rw [hL, hR, map_mul, hcH_fix] at hmul
      exact mul_right_cancel₀ hcH_ne hmul
    have hh1_unram : mkAdelicCusp 𝔫 h₁ ∈ CuspPUnram p 𝔫 := by
      change 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫; rw [h𝒜.toCusp_𝔫]; exact hg
    have hh1u_unram : mkAdelicCusp 𝔫 (h₁ * diagGL (F := F) 1 u_away) ∈ CuspPUnram p 𝔫 :=
      mem_CuspPUnram_mul_diagGL_one_of_pTrivial p 𝔫 hh1_unram hu_p
    have hct_h1 : τ (constTermMap P p k 𝔫 f h₁) = constTermMap P p k 𝔫 f_τ h₁ := by
      have hL : constTermMap P p k 𝔫 f h₁ = Q_k * rawConstTerm 𝔫 f h₁ := by
        simp only [constTermMap, hh1_unram, ↓reduceIte, Q_k,
          normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf.1, adelicNormConstTerm]; ring
      have hR : constTermMap P p k 𝔫 f_τ h₁ =
          (diffNormFactor F k * (adelicConstWeight k (h₁ * diagGL (F := F) 1 u_away) : ℂ)) *
            rawConstTerm 𝔫 f_τ (h₁ * diagGL (F := F) 1 u_away) := by
        rw [← constTermMap_mul_diagGL_one_of_pTrivial P p _ hf_τ_char hu_int hu_p h₁]
        simp only [constTermMap, hh1u_unram, ↓reduceIte,
          normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf_τ, adelicNormConstTerm]; ring
      rw [hL, hR]; exact hcancel
    obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact h𝒜.toCusp_𝔫
    have hsign_pm : borelSign k ℂ b = 1 ∨ borelSign k ℂ b = -1 := by
      classical unfold borelSign; split_ifs <;> simp
    have hsign_fix : τ (borelSign k ℂ b) = borelSign k ℂ b := by
      rcases hsign_pm with h1' | hm1 <;> [simp [h1']; simp [hm1]]
    rw [hbu, (constTermMap_mem_C_pkSpace P p hf.1).2.1 _ _ hu,
      (constTermMap_mem_C_pkSpace P p hf_τ).2.1 _ _ hu,
      (constTermMap_mem_C_pkSpace P p hf.1).2.2 _ _ hb,
      (constTermMap_mem_C_pkSpace P p hf_τ).2.2 _ _ hb,
      map_mul, hsign_fix]; exact congrArg (borelSign k ℂ b * ·) hct_h1
  · simp only [constTermMap, hg, ↓reduceIte, map_zero]

/-- Combines **WP-A2** and **WP-A3**: for any `τ : ℂ ≃+* ℂ`, produces `f_τ` in the `τ`-twisted
`ModularFormsChar` space commuting with both `qExp` and `constTermMap` (`g ≥ 2`, odd `k ≥ 3`, `hsqf`). -/
theorem exists_autC_constTerm_geTwo (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (p : ℕ) {k : ℤ} (hk3 : 3 ≤ k) (hko : Odd k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (p : 𝓞 F) ∈ v.asIdeal →
      (narrowRayModulus 𝔫).exponent v ≤ 1)
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ) {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))))
    (τ : ℂ ≃+* ℂ) :
    ∃ f_τ ∈ ModularFormsChar k 𝔫
        (((Units.map τ.toMonoidHom).comp ψ₀).comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))),
      qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f) ∧
      ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], τ (constTermMap P p k 𝔫 f g) = constTermMap P p k 𝔫 f_τ g := by
  obtain ⟨f_τ, hf_τ, hq⟩ := exists_autC_form_geTwo hF P (by omega) 𝔫 _ hf τ
  exact ⟨f_τ, hf_τ, hq, fun g ↦ constTermMap_autC hF P p hk3 hko 𝔫 hsqf ψ₀ hf hf_τ.1 τ hq g⟩

end TotallyReal

end ConstTermAutC

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
