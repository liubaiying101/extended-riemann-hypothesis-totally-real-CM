module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepA
import Mathlib.Tactic.Convert
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Phase-Free Galois Shift Laws for `bruhatLevelThetaQSeries` (`ThetaBridgeGalShift`)

Proves the two phase-free `σ_ℂ`-shift theorems for general-`γ ∈ GL₂⁺(F)` Bruhat `q`-series:
- `bruhatLevelThetaQSeries_gal_shift_levelLift`: for abelian coordinates (`rmLevelLift` of level
  `r^i * (r * r * n)`), `mapFormalQSeries σ_ℂ` sends `γ ↦ galShiftedMat γ` with phase `1`.
- `bruhatLevelThetaQSeries_gal_shift_muTors`: for `muLine` torsion coordinates (`![0, muTorsRep t]`),
  `mapFormalQSeries σ_ℂ` sends `(γ, t) ↦ (galShiftedMat γ, muTorsAct (crtRep a_σ) t)` with phase `1`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section ThetaBridgeGalShift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- Helper: `natCast` multiplication in `F` preserves any `(𝓞 F)`-submodule. -/
private lemma natCast_mul_mem {I : FractionalIdeal (𝓞 F)⁰ F} {x : F} (hx : x ∈ I) (q : ℕ) :
    (q : F) * x ∈ I := by
  rw [show (q : F) * x = (q : 𝓞 F) • x by rw [Algebra.smul_def, map_natCast]]
  exact Submodule.smul_mem _ (q : 𝓞 F) hx

/-- Phase-free `σ_ℂ`-equivariance of `bruhatLevelThetaQSeries` at `rmLevelLift`. -/
theorem bruhatLevelThetaQSeries_gal_shift_levelLift {σ_ℂ : ℂ ≃+* ℂ} {D c_σ d_σ q₀ : ℕ}
    (hD : 0 < D) (hEven : Even D) (hc1_le : 1 ≤ c_σ)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hcop : Nat.Coprime c_σ D) (hcd : c_σ * d_σ = 1 + q₀ * D)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r i M₀ M_W : ℕ} (hn : Odd n) (hr : Odd r) (hMW : 0 < M_W) (hMW_D : M_W ∣ (D / 2))
    (hM0W_D : M₀ * M_W ∣ D)
    (hM'_D : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) ∣ D)
    (hM'_c : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) ∣ (c_σ - 1))
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hDt : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hb_M0 : (M₀ : F) * ((n : F) * e * ((r : F) * (rmLevelU1 P e (r ^ i * (r * r * n)) ω +
      rmLevelU1 P e (r * r * n) s))) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * ((r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω +
      rmLevelU0 P e (r * r * n) s)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) *
      (2 * (n : F) * e)⁻¹ * 1 ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * ((r : F) * (rmLevelU1 P e (r ^ i * (r * r * n)) ω +
        rmLevelU1 P e (r * r * n) s))) * (M_W : F) *
        ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * ((r : F) * (rmLevelU1 P e (r ^ i * (r * r * n)) ω +
        rmLevelU1 P e (r * r * n) s))) ^ 2 / ((n : F) * e) *
        ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ
        (bruhatLevelThetaQSeries hγ hα P e he.2.1 n r M_W hn.pos.ne'
          (rmLevelU0 P e (r ^ i * (r * r * n)) ω) (rmLevelU1 P e (r ^ i * (r * r * n)) ω) s hMs) =
      bruhatLevelThetaQSeries (galShiftedMat_mem_GL2Plus hγ hα D c_σ d_σ q₀ hcd)
        (galShiftedMat_00_ne_zero hα D c_σ d_σ q₀ hcd) P e he.2.1 n r M_W hn.pos.ne'
        (rmLevelU0 P e (r ^ i * (r * r * n)) ω) (rmLevelU1 P e (r ^ i * (r * r * n)) ω) s
        (galShiftedMat_hMs hα D c_σ d_σ q₀ hcd hMs) := by
  let N := r * r * n; let N' := r ^ i * N
  let M_T := Nat.card (RMLevelIndex P e N); let M_lev := Nat.card (RMLevelIndex P e N')
  let K_T := N ^ Module.finrank ℚ F * polDegree P e
  let K' := N' ^ Module.finrank ℚ F * polDegree P e
  let u₀ := rmLevelU0 P e N' ω; let u₁ := rmLevelU1 P e N' ω
  let v₀ := rmLevelU0 P e N s; let v₁ := rmLevelU1 P e N s
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN'0 : N' ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hMlev_eq : M_lev = K' * K' := by rw [← sq]; exact card_rmLevelIndex P he hN'0
  have hKT_dvd_K' : K_T ∣ K' :=
    mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_left N (r ^ i)) _) dvd_rfl
  have hN'_dvd_K' : N' ∣ K' :=
    dvd_trans (dvd_pow_self N' (Module.finrank_pos (R := ℚ) (M := F)).ne') (dvd_mul_right _ _)
  have hK'u0 : (K' : F) * u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    sqrtCard_mul_rmLevelU0_mem_one P he hN'0 ω
  have hK'v0 : (K' : F) * v₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨q, hq⟩ := hKT_dvd_K'
    rw [hq, Nat.cast_mul, mul_comm (K_T : F), mul_assoc]
    exact natCast_mul_mem (sqrtCard_mul_rmLevelU0_mem_one P he hN0 s) q
  have hK'u1 : (K' : F) * e * u₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨q, hq⟩ := hN'_dvd_K'
    rw [hq, Nat.cast_mul, show (N' : F) * (q : F) * e * u₁ = (q : F) * ((N' : F) * e * u₁) by ring]
    exact natCast_mul_mem (mul_rmLevelU1_mem_dual P he0 hN'0 ω) q
  have hK'v1 : (K' : F) * e * v₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨q, hq⟩ := dvd_trans (dvd_mul_left N (r ^ i)) hN'_dvd_K'
    rw [hq, Nat.cast_mul, show (N : F) * (q : F) * e * v₁ = (q : F) * ((N : F) * e * v₁) by ring]
    exact natCast_mul_mem (mul_rmLevelU1_mem_dual P he0 hN0 s) q
  have hphase_mem : (M_lev : F) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) +
      (N : F) * e * u₀ * v₁)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hp1 : (K' : F) * v₀ * ((K' : F) * e * v₁) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [one_mul] using FractionalIdeal.mul_mem_mul hK'v0 hK'v1
    have hp2 : (K' : F) * u₀ * ((K' : F) * e * v₁) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [one_mul] using FractionalIdeal.mul_mem_mul hK'u0 hK'v1
    rw [show (M_lev : F) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) + (N : F) * e * u₀ * v₁)) =
        -((((M_T + 1) / 2 * N : ℕ) : F) * ((K' : F) * v₀ * ((K' : F) * e * v₁)) +
          ((N : ℕ) : F) * ((K' : F) * u₀ * ((K' : F) * e * v₁))) by
      rw [hMlev_eq]; push_cast; ring]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (natCast_mul_mem hp1 _) (natCast_mul_mem hp2 _))
  obtain ⟨qc, hqc⟩ := hM'_c
  have hc_nat : c_σ = M_lev * qc + 1 := by
    have hqc' : c_σ - 1 = M_lev * qc := hqc
    omega
  have hphase_fix : σ_ℂ (rmShiftPhase P e n r u₀ s) = rmShiftPhase P e n r u₀ s := by
    dsimp only [rmShiftPhase]
    obtain ⟨qD, hqD⟩ := hM'_D
    have hD_mem : (D : F) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) + (N : F) * e * u₀ * v₁)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hqD' : D = M_lev * qD := hqD
      rw [hqD', Nat.cast_mul, mul_comm (M_lev : F), mul_assoc]
      exact natCast_mul_mem hphase_mem qD
    rw [exp_two_pi_I_sigma hD hζσ hD_mem]
    have hdiff : ((c_σ : F) - 1) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) + (N : F) * e * u₀ * v₁)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (c_σ : F) - 1 = (qc : F) * (M_lev : F) by push_cast [hc_nat]; ring, mul_assoc]
      exact natCast_mul_mem hphase_mem qc
    conv_rhs => rw [← mul_one (Complex.exp _), ← exp_two_pi_I_trace_eq_one hdiff, ← Complex.exp_add]
    congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul, map_sub, map_one, map_natCast, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast]; ring
  let a := (r : F) * (u₀ + v₀); let b := (r : F) * (u₁ + v₁); let δ_b := (1 - (c_σ : F)) * b
  have hbσ : b = (c_σ : F) * b + δ_b := by dsimp only [δ_b]; ring
  have hδb : (n : F) * e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hsum := Submodule.add_mem _ hK'u1 hK'v1
    rw [show (n : F) * e * δ_b = -(((n * r * qc * K' : ℕ) : F) * ((K' : F) * e * u₁ + (K' : F) * e * v₁)) by
      dsimp only [δ_b, b]; rw [show 1 - (c_σ : F) = -((qc : F) * (K' : F) * (K' : F)) by
        rw [hc_nat, hMlev_eq]; push_cast; ring]; push_cast; ring]
    exact Submodule.neg_mem _ (natCast_mul_mem hsum _)
  have hphase_gal : (n : F) * e * a * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hp := FractionalIdeal.mul_mem_mul (Submodule.add_mem _ hK'u0 hK'v0) (Submodule.add_mem _ hK'u1 hK'v1)
    rw [one_mul] at hp
    rw [show (n : F) * e * a * δ_b = -(((n * r * r * qc : ℕ) : F) *
        (((K' : F) * u₀ + (K' : F) * v₀) * ((K' : F) * e * u₁ + (K' : F) * e * v₁))) by
      dsimp only [δ_b, a, b]; rw [show 1 - (c_σ : F) = -((qc : F) * (K' : F) * (K' : F)) by
        rw [hc_nat, hMlev_eq]; push_cast; ring]; push_cast; ring]
    exact Submodule.neg_mem _ (natCast_mul_mem hp _)
  have hsh := bruhatThetaQSeries_gal_shift hD hEven hζσ hcop hcd hγ hα he.2.1 hn.pos.ne' hMW
    hMW_D hM0W_D hMs hDt hbσ hb_M0 hδb ha_MW hc1 hc_cross hD_quad
  dsimp only [bruhatLevelThetaQSeries]
  rw [map_mul, mapFormalQSeries_constHom]
  change FormalQSeries.constHom (σ_ℂ (rmShiftPhase P e n r u₀ s)) *
      TateCuspData.mapFormalQSeries σ_ℂ (bruhatThetaQSeries hγ hα e he.2.1 n M_W hn.pos.ne' a b hMs) =
    FormalQSeries.constHom (rmShiftPhase P e n r u₀ s) *
      bruhatThetaQSeries (galShiftedMat_mem_GL2Plus hγ hα D c_σ d_σ q₀ hcd)
        (galShiftedMat_00_ne_zero hα D c_σ d_σ q₀ hcd) e he.2.1 n M_W hn.pos.ne' a b
        (galShiftedMat_hMs hα D c_σ d_σ q₀ hcd hMs)
  rw [hphase_fix, hsh]
  have he1 : Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((n : F) * e * a * δ_b) : ℂ)) = 1 := by
    have h1 := exp_two_pi_I_trace_eq_one (Submodule.neg_mem _ hphase_gal)
    convert h1 using 2; simp only [map_neg, Complex.ofReal_neg, Finset.sum_neg_distrib]; ring
  rw [he1, map_one, one_mul]

/-- Phase-free `σ_ℂ`-equivariance of `bruhatLevelThetaQSeries` at `muLine` torsion. -/
theorem bruhatLevelThetaQSeries_gal_shift_muTors {σ_ℂ : ℂ ≃+* ℂ} {D c_σ d_σ q₀ : ℕ}
    (hD : 0 < D) (hEven : Even D) (hc1_le : 1 ≤ c_σ)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hcop : Nat.Coprime c_σ D) (hcd : c_σ * d_σ = 1 + q₀ * D)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {e : F} (he : IsOddPolChoice (P.t c) p e) {r M₀ M_W : ℕ} (hr : Odd r)
    (hMW : 0 < M_W) (hMW_D : M_W ∣ (D / 2)) (hM0W_D : M₀ * M_W ∣ D)
    (hMT_D : Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) ∣ D)
    (hMT_c : Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) ∣ (c_σ - 1))
    (a_σ : (ZMod (pPartNorm p 𝔫))ˣ) (hc_crt : (c_σ : 𝓞 F) - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ) ∈ 𝔫.1)
    (t : MuTorsIdx P 𝔫 c) (s : RMLevelIndex (P.t c) e (r * r * 1))
    {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hDt : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hb_M0 : (M₀ : F) * (((1 : ℕ) : F) * e * ((r : F) * (muTorsRep t + rmLevelU1 (P.t c) e (r * r * 1) s))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * ((r : F) * (0 + rmLevelU0 (P.t c) e (r * r * 1) s)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) *
      (2 * ((1 : ℕ) : F) * e)⁻¹ * 1 ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - ((1 : ℕ) : F) * e * ((r : F) * (muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ)) t) +
        rmLevelU1 (P.t c) e (r * r * 1) s))) * (M_W : F) *
        ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) * (((1 : ℕ) : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - ((1 : ℕ) : F) * e * ((r : F) * (muTorsRep t + rmLevelU1 (P.t c) e (r * r * 1) s))) ^ 2 /
        (((1 : ℕ) : F) * e) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ
        (bruhatLevelThetaQSeries hγ hα (P.t c) e he.2.1 1 r M_W one_ne_zero 0 (muTorsRep t) s hMs) =
      bruhatLevelThetaQSeries (galShiftedMat_mem_GL2Plus hγ hα D c_σ d_σ q₀ hcd)
        (galShiftedMat_00_ne_zero hα D c_σ d_σ q₀ hcd) (P.t c) e he.2.1 1 r M_W one_ne_zero 0
        (muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ)) t)) s
        (galShiftedMat_hMs hα D c_σ d_σ q₀ hcd hMs) := by
  let N := r * r * 1; let M_T := Nat.card (RMLevelIndex (P.t c) e N)
  let K_T := N ^ Module.finrank ℚ F * polDegree (P.t c) e
  let v₀ := rmLevelU0 (P.t c) e N s; let v₁ := rmLevelU1 (P.t c) e N s
  let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ)) t
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') one_ne_zero
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hMT_eq : M_T = K_T * K_T := by rw [← sq]; exact card_rmLevelIndex (P.t c) he hN0
  have hN_dvd_KT : N ∣ K_T :=
    dvd_trans (dvd_pow_self N (Module.finrank_pos (R := ℚ) (M := F)).ne') (dvd_mul_right _ _)
  have hKTv0 : (K_T : F) * v₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    sqrtCard_mul_rmLevelU0_mem_one (P.t c) he hN0 s
  have hKTv1 : (K_T : F) * e * v₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨q, hq⟩ := hN_dvd_KT
    rw [hq, Nat.cast_mul, show (N : F) * (q : F) * e * v₁ = (q : F) * ((N : F) * e * v₁) by ring]
    exact natCast_mul_mem (mul_rmLevelU1_mem_dual (P.t c) he0 hN0 s) q
  have hphase_mem : (M_T : F) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) +
      (N : F) * e * 0 * v₁)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hp1 : (K_T : F) * v₀ * ((K_T : F) * e * v₁) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [one_mul] using FractionalIdeal.mul_mem_mul hKTv0 hKTv1
    rw [show (M_T : F) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) + (N : F) * e * 0 * v₁)) =
        -((((M_T + 1) / 2 * N : ℕ) : F) * ((K_T : F) * v₀ * ((K_T : F) * e * v₁))) by
      rw [hMT_eq]; push_cast; ring]
    exact Submodule.neg_mem _ (natCast_mul_mem hp1 _)
  obtain ⟨qc, hqc⟩ := hMT_c
  have hc_nat : c_σ = M_T * qc + 1 := by
    have hqc' : c_σ - 1 = M_T * qc := hqc
    omega
  have hphase_fix : σ_ℂ (rmShiftPhase (P.t c) e 1 r 0 s) = rmShiftPhase (P.t c) e 1 r 0 s := by
    dsimp only [rmShiftPhase]
    obtain ⟨qD, hqD⟩ := hMT_D
    have hD_mem : (D : F) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) + (N : F) * e * 0 * v₁)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hqD' : D = M_T * qD := hqD
      rw [hqD', Nat.cast_mul, mul_comm (M_T : F), mul_assoc]
      exact natCast_mul_mem hphase_mem qD
    rw [exp_two_pi_I_sigma hD hζσ hD_mem]
    have hdiff : ((c_σ : F) - 1) * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) + (N : F) * e * 0 * v₁)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (c_σ : F) - 1 = (qc : F) * (M_T : F) by push_cast [hc_nat]; ring, mul_assoc]
      exact natCast_mul_mem hphase_mem qc
    conv_rhs => rw [← mul_one (Complex.exp _), ← exp_two_pi_I_trace_eq_one hdiff, ← Complex.exp_add]
    congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul, map_sub, map_one, map_natCast, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast]; ring
  have hdiff_u1 : muTorsRep t' - (c_σ : F) * muTorsRep t ∈ muTorsFracIdeal P c := by
    rw [show muTorsRep t' - (c_σ : F) * muTorsRep t =
        (muTorsRep t' - (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ) : F) * muTorsRep t) -
        (((c_σ : 𝓞 F) - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ) : 𝓞 F) : F) * muTorsRep t by push_cast; ring]
    exact Submodule.sub_mem _ (muTorsRep_smul_sub_mem _ t) (muTorsRep_mem P 𝔫 c t _ hc_crt)
  let a := (r : F) * (0 + v₀); let b := (r : F) * (muTorsRep t + v₁); let b_σ := (r : F) * (muTorsRep t' + v₁)
  let δ_b := b_σ - (c_σ : F) * b
  have hbσ : b_σ = (c_σ : F) * b + δ_b := by dsimp only [δ_b]; ring
  have hδ1 : e * (muTorsRep t' - (c_σ : F) * muTorsRep t) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul he.1 hdiff_u1
    change e * (muTorsRep t' - (c_σ : F) * muTorsRep t) ∈
      (P.t c : FractionalIdeal (𝓞 F)⁰ F) * ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) at hm
    rwa [← mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at hm
  have hδ2 : (1 - (c_σ : F)) * ((r : F) * e * v₁) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (1 - (c_σ : F)) * ((r : F) * e * v₁) = -(((r * qc * K_T : ℕ) : F) * ((K_T : F) * e * v₁)) by
      rw [show 1 - (c_σ : F) = -((qc : F) * (K_T : F) * (K_T : F)) by rw [hc_nat, hMT_eq]; push_cast; ring]
      push_cast; ring]
    exact Submodule.neg_mem _ (natCast_mul_mem hKTv1 _)
  have hδb : ((1 : ℕ) : F) * e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((1 : ℕ) : F) * e * δ_b = (r : F) * (e * (muTorsRep t' - (c_σ : F) * muTorsRep t)) +
        (1 - (c_σ : F)) * ((r : F) * e * v₁) by dsimp only [δ_b, b, b_σ]; push_cast; ring]
    exact Submodule.add_mem _ (natCast_mul_mem hδ1 r) hδ2
  have hphase_gal : ((1 : ℕ) : F) * e * a * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm1 := FractionalIdeal.mul_mem_mul (mul_rmLevelU0_mem_P (P.t c) he0 hN0 s) hdiff_u1
    change (N : F) * e * v₀ * (muTorsRep t' - (c_σ : F) * muTorsRep t) ∈
      (P.t c : FractionalIdeal (𝓞 F)⁰ F) * ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) at hm1
    rw [← mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at hm1
    have hm2 : (K_T : F) * v₀ * ((K_T : F) * e * v₁) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [one_mul] using FractionalIdeal.mul_mem_mul hKTv0 hKTv1
    rw [show ((1 : ℕ) : F) * e * a * δ_b = ((N : F) * e * v₀ * (muTorsRep t' - (c_σ : F) * muTorsRep t)) -
        (((r * r * qc : ℕ) : F) * ((K_T : F) * v₀ * ((K_T : F) * e * v₁))) by
      dsimp only [δ_b, a, b, b_σ, N]
      have hcF : (c_σ : F) = (K_T : F) * (K_T : F) * (qc : F) + 1 := by rw [hc_nat, hMT_eq]; push_cast; ring
      push_cast; linear_combination -((r : F) * (r : F) * e * v₀ * v₁) * hcF]
    exact Submodule.sub_mem _ hm1 (natCast_mul_mem hm2 _)
  have hsh := bruhatThetaQSeries_gal_shift hD hEven hζσ hcop hcd hγ hα he.2.1 one_ne_zero hMW
    hMW_D hM0W_D hMs hDt hbσ hb_M0 hδb ha_MW hc1 hc_cross hD_quad
  dsimp only [bruhatLevelThetaQSeries]
  rw [map_mul, mapFormalQSeries_constHom]
  change FormalQSeries.constHom (σ_ℂ (rmShiftPhase (P.t c) e 1 r 0 s)) *
      TateCuspData.mapFormalQSeries σ_ℂ (bruhatThetaQSeries hγ hα e he.2.1 1 M_W one_ne_zero a b hMs) =
    FormalQSeries.constHom (rmShiftPhase (P.t c) e 1 r 0 s) *
      bruhatThetaQSeries (galShiftedMat_mem_GL2Plus hγ hα D c_σ d_σ q₀ hcd)
        (galShiftedMat_00_ne_zero hα D c_σ d_σ q₀ hcd) e he.2.1 1 M_W one_ne_zero a b_σ
        (galShiftedMat_hMs hα D c_σ d_σ q₀ hcd hMs)
  rw [hphase_fix, hsh]
  have he1 : Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (((1 : ℕ) : F) * e * a * δ_b) : ℂ)) = 1 := by
    have h1 := exp_two_pi_I_trace_eq_one (Submodule.neg_mem _ hphase_gal)
    convert h1 using 2; simp only [map_neg, Complex.ofReal_neg, Finset.sum_neg_distrib]; ring
  rw [he1, map_one, one_mul]

end ThetaBridgeGalShift

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
