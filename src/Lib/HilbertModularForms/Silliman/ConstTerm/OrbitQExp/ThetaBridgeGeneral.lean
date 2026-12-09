module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeriesConv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BruhatThetaQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeriesConv
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Unified `rmLevelThetaCoord` ↔ `bruhatThetaQSeries` Bridge (`ThetaBridgeGeneral`)

Unifies `RMLevelLiftQSeriesConv`, `MuTorsionQSeriesConv`, and `ThetaCoordBridge` into a single
general-`γ ∈ GL₂⁺(F)` theorem for `rmLevelThetaCoord P e n r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁])`:
- `rmShiftScaleFactor` (independent of theta index `s`, nonvanishing) and `rmShiftPhase`;
- `rmLevelThetaCoord_periodMap_eq_rmThetaAb`;
- `bruhatLevelThetaQSeries` and `isConvergentQSeries_bruhatLevelThetaQSeries`;
- `sqrtCard_mul_rmLevelU0_mem_one` and `mapFormalQSeries_constHom`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section ThetaBridgeGeneral

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `mapFormalQSeries` commutes with `FormalQSeries.constHom`. -/
lemma mapFormalQSeries_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    TateCuspData.mapFormalQSeries (M := M) φ (FormalQSeries.constHom c) =
      FormalQSeries.constHom (φ c) := by
  ext ν
  change φ (if ν = PosSupport.zero M then c else 0) = if ν = PosSupport.zero M then φ c else 0
  split_ifs <;> simp

/-- Nonvanishing scale factor (independent of theta index `s`) normalizing
`rmLevelThetaCoord P e n r τ s (rmPeriodMap τ ![u₀, u₁])` to `rmShiftPhase * rmThetaAb`. -/
def rmShiftScaleFactor (e : F) (N : ℕ) (u₀ u₁ : F) (τ : HilbertHalfSpace F) : ℂ :=
  (rmGaussFactor e N τ (rmPeriodMap τ ![u₀, u₁]))⁻¹ *
    Complex.exp (Real.pi * Complex.I * (N : ℂ) *
      ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
      ∑ w : InfinitePlace F, (realEmb w (e * u₀ * u₁) : ℂ))

theorem rmShiftScaleFactor_ne_zero (e : F) (N : ℕ) (u₀ u₁ : F) (τ : HilbertHalfSpace F) :
    rmShiftScaleFactor e N u₀ u₁ τ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)

/-- Constant root-of-unity phase in front of `rmThetaAb` for index `s`. -/
def rmShiftPhase (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (u₀ : F)
    (s : RMLevelIndex P e (r * r * n)) : ℂ :=
  let N := r * r * n
  let M_T := Nat.card (RMLevelIndex P e N)
  let v₀ := rmLevelU0 P e N s
  let v₁ := rmLevelU1 P e N s
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ w : InfinitePlace F,
      (realEmb w (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁) +
        (N : F) * e * u₀ * v₁)) : ℂ))

/-- Unified exact identity relating `rmLevelThetaCoord` at `rmPeriodMap τ ![u₀, u₁]` to `rmThetaAb`. -/
theorem rmLevelThetaCoord_periodMap_eq_rmThetaAb (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (u₀ u₁ : F) (s : RMLevelIndex P e (r * r * n)) (τ : HilbertHalfSpace F) :
    rmShiftScaleFactor e (r * r * n) u₀ u₁ τ *
        rmLevelThetaCoord P e n r τ s (rmPeriodMap τ ![u₀, u₁]) =
      rmShiftPhase P e n r u₀ s *
        rmThetaAb e n ((r : F) * (u₀ + rmLevelU0 P e (r * r * n) s))
          ((r : F) * (u₁ + rmLevelU1 P e (r * r * n) s)) τ := by
  classical
  let N := r * r * n
  let M_T := Nat.card (RMLevelIndex P e N)
  let v₀ := rmLevelU0 P e N s
  let v₁ := rmLevelU1 P e N s
  let xv : Fin 2 → F := ![u₀, u₁]
  let yv : Fin 2 → F := ![v₀, v₁]
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hMT_odd : Odd M_T := by
    rw [show M_T = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 from card_rmLevelIndex P he hN0]
    exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hMT_div2 : (M_T : ℂ) + 1 = 2 * (((M_T + 1) / 2 : ℕ) : ℂ) := by
    exact_mod_cast (show M_T + 1 = 2 * ((M_T + 1) / 2) by
      have := Nat.odd_iff.mp hMT_odd; omega)
  have hgauss_smul (u : RMComplexSpace F) : rmGaussFactor e n τ ((r : ℂ) • u) = rmGaussFactor e N τ u := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by push_cast [N]; ring
  have hgauss_cancel : (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
      (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ xv) +
        rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ yv) / 2)) *
        rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv)) =
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w v₀ : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2)) := by
    rw [rmGaussFactor_add]
    have hnz : rmGaussFactor e N τ (rmPeriodMap τ xv) ≠ 0 := Complex.exp_ne_zero _
    rw [show ∀ a b : ℂ, (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
        (a * (b * rmGaussFactor e N τ (rmPeriodMap τ xv))) = a * b from
      fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hconj : rmPeriodMap τ yv w - starRingEnd ℂ (rmPeriodMap τ yv w) =
        (realEmb w v₀ : ℂ) * (2 * Complex.I * ((τ w).im : ℂ)) := by
      have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
        rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, yv, Matrix.cons_val_zero,
        Matrix.cons_val_one, htau, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [show -(↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (rmPeriodMap τ yv w) *
            rmPeriodMap τ xv w + ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
            starRingEnd ℂ (rmPeriodMap τ yv w) * rmPeriodMap τ yv w / 2) +
          ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
            (rmPeriodMap τ yv w * rmPeriodMap τ xv w + rmPeriodMap τ yv w ^ 2 / 2) =
        ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
          ((rmPeriodMap τ yv w - starRingEnd ℂ (rmPeriodMap τ yv w)) *
            (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2)) by ring, hconj]
    push_cast; field_simp [him]
  have hrm : (rmRescaledMult P e n r τ (rmPeriodMap τ yv))⁻¹ =
      Complex.exp (-Real.pi * Complex.I * (M_T : ℂ) * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ)) := by
    simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1
    have hxy : ∑ w : InfinitePlace F, (((N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ yv) *
        rmCoordY τ w (rmPeriodMap τ yv) : ℝ) : ℂ) =
        (N : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [(rmCoord_rmPeriodMap τ yv w).1, (rmCoord_rmPeriodMap τ yv w).2]; simp [yv, map_mul]; ring
    rw [hxy]; ring
  let C_pre : ℂ :=
    Complex.exp (Real.pi * Complex.I * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w (e * u₀ * u₁) : ℂ)) *
      (rmRescaledMult P e n r τ (rmPeriodMap τ yv))⁻¹ *
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w v₀ : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2))
  have hval : rmShiftScaleFactor e N u₀ u₁ τ * rmLevelThetaCoord P e n r τ s (rmPeriodMap τ xv) =
      C_pre * rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) := by
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
    have hcl : rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • (rmPeriodMap τ xv + rmPeriodMap τ yv)) =
        rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) := by
      rw [← map_add]; simpa [hx₀] using rmClassicalTheta_add_int e n τ 0 x₀ ((r : ℂ) • rmPeriodMap τ (xv + yv))
    have hl2 : rmLevelLift P e (r * r * n) τ s = rmPeriodMap τ yv := rfl
    simp only [rmShiftScaleFactor, rmLevelThetaCoord, Pi.smul_apply, smul_eq_mul,
      thetaShift_apply_apply, rmLagTheta0, rmThetaCoord, hgauss_smul]
    rw [hl2, hcl]
    change (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ * _ * _ *
        ((rmRescaledMult P e n r τ (rmPeriodMap τ yv))⁻¹ *
          (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ xv) +
            rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ yv) / 2)) *
            (rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv) *
              rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv))))) = _
    rw [show ∀ a b₁ b₂ c d e₁ f : ℂ, a * b₁ * b₂ * (c * (d * (e₁ * f))) =
        b₁ * b₂ * c * (a * (d * e₁)) * f from fun _ _ _ _ _ _ _ ↦ by ring, hgauss_cancel]
  rw [hval, rmClassicalTheta, rmThetaAb, rmClassicalTheta, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun x : 𝓞 F ↦ ?_
  dsimp only [C_pre, rmShiftPhase]; rw [hrm, rmThetaTerm, rmThetaTerm]
  simp only [← Complex.exp_add]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, xv, yv, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_neg, map_add, map_mul, map_natCast, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  have hMT_eq : (M_T : ℂ) = 2 * (((M_T + 1) / 2 : ℕ) : ℂ) - 1 := by linear_combination hMT_div2
  rw [hMT_eq]
  dsimp only [M_T, N, v₀, v₁]
  push_cast; ring

/-- General-`γ` Bruhat `q`-series for `rmLevelThetaCoord P e n r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁])`. -/
def bruhatLevelThetaQSeries {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (he : NumberField.IsTotallyPositive e)
    (n r M_W : ℕ) (hn : n ≠ 0) (u₀ u₁ : F) (s : RMLevelIndex P e (r * r * n))
    {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : FormalQSeries F M' ℂ :=
  FormalQSeries.constHom (rmShiftPhase P e n r u₀ s) *
    bruhatThetaQSeries hγ hα e he n M_W hn
      ((r : F) * (u₀ + rmLevelU0 P e (r * r * n) s))
      ((r : F) * (u₁ + rmLevelU1 P e (r * r * n) s)) hMs

theorem isConvergentQSeries_bruhatLevelThetaQSeries {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r M₀ M_W : ℕ} (hn : Odd n) (hr : Odd r) (hM0 : 0 < M₀) (hMW : 0 < M_W)
    (u₀ u₁ : F) (s : RMLevelIndex P e (r * r * n))
    {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hm_le : ∀ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}, ∀ m : 𝓞 F,
      quadE21 e n M_W m x₀ ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F))
    (hb_M0 : (M₀ : F) * ((n : F) * e * ((r : F) * (u₁ + rmLevelU1 P e (r * r * n) s))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) *
      (2 * (n : F) * e)⁻¹ * 1 ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_b : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * ((r : F) * (u₁ + rmLevelU1 P e (r * r * n) s))) * (M_W : F) *
        ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (ha_MW : (M_W : F) * ((r : F) * (u₀ + rmLevelU0 P e (r * r * n) s)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})] [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    IsConvergentQSeries (bruhatLevelThetaQSeries hγ hα P e he.2.1 n r M_W hn.pos.ne' u₀ u₁ s hMs)
      (fun τ ↦ (bruhatAutomorphy hγ hα τ)⁻¹ * rmShiftScaleFactor e (r * r * n) u₀ u₁ (γ • τ) *
        rmLevelThetaCoord P e n r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁])) := by
  have hc := hasSum_formalQSeries_mul
    (isConvergentQSeries_constHom (M := M') (rmShiftPhase P e n r u₀ s))
    (isConvergentQSeries_bruhatThetaQSeries hγ hα he.2.1 hn.pos.ne' hM0 hMW hMs hm_le hb_M0 hc1 hc_cross_b ha_MW)
  intro τ; obtain ⟨hs, hh⟩ := hc τ
  refine ⟨hs, ?_⟩
  have hval : (bruhatAutomorphy hγ hα τ)⁻¹ * rmShiftScaleFactor e (r * r * n) u₀ u₁ (γ • τ) *
      rmLevelThetaCoord P e n r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁]) =
      rmShiftPhase P e n r u₀ s * ((bruhatAutomorphy hγ hα τ)⁻¹ *
        rmThetaAb e n ((r : F) * (u₀ + rmLevelU0 P e (r * r * n) s))
          ((r : F) * (u₁ + rmLevelU1 P e (r * r * n) s)) (γ • τ)) := by
    rw [mul_assoc, rmLevelThetaCoord_periodMap_eq_rmThetaAb P he hn hr u₀ u₁ s (γ • τ)]; ring
  dsimp only [bruhatLevelThetaQSeries]; rw [hval]; exact hh

/-- Sharp order bound on `rmLevelU0`: `(N^g * polDegree P e) * rmLevelU0 P e N s ∈ 𝓞_F`. -/
lemma sqrtCard_mul_rmLevelU0_mem_one (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {N : ℕ} (hN : N ≠ 0)
    (s : RMLevelIndex P e N) :
    ((N ^ Module.finrank ℚ F * polDegree P e : ℕ) : F) * rmLevelU0 P e N s ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hpol_mem : ((polDegree P e : ℕ) : F) ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ e * ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
    have h1 : (polDegree P e : 𝓞 F) ∈ polIndexIdeal P e := Ideal.absNorm_mem (polIndexIdeal P e)
    change ((polDegree P e : ℕ) : F) ∈
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ e * ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    rw [FractionalIdeal.coeToSubmodule_mul]
    simpa [polIndexIdeal, Submodule.mem_comap, Algebra.linearMap_apply] using h1
  have hu0_P : ((N : F) * e) * rmLevelU0 P e N s ∈ (P : FractionalIdeal (𝓞 F)⁰ F) :=
    mul_rmLevelU0_mem_P P he0 hN s
  have hprod := FractionalIdeal.mul_mem_mul hpol_mem hu0_P
  rw [mul_assoc (FractionalIdeal.spanSingleton (𝓞 F)⁰ e), inv_mul_cancel₀ P.ne_zero, mul_one] at hprod
  rw [FractionalIdeal.mem_spanSingleton] at hprod
  obtain ⟨r, hr⟩ := hprod
  have hbase : ((N * polDegree P e : ℕ) : F) * rmLevelU0 P e N s ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r, ?_⟩
    have hmul : e * (((N * polDegree P e : ℕ) : F) * rmLevelU0 P e N s) = e * algebraMap (𝓞 F) F r := by
      have hr' : algebraMap (𝓞 F) F r * e = ((polDegree P e : ℕ) : F) * (((N : F) * e) * rmLevelU0 P e N s) := by
        simpa [Algebra.smul_def] using hr
      push_cast; linear_combination -hr'
    exact (mul_left_cancel₀ he0 hmul).symm
  obtain ⟨q, hq⟩ : N * polDegree P e ∣ N ^ Module.finrank ℚ F * polDegree P e :=
    mul_dvd_mul (dvd_pow_self N (Module.finrank_pos (R := ℚ) (M := F)).ne') dvd_rfl
  rw [hq, Nat.cast_mul, mul_comm ((N * polDegree P e : ℕ) : F), mul_assoc,
    show (q : F) * (((N * polDegree P e : ℕ) : F) * rmLevelU0 P e N s) =
      (q : 𝓞 F) • (((N * polDegree P e : ℕ) : F) * rmLevelU0 P e N s) by
      rw [Algebra.smul_def, map_natCast]]
  exact Submodule.smul_mem _ (q : 𝓞 F) hbase

end ThetaBridgeGeneral

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
