module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.OGlobRoots
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonTheta
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Global-Ring Phase Units for Even-Cusp Single Poisson

Lifts `rmShiftPhase` and `evenCuspPhaseArg` to canonical units `evenCuspPhaseUnit` in `M.OGlobˣ`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section EvenCuspPhaseUnits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `rmShiftPhase (P.t cl) (M.e cl) 1 (M.r cl) 0 s` lifts to a unit in `M.OGlobˣ`. -/
theorem exists_oGlob_unit_rmShiftPhase {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1)) :
    ∃ u : M.OGlobˣ, M.ιO u = rmShiftPhase (P.t cl) (M.e cl) 1 (M.r cl) 0 s := by
  let e := M.e cl; let r := M.r cl; let N := r * r * 1; let d_pol := polDegree (P.t cl) e
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (M.hr cl).pos.ne' (M.hr cl).pos.ne') one_ne_zero
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  obtain ⟨hK_odd, hK_dvd⟩ := levelPol_odd_and_dvd M cl
  let M_T := Nat.card (RMLevelIndex (P.t cl) e N)
  let v₀ := rmLevelU0 (P.t cl) e N s; let v₁ := rmLevelU1 (P.t cl) e N s
  let x : F := 2 * (-((((M_T + 1) / 2 : ℕ) : F) * ((N : F) * e * v₀ * v₁)))
  have hx : ((N * d_pol : ℕ) : F) * x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hv0 : v₀ ∈ spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      have := rmLevelU0_mem_dual0 (P.t cl) e N s
      rwa [rmDualIdeal0, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv] at this
    have hv1 : v₁ ∈ spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have := rmLevelU1_mem_dual1 (P.t cl) e N s
      rwa [rmDualIdeal1, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv] at this
    have hbase : ((N * d_pol : ℕ) : F) * ((N : F) * e * v₀ * v₁) ∈
        dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h := FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ ((N * d_pol : ℕ) : F))
        (FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ ((N : F) * e)) hv0) hv1)
      have hle : spanSingleton (𝓞 F)⁰ ((N * d_pol : ℕ) : F) *
          (spanSingleton (𝓞 F)⁰ ((N : F) * e) *
            (spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) *
            (spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))) ≤
          dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        calc _ = (spanSingleton (𝓞 F)⁰ ((N * d_pol : ℕ) : F) *
                  spanSingleton (𝓞 F)⁰ ((N : F) * e) *
                  spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ *
                  spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹) *
                  (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by ac_rfl
          _ = (spanSingleton (𝓞 F)⁰ ((d_pol : F) * e⁻¹) * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) *
                dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
              congr 2; rw [← map_mul, ← map_mul, ← map_mul, Nat.cast_mul]; congr 1
              field_simp [hNF, he0]
          _ ≤ 1 * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
              mul_le_mul_of_nonneg_right (polDegree_mul_inv_e_P_le (P.t cl) (M.he cl))
                (FractionalIdeal.zero_le _)
          _ = dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := one_mul _
      exact hle h
    let c_int : 𝓞 F := -(2 * (((M_T + 1) / 2 : ℕ) : 𝓞 F))
    have hcx : ((N * d_pol : ℕ) : F) * x =
        algebraMap (𝓞 F) F c_int * (((N * d_pol : ℕ) : F) * ((N : F) * e * v₀ * v₁)) := by
      dsimp only [x, c_int]; rw [map_neg, map_mul, map_ofNat, map_natCast, Nat.cast_mul]; ring
    rw [hcx, ← Algebra.smul_def]
    exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem c_int hbase
  obtain ⟨u, hu⟩ := exists_oGlob_unit_exp_pi_I_trace_of_odd M hK_odd hK_dvd hx
  refine ⟨u, hu.trans ?_⟩
  dsimp only [rmShiftPhase, x, N, M_T, v₀, v₁]
  congr 1; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [mul_zero, zero_mul, add_zero, map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Canonical `(u₀, u₁)` decomposition of `y ∈ cuspDualU1 he0 γ`, equal to `(0, 0)` at `y = 0`. -/
def cuspDualU1Rep {e : F} (he0 : e ≠ 0) (γ : GL (Fin 2) F)
    (y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F)) : 𝓞 F × F := by
  classical
  exact if y.1 = 0 then (0, 0) else
    ((exists_cuspDualU1_decomp he0 γ y.2).choose,
     (exists_cuspDualU1_decomp he0 γ y.2).choose_spec.choose)

omit [IsTotallyReal F] in
lemma cuspDualU1Rep_zero {e : F} (he0 : e ≠ 0) (γ : GL (Fin 2) F) :
    cuspDualU1Rep he0 γ 0 = (0, 0) := by
  simp [cuspDualU1Rep]

omit [IsTotallyReal F] in
lemma cuspDualU1Rep_spec {e : F} (he0 : e ≠ 0) (γ : GL (Fin 2) F)
    (y : (cuspDualU1 he0 γ : Submodule (𝓞 F) F)) :
    (cuspDualU1Rep he0 γ y).2 ∈ spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (y : F) = ((cuspDualU1Rep he0 γ y).1 : F) * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 +
        (cuspDualU1Rep he0 γ y).2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
  classical
  dsimp only [cuspDualU1Rep]
  split_ifs with h0
  · exact ⟨zero_mem _, by simp [h0]⟩
  · exact (exists_cuspDualU1_decomp he0 γ y.2).choose_spec.choose_spec

/-- Canonical `M.OGlobˣ` phase for `(s, y)` in the single-Poisson expansion. -/
def evenCuspPhaseUnit {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (y : (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F)) :
    M.OGlobˣ :=
  let he0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  let rep := cuspDualU1Rep he0 γ y
  let hK := levelPol_odd_and_dvd M cl
  let u_sh := (exists_oGlob_unit_rmShiftPhase M cl s).choose
  let u_ph := (exists_oGlob_unit_exp_pi_I_trace_of_odd M hK.1 hK.2
    (mul_evenCuspPhaseArg_mem_dual (M.he cl) (M.hr cl).pos.ne' hγ s rep.1
      (cuspDualU1Rep_spec he0 γ y).1)).choose
  u_sh * u_ph

lemma evenCuspPhaseUnit_eval {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (y : (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F)) :
    M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob) =
      rmShiftPhase (P.t cl) (M.e cl) 1 (M.r cl) 0 s *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (evenCuspPhaseArg (M.e cl) γ
            ((M.r cl : F) * rmLevelU0 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) s)
            ((M.r cl : F) * rmLevelU1 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) s)
            ((cuspDualU1Rep (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ y).1 : F)
            (cuspDualU1Rep (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ y).2) : ℂ)) := by
  dsimp only [evenCuspPhaseUnit]
  rw [Units.val_mul, map_mul, (exists_oGlob_unit_rmShiftPhase M cl s).choose_spec,
    (exists_oGlob_unit_exp_pi_I_trace_of_odd M (levelPol_odd_and_dvd M cl).1
      (levelPol_odd_and_dvd M cl).2
      (mul_evenCuspPhaseArg_mem_dual (M.he cl) (M.hr cl).pos.ne' hγ s _
        (cuspDualU1Rep_spec (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ y).1)).choose_spec]

lemma evenCuspPhaseUnit_zero_zero {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    evenCuspPhaseUnit M cl hγ 0 0 = 1 := by
  apply Units.ext; apply M.hιO
  rw [evenCuspPhaseUnit_eval, Units.val_one, map_one, rmShiftPhase_zero_zero, one_mul, cuspDualU1Rep_zero]
  simp [evenCuspPhaseArg, rmLevelU0, rmLevelU1]

lemma norm_evenCuspPhaseUnit_eval {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (y : (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F)) :
    ‖M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob)‖ = 1 := by
  rw [evenCuspPhaseUnit_eval, norm_mul, rmShiftPhase, Complex.norm_exp, Complex.norm_exp]
  have h1 (a : F) : (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w a : ℂ)).re = 0 := by
    rw [← Complex.ofReal_sum, show (2 : ℂ) * Real.pi * Complex.I * ((∑ w, realEmb w a : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ w, realEmb w a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have h2 (a : F) : (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w a : ℂ)).re = 0 := by
    rw [← Complex.ofReal_sum, show (Real.pi : ℂ) * Complex.I * ((∑ w, realEmb w a : ℝ) : ℂ) =
      ((Real.pi * ∑ w, realEmb w a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [h1, h2, Real.exp_zero, one_mul]

end EvenCuspPhaseUnits

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
