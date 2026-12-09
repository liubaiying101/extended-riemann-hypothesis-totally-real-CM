module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspLatticeSplit
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata

/-!
# Exact Single-Poisson Expansion at Even Cusps

Defines `cuspDualU1` and `evenCuspPhaseArg`, lifts the complex phase factors (and `rmShiftPhase`)
to `M.OGlobˣ`, and proves the unified Fourier expansion of `θ₀(γ • τ, 0)` and `fderiv_z(θ_s / θ₀)(γ • τ, 0)`
for any even cusp `γ` (`IsEvenCuspMat P cl γ`), covering both `γ 1 0 ≠ 0` and `γ 1 0 = 0`.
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

section EvenCuspSinglePoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Polarization-dual first-column lattice `𝔘₁' = a 𝓞_F + c e⁻¹ 𝔡⁻¹` at a cusp matrix `γ`. -/
def cuspDualU1 {e : F} (he0 : e ≠ 0) (γ : GL (Fin 2) F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    (spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) ⊔
      spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)))
    fun h0 ↦ by
      have ha0 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 :=
        spanSingleton_eq_zero_iff.mp (le_antisymm (le_sup_left.trans h0.le) bot_le)
      have hne : spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
        mul_ne_zero (spanSingleton_ne_zero_iff.mpr (inv_ne_zero he0)) (dual_ne_zero ℤ ℚ one_ne_zero)
      have hc0 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
        spanSingleton_eq_zero_iff.mp <|
          (mul_eq_zero.mp (le_antisymm (le_sup_right.trans h0.le) bot_le)).resolve_right hne
      exact γ.det.ne_zero <| by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, ha0, hc0]; ring

omit [IsTotallyReal F] in
lemma rmLevelU0_mem_dual0 (Q : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex Q e N) :
    rmLevelU0 Q e N s ∈ rmDualIdeal0 Q e N := by
  by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]

omit [IsTotallyReal F] in
lemma rmLevelU1_mem_dual1 (Q : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex Q e N) :
    rmLevelU1 Q e N s ∈ rmDualIdeal1 e N := by
  by_cases h : s.2 = 0 <;> simp [rmLevelU1, h]; exact (Quotient.out s.2 : rmDualIdeal1 e N).2

omit [IsTotallyReal F] in
lemma cuspU1_le_cuspDualU1 (P : PolarizationData F) (cl : NarrowClassGroup F) {e : F}
    (he : e ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) (γ : GL (Fin 2) F) :
    (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) ≤ cuspDualU1 he0 γ := by
  have hper_le : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ≤
      spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coe_periodIdeal_eq_inv_mul_dual]
    refine mul_le_mul_of_nonneg_right ?_ (FractionalIdeal.zero_le _)
    have h1 := mul_le_mul_of_nonneg_left (spanSingleton_le_iff_mem.mpr he)
      (FractionalIdeal.zero_le (spanSingleton (𝓞 F)⁰ e⁻¹))
    rw [← map_mul, inv_mul_cancel₀ he0, map_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (FractionalIdeal.zero_le ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
    rwa [one_mul, mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, mul_one] at h2
  exact sup_le_sup_left (mul_le_mul_of_nonneg_left hper_le (FractionalIdeal.zero_le _)) _

omit [IsTotallyReal F] in
lemma cuspDualU1_le_invP_mul_cuspU1 (P : PolarizationData F) (cl : NarrowClassGroup F) {e : F}
    (he : e ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) (γ : GL (Fin 2) F) :
    (cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F) ≤
      (spanSingleton (𝓞 F)⁰ e⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) *
        (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
  let Dinv := spanSingleton (𝓞 F)⁰ e⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ Dinv := by
    have := mul_le_mul_of_nonneg_left (spanSingleton_le_iff_mem.mpr he)
      (FractionalIdeal.zero_le (spanSingleton (𝓞 F)⁰ e⁻¹))
    rwa [← map_mul, inv_mul_cancel₀ he0, map_one] at this
  have h2 : Dinv * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [Dinv]; rw [coe_periodIdeal_eq_inv_mul_dual, mul_assoc,
      ← mul_assoc (P.t cl : FractionalIdeal (𝓞 F)⁰ F), mul_inv_cancel₀ (P.t cl).ne_zero, one_mul]
  change spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _ ≤
    Dinv * (spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1 (FractionalIdeal.zero_le _))
  · rw [mul_left_comm Dinv, h2]

omit [IsTotallyReal F] in
lemma dual_cuspBaseUnit_eq_mul_cuspDualU1 {e : F} (he0 : e ≠ 0) {γ : GL (Fin 2) F}
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    dual ℤ ℚ (cuspBaseUnit he0 (n := 1) one_ne_zero
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0) :
        FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ (e / (γ : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F) := by
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  rw [dual_mul_eq_inv_mul_dual, cuspBaseUnit_val, mul_inv, inv_inv,
    mul_assoc, inv_mul_cancel₀ (dual_ne_zero ℤ ℚ one_ne_zero), mul_one,
    cuspDualUnit, Units.val_mk0, Nat.cast_one, one_mul]
  change spanSingleton (𝓞 F)⁰ e *
      ((spanSingleton (𝓞 F)⁰ e)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) +
        spanSingleton (𝓞 F)⁰ (a / c)) =
    spanSingleton (𝓞 F)⁰ (e / c) *
      (spanSingleton (𝓞 F)⁰ a +
        spanSingleton (𝓞 F)⁰ c * (spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)))
  rw [mul_add, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr he0), one_mul,
    ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    show e * (a / c) = e / c * a by ring,
    show e / c * c * e⁻¹ = 1 by dsimp only [c]; field_simp [he0, hc], map_one, one_mul, add_comm]

omit [IsTotallyReal F] in
lemma exists_cuspDualU1_decomp {e : F} (he0 : e ≠ 0) (γ : GL (Fin 2) F)
    {y : F} (hy : y ∈ (cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ (u₀ : 𝓞 F) (u₁ : F),
      u₁ ∈ spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      y = (u₀ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 +
        u₁ * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⊔
      ((spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hy)
  have hy₀' : y₀ ∈ spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) := hy₀
  rw [mem_spanSingleton] at hy₀'; obtain ⟨u₀, rfl⟩ := hy₀'
  obtain ⟨u₁, hu₁, rfl⟩ := mem_singleton_mul.mp (show y₁ ∈ spanSingleton (𝓞 F)⁰ _ * _ from hy₁)
  exact ⟨u₀, u₁, hu₁, by rw [Algebra.smul_def, mul_comm _ u₁]⟩

/-- Phase argument `Φ(e, γ, a_s, b_s, u₀, u₁) ∈ F` in the single-Poisson expansion. -/
def evenCuspPhaseArg (e : F) (γ : GL (Fin 2) F) (a_s b_s u₀ u₁ : F) : F :=
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ : F := (γ.det : F)
  let y := u₀ * a + u₁ * c; let z := u₀ * b + u₁ * d
  let y_s := a_s * a + b_s * c; let z_s := a_s * b + b_s * d
  (e / Δ) * (y - y_s) * (z - z_s) + e * u₀ * u₁ + e * a_s * u₁ - e * u₀ * b_s + e * a_s * b_s

omit [NumberField F] [IsTotallyReal F] in
/-- Exact algebraic phase identity for `c ≠ 0` single Poisson on `cuspBaseUnit`. -/
lemma evenCuspPhaseArg_eq_poisson (e : F) (γ : GL (Fin 2) F)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) (a_s b_s u₀ u₁ t : F) :
    let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1; let Δ : F := (γ.det : F)
    let y := u₀ * a + u₁ * c; let y_s := a_s * a + b_s * c
    e * (a / c) * (t + a_s) ^ 2 + 2 * e * (t + a_s) * b_s +
        2 * (e / c) * (y - y_s) * (t + a_s) + (e * d / (c * Δ)) * (y - y_s) ^ 2 =
      e * (a / c) * (t + u₀) ^ 2 + 2 * (e * u₁ * t) + evenCuspPhaseArg e γ a_s b_s u₀ u₁ := by
  have hΔ : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = (γ.det : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hΔ0 : (γ.det : F) ≠ 0 := γ.det.ne_zero
  dsimp only [evenCuspPhaseArg]
  field_simp [hc, hΔ0]
  rw [← hΔ]; ring

/-- `(r² * d_pol) * evenCuspPhaseArg ∈ dual ℤ ℚ 1` for every level-`r²` shift and every `(u₀, u₁)`. -/
theorem mul_evenCuspPhaseArg_mem_dual {P : PolarizationData F} {cl : NarrowClassGroup F}
    {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {r : ℕ} (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) e (r * r * 1))
    (u₀ : 𝓞 F) {u₁ : F}
    (hu₁ : u₁ ∈ spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (((r * r * 1) * polDegree (P.t cl) e : ℕ) : F) *
        evenCuspPhaseArg e γ ((r : F) * rmLevelU0 (P.t cl) e (r * r * 1) s)
          ((r : F) * rmLevelU1 (P.t cl) e (r * r * 1) s) (u₀ : F) u₁ ∈
      dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hΔ0 : (γ.det : F) ≠ 0 := γ.det.ne_zero
  let N := r * r * 1; let d_pol := polDegree (P.t cl) e
  let Dinv := spanSingleton (𝓞 F)⁰ e⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  let rD := spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * Dinv
  let 𝔟 := (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)
  let 𝔡i := dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  let target := spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * (Dinv * 𝔡i)
  have h1_Dinv : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ Dinv := by
    have := mul_le_mul_of_nonneg_left (spanSingleton_le_iff_mem.mpr he.1)
      (FractionalIdeal.zero_le (spanSingleton (𝓞 F)⁰ e⁻¹))
    rwa [← map_mul, inv_mul_cancel₀ he0, map_one] at this
  have h1_ri : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ spanSingleton (𝓞 F)⁰ (r : F)⁻¹ := by
    rw [← map_one (spanSingleton (𝓞 F)⁰), spanSingleton_le_iff_mem]
    rw [mem_spanSingleton]; exact ⟨(r : 𝓞 F), by rw [Algebra.smul_def, map_natCast, mul_inv_cancel₀ hrF]⟩
  have h1_rD : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ rD :=
    (one_mul (1 : FractionalIdeal (𝓞 F)⁰ F)).symm.trans_le (mul_le_mul' h1_ri h1_Dinv)
  have hDinv_𝔟 : Dinv * 𝔟 = spanSingleton (𝓞 F)⁰ e⁻¹ * 𝔡i := by
    dsimp only [Dinv, 𝔟, 𝔡i]; rw [coe_periodIdeal_eq_inv_mul_dual, mul_assoc,
      ← mul_assoc (P.t cl : FractionalIdeal (𝓞 F)⁰ F), mul_inv_cancel₀ (P.t cl).ne_zero, one_mul]
  have hK_target : spanSingleton (𝓞 F)⁰ ((N * d_pol : ℕ) : F) * target ≤ 𝔡i := by
    have hpol : spanSingleton (𝓞 F)⁰ (d_pol : F) * Dinv ≤ 1 := by
      dsimp only [Dinv]
      rw [← mul_assoc, ← map_mul]
      exact polDegree_mul_inv_e_P_le (P.t cl) he
    dsimp only [target]; rw [Nat.cast_mul, map_mul]
    have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hr) one_ne_zero)
    calc spanSingleton (𝓞 F)⁰ (N : F) * spanSingleton (𝓞 F)⁰ (d_pol : F) *
          (spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * (Dinv * 𝔡i))
        = (spanSingleton (𝓞 F)⁰ (N : F) * spanSingleton (𝓞 F)⁰ (N : F)⁻¹) *
            (spanSingleton (𝓞 F)⁰ (d_pol : F) * Dinv) * 𝔡i := by ac_rfl
      _ = (spanSingleton (𝓞 F)⁰ (d_pol : F) * Dinv) * 𝔡i := by
          rw [← map_mul, mul_inv_cancel₀ hNF, map_one, one_mul]
      _ ≤ 1 * 𝔡i := mul_le_mul_of_nonneg_right hpol (FractionalIdeal.zero_le _)
      _ = 𝔡i := one_mul _
  have hr2_eq : spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * spanSingleton (𝓞 F)⁰ (r : F)⁻¹ =
      spanSingleton (𝓞 F)⁰ (N : F)⁻¹ := by
    rw [← map_mul, show (N : F) = (r : F) * (r : F) by simp [N], mul_inv]
  let a_s := (r : F) * rmLevelU0 (P.t cl) e N s
  let b_s := (r : F) * rmLevelU1 (P.t cl) e N s
  have ha_s : a_s ∈ rD := by
    have hv0 : rmLevelU0 (P.t cl) e N s ∈ spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      have := rmLevelU0_mem_dual0 (P.t cl) e N s
      rw [rmDualIdeal0, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv] at this
      exact this
    have h := FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ (r : F)) hv0
    have heq : spanSingleton (𝓞 F)⁰ (r : F) *
        (spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) = rD := by
      dsimp only [rD, Dinv]; rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2; rw [show (N : F) = (r : F) * (r : F) by simp [N]]; field_simp [hrF, he0]
    exact heq ▸ h
  have hb_s : b_s ∈ rD * 𝔟 := by
    have hv1 : rmLevelU1 (P.t cl) e N s ∈ spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * 𝔡i := by
      have := rmLevelU1_mem_dual1 (P.t cl) e N s
      rw [rmDualIdeal1, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv] at this
      exact this
    have h := FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ (r : F)) hv1
    have heq : spanSingleton (𝓞 F)⁰ (r : F) * (spanSingleton (𝓞 F)⁰ ((N : F) * e)⁻¹ * 𝔡i) = rD * 𝔟 := by
      dsimp only [rD]; rw [mul_assoc, hDinv_𝔟, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2; rw [show (N : F) = (r : F) * (r : F) by simp [N]]; field_simp [hrF, he0]
    exact heq ▸ h
  have hu0_rD : (u₀ : F) ∈ rD := h1_rD ((mem_one_iff (𝓞 F)⁰).mpr ⟨u₀, rfl⟩)
  have hu1_rD : u₁ ∈ rD * 𝔟 := by
    rw [show rD * 𝔟 = spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * (Dinv * 𝔟) from mul_assoc _ _ _, hDinv_𝔟]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_ri (FractionalIdeal.zero_le _)) hu₁
  have hw0 : (u₀ : F) - a_s ∈ rD := (rD : Submodule (𝓞 F) F).sub_mem hu0_rD ha_s
  have hw1 : u₁ - b_s ∈ rD * 𝔟 :=
    ((rD * 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hu1_rD hb_s
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ : F := (γ.det : F)
  have hy_mem : ((u₀ : F) * a + u₁ * c) - (a_s * a + b_s * c) ∈
      rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((u₀ : F) * a + u₁ * c) - (a_s * a + b_s * c) =
      ((u₀ : F) - a_s) * a + (u₁ - b_s) * c by ring]
    refine ((rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
    · exact FractionalIdeal.mul_mem_mul hw0
        ((le_sup_left : spanSingleton (𝓞 F)⁰ a ≤ _) (mem_spanSingleton_self (𝓞 F)⁰ a))
    · have h := FractionalIdeal.mul_mem_mul hw1 (mem_spanSingleton_self (𝓞 F)⁰ c)
      have hle : rD * 𝔟 * spanSingleton (𝓞 F)⁰ c ≤ rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_assoc, mul_comm 𝔟]; exact mul_le_mul_of_nonneg_left le_sup_right (FractionalIdeal.zero_le _)
      exact hle h
  have hz_mem : ((u₀ : F) * b + u₁ * d) - (a_s * b + b_s * d) ∈
      rD * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((u₀ : F) * b + u₁ * d) - (a_s * b + b_s * d) =
      ((u₀ : F) - a_s) * b + (u₁ - b_s) * d by ring]
    refine ((rD * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
    · exact FractionalIdeal.mul_mem_mul hw0
        ((le_sup_left : spanSingleton (𝓞 F)⁰ b ≤ _) (mem_spanSingleton_self (𝓞 F)⁰ b))
    · have h := FractionalIdeal.mul_mem_mul hw1 (mem_spanSingleton_self (𝓞 F)⁰ d)
      have hle : rD * 𝔟 * spanSingleton (𝓞 F)⁰ d ≤ rD * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_assoc, mul_comm 𝔟]; exact mul_le_mul_of_nonneg_left le_sup_right (FractionalIdeal.zero_le _)
      exact hle h
  have hprod_eq : spanSingleton (𝓞 F)⁰ (e / Δ) *
      (rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F)) *
      (rD * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F)) = target := by
    have hU : (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F) =
        spanSingleton (𝓞 F)⁰ Δ * 𝔟 := by
      have := congrArg Units.val (cuspU1_mul_cuspU2_of_evenCusp hγ)
      simpa [Units.val_mul, coe_toPrincipalIdeal, Δ, 𝔟] using this
    calc _ = spanSingleton (𝓞 F)⁰ (e / Δ) *
            ((cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) * (cuspU2 P cl γ : FractionalIdeal (𝓞 F)⁰ F)) *
            (rD * rD) := by ac_rfl
      _ = spanSingleton (𝓞 F)⁰ (e / Δ) * (spanSingleton (𝓞 F)⁰ Δ * 𝔟) *
            (spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * (Dinv * Dinv)) := by
          rw [hU]; dsimp only [rD]; ac_rfl
      _ = (spanSingleton (𝓞 F)⁰ (e / Δ) * spanSingleton (𝓞 F)⁰ Δ) *
            (spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * spanSingleton (𝓞 F)⁰ (r : F)⁻¹) *
            (Dinv * (Dinv * 𝔟)) := by ac_rfl
      _ = spanSingleton (𝓞 F)⁰ e * spanSingleton (𝓞 F)⁰ (N : F)⁻¹ *
            (Dinv * (spanSingleton (𝓞 F)⁰ e⁻¹ * 𝔡i)) := by
          rw [← map_mul, div_mul_cancel₀ e hΔ0, hr2_eq, hDinv_𝔟]
      _ = (spanSingleton (𝓞 F)⁰ e * spanSingleton (𝓞 F)⁰ e⁻¹) *
            (spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * (Dinv * 𝔡i)) := by ac_rfl
      _ = target := by rw [← map_mul, mul_inv_cancel₀ he0, map_one, one_mul]
  have he_pair : ∀ {x y : F}, x ∈ rD → y ∈ rD * 𝔟 → e * x * y ∈ target := by
    intro x y hx hy
    have h := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ e) hx) hy
    have heq : spanSingleton (𝓞 F)⁰ e * rD * (rD * 𝔟) = target := by
      calc _ = (spanSingleton (𝓞 F)⁰ (r : F)⁻¹ * spanSingleton (𝓞 F)⁰ (r : F)⁻¹) *
              (spanSingleton (𝓞 F)⁰ e * (Dinv * (Dinv * 𝔟))) := by dsimp only [rD]; ac_rfl
        _ = (spanSingleton (𝓞 F)⁰ e * spanSingleton (𝓞 F)⁰ e⁻¹) *
              (spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * (Dinv * 𝔡i)) := by
            rw [hr2_eq, hDinv_𝔟]; ac_rfl
        _ = target := by rw [← map_mul, mul_inv_cancel₀ he0, map_one, one_mul]
    exact heq ▸ h
  have hΦ : evenCuspPhaseArg e γ a_s b_s (u₀ : F) u₁ ∈ target := by
    dsimp only [evenCuspPhaseArg]
    have ht1 : (e / Δ) * (((u₀ : F) * a + u₁ * c) - (a_s * a + b_s * c)) *
        (((u₀ : F) * b + u₁ * d) - (a_s * b + b_s * d)) ∈ target :=
      hprod_eq ▸ FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ (e / Δ)) hy_mem) hz_mem
    refine (target : Submodule (𝓞 F) F).add_mem
      ((target : Submodule (𝓞 F) F).sub_mem
        ((target : Submodule (𝓞 F) F).add_mem
          ((target : Submodule (𝓞 F) F).add_mem ht1 (he_pair hu0_rD hu1_rD))
          (he_pair ha_s hu1_rD))
        (he_pair hu0_rD hb_s))
      (he_pair ha_s hb_s)
  exact hK_target (FractionalIdeal.mul_mem_mul
    (mem_spanSingleton_self (𝓞 F)⁰ (((N * d_pol : ℕ) : F))) hΦ)


end EvenCuspSinglePoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
