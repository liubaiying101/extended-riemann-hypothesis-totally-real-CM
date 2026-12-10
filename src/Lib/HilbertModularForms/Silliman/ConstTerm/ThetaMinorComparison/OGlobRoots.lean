module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Roots of Unity in `S7CommonGlobalModels.OGlob`

Lifts `K`-th and `2K`-th (for odd `K`) roots of unity with `K ∣ M.M_glob` to units of `M.OGlob`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section OGlobRoots

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every `K`-th root of unity in `ℂ` with `K ∣ M.M_glob` lifts to a unit in `M.OGlobˣ`. -/
theorem exists_oGlob_unit_of_pow_eq_one (M : S7CommonGlobalModels P p m_aux hpm)
    {K : ℕ} (hdvd : K ∣ M.M_glob) {z : ℂ} (hz : z ^ K = 1) :
    ∃ u : M.OGlobˣ, M.ιO u = z := by
  let D := M.M_glob * m_aux
  let L := CyclotomicField D ℚ
  have : NeZero (D : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne D)⟩
  have : IsCyclotomicExtension {D} ℚ L := CyclotomicField.isCyclotomicExtension D ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ L
    (Set.mem_singleton D) (NeZero.ne D)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne D), by simp [hζ.pow_eq_one]⟩
  let ζO : 𝓞 L := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ D = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 L) L) ζO D).trans hζ.pow_eq_one)
  let ζO_u : (𝓞 L)ˣ :=
    ⟨ζO, ζO ^ (D - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne D)), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne D)), hζO_pow]⟩
  have hζC : IsPrimitiveRoot (cyclotomicComplexAlgHom D ((ζO_u : 𝓞 L) : L)) D :=
    hζ.map_of_injective (cyclotomicComplexAlgHom D).toRingHom.injective
  obtain ⟨q, hq⟩ := hdvd.trans (dvd_mul_right M.M_glob m_aux)
  have hzD : z ^ D = 1 := by dsimp only [D]; rw [hq, pow_mul, hz, one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hzD
  let alg : 𝓞 L →+* CycAway D D := algebraMap _ _
  refine ⟨Units.map alg.toMonoidHom (ζO_u ^ a), ?_⟩
  rw [M.hιO_eq]
  change cycAwayComplexHom D D (NeZero.ne D) (alg ((ζO_u ^ a : (𝓞 L)ˣ) : 𝓞 L)) = z
  rw [cycAwayComplexHom, RingHom.comp_apply,
    show (alg _ : CycAway D D) = algebraMap (𝓞 L) (CycAway D D) _ from rfl,
    awayLift_algebraMap (m := D) D (NeZero.ne D)]
  push_cast; rw [map_pow]; exact ha

/-- If `K` is odd, `K ∣ M.M_glob`, and `K * x ∈ dual ℤ ℚ 1`, then `exp(π i Tr(x))` lifts to
a unit in `M.OGlobˣ` (as `±` a `K`-th root of unity). -/
theorem exists_oGlob_unit_exp_pi_I_trace_of_odd (M : S7CommonGlobalModels P p m_aux hpm)
    {K : ℕ} (hK_odd : Odd K) (hdvd : K ∣ M.M_glob) {x : F}
    (hx : (K : F) * x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ u : M.OGlobˣ,
      M.ιO u = Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) := by
  let z := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ))
  obtain ⟨m, hm⟩ := (mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp hx 1
    (one_mem_one (𝓞 F)⁰)
  rw [Algebra.traceForm_apply, mul_one] at hm
  have hsum : (K : ℂ) * (∑ w : InfinitePlace F, (realEmb w x : ℂ)) = (m : ℂ) := by
    have hr : (K : ℝ) * ∑ w : InfinitePlace F, realEmb w x = (m : ℝ) := by
      rw [Finset.mul_sum]
      have h1 : ∑ w : InfinitePlace F, (K : ℝ) * realEmb w x =
          ∑ w : InfinitePlace F, realEmb w ((K : F) * x) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [map_mul, map_natCast]
      rw [h1, sum_realEmb_eq_trace, ← hm]; norm_cast
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hr, Complex.ofReal_intCast]
  have hzK : z ^ K = (-1 : ℂ) ^ m := by
    dsimp only [z]
    rw [← Complex.exp_natCast_mul, show (K : ℂ) * (Real.pi * Complex.I *
        ∑ w : InfinitePlace F, (realEmb w x : ℂ)) =
        (m : ℂ) * (Real.pi * Complex.I) by linear_combination Real.pi * Complex.I * hsum,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  have hsq : ((-1 : ℂ) ^ m) ^ K = (-1 : ℂ) ^ m := by
    obtain ⟨t, rfl⟩ := hK_odd
    rw [← zpow_natCast, ← zpow_mul, show m * ((2 * t + 1 : ℕ) : ℤ) = 2 * (m * t) + m by push_cast; ring,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, one_mul]
  let s : M.OGlobˣ := (-1 : M.OGlobˣ) ^ m
  have hsC : M.ιO (s : M.OGlob) = (-1 : ℂ) ^ m := by
    have hmap : Units.map M.ιO.toMonoidHom s = (-1 : ℂˣ) ^ m := by
      dsimp only [s]; rw [map_zpow]; congr 1; apply Units.ext
      change M.ιO (-1 : M.OGlob) = -1; rw [map_neg, map_one]
    have hv := congrArg Units.val hmap
    simpa [Units.val_zpow_eq_zpow_val] using hv
  have hwK : ((-1 : ℂ) ^ m * z) ^ K = 1 := by
    rw [mul_pow, hsq, hzK, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  obtain ⟨u₀, hu₀⟩ := exists_oGlob_unit_of_pow_eq_one M hdvd hwK
  refine ⟨s * u₀, ?_⟩
  rw [Units.val_mul, map_mul, hsC, hu₀, ← mul_assoc, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    ← two_mul, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]

/-- `(r cl)² * polDegree (P.t cl) (M.e cl)` is odd and divides `M.M_glob`. -/
lemma levelPol_odd_and_dvd (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F) :
    Odd ((M.r cl * M.r cl * 1) * polDegree (P.t cl) (M.e cl)) ∧
      (M.r cl * M.r cl * 1) * polDegree (P.t cl) (M.e cl) ∣ M.M_glob := by
  let N := M.r cl * M.r cl * 1
  have hN_odd : Odd N := ((M.hr cl).mul (M.hr cl)).mul odd_one
  refine ⟨hN_odd.mul (odd_polDegree_of_isOddPolChoice (M.he cl)), ?_⟩
  have hcard := card_rmLevelIndex (P.t cl) (M.he cl) hN_odd.pos.ne'
  have h1 : N * polDegree (P.t cl) (M.e cl) ∣
      (N ^ Module.finrank ℚ F * polDegree (P.t cl) (M.e cl)) ^ 2 :=
    (mul_dvd_mul_right (dvd_pow_self N (Module.finrank_pos (R := ℚ) (M := F)).ne') _).trans
      (dvd_pow_self _ (by norm_num))
  exact (hcard ▸ h1).trans (M.hM_dvd_base cl)

end OGlobRoots

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
