module

public import Lib.HilbertModularForms.FiniteDim.FourierTail
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.NormFiltrationPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounded
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeries
public import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# `FormalRingQ0Lat` Fourier Expansions of Classical Modular Forms (`ClassicalModularQSeries`)

1. `dualFracUnitM M_hi`: period ideal `M_hi^∨` with `(dualFracUnitM M_hi)^∨ = M_hi`.
2. `isPeriodic_dualFracUnitM_of_mod`, `unitLift_act_and_aut`, `isConvergentQSeries_of_fourier`.
3. `classicalModularFormQSeries` & `classicalModularFormQSeries_isConvergent`: packages the Fourier
   expansion of any even-weight `ClassicalModularForm Γ k` into `FormalRingQ0Lat ... ℂ`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section ClassicalModularQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Trace-dual fractional ideal `M_hi^∨` as a unit, serving as the horizontal period lattice. -/
def dualFracUnitM (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (M_hi : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero (A := ℤ) (K := ℚ) M_hi.ne_zero)

omit [NumberField.IsTotallyReal F] in
lemma dualFracUnitM_dual_eq (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FractionalIdeal.dual ℤ ℚ (dualFracUnitM M_hi : FractionalIdeal (𝓞 F)⁰ F) =
      (M_hi : FractionalIdeal (𝓞 F)⁰ F) :=
  FractionalIdeal.dual_dual ℤ ℚ (M_hi : FractionalIdeal (𝓞 F)⁰ F)

section WithStabilizer

variable {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Any weight-`k` `Γ`-modular function is periodic under `dualFracUnitM M_hi`. -/
lemma isPeriodic_dualFracUnitM_of_mod (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} {φ : HilbertHalfSpace F → ℂ} (hmod : ∀ γ ∈ Γ, slash k γ φ = φ) :
    IsPeriodic (dualFracUnitM M_hi) φ := by
  intro β hβ z
  have hγ : Matrix.GeneralLinearGroup.upperRightHom β ∈ Γ := E.hMhi_dual_trans β hβ
  have h1 := congrFun (hmod _ hγ) z
  rwa [slash_upperRightHom] at h1

/-- Action of `unitLift E u` on `ℍ^F` equals `diagGLF u 1 • z`, with `automorphyFactor = 1` for even `k`. -/
lemma unitLift_act_and_aut (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) (u : U) (z : HilbertHalfSpace F) :
    (unitLift E u).1 • z = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1) 1 • z ∧
    automorphyFactor k (unitLift E u).1 z = 1 := by
  have h0 : slash k (unitLift E u).1 (eF (0 : F)) z = eF (0 : F) z := by
    have := congrFun (slash_unitLift_eF E hk (0 : F) u) z
    simpa [mul_zero] using this
  have haut : automorphyFactor k (unitLift E u).1 z = 1 := by
    simpa [slash, eF] using h0
  refine ⟨?_, haut⟩
  let d := Classical.choose (E.hΓ_inf_unit_lift u.1 u.2)
  have h00 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (d : F) * ((u.1 : 𝓞 F) : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    simp [unitLift, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := unitLift_10 E u
  have h11 : ((unitLift E u).1 : Matrix (Fin 2) (Fin 2) F) 1 1 = (d : F) := by
    simp [unitLift, d, diagGLF, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  ext w
  have hσ1 : UpperHalfPlane.σ (toGLReal w (unitLift E u).1) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos (E.hΓ_pos (unitLift E u).2) w)]
  have hu_pos : 0 < realEmb w ((u.1 : 𝓞 F) : F) :=
    NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp (hU u.2))
      w (IsTotallyReal.isReal w)
  have hdiag : toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1) 1) =
      TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
  have hdet2 : 0 < ((toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1) 1)).det : ℝ) := by
    rw [hdiag]; simp; exact hu_pos
  have hdw : (realEmb w (d : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr d.ne_zero)
  change ((toGLReal w (unitLift E u).1 • z w : UpperHalfPlane) : ℂ) =
    ((toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1) 1) • z w : UpperHalfPlane) : ℂ)
  rw [UpperHalfPlane.coe_smul, hσ1, ContinuousAlgEquiv.refl_apply,
    UpperHalfPlane.coe_smul_of_det_pos hdet2, hdiag]
  have hnum : UpperHalfPlane.num (toGLReal w (unitLift E u).1) (z w) =
      (realEmb w (d : F) : ℂ) * (realEmb w ((u.1 : 𝓞 F) : F) : ℂ) * (z w : ℂ) := by
    simp [UpperHalfPlane.num, toGLReal, h00, h01, map_mul]
  have hden : UpperHalfPlane.denom (toGLReal w (unitLift E u).1) (z w) = (realEmb w (d : F) : ℂ) := by
    simp [UpperHalfPlane.denom, toGLReal, h10, h11]
  rw [hnum, hden]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  field_simp [hdw]

/-- Convergent Fourier `q`-series of any holomorphic, `dualFracUnitM M_hi`-periodic, bounded function. -/
lemma isConvergentQSeries_of_fourier {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ) (hper : IsPeriodic (dualFracUnitM M_hi) φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    IsConvergentQSeries (⟨fun ν : PosSupport M_hi ↦ fourierCoeff (dualFracUnitM M_hi) φ ν.1⟩ :
      FormalQSeries F M_hi ℂ) φ := fun τ ↦ by
  let I := dualFracUnitM M_hi
  have hsum_full := hasSum_fourier_of_isBigO hhol hper hbdd τ
  let ι : PosSupport M_hi → {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun ν ↦ ⟨ν.1, (dualFracUnitM_dual_eq M_hi).symm ▸ ν.2.1⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val (p := fun x : F ↦
      x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F))) hab)
  have hzero : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range ι → fourierCoeff I φ b.1 * eF b.1 τ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · rw [h0, zero_mul]
    · have htp := fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd h0
      exact absurd ⟨⟨b.1, (dualFracUnitM_dual_eq M_hi) ▸ b.2, htp⟩, Subtype.ext rfl⟩ hb
  have hsum : HasSum (fun ν : PosSupport M_hi ↦ fourierCoeff I φ ν.1 * eF ν.1 τ) (φ τ) :=
    (Function.Injective.hasSum_iff hι_inj hzero).mpr hsum_full
  have hre : Summable fun ν : PosSupport M_hi ↦ |(fourierCoeff I φ ν.1 * eF ν.1 τ).re| :=
    (Complex.reCLM.summable hsum.summable).abs
  have him : Summable fun ν : PosSupport M_hi ↦ |(fourierCoeff I φ ν.1 * eF ν.1 τ).im| :=
    (Complex.imCLM.summable hsum.summable).abs
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ Complex.norm_le_abs_re_add_abs_im _) (hre.add him), hsum⟩

/-- Every even-weight classical modular form for `Γ` has its Fourier expansion in `FormalRingQ0Lat ... ℂ`. -/
def classicalModularFormQSeries (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {φ : HilbertHalfSpace F → ℂ} (hφ : ClassicalModularForm Γ k φ) :
    FormalRingQ0Lat L M_hi hL U hU hUL ℂ := by
  let I := dualFracUnitM M_hi
  have hper : IsPeriodic I φ := isPeriodic_dualFracUnitM_of_mod E hφ.2.1
  have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    simpa [slash, automorphyFactor, detNormFactor] using hφ.2.2 1 (one_mem (GL2Plus F))
  let q : FormalQSeries F M_hi ℂ := ⟨fun ν ↦ fourierCoeff I φ ν.1⟩
  have hconv : IsConvergentQSeries q φ := isConvergentQSeries_of_fourier hφ.1 hper hbdd
  refine ⟨⟨q, ?_⟩, ?_⟩
  · intro u
    apply FormalQSeries.ext; ext ν
    have hinv : ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹.1) 1 • z) = φ z := fun z ↦ by
      have h1 := congrFun (hφ.2.1 _ (unitLift E u⁻¹).2) z
      obtain ⟨hact, haut⟩ := unitLift_act_and_aut E hk u⁻¹ z
      unfold slash at h1
      rwa [haut, one_mul, hact] at h1
    change fourierCoeff I φ (((u⁻¹.1 : 𝓞 F) : F) * ν.1) = fourierCoeff I φ ν.1
    exact fourierCoeff_unit_mul hφ.1 hper (hU u⁻¹.2) hinv ν.1
  · intro ν hν_notL
    by_contra hν_ne
    apply hν_notL
    refine E.hΓ₀_exact ν.1 ν.2.1 fun γ hγ h10 h0011 ↦ ?_
    let a : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
    let b : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
    have ha0 : a ≠ 0 := fun h0 ↦ γ.det.ne_zero <| by
      dsimp only [a] at h0
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0011, h0, h10]; ring
    have htr_inv : ∀ z : HilbertHalfSpace F, φ (addReal (b / a) z) = φ z := fun z ↦ by
      have hact : γ • z = addReal (b / a) z := by
        ext w
        have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
          rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos (E.hΓ_pos hγ) w)]
        change ((toGLReal w γ • z w : UpperHalfPlane) : ℂ) = (realEmb w (b / a) : ℂ) + (z w : ℂ)
        rw [UpperHalfPlane.coe_smul, hσ, ContinuousAlgEquiv.refl_apply]
        have haw : (realEmb w a : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr ha0)
        have hnum : UpperHalfPlane.num (toGLReal w γ) (z w) =
            (realEmb w a : ℂ) * (z w : ℂ) + (realEmb w b : ℂ) := by
          simp [UpperHalfPlane.num, toGLReal, h0011, a, b]
        have hden : UpperHalfPlane.denom (toGLReal w γ) (z w) = (realEmb w a : ℂ) := by
          simp [UpperHalfPlane.denom, toGLReal, h10, a]
        rw [hnum, hden, map_div₀, Complex.ofReal_div]; field_simp [haw]; ring
      have h1 := congrFun (hφ.2.1 γ hγ) z
      unfold slash at h1
      rwa [automorphyFactor_eq_one_of_diag_eq hk h10 h0011 z, one_mul, hact] at h1
    let q_sh : FormalQSeries F M_hi ℂ :=
      ⟨fun μ ↦ Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (μ.1 * (b / a)) : ℚ) : ℂ)) * q.coeff μ⟩
    have hconv_sh : IsConvergentQSeries q_sh φ := fun z ↦ by
      have hterm (μ : PosSupport M_hi) :
          q_sh.coeff μ * eF μ.1 z = q.coeff μ * eF μ.1 (addReal (b / a) z) := by
        dsimp only [q_sh]
        have heF_sh : eF μ.1 (addReal (b / a) z) =
            Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (μ.1 * (b / a)) : ℚ) : ℂ)) * eF μ.1 z := by
          unfold eF addReal
          rw [← Complex.exp_add, ← mul_add, trace_eq_sum_realEmb]
          congr 2; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ by simp [UpperHalfPlane.coe_vadd, map_mul, mul_add]
        rw [heF_sh]; ring
      simp_rw [hterm]
      rw [← htr_inv z]
      exact hconv (addReal (b / a) z)
    have hdiff0 : q_sh - q = 0 :=
      formalQSeries_eq_zero_of_isConvergentQSeries_zero (by
        simpa [sub_self] using hconv_sh.sub hconv)
    have hcoeff_eq : q_sh.coeff ν = q.coeff ν :=
      sub_eq_zero.mp (congrArg (fun f : FormalQSeries F M_hi ℂ ↦ f.coeff ν) hdiff0)
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (ν.1 * (b / a)) : ℚ) : ℂ)) = 1 :=
      mul_right_cancel₀ hν_ne (hcoeff_eq.trans (one_mul _).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : ((Algebra.trace ℚ F (ν.1 * (b / a)) : ℚ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      rw [hm]; ring
    refine ⟨m, ?_⟩
    exact_mod_cast hC

lemma classicalModularFormQSeries_isConvergent (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {φ : HilbertHalfSpace F → ℂ} (hφ : ClassicalModularForm Γ k φ) :
    IsConvergentQSeries (classicalModularFormQSeries E hk hφ).1.1 φ :=
  isConvergentQSeries_of_fourier hφ.1 (isPeriodic_dualFracUnitM_of_mod E hφ.2.1)
    (by simpa [slash, automorphyFactor, detNormFactor] using hφ.2.2 1 (one_mem (GL2Plus F)))

end WithStabilizer

end ClassicalModularQSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
