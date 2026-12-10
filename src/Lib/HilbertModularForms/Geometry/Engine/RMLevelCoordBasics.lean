module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMThetaBasis
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Basic Properties of the Level-`r² n` RM Theta Coordinates `rmLevelThetaCoord`

The coordinates `θ_s = rmLevelThetaCoord P e n r τ s` (`s : RMLevelIndex P e (r² n)`) are nonzero
entire theta functions of type `(rmLattice P τ, rmAutomorphyForm e (r² n) τ, rmMultiplier e (r² n) τ)`,
and `θ_0 = rmLagTheta0` is moreover a theta function for the larger lattice
`rmRTorsionLattice = r⁻¹ · rmLattice` (the input of integral normal generation
`HasGoodReduction.normBall_pow_pow`).
-/

@[expose] public section

noncomputable section

open Complex NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmAutomorphyForm_smul_r (e : F) (n r : ℕ) (τ : HilbertHalfSpace F)
    (u v : RMComplexSpace F) :
    rmAutomorphyForm e n τ ((r : ℂ) • u) ((r : ℂ) • v) = rmAutomorphyForm e (r * r * n) τ u v := by
  simp only [rmAutomorphyForm_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_natCast]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma rmMultiplier_smul_r (e : F) (n r : ℕ) (τ : HilbertHalfSpace F)
    (u : RMComplexSpace F) :
    rmMultiplier e n τ ((r : ℂ) • u) = rmMultiplier e (r * r * n) τ u := by
  simp only [rmMultiplier]; congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hx : rmCoordX τ w ((r : ℂ) • u) = (r : ℝ) * rmCoordX τ w u := by
    simp [rmCoordX, mul_div_assoc]
  have hy : rmCoordY τ w ((r : ℂ) • u) = (r : ℝ) * rmCoordY τ w u := by
    simp [rmCoordY, hx]; ring
  rw [hx, hy]; push_cast; ring

private lemma rmLagTheta0_thetaShift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} (hu : r • u ∈ rmLattice P τ) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLagTheta0 P e n r τ) =
      rmMultiplier e (r * r * n) τ u • rmLagTheta0 P e n r τ := by
  ext z; simp only [thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul, rmLagTheta0]
  rw [smul_add, Nat.cast_smul_eq_nsmul ℂ r u,
    rmThetaCoord_quasiperiodic P he.1 he.2.1 hn.pos.ne' τ 0 hu ((r : ℂ) • z),
    ← Nat.cast_smul_eq_nsmul ℂ r u, rmAutomorphyForm_smul_r, rmAutomorphyForm_smul_r,
    rmMultiplier_smul_r,
    show ∀ a b c : ℂ, Complex.exp (-a) * (b * Complex.exp a * c) =
      (Complex.exp (-a) * Complex.exp a) * (b * c) from fun _ _ _ ↦ by ring,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem rmLagTheta0_mem_rmThetaSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    rmLagTheta0 P e n r τ ∈ rmThetaSpace P e (r * r * n) τ := by
  have _ := hr
  refine ⟨(rmThetaCoord_differentiable P he.2.1 hn.pos.ne' τ 0).comp
      (differentiable_id.const_smul (r : ℂ)), fun l hl z ↦ ?_⟩
  have hz := congrFun (rmLagTheta0_thetaShift P he hn τ
    (by simpa [natCast_zsmul] using (rmLattice P τ).smul_mem (r : ℤ) hl)) z
  rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at hz
  simpa [mul_left_comm, mul_assoc] using hz

theorem rmLagTheta0_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    rmLagTheta0 P e n r τ ≠ 0 := by
  intro h
  apply rmThetaCoord_ne_zero P he.2.1 hn.pos.ne' τ 0
  ext w
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  simpa [rmLagTheta0, smul_smul, mul_inv_cancel₀ hr0] using congrFun h ((r : ℂ)⁻¹ • w)

theorem rmLevelThetaCoord_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) :
    rmLevelThetaCoord P e n r τ 0 = rmLagTheta0 P e n r τ := by
  simp [rmLevelThetaCoord, rmLevelLift_zero, thetaShift_zero, rmRescaledMult, rmMultiplier,
    rmCoordX, rmCoordY]

theorem rmLevelThetaCoord_mem_rmThetaSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) :
    rmLevelThetaCoord P e n r τ s ∈ rmThetaSpace P e (r * r * n) τ := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ
  exact (rmThetaSpace P e (r * r * n) τ).smul_mem _
    (hAH.thetaShift_mem_of_mem_dualLattice (rmLevelLift_mem_rmDualLattice P he hN0 τ s)
      (rmLagTheta0_mem_rmThetaSpace P he hn hr τ))

theorem rmLevelThetaCoord_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) :
    rmLevelThetaCoord P e n r τ s ≠ 0 := by
  intro h
  apply rmLagTheta0_ne_zero P he hn hr τ
  ext z
  have hne : (rmRescaledMult P e n r τ (rmLevelLift P e (r * r * n) τ s))⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hz := congrFun h (z - rmLevelLift P e (r * r * n) τ s)
  simp only [rmLevelThetaCoord, Pi.smul_apply, smul_eq_mul, thetaShift_apply_apply, Pi.zero_apply,
    sub_add_cancel] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)).resolve_left (Complex.exp_ne_zero _)

theorem rmLevelThetaCoord_differentiable (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) :
    Differentiable ℂ (rmLevelThetaCoord P e n r τ s) :=
  differentiable_of_mem_thetaSpace (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s)

theorem rmLattice_le_rmRTorsionLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    rmLattice P τ ≤ rmRTorsionLattice P e n r τ := by
  have _ := hn; have _ := hr
  exact fun _ hl ↦ ⟨(rmIsAppellHumbert P he.1 (r * r * n) τ).le_dualLattice hl,
    by simpa [natCast_zsmul] using (rmLattice P τ).smul_mem (r : ℤ) hl⟩

theorem mem_rmRTorsionLattice_of_nsmul_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} (hu : r • u ∈ rmLattice P τ) :
    u ∈ rmRTorsionLattice P e n r τ := by
  have _ := hn; have _ := hr
  refine ⟨fun l hl ↦ ?_, hu⟩
  obtain ⟨k, hk⟩ := (rmIsAppellHumbert P he.1 1 τ).le_dualLattice hu l hl
  have hscale (m : ℕ) (a b : RMComplexSpace F) :
      (rmAutomorphyForm e m τ).riemannForm a b = (m : ℝ) * (rmAutomorphyForm e 1 τ).riemannForm a b := by
    simp only [riemannForm_def, rmAutomorphyForm_apply, Nat.cast_one, mul_one,
      ← Finset.sum_sub_distrib, Complex.im_sum]
    rw [mul_div_assoc']; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show ((Real.pi * (m : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (a w) * b w -
        ((Real.pi * (m : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (b w) * a w =
      (m : ℝ) • (((Real.pi * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (a w) * b w -
        ((Real.pi * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (b w) * a w)
      by rw [Complex.real_smul]; push_cast; ring, Complex.smul_im, smul_eq_mul]
  refine ⟨(r * n : ℤ) * k, ?_⟩
  rw [hscale (r * r * n),
    show ((r * r * n : ℕ) : ℝ) * (rmAutomorphyForm e 1 τ).riemannForm u l =
      ((r * n : ℤ) : ℝ) * (rmAutomorphyForm e 1 τ).riemannForm (r • u) l
      by rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]; push_cast; ring, hk]
  push_cast; ring

theorem isFullRankLattice_rmRTorsionLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    IsFullRankLattice (rmRTorsionLattice P e n r τ) := by
  have hL_le := rmLattice_le_rmRTorsionLattice P he hn hr τ
  have h_disc : DiscreteTopology (rmRTorsionLattice P e n r τ) := by
    have := rmLattice_discrete P τ
    refine discreteTopology_iff_isOpen_singleton_zero.mpr ?_
    let f : rmRTorsionLattice P e n r τ → rmLattice P τ :=
      fun u ↦ ⟨(r : ℝ) • u.1, by rw [Nat.cast_smul_eq_nsmul ℝ]; exact u.2.2⟩
    exact (by ext ⟨u, hu⟩; simp [f, hr.pos.ne'] : f ⁻¹' {0} = {0}) ▸
      (isOpen_discrete {0}).preimage
        (((continuous_const_smul (r : ℝ)).comp continuous_subtypeVal).subtype_mk _)
  have h_lat : IsZLattice ℝ (rmRTorsionLattice P e n r τ) :=
    ⟨top_le_iff.mp ((rmLattice_isZLattice P τ).span_top.symm.trans_le (Submodule.span_mono hL_le))⟩
  exact {}

theorem isAppellHumbert_rmRTorsionLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    IsAppellHumbert (L := rmRTorsionLattice P e n r τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) := by
  have _ := hn; have _ := hr
  exact ⟨rmAutomorphyForm_re_symm e (r * r * n) τ,
   fun l _ ↦ by
     simp only [rmMultiplier, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
       mul_right_comm _ Complex.I, Complex.norm_exp_ofReal_mul_I],
   fun l hl m hm ↦ by
     have hsc := rmMultiplier_semicharacter P he.1 n τ (r • l) hl.2 (r • m) hm.2
     rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℂ r, ← Nat.cast_smul_eq_nsmul ℂ r,
       ← Nat.cast_smul_eq_nsmul ℂ r, rmMultiplier_smul_r, rmMultiplier_smul_r,
       rmMultiplier_smul_r] at hsc
     simpa only [riemannForm_def, ← Nat.cast_smul_eq_nsmul ℂ r, rmAutomorphyForm_smul_r] using hsc⟩

theorem rmLagTheta0_mem_thetaSpace_rmRTorsionLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) :
    rmLagTheta0 P e n r τ ∈
      ((rmAutomorphyForm e (r * r * n) τ : RealComplexForm (RMComplexSpace F)) :
        LatticeForm (rmRTorsionLattice P e n r τ)).thetaSpace
          (L := rmRTorsionLattice P e n r τ) (rmMultiplier e (r * r * n) τ) := by
  have _ := hr
  refine ⟨(rmThetaCoord_differentiable P he.2.1 hn.pos.ne' τ 0).comp
      (differentiable_id.const_smul (r : ℂ)), fun l hl z ↦ ?_⟩
  have hz := congrFun (rmLagTheta0_thetaShift P he hn τ hl.2) z
  rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at hz
  simpa [mul_left_comm, mul_assoc] using hz

theorem rmIsAmpleType_level (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    IsAmpleType (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) :=
  rmIsAmpleType P he.1 he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') τ

end Lib.HilbertModularForms.Geometry.Engine
