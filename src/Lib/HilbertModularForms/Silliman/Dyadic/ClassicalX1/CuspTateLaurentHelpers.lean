module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open Complex Filter Topology TauCeti

section TateNormalFormPoly

def tnfPsi2 {R : Type*} [Ring R] (x y : R) : R := 2 * y + x

def tnfPsi3 {R : Type*} [Ring R] (a₄ a₆ x : R) : R :=
  3 * x ^ 4 + x ^ 3 + 6 * a₄ * x ^ 2 + 12 * a₆ * x + (a₆ - a₄ ^ 2)

def tnfA {R : Type*} [Field R] (a₄ a₆ x y : R) : R :=
  tnfPsi3 a₄ a₆ x * (tnfPsi2 x y)⁻¹ ^ 3 *
    (1 + 2 * ((a₄ + 3 * x ^ 2 - y) * (tnfPsi2 x y)⁻¹))

def tnfB {R : Type*} [Field R] (a₄ a₆ x y : R) : R :=
  tnfPsi3 a₄ a₆ x ^ 3 * (tnfPsi2 x y)⁻¹ ^ 8

lemma tateNormalFormCoeffs_of_tateType {F : Type*} [Field F] (W : WeierstrassCurve F)
    (ha1 : W.a₁ = 1) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    ({ curve := W, point := WeierstrassCurve.Affine.Point.some x y h } :
        PointedWeierstrassCurve F).tateNormalFormCoeffs =
      (tnfA W.a₄ W.a₆ x y, tnfB W.a₄ W.a₆ x y) := by
  rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
  have hb2 : W.b₂ = 1 := by simp [WeierstrassCurve.b₂, ha1, ha2]
  have hb4 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, ha1, ha3]
  have hb6 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, ha3]
  have hb8 : W.b₈ = W.a₆ - W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, ha1, ha2, ha3]
  have hpsi3 : Polynomial.eval x W.Ψ₃ = tnfPsi3 W.a₄ W.a₆ x := by
    rw [WeierstrassCurve.eval_Ψ₃, hb2, hb4, hb6, hb8]
    simp only [tnfPsi3]
    ring
  have hpsi2 : Polynomial.evalEval x y W.ψ₂ = tnfPsi2 x y := by
    rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY, ha1, ha3]
    simp only [tnfPsi2]
    ring
  simp only [tnfA, tnfB, hpsi3, hpsi2, ha1, ha2]
  ext <;> ring

lemma map_tnfA {F K : Type*} [Field F] [Field K] (φ : F →+* K) (a₄ a₆ x y : F) :
    φ (tnfA a₄ a₆ x y) = tnfA (φ a₄) (φ a₆) (φ x) (φ y) := by
  simp only [tnfA, tnfPsi3, tnfPsi2, map_add, map_sub, map_mul, map_pow, map_inv₀, map_one,
    map_ofNat]

lemma map_tnfB {F K : Type*} [Field F] [Field K] (φ : F →+* K) (a₄ a₆ x y : F) :
    φ (tnfB a₄ a₆ x y) = tnfB (φ a₄) (φ a₆) (φ x) (φ y) := by
  simp only [tnfB, tnfPsi3, tnfPsi2, map_add, map_sub, map_mul, map_pow, map_inv₀, map_ofNat]

end TateNormalFormPoly

section MeromorphicLaurent

lemma meromorphicAt_cuspFunction_of_analyticOnNhd {h m : ℕ} (hh : 0 < h) (hm : m ≠ 0)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    {f : UpperHalfPlane → ℂ} (hf : ∀ z : UpperHalfPlane, f z = F (Function.Periodic.qParam ↑h ↑z)) :
    MeromorphicAt (UpperHalfPlane.cuspFunction ↑(m * h) f) 0 := by
  have hmh_pos : (0 : ℝ) < ↑(m * h) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) hh)
  have h_eq : UpperHalfPlane.cuspFunction ↑(m * h) f =ᶠ[𝓝[≠] 0] fun q : ℂ ↦ F (q ^ m) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
      self_mem_nhdsWithin] with q hq1 hq0
    rw [Metric.mem_ball, dist_zero_right] at hq1
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hmh_pos hq1 hq0
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0, UpperHalfPlane.ofComplex_apply_of_im_pos him,
      hf]
    congr 1
    have hqpow : Function.Periodic.qParam (↑h) (Function.Periodic.invQParam ↑(m * h) q) =
        (Function.Periodic.qParam ↑(m * h) (Function.Periodic.invQParam ↑(m * h) q)) ^ m := by
      simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      field_simp [hh0, hm0]
    rw [hqpow, Function.Periodic.qParam_right_inv hmh_pos.ne' hq0]
  have hp : AnalyticAt ℂ (fun q : ℂ ↦ q ^ m) 0 := analyticAt_id.pow m
  have hF0 : AnalyticAt ℂ F ((fun q : ℂ ↦ q ^ m) 0) :=
    hF _ (by dsimp only; rw [zero_pow hm]; exact Metric.mem_ball_self zero_lt_one)
  have hcomp : AnalyticAt ℂ (F ∘ fun q : ℂ ↦ q ^ m) 0 :=
    AnalyticAt.comp (f := fun q : ℂ ↦ q ^ m) (x := (0 : ℂ)) hF0 hp
  exact hcomp.meromorphicAt.congr h_eq.symm

private lemma meromorphicAt_const_cusp {h : ℝ} (c : ℂ) :
    MeromorphicAt (UpperHalfPlane.cuspFunction h fun _ ↦ c) 0 := by
  rw [UpperHalfPlane.cuspFunction_const]; exact analyticAt_const.meromorphicAt

private lemma meromorphicAt_tnfPsi2 {h : ℝ} {fx fy : UpperHalfPlane → ℂ}
    (hx : MeromorphicAt (UpperHalfPlane.cuspFunction h fx) 0)
    (hy : MeromorphicAt (UpperHalfPlane.cuspFunction h fy) 0) :
    MeromorphicAt (UpperHalfPlane.cuspFunction h (fun z ↦ tnfPsi2 (fx z) (fy z))) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_add
    (UpperHalfPlane.meromorphicAt_cuspFunction_mul (meromorphicAt_const_cusp 2) hy) hx

private lemma meromorphicAt_tnfPsi3 {h : ℝ} {fa₄ fa₆ fx : UpperHalfPlane → ℂ}
    (ha₄ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₄) 0)
    (ha₆ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₆) 0)
    (hx : MeromorphicAt (UpperHalfPlane.cuspFunction h fx) 0) :
    MeromorphicAt (UpperHalfPlane.cuspFunction h (fun z ↦ tnfPsi3 (fa₄ z) (fa₆ z) (fx z))) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_add
    (UpperHalfPlane.meromorphicAt_cuspFunction_add
      (UpperHalfPlane.meromorphicAt_cuspFunction_add
        (UpperHalfPlane.meromorphicAt_cuspFunction_add
          (UpperHalfPlane.meromorphicAt_cuspFunction_mul (meromorphicAt_const_cusp 3)
            (UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 4))
          (UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 3))
        (UpperHalfPlane.meromorphicAt_cuspFunction_mul
          (UpperHalfPlane.meromorphicAt_cuspFunction_mul (meromorphicAt_const_cusp 6) ha₄)
          (UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 2)))
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (UpperHalfPlane.meromorphicAt_cuspFunction_mul (meromorphicAt_const_cusp 12) ha₆) hx))
    (UpperHalfPlane.meromorphicAt_cuspFunction_sub ha₆
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow ha₄ 2))

private lemma laurentQExpansion_tnfPsi2 {h : ℝ} {fx fy : UpperHalfPlane → ℂ}
    (hx : MeromorphicAt (UpperHalfPlane.cuspFunction h fx) 0)
    (hy : MeromorphicAt (UpperHalfPlane.cuspFunction h fy) 0) :
    UpperHalfPlane.laurentQExpansion h (fun z ↦ tnfPsi2 (fx z) (fy z)) =
      tnfPsi2 (UpperHalfPlane.laurentQExpansion h fx) (UpperHalfPlane.laurentQExpansion h fy) := by
  change UpperHalfPlane.laurentQExpansion h ((fun _ ↦ (2 : ℂ)) * fy + fx) = _
  rw [UpperHalfPlane.laurentQExpansion_add
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul (meromorphicAt_const_cusp 2) hy) hx,
    UpperHalfPlane.laurentQExpansion_mul (meromorphicAt_const_cusp 2) hy,
    UpperHalfPlane.laurentQExpansion_const]
  simp only [tnfPsi2, map_ofNat]

private lemma laurentQExpansion_tnfPsi3 {h : ℝ} {fa₄ fa₆ fx : UpperHalfPlane → ℂ}
    (ha₄ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₄) 0)
    (ha₆ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₆) 0)
    (hx : MeromorphicAt (UpperHalfPlane.cuspFunction h fx) 0) :
    UpperHalfPlane.laurentQExpansion h (fun z ↦ tnfPsi3 (fa₄ z) (fa₆ z) (fx z)) =
      tnfPsi3 (UpperHalfPlane.laurentQExpansion h fa₄) (UpperHalfPlane.laurentQExpansion h fa₆)
        (UpperHalfPlane.laurentQExpansion h fx) := by
  have hc := @meromorphicAt_const_cusp h
  have hx2 := UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 2
  have hx3 := UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 3
  have hx4 := UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 4
  have h6a := UpperHalfPlane.meromorphicAt_cuspFunction_mul (hc 6) ha₄
  have h12a := UpperHalfPlane.meromorphicAt_cuspFunction_mul (hc 12) ha₆
  have h3x4 := UpperHalfPlane.meromorphicAt_cuspFunction_mul (hc 3) hx4
  have h6ax2 := UpperHalfPlane.meromorphicAt_cuspFunction_mul h6a hx2
  have h12ax := UpperHalfPlane.meromorphicAt_cuspFunction_mul h12a hx
  have ha4_2 := UpperHalfPlane.meromorphicAt_cuspFunction_pow ha₄ 2
  change UpperHalfPlane.laurentQExpansion h
      (((fun _ ↦ (3 : ℂ)) * fx ^ 4 + fx ^ 3 + (fun _ ↦ (6 : ℂ)) * fa₄ * fx ^ 2 +
        (fun _ ↦ (12 : ℂ)) * fa₆ * fx) + (fa₆ - fa₄ ^ 2)) = _
  rw [UpperHalfPlane.laurentQExpansion_add
      (UpperHalfPlane.meromorphicAt_cuspFunction_add
        (UpperHalfPlane.meromorphicAt_cuspFunction_add
          (UpperHalfPlane.meromorphicAt_cuspFunction_add h3x4 hx3) h6ax2) h12ax)
      (UpperHalfPlane.meromorphicAt_cuspFunction_sub ha₆ ha4_2),
    UpperHalfPlane.laurentQExpansion_add
      (UpperHalfPlane.meromorphicAt_cuspFunction_add
        (UpperHalfPlane.meromorphicAt_cuspFunction_add h3x4 hx3) h6ax2) h12ax,
    UpperHalfPlane.laurentQExpansion_add
      (UpperHalfPlane.meromorphicAt_cuspFunction_add h3x4 hx3) h6ax2,
    UpperHalfPlane.laurentQExpansion_add h3x4 hx3,
    UpperHalfPlane.laurentQExpansion_mul (hc 3) hx4, UpperHalfPlane.laurentQExpansion_pow hx 4,
    UpperHalfPlane.laurentQExpansion_pow hx 3,
    UpperHalfPlane.laurentQExpansion_mul h6a hx2, UpperHalfPlane.laurentQExpansion_mul (hc 6) ha₄,
    UpperHalfPlane.laurentQExpansion_pow hx 2,
    UpperHalfPlane.laurentQExpansion_mul h12a hx, UpperHalfPlane.laurentQExpansion_mul (hc 12) ha₆,
    UpperHalfPlane.laurentQExpansion_sub ha₆ ha4_2, UpperHalfPlane.laurentQExpansion_pow ha₄ 2]
  simp only [tnfPsi3, UpperHalfPlane.laurentQExpansion_const, map_ofNat]

lemma laurentQExpansion_tnfA {h : ℝ} {fa₄ fa₆ fx fy : UpperHalfPlane → ℂ}
    (ha₄ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₄) 0)
    (ha₆ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₆) 0)
    (hx : MeromorphicAt (UpperHalfPlane.cuspFunction h fx) 0)
    (hy : MeromorphicAt (UpperHalfPlane.cuspFunction h fy) 0) :
    UpperHalfPlane.laurentQExpansion h (fun z ↦ tnfA (fa₄ z) (fa₆ z) (fx z) (fy z)) =
      tnfA (UpperHalfPlane.laurentQExpansion h fa₄) (UpperHalfPlane.laurentQExpansion h fa₆)
        (UpperHalfPlane.laurentQExpansion h fx) (UpperHalfPlane.laurentQExpansion h fy) := by
  have hc := @meromorphicAt_const_cusp h
  have hpsi2 := meromorphicAt_tnfPsi2 hx hy
  have hpsi2_inv := UpperHalfPlane.meromorphicAt_cuspFunction_inv hpsi2
  have hpsi2_inv3 := UpperHalfPlane.meromorphicAt_cuspFunction_pow hpsi2_inv 3
  have hx2 := UpperHalfPlane.meromorphicAt_cuspFunction_pow hx 2
  have hpsi3 := meromorphicAt_tnfPsi3 ha₄ ha₆ hx
  have h3x2 := UpperHalfPlane.meromorphicAt_cuspFunction_mul (hc 3) hx2
  have hlin := UpperHalfPlane.meromorphicAt_cuspFunction_sub
    (UpperHalfPlane.meromorphicAt_cuspFunction_add ha₄ h3x2) hy
  have hprod := UpperHalfPlane.meromorphicAt_cuspFunction_mul hlin hpsi2_inv
  have hfac := UpperHalfPlane.meromorphicAt_cuspFunction_add (hc 1)
    (UpperHalfPlane.meromorphicAt_cuspFunction_mul (hc 2) hprod)
  change UpperHalfPlane.laurentQExpansion h
      ((fun z ↦ tnfPsi3 (fa₄ z) (fa₆ z) (fx z)) *
        ((fun z ↦ tnfPsi2 (fx z) (fy z))⁻¹ ^ 3) *
        ((fun _ ↦ (1 : ℂ)) + (fun _ ↦ (2 : ℂ)) *
          ((fa₄ + (fun _ ↦ (3 : ℂ)) * fx ^ 2 - fy) * (fun z ↦ tnfPsi2 (fx z) (fy z))⁻¹))) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul hpsi3 hpsi2_inv3) hfac,
    UpperHalfPlane.laurentQExpansion_mul hpsi3 hpsi2_inv3,
    UpperHalfPlane.laurentQExpansion_pow hpsi2_inv 3,
    UpperHalfPlane.laurentQExpansion_inv hpsi2,
    UpperHalfPlane.laurentQExpansion_add (hc 1)
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul (hc 2) hprod),
    UpperHalfPlane.laurentQExpansion_mul (hc 2) hprod,
    UpperHalfPlane.laurentQExpansion_mul hlin hpsi2_inv,
    UpperHalfPlane.laurentQExpansion_inv hpsi2,
    UpperHalfPlane.laurentQExpansion_sub (UpperHalfPlane.meromorphicAt_cuspFunction_add ha₄ h3x2) hy,
    UpperHalfPlane.laurentQExpansion_add ha₄ h3x2,
    UpperHalfPlane.laurentQExpansion_mul (hc 3) hx2,
    UpperHalfPlane.laurentQExpansion_pow hx 2,
    laurentQExpansion_tnfPsi3 ha₄ ha₆ hx, laurentQExpansion_tnfPsi2 hx hy]
  simp only [tnfA, UpperHalfPlane.laurentQExpansion_const, map_one, map_ofNat]

lemma laurentQExpansion_tnfB {h : ℝ} {fa₄ fa₆ fx fy : UpperHalfPlane → ℂ}
    (ha₄ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₄) 0)
    (ha₆ : MeromorphicAt (UpperHalfPlane.cuspFunction h fa₆) 0)
    (hx : MeromorphicAt (UpperHalfPlane.cuspFunction h fx) 0)
    (hy : MeromorphicAt (UpperHalfPlane.cuspFunction h fy) 0) :
    UpperHalfPlane.laurentQExpansion h (fun z ↦ tnfB (fa₄ z) (fa₆ z) (fx z) (fy z)) =
      tnfB (UpperHalfPlane.laurentQExpansion h fa₄) (UpperHalfPlane.laurentQExpansion h fa₆)
        (UpperHalfPlane.laurentQExpansion h fx) (UpperHalfPlane.laurentQExpansion h fy) := by
  have hpsi2 := meromorphicAt_tnfPsi2 hx hy
  have hpsi2_inv := UpperHalfPlane.meromorphicAt_cuspFunction_inv hpsi2
  have hpsi3 := meromorphicAt_tnfPsi3 ha₄ ha₆ hx
  change UpperHalfPlane.laurentQExpansion h
      (((fun z ↦ tnfPsi3 (fa₄ z) (fa₆ z) (fx z)) ^ 3) *
        ((fun z ↦ tnfPsi2 (fx z) (fy z))⁻¹ ^ 8)) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hpsi3 3)
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hpsi2_inv 8),
    UpperHalfPlane.laurentQExpansion_pow hpsi3 3,
    UpperHalfPlane.laurentQExpansion_pow hpsi2_inv 8,
    UpperHalfPlane.laurentQExpansion_inv hpsi2,
    laurentQExpansion_tnfPsi3 ha₄ ha₆ hx, laurentQExpansion_tnfPsi2 hx hy]
  rfl

end MeromorphicLaurent

end Lib.HilbertModularForms.Geometry.Classical.X1
