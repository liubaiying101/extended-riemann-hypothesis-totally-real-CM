module

public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaLattice
public import Lib.Shimura.GoodReduction.TorsionSizes

/-!
# Complex `P`-polarized RM abelian tori: Appell–Humbert data and ample types

Constructs the Hermitian automorphy form `rmAutomorphyForm e n τ`, the explicit symmetric
multiplier `rmMultiplier e n τ` (`χ(x τ + y) = exp(π i n Tr(e x y))`, zero `CMBase`/`β`/`HasPadding`),
and proves the Appell–Humbert, positivity, and ample-type properties connecting to
`Lib.Shimura.ComplexTheta` and `Lib.Shimura.ThetaNormality.NormalGeneration`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.RMModuli

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Hermitian automorphy form `B_{e, n, τ}(u, v) = ∑_w (π n e_w / Im τ_w) ū_w v_w` on `V_F`. -/
def rmAutomorphyForm (e : F) (n : ℕ) (τ : HilbertHalfSpace F) :
    RealComplexForm (RMComplexSpace F) :=
  ∑ w : InfinitePlace F,
    let c : ℂ := ((Real.pi * (n : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ)
    let conjEval : RMComplexSpace F →L[ℝ] ℂ :=
      Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) w)
    let mulRight : ℂ →L[ℝ] (RMComplexSpace F →L[ℂ] ℂ) :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.proj (R := ℂ) w)).restrictScalars ℝ
    (c • mulRight).comp conjEval

/-- Symmetric Appell–Humbert multiplier `χ(z) = exp(π i ∑_w n e_w x_w(z) y_w(z))` on `V_F`. -/
def rmMultiplier (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (z : RMComplexSpace F) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e * rmCoordX τ w z * rmCoordY τ w z : ℝ) : ℂ))

/-- The dual lattice of `rmLattice P τ` for `rmAutomorphyForm e n τ`. -/
abbrev rmDualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) : Submodule ℤ (RMComplexSpace F) :=
  @RealComplexForm.dualLattice (RMComplexSpace F) _ (rmLattice P τ) (rmAutomorphyForm e n τ)

/-- Dual-lattice torsion quotient `B.dualLattice / L_{P, τ}` for `B = rmAutomorphyForm e n τ`. -/
abbrev rmDualTorsion (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) : Type :=
  rmDualLattice P e n τ ⧸ ((rmLattice P τ).submoduleOf (rmDualLattice P e n τ)).toAddSubgroup

/-- The complex theta space `thetaSpace` attached to `(rmLattice P τ, rmAutomorphyForm e n τ, rmMultiplier e n τ)`. -/
abbrev rmThetaSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) : Submodule ℂ (RMComplexSpace F → ℂ) :=
  @RealComplexForm.thetaSpace (RMComplexSpace F) _ (rmLattice P τ)
    (rmMultiplier e n τ) (rmAutomorphyForm e n τ)

/-- Explicit evaluation formula for `rmAutomorphyForm e n τ`. -/
theorem rmAutomorphyForm_apply (e : F) (n : ℕ) (τ : HilbertHalfSpace F)
    (u v : RMComplexSpace F) :
    rmAutomorphyForm e n τ u v =
      ∑ w : InfinitePlace F,
        ((Real.pi * (n : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (u w) * v w := by
  simp only [rmAutomorphyForm, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by change _ * (starRingEnd ℂ (u w) * v w) = _; ring

/-- Riemann form of `rmAutomorphyForm e n τ` on period vectors:
`E(x, y) = n · Tr_{F/ℚ}(e · (x₁ y₀ - x₀ y₁))`. -/
theorem rmAutomorphyForm_riemannForm_periodMap
    (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (x y : Fin 2 → F) :
    (rmAutomorphyForm e n τ).riemannForm (rmPeriodMap τ x) (rmPeriodMap τ y) =
      (n : ℝ) * (Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) : ℝ) := by
  rw [New.riemannForm_def, rmAutomorphyForm_apply, rmAutomorphyForm_apply]
  have him_term (w : InfinitePlace F) :
      ((starRingEnd ℂ (rmPeriodMap τ x w) * rmPeriodMap τ y w -
          starRingEnd ℂ (rmPeriodMap τ y w) * rmPeriodMap τ x w).im) =
        2 * (realEmb w (x 1 * y 0 - x 0 * y 1)) * (τ w).im := by
    simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul,
      Complex.conj_ofReal, map_sub, Complex.sub_im, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, UpperHalfPlane.coe_im, zero_mul, add_zero, sub_zero]
    ring
  simp only [← Finset.sum_sub_distrib, Complex.im_sum]
  have hterm (w : InfinitePlace F) :
      (((Real.pi * (n : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (rmPeriodMap τ x w) * rmPeriodMap τ y w -
        ((Real.pi * (n : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (rmPeriodMap τ y w) * rmPeriodMap τ x w).im =
      (2 * Real.pi) * ((n : ℝ) * realEmb w (e * (x 1 * y 0 - x 0 * y 1))) := by
    simp only [mul_assoc, ← mul_sub, Complex.im_ofReal_mul, him_term, map_mul, map_sub]
    field_simp [(τ w).im_pos.ne']
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ (by positivity), sum_realEmb_eq_trace]

/-- Real-part symmetry of `rmAutomorphyForm e n τ`. -/
theorem rmAutomorphyForm_re_symm (e : F) (n : ℕ) (τ : HilbertHalfSpace F)
    (u v : RMComplexSpace F) :
    (rmAutomorphyForm e n τ u v).re = (rmAutomorphyForm e n τ v u).re := by
  simp only [rmAutomorphyForm_apply, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg _ ?_
  rw [← Complex.conj_re (starRingEnd ℂ (u w) * v w), map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

/-- Unit modulus of `rmMultiplier e n τ` on `rmLattice P τ`. -/
theorem rmMultiplier_norm_eq_one (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) :
    ∀ l ∈ rmLattice P τ, ‖rmMultiplier e n τ l‖ = 1 := fun _ _ ↦ by
  simp only [rmMultiplier, ← Complex.ofReal_sum, ← Complex.ofReal_mul, mul_right_comm _ Complex.I,
    Complex.norm_exp_ofReal_mul_I]

omit [NumberField.IsTotallyReal F] in
private theorem trace_mul_mem_int (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) {a b : F}
    (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) :
    ∃ k : ℤ, (Algebra.trace ℚ F (e * (a * b)) : ℝ) = k := by
  obtain ⟨k, hk⟩ := TauCeti.HilbertModular.exists_traceWedgeForm_eq_intCast he
    (mem_polarizationLattice (x := ![a, 0]).mpr ⟨ha, Submodule.zero_mem _⟩)
    (mem_polarizationLattice (x := ![0, b]).mpr ⟨Submodule.zero_mem _, hb⟩)
  exact ⟨k, by simp only [TauCeti.traceWedgeForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero] at hk; exact_mod_cast hk⟩

/-- Appell–Humbert semicharacter law for `rmMultiplier e n τ` on `rmLattice P τ`. -/
theorem rmMultiplier_semicharacter
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (n : ℕ) (τ : HilbertHalfSpace F) :
    ∀ l ∈ rmLattice P τ, ∀ m ∈ rmLattice P τ,
      rmMultiplier e n τ (l + m) =
        rmMultiplier e n τ l * rmMultiplier e n τ m *
          Complex.exp (Real.pi * Complex.I * (rmAutomorphyForm e n τ).riemannForm m l) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_add, rmAutomorphyForm_riemannForm_periodMap]
  simp only [rmMultiplier, ← Complex.exp_add]
  obtain ⟨k, hk⟩ := trace_mul_mem_int P he (mem_polarizationLattice.mp hy).1
    (mem_polarizationLattice.mp hx).2
  have hsum :
      (∑ w : InfinitePlace F, (n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ (x + y)) *
          rmCoordY τ w (rmPeriodMap τ (x + y))) -
        (∑ w : InfinitePlace F, (n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ x) *
          rmCoordY τ w (rmPeriodMap τ x)) -
        (∑ w : InfinitePlace F, (n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ y) *
          rmCoordY τ w (rmPeriodMap τ y)) -
        (n : ℝ) * (Algebra.trace ℚ F (e * (y 1 * x 0 - y 0 * x 1)) : ℝ) =
      2 * ((n : ℝ) * (k : ℝ)) := by
    rw [← hk, ← sum_realEmb_eq_trace, ← sum_realEmb_eq_trace]
    simp_rw [(rmCoord_rmPeriodMap τ (x + y) _).1, (rmCoord_rmPeriodMap τ (x + y) _).2,
      (rmCoord_rmPeriodMap τ x _).1, (rmCoord_rmPeriodMap τ x _).2,
      (rmCoord_rmPeriodMap τ y _).1, (rmCoord_rmPeriodMap τ y _).2, Pi.add_apply]
    simp only [map_add, map_mul, map_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  push_cast at hsumC ⊢
  have hexp :
      Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℂ) * (realEmb w e : ℂ) *
          (rmCoordX τ w (rmPeriodMap τ (x + y)) : ℂ) * (rmCoordY τ w (rmPeriodMap τ (x + y)) : ℂ)) =
        Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℂ) * (realEmb w e : ℂ) *
            (rmCoordX τ w (rmPeriodMap τ x) : ℂ) * (rmCoordY τ w (rmPeriodMap τ x) : ℂ)) +
          Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℂ) * (realEmb w e : ℂ) *
            (rmCoordX τ w (rmPeriodMap τ y) : ℂ) * (rmCoordY τ w (rmPeriodMap τ y) : ℂ)) +
          Real.pi * Complex.I * ((n : ℂ) * (Algebra.trace ℚ F (e * (y 1 * x 0 - y 0 * x 1)) : ℂ)) +
          ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; linear_combination Real.pi * Complex.I * hsumC
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `rmMultiplier e n τ` has order dividing `2` on `rmLattice P τ`. -/
theorem rmMultiplier_sq_eq_one
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (n : ℕ) (τ : HilbertHalfSpace F) :
    ∀ l ∈ rmLattice P τ, rmMultiplier e n τ l ^ 2 = 1 := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := mem_polarizationLattice.mp hx
  obtain ⟨k, hk⟩ := trace_mul_mem_int P he hx'.1 hx'.2
  rw [rmMultiplier, ← Complex.exp_natCast_mul]
  have hsum :
      (∑ w : InfinitePlace F, (n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ x) *
          rmCoordY τ w (rmPeriodMap τ x)) = (n : ℝ) * (k : ℝ) := by
    rw [← hk, ← sum_realEmb_eq_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [(rmCoord_rmPeriodMap τ x w).1, (rmCoord_rmPeriodMap τ x w).2, map_mul, map_mul]; ring
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  push_cast at hsumC
  have hexp : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ x) *
        rmCoordY τ w (rmPeriodMap τ x) : ℝ) : ℂ)) =
      ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; rw [hsumC]; ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

/-- Positivity of the Riemann form of `rmAutomorphyForm e n τ`. -/
theorem rmAutomorphyForm_isPosRiemann
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (τ : HilbertHalfSpace F) :
    IsPosRiemann (rmAutomorphyForm e n τ) := by
  refine New.isPosRiemann_of_re_pos fun u hu ↦ ?_
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hu
  have hc (w : InfinitePlace F) : 0 < Real.pi * (n : ℝ) * realEmb w e / (τ w).im :=
    div_pos (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))) (τ w).im_pos
  rw [rmAutomorphyForm_apply, Complex.re_sum]
  refine Finset.sum_pos' (fun w _ ↦ ?_) ⟨w₀, Finset.mem_univ w₀, ?_⟩
  · rw [mul_assoc, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact mul_nonneg (hc w).le (sq_nonneg _)
  · rw [mul_assoc, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact mul_pos (hc w₀) (sq_pos_of_pos (norm_pos_iff.mpr hw₀))

/-- Appell–Humbert datum for `(rmAutomorphyForm e n τ, rmMultiplier e n τ)` on `rmLattice P τ`. -/
theorem rmIsAppellHumbert
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (n : ℕ) (τ : HilbertHalfSpace F) :
    IsAppellHumbert (L := rmLattice P τ) (rmAutomorphyForm e n τ) (rmMultiplier e n τ) :=
  ⟨rmAutomorphyForm_re_symm e n τ, rmMultiplier_norm_eq_one P e n τ,
    rmMultiplier_semicharacter P he n τ⟩

/-- Ample Appell–Humbert type connecting directly to `Lib.Shimura.ThetaNormality.NormalGeneration`. -/
theorem rmIsAmpleType
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he_mem : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (he_pos : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    ThetaTori.IsAmpleType (L := rmLattice P τ) (rmAutomorphyForm e n τ) (rmMultiplier e n τ) :=
  ⟨rmIsAppellHumbert P he_mem n τ, rmAutomorphyForm_isPosRiemann he_pos hn τ,
    ⟨2, by norm_num, rmMultiplier_sq_eq_one P he_mem n τ⟩⟩

end Lib.HilbertModularForms.Geometry.RMModuli
