module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `2`-Torsion in the Twisted Model `y² + x y = x³ - 36 t x - t`

For an elliptic curve `W` over a field of characteristic `0` with `c₄ c₆ ≠ 0`, put
`t := Δ / c₆² = 1 / (j - 1728)`, `U := -c₆ / c₄`, `r := (U - b₂) / 12`. The change of variables
`x = U x'' + r` carries `W` to (a twist of) `E_j : y² + x y = x³ - 36 t x - t`, and the scaled
coordinate `X = 4 x''` of a `2`-torsion point satisfies `X³ + X² - 576 t X - 64 t = 0`
(`twistXFour_cubic`). `X` is invariant under changes of variables of `W`
(`twistXFour_variableChange`).

Over `O⟦q⟧` with `t = q^e · unit`, `e` odd, every root `X` satisfies `64 ∣ X + 1`
(`dvd_add_one_of_twistCubic`): the root near `0` would force `2 · ord X = e`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open PowerSeries

section TwoTorsionTwist

variable {F : Type*} [Field F] [CharZero F]

/-- Scaled `x''`-coordinate `4 (x - r) / U = -(12 c₄ x + c₆ + b₂ c₄) / (3 c₆)` of a point of `W` in
the model `E_j`. -/
def twistXFour (W : WeierstrassCurve F) (x : F) : F :=
  -(12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) / (3 * W.c₆)

/-- `t = Δ / c₆² = 1 / (j - 1728)`. -/
def twistT (W : WeierstrassCurve F) : F := W.Δ / W.c₆ ^ 2

omit [CharZero F] in
/-- The `x`-coordinate of a `2`-torsion point is a root of `4 x³ + b₂ x² + 2 b₄ x + b₆`. -/
theorem twoTorsion_psi₂Sq {W : WeierstrassCurve F} {x y : F} (h : W.toAffine.Equation x y)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 0) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination (-4) * h + (2 * y + W.a₁ * x + W.a₃) * hy

omit [CharZero F] in
private lemma twist_identity (W : WeierstrassCurve F) (x : F) :
    -(12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) ^ 3 + 3 * W.c₆ * (12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) ^ 2 +
        5184 * W.Δ * (12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) - 1728 * W.c₆ * W.Δ =
      -432 * W.c₄ ^ 3 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) +
        (-W.b₂ ^ 3 - 36 * W.b₂ ^ 2 * x + 864 * W.b₄ * x + 432 * W.b₆) *
          (W.c₄ ^ 3 - W.c₆ ^ 2 - 1728 * W.Δ) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

/-- **Twisted `2`-division cubic:** `X³ + X² - 576 t X - 64 t = 0` for `X = twistXFour W x`. -/
theorem twistXFour_cubic (W : WeierstrassCurve F) (hc6 : W.c₆ ≠ 0) {x : F}
    (hx : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0) :
    twistXFour W x ^ 3 + twistXFour W x ^ 2 - 576 * twistT W * twistXFour W x -
      64 * twistT W = 0 := by
  have hcrel : W.c₄ ^ 3 - W.c₆ ^ 2 - 1728 * W.Δ = 0 := by linear_combination -W.c_relation
  have key := twist_identity W x
  rw [hx, hcrel, mul_zero, mul_zero, add_zero] at key
  have h27 : (27 : F) * W.c₆ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hc6)
  refine (mul_eq_zero.mp ?_).resolve_left h27
  have hexp : 27 * W.c₆ ^ 3 * (twistXFour W x ^ 3 + twistXFour W x ^ 2 -
      576 * twistT W * twistXFour W x - 64 * twistT W) =
      -(12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) ^ 3 +
        3 * W.c₆ * (12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) ^ 2 +
        5184 * W.Δ * (12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) - 1728 * W.c₆ * W.Δ := by
    unfold twistXFour twistT
    field_simp
    ring
  rw [hexp, key]

omit [CharZero F] in
/-- `twistXFour` is invariant under changes of variables of `W`. -/
theorem twistXFour_variableChange (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)
    (x : F) :
    twistXFour (C • W) ((C.u⁻¹ : Fˣ) ^ 2 * (x - C.r)) = twistXFour W x := by
  unfold twistXFour
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆,
    WeierstrassCurve.variableChange_b₂]
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [show 12 * (((C.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄) * (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)) +
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ +
      ((C.u⁻¹ : Fˣ) : F) ^ 2 * (W.b₂ + 12 * C.r) * (((C.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (12 * W.c₄ * x + W.c₆ + W.b₂ * W.c₄) by ring,
    show 3 * (((C.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (3 * W.c₆) by ring,
    ← mul_neg, mul_div_mul_left _ _ (pow_ne_zero _ hu)]

omit [CharZero F] in
/-- `twistT` is invariant under changes of variables of `W`. -/
theorem twistT_variableChange (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F) :
    twistT (C • W) = twistT W := by
  unfold twistT
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.variableChange_c₆]
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [mul_pow, ← pow_mul, mul_div_mul_left _ _ (pow_ne_zero _ hu)]

end TwoTorsionTwist

section TateParity

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]

/-- **Cusp parity:** over `O⟦q⟧`, if `t = q^e · w` with `e` odd and `w` a unit, every root `X` of
`X³ + X² - 576 t X - 64 t` satisfies `64 ∣ X + 1`. -/
theorem dvd_add_one_of_twistCubic {τ X w : PowerSeries O} {e : ℕ} (he : Odd e) (hw : IsUnit w)
    (hτ : τ = PowerSeries.X ^ e * w) (hX : X ^ 3 + X ^ 2 - 576 * τ * X - 64 * τ = 0) :
    (64 : PowerSeries O) ∣ X + 1 := by
  have hfac : (X + 1) * X ^ 2 = 64 * (τ * (9 * X + 1)) := by linear_combination hX
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have hτ0 : constantCoeff τ = 0 := by
    rw [hτ, map_mul, map_pow, constantCoeff_X, zero_pow he0, zero_mul]
  have h0 := congrArg constantCoeff hfac
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat, hτ0, zero_mul, mul_zero] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · have hc : constantCoeff X = -1 := eq_neg_of_add_eq_zero_left h1
    have hu : IsUnit X := PowerSeries.isUnit_iff_constantCoeff.mpr (hc ▸ isUnit_one.neg)
    refine ⟨τ * (9 * X + 1) * ((hu.unit⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) ^ 2, ?_⟩
    calc X + 1 = (X + 1) * X ^ 2 * ((hu.unit⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) ^ 2 := by
          rw [mul_assoc, ← mul_pow, hu.mul_val_inv, one_pow, mul_one]
      _ = _ := by rw [hfac]; ring
  · exfalso
    have hc : constantCoeff X = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h2
    have h64 : (64 : PowerSeries O) ≠ 0 := fun h ↦ by
      have := congrArg constantCoeff h
      rw [map_ofNat, map_zero] at this
      norm_num at this
    have hτne : τ ≠ 0 := by
      rw [hτ]; exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hw.ne_zero
    have hXne : X ≠ 0 := by
      rintro rfl
      simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        at hfac
      exact hτne (by simpa using (mul_eq_zero.mp hfac.symm).resolve_left h64)
    have hunit1 : IsUnit (X + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, hc, map_one, zero_add]
      exact isUnit_one
    have hunit9 : IsUnit (9 * X + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, hc, mul_zero, map_one,
        zero_add]
      exact isUnit_one
    have h64o : (64 : PowerSeries O).order = 0 := by
      have h' : (64 : PowerSeries O).order = ((0 : ℕ) : ℕ∞) := by
        refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat]
        norm_num
      simpa using h'
    have hord := congrArg PowerSeries.order hfac
    rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul,
      PowerSeries.order_pow, PowerSeries.order_zero_of_isUnit hunit1,
      PowerSeries.order_zero_of_isUnit hunit9, h64o, hτ, PowerSeries.order_mul,
      PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit hw] at hord
    obtain ⟨n, hn⟩ : ∃ n : ℕ, X.order = n :=
      ⟨X.order.toNat, (PowerSeries.coe_toNat_order hXne).symm⟩
    rw [hn] at hord
    have : 2 * n = e := by
      simp only [zero_add, add_zero, nsmul_eq_mul] at hord
      exact_mod_cast hord
    exact Nat.not_even_iff_odd.mpr he ⟨n, by omega⟩

end TateParity

end Lib.HilbertModularForms.Silliman.Dyadic
