module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelThetaAb

/-!
# Level Points versus Theta Nulls of Higher Level (`SchemeModel.NullFiberMatch`)

Characteristic matching: the `(n, r)` theta coordinates at the level-`r^i (r² n)` point `ω` are,
up to the `s`-independent factor `rmLevelFactor` and `τ`-independent nonzero constants, theta
nulls of the `(n, r^i r)` theta coordinates.

* `rmThetaAb_add_int`, `rmThetaAb_add_dual`: periodicity of `rmThetaAb e n a b` in `a` modulo
  `𝓞_F` and quasi-periodicity in `b` modulo `(n e)⁻¹ 𝔡⁻¹`.
* `exists_null_index_rmThetaAb`: every `rmThetaAb e n a b` with
  `(a, b) ∈ (R n e)⁻¹ P × (R n e)⁻¹ 𝔡⁻¹` is a constant multiple of the theta constant attached
  to an index `s' : RMLevelIndex P e (R * R * n)`.
* `rmLevelFactor_mul_levelCoord_eq_null`: level-point coordinates as higher-level theta nulls.
* `levelCoord_proportional_of_null_proportional`: proportional `(n, r^i r)` theta-null vectors
  give proportional `(n, r)` coordinate vectors at every level-`r^i (r² n)` point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Finset Limits NumberField NumberField.InfinitePlace
  Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### Ideal membership helpers -/

omit [NumberField.IsTotallyReal F] in
private theorem mem_inv_span_mul_iff {c : F} (hc : c ≠ 0) (M : FractionalIdeal (𝓞 F)⁰ F)
    (y : F) : y ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ c)⁻¹ * M ↔ c * y ∈ M := by
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ by rwa [hy, mul_inv_cancel_left₀ hc],
    fun h ↦ ⟨c * y, h, (inv_mul_cancel_left₀ hc y).symm⟩⟩

omit [NumberField.IsTotallyReal F] in
/-- The zero-preserving lift of the class of `x ∈ (N e)⁻¹ P` differs from `x` by an integer. -/
theorem rmThetaLift_mk_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) {x : F}
    (hx : x ∈ rmDualIdeal0 P e N) :
    (if (Submodule.Quotient.mk ⟨x, hx⟩ : RMThetaIndex P e N) = 0 then 0
      else rmThetaLift P e N (Submodule.Quotient.mk ⟨x, hx⟩)) - x ∈ rmLatIdeal0 (F := F) := by
  split_ifs with h
  · have h' : x ∈ rmLatIdeal0 (F := F) := (Submodule.Quotient.mk_eq_zero
      ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N))).mp h
    rw [zero_sub]; exact neg_mem h'
  · have h' : (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : RMThetaIndex P e N) :
        rmDualIdeal0 P e N) - ⟨x, hx⟩ ∈
        (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N) :=
      (Submodule.Quotient.eq _).mp
        (Quotient.out_eq (Submodule.Quotient.mk ⟨x, hx⟩ : RMThetaIndex P e N))
    exact h'

omit [NumberField.IsTotallyReal F] in
/-- The zero-preserving lift of the class of `x ∈ (N e)⁻¹ 𝔡⁻¹` differs from `x` by an element of
`P⁻¹ 𝔡⁻¹`. -/
theorem rmDualLift1_mk_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) {x : F}
    (hx : x ∈ rmDualIdeal1 e N) :
    (if (Submodule.Quotient.mk ⟨x, hx⟩ : RMDualIndex1 P e N) = 0 then 0
      else rmDualLift1 P e N (Submodule.Quotient.mk ⟨x, hx⟩)) - x ∈ rmLatIdeal1 P := by
  split_ifs with h
  · have h' : x ∈ rmLatIdeal1 P := (Submodule.Quotient.mk_eq_zero
      ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp h
    rw [zero_sub]; exact neg_mem h'
  · have h' : (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : RMDualIndex1 P e N) :
        rmDualIdeal1 e N) - ⟨x, hx⟩ ∈ (rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N) :=
      (Submodule.Quotient.eq _).mp
        (Quotient.out_eq (Submodule.Quotient.mk ⟨x, hx⟩ : RMDualIndex1 P e N))
    exact h'

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- Sharp ideal membership of the characteristic `r (x + y)`: if `x ∈ (r^i r² n e)⁻¹ M` and
`y ∈ (r² n e)⁻¹ M` then `r (x + y) ∈ (r^i r n e)⁻¹ M`. -/
theorem levelChar_mul_mem (M : FractionalIdeal (𝓞 F)⁰ F) (e : F) (n r i : ℕ) {x y : F}
    (hx : (((r ^ i * (r * r * n) : ℕ) : F) * e) * x ∈ M)
    (hy : (((r * r * n : ℕ) : F) * e) * y ∈ M) :
    (((r ^ i * r : ℕ) : F) * ((n : F) * e)) * ((r : F) * (x + y)) ∈ M := by
  have h : (((r ^ i * r : ℕ) : F) * ((n : F) * e)) * ((r : F) * (x + y)) =
      (((r ^ i * (r * r * n) : ℕ) : F) * e) * x +
        ((r ^ i : ℕ) : 𝓞 F) • ((((r * r * n : ℕ) : F) * e) * y) := by
    rw [Algebra.smul_def, map_natCast]; push_cast; ring
  rw [h]
  exact (M : Submodule (𝓞 F) F).add_mem hx ((M : Submodule (𝓞 F) F).smul_mem _ hy)

/-! ### Periodicity of `rmThetaAb` in the characteristics -/

private theorem sum_n_e_mul_eq_trace (n : ℕ) (e u v : F) :
    ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w u : ℂ) * (realEmb w v : ℂ) =
      (Algebra.trace ℚ F (((n : F) * e) * u * v) : ℂ) := by
  rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- `rmThetaAb e n a b` only depends on `a` modulo `𝓞_F`. -/
theorem rmThetaAb_add_int (e : F) (n : ℕ) (a b : F) (m : 𝓞 F) (τ : HilbertHalfSpace F) :
    rmThetaAb e n (a + (m : F)) b τ = rmThetaAb e n a b τ :=
  rmClassicalTheta_add_int e n τ a m _

/-- Shifting the second characteristic of `rmThetaAb e n a b` by `β ∈ (n e)⁻¹ 𝔡⁻¹` multiplies it
by the nonzero constant `exp(2πi · n · Tr(e a β))`. -/
theorem rmThetaAb_add_dual {e : F} (he0 : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (a b : F) {β : F}
    (hβ : β ∈ rmDualIdeal1 e n) (τ : HilbertHalfSpace F) :
    rmThetaAb e n a (b + β) τ =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) * (realEmb w β : ℂ)) *
        rmThetaAb e n a b τ := by
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  have hβ' : ((n : F) * e) * β ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (mem_inv_span_mul_iff hne _ _).mp hβ
  unfold rmThetaAb rmClassicalTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
    (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp hβ' (x : F)
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩)
  have hsum : ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w β : ℂ) = (k : ℂ) := by
    have htr : Algebra.trace ℚ F ((n : F) * e * (x : F) * β) = (k : ℚ) := by
      rw [Algebra.traceForm_apply] at hk
      rw [show (n : F) * e * (x : F) * β = (n : F) * e * β * (x : F) by ring, ← hk]; simp
    rw [sum_n_e_mul_eq_trace, htr]; simp
  rw [rmThetaTerm, rmThetaTerm, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  rw [← hsum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_add, Complex.ofReal_add]; ring

/-! ### Characteristic matching -/

/-- **Characteristic matching.** For `(a, b) ∈ (R n e)⁻¹ P × (R n e)⁻¹ 𝔡⁻¹` the theta constant
`rmThetaAb e n a b` is a nonzero constant multiple of the theta constant attached to the lifts of
some index `s' : RMLevelIndex P e (R * R * n)` (the class of `(a / R, b / R)`). -/
theorem exists_null_index_rmThetaAb (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n R : ℕ} (hn : n ≠ 0) (hR : R ≠ 0) {a b : F}
    (ha : ((R : F) * ((n : F) * e)) * a ∈ (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : ((R : F) * ((n : F) * e)) * b ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ s' : RMLevelIndex P e (R * R * n), ∃ K : ℂ, K ≠ 0 ∧ ∀ τ : HilbertHalfSpace F,
      rmThetaAb e n a b τ = K * rmThetaAb e n
        ((R : F) * (if s'.1 = 0 then 0 else rmThetaLift P e (R * R * n) s'.1))
        ((R : F) * (if s'.2 = 0 then 0 else rmDualLift1 P e (R * R * n) s'.2)) τ := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hR0 : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hne : (n : F) * e ≠ 0 := mul_ne_zero hn0 he0
  have hN : ((R * R * n : ℕ) : F) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hR hR) hn)) he0
  have hcast (c : F) : ((R * R * n : ℕ) : F) * e * (c / R) = ((R : F) * ((n : F) * e)) * c := by
    push_cast; field_simp
  have ha' : a / R ∈ rmDualIdeal0 P e (R * R * n) :=
    (mem_inv_span_mul_iff hN _ _).mpr (by rwa [hcast])
  have hb' : b / R ∈ rmDualIdeal1 e (R * R * n) :=
    (mem_inv_span_mul_iff hN _ _).mpr (by rwa [hcast])
  have h0 := rmThetaLift_mk_sub_mem P e (R * R * n) ha'
  have h1 := rmDualLift1_mk_sub_mem P e (R * R * n) hb'
  set q₀ : RMThetaIndex P e (R * R * n) := Submodule.Quotient.mk ⟨a / R, ha'⟩ with hq₀
  set q₁ : RMDualIndex1 P e (R * R * n) := Submodule.Quotient.mk ⟨b / R, hb'⟩ with hq₁
  set y₀ : F := if q₀ = 0 then 0 else rmThetaLift P e (R * R * n) q₀ with hy₀
  set y₁ : F := if q₁ = 0 then 0 else rmDualLift1 P e (R * R * n) q₁ with hy₁
  -- first characteristic: `R y₀ = a + R m` with `m ∈ 𝓞_F`
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h0
  change (m : F) = y₀ - a / R at hm
  have hy0 : (R : F) * y₀ = a + (((R : 𝓞 F) * m : 𝓞 F) : F) := by
    have hcoe : (((R : 𝓞 F) * m : 𝓞 F) : F) = (R : F) * (m : F) := by
      simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast]
    rw [hcoe, hm]; field_simp; ring
  -- second characteristic: `R y₁ = b + β` with `β ∈ (n e)⁻¹ 𝔡⁻¹`
  have hRne : (R : F) * ((n : F) * e) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have h : ((R * n : ℕ) : 𝓞 F) • e ∈ (P : FractionalIdeal (𝓞 F)⁰ F) :=
      ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ he.1
    rw [Algebra.smul_def, map_natCast] at h
    rw [show (R : F) * ((n : F) * e) = ((R * n : ℕ) : F) * e by push_cast; ring]; exact h
  have hβ : (R : F) * (y₁ - b / R) ∈ rmDualIdeal1 e n := by
    refine (mem_inv_span_mul_iff hne _ _).mpr ?_
    have hδ : y₁ - b / R ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
      rw [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]; exact h1
    have hmul := FractionalIdeal.mul_mem_mul hRne hδ
    rw [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hmul
    convert hmul using 1; ring
  have hy1 : (R : F) * y₁ = b + (R : F) * (y₁ - b / R) := by field_simp; ring
  refine ⟨(q₀, q₁), (Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) *
        (realEmb w ((R : F) * (y₁ - b / R)) : ℂ)))⁻¹,
    inv_ne_zero (Complex.exp_ne_zero _), fun τ ↦ ?_⟩
  change rmThetaAb e n a b τ = _ * rmThetaAb e n ((R : F) * y₀) ((R : F) * y₁) τ
  rw [hy0, hy1, rmThetaAb_add_int, rmThetaAb_add_dual he0 hn a b hβ τ,
    inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

/-- Theta nulls of the `(n, R)` coordinates are constant multiples of theta constants. -/
theorem rmLevelThetaCoord_zero_eq_rmThetaAb (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n R : ℕ} (hn : n ≠ 0) (hR : R ≠ 0)
    (s' : RMLevelIndex P e (R * R * n)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ τ : HilbertHalfSpace F,
      rmLevelThetaCoord P e n R τ s' 0 = C * rmThetaAb e n
        ((R : F) * (if s'.1 = 0 then 0 else rmThetaLift P e (R * R * n) s'.1))
        ((R : F) * (if s'.2 = 0 then 0 else rmDualLift1 P e (R * R * n) s'.2)) τ := by
  obtain ⟨-, -, C, hC, hCτ⟩ := rmLevelThetaCoord_levelLift_eq_rmThetaAb P he hn hR 0
    (0 : RMLevelIndex P e (R ^ 0 * (R * R * n))) s'
  refine ⟨C, hC, fun τ ↦ ?_⟩
  have h := hCτ τ
  simp only [Prod.fst_zero, Prod.snd_zero, ite_true, zero_add, rmLevelLift_zero, map_zero,
    Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, Complex.exp_zero,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  rw [← h, show rmGaussFactor e (R * R * n) τ 0 = 1 by simp [rmGaussFactor], inv_one, one_mul]

/-- The `s`-independent factor `u_ω(τ)` of `rmLevelThetaCoord_levelLift_eq_rmThetaAb`. -/
def rmLevelFactor (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) : ℂ :=
  (rmGaussFactor e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹ *
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
        ((realEmb w (if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1) : ℂ) ^ 2 *
            (τ w : ℂ) +
          2 * (realEmb w (if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1) : ℂ) *
            (realEmb w
              (if ω.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) ω.2) : ℂ)))

theorem rmLevelFactor_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
    rmLevelFactor P e n r i ω τ ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

/-- **Level points are higher-level theta nulls.** For every level point `ω` and index `s` there
are an index `s'` of the `(n, r^i r)` coordinates and a constant `D ≠ 0` with
`u_ω(τ) · θ^{(r)}_s(τ)(lift_τ ω) = D · θ^{(r^i r)}_{s'}(τ)(0)` for all `τ`. -/
theorem rmLevelFactor_mul_levelCoord_eq_null (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
    ∃ s' : RMLevelIndex P e ((r ^ i * r) * (r ^ i * r) * n), ∃ D : ℂ, D ≠ 0 ∧
      ∀ τ : HilbertHalfSpace F,
        rmLevelFactor P e n r i ω τ *
            rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) =
          D * rmLevelThetaCoord P e n (r ^ i * r) τ s' 0 := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hR : r ^ i * r ≠ 0 := mul_ne_zero (pow_ne_zero i hr) hr
  have hNx : ((r ^ i * (r * r * n) : ℕ) : F) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero i hr) (mul_ne_zero (mul_ne_zero hr hr) hn))) he0
  have hNy : ((r * r * n : ℕ) : F) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hr) hn)) he0
  obtain ⟨-, -, C, hC, hCτ⟩ := rmLevelThetaCoord_levelLift_eq_rmThetaAb P he hn hr i ω s
  have hx0 : (if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1) ∈
      rmDualIdeal0 P e (r ^ i * (r * r * n)) := by
    split_ifs <;> [exact zero_mem _; exact rmThetaLift_mem P e _ ω.1]
  have hx1 : (if ω.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) ω.2) ∈
      rmDualIdeal1 e (r ^ i * (r * r * n)) := by
    split_ifs <;> [exact zero_mem _; exact (Quotient.out ω.2 : rmDualIdeal1 e _).2]
  have hy0 : (if s.1 = 0 then 0 else rmThetaLift P e (r * r * n) s.1) ∈
      rmDualIdeal0 P e (r * r * n) := by
    split_ifs <;> [exact zero_mem _; exact rmThetaLift_mem P e _ s.1]
  have hy1 : (if s.2 = 0 then 0 else rmDualLift1 P e (r * r * n) s.2) ∈
      rmDualIdeal1 e (r * r * n) := by
    split_ifs <;> [exact zero_mem _; exact (Quotient.out s.2 : rmDualIdeal1 e _).2]
  have ha := levelChar_mul_mem (P : FractionalIdeal (𝓞 F)⁰ F) e n r i
    ((mem_inv_span_mul_iff hNx _ _).mp hx0) ((mem_inv_span_mul_iff hNy _ _).mp hy0)
  have hb := levelChar_mul_mem (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) e n r i
    ((mem_inv_span_mul_iff hNx _ _).mp hx1) ((mem_inv_span_mul_iff hNy _ _).mp hy1)
  obtain ⟨s', K, hK, hKτ⟩ := exists_null_index_rmThetaAb P he hn hR ha hb
  obtain ⟨C', hC', hC'τ⟩ := rmLevelThetaCoord_zero_eq_rmThetaAb P he hn hR s'
  refine ⟨s', C * K / C', div_ne_zero (mul_ne_zero hC hK) hC', fun τ ↦ ?_⟩
  refine (hCτ τ).trans ?_
  rw [hKτ τ, hC'τ τ]; field_simp

/-- **Proportional higher-level theta nulls give proportional level-point coordinates.** If the
`(n, r^i r)` theta-null vectors at `τ₁` and `τ₂` are proportional, then for every level point
`ω : RMLevelIndex P e (r ^ i * (r * r * n))` the `(n, r)` coordinate vectors of `lift_τ ω` at
`τ₁` and `τ₂` are proportional. -/
theorem levelCoord_proportional_of_null_proportional (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) {τ₁ τ₂ : HilbertHalfSpace F}
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ s' : RMLevelIndex P e ((r ^ i * r) * (r ^ i * r) * n),
      rmLevelThetaCoord P e n (r ^ i * r) τ₂ s' 0 =
        c * rmLevelThetaCoord P e n (r ^ i * r) τ₁ s' 0) :
    ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)), ∃ c : ℂ, c ≠ 0 ∧
      ∀ s : RMLevelIndex P e (r * r * n),
        rmLevelThetaCoord P e n r τ₂ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₂ ω) =
          c * rmLevelThetaCoord P e n r τ₁ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω) := by
  intro ω
  have hr0 : r ≠ 0 := by have := hr.pos; omega
  obtain ⟨c, hc, hcs⟩ := h
  have hu₁ := rmLevelFactor_ne_zero P e n r i ω τ₁
  have hu₂ := rmLevelFactor_ne_zero P e n r i ω τ₂
  refine ⟨c * rmLevelFactor P e n r i ω τ₁ / rmLevelFactor P e n r i ω τ₂,
    div_ne_zero (mul_ne_zero hc hu₁) hu₂, fun s ↦ ?_⟩
  obtain ⟨s', D, -, hDτ⟩ := rmLevelFactor_mul_levelCoord_eq_null P he hn.pos.ne' hr0 i ω s
  have h1 := hDτ τ₁
  have h2 := hDτ τ₂
  rw [hcs s'] at h2
  field_simp
  linear_combination h2 - c * h1

end Lib.HilbertModularForms.Silliman.Rationality
