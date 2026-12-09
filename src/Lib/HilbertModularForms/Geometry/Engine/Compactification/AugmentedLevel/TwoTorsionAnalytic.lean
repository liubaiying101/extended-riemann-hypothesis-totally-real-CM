module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionShift
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Analytic 2-Torsion Theta Fourth Powers and Coordinate `rmAugE0`

Defines the zero-preserving half-lattice coordinate lifts `rmTwoTorsionLift0` and
`rmTwoTorsionLift1`, the canonical 4th-power theta value `rmTwoTorsionTheta4 P e n r τ δ` at
2-torsion points `δ : RMTwoTorsionIndex P`, and the symmetric polynomial coefficient
`rmAugE0 P e n r τ`.

Proves the exact holomorphic Fourier expansion `rmTwoTorsionTheta4_eq_fourier` (where all
Appell–Humbert multipliers cancel identically), the zero evaluation `rmTwoTorsionTheta4_zero`,
the projective ratio identity `rmTwoTorsionTheta4_eq_theta_div`, and complex analyticity on
`halfSpaceSet F`.
-/

@[expose] public section

noncomputable section

open Complex Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Zero-preserving first coordinate lift of `δ : RMTwoTorsionIndex P` into `2⁻¹ · 𝓞_F`. -/
def rmTwoTorsionLift0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (δ : RMTwoTorsionIndex P) : F :=
  open Classical in if δ = 0 then 0 else (Quotient.out δ.1 : rmHalfIdeal0 F).1

/-- Zero-preserving second coordinate lift of `δ : RMTwoTorsionIndex P` into `2⁻¹ · P⁻¹ 𝔡⁻¹`. -/
def rmTwoTorsionLift1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (δ : RMTwoTorsionIndex P) : F :=
  open Classical in if δ = 0 then 0 else (Quotient.out δ.2 : rmHalfIdeal1 P).1

omit [NumberField.IsTotallyReal F] in
@[simp] theorem rmTwoTorsionLift0_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    rmTwoTorsionLift0 P 0 = 0 := by classical simp [rmTwoTorsionLift0]

omit [NumberField.IsTotallyReal F] in
@[simp] theorem rmTwoTorsionLift1_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    rmTwoTorsionLift1 P 0 = 0 := by classical simp [rmTwoTorsionLift1]

/-- `rmTwoTorsionLift` is the period-map image of `![rmTwoTorsionLift0, rmTwoTorsionLift1]`. -/
lemma rmTwoTorsionLift_eq_periodMap (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) :
    rmTwoTorsionLift P τ δ =
      rmPeriodMap τ ![rmTwoTorsionLift0 P δ, rmTwoTorsionLift1 P δ] := by
  classical
  dsimp only [rmTwoTorsionLift, rmTwoTorsionLift0, rmTwoTorsionLift1]
  split_ifs with h
  · rw [show (![0, 0] : Fin 2 → F) = 0 by ext i; fin_cases i <;> rfl, map_zero]
  · rfl

/-- Canonical 4th-power theta value at a 2-torsion point `δ : RMTwoTorsionIndex P`. -/
def rmTwoTorsionTheta4 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) : ℂ :=
  let B := rmAutomorphyForm e (r * r * n) τ
  let a := rmTwoTorsionLift P τ δ
  (rmMultiplier e (r * r * n) τ ((2 : ℕ) • a))⁻¹ *
    (Complex.exp (-(B a a / 2)) * rmLevelThetaCoord P e n r τ 0 a) ^ 4

private lemma rmTwoTorsionTheta4_fourier_arg (e : F) (n r : ℕ) (τ : HilbertHalfSpace F)
    (α β : F) :
    let a := rmPeriodMap τ ![α, β]
    let B := rmAutomorphyForm e (r * r * n) τ
    Complex.exp (-(B a a / 2)) * rmGaussFactor e n τ ((r : ℂ) • a) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
          ((realEmb w α : ℂ) ^ 2 * (τ w : ℂ) + (realEmb w α : ℂ) * (realEmb w β : ℂ))) := by
  intro a B
  have hgauss : rmGaussFactor e n τ ((r : ℂ) • a) = rmGaussFactor e (r * r * n) τ a := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hgauss, rmGaussFactor, ← Complex.exp_add]
  congr 1
  simp only [B, rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
  have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
    rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
  have haw : a w = (realEmb w α : ℂ) * (τ w : ℂ) + (realEmb w β : ℂ) := by
    simp [a, rmPeriodMap]
  have hconj : starRingEnd ℂ (a w) =
      (realEmb w α : ℂ) * ((τ w).re - Complex.I * (τ w).im) + (realEmb w β : ℂ) := by
    rw [haw, htau]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj, haw, htau]; push_cast; field_simp [him]; ring

/-- Exact holomorphic Fourier expansion of `rmTwoTorsionTheta4 P e n r τ δ`. -/
theorem rmTwoTorsionTheta4_eq_fourier (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) :
    rmTwoTorsionTheta4 P e n r τ δ =
      (∑' m : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + (r : F) * rmTwoTorsionLift0 P δ) : ℂ) ^ 2 * (τ w : ℂ) +
            2 * (realEmb w ((m : F) + (r : F) * rmTwoTorsionLift0 P δ) : ℂ) *
              ((r : ℂ) * (realEmb w (rmTwoTorsionLift1 P δ) : ℂ))))) ^ 4 := by
  let _ := hr
  let α := rmTwoTorsionLift0 P δ
  let β := rmTwoTorsionLift1 P δ
  let a := rmTwoTorsionLift P τ δ
  let N := r * r * n
  have ha : a = rmPeriodMap τ ![α, β] := rmTwoTorsionLift_eq_periodMap P τ δ
  let Φ : ℂ := Real.pi * Complex.I * ∑ w : InfinitePlace F,
    ((N : ℝ) * realEmb w e : ℂ) * (realEmb w α : ℂ) * (realEmb w β : ℂ)
  let zβ : RMComplexSpace F := (r : ℂ) • rmPeriodMap τ ![0, β]
  have hzβ (w : InfinitePlace F) : zβ w = (r : ℂ) * (realEmb w β : ℂ) := by
    simp [zβ, rmPeriodMap]
  have hcoord : rmLevelThetaCoord P e n r τ 0 a =
      rmGaussFactor e n τ ((r : ℂ) • a) * rmClassicalTheta e n τ 0 ((r : ℂ) • a) := by
    rw [rmLevelThetaCoord_zero, rmLagTheta0, rmThetaCoord]
    obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
    congr 1; change (a₀ : F) = rmThetaLift P e n 0 at ha₀
    rw [← ha₀, ← zero_add (a₀ : F), rmClassicalTheta_add_int]
  have hterm (m : 𝓞 F) :
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((N : ℝ) * realEmb w e : ℂ) *
          ((realEmb w α : ℂ) ^ 2 * (τ w : ℂ) + (realEmb w α : ℂ) * (realEmb w β : ℂ))) *
        rmThetaTerm e n τ 0 ((r : ℂ) • a) m =
      Complex.exp (-Φ) * rmThetaTerm e n τ ((r : F) * α) zβ m := by
    rw [rmThetaTerm, rmThetaTerm, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [Φ, ha, Pi.smul_apply, smul_eq_mul, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, hzβ, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [N, map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    push_cast; ring
  have hinside :
      Complex.exp (-(rmAutomorphyForm e N τ a a / 2)) * rmLevelThetaCoord P e n r τ 0 a =
        Complex.exp (-Φ) * rmClassicalTheta e n τ ((r : F) * α) zβ := by
    rw [hcoord, ← mul_assoc, ha, rmTwoTorsionTheta4_fourier_arg e n r τ α β, ← ha]
    change _ * ∑' m : 𝓞 F, rmThetaTerm e n τ 0 ((r : ℂ) • a) m = _
    rw [← (summable_rmThetaTerm he.2.1 hn.pos.ne' τ 0 ((r : ℂ) • a)).tsum_mul_left,
      tsum_congr hterm,
      (summable_rmThetaTerm he.2.1 hn.pos.ne' τ ((r : F) * α) zβ).tsum_mul_left]
    rfl
  have hmult_eq : rmMultiplier e N τ ((2 : ℕ) • a) = Complex.exp (4 * Φ) := by
    have h2a : (2 : ℕ) • a = rmPeriodMap τ ![2 * α, 2 * β] := by
      rw [ha, ← map_nsmul]; congr 1; ext i; fin_cases i <;> simp [nsmul_eq_mul]
    rw [h2a, rmMultiplier]; congr 1
    simp_rw [(rmCoord_rmPeriodMap τ ![2 * α, 2 * β] _).1,
      (rmCoord_rmPeriodMap τ ![2 * α, 2 * β] _).2]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_ofNat]
    push_cast; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : rmMultiplier e N τ ((2 : ℕ) • a) ^ 2 = 1 :=
    rmMultiplier_sq_eq_one P he.1 N τ ((2 : ℕ) • a) (two_smul_rmTwoTorsionLift_mem P τ δ)
  have hpow4 : (rmMultiplier e N τ ((2 : ℕ) • a))⁻¹ * (Complex.exp (-Φ)) ^ 4 = 1 := by
    rw [← Complex.exp_natCast_mul, show ((4 : ℕ) : ℂ) * (-Φ) = -(4 * Φ) by push_cast; ring,
      Complex.exp_neg, ← hmult_eq, ← mul_inv, ← sq, hsq, inv_one]
  calc rmTwoTorsionTheta4 P e n r τ δ
      = (rmMultiplier e N τ ((2 : ℕ) • a))⁻¹ *
          (Complex.exp (-Φ) * rmClassicalTheta e n τ ((r : F) * α) zβ) ^ 4 := by
        dsimp only [rmTwoTorsionTheta4]; rw [hinside]
    _ = ((rmMultiplier e N τ ((2 : ℕ) • a))⁻¹ * (Complex.exp (-Φ)) ^ 4) *
          (rmClassicalTheta e n τ ((r : F) * α) zβ) ^ 4 := by ring
    _ = (rmClassicalTheta e n τ ((r : F) * α) zβ) ^ 4 := by rw [hpow4, one_mul]
    _ = _ := by
        congr 1; refine tsum_congr fun m ↦ ?_
        simp only [rmThetaTerm, hzβ, α, β]

/-- At `δ = 0`, `rmTwoTorsionTheta4` equals `θ_0(0)^4`. -/
theorem rmTwoTorsionTheta4_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) :
    rmTwoTorsionTheta4 P e n r τ 0 = rmLevelThetaCoord P e n r τ 0 0 ^ 4 := by
  have hmult0 : rmMultiplier e (r * r * n) τ 0 = 1 := by
    simp [rmMultiplier, rmCoordX, rmCoordY]
  simp [rmTwoTorsionTheta4, rmTwoTorsionLift_zero, hmult0]

/-- Projective ratio identity expressing `rmTwoTorsionTheta4 P e n r τ δ / θ_k(0)^4` via
`rmLevelThetaCoord`. -/
theorem rmTwoTorsionTheta4_eq_theta_div (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P)
    (k : RMLevelIndex P e (r * r * n)) (hk : rmLevelThetaCoord P e n r τ k 0 ≠ 0) :
    rmTwoTorsionTheta4 P e n r τ δ / rmLevelThetaCoord P e n r τ k 0 ^ 4 =
      rmLevelThetaCoord P e n r τ 0 (rmTwoTorsionLift P τ δ) ^ 4 /
        (rmLevelThetaCoord P e n r τ k ((2 : ℕ) • rmTwoTorsionLift P τ δ) *
          rmLevelThetaCoord P e n r τ k 0 ^ 3) := by
  let N := r * r * n
  let B := rmAutomorphyForm e N τ
  let a := rmTwoTorsionLift P τ δ
  let l := (2 : ℕ) • a
  have hl : l ∈ rmLattice P τ := two_smul_rmTwoTorsionLift_mem P τ δ
  have hAH := (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ k).2 l hl 0
  have hBll : B l l = (4 : ℂ) * B a a := by
    have hmul : B (2 • a) = 2 • B a := map_nsmul B 2 a
    dsimp [l]; rw [hmul, FunLike.coe_smul, Pi.smul_apply, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hθk : rmLevelThetaCoord P e n r τ k l =
      rmMultiplier e N τ l * Complex.exp (2 * B a a) * rmLevelThetaCoord P e n r τ k 0 := by
    change _ = _ at hAH
    rw [zero_add, map_zero, zero_add] at hAH
    rw [hAH, show (B l l : ℂ) / 2 = 2 * B a a by rw [hBll]; ring]
  have hexp4 : Complex.exp (-(B a a / 2)) ^ 4 = (Complex.exp (2 * B a a))⁻¹ := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hθk_ne : rmLevelThetaCoord P e n r τ k l ≠ 0 := by
    rw [hθk]; exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hk
  have hfactor : (rmMultiplier e N τ l)⁻¹ * Complex.exp (-(B a a / 2)) ^ 4 =
      rmLevelThetaCoord P e n r τ k 0 / rmLevelThetaCoord P e n r τ k l := by
    rw [hexp4, hθk]; field_simp [Complex.exp_ne_zero _, hk]
  calc rmTwoTorsionTheta4 P e n r τ δ / rmLevelThetaCoord P e n r τ k 0 ^ 4
      = ((rmMultiplier e N τ l)⁻¹ * Complex.exp (-(B a a / 2)) ^ 4) *
          rmLevelThetaCoord P e n r τ 0 a ^ 4 / rmLevelThetaCoord P e n r τ k 0 ^ 4 := by
        dsimp only [rmTwoTorsionTheta4, N, B, a, l]; ring
    _ = (rmLevelThetaCoord P e n r τ k 0 / rmLevelThetaCoord P e n r τ k l) *
          rmLevelThetaCoord P e n r τ 0 a ^ 4 / rmLevelThetaCoord P e n r τ k 0 ^ 4 := by
        rw [hfactor]
    _ = rmLevelThetaCoord P e n r τ 0 a ^ 4 /
          (rmLevelThetaCoord P e n r τ k l * rmLevelThetaCoord P e n r τ k 0 ^ 3) := by
        field_simp [hk, hθk_ne]

/-- The Fix-B1 extra coordinate `e₀(τ)`: coefficient of `X^(2^(2g) - 2^g)` in
`∏_{δ : RMTwoTorsionIndex P} (X - rmTwoTorsionTheta4 P e n r τ δ)`. -/
def rmAugE0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) : ℂ :=
  letI := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
  (∏ δ : RMTwoTorsionIndex P,
    (Polynomial.X - Polynomial.C (rmTwoTorsionTheta4 P e n r τ δ))).coeff
    (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)

/-- Rewrites `rmAugE0` using any given `Fintype (RMTwoTorsionIndex P)` instance. -/
theorem rmAugE0_eq_coeff_prod (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) [Fintype (RMTwoTorsionIndex P)] :
    rmAugE0 P e n r τ =
      (∏ δ : RMTwoTorsionIndex P,
        (Polynomial.X - Polynomial.C (rmTwoTorsionTheta4 P e n r τ δ))).coeff
        (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F) := by
  dsimp only [rmAugE0]
  rw [Subsingleton.elim (@Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)) ‹_›]

/-- Complex analyticity of `τ ↦ rmTwoTorsionTheta4 P e n r τ δ` on `halfSpaceSet F`. -/
theorem analyticAt_rmTwoTorsionTheta4 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (δ : RMTwoTorsionIndex P) {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        rmTwoTorsionTheta4 P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ) τ₀ := by
  have heq :
      (fun τ : InfinitePlace F → ℂ ↦
        rmTwoTorsionTheta4 P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ) =
      fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        (rmClassicalTheta e n hτ ((r : F) * rmTwoTorsionLift0 P δ)
          ((r : ℂ) • rmPeriodMap hτ ![0, rmTwoTorsionLift1 P δ])) ^ 4 := by
    ext τ
    rw [rmTwoTorsionTheta4_eq_fourier P he hn hr _ δ]
    congr 1; refine tsum_congr fun m ↦ ?_
    simp [rmThetaTerm, rmPeriodMap]
  rw [heq]
  exact (rmClassicalTheta_periodMap_analyticAt_tau he.2.1 hn.pos.ne' r
    ((r : F) * rmTwoTorsionLift0 P δ) ![0, rmTwoTorsionLift1 P δ] hτ₀).pow 4

private lemma analyticAt_prod_X_sub_C_coeff {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) {x₀ : E} (hf : ∀ i, AnalyticAt ℂ (f i) x₀) (s : Finset ι) (k : ℕ) :
    AnalyticAt ℂ (fun x ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i x))).coeff k) x₀ := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
  | @insert a s has ih =>
      simp_rw [Finset.prod_insert has, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      cases k with
      | zero =>
          simp only [Polynomial.coeff_X_mul_zero, zero_sub]
          exact ((hf a).mul (ih 0)).neg
      | succ k' =>
          simp only [Polynomial.coeff_X_mul]
          exact (ih k').sub ((hf a).mul (ih (k' + 1)))

/-- Complex analyticity of `τ ↦ rmAugE0 P e n r τ` on `halfSpaceSet F`. -/
theorem analyticAt_rmAugE0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        rmAugE0 P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w))) τ₀ := by
  let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
  simp_rw [rmAugE0_eq_coeff_prod]
  exact analyticAt_prod_X_sub_C_coeff _ (fun δ ↦ analyticAt_rmTwoTorsionTheta4 P he hn hr δ hτ₀)
    Finset.univ _

end Lib.HilbertModularForms.Geometry.Engine
