module

public import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionShift
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension

/-!
# Auxiliary Shifted-Theta Lattice and Shift Helpers

Helper lemmas extracted from `RMShiftedClosure` for the 2-torsion lift quotient and shifted
Riemann relations: `rmShiftedThetaProduct`, `exists_rmTwoTorsionLift_sub_mem`,
`rmAutomorphyForm_riemannForm_eq_sub`, `thetaShift_rmShiftedThetaCoord`,
`rmMultiplier_add_mem_rmLattice'`, `rmLevelThetaCoord_thetaShift_of_sub_mem'`,
`exists_periodMap_of_mem_rmDualLattice'`, `rmLevelLift_sub_periodMap_mem'`,
`rmPeriodMap_sub_rmLevelLift_mem'`, and `rmLevelLift_linComb_sub_mem'`.
-/

@[expose] public section

noncomputable section

open Complex NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Shifted product `z ↦ ∏_k rmShiftedThetaCoord τ δ (μ k) (a_k z + b_k w)`. -/
def rmShiftedThetaProduct (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) {K : Type} [Fintype K]
    (p : K → 𝓞 F × 𝓞 F) (μ : K → RMLevelIndex P e (r * r * n)) (w z : RMComplexSpace F) : ℂ :=
  ∏ k : K, rmShiftedThetaCoord P e n r τ δ (μ k) (rmIntAction (p k).1 z + rmIntAction (p k).2 w)

theorem exists_rmTwoTorsionLift_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (τ : HilbertHalfSpace F) {v : RMComplexSpace F} (hv : (2 : ℕ) • v ∈ rmLattice P τ) :
    ∃ δ : RMTwoTorsionIndex P, v - rmTwoTorsionLift P τ δ ∈ rmLattice P τ := by
  classical
  obtain ⟨y, hy, hy_eq⟩ := hv
  have hy' := TauCeti.HilbertModular.mem_polarizationLattice.mp hy
  let x : Fin 2 → F := (2⁻¹ : F) • y
  have h2_mem : (2⁻¹ : F) ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  have hx0 : x 0 ∈ rmHalfIdeal0 F := by
    simpa [x, rmHalfIdeal0] using FractionalIdeal.mul_mem_mul h2_mem hy'.1
  have hx1 : x 1 ∈ rmHalfIdeal1 P := by
    rw [rmHalfIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]
    exact FractionalIdeal.mul_mem_mul h2_mem hy'.2
  have hv_eq : rmPeriodMap τ x = v := by
    have h2 : (2 : ℕ) • rmPeriodMap τ x = (2 : ℕ) • v := by
      rw [← hy_eq, ← map_nsmul, show (2 : ℕ) • x = y by ext j; simp [x]]
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, ← Nat.cast_smul_eq_nsmul ℝ 2] at h2
    exact (smul_right_inj (two_ne_zero' ℝ)).mp h2
  let δ : RMTwoTorsionIndex P := (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
  refine ⟨δ, ?_⟩
  by_cases hδ : δ = 0
  · have hx0L : x 0 ∈ rmLatIdeal0 (F := F) := by
      change (⟨x 0, hx0⟩ : rmHalfIdeal0 F) ∈ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)
      exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hδ)
    have hx1L : x 1 ∈ rmLatIdeal1 P := by
      change (⟨x 1, hx1⟩ : rmHalfIdeal1 P) ∈ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P)
      exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hδ)
    have hshift0 : rmTwoTorsionLift P τ δ = 0 := by simp [rmTwoTorsionLift, hδ]
    rw [hshift0, sub_zero, ← hv_eq]
    exact ⟨x, TauCeti.HilbertModular.mem_polarizationLattice.mpr
      ⟨hx0L, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ hx1L⟩, rfl⟩
  · have h0 : x 0 - (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈ rmLatIdeal0 (F := F) :=
      (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F))).mp
        (Quotient.out_eq δ.1).symm
    have h1 : x 1 - (Quotient.out δ.2 : rmHalfIdeal1 P).1 ∈ rmLatIdeal1 P :=
      (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P))).mp
        (Quotient.out_eq δ.2).symm
    have hshift : rmTwoTorsionLift P τ δ = rmPeriodMap τ
        ![(Quotient.out δ.1 : rmHalfIdeal0 F).1, (Quotient.out δ.2 : rmHalfIdeal1 P).1] := by
      simp [rmTwoTorsionLift, hδ]
    rw [← hv_eq, hshift, ← map_sub]
    exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
      ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩

theorem rmAutomorphyForm_riemannForm_eq_sub (e : F) (N : ℕ) (τ : HilbertHalfSpace F)
    (v u : RMComplexSpace F) :
    Complex.exp (rmAutomorphyForm e N τ v u - rmAutomorphyForm e N τ u v) =
      (rmAutomorphyForm e N τ).riemannPhase v u := by
  have hre : (rmAutomorphyForm e N τ v u - rmAutomorphyForm e N τ u v).re = 0 := by
    simp [Complex.sub_re, rmAutomorphyForm_re_symm]
  have him : (rmAutomorphyForm e N τ v u - rmAutomorphyForm e N τ u v).im =
      2 * Real.pi * (rmAutomorphyForm e N τ).riemannForm v u := by
    rw [riemannForm_def]; field_simp [Real.pi_ne_zero]
  rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp]
  congr 1; apply Complex.ext <;> simp [hre, him, mul_comm (2 * Real.pi)]

theorem thetaShift_rmShiftedThetaCoord (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F)
    (n r : ℕ) (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P)
    (v : RMComplexSpace F) (t : RMLevelIndex P e (r * r * n)) (x : RMComplexSpace F) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift v (rmShiftedThetaCoord P e n r τ δ t) x =
      Complex.exp (-rmAutomorphyForm e (r * r * n) τ (rmTwoTorsionLift P τ δ) x) *
        (rmAutomorphyForm e (r * r * n) τ).riemannPhase v (rmTwoTorsionLift P τ δ) *
        (rmAutomorphyForm e (r * r * n) τ).thetaShift v (rmLevelThetaCoord P e n r τ t)
          (x + rmTwoTorsionLift P τ δ) := by
  let B := rmAutomorphyForm e (r * r * n) τ
  rw [← rmAutomorphyForm_riemannForm_eq_sub e (r * r * n) τ v (rmTwoTorsionLift P τ δ)]
  simp only [rmShiftedThetaCoord, thetaShift_apply_apply, ← Complex.exp_add]
  have hexp_eq : -(B v x + B v v / 2) + -B (rmTwoTorsionLift P τ δ) (x + v) =
      (-B (rmTwoTorsionLift P τ δ) x + (B v (rmTwoTorsionLift P τ δ) - B (rmTwoTorsionLift P τ δ) v)) +
        -(B v (x + rmTwoTorsionLift P τ δ) + B v v / 2) := by
    simp only [map_add]; ring
  dsimp only [B] at hexp_eq
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add, hexp_eq, Complex.exp_add, mul_assoc,
    add_right_comm x v (rmTwoTorsionLift P τ δ)]

theorem rmMultiplier_add_mem_rmLattice' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {x : Fin 2 → F} (hx0 : x 0 ∈ rmDualIdeal0 P e (r * r * n)) {l : RMComplexSpace F}
    (hl : l ∈ rmLattice P τ) :
    rmMultiplier e (r * r * n) τ (rmPeriodMap τ x + l) =
      rmMultiplier e (r * r * n) τ (rmPeriodMap τ x) * rmMultiplier e (r * r * n) τ l *
        Complex.exp (Real.pi * Complex.I *
          ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmPeriodMap τ x) l : ℂ)) := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hNe : (((r * r * n : ℕ) : F) * e) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN0) (ne_zero_of_isTotallyPositive he.2.1)
  obtain ⟨y, hy, rfl⟩ := hl
  have hx0' : (((r * r * n : ℕ) : F) * e) * x 0 ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx0
    obtain ⟨z, hz, hxz⟩ := hx0; rwa [hxz, mul_inv_cancel_left₀ hNe]
  have hmem_dual : (((r * r * n : ℕ) : F) * e) * x 0 * y 1 ∈
      (FractionalIdeal.dual ℤ ℚ 1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [mul_assoc] using FractionalIdeal.mul_mem_mul hx0'
      (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).2
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp
    hmem_dual 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one] at hk
  have hk' : Algebra.trace ℚ F (((r * r * n : ℕ) : ℚ) • (e * x 0 * y 1)) = k := by
    rw [Rat.smul_def, Rat.cast_natCast]; convert hk.symm using 2; push_cast; ring
  rw [map_smul, smul_eq_mul] at hk'
  have htr : ((r * r * n : ℕ) : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * x 0 * y 1) : ℂ) = k := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_intCast]
      using congrArg (fun a : ℝ ↦ (a : ℂ)) (show ((r * r * n : ℕ) : ℝ) * ∑ w, realEmb w (e * x 0 * y 1) = k
        by rw [sum_realEmb_eq_trace]; exact_mod_cast hk')
  have harg (v : Fin 2 → F) : ∑ w : InfinitePlace F, ((r * r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
      (rmCoordX τ w (rmPeriodMap τ v) : ℂ) * (rmCoordY τ w (rmPeriodMap τ v) : ℂ) =
      ((r * r * n : ℕ) : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * v 0 * v 1) : ℂ) := by
    simp_rw [(rmCoord_rmPeriodMap τ v _).1, (rmCoord_rmPeriodMap τ v _).2, map_mul]
    simp only [Complex.ofReal_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hE : ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmPeriodMap τ x) (rmPeriodMap τ y) : ℂ) =
      ((r * r * n : ℕ) : ℂ) * (∑ w, (realEmb w (e * x 1 * y 0) : ℂ) -
        ∑ w, (realEmb w (e * x 0 * y 1) : ℂ)) := by
    rw [rmAutomorphyForm_riemannForm_periodMap]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ratCast,
      mul_sub, map_sub, map_mul, Complex.ofReal_sub, Finset.sum_sub_distrib, mul_assoc]
      using congrArg (fun a : ℝ ↦ (a : ℂ)) (congrArg (((r * r * n : ℕ) : ℝ) * ·)
        (sum_realEmb_eq_trace (e * (x 1 * y 0 - x 0 * y 1))).symm)
  simp only [rmMultiplier, ← Complex.exp_add, ← map_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, harg]
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, hE]
  have hsplit : ∑ w : InfinitePlace F, (realEmb w (e * (x + y) 0 * (x + y) 1) : ℂ) =
      ∑ w, (realEmb w (e * x 0 * x 1) : ℂ) + ∑ w, (realEmb w (e * y 0 * y 1) : ℂ) +
      ∑ w, (realEmb w (e * x 1 * y 0) : ℂ) + ∑ w, (realEmb w (e * x 0 * y 1) : ℂ) := by
    simp only [Pi.add_apply, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hexp : Real.pi * Complex.I * (((r * r * n : ℕ) : ℂ) * (∑ w, (realEmb w (e * x 0 * x 1) : ℂ) +
      ∑ w, (realEmb w (e * y 0 * y 1) : ℂ) + ∑ w, (realEmb w (e * x 1 * y 0) : ℂ) +
      ∑ w, (realEmb w (e * x 0 * y 1) : ℂ))) - (Real.pi * Complex.I *
      (((r * r * n : ℕ) : ℂ) * ∑ w, (realEmb w (e * x 0 * x 1) : ℂ)) + Real.pi * Complex.I *
      (((r * r * n : ℕ) : ℂ) * ∑ w, (realEmb w (e * y 0 * y 1) : ℂ)) + Real.pi * Complex.I *
      (((r * r * n : ℕ) : ℂ) * (∑ w, (realEmb w (e * x 1 * y 0) : ℂ) -
        ∑ w, (realEmb w (e * x 0 * y 1) : ℂ)))) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination (2 * Real.pi * Complex.I) * htr
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

theorem rmLevelThetaCoord_thetaShift_of_sub_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {u : RMComplexSpace F} {s : RMLevelIndex P e (r * r * n)}
    (hu : u - rmLevelLift P e (r * r * n) τ s ∈ rmLattice P τ)
    (t : RMLevelIndex P e (r * r * n)) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaCoord P e n r τ t) =
      (rmRescaledMult P e n r τ u *
        Complex.exp (-2 * Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) *
          ((rmAutomorphyForm e (r * r * n) τ).riemannForm u
            (rmLevelLift P e (r * r * n) τ t) : ℂ))) •
        rmLevelThetaCoord P e n r τ (s + t) := by
  classical
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  set M := Nat.card (RMLevelIndex P e (r * r * n))
  let B := rmAutomorphyForm e (r * r * n) τ; let lift := rmLevelLift P e (r * r * n) τ
  let l := u - lift s; have hl : l ∈ rmLattice P τ := hu
  have hu_eq : u = lift s + l := by dsimp [l]; abel
  have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ
  have hs_dual := rmLevelLift_mem_rmDualLattice P he hN0 τ s
  have ht_dual := rmLevelLift_mem_rmDualLattice P he hN0 τ t
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  have hM_odd_nat : Odd M := by
    have ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ
    rw [show M = Nat.card (rmDualTorsion P e (r * r * n) τ) from (Nat.card_congr eqv.toEquiv).symm,
      card_rmDualTorsion P he hN0 τ]
    exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM_odd : M = 2 * (M / 2) + 1 := by
    have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd_nat; omega
  have hχl : rmRescaledMult P e n r τ l = rmMultiplier e (r * r * n) τ l := by
    change rmMultiplier e (r * r * n) τ l ^ M = _
    rw [hM_odd, pow_add, pow_mul, pow_one, rmMultiplier_sq_eq_one P he.1 (r * r * n) τ l hl,
      one_pow, one_mul]
  obtain ⟨k₁, hk₁⟩ := hs_dual l hl
  have hexp_l : Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ))) =
      Complex.exp (Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)) ^ M := by
    rw [← Complex.exp_natCast_mul, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hM1 : (M : ℂ) + 1 = 2 * ((M / 2 : ℕ) : ℂ) + 2 := by exact_mod_cast (by omega : M + 1 = 2 * (M / 2) + 2)
    have h1 : -(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)) -
        (M : ℂ) * (Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)) =
        (-(((M / 2 : ℕ) : ℤ) * k₁ + k₁) : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [B, lift] at hk₁ ⊢; rw [hk₁]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_intCast]
      linear_combination -(Real.pi * Complex.I * (k₁ : ℂ)) * hM1
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  let xs : Fin 2 → F := ![if s.1 = 0 then 0 else rmThetaLift P e (r * r * n) s.1,
    if s.2 = 0 then 0 else rmDualLift1 P e (r * r * n) s.2]
  have hxs0 : xs 0 ∈ rmDualIdeal0 P e (r * r * n) := by
    dsimp [xs]; split_ifs
    · exact Submodule.zero_mem _
    · exact rmThetaLift_mem P e (r * r * n) _
  have hrm : rmRescaledMult P e n r τ u =
      Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ))) *
        rmMultiplier e (r * r * n) τ l * rmRescaledMult P e n r τ (lift s) := by
    have hpm : lift s = rmPeriodMap τ xs := rfl
    conv_lhs => rw [hu_eq, rmRescaledMult, hpm,
      rmMultiplier_add_mem_rmLattice' P he hn hr τ hxs0 hl, mul_pow, mul_pow]
    change _ * rmRescaledMult P e n r τ l * _ = _
    rw [← hpm, hχl, ← hexp_l]; dsimp [rmRescaledMult]; ring
  obtain ⟨k₂, hk₂⟩ := ht_dual l hl
  have hexp_t : Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
      (B.riemannForm (lift s) (lift t) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm u (lift t) : ℂ)) := by
    rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hE_sub : (B.riemannForm (lift s) (lift t) : ℂ) - B.riemannForm u (lift t) = (k₂ : ℂ) := by
      have hswap : B.riemannForm l (lift t) = -B.riemannForm (lift t) l := by
        simp [B, riemannForm_def, ← neg_div]
      rw [hu_eq, map_add, LinearMap.add_apply, hswap, hk₂]; simp [Complex.ofReal_intCast]
    have h1 : -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (lift s) (lift t) : ℂ) -
        -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm u (lift t) : ℂ) =
        (-(((M / 2 : ℕ) : ℤ) * k₂) : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      linear_combination (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ)) * hE_sub
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  rw [hu_eq, hAH.thetaShift_add_eq_smul_of_mem (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ t)
      (lift s) hl,
    rmLevelThetaCoord_thetaShift P he hn hr τ s t, smul_smul, ← hu_eq, hrm, hexp_t]
  congr 1; ring

theorem exists_periodMap_of_mem_rmDualLattice' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e (r * r * n) τ) :
    ∃ x : Fin 2 → F, x 0 ∈ rmDualIdeal0 P e (r * r * n) ∧
      x 1 ∈ rmDualIdeal1 e (r * r * n) ∧ rmPeriodMap τ x = u := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM_odd : Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
    rw [card_rmLevelIndex P he hN0]
    exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM0 : (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  obtain ⟨y, -, hy⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ hu
  have heq : rmPeriodMap τ ((Nat.card (RMLevelIndex P e (r * r * n)) : F)⁻¹ • y) = u :=
    (smul_right_inj (M := RMComplexSpace F) hM0).mp <| by
      rw [Nat.cast_smul_eq_nsmul ℝ _ u, ← hy, Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul F, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM_odd.pos.ne'), one_smul]
  have hx := (mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ _).mp
    (heq ▸ hu)
  exact ⟨_, hx.1, hx.2, heq⟩

theorem rmLevelLift_sub_periodMap_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ s - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈
      rmLattice P τ := by
  classical
  have h0 : (if s.1 = 0 then 0 else rmThetaLift P e n s.1) - rmThetaLift P e n s.1 ∈
      rmLatIdeal0 (F := F) := by
    by_cases h : s.1 = 0 <;> simp [h, rmThetaLift_zero_mem_lat]
  have h1 : (if s.2 = 0 then 0 else rmDualLift1 P e n s.2) - rmDualLift1 P e n s.2 ∈
      rmLatIdeal1 P := by
    split_ifs with h
    · rw [zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
        (show Submodule.Quotient.mk (Quotient.out s.2) = 0 from (Quotient.out_eq s.2).trans h)
    · simp
  rw [rmLevelLift, ← map_sub]
  exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
    ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩

theorem rmPeriodMap_sub_rmLevelLift_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) {x : Fin 2 → F} (hx0 : x 0 ∈ rmDualIdeal0 P e n)
    (hx1 : x 1 ∈ rmDualIdeal1 e n) :
    rmPeriodMap τ x -
        rmLevelLift P e n τ (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩) ∈
      rmLattice P τ := by
  let s : RMLevelIndex P e n :=
    (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
  have h0 : x 0 - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n))).mp (Quotient.out_eq s.1).symm
  have h1 : x 1 - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P :=
    (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
      (Quotient.out_eq s.2).symm
  have hpm : rmPeriodMap τ x - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈
      rmLattice P τ := by
    rw [← map_sub]
    exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
      ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
  simpa using sub_mem hpm (rmLevelLift_sub_periodMap_mem' P e n τ s)

theorem rmLevelLift_linComb_sub_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) {K : Type} [Fintype K] (a : K → 𝓞 F) (ν : K → RMLevelIndex P e n) :
    ∑ k : K, rmIntAction (a k) (rmLevelLift P e n τ (ν k)) -
        rmLevelLift P e n τ (∑ k : K, rmLevelIndexSmul P e n (a k) (ν k)) ∈ rmLattice P τ := by
  let xk (k : K) : Fin 2 → F := fun i ↦
    (a k : F) * ![rmThetaLift P e n (ν k).1, rmDualLift1 P e n (ν k).2] i
  have hsum1 : ∑ k : K, rmIntAction (a k) (rmLevelLift P e n τ (ν k)) -
      rmPeriodMap τ (∑ k : K, xk k) ∈ rmLattice P τ := by
    rw [map_sum, ← Finset.sum_sub_distrib]; refine (rmLattice P τ).sum_mem fun k _ ↦ ?_
    rw [show xk k = fun i ↦ (a k : F) * ![rmThetaLift P e n (ν k).1, rmDualLift1 P e n (ν k).2] i
        from rfl, ← rmIntAction_rmPeriodMap, ← map_sub]
    exact rmIntAction_mem_rmLattice P τ (a k) (rmLevelLift_sub_periodMap_mem' P e n τ (ν k))
  have hx0k (k : K) : xk k 0 ∈ rmDualIdeal0 P e n := by
    simpa [xk, rmDualIdeal0, Algebra.smul_def] using Submodule.smul_mem
      (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
      (a k) (rmThetaLift_mem P e n (ν k).1)
  have hx1k (k : K) : xk k 1 ∈ rmDualIdeal1 e n := by
    simpa [xk, rmDualIdeal1, rmDualLift1, Algebra.smul_def] using Submodule.smul_mem
      (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
      (a k) (Quotient.out (ν k).2).2
  have hx0 : (∑ k : K, xk k) 0 ∈ rmDualIdeal0 P e n := by
    rw [Finset.sum_apply]; exact (rmDualIdeal0 P e n).sum_mem fun k _ ↦ hx0k k
  have hx1 : (∑ k : K, xk k) 1 ∈ rmDualIdeal1 e n := by
    rw [Finset.sum_apply]; exact (rmDualIdeal1 e n).sum_mem fun k _ ↦ hx1k k
  have hmk : (Submodule.Quotient.mk ⟨(∑ k : K, xk k) 0, hx0⟩,
      Submodule.Quotient.mk ⟨(∑ k : K, xk k) 1, hx1⟩) =
      ∑ k : K, rmLevelIndexSmul P e n (a k) (ν k) := by
    have h0 : (⟨(∑ k, xk k) 0, hx0⟩ : rmDualIdeal0 P e n) = ∑ k, ⟨xk k 0, hx0k k⟩ := by
      ext; simp [Finset.sum_apply]
    have h1 : (⟨(∑ k, xk k) 1, hx1⟩ : rmDualIdeal1 e n) = ∑ k, ⟨xk k 1, hx1k k⟩ := by
      ext; simp [Finset.sum_apply]
    ext
    · rw [Prod.fst_sum, h0, ← Submodule.mkQ_apply]
      exact map_sum (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n)).mkQ _ _
    · rw [Prod.snd_sum, h1, ← Submodule.mkQ_apply]
      exact map_sum ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n)).mkQ _ _
  have htot := add_mem hsum1 (hmk ▸ rmPeriodMap_sub_rmLevelLift_mem' P e n τ hx0 hx1)
  rwa [sub_add_sub_cancel] at htot

end Lib.HilbertModularForms.Geometry.Engine
