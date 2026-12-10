module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspCharSubscheme
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finset.Functor
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Cusp Limit Vector of Level-`r² n` RM Theta Coordinates at `i∞`

Proves the `z = 0` Fourier formula for `rmLevelThetaCoord P e n r τ s 0`, computes its limit
`rmCuspLimitVec P e n r` along `atImInfty` supported on `rmCuspLimitH = {s | r • s.1 = 0}`,
proves lift-independence of the limiting phase, witnesses both sides of the `B0` binomial relation,
and deduces `rmCuspLimitVec ∈ rmCuspCharLocus` while excluding it from every `m = 1` locus.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ProjSpace
open scoped Pointwise Real nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section Base
variable {F : Type} [Field F] [NumberField F]

/-- Zero-preserving first coordinate lift of `s : RMLevelIndex P e N` into `(N e)⁻¹ P`. -/
def rmLevelLift0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : F :=
  open Classical in if s.1 = 0 then 0 else rmThetaLift P e N s.1

/-- Zero-preserving second coordinate lift of `s : RMLevelIndex P e N` into `(N e)⁻¹ 𝔡⁻¹`. -/
def rmLevelLift1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : F :=
  open Classical in if s.2 = 0 then 0 else rmDualLift1 P e N s.2

/-- Support subgroup `{s | r • s.1 = 0}` of the `i∞` cusp limit of level-`r² n` RM theta coords. -/
def rmCuspLimitH (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) :
    AddSubgroup (RMLevelIndex P e (r * r * n)) where
  carrier := {s | r • s.1 = 0}
  add_mem' ha hb := by change r • (_ + _) = 0; rw [smul_add, ha, hb, add_zero]
  zero_mem' := by change r • (0 : RMThetaIndex P e (r * r * n)) = 0; simp
  neg_mem' ha := by change r • (-_) = 0; rw [smul_neg, ha, neg_zero]

/-- Cusp limit vector `lim_{Im τ → ∞} rmLevelThetaCoord P e n r τ s 0`. -/
def rmCuspLimitVec (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (s : RMLevelIndex P e (r * r * n)) : ℂ :=
  open Classical in if r • s.1 = 0 then
    Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) *
      ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F
        (e * rmLevelLift0 P e (r * r * n) s * rmLevelLift1 P e (r * r * n) s) : ℂ))) else 0

theorem rmCuspLimitVec_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) :
    rmCuspLimitVec P e n r 0 = 1 := by classical simp [rmCuspLimitVec, rmLevelLift0]

theorem rmCuspLimitVec_eq_zero_of_notMem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {s : RMLevelIndex P e (r * r * n)} (hs : s ∉ rmCuspLimitH P e n r) :
    rmCuspLimitVec P e n r s = 0 := by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

private lemma rmLevelLift0_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : rmLevelLift0 P e N s ∈ rmDualIdeal0 P e N := by
  classical dsimp [rmLevelLift0]; split_ifs; exacts [zero_mem _, rmThetaLift_mem P e N s.1]
private lemma rmLevelLift1_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : rmLevelLift1 P e N s ∈ rmDualIdeal1 e N := by
  classical dsimp [rmLevelLift1]; split_ifs; exacts [zero_mem _, (Quotient.out s.2 : rmDualIdeal1 e N).2]
private lemma mk_rmLevelLift0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : (Submodule.Quotient.mk ⟨rmLevelLift0 P e N s, rmLevelLift0_mem P e N s⟩ : RMThetaIndex P e N) = s.1 := by
  classical by_cases h : s.1 = 0
  · simp only [rmLevelLift0, h, ↓reduceIte, Submodule.Quotient.mk_eq_zero]; exact zero_mem _
  · simp [rmLevelLift0, h, rmThetaLift]
private lemma mk_rmLevelLift1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : (Submodule.Quotient.mk ⟨rmLevelLift1 P e N s, rmLevelLift1_mem P e N s⟩ : RMDualIndex1 P e N) = s.2 := by
  classical by_cases h : s.2 = 0
  · simp only [rmLevelLift1, h, ↓reduceIte, Submodule.Quotient.mk_eq_zero]; exact zero_mem _
  · simp [rmLevelLift1, h, rmDualLift1]
private lemma rmCuspLimitVec_of_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) {s : RMLevelIndex P e (r * r * n)} (hs : s ∈ rmCuspLimitH P e n r) :
    rmCuspLimitVec P e n r s = Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * rmLevelLift0 P e (r * r * n) s * rmLevelLift1 P e (r * r * n) s) : ℂ))) := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
private lemma exists_int_of_rat_mem_lat0 {q : ℚ} (hq : (q : F) ∈ rmLatIdeal0 (F := F)) : ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq
  exact IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp (by rw [← (by simpa using hx : (x : F) = algebraMap ℚ F q)]; exact x.2))
private lemma exists_int_trace_lat0_dual1 {e : F} (he0 : e ≠ 0) {N : ℕ} (hN : N ≠ 0) {u v : F} (hu : u ∈ rmLatIdeal0 (F := F)) (hv : v ∈ rmDualIdeal1 e N) :
    ∃ k : ℤ, (N : ℚ) * Algebra.trace ℚ F (e * u * v) = k := by
  have hv' : ((N : F) * e) * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hv
    obtain ⟨y, hy, rfl⟩ := hv; rwa [mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN) he0)]
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp (by simpa only [one_mul] using FractionalIdeal.mul_mem_mul (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) hv') 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one, show u * (((N : F) * e) * v) = (N : ℚ) • (e * u * v) by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul] at hk; exact ⟨k, hk.symm⟩
private lemma exists_int_trace_dual0_lat1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he0 : e ≠ 0) {N : ℕ} (hN : N ≠ 0) {u v : F} (hu : u ∈ rmDualIdeal0 P e N) (hv : v ∈ rmLatIdeal1 P) :
    ∃ k : ℤ, (N : ℚ) * Algebra.trace ℚ F (e * u * v) = k := by
  have hu' : ((N : F) * e) * u ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hu
    obtain ⟨y, hy, rfl⟩ := hu; rwa [mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN) he0)]
  have hv' : v ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    change v ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) at hv; rwa [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal] at hv
  have hmul : (((N : F) * e) * u) * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by have h := FractionalIdeal.mul_mem_mul hu' hv'; rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at h
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hmul 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one, show ((N : F) * e) * u * v = (N : ℚ) • (e * u * v) by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul] at hk; exact ⟨k, hk.symm⟩
private lemma exists_dual_one_trace_one : ∃ δ : F, δ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ Algebra.trace ℚ F δ = 1 := by
  classical
  let S : Submodule ℤ (𝓞 F) := Submodule.span ℤ {(1 : 𝓞 F)}; let Q := (𝓞 F) ⧸ S
  have htf : Module.IsTorsionFree ℤ Q := Module.isTorsionFree_iff_smul_eq_zero.mpr fun k q hkq ↦ or_iff_not_imp_left.mpr fun hk ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q; rw [← Submodule.Quotient.mk_smul] at hkq; rw [Submodule.Quotient.mk_eq_zero] at hkq ⊢
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hkq; have hmF : (m : F) = (k : F) * (x : F) := by simpa [zsmul_eq_mul] using congrArg (algebraMap (𝓞 F) F) hm
    have hkF : (k : F) ≠ 0 := Int.cast_ne_zero.mpr hk
    obtain ⟨z, hz⟩ := exists_int_of_rat_mem_lat0 (q := m / k) <| show ((m / k : ℚ) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) from
      (by push_cast; rw [hmF, mul_div_cancel_left₀ _ hkF] : ((m / k : ℚ) : F) = (x : F)) ▸ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨z, Subtype.ext <| by
      have hzF : (z : F) = (m : F) / (k : F) := by exact_mod_cast congrArg (algebraMap ℚ F) hz
      change algebraMap (𝓞 F) F (z • 1) = (x : F); rw [map_zsmul, map_one, zsmul_eq_mul, mul_one, hzF, hmF, mul_div_cancel_left₀ _ hkF]⟩
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ Q; choose secFun hsecFun using fun i ↦ Submodule.Quotient.mk_surjective S (bQ i)
  let sec : Q →ₗ[ℤ] 𝓞 F := bQ.constr ℤ secFun; have hsec : S.mkQ.comp sec = LinearMap.id := bQ.ext fun i ↦ by simp [sec, hsecFun]
  let p : 𝓞 F →ₗ[ℤ] S := LinearMap.codRestrict S (LinearMap.id - sec.comp S.mkQ) fun x ↦ (Submodule.Quotient.mk_eq_zero S).mp <| by change S.mkQ (x - sec (S.mkQ x)) = 0; rw [map_sub, ← LinearMap.comp_apply, hsec, LinearMap.id_apply, sub_self]
  let eS : ℤ ≃ₗ[ℤ] S := LinearEquiv.toSpanNonzeroSingleton ℤ (𝓞 F) (1 : 𝓞 F) one_ne_zero; let φ : 𝓞 F →ₗ[ℤ] ℤ := eS.symm.toLinearMap.comp p
  have hφ1 : φ 1 = 1 := by
    have hp1 : p 1 = eS 1 := Subtype.ext <| by change (1 : 𝓞 F) - sec (S.mkQ 1) = (1 : ℤ) • (1 : 𝓞 F); rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton 1)), map_zero, sub_zero, one_smul]
    simp [φ, hp1]
  let I₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1; let b := basisOfFractionalIdeal F I₁
  choose b' hb' using fun j ↦ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ((mem_span_basisOfFractionalIdeal (K := F) (I := I₁)).mp (Submodule.subset_span ⟨j, rfl⟩))
  let δ := (dualEquiv I₁).symm fun j ↦ φ (b' j); refine ⟨δ.1, δ.2, ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := F) (I := I₁)).mpr (FractionalIdeal.one_mem_one _))
  have hc1 : ∑ j, c j • b j = (1 : F) := by simpa [Finsupp.sum_fintype] using hc
  have hc1' : ∑ j, c j • b' j = (1 : 𝓞 F) := Subtype.ext <| by change algebraMap (𝓞 F) F (∑ j, c j • b' j) = 1; rw [map_sum]; simp_rw [map_zsmul, hb']; exact hc1
  have hδj (j) : Algebra.trace ℚ F (δ.1 * b j) = (φ (b' j) : ℚ) := by rw [← dualEquiv_apply I₁ δ j]; simp [δ]
  calc Algebra.trace ℚ F δ.1 = Algebra.trace ℚ F (δ.1 * ∑ j, c j • b j) := by rw [hc1, mul_one]
    _ = ∑ j, (c j : ℚ) * Algebra.trace ℚ F (δ.1 * b j) := by rw [Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]
    _ = ((φ (∑ j, c j • b' j) : ℤ) : ℚ) := by rw [map_sum, Int.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hδj, map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_id]
    _ = 1 := by rw [hc1', hφ1, Int.cast_one]

end Base

section TotallyReal
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma odd_card_rmLevelIndex' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
  rw [card_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow

theorem rmLevelThetaCoord_zero_eq_fourier (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) :
    rmLevelThetaCoord P e n r τ s 0 =
      Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) *
          (Algebra.trace ℚ F (e * rmLevelLift0 P e (r * r * n) s * rmLevelLift1 P e (r * r * n) s) : ℂ))) *
        ∑' m : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((m : F) + (r : F) * rmLevelLift0 P e (r * r * n) s) : ℂ) ^ 2 * (τ w : ℂ) +
              2 * (realEmb w ((m : F) + (r : F) * rmLevelLift0 P e (r * r * n) s) : ℂ) * ((r : ℂ) * (realEmb w (rmLevelLift1 P e (r * r * n) s) : ℂ)))) := by
  let _ := hr; let a := rmLevelLift0 P e (r * r * n) s; let b := rmLevelLift1 P e (r * r * n) s; let u : RMComplexSpace F := rmPeriodMap τ ![a, b]
  have htr : (Algebra.trace ℚ F (e * a * b) : ℂ) = ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w a : ℂ) * (realEmb w b : ℂ) := by
    rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_mul]
  have hsplit : (rmRescaledMult P e n r τ u)⁻¹ * (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ u 0 + rmAutomorphyForm e (r * r * n) τ u u / 2)) * rmGaussFactor e n τ ((r : ℂ) • (0 + u))) =
      Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * a * b) : ℂ))) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) * ((realEmb w a : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w a : ℂ) * (realEmb w b : ℂ))) := by
    rw [show rmGaussFactor e n τ ((r : ℂ) • (0 + u)) = rmGaussFactor e (r * r * n) τ u by simp only [zero_add, rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
      rmRescaledMult, rmMultiplier, rmGaussFactor, ← Complex.exp_natCast_mul, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, htr]; congr 1
    simp only [rmAutomorphyForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Nat.cast_add, Nat.cast_one, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
    have huw : u w = (realEmb w a : ℂ) * (τ w : ℂ) + (realEmb w b : ℂ) := by simp [u, rmPeriodMap]
    have hconj : starRingEnd ℂ (u w) = (realEmb w a : ℂ) * ((τ w).re - Complex.I * (τ w).im) + (realEmb w b : ℂ) := by rw [huw, htau]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [(rmCoord_rmPeriodMap τ ![a, b] w).1, (rmCoord_rmPeriodMap τ ![a, b] w).2, hconj, huw, htau]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; field_simp [him]; ring
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
  change (rmRescaledMult P e n r τ u)⁻¹ * (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ u 0 + rmAutomorphyForm e (r * r * n) τ u u / 2)) *
    (rmGaussFactor e n τ ((r : ℂ) • (0 + u)) * rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • (0 + u)))) = _
  rw [show rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • (0 + u)) = rmClassicalTheta e n τ 0 ((r : ℂ) • u) by change (a₀ : F) = rmThetaLift P e n 0 at ha₀; rw [zero_add, ← ha₀, ← zero_add (a₀ : F), rmClassicalTheta_add_int],
    ← mul_assoc _ (rmGaussFactor _ _ _ _), ← mul_assoc, hsplit, mul_assoc, rmClassicalTheta, ← (summable_rmThetaTerm he.2.1 hn.pos.ne' τ 0 ((r : ℂ) • u)).tsum_mul_left]
  congr 1; refine tsum_congr fun m ↦ ?_; rw [rmThetaTerm, ← Complex.exp_add]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, add_zero, u, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]; push_cast; ring

theorem rmCuspLimitH_ne_top (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hr1 : 1 < r) (hn : Odd n) (hr : Odd r) : rmCuspLimitH P e n r ≠ ⊤ := by
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  have ha₂ : ((r * r : ℕ) : F)⁻¹ ∈ rmDualIdeal0 P e (r * r * n) := by
    simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨(n : F) * e, by simpa [Algebra.smul_def] using ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (n : 𝓞 F) he.1, by simp only [Nat.cast_mul]; field_simp [hr0, Nat.cast_ne_zero.mpr hn.pos.ne', ne_zero_of_isTotallyPositive he.2.1]⟩
  intro htop; have hmem : (Submodule.Quotient.mk ⟨_, ha₂⟩, (0 : RMDualIndex1 P e (r * r * n))) ∈ rmCuspLimitH P e n r := htop.symm ▸ trivial
  have hlat : (r : F) * ((r * r : ℕ) : F)⁻¹ ∈ rmLatIdeal0 (F := F) := by
    change r • (Submodule.Quotient.mk ⟨_, ha₂⟩ : RMThetaIndex P e (r * r * n)) = 0 at hmem
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap] at hmem; simpa [nsmul_eq_mul] using hmem
  obtain ⟨z, hz⟩ := exists_int_of_rat_mem_lat0 (q := (r : ℚ)⁻¹) <| by convert hlat using 1; simp only [Nat.cast_mul, Rat.cast_inv, Rat.cast_natCast]; field_simp [hr0]
  exact absurd (Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp ⟨z, by rw [mul_comm, Int.cast_injective (α := ℚ) (by push_cast; rw [hz, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.pos.ne')] : ((z * (r : ℤ) : ℤ) : ℚ) = ((1 : ℤ) : ℚ))]; rfl⟩)) (by omega)

theorem tendsto_rmLevelThetaCoord_zero_atImInfty (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) :
    Tendsto (fun τ ↦ rmLevelThetaCoord P e n r τ s 0) (atImInfty (F := F)) (𝓝 (rmCuspLimitVec P e n r s)) := by
  classical
  let a := rmLevelLift0 P e (r * r * n) s; let b := rmLevelLift1 P e (r * r * n) s; let z₀ : RMComplexSpace F := fun w ↦ (r : ℂ) * (realEmb w b : ℂ)
  let phase : ℂ := Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * a * b) : ℂ)))
  have hnorm (τ : HilbertHalfSpace F) (m : 𝓞 F) : ‖rmThetaTerm e n τ ((r : F) * a) z₀ m‖ = Real.exp (-∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e * (realEmb w ((m : F) + (r : F) * a)) ^ 2 * (τ w).im) := by
    rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_sum, mul_neg, Finset.mul_sum]
    exact congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ by simp [z₀, sq, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]; ring))
  let τ₁ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩; let bound : 𝓞 F → ℝ := fun m ↦ ‖rmThetaTerm e n τ₁ ((r : F) * a) z₀ m‖
  have hsum_bd : Summable bound := (summable_rmThetaTerm he.2.1 hn.pos.ne' τ₁ ((r : F) * a) z₀).norm
  let lim : 𝓞 F → ℂ := fun m ↦ if (m : F) + (r : F) * a = 0 then 1 else 0
  have hlim_bd (m : 𝓞 F) : ‖lim m‖ ≤ bound m := by dsimp [lim, bound]; rw [hnorm]; split_ifs with hm <;> simp [hm, (Real.exp_pos _).le]
  have him (w : InfinitePlace F) : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap : Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) w
  have hbound : ∀ᶠ τ in atImInfty, ∀ m : 𝓞 F, ‖rmThetaTerm e n τ ((r : F) * a) z₀ m‖ ≤ bound m := by
    filter_upwards [Filter.eventually_all.mpr fun w ↦ (him w).eventually_ge_atTop 1] with τ hτ m
    dsimp [bound]; rw [hnorm, hnorm]; refine Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun w _ ↦ ?_))
    rw [show (τ₁ w).im = 1 from Complex.I_im]; exact mul_le_mul_of_nonneg_left (hτ w) (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le) (sq_nonneg _))
  have hterm (m : 𝓞 F) : Tendsto (fun τ ↦ rmThetaTerm e n τ ((r : F) * a) z₀ m) atImInfty (𝓝 (lim m)) := by
    dsimp [lim]; split_ifs with hm
    · exact (funext fun τ ↦ by simp [rmThetaTerm, hm] : (fun τ ↦ rmThetaTerm e n τ ((r : F) * a) z₀ m) = fun _ ↦ 1) ▸ tendsto_const_nhds
    · let w₀ : InfinitePlace F := Classical.arbitrary _
      have hw₀ : 0 < Real.pi * (n : ℝ) * realEmb w₀ e * (realEmb w₀ ((m : F) + (r : F) * a)) ^ 2 :=
        mul_pos (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn.pos)) (NumberField.isTotallyPositive_iff.mp he.2.1 w₀ (IsTotallyReal.isReal w₀))) (sq_pos_iff.mpr fun h0 ↦ hm ((injective_iff_map_eq_zero (realEmb w₀)).mp (RingHom.injective _) _ h0))
      refine squeeze_zero_norm (fun τ ↦ ?_) (Real.tendsto_exp_atBot.comp ((him w₀).const_mul_atTop_of_neg (neg_lt_zero.mpr hw₀)))
      rw [hnorm]; exact Real.exp_le_exp.mpr <| by
        have hle := Finset.single_le_sum (f := fun w : InfinitePlace F ↦ Real.pi * (n : ℝ) * realEmb w e * (realEmb w ((m : F) + (r : F) * a)) ^ 2 * (τ w).im)
          (fun w _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le) (sq_nonneg _)) (τ w).im_pos.le) (Finset.mem_univ w₀); linarith
  have htsum : Tendsto (fun τ ↦ ∑' m : 𝓞 F, rmThetaTerm e n τ ((r : F) * a) z₀ m) atImInfty (𝓝 (∑' m : 𝓞 F, lim m)) := by
    have hlim_sum : Summable lim := Summable.of_norm_bounded hsum_bd hlim_bd; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun m ↦ 2 * bound m))).2 (ε / 2) (half_pos hε))
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_finsetSum T fun m _ ↦ hterm m)) (ε / 2) (half_pos hε), hbound] with τ hτf hτb
    have hτ_sum := Summable.of_norm_bounded hsum_bd hτb
    have htail : ‖∑' m : (Tᶜ : Set (𝓞 F)), (rmThetaTerm e n τ ((r : F) * a) z₀ m.1 - lim m.1)‖ < ε / 2 :=
      (tsum_of_norm_bounded ((hsum_bd.mul_left 2).subtype _).hasSum fun m ↦ by simpa only [Function.comp_apply] using (norm_sub_le _ _).trans (by linarith [hτb m.1, hlim_bd m.1])).trans_lt (hT T le_rfl)
    rw [dist_eq_norm, ← hτ_sum.tsum_sub hlim_sum, ← (hτ_sum.sub hlim_sum).sum_add_tsum_compl (s := T)]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (by rwa [Finset.sum_sub_distrib, ← dist_eq_norm]) htail).trans_eq (add_halves ε))
  have hmem_iff : (r : F) * a ∈ rmLatIdeal0 (F := F) ↔ r • s.1 = 0 := by rw [← mk_rmLevelLift0 P e (r * r * n) s, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap]; simp [nsmul_eq_mul, a]
  have hlim_val : phase * (∑' m : 𝓞 F, lim m) = rmCuspLimitVec P e n r s := by
    dsimp [rmCuspLimitVec]; split_ifs with hs
    · obtain ⟨m₀, hm₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hmem_iff.mpr hs)
      rw [tsum_eq_single (-m₀) (fun m hm ↦ by simp only [lim, show (m : F) + (r : F) * a ≠ 0 from fun h0 ↦ hm <| Subtype.ext <| by change (m : F) = algebraMap (𝓞 F) F (-m₀); rw [map_neg, hm₀]; exact eq_neg_of_add_eq_zero_left h0, ↓reduceIte])]
      simp only [lim, show ((-m₀ : 𝓞 F) : F) + (r : F) * a = 0 by change algebraMap (𝓞 F) F (-m₀) + _ = 0; rw [map_neg, hm₀, neg_add_cancel], ↓reduceIte, mul_one]; rfl
    · simp only [lim, show ∀ m : 𝓞 F, (m : F) + (r : F) * a ≠ 0 from fun m h0 ↦ hs <| hmem_iff.mp <| (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨-m, by change algebraMap (𝓞 F) F (-m) = (r : F) * a; rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h0).symm⟩, ↓reduceIte, tsum_zero, mul_zero]
  rw [show (fun τ ↦ rmLevelThetaCoord P e n r τ s 0) = fun τ ↦ phase * ∑' m, rmThetaTerm e n τ ((r : F) * a) z₀ m from funext fun τ ↦ rmLevelThetaCoord_zero_eq_fourier P he hn hr τ s, ← hlim_val]; exact tendsto_const_nhds.mul htsum

theorem rmCuspPhase_eq_of_lifts (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n))
    {a' b' : F} (ha' : a' ∈ rmDualIdeal0 P e (r * r * n)) (hb' : b' ∈ rmDualIdeal1 e (r * r * n))
    (hs1 : (Submodule.Quotient.mk ⟨a', ha'⟩ : RMThetaIndex P e (r * r * n)) = s.1) (hs2 : (Submodule.Quotient.mk ⟨b', hb'⟩ : RMDualIndex1 P e (r * r * n)) = s.2) :
    Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * a' * b') : ℂ))) =
      Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * rmLevelLift0 P e (r * r * n) s * rmLevelLift1 P e (r * r * n) s) : ℂ))) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let a := rmLevelLift0 P e (r * r * n) s; let b := rmLevelLift1 P e (r * r * n) s
  obtain ⟨k₁, hk₁⟩ := exists_int_trace_lat0_dual1 he0 hN0 (u := a' - a) ((Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r * r * n)))).mp (hs1.trans (mk_rmLevelLift0 P e (r * r * n) s).symm)) hb'
  obtain ⟨k₂, hk₂⟩ := exists_int_trace_dual0_lat1 P he0 hN0 (v := b' - b) (rmLevelLift0_mem P e (r * r * n) s) ((Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e (r * r * n)))).mp (hs2.trans (mk_rmLevelLift1 P e (r * r * n) s).symm))
  obtain ⟨c, hc⟩ := odd_card_rmLevelIndex' P he hn hr
  have hM1 : ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) = 2 * ((c + 1 : ℕ) : ℂ) := by exact_mod_cast (show Nat.card (RMLevelIndex P e (r * r * n)) + 1 = 2 * (c + 1) by omega)
  have htrC : ((r * r * n : ℕ) : ℂ) * ((Algebra.trace ℚ F (e * a' * b') : ℂ) - (Algebra.trace ℚ F (e * a * b) : ℂ)) = (k₁ : ℂ) + (k₂ : ℂ) := by
    exact_mod_cast congrArg (algebraMap ℚ ℂ) (show ((r * r * n : ℕ) : ℚ) * (Algebra.trace ℚ F (e * a' * b') - Algebra.trace ℚ F (e * a * b)) = (k₁ : ℚ) + (k₂ : ℚ) by
      rw [← map_sub, show e * a' * b' - e * a * b = e * (a' - a) * b' + e * a * (b' - b) by ring, map_add, mul_add, hk₁, hk₂])
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
    show -(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * a' * b') : ℂ)) -
      -(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * a * b) : ℂ)) =
      (-((c + 1 : ℕ) : ℤ) * (k₁ + k₂) : ℤ) * (2 * Real.pi * Complex.I) by rw [hM1]; push_cast at htrC ⊢; linear_combination -(Real.pi * Complex.I * ((c : ℂ) + 1) * 2) * htrC, Complex.exp_int_mul_two_pi_mul_I]

theorem rmCuspLimitVec_pow_binomial (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    [Fintype (RMLevelIndex P e (r * r * n))] (h₁ h₂ : rmCuspLimitH P e n r) :
    (rmCuspLimitVec P e n r h₁.1 * rmCuspLimitVec P e n r h₂.1) ^ (2 * Fintype.card (RMLevelIndex P e (r * r * n))) =
      (rmCuspLimitVec P e n r 0 * rmCuspLimitVec P e n r (h₁.1 + h₂.1)) ^ (2 * Fintype.card (RMLevelIndex P e (r * r * n))) := by
  let N := r * r * n; let M := Nat.card (RMLevelIndex P e N); have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let a₁ := rmLevelLift0 P e N h₁.1; let b₁ := rmLevelLift1 P e N h₁.1; let a₂ := rmLevelLift0 P e N h₂.1; let b₂ := rmLevelLift1 P e N h₂.1
  have hlat (h : rmCuspLimitH P e n r) : (M : F) * rmLevelLift0 P e N h.1 ∈ rmLatIdeal0 (F := F) := by
    have hq : M • h.1.1 = 0 := congrArg Prod.fst (card_nsmul_eq_zero' (x := h.1))
    rw [← mk_rmLevelLift0 P e N h.1, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    change (M • rmLevelLift0 P e N h.1 : F) ∈ rmLatIdeal0 at hq; rwa [nsmul_eq_mul] at hq
  obtain ⟨k₁, hk₁⟩ := exists_int_trace_lat0_dual1 he0 hN0 (hlat h₁) (rmLevelLift1_mem P e N h₂.1)
  obtain ⟨k₂, hk₂⟩ := exists_int_trace_lat0_dual1 he0 hN0 (hlat h₂) (rmLevelLift1_mem P e N h₁.1)
  have hsum_vec : rmCuspLimitVec P e n r (h₁.1 + h₂.1) = Complex.exp (-(Real.pi * Complex.I * ((M + 1 : ℕ) : ℂ) * (N : ℂ) * (Algebra.trace ℚ F (e * (a₁ + a₂) * (b₁ + b₂)) : ℂ))) := by
    rw [rmCuspLimitVec_of_mem P e n r (add_mem h₁.2 h₂.2)]
    exact (rmCuspPhase_eq_of_lifts P he hn hr (h₁.1 + h₂.1) (add_mem (rmLevelLift0_mem P e N h₁.1) (rmLevelLift0_mem P e N h₂.1)) (add_mem (rmLevelLift1_mem P e N h₁.1) (rmLevelLift1_mem P e N h₂.1))
      (by rw [show (⟨a₁ + a₂, _⟩ : rmDualIdeal0 P e N) = ⟨a₁, rmLevelLift0_mem P e N h₁.1⟩ + ⟨a₂, rmLevelLift0_mem P e N h₂.1⟩ from rfl, Submodule.Quotient.mk_add, mk_rmLevelLift0, mk_rmLevelLift0]; rfl)
      (by rw [show (⟨b₁ + b₂, _⟩ : rmDualIdeal1 e N) = ⟨b₁, rmLevelLift1_mem P e N h₁.1⟩ + ⟨b₂, rmLevelLift1_mem P e N h₂.1⟩ from rfl, Submodule.Quotient.mk_add, mk_rmLevelLift1, mk_rmLevelLift1]; rfl)).symm
  have htrC : (M : ℂ) * (N : ℂ) * ((Algebra.trace ℚ F (e * (a₁ + a₂) * (b₁ + b₂)) : ℂ) - (Algebra.trace ℚ F (e * a₁ * b₁) : ℂ) - (Algebra.trace ℚ F (e * a₂ * b₂) : ℂ)) = (k₁ : ℂ) + (k₂ : ℂ) := by
    exact_mod_cast congrArg (algebraMap ℚ ℂ) (show (M : ℚ) * (N : ℚ) * (Algebra.trace ℚ F (e * (a₁ + a₂) * (b₁ + b₂)) - Algebra.trace ℚ F (e * a₁ * b₁) - Algebra.trace ℚ F (e * a₂ * b₂)) = (k₁ : ℚ) + (k₂ : ℚ) by
      rw [← map_sub, ← map_sub, mul_comm (M : ℚ) (N : ℚ), mul_assoc, ← smul_eq_mul (M : ℚ), ← map_smul,
        show (M : ℚ) • (e * (a₁ + a₂) * (b₁ + b₂) - e * a₁ * b₁ - e * a₂ * b₂) = e * ((M : F) * a₁) * b₂ + e * ((M : F) * a₂) * b₁ by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_add, mul_add, hk₁, hk₂])
  rw [show Fintype.card (RMLevelIndex P e (r * r * n)) = M from Nat.card_eq_fintype_card.symm, rmCuspLimitVec_zero, one_mul, hsum_vec, rmCuspLimitVec_of_mem P e n r h₁.2,
    rmCuspLimitVec_of_mem P e n r h₂.2, ← Complex.exp_add, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
    show ((2 * M : ℕ) : ℂ) * (-(Real.pi * Complex.I * ((M + 1 : ℕ) : ℂ) * (N : ℂ) * (Algebra.trace ℚ F (e * a₁ * b₁) : ℂ)) + -(Real.pi * Complex.I * ((M + 1 : ℕ) : ℂ) * (N : ℂ) * (Algebra.trace ℚ F (e * a₂ * b₂) : ℂ))) -
        ((2 * M : ℕ) : ℂ) * -(Real.pi * Complex.I * ((M + 1 : ℕ) : ℂ) * (N : ℂ) * (Algebra.trace ℚ F (e * (a₁ + a₂) * (b₁ + b₂)) : ℂ)) =
        (((M + 1 : ℕ) : ℤ) * (k₁ + k₂) : ℤ) * (2 * Real.pi * Complex.I) by push_cast at htrC ⊢; linear_combination (2 * Real.pi * Complex.I * ((M : ℂ) + 1)) * htrC, Complex.exp_int_mul_two_pi_mul_I]

theorem exists_rmCuspLimitVec_linear_binomial_ne (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hr1 : 1 < r) (hn : Odd n) (hr : Odd r) :
    ∃ h₁ h₂ : rmCuspLimitH P e n r, rmCuspLimitVec P e n r h₁.1 * rmCuspLimitVec P e n r h₂.1 ≠ rmCuspLimitVec P e n r 0 * rmCuspLimitVec P e n r (h₁.1 + h₂.1) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1; have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  obtain ⟨δ, hδ_mem, hδ_tr⟩ := exists_dual_one_trace_one (F := F)
  have ha₁ : (r : F)⁻¹ ∈ rmDualIdeal0 P e (r * r * n) := by
    simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨((r * n : ℕ) : F) * e, by simpa [Algebra.smul_def] using ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem ((r * n : ℕ) : 𝓞 F) he.1, by simp only [Nat.cast_mul]; field_simp [hr0, Nat.cast_ne_zero.mpr hn.pos.ne', he0]⟩
  have hb₂ : (((r * r * n : ℕ) : F) * e)⁻¹ * δ ∈ rmDualIdeal1 e (r * r * n) := by
    simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]; exact ⟨δ, hδ_mem, rfl⟩
  let h₁ : rmCuspLimitH P e n r := ⟨(Submodule.Quotient.mk ⟨_, ha₁⟩, 0), by
    change r • (Submodule.Quotient.mk ⟨_, ha₁⟩ : RMThetaIndex P e (r * r * n)) = 0; rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap]
    change (r • ((r : F)⁻¹) : F) ∈ rmLatIdeal0; rw [nsmul_eq_mul, mul_inv_cancel₀ hr0]; exact FractionalIdeal.one_mem_one (𝓞 F)⁰⟩
  let h₂ : rmCuspLimitH P e n r := ⟨(0, Submodule.Quotient.mk ⟨_, hb₂⟩), by change r • (0 : RMThetaIndex P e (r * r * n)) = 0; simp⟩
  refine ⟨h₁, h₂, fun heq ↦ ?_⟩
  have hv12 : rmCuspLimitVec P e n r (h₁.1 + h₂.1) = Complex.exp (-(Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * (r : F)⁻¹ * ((((r * r * n : ℕ) : F) * e)⁻¹ * δ)) : ℂ))) := by
    rw [rmCuspLimitVec_of_mem P e n r (add_mem h₁.2 h₂.2)]; exact (rmCuspPhase_eq_of_lifts P he hn hr (h₁.1 + h₂.1) ha₁ hb₂ (by simp [h₁, h₂]) (by simp [h₁, h₂])).symm
  rw [show rmCuspLimitVec P e n r h₁.1 = 1 by rw [rmCuspLimitVec_of_mem P e n r h₁.2]; simp [rmLevelLift1, h₁],
    show rmCuspLimitVec P e n r h₂.1 = 1 by rw [rmCuspLimitVec_of_mem P e n r h₂.2]; simp [rmLevelLift0, h₂], rmCuspLimitVec_zero, one_mul, one_mul, hv12] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq.symm; obtain ⟨c, hc⟩ := odd_card_rmLevelIndex' P he hn hr
  have htr : Algebra.trace ℚ F (e * (r : F)⁻¹ * ((((r * r * n : ℕ) : F) * e)⁻¹ * δ)) = ((r : ℚ) * ((r * r * n : ℕ) : ℚ))⁻¹ := by
    rw [show e * (r : F)⁻¹ * ((((r * r * n : ℕ) : F) * e)⁻¹ * δ) = (((r : ℚ) * ((r * r * n : ℕ) : ℚ))⁻¹ : ℚ) • δ by rw [Rat.smul_def, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; field_simp [he0, hr0, Nat.cast_ne_zero.mpr hN0], map_smul, hδ_tr, smul_eq_mul, mul_one]
  have hM1 : ((Nat.card (RMLevelIndex P e (r * r * n)) + 1 : ℕ) : ℂ) = 2 * ((c + 1 : ℕ) : ℂ) := by exact_mod_cast (show Nat.card (RMLevelIndex P e (r * r * n)) + 1 = 2 * (c + 1) by omega)
  have hrc : -((c : ℂ) + 1) = (k : ℂ) * (r : ℂ) := by
    have h1 : -(((c : ℂ) + 1) / (r : ℂ)) = (k : ℂ) := mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) <| by
      rw [mul_comm (2 * Real.pi * Complex.I) (k : ℂ), ← hk, hM1, htr]; push_cast; field_simp [Nat.cast_ne_zero.mpr hr.pos.ne', Nat.cast_ne_zero.mpr hn.pos.ne']
    have h2 := congrArg (· * (r : ℂ)) h1; rwa [neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.pos.ne')] at h2
  have hdvd_c : r ∣ c + 1 := Int.natCast_dvd_natCast.mp ⟨-k, Int.cast_injective (α := ℂ) <| by push_cast; linear_combination -hrc⟩
  have hdvd_M : r ∣ Nat.card (RMLevelIndex P e (r * r * n)) := by
    rw [card_rmLevelIndex P he hN0]; exact dvd_pow (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right r r) n) (Module.finrank_pos (R := ℚ) (M := F)).ne') _) two_ne_zero
  exact absurd (Nat.le_of_dvd one_pos ((Nat.dvd_add_right hdvd_M).mp <| by rw [show Nat.card (RMLevelIndex P e (r * r * n)) + 1 = 2 * (c + 1) by omega]; exact dvd_mul_of_dvd_right hdvd_c 2)) (by omega)

theorem rmCuspLimitVec_mem_cuspCharClosed (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    [Fintype (RMLevelIndex P e (r * r * n))] {O : Type} [CommRing O]
    (t : Spec (CommRingCat.of ℂ) ⟶ ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (CommRingCat.of O))
    (ht : ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords t
      (rmCuspLimitVec P e n r)) :
    t (IsLocalRing.closedPoint ℂ) ∈
      cuspCharClosed O (rmCuspLimitH P e n r) 0 (2 * Fintype.card (RMLevelIndex P e (r * r * n))) :=
  coords_landsIn_cuspCharClosed t ht (rmCuspLimitVec_zero P e n r)
    (fun {k} hk ↦ rmCuspLimitVec_eq_zero_of_notMem P e n r <| by simpa [zero_vadd] using hk)
    (fun h₁ h₂ ↦ by simpa only [zero_add] using rmCuspLimitVec_pow_binomial P he hn hr h₁ h₂)

theorem rmCuspLimitVec_mem_rmCuspCharLocus (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hr1 : 1 < r) (hn : Odd n) (hr : Odd r)
    [Fintype (RMLevelIndex P e (r * r * n))] {O : Type} [CommRing O]
    (t : Spec (CommRingCat.of ℂ) ⟶ ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (CommRingCat.of O))
    (ht : ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords t
      (rmCuspLimitVec P e n r)) :
    t (IsLocalRing.closedPoint ℂ) ∈ rmCuspCharLocus O (RMLevelIndex P e (r * r * n)) :=
  Set.mem_iUnion.mpr ⟨rmCuspLimitH P e n r, Set.mem_iUnion.mpr ⟨rmCuspLimitH_ne_top P he hr1 hn hr,
    Set.mem_iUnion.mpr ⟨0, rmCuspLimitVec_mem_cuspCharClosed P he hn hr t ht⟩⟩⟩

attribute [local instance] MvPolynomial.gradedAlgebra

theorem rmCuspLimitVec_not_mem_cuspCharClosed_one (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hr1 : 1 < r) (hn : Odd n) (hr : Odd r)
    {O : Type} [CommRing O]
    (t : Spec (CommRingCat.of ℂ) ⟶ ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (CommRingCat.of O))
    (ht : ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords t
      (rmCuspLimitVec P e n r))
    (H' : AddSubgroup (RMLevelIndex P e (r * r * n))) (a' : RMLevelIndex P e (r * r * n)) :
    t (IsLocalRing.closedPoint ℂ) ∉ cuspCharClosed O H' a' 1 := by
  intro hz
  let T := RMLevelIndex P e (r * r * n); let L := rmCuspLimitVec P e n r
  have ht_fst : (ProjSpace.hyperplaneBundle T).IsHomogeneousCoords (t ≫ prod.fst) L :=
    LineBundle.IsHomogeneousCoords.pull_iff.1 ht
  have ha_in : LandsIn (t ≫ prod.fst) ((ProjSpace.hyperplaneBundle T).opens a') :=
    landsIn_iff_mem.2 (cuspCharClosed_subset_chart_a O H' a' Nat.one_pos hz)
  have ha_unit : IsUnit (L a') := (ht_fst.landsIn_iff_isUnit a').1 ha_in
  let w (k : T) : ℂ := (ProjSpace.hyperplaneBundle T).transition a' k (CommRingCat.of ℂ) (t ≫ prod.fst)
  have hw_mul (k : T) : w k * L a' = L k := by
    rw [show w k = L k * Ring.inverse (L a') from ht_fst.transition_eq_mul_inverse ha_unit k,
      mul_assoc, Ring.inverse_mul_cancel _ ha_unit, mul_one]
  have hcoset {k : T} (hk : L k ≠ 0) : k ∈ a' +ᵥ (H' : Set T) := by
    by_contra hnot
    have hX : MvPolynomial.X k ∈ ((t ≫ prod.fst) (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal :=
      hz (Ideal.subset_span (Or.inl ⟨k, hnot, rfl⟩))
    have hw0 : w k = 0 := (X_mem_asHomogeneousIdeal_iff ha_in k).1 hX
    exact hk (by rw [← hw_mul k, hw0, zero_mul])
  have hbin (u v : H') : w (a' + u.1) * w (a' + v.1) = w a' * w (a' + (u.1 + v.1)) := by
    have hgen : (MvPolynomial.X (a' + u.1) * MvPolynomial.X (a' + v.1)) ^ 1 -
        (MvPolynomial.X a' * MvPolynomial.X (a' + (u.1 + v.1))) ^ 1 ∈
          ((t ≫ prod.fst) (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal :=
      hz (Ideal.subset_span (Or.inr ⟨u, v, rfl⟩))
    simpa [w, pow_one, sub_eq_zero] using
      (pow_binomial_mem_asHomogeneousIdeal_iff ha_in (a' + u.1) (a' + v.1) (a' + (u.1 + v.1)) 1).1 hgen
  have hL_ne {s : T} (hs : s ∈ rmCuspLimitH P e n r) : L s ≠ 0 := by
    rw [show L s = _ from rmCuspLimitVec_of_mem P e n r hs]; exact Complex.exp_ne_zero _
  obtain ⟨h₁, h₂, hne⟩ := exists_rmCuspLimitVec_linear_binomial_ne P he hr1 hn hr
  obtain ⟨u₀, hu₀, h0⟩ := hcoset (hL_ne (zero_mem _))
  obtain ⟨u₁, hu₁, h1⟩ := hcoset (hL_ne h₁.2)
  obtain ⟨u₂, hu₂, h2⟩ := hcoset (hL_ne h₂.2)
  simp only [vadd_eq_add] at h0 h1 h2
  let u₀' : H' := ⟨u₀, hu₀⟩; let u₁' : H' := ⟨u₁, hu₁⟩; let u₂' : H' := ⟨u₂, hu₂⟩
  have hw_eq : w h₁.1 * w h₂.1 = w 0 * w (h₁.1 + h₂.1) := by
    have h12 : a' + (u₁' + u₂' - u₀').1 = h₁.1 + h₂.1 := by
      change a' + (u₁ + u₂ - u₀) = h₁.1 + h₂.1
      rw [← h1, ← h2, show a' + u₁ + (a' + u₂) = (a' + u₀) + (a' + (u₁ + u₂ - u₀)) by abel, h0, zero_add]
    have hsum : u₀'.1 + (u₁' + u₂' - u₀').1 = u₁'.1 + u₂'.1 := by change u₀ + (u₁ + u₂ - u₀) = u₁ + u₂; abel
    have hb1 := hbin u₁' u₂'; have hb2 := hbin u₀' (u₁' + u₂' - u₀')
    rw [h1, h2] at hb1; rw [h0, h12, hsum] at hb2; exact hb1.trans hb2.symm
  exact hne <| by
    calc L h₁.1 * L h₂.1 = (w h₁.1 * L a') * (w h₂.1 * L a') := by rw [hw_mul, hw_mul]
      _ = (w h₁.1 * w h₂.1) * (L a' * L a') := by ring
      _ = (w 0 * w (h₁.1 + h₂.1)) * (L a' * L a') := by rw [hw_eq]
      _ = (w 0 * L a') * (w (h₁.1 + h₂.1) * L a') := by ring
      _ = L 0 * L (h₁.1 + h₂.1) := by rw [hw_mul, hw_mul]

end TotallyReal

end Lib.HilbertModularForms.Geometry.Engine
