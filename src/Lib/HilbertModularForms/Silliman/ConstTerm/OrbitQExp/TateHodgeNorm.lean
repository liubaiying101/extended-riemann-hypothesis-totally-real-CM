module

public import Lib.HilbertModularForms.Analytic.FourierExpansion
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.QExpNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Exact `(2πi)^g · det(w_j(e_k^*))` Tate vs Hodge Normalization for General Cusp Lattices (`TateHodgeNorm`)

Proves the exact lattice-level differential-form normalization (`hnorm`, NO `√N` factor) for any
nonzero fractional ideal `I : (FractionalIdeal (𝓞 F)⁰ F)ˣ` (specializing to `I = 1` = `𝓞_F` at
standard `∞`-cusps and `I = cuspB pkg.P' (pkg.rep q)` at general `p`-unramified cusps):
1. `cuspBasis I` and trace-dual basis `cuspDualBasis I` indexed by `InfinitePlace F`.
2. `tateCoord I k z := exp(2πi ∑_w w(e_k^*) z_w)` is `I`-periodic (`tateCoord_periodic`) and
   has logarithmic derivative `dlog t_k = ∑_w (2πi) w(e_k^*) dz_w` (`hasFDerivAt_tateCoord`).
3. `cuspDualEmbMatrix_mul_primal = 1`, hence `det(w_j(e_k^*)) ≠ 0` (`det_cuspDualEmbMatrix_ne_zero`).
4. `tateLogDeriv_lattice_det`:
   `Matrix.det (tateLogDerivMatrix I) = twoPiIPow F 1 * Matrix.det (cuspDualEmbMatrix I)`
   and `tateLogDeriv_wedge_eq`: the wedge product `dlog t₁ ∧ … ∧ dlog t_g` on `RMComplexSpace F`
   equals `(2πi)^g · det(w_j(e_k^*)) · dz₁ ∧ … ∧ dz_g` (NO `√N`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section TateHodgeNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Reindexing equivalence `InfinitePlace F ≃ Free.ChooseBasisIndex ℤ I` for any nonzero
fractional ideal `I`. -/
def cuspBasisIndexEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    InfinitePlace F ≃ Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) :=
  (Fintype.equivOfCardEq (card_chooseBasis_eq_card_infinitePlace I)).symm

/-- `ℤ`-basis `(e_k)` of `I` indexed by `InfinitePlace F`. -/
def cuspBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : InfinitePlace F) : F :=
  basisOfFractionalIdeal F I (cuspBasisIndexEquiv I k)

/-- Trace-dual `ℤ`-basis `(e_k^*)` of `I^∨` (`Tr_{F/ℚ}(e_k^* · e_j) = δ_{k,j}`) indexed by
`InfinitePlace F`. -/
def cuspDualBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : InfinitePlace F) :
    {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
  (dualEquiv I).symm (Pi.single (cuspBasisIndexEquiv I k) 1)

/-- Dual embedding matrix `M_{e^*}(k, w) = w(e_k^*) ∈ ℂ`. -/
def cuspDualEmbMatrix (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix (InfinitePlace F) (InfinitePlace F) ℂ :=
  Matrix.of fun k w ↦ (realEmb w (cuspDualBasis I k).1 : ℂ)

/-- Primal embedding matrix `M_e(w, j) = w(e_j) ∈ ℂ`. -/
def cuspPrimalEmbMatrix (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix (InfinitePlace F) (InfinitePlace F) ℂ :=
  Matrix.of fun w j ↦ (realEmb w (cuspBasis I j) : ℂ)

theorem cuspDualEmbMatrix_mul_primal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    cuspDualEmbMatrix I * cuspPrimalEmbMatrix I = 1 := by
  ext k j
  simp only [Matrix.mul_apply, cuspDualEmbMatrix, cuspPrimalEmbMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have htr : ∑ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) *
        (realEmb w (cuspBasis I j) : ℂ) =
      (dualEquiv I (cuspDualBasis I k) (cuspBasisIndexEquiv I j) : ℂ) := by
    simp_rw [show ∀ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) *
        (realEmb w (cuspBasis I j) : ℂ) =
        (realEmb w ((cuspDualBasis I k).1 * basisOfFractionalIdeal F I (cuspBasisIndexEquiv I j)) : ℂ) from
      fun w ↦ by simp [cuspBasis, map_mul],
      ← trace_eq_sum_realEmb, ← dualEquiv_apply I (cuspDualBasis I k) (cuspBasisIndexEquiv I j),
      Rat.cast_intCast]
  rw [htr]
  have heq : dualEquiv I (cuspDualBasis I k) (cuspBasisIndexEquiv I j) =
      Pi.single (M := fun _ ↦ ℤ) (cuspBasisIndexEquiv I k) (1 : ℤ) (cuspBasisIndexEquiv I j) := by
    dsimp only [cuspDualBasis]; rw [(dualEquiv I).apply_symm_apply]
  rw [heq]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : cuspBasisIndexEquiv I j ≠ cuspBasisIndexEquiv I k :=
      fun h ↦ hkj ((cuspBasisIndexEquiv I).injective h).symm
    simp [hkj, hne]

/-- Nonvanishing of `det(w_j(e_k^*))` (3-line proof from `M_{e^*} * M_e = 1`). -/
theorem det_cuspDualEmbMatrix_ne_zero (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix.det (cuspDualEmbMatrix I) ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (cuspDualEmbMatrix_mul_primal I)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Multiplicative Tate coordinate `t_k(z) = exp(2πi ∑_w w(e_k^*) z_w)` on `ℂ^g`. -/
def tateCoord (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : InfinitePlace F)
    (z : InfinitePlace F → ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) * z w)

/-- `tateCoord I k` is invariant under translation by every `a ∈ I`. -/
theorem tateCoord_periodic (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : InfinitePlace F)
    (z : InfinitePlace F → ℂ) {a : F} (ha : a ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    tateCoord I k (z + fun w ↦ (realEmb w a : ℂ)) = tateCoord I k z := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mp
    (cuspDualBasis I k).2 a ha
  have htr : ∑ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) * (realEmb w a : ℂ) = (m : ℂ) := by
    simp_rw [show ∀ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) * (realEmb w a : ℂ) =
      (realEmb w ((cuspDualBasis I k).1 * a) : ℂ) from fun w ↦ by simp [map_mul],
      ← trace_eq_sum_realEmb]
    have hm' : Algebra.trace ℚ F ((cuspDualBasis I k).1 * a) = (m : ℚ) := by
      simpa [Algebra.traceForm_apply] using hm.symm
    rw [hm', Rat.cast_intCast]
  unfold tateCoord
  have hsplit : ∑ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) *
        (z w + (realEmb w a : ℂ)) =
      (∑ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) * z w) + (m : ℂ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, htr]
  change Complex.exp (2 * ↑Real.pi * Complex.I *
    ∑ w : InfinitePlace F, (realEmb w (cuspDualBasis I k).1 : ℂ) * (z w + (realEmb w a : ℂ))) = _
  rw [hsplit, mul_add, Complex.exp_add]
  have hper : Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ)) = 1 := by
    rw [show (2 * ↑Real.pi * Complex.I * (m : ℂ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hper, mul_one]

/-- Logarithmic-derivative Jacobian matrix `J_{k,w} = (2πi) · w(e_k^*)` of `(tateCoord I k)`. -/
def tateLogDerivMatrix (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix (InfinitePlace F) (InfinitePlace F) ℂ :=
  (2 * Real.pi * Complex.I : ℂ) • cuspDualEmbMatrix I

/-- Logarithmic-derivative linear form `dlog(t_k) = ∑_w (2πi) w(e_k^*) dz_w`. -/
def tateLogDerivForm (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : InfinitePlace F) :
    (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
  ∑ w : InfinitePlace F, tateLogDerivMatrix I k w • ContinuousLinearMap.proj w

/-- Directional derivative `d(t_k)_z(v) = t_k(z) · dlog(t_k)(v)` on `ℂ^g`. -/
theorem deriv_tateCoord (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : InfinitePlace F)
    (z v : InfinitePlace F → ℂ) :
    deriv (fun s : ℂ ↦ tateCoord I k (z + s • v)) 0 =
      tateCoord I k z * tateLogDerivForm I k v := by
  have heq : ∀ ζ : InfinitePlace F → ℂ, tateCoord I k ζ = Complex.exp (tateLogDerivForm I k ζ) := fun ζ ↦ by
    unfold tateCoord tateLogDerivForm tateLogDerivMatrix cuspDualEmbMatrix
    congr 1; simp only [sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hfun : (fun s : ℂ ↦ tateCoord I k (z + s • v)) =
      fun s ↦ Complex.exp (tateLogDerivForm I k z + s * tateLogDerivForm I k v) := funext fun s ↦ by
    rw [heq, map_add, map_smul, smul_eq_mul]
  rw [hfun, heq z]
  have h1 := ((hasDerivAt_id (0 : ℂ)).mul_const (tateLogDerivForm I k v)).const_add (tateLogDerivForm I k z)
  have h2 := h1.cexp
  simpa only [id_eq, one_mul, zero_mul, add_zero] using h2.deriv

/-- **Exact `hnorm` determinant identity (NO `√N` factor):**
`det(dlog t_k / dz_w) = (2πi)^g · det(w(e_k^*))`, and is nonzero. -/
theorem tateLogDeriv_lattice_det (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix.det (tateLogDerivMatrix I) = twoPiIPow F 1 * Matrix.det (cuspDualEmbMatrix I) ∧
    Matrix.det (tateLogDerivMatrix I) ≠ 0 := by
  have hdet : Matrix.det (tateLogDerivMatrix I) = twoPiIPow F 1 * Matrix.det (cuspDualEmbMatrix I) := by
    unfold tateLogDerivMatrix twoPiIPow
    rw [Matrix.det_smul, zpow_one]
  exact ⟨hdet, hdet ▸ mul_ne_zero (twoPiIPow_ne_zero F 1) (det_cuspDualEmbMatrix_ne_zero I)⟩

/-- Wedge-product identity `det(dlog t₁, …, dlog t_g) = (2πi)^g · det(w_j(e_k^*)) · (dz₁ ∧ … ∧ dz_g)`
on `RMComplexSpace F = (InfinitePlace F → ℂ)` (NO `√N` factor). -/
theorem tateLogDeriv_wedge_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    LinearMap.det (Matrix.toLin' (tateLogDerivMatrix I)) =
      twoPiIPow F 1 * Matrix.det (cuspDualEmbMatrix I) := by
  rw [LinearMap.det_toLin']
  exact (tateLogDeriv_lattice_det I).1

/-- Specialization of `tateLogDeriv_lattice_det` to the standard `∞`-cusp lattice `I = 1` (`𝓞_F`). -/
theorem tateLogDeriv_stdInfty_det :
    Matrix.det (tateLogDerivMatrix (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) =
      twoPiIPow F 1 * Matrix.det (cuspDualEmbMatrix (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) ∧
    Matrix.det (tateLogDerivMatrix (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) ≠ 0 :=
  tateLogDeriv_lattice_det 1

/-- Specialization of `tateLogDeriv_lattice_det` to the general `p`-unramified cusp lattice
`J = cuspB pkg.P' (pkg.rep q)` of any `PrimeToPCuspPackage F p 𝔫`. -/
theorem tateLogDeriv_cuspB_det {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    Matrix.det (tateLogDerivMatrix (cuspB pkg.P' (pkg.rep q))) =
      twoPiIPow F 1 * Matrix.det (cuspDualEmbMatrix (cuspB pkg.P' (pkg.rep q))) ∧
    Matrix.det (tateLogDerivMatrix (cuspB pkg.P' (pkg.rep q))) ≠ 0 :=
  tateLogDeriv_lattice_det (cuspB pkg.P' (pkg.rep q))

end TateHodgeNorm

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
