module

public import Lib.General.Groups.RationalGL2.CohomologyBaseChange
public import Lib.General.Groups.RationalGL2.ExtCohomology
public import Lib.General.Groups.RationalGL2.MatrixDetQuotient
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Lib.General.Groups.RationalGL2.DonkinFFTHelper5
import Lib.General.Groups.RationalGL2.DonkinFFTHelper6

/-!
# Donkin 1992 Matrix Invariant Theory over `ℤ` (`ℤ[M₂ʳ]^{GL₂}`)

Proves characteristic-free (including `char = 2`, `BS2` L643):
* `gl2Invariants_matrixCoordRing_field_eq_traceDet`: over any infinite field `k`,
  `k[M₂ʳ]^{GL₂} = traceDetSubalgebra k r`.
* `gl2Invariants_matrixCoordRing_eq_traceDet`: over `ℤ`,
  `ℤ[M₂ʳ]^{GL₂} = traceDetSubalgebra ℤ r` (via `H¹ = 0` + UCT + finite-rank Nakayama).
* `gl2Invariants_matrixCoordExtRing_eq_traceDet`: for any `ℤ`-free `R₀` with trivial `GL₂`-action,
  `R₀[M₂ʳ]^{GL₂} = traceDetSubalgebra R₀ r`.
* `trace_evalCoordMat_mem_traceDetSubalgebra` and `det_evalCoordMat_mem_traceDetSubalgebra`:
  `tr(p(ρ₁, ..., ρᵣ))` and `det(p(ρ₁, ..., ρᵣ))` lie in `traceDetSubalgebra R₀ r` for every
  noncommutative polynomial `p ∈ FreeAlgebra R₀ (Fin r)`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section NoncommutativeEvaluation

variable (R₀ : Type u) [CommRing R₀]

/-- Evaluation of a noncommutative polynomial `p ∈ R₀⟨X₀, ..., X_{r-1}⟩` at the generic `2 × 2`
matrices `ρ₀, ..., ρ_{r-1}`. -/
noncomputable def evalCoordMat {r : ℕ} :
    FreeAlgebra R₀ (Fin r) →ₐ[R₀] Matrix (Fin 2) (Fin 2) (matrixCoordRing R₀ r) :=
  FreeAlgebra.lift R₀ (coordMat R₀)

/-- `tr(p(ρ₁, ..., ρᵣ))` lies in `traceDetSubalgebra R₀ r` for every noncommutative polynomial `p`. -/
theorem trace_evalCoordMat_mem_traceDetSubalgebra {r : ℕ} (p : FreeAlgebra R₀ (Fin r)) :
    (evalCoordMat R₀ p).trace ∈ traceDetSubalgebra R₀ r := by
  exact DonkinFFTHelper.trace_evalCoordMat_mem_traceDetSubalgebra R₀ p

/-- `det(p(ρ₁, ..., ρᵣ))` lies in `traceDetSubalgebra R₀ r` for every noncommutative polynomial `p`
(via `det(A + B) = det A + det B + tr(A) tr(B) - tr(AB)` and `det(AB) = det A · det B`). -/
theorem det_evalCoordMat_mem_traceDetSubalgebra {r : ℕ} (p : FreeAlgebra R₀ (Fin r)) :
    (evalCoordMat R₀ p).det ∈ traceDetSubalgebra R₀ r := by
  exact DonkinFFTHelper.det_evalCoordMat_mem_traceDetSubalgebra R₀ p

end NoncommutativeEvaluation

section DonkinFFT

/-- Every element of `traceDetSubalgebra R₀ r` is `GL₂`-invariant in `R₀[M₂ʳ]`. -/
theorem traceDetSubalgebra_le_fixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) {f : matrixCoordRing R₀ r} (hf : f ∈ traceDetSubalgebra R₀ r) :
    (f : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r) := by
  exact DonkinFFTHelper.traceDetSubalgebra_le_fixed R R₀ r hf

/-- **Donkin 1992 FFT over any infinite field `k`** (arbitrary characteristic, incl. `char k = 2`):
`H⁰(GL₂_k, k[M₂ʳ]) = traceDetSubalgebra k r`. -/
theorem gl2Invariants_matrixCoordRing_field_eq_traceDet (k : Type u) [Field k] [Infinite k]
    (r : ℕ) (f : matrixCoordRing k r) :
    (f : matrixCoordObj k r) ∈ gl2Fixed k (matrixCoordObj k r) ↔ f ∈ traceDetSubalgebra k r := by
  exact DonkinFFTHelper.gl2Invariants_matrixCoordRing_field_eq_traceDet k r f

/-- **Donkin 1992 Matrix Invariant Theory over `ℤ`** (`BS2` L643):
`ℤ[M₂ʳ]^{GL₂} = traceDetSubalgebra ℤ r`. -/
theorem gl2Invariants_matrixCoordRing_eq_traceDet (r : ℕ) (f : matrixCoordRing ℤ r) :
    (f : matrixCoordObj ℤ r) ∈ gl2Fixed ℤ (matrixCoordObj ℤ r) ↔ f ∈ traceDetSubalgebra ℤ r := by
  exact DonkinFFTHelper.gl2Invariants_matrixCoordRing_eq_traceDet r f

/-- **Donkin 1992 Matrix Invariant Theory over any `ℤ`-free base ring `R₀`** (`BS2` L643):
`H⁰(GL₂, R₀[M₂ʳ]) = traceDetSubalgebra R₀ r`. -/
theorem gl2Invariants_matrixCoordExtRing_eq_traceDet (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]
    (r : ℕ) (f : matrixCoordRing R₀ r) :
    (f : matrixCoordExtObj ℤ R₀ r) ∈ gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r) ↔
      f ∈ traceDetSubalgebra R₀ r := by
  exact DonkinFFTHelper.gl2Invariants_matrixCoordExtRing_eq_traceDet R₀ r f

end DonkinFFT

end RationalGL2
