module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.GoodFiltrationAny
public import Lib.General.Groups.RationalGL2.MatrixCoordProps
public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import Lib.General.Groups.RationalGL2.NablaSymPow
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper3
import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper4
import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper7
import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper8
import Mathlib.Tactic.HaveI

/-!
# Good filtration on the matrix coordinate ring `R₀[M₂ʳ]`

Proves characteristic-free (including `char = 2`) that:
* `matrixCoordDegObj k r d` has a good filtration over every field `k` (via the `GL₂`-equivariant
  Segre short exact sequence `0 → k[M₂]_{d-2} --(· det)--> k[M₂]_d → Symᵈ(std) ⊗ Symᵈ(std∨) → 0`
  and `hasGoodFiltration_tensor_any`).
* `matrixCoordDegObj ℤ r d` is `IsGoodFiniteIntModule`.
* `matrixCoordObj ℤ r` and `matrixCoordExtObj ℤ R₀ r` (for any `ℤ`-free `R₀`) are `IsGoodIntModule`.
* `IsGoodIntModule` is closed under `tensorGL2`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section SymPowDualAndSegre

variable (R : Type u) [CommRing R]

/-- The `n`-th symmetric power `Symⁿ(std∨)` as a rational `GL₂`-module. -/
noncomputable def symPowStdDual (n : ℕ) : GL2Mod R :=
  letI := stdDualComodule R
  letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  TauCeti.ComoduleCat.of R (OGL2 R)
    (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) n)

/-- `Symⁿ(std∨) ≅ Symⁿ(std) ⊗ det⁻ⁿ` as `GL₂`-modules (from `stdDualObj_iso_std_tensor_detInv`). -/
theorem symPowStdDual_iso_symPowStd_detPow (n : ℕ) :
    Nonempty (symPowStdDual R n ≅ tensorGL2 R (symPowStd R n) (detPowModule R (-(n : ℤ)))) := by
  exact MatrixGoodFiltrationHelper.symPowStdDual_iso_symPowStd_detPow R n

/-- In degrees `d < 2`, the Segre map identifies `R[M₂]_d ≅ Symᵈ(std) ⊗ Symᵈ(std∨)`. -/
theorem matrixCoordDegObj_one_iso_segre_of_lt_two {d : ℕ} (hd : d < 2) :
    Nonempty (matrixCoordDegObj R 1 d ≅ tensorGL2 R (symPowStd R d) (symPowStdDual R d)) := by
  exact MatrixGoodFiltrationHelper.matrixCoordDegObj_one_iso_segre_of_lt_two R hd

/-- For every `d : ℕ`, multiplication by `det` and the Segre map form a `GL₂`-equivariant short
exact sequence `0 → R[M₂]_d → R[M₂]_{d+2} → Sym^{d+2}(std) ⊗ Sym^{d+2}(std∨) → 0`. -/
theorem exists_shortExact_matrixCoordDegObj_one_det (d : ℕ) :
    ∃ S : ShortComplex (GL2Mod R),
      S.ShortExact ∧
        Nonempty (S.X₁ ≅ matrixCoordDegObj R 1 d) ∧
        Nonempty (S.X₂ ≅ matrixCoordDegObj R 1 (d + 2)) ∧
        Nonempty (S.X₃ ≅ tensorGL2 R (symPowStd R (d + 2)) (symPowStdDual R (d + 2))) := by
  exact MatrixGoodFiltrationHelper.exists_shortExact_matrixCoordDegObj_one_det R d

end SymPowDualAndSegre

section GoodFiltrations

/-- Every homogeneous piece `k[M₂]_d` has a good filtration over any field `k`. -/
theorem hasGoodFiltration_matrixCoordDegObj_one (k : Type u) [Field k] (d : ℕ) :
    HasGoodFiltration k (matrixCoordDegObj k 1 d) := by
  exact MatrixGoodFiltrationHelper.hasGoodFiltration_matrixCoordDegObj_one k d

/-- Every homogeneous piece `k[M₂ʳ]_d` has a good filtration over any field `k`
(`BS2` L642, Donkin 1992 §3 Complements.1). -/
theorem hasGoodFiltration_matrixCoordDegObj (k : Type u) [Field k] (r d : ℕ) :
    HasGoodFiltration k (matrixCoordDegObj k r d) := by
  exact MatrixGoodFiltrationHelper.hasGoodFiltration_matrixCoordDegObj k r d

/-- Every homogeneous piece `ℤ[M₂ʳ]_d` is a finite-rank good `ℤ`-module. -/
theorem isGoodFiniteIntModule_matrixCoordDegObj (r d : ℕ) :
    IsGoodFiniteIntModule (matrixCoordDegObj ℤ r d) := by
  exact MatrixGoodFiltrationHelper.isGoodFiniteIntModule_matrixCoordDegObj r d

/-- The matrix coordinate ring `ℤ[M₂ʳ]` is a good `ℤ`-module (`IsGoodIntModule`). -/
theorem isGoodIntModule_matrixCoordObj (r : ℕ) :
    IsGoodIntModule (matrixCoordObj ℤ r) := by
  exact MatrixGoodFiltrationHelper.isGoodIntModule_matrixCoordObj r

/-- For any `ℤ`-free commutative ring `R₀` with trivial `GL₂`-action, `R₀[M₂ʳ]` is a good
`ℤ`-module (`BS2` L648). -/
theorem isGoodIntModule_matrixCoordExtObj (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀] (r : ℕ) :
    IsGoodIntModule (matrixCoordExtObj ℤ R₀ r) := by
  exact MatrixGoodFiltrationHelper.isGoodIntModule_matrixCoordExtObj R₀ r

/-- Tensor products of good `ℤ`-modules are good (`BS2` L648). -/
theorem isGoodIntModule_tensorGL2 {V W : GL2Mod ℤ}
    (hV : IsGoodIntModule V) (hW : IsGoodIntModule W) :
    IsGoodIntModule (tensorGL2 ℤ V W) := by
  exact MatrixGoodFiltrationHelper.isGoodIntModule_tensorGL2 hV hW

end GoodFiltrations

end RationalGL2
