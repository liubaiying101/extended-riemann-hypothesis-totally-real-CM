module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# The Complex Embedding of a Cyclotomic Field

Fixes an embedding `cyclotomicComplexAlgHom N : CyclotomicField N ℚ →ₐ[ℚ] ℂ` of the `N`-th
cyclotomic field into `ℂ`, which exists because `ℂ` is algebraically closed. The cyclotomic base
rings `CycAway N D` and the moduli models over them (`GlobalCyclotomicSetup`) are compared with
their complex points along this one embedding, so it is kept apart from those models: a file that
only needs to send roots of unity to `ℂ` can import it alone.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

/-- Canonical `ℚ`-algebra embedding `CyclotomicField N ℚ →ₐ[ℚ] ℂ`. -/
def cyclotomicComplexAlgHom (N : ℕ) : CyclotomicField N ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
