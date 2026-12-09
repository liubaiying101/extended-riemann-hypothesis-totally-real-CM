module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.NablaSymPow

/-!
# Finiteness, flatness, and projectivity of `∇₀(2k)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private noncomputable def nablaSL_equiv_symPow (k : ℕ) :
    (nablaSL R k : Type u) ≃ₗ[R] (symPowStd R (2 * k) : Type u) :=
  let hm : (-(k : ℤ) + ((2 * k : ℕ) : ℤ)) = (k : ℤ) := by omega
  let iso : nablaSL R k ≅ tensorGL2 R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ))) :=
    (eqToIso (congrArg (nablaWeight R (-(k : ℤ))) hm.symm)).trans
      (nablaWeight_iso_symPow_det R (2 * k) (-(k : ℤ))).some
  (TauCeti.ComoduleCat.isoToLinearEquiv (R := R) (C := OGL2 R) iso).trans
    (TensorProduct.rid R (symPowStd R (2 * k)))

/-- `∇₀(2k)` is finite free over `R` of rank `2k + 1` (in particular finite and flat). -/
theorem nablaSL_finite_flat (k : ℕ) :
    Module.Finite R (nablaSL R k) ∧ Module.Flat R (nablaSL R k) := by
  let e := nablaSL_equiv_symPow R k
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  let _ : Module.Flat R (symPowStd R (2 * k)) := Module.Flat.of_projective
  exact Module.Flat.of_linearEquiv (R := R) e

/-- `∇₀(2k)` is projective over `R` (being finite free of rank `2k + 1`). -/
theorem nablaSL_projective (k : ℕ) :
    Module.Projective R (nablaSL R k) :=
  Module.Projective.of_equiv (nablaSL_equiv_symPow R k).symm


end RationalGL2
