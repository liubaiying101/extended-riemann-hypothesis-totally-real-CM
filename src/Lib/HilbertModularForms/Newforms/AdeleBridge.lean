module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Mathlib.Tactic.TypeStar

/-!
# Finite-adele bridge `𝔸ᶠ[𝓞 F, F] ≃+* New.𝔸f F`

Re-exports the canonical definitional equivalences `finiteAdeleEquiv` and `gl2FiniteAdeleEquiv`
from `Interface/HilbertNewforms.lean` together with basic evaluation simp lemmas.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Alias for the canonical ring isomorphism `𝔸ᶠ[𝓞 F, F] ≃+* New.𝔸f F`. -/
abbrev finiteAdeleRingEquiv (F : Type*) [Field F] [NumberField F] :
    𝔸ᶠ[𝓞 F, F] ≃+* New.𝔸f F :=
  finiteAdeleEquiv F

@[simp]
theorem finiteAdeleEquiv_apply (x : 𝔸ᶠ[𝓞 F, F]) :
    finiteAdeleEquiv F x = x := rfl

@[simp]
theorem finiteAdeleEquiv_symm_apply (x : New.𝔸f F) :
    (finiteAdeleEquiv F).symm x = x := rfl

@[simp]
theorem gl2FiniteAdeleEquiv_apply (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    gl2FiniteAdeleEquiv F g = g := rfl

@[simp]
theorem gl2FiniteAdeleEquiv_symm_apply (g : GL (Fin 2) (New.𝔸f F)) :
    (gl2FiniteAdeleEquiv F).symm g = g := rfl

end Lib.HilbertModularForms
