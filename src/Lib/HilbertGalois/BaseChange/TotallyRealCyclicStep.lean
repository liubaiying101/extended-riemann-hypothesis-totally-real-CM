module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.TotallyRealOddPrimeStep
import Lib.HilbertGalois.BaseChange.TotallyRealQuadStep

/-!
# Unified totally real cyclic prime-degree step

Re-exports `TotallyRealStepHelpers`, `TotallyRealQuadStep`, and `TotallyRealOddPrimeStep`, and
assembles `exists_totallyReal_cyclic_step` for ALL primes `p` (including `p = 2` and `p = ℓ`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors Pointwise

namespace Lib.HilbertGalois.BaseChange

section TotallyRealStep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Unified totally real cyclic prime-degree step** for ALL primes `p` (including `p = 2`, `p = ℓ`). -/
theorem exists_totallyReal_cyclic_step (v : New.FinPlace F)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (p : ℕ) (hp : p.Prime)
    (H : Subgroup (New.LocField v)ˣ) (hH_open : IsOpen (H : Set (New.LocField v)ˣ))
    (hH_idx : H.index = p) (hxH : x ∈ H)
    (hH_ram : ∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∉ H)
    (S : Finset (New.FinPlace F)) (hvS : v ∈ S) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsTotallyReal L)
      (_ : Algebra F L) (_ : Algebra L New.Ω) (_ : IsScalarTower F L New.Ω)
      (_ : IsGalois F L) (σ : L ≃ₐ[F] L) (w_v : New.FinPlace L) (hw_v : w_v.below F = v),
      Module.finrank F L = p ∧ orderOf σ = p ∧ w_v.q = v.q ∧
      (∀ w : New.FinPlace L, w.below F = v → w = w_v) ∧ (localNormAt hw_v).range = H ∧
      (∀ u ∈ S, u ≠ v → (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
        (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact exists_totallyReal_quad_step v x hx H hH_open hH_idx hxH hH_ram S hvS
  · exact exists_totallyReal_odd_prime_step v x hx p hp hp2 H hH_open hH_idx hxH hH_ram S hvS

end TotallyRealStep

end Lib.HilbertGalois.BaseChange
