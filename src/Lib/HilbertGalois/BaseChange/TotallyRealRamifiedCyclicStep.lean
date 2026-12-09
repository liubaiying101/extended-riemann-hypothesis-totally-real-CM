module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.TotallyRealRamifiedOddPrimeStep
import Lib.HilbertGalois.BaseChange.TotallyRealRamifiedQuadStep

/-!
# Unified totally real cyclic prime-degree step with ramified prime

Assembles `exists_totallyReal_ramified_cyclic_step` for ALL primes `p` (including `p = 2` and
`p = ℓ`) with complete splitting on `(S ∪ S_avoid) \ {v}` and ramification at `r₀ ∉ S ∪ S_avoid`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors Pointwise

namespace Lib.HilbertGalois.BaseChange

section TotallyRealRamifiedStep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Unified totally real cyclic prime-degree step** for ALL primes `p` with ramification at
`r₀ ∉ S ∪ S_avoid` and complete splitting at `(S ∪ S_avoid) \ {v}`. -/
theorem exists_totallyReal_ramified_cyclic_step (v : New.FinPlace F)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (p : ℕ) (hp : p.Prime)
    (H : Subgroup (New.LocField v)ˣ) (hH_open : IsOpen (H : Set (New.LocField v)ˣ))
    (hH_idx : H.index = p) (hxH : x ∈ H)
    (hH_ram : ∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∉ H)
    (S S_avoid : Finset (New.FinPlace F)) (hvS : v ∈ S) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsTotallyReal L)
      (_ : Algebra F L) (_ : Algebra L New.Ω) (_ : IsScalarTower F L New.Ω)
      (_ : IsGalois F L) (σ : L ≃ₐ[F] L) (w_v : New.FinPlace L) (hw_v : w_v.below F = v)
      (r₀ : New.FinPlace F) (A₀ : New.ClosurePlace),
      Module.finrank F L = p ∧ orderOf σ = p ∧ w_v.q = v.q ∧
      (∀ w : New.FinPlace L, w.below F = v → w = w_v) ∧ (localNormAt hw_v).range = H ∧
      r₀ ∉ S ∧ r₀ ∉ S_avoid ∧ r₀.q.Prime ∧ New.IsPlaceOver A₀ r₀ ∧
      (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range.IsOpen ∧
      (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range.Normal ∧
      (∀ u : New.FinPlace F, u ∈ S ∨ u ∈ S_avoid → u ≠ v →
        (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
        (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)) ∧
      (∀ u : New.FinPlace F, u ∈ S ∨ u ∈ S_avoid → u ≠ v → ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
        New.decompGroup Gal(New.Ω/F) A ≤
          (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range) ∧
      (∀ Hgal : Subgroup Gal(New.Ω/F),
        (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)) ⊆ Hgal →
        ∀ g : Gal(New.Ω/F), ∃ h ∈ Hgal,
          g * h ∈ (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact exists_totallyReal_ramified_quad_step v x hx H hH_open hH_idx hxH hH_ram S S_avoid hvS
  · exact exists_totallyReal_ramified_odd_prime_step v x hx p hp hp2 H hH_open hH_idx hxH hH_ram S S_avoid hvS

end TotallyRealRamifiedStep

end Lib.HilbertGalois.BaseChange
