module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.TotallyRealRamifiedOddPrimeStep

/-!
# Odd prime `p` totally real cyclic step

Proves `exists_totallyReal_odd_prime_step` by specializing `exists_totallyReal_ramified_odd_prime_step`
to `S_avoid = ∅`.
-/

@[expose] public section

noncomputable section

open NumberField

namespace Lib.HilbertGalois.BaseChange

section TotallyRealOddPrime

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Odd prime `p` totally real cyclic step** via CM quadratic extension + Grunwald + descent. -/
theorem exists_totallyReal_odd_prime_step (v : New.FinPlace F)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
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
  obtain ⟨L, hF, hNF, hTR, hA, hAΩ, hST, hG, σ, w_v, hw_v, _, _, hdeg, hσ, hq, huniq, hnorm, _, _, _, _, _, _, hsp, _⟩ :=
    exists_totallyReal_ramified_odd_prime_step v x hx p hp hp2 H hH_open hH_idx hxH hH_ram S ∅ hvS
  exact ⟨L, hF, hNF, hTR, hA, hAΩ, hST, hG, σ, w_v, hw_v, hdeg, hσ, hq, huniq, hnorm,
    fun u hu ↦ hsp u (Or.inl hu)⟩

end TotallyRealOddPrime

end Lib.HilbertGalois.BaseChange
