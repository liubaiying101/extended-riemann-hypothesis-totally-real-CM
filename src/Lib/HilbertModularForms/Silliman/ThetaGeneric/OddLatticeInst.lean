module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.KroneckerSplit

/-!
# `ThetaLatticeData` for every prime `p`

`oddPrimeThetaLatticeData p F : ThetaLatticeData (oddPrimeRank p) p F` is the lattice
`Λ_p = E_8 ⊗ Δ_p` of rank `2 · oddPrimeRank p = 8 r`, where `Δ_p` is the unimodular lattice of
`DeltaP` (`r = rank Δ_p`). It works for every prime `p` (`p = 2` included) and every number field
`F`; `σ = 1 ⊗ (cyclic shift)` is fixed-point free with `σ^p = 1`, and is block-diagonal in every
local hyperbolic splitting.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

/-- Rank of the chosen `Δ_p`. -/
def deltaRank (p : ℕ) [Fact p.Prime] : ℕ := (exists_deltaData p).choose

/-- The chosen `Δ_p`. -/
def deltaData (p : ℕ) [Fact p.Prime] : DeltaData p (deltaRank p) :=
  (exists_deltaData p).choose_spec.some

/-- Half-rank `m = 4 · rank Δ_p` of `Λ_p = E_8 ⊗ Δ_p`. -/
def oddPrimeRank (p : ℕ) [Fact p.Prime] : ℕ := 4 * deltaRank p

/-- **`Λ_p = E_8 ⊗ Δ_p`**: the theta lattice data for the prime `p` over any number field `F`. -/
def oddPrimeThetaLatticeData (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] :
    ThetaLatticeData (oddPrimeRank p) p F :=
  (deltaData p).thetaData F

theorem oddPrimeRank_pos (p : ℕ) [Fact p.Prime] : 0 < oddPrimeRank p := by
  have := (deltaData p).hr
  unfold oddPrimeRank; omega

theorem even_oddPrimeRank (p : ℕ) [Fact p.Prime] : Even (oddPrimeRank p) :=
  ⟨2 * deltaRank p, by unfold oddPrimeRank; ring⟩

end Lib.HilbertModularForms.Silliman.ThetaGeneric
