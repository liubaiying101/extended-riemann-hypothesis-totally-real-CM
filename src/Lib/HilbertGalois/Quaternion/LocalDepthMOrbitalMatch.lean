module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP31

/-!
# Positive-depth local supercuspidal JL pair (when `ω` is nontrivial on `1 + ϖ 𝓞_{v₀}`)

For any smooth character `ω : (New.LocInt v₀)ˣ →* ℂˣ` nontrivial on `1 + ϖ^{m_ω} 𝓞_{v₀}` and
trivial on `1 + ϖ^{m_ω + 1} 𝓞_{v₀}` (`m_ω ≥ 1`), constructs the `GL₂(𝓞_{v₀})`-averaged 1D-character
pair `(Φ_GL2, Φ_Div)` on `Z(𝓞) · (1 + ϖ^{m_ω} M₂(𝓞))` vs `Z(𝓞) · (1 + ϖ^{m_ω} 𝒪_D)` via an integral
matrix `b` with irreducible charpoly `X² - X + c` mod `ϖ` (valid in ALL chars incl. `char = 2` and
covering `ω(-1) = -1` at `v₀ ∣ 2`!).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Universal positive-depth local supercuspidal JL pair (`c_idemp, f_GL2` independent of `D, 𝒪`). -/
theorem exists_localSupercuspidalPair_depthM_universal (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m_ω : ℕ) (hm_pos : 1 ≤ m_ω)
    (hω_nontriv : ∃ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(m_ω : ℤ)) ∧ ω u ≠ 1)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m_ω + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ),
      ∀ (D : QuatAlg F) (𝒪 : D.QuatOrder), D.IsMaximalOrder 𝒪 → ¬ D.IsSplitAtFinPlace v₀ →
        ∃ f_Div : (D.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D 𝒪 v₀ ω m_ω c_idemp f_GL2 f_Div := by
  exact LDM.exists_localSupercuspidalPair_depthM_universal v₀ ω m_ω hm_pos hω_nontriv hω_triv

/-- **Positive-Depth Local Supercuspidal JL Pair**: for any `ω : (New.LocInt v₀)ˣ →* ℂˣ` nontrivial
on `1 + ϖ^{m_ω} 𝓞_{v₀}` and trivial on `1 + ϖ^{m_ω + 1} 𝓞_{v₀}` (`1 ≤ m_ω`), constructs
`(c_idemp, f_GL2, f_Div)` satisfying `IsLocalSupercuspidalPair` at level `m_ω`. -/
theorem exists_localSupercuspidalPair_depthM (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m_ω : ℕ) (hm_pos : 1 ≤ m_ω)
    (hω_nontriv : ∃ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(m_ω : ℤ)) ∧ ω u ≠ 1)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m_ω + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ),
      IsLocalSupercuspidalPair D 𝒪 v₀ ω m_ω c_idemp f_GL2 f_Div := by
  exact LDM.exists_localSupercuspidalPair_depthM D 𝒪 hmax v₀ hram ω m_ω hm_pos hω_nontriv hω_triv

end Lib.HilbertGalois
