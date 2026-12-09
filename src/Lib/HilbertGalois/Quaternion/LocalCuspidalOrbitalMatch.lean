module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP32

/-!
# Depth-0 local supercuspidal JL pair (when `ω` is trivial on `1 + ϖ 𝓞_{v₀}`)

Constructs a regular depth-0 character `θ : K₂ˣ →* ℂˣ` extending `ω` on `(ResField v₀)ˣ` and proves
`IsLocalSupercuspidalPair` for `(localGL2Depth0TestFn v₀ K₂ θ, f_Div)` at depth `m = 0` (covering
all characteristics including `char = 2`, with Haar-weighted `localGL2SplitOrbitalFn`).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Existence of a quadratic residue field `K₂ / ResField v₀` and a regular character
`θ : K₂ˣ →* ℂˣ` extending any given character `ω_res : (ResField v₀)ˣ →* ℂˣ`. -/
theorem exists_regularDepth0Char_extending (v₀ : New.FinPlace F)
    (ω_res : (New.ResField v₀)ˣ →* ℂˣ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra (New.ResField v₀) K₂) (θ : K₂ˣ →* ℂˣ),
      IsRegularDepth0Char v₀ K₂ θ ∧
      ∀ x : (New.ResField v₀)ˣ,
        θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom x) = ω_res x := by
  exact LCO.exists_regularDepth0Char_extending v₀ ω_res

/-- Universal depth-0 local supercuspidal JL pair (`c_idemp, f_GL2` independent of `D, 𝒪`). -/
theorem exists_localSupercuspidalPair_depth0_universal (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (hω_depth0 : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) < 1 → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ),
      ∀ (D : QuatAlg F) (𝒪 : D.QuatOrder), D.IsMaximalOrder 𝒪 → ¬ D.IsSplitAtFinPlace v₀ →
        ∃ f_Div : (D.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D 𝒪 v₀ ω 0 c_idemp f_GL2 f_Div := by
  exact LCO.exists_localSupercuspidalPair_depth0_universal v₀ ω hω_depth0

/-- **Depth-0 Local Supercuspidal JL Pair**: for any `ω : (New.LocInt v₀)ˣ →* ℂˣ` trivial on
`1 + ϖ 𝓞_{v₀}`, constructs `(c_idemp, f_GL2, f_Div)` satisfying `IsLocalSupercuspidalPair` at `m = 0`. -/
theorem exists_localSupercuspidalPair_depth0 (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (hω_depth0 : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) < 1 → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ),
      IsLocalSupercuspidalPair D 𝒪 v₀ ω 0 c_idemp f_GL2 f_Div := by
  exact LCO.exists_localSupercuspidalPair_depth0 D 𝒪 hmax v₀ hram ω hω_depth0

end Lib.HilbertGalois
