module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatch
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatch
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP01
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP05

/-!
# Universal local supercuspidal pair and projectively neat level construction

Combines `LocalCuspidalOrbitalMatch` (depth 0) and `LocalDepthMOrbitalMatch` (depth `m_ω ≥ 1`) into
`exists_localSupercuspidalPair` (for ANY smooth `ω : (New.LocInt v₀)ˣ →* ℂˣ` and ANY `m ≥ m_ω`),
and constructs the projectively neat level `(K', K₀, ω, m, f_D')` for ANY open compact `K` (even
when `v₀ ∈ S` and `K` is NOT maximal compact at `v₀`!).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Monotonicity of `IsLocalSupercuspidalPair` in the congruence level `m₀ ≤ m` (re-normalizing
`c_idemp` by `[localCongruence v₀ m₀ : localCongruence v₀ m]⁻¹`). -/
theorem IsLocalSupercuspidalPair.mono {D : QuatAlg F} {𝒪 : D.QuatOrder} {v₀ : New.FinPlace F}
    {ω : (New.LocInt v₀)ˣ →* ℂˣ} {m₀ m : ℕ} {c_idemp : ℂ}
    {f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ} {f_Div : (D.atFinPlace v₀)ˣ → ℂ}
    (h : IsLocalSupercuspidalPair D 𝒪 v₀ ω m₀ c_idemp f_GL2 f_Div) (hm : m₀ ≤ m) :
    ∃ c' : ℂ, IsLocalSupercuspidalPair D 𝒪 v₀ ω m c' f_GL2 f_Div := by
  exact QCT.IsLocalSupercuspidalPair_mono_impl h hm

/-- Universal existence of `IsLocalSupercuspidalPair` with `(c_idemp, f_GL2)` independent of `(D, 𝒪)`. -/
theorem exists_localSupercuspidalPair_universal (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ),
      ∀ (D : QuatAlg F) (𝒪 : D.QuatOrder), D.IsMaximalOrder 𝒪 → ¬ D.IsSplitAtFinPlace v₀ →
        ∃ f_Div : (D.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D 𝒪 v₀ ω m c_idemp f_GL2 f_Div := by
  exact QCT.exists_localSupercuspidalPair_universal v₀ ω m hω_triv

/-- Universal existence of `IsLocalSupercuspidalPair` for ANY smooth character
`ω : (New.LocInt v₀)ˣ →* ℂˣ` trivial on `1 + ϖ^{m+1} 𝓞_{v₀}`. -/
theorem exists_localSupercuspidalPair (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ),
      IsLocalSupercuspidalPair D 𝒪 v₀ ω m c_idemp f_GL2 f_Div := by
  exact QCT.exists_localSupercuspidalPair D 𝒪 hmax v₀ hram ω m hω_triv

/-- Construction of projectively neat level `(K', K₀, ω, m, f_D')` at `v₀` for ANY open compact `K`
(no `v₀ ∉ S` assumption required!): extracts a nonzero `Z_{v₀}(𝓞)`-eigenform `f_D'` with the EXACT
same `T_w, S_w` eigenvalues for all `w ≠ v₀, w ∉ S`, smooth character `ω : (New.LocInt v₀)ˣ →* ℂˣ`
trivial on `1 + ϖ^{m+1} 𝓞_{v₀}`, matching `N_{F/ℚ}` on `D.centerUnitsIn K'`, and `K' = K_away × GL₂(𝓞_{v₀})`,
`K₀ = K_away × localCongruence v₀ m ≤ K'`. -/
theorem exists_quat_cuspidal_level (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k) (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w)) (v₀ : New.FinPlace F)
    (f_D : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (K' K₀ : Subgroup D.QuatAdelic)
      (f_D' : DefiniteQuatFn D (QuatWeight.parallel k)),
      quatNeatDepth v₀ ≤ m ∧
      (∀ u : (New.LocInt v₀)ˣ,
        Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀) ∧
      (∀ u ∈ K', u ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
        ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
          (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ)) ∧
      f_D' ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀ ∧ f_D' ≠ 0 ∧
      (∀ u ∈ K', D.evalAt v₀ u = 1 → ∀ g : D.QuatAdelic, f_D' (g * u) = f_D' g) ∧
      (∀ (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic),
        f_D' (g * D.singleQuatUnit v₀ (Units.map (φ v₀).symm.toMonoidHom
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
        (ω u : ℂ) • f_D' g) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → quatHeckeT D w (φ w) K₀ f_D' = a_T w • f_D') ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S →
        quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D' =
          a_S w • f_D') := by
  exact QCT.exists_quat_cuspidal_level heven k hk_odd hk3 D hdef φ K hopen hcpt S hmax v₀ f_D hf hf0 a_T a_S hT hS

end Lib.HilbertGalois
