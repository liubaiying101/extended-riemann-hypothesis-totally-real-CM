module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP12
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP26

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Universal depth-0 local supercuspidal JL pair: `(c_idemp, f_GL2)` depend only on `(v₀, ω)`. -/
theorem exists_localSupercuspidalPair_depth0_universal (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (hω_depth0 : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) < 1 → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ),
      ∀ (D : QuatAlg F) (𝒪 : D.QuatOrder), D.IsMaximalOrder 𝒪 → ¬ D.IsSplitAtFinPlace v₀ →
        ∃ f_Div : (D.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D 𝒪 v₀ ω 0 c_idemp f_GL2 f_Div := by
  let _ := Fintype.ofFinite (New.ResField v₀)
  obtain ⟨ω_res, hω_res⟩ := omega_factor_res v₀ ω hω_depth0
  obtain ⟨K₂, _, _, θ, hreg, hθ_res⟩ := exists_regularDepth0Char_extending v₀ ω_res
  have hθ_ext : ∀ u : (New.LocInt v₀)ˣ,
      θ (Units.map ((algebraMap (New.ResField v₀) K₂).comp
        (IsLocalRing.residue (New.LocInt v₀))).toMonoidHom u) = ω u := fun u => by
    have hcomp : Units.map ((algebraMap (New.ResField v₀) K₂).comp
        (IsLocalRing.residue (New.LocInt v₀))).toMonoidHom u =
        Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom
          (Units.map (IsLocalRing.residue (New.LocInt v₀)).toMonoidHom u) := by
      ext1; rfl
    rw [hcomp, hθ_res, hω_res]
  refine ⟨((v₀.q : ℂ) - 1) / (Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ),
    localGL2Depth0TestFn v₀ K₂ θ, fun D 𝒪 hmax hram => ?_⟩
  obtain ⟨e_res, hsupp_div, hbiinv_div, hconj_div, hcent_div⟩ :=
    localDivDepth0TestFn_props D 𝒪 hmax v₀ hram ω θ hreg hθ_ext
  refine ⟨localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ,
    { c_ne_zero := localGL2Depth0TestFn_c_ne_zero v₀
      eval_one_ne_zero := localGL2Depth0TestFn_one_ne_zero v₀ θ
      supp_gl2 := localGL2Depth0TestFn_supp v₀ θ
      biinv_gl2 := localGL2Depth0TestFn_biinv_zero v₀ θ
      conj_gl2 := localGL2Depth0TestFn_conj v₀ hreg.1 θ
      cent_gl2 := localGL2Depth0TestFn_cent v₀ hreg.1 θ (fun u => by
        have hcomp : Units.map ((algebraMap (New.ResField v₀) K₂).comp
            (IsLocalRing.residue (New.LocInt v₀))).toMonoidHom u =
            Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom
              (Units.map (IsLocalRing.residue (New.LocInt v₀)).toMonoidHom u) := by
          ext1; rfl
        rw [← hcomp]
        exact hθ_ext u)
      idemp_gl2 := localGL2Depth0TestFn_idemp v₀ hreg
      supp_div := hsupp_div
      biinv_div := hbiinv_div
      conj_div := hconj_div
      cent_div := hcent_div
      split_vanish := localGL2Depth0TestFn_split_vanish v₀ hreg.1 θ
      ell_match := localGL2Depth0TestFn_ell_match D 𝒪 hmax v₀ hram hreg.1 e_res θ }⟩

/-- **Depth-0 Local Supercuspidal JL Pair**: for any `ω : (New.LocInt v₀)ˣ →* ℂˣ` trivial on
`1 + ϖ 𝓞_{v₀}`, constructs `(c_idemp, f_GL2, f_Div)` satisfying `IsLocalSupercuspidalPair` at `m = 0`. -/
theorem exists_localSupercuspidalPair_depth0 (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (hω_depth0 : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) < 1 → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ),
      IsLocalSupercuspidalPair D 𝒪 v₀ ω 0 c_idemp f_GL2 f_Div := by
  obtain ⟨c_idemp, f_GL2, hall⟩ := exists_localSupercuspidalPair_depth0_universal v₀ ω hω_depth0
  obtain ⟨f_Div, hpair⟩ := hall D 𝒪 hmax hram
  exact ⟨c_idemp, f_GL2, f_Div, hpair⟩

end Lib.HilbertGalois.LCO
