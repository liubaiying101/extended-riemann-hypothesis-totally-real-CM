module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ConsecWeightSections.AbstractConsecSections
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input

/-!
# Consecutive-Weight Nonvanishing Global Sections

Exports unconditional consecutive-weight nonvanishing global sections of `H.ω^{⊗ k₀}` and
`H.ω^{⊗ (k₀ + 1)}` evaluated via `evalViaTriv₁` at `η_unr_unconditional` and `orbComplexTriv₁`:
1. `exists_consec_weight_nonvanishing_sections_of_hodgeData`: generic version for any
   `S7HodgeSheafOData L Q`, `eℒ`, complex point `η : Spec ℂ ⟶ H.U'`, and weight-1 trivialization.
2. `exists_consec_weight_nonvanishing_sections_at`: sharper version for any single `τ ∈ ℍ^F`.
3. `exists_consec_weight_nonvanishing_sections`: orbit-level existential supplying
   `hasConvCuspSection`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ConsecWeightSections

section GenericHodgeData

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Generic consecutive-weight nonvanishing global sections for any `S7HodgeSheafOData L Q`,
Hodge–theta pullback isomorphism `eℒ`, complex point `η : Spec (.of ℂ) ⟶ H.U'.toScheme`,
and weight-1 trivialization `triv`. -/
theorem exists_consec_weight_nonvanishing_sections_of_hodgeData
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q)
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (η : Spec (.of ℂ) ⟶ H.U'.toScheme)
    (triv : (InvertibleSheaf.pullback η).obj H.ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :
    ∃ (k₀ : ℕ),
      (∃ (s₀ : Γ((TauCeti.tensorPow H.ω k₀).obj, ⊤)), evalViaTriv₁ η triv k₀ s₀ ≠ 0) ∧
      (∃ (s₁ : Γ((TauCeti.tensorPow H.ω (k₀ + 1)).obj, ⊤)),
        evalViaTriv₁ η triv (k₀ + 1) s₁ ≠ 0) := by
  have hprop_proj : IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule L.σ L.E.O')) :=
    isProper_proj_toSpecCoeff L.E.O' L.σ
  have hprop_sY' : IsProper L.sY' := by
    rw [← L.hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance hprop_proj
  have : IsLocallyNoetherian L.Y' := LocallyOfFiniteType.isLocallyNoetherian L.sY'
  have : IsNormalScheme L.Y' := H.hNormalY'
  have : IsFinite (projection L.σY' Q.hσ) := Q.instFiniteProj
  have : ((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω 1).obj).IsQuasicoherent :=
    (isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
      H.U' H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω 1)).1
  have : (H.ℳ_O 1).IsQuasicoherent := (H.isQuasicoherent_and_isFiniteType_ℳ_O 1).1
  let x₀ : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  obtain ⟨k₀, ⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩ :=
    exists_consec_nonvanishing_sections_abstract (projection L.σY' Q.hσ) H.U' H.ω
      Q.ℒ_even (isAmple_s7QuotientProjModel_ℒ_even Q) (2 * H.m) eℒ (η x₀)
  exact ⟨k₀,
    ⟨s₀, evalViaTriv₁_ne_zero_of_mem_nonvanishingLocus η triv k₀ s₀ x₀ hs₀⟩,
    ⟨s₁, evalViaTriv₁_ne_zero_of_mem_nonvanishingLocus η triv (k₀ + 1) s₁ x₀ hs₁⟩⟩

end GenericHodgeData

section TrueCoverUnconditional

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Sharper single-point version: at ANY `τ : HilbertHalfSpace F`, there exist `k₀ : ℕ` and
global sections `s₀ : Γ(H.ω^{⊗ k₀}, ⊤)`, `s₁ : Γ(H.ω^{⊗ (k₀ + 1)}, ⊤)` both nonvanishing at `τ`
under `evalViaTriv₁ (η τ) (t₁ τ)`. -/
theorem exists_consec_weight_nonvanishing_sections_at
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (τ : HilbertHalfSpace F) :
    let H := hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)
    let η := η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      (compQ (mkPrimeToPCuspPackage p 𝔫) q)
      (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO
    let t₁ := orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q
    ∃ (k₀ : ℕ),
      (∃ (s₀ : Γ((TauCeti.tensorPow H.ω k₀).obj, ⊤)),
        evalViaTriv₁ (η τ) (t₁ τ) k₀ s₀ ≠ 0) ∧
      (∃ (s₁ : Γ((TauCeti.tensorPow H.ω (k₀ + 1)).obj, ⊤)),
        evalViaTriv₁ (η τ) (t₁ τ) (k₀ + 1) s₁ ≠ 0) :=
  exists_consec_weight_nonvanishing_sections_of_hodgeData
    (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg))
    (pkgHT_unconditional P p 𝔫 hg).eℒ
    (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      (compQ (mkPrimeToPCuspPackage p 𝔫) q)
      (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO τ)
    (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q τ)

/-- **Unconditional Consecutive-Weight Nonvanishing Global Sections:** for every orbit
`q : Quotient (cuspDiaSetoid p 𝔫)`, there exist `k₀ : ℕ`, global sections `s₀` of weight `k₀` and
`s₁` of weight `k₀ + 1`, and points `τ₀, τ₁ ∈ ℍ^F` where `evalViaTriv₁` is nonzero. -/
theorem exists_consec_weight_nonvanishing_sections
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (hpos : HPosProp F p 𝔫)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let H := hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)
    let η := η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      (compQ (mkPrimeToPCuspPackage p 𝔫) q)
      (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO
    let t₁ := orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q
    ∃ (k₀ : ℕ),
      (∃ (s₀ : Γ((TauCeti.tensorPow H.ω k₀).obj, ⊤)) (τ₀ : HilbertHalfSpace F),
        evalViaTriv₁ (η τ₀) (t₁ τ₀) k₀ s₀ ≠ 0) ∧
      (∃ (s₁ : Γ((TauCeti.tensorPow H.ω (k₀ + 1)).obj, ⊤)) (τ₁ : HilbertHalfSpace F),
        evalViaTriv₁ (η τ₁) (t₁ τ₁) (k₀ + 1) s₁ ≠ 0) := by
  let _ := hpos
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  obtain ⟨k₀, ⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩ :=
    exists_consec_weight_nonvanishing_sections_at P p 𝔫 hg hsqf φO hφO q τ
  exact ⟨k₀, ⟨s₀, τ, hs₀⟩, ⟨s₁, τ, hs₁⟩⟩

end TrueCoverUnconditional

end Lib.HilbertModularForms.Silliman.ConstTerm.ConsecWeightSections
