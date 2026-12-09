module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit

/-!
# Uniformisation Orbit Theorem (`UniformisationOrbit`)

Two points `τ₁, τ₂ ∈ ℍ^F` with the same moduli point `X.ηU τ₁ = X.ηU τ₂` of the concrete RM
family lie in one orbit of the full lattice stabiliser `GammaPrincipal P 1 cl`:

1. `exists_equiv_of_uniformisation_pair`: two uniformisations of the same fibre `A_η` by
   `RMComplexSpace F` differ by a `ℂ`-linear equivalence `Φ` (`Uniformisation.universal` in both
   directions + `Uniformisation.linear_ext`) which is `𝓞 F`-linear and matches the period
   lattices.
2. `exists_gammaPrincipal_one_smul_eq_of_ηU_eq`: combining with
   `RMLatticeOrbit.exists_gammaPrincipal_one_smul_eq_of_lattice_equiv`,
   `X.ηU τ₁ = X.ηU τ₂ → ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₂ = τ₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Two uniformisations by `RMComplexSpace F` of the fibres of an RM abelian scheme `A` at equal
complex points `η₁ = η₂`, both compatible with the `𝓞 F`-action, differ by an `𝓞 F`-linear
`ℂ`-linear equivalence matching the period lattices. -/
theorem exists_equiv_of_uniformisation_pair {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hη : η₁ = η₂)
    (u₁ : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F))
    (u₂ : Uniformisation ((Over.pullback η₂).obj A) (RMComplexSpace F))
    (hs₁ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u₁.expMap (rmIntAction d z) = d • u₁.expMap z)
    (hs₂ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u₂.expMap (rmIntAction d z) = d • u₂.expMap z) :
    ∃ Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F,
      (∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z)) ∧
      (∀ z, z ∈ u₁.lattice → Φ z ∈ u₂.lattice) ∧
      (∀ z, z ∈ u₂.lattice → Φ.symm z ∈ u₁.lattice) := by
  subst hη
  obtain ⟨Fm, hF⟩ := u₂.universal u₁.expMap (u₁.immersive 0).1
  obtain ⟨Gm, hG⟩ := u₁.universal u₂.expMap (u₂.immersive 0).1
  have hGF : Gm.comp Fm = ContinuousLinearMap.id ℂ (RMComplexSpace F) :=
    u₁.linear_ext fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, hG, hF, ContinuousLinearMap.id_apply]
  have hFG : Fm.comp Gm = ContinuousLinearMap.id ℂ (RMComplexSpace F) :=
    u₂.linear_ext fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, hF, hG, ContinuousLinearMap.id_apply]
  let Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F :=
    ContinuousLinearEquiv.ofContinuousLinearMap Fm Gm hFG hGF
  refine ⟨Φ, fun d z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hcomm : Fm.comp (rmIntAction d) = (rmIntAction d).comp Fm :=
      u₂.linear_ext fun y ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hF, hs₁, hs₂, hF]
    exact congrArg (fun T : RMComplexSpace F →L[ℂ] RMComplexSpace F ↦ T z) hcomm
  · rw [u₂.eq_zero_iff]
    change u₂.expMap (Fm z) = 0
    rw [hF]
    exact (u₁.eq_zero_iff z).mp hz
  · rw [u₁.eq_zero_iff]
    change u₁.expMap (Gm z) = 0
    rw [hG]
    exact (u₂.eq_zero_iff z).mp hz

/-- **Uniformisation orbit theorem:** if two points `τ₁, τ₂ ∈ ℍ^F` have the same moduli point
`X.ηU τ₁ = X.ηU τ₂` in the concrete RM family on the component `cl`, then `τ₁ = γ • τ₂` for some
`γ` in the full lattice stabiliser `GammaPrincipal P 1 cl`. -/
theorem exists_gammaPrincipal_one_smul_eq_of_ηU_eq (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ}
    {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {τ₁ τ₂ : HilbertHalfSpace F}
    (h : X.ηU τ₁ = X.ηU τ₂) : ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₂ = τ₁ := by
  obtain ⟨Φ, hΦ, hl, hl'⟩ := exists_equiv_of_uniformisation_pair h (X.u τ₁) (X.u τ₂)
    (X.u_smul τ₁) (X.u_smul τ₂)
  rw [X.u_lattice τ₁, X.u_lattice τ₂] at hl
  rw [X.u_lattice τ₁, X.u_lattice τ₂] at hl'
  exact exists_gammaPrincipal_one_smul_eq_of_lattice_equiv P cl Φ hΦ hl hl'

end Lib.HilbertModularForms.Silliman.Rationality
