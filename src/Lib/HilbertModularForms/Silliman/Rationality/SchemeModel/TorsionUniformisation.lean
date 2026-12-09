module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionTriv
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.TorsionOrbit

/-!
# Torsion Refinement of the Uniformisation Orbit Theorem (`SchemeModel.TorsionUniformisation`)

Item (e) of the scheme-side inputs, at the level of the concrete RM family `X`. For the complex
points `rmExpPt X τ z` of the universal abelian scheme `X.A_U` (the image of `z` under the
uniformisation at `τ`):

1. `exists_equiv_of_uniformisation_pair_expMap`: the comparison equivalence `Φ` of two
   uniformisations of one fibre intertwines the exponential maps.
2. `exists_lattice_equiv_of_ηU_eq`: for `X.ηU τ₁ = X.ηU τ₂` there is an `𝓞 F`-linear lattice
   equivalence `Φ` with `rmExpPt X τ₂ (Φ z) = rmExpPt X τ₁ z`.
3. `exists_gammaPrincipal_smul_eq_of_rmExpPt_eq`: if in addition all `𝔪`-torsion points with
   equal standard coordinates coincide (`rmExpPt X τ₁ (v₀ τ₁ + v₁) = rmExpPt X τ₂ (v₀ τ₂ + v₁)` for
   `v ∈ 𝔪⁻¹ ⊕ 𝔟 𝔪⁻¹`), then `γ • τ₂ = τ₁` with `γ ∈ GammaPrincipal P 𝔪 cl`; for **every** nonzero
   integral ideal `𝔪`, even or odd.
4. `exists_gamma_smul_eq_of_rmExpPt_eq`: if only the `τ`-independent torsion points
   `t ∈ 𝔟 𝔫⁻¹ / 𝔟` coincide, then `γ ∈ Gamma P 𝔫 cl`; for every nonzero integral ideal `𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over FractionalIdeal
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
  New.Variety TauCeti TauCeti.HilbertModular
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Two uniformisations by `RMComplexSpace F` of the fibres of an RM abelian scheme at equal
complex points differ by an `𝓞 F`-linear lattice equivalence `Φ` intertwining the exponential
maps (as complex points of the total space `A`). -/
theorem exists_equiv_of_uniformisation_pair_expMap {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hη : η₁ = η₂)
    (u₁ : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F))
    (u₂ : Uniformisation ((Over.pullback η₂).obj A) (RMComplexSpace F))
    (hs₁ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u₁.expMap (rmIntAction d z) = d • u₁.expMap z)
    (hs₂ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u₂.expMap (rmIntAction d z) = d • u₂.expMap z) :
    ∃ Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F,
      (∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z)) ∧
      (∀ z, z ∈ u₁.lattice → Φ z ∈ u₂.lattice) ∧
      (∀ z, z ∈ u₂.lattice → Φ.symm z ∈ u₁.lattice) ∧
      ∀ z, ((isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₂).pointEquiv
          (u₂.expMap (Φ z))).left =
        ((isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₁).pointEquiv (u₁.expMap z)).left := by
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
  refine ⟨Φ, fun d z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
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
  · change ((isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₁).pointEquiv
      (u₂.expMap (Fm z))).left = _
    rw [hF]

section Family

variable {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- Two parameters with the same complex point `rmExpPt` differ by a period. -/
theorem sub_mem_rmLattice_of_rmExpPt_eq (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {z z' : RMComplexSpace F} (h : rmExpPt X τ z = rmExpPt X τ z') :
    z - z' ∈ rmLattice (P.t cl) τ := by
  have h1 : (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv
      ((X.u τ).expMap z) = (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U)
        (X.ηU τ)).pointEquiv ((X.u τ).expMap z') := Over.OverMorphism.ext h
  have h2 : (X.u τ).expMap z = (X.u τ).expMap z' :=
    (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv.injective h1
  rw [← X.u_lattice τ, (X.u τ).eq_zero_iff, map_sub, h2, sub_self]

/-- Adding a period does not change the complex point `rmExpPt`. -/
theorem rmExpPt_add_of_mem_rmLattice (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) {l : RMComplexSpace F}
    (hl : l ∈ rmLattice (P.t cl) τ) : rmExpPt X τ (z + l) = rmExpPt X τ z := by
  rw [← X.u_lattice τ] at hl
  rw [rmExpPt, rmExpPt, map_add, ((X.u τ).eq_zero_iff l).mp hl, add_zero]

/-- **Uniformisation comparison with exponential maps:** for `X.ηU τ₁ = X.ηU τ₂` there is an
`𝓞 F`-linear equivalence `Φ` of period lattices with `rmExpPt X τ₂ (Φ z) = rmExpPt X τ₁ z`. -/
theorem exists_lattice_equiv_of_ηU_eq (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {τ₁ τ₂ : HilbertHalfSpace F} (h : X.ηU τ₁ = X.ηU τ₂) :
    ∃ Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F,
      (∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z)) ∧
      (∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂) ∧
      (∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁) ∧
      ∀ z, rmExpPt X τ₂ (Φ z) = rmExpPt X τ₁ z := by
  obtain ⟨Φ, hΦ, hl, hl', hexp⟩ := exists_equiv_of_uniformisation_pair_expMap h (X.u τ₁)
    (X.u τ₂) (X.u_smul τ₁) (X.u_smul τ₂)
  rw [X.u_lattice τ₁, X.u_lattice τ₂] at hl hl'
  exact ⟨Φ, hΦ, hl, hl', hexp⟩

/-- **Torsion-cover orbit refinement (full level `𝔪`):** if `τ₁, τ₂` have the same moduli point
and all `𝔪`-torsion points with equal standard coordinates `v ∈ 𝔪⁻¹ ⊕ 𝔟 𝔪⁻¹` coincide in the
universal abelian scheme, then `γ • τ₂ = τ₁` for some `γ ∈ GammaPrincipal P 𝔪 cl`. Valid for
every nonzero integral ideal `𝔪` (in particular `𝔪 = (M)`, `M` even or odd). -/
theorem exists_gammaPrincipal_smul_eq_of_rmExpPt_eq
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (𝔪 : (Ideal (𝓞 F))⁰)
    {τ₁ τ₂ : HilbertHalfSpace F} (h : X.ηU τ₁ = X.ηU τ₂)
    (htors : ∀ v : Fin 2 → F, v 0 ∈ ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ →
      v 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ →
      rmExpPt X τ₁ (rmPeriodMap τ₁ v) = rmExpPt X τ₂ (rmPeriodMap τ₂ v)) :
    ∃ γ ∈ GammaPrincipal P 𝔪 cl, γ • τ₂ = τ₁ := by
  obtain ⟨Φ, hΦ, hl, hl', hexp⟩ := exists_lattice_equiv_of_ηU_eq X h
  exact exists_gammaPrincipal_smul_eq_of_torsion_congr P cl 𝔪 Φ hΦ hl hl' fun v h0 h1 ↦
    sub_mem_rmLattice_of_rmExpPt_eq X τ₂ ((hexp _).trans (htors v h0 h1))

/-- **Torsion-cover orbit refinement (`Γ₁(𝔫)`-structure):** if `τ₁, τ₂` have the same moduli
point and the `τ`-independent `𝔫`-torsion points `t ∈ 𝔟 𝔫⁻¹` coincide in the universal abelian
scheme, then `γ • τ₂ = τ₁` for some `γ ∈ Gamma P 𝔫 cl`. Valid for every nonzero integral ideal
`𝔫` (arbitrary powers of `2` allowed). -/
theorem exists_gamma_smul_eq_of_rmExpPt_eq
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (𝔫 : (Ideal (𝓞 F))⁰)
    {τ₁ τ₂ : HilbertHalfSpace F} (h : X.ηU τ₁ = X.ηU τ₂)
    (htors : ∀ t : F, t ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ →
      rmExpPt X τ₁ (rmPeriodMap τ₁ ![0, t]) = rmExpPt X τ₂ (rmPeriodMap τ₂ ![0, t])) :
    ∃ γ ∈ Gamma P 𝔫 cl, γ • τ₂ = τ₁ := by
  obtain ⟨Φ, hΦ, hl, hl', hexp⟩ := exists_lattice_equiv_of_ηU_eq X h
  exact exists_gamma_smul_eq_of_torsion_congr P cl 𝔫 Φ hΦ hl hl' fun t ht ↦
    sub_mem_rmLattice_of_rmExpPt_eq X τ₂ ((hexp _).trans (htors t ht))

/-- The level section `X.σ ω` at the moduli point of `τ` is the exponential of the level lift. -/
theorem rmExpPt_rmLevelLift (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex (P.t cl) e (r ^ i * (r * r * n))) :
    rmExpPt X τ (rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ ω) = X.ηU τ ≫ (X.σ ω).left :=
  (congrArg Over.Hom.left (X.σ_at ω τ)).symm

end Family

end Lib.HilbertModularForms.Silliman.Rationality
