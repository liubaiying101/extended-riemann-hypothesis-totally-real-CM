module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeRank
public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeExt
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization

/-!
# Galois Splitting Descent at Level `D = [ℤ^g : w.a.polRange]`

Given a `UniformizationPointsWitness w` over `F₁`, constructs a finite Galois extension `F₂ / F₁`
adjoining `D`-th roots of `w.b` and all `D`-th roots of unity (`D := Nat.card ((Fin g → ℤ) ⧸ w.a.polRange)`),
together with the descended torus homomorphism `u_F₂ : (Fin g → F₂ˣ) →* A_{F₂}(F₂)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section SNFWitness

/-- Bundled Galois extension `F₂ / F₁` at level `M = D := Nat.card ((Fin g → ℤ) ⧸ w.a.polRange)`. -/
structure PolRangeSNFData
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁) where
  D : ℕ
  M : ℕ
  hD_eq : D = Nat.card ((Fin g → ℤ) ⧸ w.a.polRange)
  hM_eq : M = D
  hD_pos : 0 < D
  hM_pos : 0 < M
  F₂ : Type
  [instF₂NF : NontriviallyNormedField F₂]
  [instF₂Ult : IsUltrametricDist F₂]
  [instF₂Comp : CompleteSpace F₂]
  [instF₂Char0 : CharZero F₂]
  [instF₂AlgE' : Algebra E' F₂]
  [instF₂NA : NormedAlgebra F₁ F₂]
  [instF₂Tower : IsScalarTower E' F₁ F₂]
  [instF₂FinF₁ : Module.Finite F₁ F₂]
  [instF₂GalF₁ : IsGalois F₁ F₂]
  hF₂_algMap_norm : ∀ z : F₁, ‖algebraMap F₁ F₂ z‖ = ‖z‖
  u_F₂ : (Fin g → F₂ˣ) →*
    (Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶
      (Over.pullback (Spec.algebraMap E' F₂)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))
  hu_F₂_eval : ∀ (x : Fin g → F₂ˣ) (hx : ∀ i, w.r_g.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ w.r_g.R i),
    x ∈ torusPolyannulus F₂ g w.δ →
    (u_F₂ x).left ≫ Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₂) =
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₂) w.r_g x hx).toRingHom) ≫ w.u_gF₁.left ≫
        Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₁)
  hu_F₂_ker : u_F₂.ker = w.u_F₁.ker.map (torusMap (algebraMap F₁ F₂) g)
  hF₂_tor_card : Nat.card (torsionSubgroup ((Fin g → F₂ˣ) ⧸ u_F₂.ker) mul_comm M) = M ^ (2 * g)
  hroots_b : ∀ j i, ∃ r : F₂ˣ, r ^ M = Units.map (algebraMap F₁ F₂).toMonoidHom ((w.b j).1 i)
  hζ₂ : ∃ ζ : F₂, IsPrimitiveRoot ζ M

attribute [instance] PolRangeSNFData.instF₂NF PolRangeSNFData.instF₂Ult PolRangeSNFData.instF₂Comp
  PolRangeSNFData.instF₂Char0 PolRangeSNFData.instF₂AlgE' PolRangeSNFData.instF₂NA
  PolRangeSNFData.instF₂Tower PolRangeSNFData.instF₂FinF₁ PolRangeSNFData.instF₂GalF₁

theorem exists_polRangeSNFData
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁] [Algebra E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁) :
    Nonempty (PolRangeSNFData w) := by
  classical
  have _ : Finite ((Fin g → ℤ) ⧸ w.a.polRange) := w.a.finite_quotient_polRange w.ha_ample.1 w.ha_ample.2.1
  let D : ℕ := Nat.card ((Fin g → ℤ) ⧸ w.a.polRange)
  have hD_pos : 0 < D := Nat.card_pos
  obtain ⟨ext⟩ := exists_polRangeDescentExt w hD_pos
  exact ⟨⟨D, D, rfl, rfl, hD_pos, hD_pos, ext.F₂, ext.hF₂_algMap_norm, ext.u_F₂, ext.hu_F₂_eval,
    ext.hu_F₂_ker, ext.hF₂_tor_card, ext.hroots_b, ext.hζ₂⟩⟩

end SNFWitness
end Lib.HilbertModularForms.Geometry.Engine
