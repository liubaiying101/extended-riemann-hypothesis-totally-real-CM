module

public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Pullback

/-!
# Interface for the Polarization-Range Index Bound (`polRange_index_le`)

Isolates the upper bound
`Nat.card ((Fin (Module.finrank ℚ F) → ℤ) ⧸ w.a.polRange) ≤ (r * r * n) ^ g * polDegree P e`
for a `UniformizationPointsWitness w` attached to a purely toric RM generic arc, matching the
binders produced by `exists_uniformization_points` and consumed by `PolRangeSNF`, `ThetaMatch`,
and `PolRangeDischarge`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over TauCeti.AlgebraicGeometry
  Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Upper bound on the polarization-range index `[ℤ^g : w.a.polRange]` for any global
uniformization witness `w` attached to a purely toric RM generic arc. -/
def PolRangeIndexLeProp : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}
    (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.E E']
    {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅
      (arc.abelianVariety.baseChange E').toOver)
    [IsMonHom eA.hom]
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj
      ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)
    (ι_F₁ : F₁ →+* ℂ), ι_F₁.comp (algebraMap arc.E F₁) = arc.ι →
    0 < M_tor →
    Nat.card ((Fin (Module.finrank ℚ F) → ℤ) ⧸ w.a.polRange) ≤
      (r * r * n) ^ Module.finrank ℚ F * polDegree P e

end Lib.HilbertModularForms.Geometry.Engine
