module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShMapping
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Neron.Model
public import TauCeti.RingTheory.Henselian.Strict
import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentity
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers

/-!
# Existence of Néron Models over Strictly Henselian DVRs (BLR §7.1, Theorem 1)

Proves `exists_neronModel_of_isStrictlyHenselianDVR`: every abelian variety `A` over the fraction
field `K` of a strictly henselian discrete valuation ring `R` admits a Néron model over `Spec R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-- Every abelian variety over the fraction field `K` of a strictly henselian DVR `R` admits a
marked finite-type Néron model over `Spec R`. -/
theorem exists_neronModel_of_isStrictlyHenselianDVR
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (TauCeti.AlgebraicGeometry.Neron.NeronModel (Spec.algebraMap R K) A.toOver) := by
  obtain ⟨ID⟩ := exists_identityComponentModelData R K A
  let : GrpObj ID.G := ID.grpObj
  let : Smooth ID.G.hom := ID.smooth
  let : IsSeparated ID.G.hom := ID.isSeparated
  let : QuasiCompact ID.G.hom := ID.quasiCompact
  let : IsMonHom ID.eK.hom := ID.isMonHom_eK
  let : Finite (ComponentQuotient ID.G ID.eK) := ID.finite_componentQuotient
  obtain ⟨GD⟩ := exists_gluedNeronGroupData ID.G ID.eK
  exact ⟨{
    model := GD.N
    genericIso := GD.eN
    smooth := GD.smooth
    isSeparated := GD.isSeparated
    quasiCompact := GD.quasiCompact
    mappingProperty := neronMappingProperty_glued ID.S ID.chart0 ID.map_chart0_eK GD
  }⟩

end Lib.AlgebraicGeometry.Neron.Existence
