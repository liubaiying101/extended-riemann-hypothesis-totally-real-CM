module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronSh
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Lib.AlgebraicGeometry.Neron.Existence.Setup

/-!
# Discharge of `NeronExistsSh`
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Existence of a Néron model over the strict henselization of any universe-`0` DVR. -/
theorem neronExistsSh (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety (FractionRing (strictHenselizationDVR V))) :
    NeronExistsSh V A := by
  let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
    Algebra.compHom (AlgebraicClosure (IsLocalRing.ResidueField V))
      (algebraMap V (IsLocalRing.ResidueField V))
  have : IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) :=
    Lib.AlgebraicGeometry.Neron.Existence.isLocalHom_algebraMap_algebraicClosure_residueField V
  have : TauCeti.IsStrictlyHenselianLocalRing (strictHenselizationDVR V) :=
    Lib.AlgebraicGeometry.Neron.Existence.isStrictlyHenselianLocalRing_strictHenselization V
      (AlgebraicClosure (IsLocalRing.ResidueField V))
  exact Lib.AlgebraicGeometry.Neron.Existence.exists_neronModel_of_isStrictlyHenselianDVR
    (strictHenselizationDVR V) (FractionRing (strictHenselizationDVR V)) A

end Lib.HilbertModularForms.Geometry.Engine
