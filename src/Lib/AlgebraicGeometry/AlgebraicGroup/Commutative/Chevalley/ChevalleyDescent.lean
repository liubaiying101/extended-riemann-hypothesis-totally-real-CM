module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyAlgClosed
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentBridge
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces

/-!
# Chevalley Structure Theorem over Perfect Fields (`ChevalleyDescent`)

Discharges `Lib.HilbertModularForms.Geometry.Engine.ChevalleyLite k G` by combining
`ChevalleyAlgClosed.exists_abelianVariety_quotient_of_algClosed` with
`ChevalleyDescentBridge.chevalleyLite_of_algClosed_quotient`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

attribute [local instance] Functor.grpObjObj

/-- **Chevalley structure theorem (commutative smooth connected case over a perfect field).**
Discharges `Lib.HilbertModularForms.Geometry.Engine.ChevalleyLite k G` verbatim. -/
theorem chevalleyLite
    (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] :
    Lib.HilbertModularForms.Geometry.Engine.ChevalleyLite k G := by
  let K := AlgebraicClosure k
  let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK := (Over.pullback p).obj G
  have : IsCommMonObj GK := ((Over.pullback p).mapCommGrp.obj (CommGrp.mk G)).comm
  have : Smooth GK.hom := inferInstanceAs (Smooth (pullback.snd G.hom p))
  have : GeometricallyConnected GK.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.hom p))
  have : LocallyOfFiniteType GK.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom p))
  have : QuasiCompact GK.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom p))
  have : IsSeparated GK.hom := inferInstanceAs (IsSeparated (pullback.snd G.hom p))
  exact chevalleyLite_of_algClosed_quotient k G fun LK _ _ _ _ _ _ _ _ iK _ _ hmax ↦
    exists_abelianVariety_quotient_of_algClosed GK LK iK hmax

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
