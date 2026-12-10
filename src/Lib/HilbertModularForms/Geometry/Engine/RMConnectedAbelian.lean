module

public import Lib.Shimura.AbelianScheme.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Lib.General.Geometry.GeometricPoints
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Geometric Connectedness of `New.IsAbelianScheme`

Any smooth proper commutative group scheme `A → S` whose multiplication-by-`m` maps are surjective
for all `m ≠ 0` (`New.IsAbelianScheme`) has geometrically connected fibres (`GeometricallyConnected`):
over an algebraically closed field `L`, the finite component group `π₀(A_L)` is killed by its order
`m ≠ 0` while `[m]` is surjective, forcing `A_L` to be connected.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Over New

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma isGroupBaseChange_counit {S S' : Scheme.{0}} (b : S' ⟶ S) {O : Type} [CommRing O]
    {A : Over S} [New.AddObj A] [New.ModuleObj O A] :
    New.IsGroupBaseChange (R := O) b (A := A) ((Over.mapPullbackAdj b).counit.app A) where
  isPullback := IsPullback.of_hasPullback A.hom b
  linear {U} := by
    let e : ((Over.map b).obj U ⟶ A) ≃ (U ⟶ (Over.pullback b).obj A) :=
      (Over.mapPullbackAdj b).homEquiv U A
    have h_add (x y : (Over.map b).obj U ⟶ A) : e (x + y) = e x + e y := by
      unfold New.pullbackAddObj
      simp [e, Adjunction.homEquiv, Functor.map_add', comp_add]
    change IsLinearMap O e.symm
    exact (AddEquiv.linearEquiv O (AddEquiv.mk e h_add).symm).isLinear

@[instance_reducible]
private noncomputable def isAbelianScheme_pullback {S S' : Scheme.{0}} (b : S' ⟶ S) {B : Over S}
    [i : New.IsAbelianScheme B] : New.IsAbelianScheme ((Over.pullback b).obj B) :=
  have h := isGroupBaseChange_counit b (O := ℤ) (A := B)
  New.IsAbelianScheme.mk
    (toSmooth := MorphismProperty.of_isPullback h.isPullback i.toSmooth)
    (toIsProper := MorphismProperty.of_isPullback h.isPullback i.toIsProper) fun m hm ↦
      MorphismProperty.of_isPullback
        (.of_bot (by simp_rw [w, h.isPullback]) (h.nsmul_id_comp m).symm h.isPullback)
        (i.nsmul_surjective m hm)

theorem connectedSpace_of_isAbelianScheme_algClosed {L : Type} [Field L] [IsAlgClosed L]
    (A : Over (Spec (CommRingCat.of L))) [New.IsAbelianScheme A] :
    ConnectedSpace A.left := by
  have : AlgebraicGeometry.IsIntegral A.left := inferInstance
  infer_instance

theorem connectedSpace_pullback_of_isAbelianScheme_field {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] {K : Type} [Field K] (x : Spec (CommRingCat.of K) ⟶ S) :
    ConnectedSpace ↥(Limits.pullback A.hom x) := by
  let AK : Over (Spec (CommRingCat.of K)) := (Over.pullback x).obj A
  let _ : New.IsAbelianScheme AK := isAbelianScheme_pullback x
  let L : Type := AlgebraicClosure K
  let y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  let AL : Over (Spec (CommRingCat.of L)) := (Over.pullback y).obj AK
  let _ : New.IsAbelianScheme AL := isAbelianScheme_pullback y
  have h_conn : ConnectedSpace AL.left := connectedSpace_of_isAbelianScheme_algClosed AL
  have hy_surj : Set.range y = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun k ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ k⟩
  have h_surj : Function.Surjective (Limits.pullback.fst AK.hom y) := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst, hy_surj, Set.preimage_univ]
  rw [connectedSpace_iff_univ, ← h_surj.range_eq, ← Set.image_univ]
  exact ⟨⟨_, h_conn.toNonempty.some, Set.mem_univ _, rfl⟩,
    h_conn.toPreconnectedSpace.isPreconnected_univ.image _
      (Limits.pullback.fst AK.hom y).continuous.continuousOn⟩

theorem geometricallyConnected_of_isAbelianScheme {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] :
    GeometricallyConnected A.hom := by
  exact ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
    fun K _ x ↦ connectedSpace_pullback_of_isAbelianScheme_field x⟩

end Lib.HilbertModularForms.Geometry.Engine
