module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotient
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeHom
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Chevalley Structure Theorem over Algebraically Closed Fields (`ChevalleyAlgClosed`)

Combines `GroupQuotient.exists_quotientGroup`, `GroupQuotient.no_nontrivial_affine_closedSubgroup_quotient`,
and `NewtonSlopeHom.exists_pos_dim_affine_closedSubgroup_of_not_isProper` (Brion's Lemma 4.3.1) to prove
that the quotient `G / L_max` of a smooth connected commutative algebraic group over an algebraically
closed field by its maximal smooth connected affine closed subgroup is an `AbelianVariety`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

/-- Over an algebraically closed field `K`, the quotient of a smooth connected separated
finite-type commutative algebraic group `G` by its maximal smooth connected affine closed
subgroup `H` is an abelian variety `B_K`, with flat surjective quasi-compact quotient map
`q_K : G ⟶ B_K` whose kernel is `H`. -/
theorem exists_abelianVariety_quotient_of_algClosed
    {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (CommRingCat.of K)))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [IsAffine H.left] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left]
    (hmax : ∀ (H' : Over (Spec (.of K))) [GrpObj H'] [IsAffine H'.left] [Smooth H'.hom]
      [GeometricallyConnected H'.hom] [LocallyOfFiniteType H'.hom]
      (j' : H' ⟶ G) [IsMonHom j'] [IsClosedImmersion j'.left],
      ∃! h : H' ⟶ H, IsMonHom h ∧ h ≫ i = j') :
    ∃ (BK : TauCeti.AlgebraicGeometry.AbelianVariety K)
      (qK : G ⟶ BK.toOver) (_ : IsMonHom qK),
      Flat qK.left ∧ Surjective qK.left ∧ QuasiCompact qK.left ∧
      (∃ e : Limits.kernel (Grp.ofHom qK) ≅ Grp.mk H,
        e.inv.hom.hom ≫ (Limits.kernel.ι (Grp.ofHom qK)).hom.hom = i) ∧
      ∃ (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ qK = snd H G ≫ qK),
        IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left
          (congrArg CommaMorphism.left hinv)) := by
  obtain ⟨Q, _, _, _, _, _, _, _, π, _, hπ_flat, hπ_surj, hπ_qc, ⟨e, he⟩, hinv, hiso, _, _⟩ :=
    exists_quotientGroup G H i
  have hQ_proper : IsProper Q.hom := by
    by_contra hnp
    obtain ⟨A, _, _, _, _, _, _, j, _, _, hpos⟩ :=
      exists_pos_dim_affine_closedSubgroup_of_not_isProper Q hnp
    have h0 := no_nontrivial_affine_closedSubgroup_quotient G H Q i hmax π hinv hiso A j
    exact hpos.ne' h0
  have hQ_gi : GeometricallyIntegral Q.hom :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral Q.hom
  let BK : TauCeti.AlgebraicGeometry.AbelianVariety K :=
    { toOver := Q
      grpObj := inferInstance
      isProper := hQ_proper
      geometricallyIntegral := hQ_gi }
  exact ⟨BK, π, inferInstance, hπ_flat, hπ_surj, hπ_qc, ⟨e, he⟩, hinv, hiso⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
