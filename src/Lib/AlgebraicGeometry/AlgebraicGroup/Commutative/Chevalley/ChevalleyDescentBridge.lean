module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Lib.AlgebraicGeometry.AbelianVariety.Projective
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentAux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentGluing
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentOrbit
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentQuotient
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentQuotientAux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.CommutativeAffineSplit

/-!
# End-to-End Descent Assembly to `ChevalleyLite` (`ChevalleyDescentBridge`)

Combines:
1. `exists_maximal_affine_closedSubgroup_descent` + `exists_torus_unipotent_iso_of_perfectField`
   (`ChevalleyDescentAux`) to descend and split the maximal affine subgroup `L ↪ G` (`L ≅ T × U`);
2. the algebraically-closed quotient hypothesis `halg` on `(LK, iK)` to get `BK` and `qK`;
3. `exists_quotient_descentDatum` (`ChevalleyDescentQuotient`) to equip `BK` with descent datum `DB`;
4. `isProjectiveOver_of_abelianVariety` (`AbelianVariety/Projective`),
   `exists_isAffineOpen_subset_of_finite_of_isProjectiveOver`, and
   `exists_isStable_isAffine_open_of_quotient_descent` (`ChevalleyDescentOrbit`) to cover `BK`
   by `DB`-stable affine opens;
5. `exists_baseChange_hom_isIso_of_forall_isStable_isAffine` (`ChevalleyDescentGluing`) for
   effectivity of `DB`;
6. `exists_abelianVariety_quotient_of_effective_descent` (`ChevalleyDescentQuotient`) to obtain
   `B`, `q : Grp.mk G ⟶ Grp.mk B.toOver`, and `kernel q ≅ Grp.mk L ≅ Grp.mk (T × U)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

attribute [local instance] Functor.grpObjObj

theorem chevalleyLite_of_algClosed_quotient
    (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (halg :
      let K := AlgebraicClosure k
      let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
      let GK := (Over.pullback p).obj G
      let _ : GrpObj GK := Functor.grpObjObj (F := Over.pullback p) (G := G)
      ∀ (LK : Over (Spec (.of K))) [GrpObj LK] [IsCommMonObj LK] [IsAffine LK.left]
        [Smooth LK.hom] [GeometricallyConnected LK.hom] [LocallyOfFiniteType LK.hom]
        [QuasiCompact LK.hom] [IsSeparated LK.hom]
        (iK : LK ⟶ GK) [IsMonHom iK] [IsClosedImmersion iK.left],
        (∀ (H : Over (Spec (.of K))) [GrpObj H] [IsAffine H.left] [Smooth H.hom]
          [GeometricallyConnected H.hom] [LocallyOfFiniteType H.hom]
          (h : H ⟶ GK) [IsMonHom h] [IsClosedImmersion h.left],
          ∃! g : H ⟶ LK, IsMonHom g ∧ g ≫ iK = h) →
        ∃ (BK : TauCeti.AlgebraicGeometry.AbelianVariety K)
          (qK : GK ⟶ BK.toOver) (_ : IsMonHom qK),
          Flat qK.left ∧ Surjective qK.left ∧ QuasiCompact qK.left ∧
          (∃ e : Limits.kernel (Grp.ofHom qK) ≅ Grp.mk LK,
            e.inv.hom.hom ≫ (Limits.kernel.ι (Grp.ofHom qK)).hom.hom = iK) ∧
          ∃ (hinv : ((iK ⊗ₘ 𝟙 GK) ≫ μ[GK]) ≫ qK = snd LK GK ≫ qK),
            IsIso (pullback.lift (((iK ⊗ₘ 𝟙 GK) ≫ μ[GK]).left) (snd LK GK).left
              (congrArg CommaMorphism.left hinv))) :
    Lib.HilbertModularForms.Geometry.Engine.ChevalleyLite k G := by
  let K := AlgebraicClosure k
  let S := Spec (CommRingCat.of k)
  let S' := Spec (CommRingCat.of K)
  let p : S' ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK := (Over.pullback p).obj G
  obtain ⟨L, _, _, _, _, _, _, j, hj_mon, hj_cl, hmax⟩ :=
    exists_maximal_affine_closedSubgroup_descent k G
  let L_aff : TauCeti.AffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨Grp.mk L, (affineGroupSchemeProperty_iff (Grp.mk L)).mpr inferInstance⟩
  let L_ft : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨L_aff, (finiteTypeAffineGroupSchemeProperty_iff (S := CommRingCat.of k) L_aff).mpr inferInstance⟩
  obtain ⟨T, U, hT, hU, ⟨eTU⟩⟩ := exists_torus_unipotent_iso_of_perfectField k L_ft
  let LK := (Over.pullback p).obj L
  let iK : LK ⟶ GK := (Over.pullback p).map j
  have : IsCommMonObj LK := ((Over.pullback p).mapCommGrp.obj (CommGrp.mk L)).comm
  have : IsAffineHom L.hom := inferInstance
  have : IsAffineHom (pullback.snd L.hom p) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback L.hom p)
      inferInstance
  have : IsAffine LK.left := isAffine_of_isAffineHom (pullback.snd L.hom p)
  have : Smooth LK.hom := inferInstanceAs (Smooth (pullback.snd L.hom p))
  have : GeometricallyConnected LK.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd L.hom p))
  have : LocallyOfFiniteType LK.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd L.hom p))
  have : QuasiCompact LK.hom := inferInstanceAs (QuasiCompact (pullback.snd L.hom p))
  have : IsSeparated LK.hom := inferInstanceAs (IsSeparated (pullback.snd L.hom p))
  have : IsClosedImmersion iK.left := by
    have hpb := (TauCeti.DescentDatum.isPullback_baseChangeHom p j).flip
    rw [TauCeti.DescentDatum.baseChangeHom_hom] at hpb
    exact MorphismProperty.of_isPullback hpb ‹_›
  obtain ⟨BK, qK, hqK_mon, hqK_flat, hqK_surj, hqK_qc, ⟨e_ker, he_ker⟩, hinv, hiso⟩ :=
    halg LK iK hmax
  obtain ⟨DB, qHom, hqHom⟩ := exists_quotient_descentDatum k G L j BK.toOver qK hinv hiso
  have : Algebra.IsAlgebraic k K := AlgebraicClosure.isAlgebraic k
  have hp_flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  have : Flat p := hp_flat
  have : QuasiCompact p := inferInstance
  have : Surjective p := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : IsSeparated BK.toOver.hom := inferInstance
  have : QuasiCompact BK.toOver.hom := inferInstance
  have : Surjective qHom.hom.left := by rw [hqHom]; exact hqK_surj
  have : BK.toScheme.IsProjectiveOver K :=
    Lib.AlgebraicGeometry.AbelianVariety.isProjectiveOver_of_abelianVariety BK
  have hfin : ∀ F : Set BK.toOver.left, F.Finite →
      ∃ V : BK.toOver.left.Opens, IsAffineOpen V ∧ F ⊆ (V : Set BK.toOver.left) :=
    fun F hF ↦ exists_isAffineOpen_subset_of_finite_of_isProjectiveOver (K := K) BK.toScheme F hF
  have hcov := exists_isStable_isAffine_open_of_quotient_descent k G BK.toOver DB qHom hfin
  obtain ⟨B₀, gB, hgB⟩ := exists_baseChange_hom_isIso_of_forall_isStable_isAffine DB hcov
  obtain ⟨B, q, hq_flat, hq_surj, ⟨e_qker⟩⟩ :=
    exists_abelianVariety_quotient_of_effective_descent k G L j BK qK e_ker he_ker DB qHom hqHom
      B₀ gB
  exact ⟨B, q, T, U, hq_flat, hq_surj, hT, hU, ⟨e_qker ≪≫ eTU⟩⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
