module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Over
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Classification
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.AffineGroupScheme.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.FaithfullyFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Image
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Mod.Algebra

/-!
# Maximal smooth connected affine closed subgroup of a commutative algebraic group

Over an algebraically closed field `K`, every smooth connected commutative algebraic group `G`
contains a unique maximal smooth connected affine closed subgroup `L` (Chevalley's theorem,
Step 1): `isClosed_range_of_isMonHom`, `surjective_toImageOver_of_isMonHom`,
`isAffine_imageOver_of_isAffine`, `exists_affine_closed_subgroup_containing`, and
`exists_maximal_affine_closedSubgroup`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Topology
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma locallyOfFiniteType_imageOver {S : Scheme} {X Y : Over S} (f : X ⟶ Y)
    [LocallyOfFiniteType Y.hom] : LocallyOfFiniteType f.imageOver.hom := by
  rw [Over.Hom.imageOver_hom]; exact locallyOfFiniteType_comp _ _

private lemma topologicalKrullDim_eq_nat {X : Scheme} (hx : Nonempty X)
    (hnt : topologicalKrullDim X ≠ ⊤) : ∃ d : ℕ, topologicalKrullDim X = d := by
  obtain ⟨x⟩ := hx
  have hnb : topologicalKrullDim X ≠ ⊥ :=
    Order.krullDim_ne_bot_iff.mpr ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  cases h : topologicalKrullDim X with
  | bot => exact absurd h hnb
  | coe n => cases n with | top => exact absurd h hnt | coe n => exact ⟨n, rfl⟩

private lemma isAffine_of_iso_cokernels {K : Type} [Field K]
    {H Q₁ Q₂ : Grp (Over (Spec (CommRingCat.of K)))} (p : H ⟶ Q₁) (q : H ⟶ Q₂)
    [QuasiCompact p.hom.hom.left] [Flat p.hom.hom.left] [Surjective p.hom.hom.left]
    [QuasiCompact q.hom.hom.left] [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    (eK : kernel p ≅ kernel q) (heK : eK.hom ≫ kernel.ι q = kernel.ι p)
    (hQ₁ : IsAffine Q₁.X.left) : IsAffine Q₂.X.left := by
  have hp_colim := TauCeti.GroupScheme.isColimitKernelCofork p
  have hq_colim := TauCeti.GroupScheme.isColimitKernelCofork q
  have hqp : kernel.ι q ≫ p = 0 := by rw [← Iso.inv_hom_id_assoc eK (kernel.ι q), heK]; simp
  have hpq : kernel.ι p ≫ q = 0 := by rw [← heK, Category.assoc, kernel.condition, comp_zero]
  let u := hp_colim.desc (CokernelCofork.ofπ q hpq)
  let v := hq_colim.desc (CokernelCofork.ofπ p hqp)
  have hu : p ≫ u = q := hp_colim.fac _ WalkingParallelPair.one
  have hv : q ≫ v = p := hq_colim.fac _ WalkingParallelPair.one
  let eQ : Q₂ ≅ Q₁ := ⟨v, u, hq_colim.hom_ext (by rintro (_ | _); simp; simp [← Category.assoc, hv, hu]),
    hp_colim.hom_ext (by rintro (_ | _); simp; simp [← Category.assoc, hu, hv])⟩
  exact (IsAffine.iff_of_isIso ((Over.forget _).mapIso ((Grp.forget _).mapIso eQ)).hom).mpr hQ₁

section Main

variable {K : Type} [Field K] [IsAlgClosed K]
variable {G : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G]
  [Smooth G.hom] [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom]
  [QuasiCompact G.hom] [IsSeparated G.hom]

section Image
variable {H : Over (Spec (CommRingCat.of K))} [GrpObj H] [LocallyOfFiniteType H.hom]
  [QuasiCompact H.hom]

omit [Smooth G.hom] [GeometricallyConnected G.hom] [IsSeparated G.hom] in
/-- The topological image of a homomorphism from a finite-type group scheme `H` into `G`
is closed. -/
theorem isClosed_range_of_isMonHom (f : H ⟶ G) [IsMonHom f] :
    IsClosed (Set.range f.left) := by
  let _ : ModObj H G := (Mod.comapRegular f).mod
  have : CompactSpace H.left := QuasiCompact.compactSpace_of_compactSpace H.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  obtain ⟨y, hy, -⟩ := TauCeti.SchemeAction.exists_isClosed_orbit_subset_orbitClosure H (1 : _ ⟶ G)
  have hmap : TauCeti.orbitMap H y = f ≫ (TauCeti.leftTranslation y).hom := by
    calc TauCeti.orbitMap H y = 𝟙 H ≫ TauCeti.orbitMap H y := (Category.id_comp _).symm
      _ = f * (toUnit H ≫ y) := by simp [Hom.smul_def, ← Hom.mul_def]
      _ = (toUnit H ≫ y) * f := mul_comm _ _
      _ = f ≫ (TauCeti.leftTranslation y).hom := (TauCeti.comp_leftTranslation_hom f y).symm
  rw [TauCeti.SchemeAction.orbit_def, hmap, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] at hy
  exact (Scheme.homeoOfIso ((Over.forget _).mapIso (TauCeti.leftTranslation y))).isClosed_image.mp hy

omit [Smooth G.hom] [GeometricallyConnected G.hom] in
/-- The canonical map from `H` to the scheme-theoretic image of `f : H ⟶ G` is surjective. -/
theorem surjective_toImageOver_of_isMonHom (f : H ⟶ G) [IsMonHom f] :
    Surjective f.toImageOver.left := by
  have : QuasiCompact (f.left ≫ G.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact f.left := QuasiCompact.of_comp f.left G.hom
  rw [Over.Hom.toImageOver_left]; exact ⟨f.left.toImage_surjective_of_isClosed_range (isClosed_range_of_isMonHom f)⟩

omit [IsAlgClosed K] [Smooth G.hom] [GeometricallyConnected G.hom] [QuasiCompact G.hom]
  [LocallyOfFiniteType H.hom] in
private lemma imageOver_smooth_geometricallyConnected (f : H ⟶ G) [IsMonHom f]
    [Smooth H.hom] [GeometricallyConnected H.hom] :
    have : QuasiCompact (f.left ≫ G.hom) := by rw [Over.w]; infer_instance
    have : QuasiCompact f.left := QuasiCompact.of_comp f.left G.hom
    let _ : GrpObj f.imageOver := Over.Hom.grpObjImageOver f
    IsCommMonObj f.imageOver ∧ Smooth f.imageOver.hom ∧
      GeometricallyConnected f.imageOver.hom ∧ LocallyOfFiniteType f.imageOver.hom := by
  have : QuasiCompact (f.left ≫ G.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact f.left := QuasiCompact.of_comp f.left G.hom
  let _ : GrpObj f.imageOver := Over.Hom.grpObjImageOver f
  have : IsMonHom f.imageιOver := Over.Hom.isMonHom_imageιOver f
  have : Mono f.imageιOver := Over.mono_of_mono_left f.imageιOver
  have : GeometricallyIntegral (f.left ≫ G.hom) := by
    rw [Over.w f]; exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral H.hom
  have : GeometricallyIntegral f.imageOver.hom := by
    rw [Over.Hom.imageOver_hom]; exact f.left.geometricallyIntegral_imageι_comp G.hom
  have : LocallyOfFiniteType f.imageOver.hom := locallyOfFiniteType_imageOver f
  let _ : GrpObj (Over.mk f.imageOver.hom) := Over.Hom.grpObjImageOver f
  exact ⟨TauCeti.isCommMonObj_of_mono f.imageιOver, smooth_of_grpObj f.imageOver.hom, inferInstance, ‹_›⟩

omit [Smooth G.hom] [GeometricallyConnected G.hom] in
/-- Under the hypotheses of `isClosed_range_of_isMonHom`, if `H` is smooth, geometrically
connected, and affine, then the scheme-theoretic image `f.imageOver` is affine. -/
theorem isAffine_imageOver_of_isAffine (f : H ⟶ G) [IsMonHom f]
    [Smooth H.hom] [GeometricallyConnected H.hom] [IsAffine H.left] :
    IsAffine f.imageOver.left := by
  have : QuasiCompact (f.left ≫ G.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact f.left := QuasiCompact.of_comp f.left G.hom
  let _ : GrpObj f.imageOver := Over.Hom.grpObjImageOver f
  have ⟨_, _, _, _⟩ := imageOver_smooth_geometricallyConnected f
  have : IsMonHom f.toImageOver := Over.Hom.isMonHom_toImageOver f
  have : Surjective f.toImageOver.left := surjective_toImageOver_of_isMonHom f
  have : LocallyOfFiniteType (f.toImageOver.left ≫ f.imageOver.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType f.toImageOver.left := locallyOfFiniteType_of_comp f.toImageOver.left f.imageOver.hom
  have : GeometricallyReduced f.imageOver.hom := TauCeti.AlgebraicGeometry.Smooth.geometricallyReduced f.imageOver.hom
  have : Flat f.toImageOver.left := TauCeti.GroupScheme.flat_of_surjective f.toImageOver
  let q : Grp.mk H ⟶ Grp.mk f.imageOver := Grp.ofHom f.toImageOver
  have : QuasiCompact q.hom.hom.left := inferInstanceAs (QuasiCompact f.toImageOver.left)
  have : Flat q.hom.hom.left := inferInstanceAs (Flat f.toImageOver.left)
  have : Surjective q.hom.hom.left := inferInstanceAs (Surjective f.toImageOver.left)
  have hEss := AlgebraicGeometry.essImage_hopfSpec.mpr (inferInstance : IsAffine (Grp.mk H).X.left)
  let A : _root_.CommHopfAlgCat.{0} K := hEss.witness.unop
  let F := AlgebraicGeometry.hopfSpec (CommRingCat.of K)
  let eH : F.obj (op A) ≅ Grp.mk H := hEss.getIso
  have : Algebra.FiniteType K A := (TauCeti.algebraFiniteType_iff_locallyOfFiniteType_hopfSpec K A).mpr <|
    (MorphismProperty.over_iso_iff (@LocallyOfFiniteType) ((Grp.forget _).mapIso eH)).mpr
      (inferInstanceAs (LocallyOfFiniteType H.hom))
  have _ := (TauCeti.geometricallyReducedCommHopfAlgProperty_iff K A).mp
    ((TauCeti.geometricallyReducedCommHopfAlg_iff_geometricallyReduced_hopfSpec K A).mpr <|
      (MorphismProperty.over_iso_iff (@GeometricallyReduced) ((Grp.forget _).mapIso eH)).mpr
        (TauCeti.AlgebraicGeometry.Smooth.geometricallyReduced H.hom))
  have : Algebra.IsGeometricallyReduced K A := (Algebra.isGeometricallyReduced_field_iff K A).mpr <|
    isReduced_of_injective _ (Algebra.TensorProduct.comm K A (AlgebraicClosure K)).symm.injective
  have : IsClosedImmersion η[f.imageOver].left :=
    isClosedImmersion_of_comp_eq_id f.imageOver.hom _ (Over.w η[f.imageOver])
  have : IsClosedImmersion (kernel.ι q).hom.hom.left :=
    MorphismProperty.of_isPullback (TauCeti.GroupScheme.isPullback_kernel_left q).flip ‹_›
  have : IsClosedImmersion (kernel.ι q ≫ eH.inv).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]; infer_instance
  let P := TauCeti.ClosedSubgroupScheme.mk (kernel.ι q ≫ eH.inv)
  let I := OrderDual.ofDual ((TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup A).symm P)
  have hP_val : Subobject.mk (TauCeti.CommHopfAlgCat.quotientSpecι A I) =
      Subobject.mk (kernel.ι q ≫ eH.inv) := by
    rw [← TauCeti.CommHopfAlgCat.quotientClosedSubgroup_coe,
      ← TauCeti.ClosedSubgroupScheme.coe_mk (kernel.ι q ≫ eH.inv)]
    exact congrArg (·.val) (TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_apply_symm_apply A P)
  have : Mono (TauCeti.CommHopfAlgCat.quotientSpecι A I) := (Grp.forget _).mono_of_mono_map (Over.mono_of_mono_left _)
  let eN := Subobject.isoOfMkEqMk (TauCeti.CommHopfAlgCat.quotientSpecι A I)
    (kernel.ι q ≫ eH.inv) hP_val
  have heN0 : eN.hom ≫ kernel.ι q ≫ eH.inv = TauCeti.CommHopfAlgCat.quotientSpecι A I := by simp [eN]
  have heN : eN.hom ≫ kernel.ι q = TauCeti.CommHopfAlgCat.quotientSpecι A I ≫ eH.hom := by rw [← heN0]; simp
  have heN_inv : eN.inv ≫ TauCeti.CommHopfAlgCat.quotientSpecι A I = kernel.ι q ≫ eH.inv := by rw [← heN0, Iso.inv_hom_id_assoc]
  have hI : I.IsNormal := by
    rw [TauCeti.CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
    intro B
    let Z := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))
    let SA := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K))
    let SI := (Spec (CommRingCat.of (A.quotient I))).asOver (Spec (CommRingCat.of K))
    let eH_hom : SA ⟶ H := eH.hom.hom.hom
    let eH_inv : H ⟶ SA := eH.inv.hom.hom
    let eN_hom : SI ⟶ (kernel q).X := eN.hom.hom.hom
    let eN_inv : (kernel q).X ⟶ SI := eN.inv.hom.hom
    let ιI : SI ⟶ SA := (TauCeti.CommHopfAlgCat.quotientSpecι A I).hom.hom
    have : IsMonHom eH_hom := inferInstanceAs (IsMonHom eH.hom.hom.hom)
    let φ : TauCeti.HopfAlgebra.points (R := K) (H := A) B →* (Z ⟶ f.imageOver) :=
      (IsMonHom.monoidHom (eH_hom ≫ q.hom.hom) Z).comp
        (AlgebraicGeometry.Spec.mapMulEquiv (R := K) (S := A) (T := B)).toMonoidHom
    have hι : (Spec.map (CommRingCat.ofHom
        (_root_.CommHopfAlgCat.mkQuotient A I).hom.toAlgHom.toRingHom)).asOver (Spec (CommRingCat.of K)) = ιI := by
      apply Over.OverMorphism.ext; dsimp only [ιI]; rw [TauCeti.CommHopfAlgCat.quotientSpecι_def]
      erw [TauCeti.algSpec_map_left_ofAlgHom]
    have hdom (u : TauCeti.HopfAlgebra.points (R := K) (H := _root_.CommHopfAlgCat.quotient A I) B) :
        AlgebraicGeometry.Spec.mapMulEquiv (TauCeti.CommHopfAlgCat.quotientPointsHom A I B u) =
          AlgebraicGeometry.Spec.mapMulEquiv u ≫ ιI := by
      have hu : WithConv.toConv (u.ofConv.comp (_root_.CommHopfAlgCat.mkQuotient A I).hom) =
          (_root_.CommHopfAlgCat.mkQuotient A I).hom.mapDomain u := by ext x; simp [BialgHom.mapDomain_apply]
      rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, hu, ← hι]
      exact TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain B (_root_.CommHopfAlgCat.mkQuotient A I).hom u
    have heN' : eN_hom ≫ (kernel.ι q).hom.hom = ιI ≫ eH_hom := by
      change (eN.hom ≫ kernel.ι q).hom.hom = (TauCeti.CommHopfAlgCat.quotientSpecι A I ≫ eH.hom).hom.hom; rw [heN]
    have heN_inv' : eN_inv ≫ ιI = (kernel.ι q).hom.hom ≫ eH_inv := by
      change (eN.inv ≫ TauCeti.CommHopfAlgCat.quotientSpecι A I).hom.hom = (kernel.ι q ≫ eH.inv).hom.hom; rw [heN_inv]
    have heH_id : eH_hom ≫ eH_inv = 𝟙 SA := by
      change (eH.hom ≫ eH.inv).hom.hom = 𝟙 SA; rw [Iso.hom_inv_id]; rfl
    have hker_eq : TauCeti.CommHopfAlgCat.quotientPointsSubgroup A I B = φ.ker := by
      ext g; rw [MonoidHom.mem_ker]
      dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [IsMonHom.monoidHom_apply, ← Category.assoc,
        ← TauCeti.GroupScheme.exists_comp_kernel_ι_hom_iff (f := q)]
      change g ∈ Set.range (TauCeti.CommHopfAlgCat.quotientPointsHom A I B) ↔ _
      refine ⟨fun ⟨u, hu⟩ => ⟨AlgebraicGeometry.Spec.mapMulEquiv u ≫ eN_hom, by
        rw [Category.assoc, heN', ← Category.assoc, ← hdom u, hu]⟩, fun ⟨v, hv⟩ => ?_⟩
      let u : TauCeti.HopfAlgebra.points (R := K) (H := _root_.CommHopfAlgCat.quotient A I) B :=
        AlgebraicGeometry.Spec.mapMulEquiv.symm (v ≫ eN_inv)
      refine ⟨u, AlgebraicGeometry.Spec.mapMulEquiv.injective ?_⟩
      rw [hdom u, AlgebraicGeometry.Spec.mapMulEquiv.apply_symm_apply, Category.assoc, heN_inv',
        ← Category.assoc, hv, Category.assoc, heH_id, Category.comp_id]
    exact hker_eq ▸ φ.normal_ker
  let π := TauCeti.CommHopfAlgCat.coinvariantsι hI
  let p := eH.inv ≫ F.map π.op
  have hfs_Fπ : Flat (F.map π.op).hom.hom.left ∧ Surjective (F.map π.op).hom.hom.left :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom π.hom.toAlgHom.toRingHom)).mpr
      (TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι hI)
  have hQ₁ : IsAffine (F.obj (op (TauCeti.CommHopfAlgCat.coinvariants hI))).X.left := by
    dsimp only [F]; rw [TauCeti.hopfSpec_obj_X_left]; exact isAffine_Spec _
  have : QuasiCompact (F.map π.op).hom.hom.left :=
    show QuasiCompact (Spec.map (CommRingCat.ofHom π.hom.toAlgHom.toRingHom)) from inferInstance
  have : QuasiCompact p.hom.hom.left := by rw [Grp.comp_hom_hom, Over.comp_left]; infer_instance
  have : Flat p.hom.hom.left := by rw [Grp.comp_hom_hom, Over.comp_left]; let _ := hfs_Fπ.1; infer_instance
  have : Surjective p.hom.hom.left := by rw [Grp.comp_hom_hom, Over.comp_left]; let _ := hfs_Fπ.2; infer_instance
  have hpb_π : IsPullback (TauCeti.CommHopfAlgCat.quotientSpecι A I ≫ eH.hom)
      (0 : TauCeti.CommHopfAlgCat.quotientSpec A I ⟶ Grp.trivial (Over (Spec (CommRingCat.of K))))
      p (0 : Grp.trivial (Over (Spec (CommRingCat.of K))) ⟶ _) := by
    have hker_π := TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq hI
    refine (TauCeti.CommHopfAlgCat.isPullback_kernelSpec π).of_iso
      (eqToIso (congrArg (TauCeti.CommHopfAlgCat.quotientSpec A) hker_π.symm)).symm
      eH (Iso.refl _) (Iso.refl _) ?_ (by simp) ?_ (by simp)
    · rw [TauCeti.CommHopfAlgCat.kernelSpecι_def,
        ← TauCeti.CommHopfAlgCat.eqToHom_comp_quotientSpecι A hker_π, Category.assoc]; rfl
    · dsimp only [p, F]; simp
  let eK1 := IsPullback.isoIsPullback _ _ hpb_π (TauCeti.GroupScheme.isPullback_kernel p)
  have heK1 := IsPullback.isoIsPullback_hom_fst _ _ hpb_π (TauCeti.GroupScheme.isPullback_kernel p)
  have heK : (eK1.symm ≪≫ eN).hom ≫ kernel.ι q = kernel.ι p := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, heN, ← heK1, Iso.inv_hom_id_assoc]
  exact isAffine_of_iso_cokernels p q (eK1.symm ≪≫ eN) heK hQ₁

end Image

omit [Smooth G.hom] [GeometricallyConnected G.hom] in
/-- The product of two smooth connected affine closed subgroups of `G` (the scheme-theoretic
image of multiplication `L₁ ⊗ L₂ ⟶ G`) is a smooth connected affine closed subgroup of `G`
containing both `L₁` and `L₂`. -/
theorem exists_affine_closed_subgroup_containing
    (L₁ L₂ : Over (Spec (CommRingCat.of K)))
    [GrpObj L₁] [IsAffine L₁.left] [Smooth L₁.hom] [GeometricallyConnected L₁.hom]
    [GrpObj L₂] [IsAffine L₂.left] [Smooth L₂.hom] [GeometricallyConnected L₂.hom]
    (i₁ : L₁ ⟶ G) [IsMonHom i₁] [IsClosedImmersion i₁.left]
    (i₂ : L₂ ⟶ G) [IsMonHom i₂] [IsClosedImmersion i₂.left] :
    ∃ (L₃ : Over (Spec (CommRingCat.of K))) (_ : GrpObj L₃) (_ : IsCommMonObj L₃)
      (_ : IsAffine L₃.left) (_ : Smooth L₃.hom) (_ : GeometricallyConnected L₃.hom)
      (_ : LocallyOfFiniteType L₃.hom) (i₃ : L₃ ⟶ G),
      IsMonHom i₃ ∧ IsClosedImmersion i₃.left ∧
        (∃ h₁ : L₁ ⟶ L₃, IsMonHom h₁ ∧ h₁ ≫ i₃ = i₁) ∧
        (∃ h₂ : L₂ ⟶ L₃, IsMonHom h₂ ∧ h₂ ≫ i₃ = i₂) := by
  let _ := CategoryTheory.Over.braidedCategory (Spec (CommRingCat.of K))
  have : IsAffine (L₁ ⊗ L₂).left := Over.tensorObj_left L₁ L₂ ▸ inferInstance
  have : Smooth (L₁ ⊗ L₂).hom :=
    show Smooth (pullback.fst L₁.hom L₂.hom ≫ L₁.hom) from inferInstance
  have : GeometricallyConnected (L₁ ⊗ L₂).hom :=
    GeometricallyConnected.comp (pullback.fst L₁.hom L₂.hom) L₁.hom
  let m : L₁ ⊗ L₂ ⟶ G := (i₁ ⊗ₘ i₂) ≫ μ[G]
  have : QuasiCompact (m.left ≫ G.hom) := Over.w m ▸ inferInstance
  have : QuasiCompact m.left := QuasiCompact.of_comp m.left G.hom
  let _ : GrpObj m.imageOver := Over.Hom.grpObjImageOver m
  have ⟨_, _, _, _⟩ := imageOver_smooth_geometricallyConnected m
  have : IsMonHom m.toImageOver := Over.Hom.isMonHom_toImageOver m
  have : IsMonHom m.imageιOver := Over.Hom.isMonHom_imageιOver m
  refine ⟨m.imageOver, ‹_›, ‹_›, isAffine_imageOver_of_isAffine m, ‹_›, ‹_›, ‹_›, m.imageιOver,
    inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨(ρ_ L₁).inv ≫ (𝟙 L₁ ⊗ₘ η[L₂]) ≫ m.toImageOver, inferInstance, ?_⟩
    rw [Category.assoc, Category.assoc, Over.Hom.toImageOver_imageιOver]
    slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, Category.id_comp, IsMonHom.one_hom]
    slice_lhs 2 2 =>
      rw [← Category.comp_id i₁, ← Category.id_comp η[G], ← tensorHom_comp_tensorHom, tensorHom_id]
    simp [MonObj.mul_one]
  · refine ⟨(λ_ L₂).inv ≫ (η[L₁] ⊗ₘ 𝟙 L₂) ≫ m.toImageOver, inferInstance, ?_⟩
    rw [Category.assoc, Category.assoc, Over.Hom.toImageOver_imageιOver]
    slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, Category.id_comp, IsMonHom.one_hom]
    slice_lhs 2 2 =>
      rw [← Category.comp_id i₂, ← Category.id_comp η[G], ← tensorHom_comp_tensorHom, id_tensorHom]
    simp [MonObj.one_mul]

omit [Smooth G.hom] [GeometricallyConnected G.hom] in
/-- **Existence and uniqueness of the maximal smooth connected affine closed subgroup.**
There exists a smooth, geometrically connected, affine closed subgroup `L` of `G` through which
every smooth, geometrically connected, affine closed subgroup of `G` factors uniquely. -/
theorem exists_maximal_affine_closedSubgroup :
    ∃ (L : Over (Spec (CommRingCat.of K))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (i : L ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧
        ∀ (H : Over (Spec (CommRingCat.of K))) [GrpObj H] [IsAffine H.left] [Smooth H.hom]
          [GeometricallyConnected H.hom] [LocallyOfFiniteType H.hom]
          (j : H ⟶ G) [IsMonHom j] [IsClosedImmersion j.left],
          ∃! h : H ⟶ L, IsMonHom h ∧ h ≫ i = j := by
  classical
  let P (d : ℕ) : Prop :=
    ∃ (L : Over (Spec (CommRingCat.of K))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (i : L ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ topologicalKrullDim L.left = d
  have hP0 : P 0 := by
    let U : Over (Spec (CommRingCat.of K)) := 𝟙_ (Over (Spec (CommRingCat.of K)))
    have : IsAffine U.left := by rw [Over.tensorUnit_left]; exact isAffine_Spec _
    have : Smooth U.hom := by
      rw [Over.tensorUnit_hom]
      have : IsOpenImmersion (𝟙 (Spec (CommRingCat.of K))) := inferInstance; infer_instance
    have : GeometricallyConnected U.hom := by rw [Over.tensorUnit_hom]; infer_instance
    have : IsClosedImmersion η[G].left := isClosedImmersion_of_comp_eq_id G.hom _ (Over.w η[G])
    exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, η[G], inferInstance, inferInstance, by
        rw [Over.tensorUnit_left]
        exact TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance⟩
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  obtain ⟨D, hD⟩ := topologicalKrullDim_eq_nat G.hom.surjective.nonempty
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType G.hom)
  have hP_bdd : ∀ d, P d → d ≤ D := by
    rintro d ⟨L, _, _, _, _, _, _, i, _, _, hd⟩
    have hle : topologicalKrullDim L.left ≤ topologicalKrullDim G.left :=
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion i.left).symm ▸
        topologicalKrullDim_subspace_le G.left _
    rw [hd, hD] at hle; exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle)
  have hmax : ∀ d, P d → d ≤ Nat.findGreatest P D := fun d hd =>
    le_of_not_gt fun hgt => Nat.findGreatest_is_greatest hgt (hP_bdd d hd) hd
  obtain ⟨L, hGrpL, hCommL, hAffL, hSmL, hGCL, hLFTL, i, hi_hom, hi_ci, hdimL⟩ :=
    Nat.findGreatest_spec (Nat.zero_le D) hP0
  let _ := hGrpL; let _ := hCommL
  refine ⟨L, hGrpL, hCommL, hAffL, hSmL, hGCL, hLFTL, i, hi_hom, hi_ci, ?_⟩
  intro H _ _ _ _ _ j _ _
  obtain ⟨L₃, hGrp₃, hComm₃, hAff₃, hSm₃, hGC₃, hLFT₃, i₃, hi₃_hom, hi₃_ci, ⟨hL, hhL, hhLi⟩,
    ⟨hH, hhH, hhHi⟩⟩ := exists_affine_closed_subgroup_containing L H i j
  let _ := hGrp₃; let _ := hComm₃
  have : IsClosedImmersion (hL.left ≫ i₃.left) := by rw [← Over.comp_left, hhLi]; infer_instance
  have hci_hL : IsClosedImmersion hL.left := IsClosedImmersion.of_comp hL.left i₃.left
  let _ := TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral L₃.hom
  let _ := TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral L.hom
  have : IsIntegral L₃.left := GeometricallyIntegral.isIntegral_of_subsingleton L₃.hom
  have : IsIntegral L.left := GeometricallyIntegral.isIntegral_of_subsingleton L.hom
  obtain ⟨d₃, hd₃⟩ := topologicalKrullDim_eq_nat inferInstance
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType L₃.hom)
  have hrange_eq : Set.range hL.left = Set.univ := by
    by_contra hne
    have hlt : topologicalKrullDim (Set.range hL.left) < topologicalKrullDim L₃.left :=
      hci_hL.isClosedEmbedding.isClosed_range.topologicalKrullDim_lt hne
        (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion hL.left ▸
          TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType L.hom)
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion hL.left, hdimL, hd₃] at hlt
    exact absurd (ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlt))
      (not_lt.mpr (hmax d₃ ⟨L₃, hGrp₃, hComm₃, hAff₃, hSm₃, hGC₃, hLFT₃, i₃, hi₃_hom, hi₃_ci, hd₃⟩))
  have : Surjective hL.left := ⟨fun y => by rw [← Set.mem_range, hrange_eq]; trivial⟩
  have : IsIso hL.left := isIso_of_isClosedImmersion_of_surjective hL.left
  have : IsIso hL := Over.isIso_of_isIso_left hL
  have : IsMonHom (inv hL) := inferInstanceAs (IsMonHom (asIso hL).inv)
  have : Mono i := Over.mono_of_mono_left i
  refine ⟨hH ≫ inv hL, ⟨inferInstance, by rw [← hhLi]; simp [hhHi]⟩,
    fun h' ⟨_, hh'⟩ => (cancel_mono i).mp (by rw [hh', ← hhLi]; simp [hhHi])⟩

end Main

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
