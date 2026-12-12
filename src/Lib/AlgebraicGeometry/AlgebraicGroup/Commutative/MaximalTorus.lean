module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torus
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Unipotent
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Lib.Shimura.AbelianScheme.Basic
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Maximal Torus of a Commutative Smooth Connected Algebraic Group

Proves rigidity for homomorphisms out of tori:
1. `hom_torus_to_abelianVariety_eq_one`: homomorphisms from a torus to an abelian variety are trivial.
2. `hom_torus_to_unipotent_eq_one`: homomorphisms from a torus to a smooth unipotent group are trivial.
3. Universal property and characteristicity of the torus `T` in a `ChevalleyLite` decomposition.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative

private def hopfSpecCoordinateIso {k : Type} [Field k] (S : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    (hopfSpec (CommRingCat.of k)).obj (.op
      ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj S).unop.obj) ≅ S.obj.obj :=
  ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorCompιIso k).app _).symm ≪≫
    ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι ⋙
      (affineGroupSchemeProperty (CommRingCat.of k)).ι).mapIso
        ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).counitIso.app S)

/-! ### 1. No nontrivial homomorphism from a torus to an abelian variety -/
section TorusToAbelianVariety

private lemma overHom_eq_of_pullback_specMap_eq {k K : Type} [Field k] [Field K] [Algebra k K]
    {X Y : Over (Spec (.of k))} {f g : X ⟶ Y}
    (h : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map f =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map g) : f = g := by
  let p : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hp : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat p := hp.1; have : Surjective p := hp.2; have : Epi (Limits.pullback.fst X.hom p) := Flat.epi_of_flat_of_surjective _
  apply Over.OverMorphism.ext; rw [← cancel_epi (Limits.pullback.fst X.hom p)]
  exact ((Over.isPullback_pullback_map_left p f).w.symm.trans (congrArg (·.left ≫ _) h)).trans
    (Over.isPullback_pullback_map_left p g).w

private lemma multiplicativeGroupScheme_to_abelianVariety_eq_one {K : Type} [Field K]
    (B : AbelianVariety K) (h : DiagonalizableGroup.multiplicativeGroupScheme K ⟶ Grp.mk B.toOver) :
    h.hom.hom = toUnit _ ≫ η[B.toOver] := by
  let e1 := AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := K) K ℤ
  let e2 : MonoidAlgebra K (Multiplicative ℤ) ≃ₐc[K]
      MonoidAlgebra K (DiagonalizableGroup.multiplicativeCharacterGroup : Type) :=
    MonoidAlgebra.domCongrBialgEquiv K K MulEquiv.ulift.symm
  let eAlg := e1.trans e2.toAlgEquiv
  let eScheme : projectiveLine.scalingBase K ≅
      Spec (.of (MonoidAlgebra K (DiagonalizableGroup.multiplicativeCharacterGroup : Type))) :=
    Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op
  have he_over : eScheme.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K _)) = projectiveLine.scalingToBase K := by
    simp only [eScheme, projectiveLine.scalingToBase, Functor.mapIso_hom, Scheme.Spec_map,
      Iso.op_hom, RingEquiv.toCommRingCatIso_hom, Quiver.Hom.unop_op, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact eAlg.symm.toAlgHom.comp_algebraMap
  let eGmOver : Over.mk (projectiveLine.scalingToBase K) ≅
      (Spec (.of (MonoidAlgebra K (DiagonalizableGroup.multiplicativeCharacterGroup : Type)))).asOver (Spec (.of K)) :=
    Over.isoMk eScheme he_over
  let eGm : Over.mk (projectiveLine.scalingToBase K) ≅ (DiagonalizableGroup.multiplicativeGroupScheme K).X :=
    eGmOver ≪≫ (Grp.forget _).mapIso (eqToIso (DiagonalizableGroup.groupScheme_def K _).symm)
  let h0 : Over.mk (projectiveLine.scalingToBase K) ⟶ B.toOver := eGm.hom ≫ h.hom.hom
  let : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : UniversallyClosed (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (UniversallyClosed B.toOver.hom)
  have : LocallyOfFiniteType (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType B.toOver.hom)
  have : IsSeparated (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated B.toOver.hom)
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  have : ∀ y : CodimensionOnePoint (projectiveLine K), IsDiscreteValuationRing ((projectiveLine K).presheaf.stalk (y : projectiveLine K)) :=
    fun _ ↦ CodimensionOnePoint.isDiscreteValuationRing_stalk _
  have hP1Val := Scheme.IsCurveOver.valuationRing_stalk K (projectiveLine K); let j := projectiveLine.torusInclusion K
  have : Nonempty j.opensRange := ⟨⟨j (Classical.arbitrary _), ⟨_, rfl⟩⟩⟩
  have hj_mem : genericPoint (projectiveLine K) ∈ j.opensRange := Scheme.genericPoint_mem j.opensRange
  let ξ : Spec (projectiveLine K).functionField ⟶ projectiveLine.scalingBase K :=
    IsOpenImmersion.lift j ((projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)))
      (by rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint]; exact hj_mem)
  have hξ_comp : ξ ≫ j = (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) := IsOpenImmersion.lift_fac j _ _
  have hφ : (ξ ≫ h0.left) ≫ B.toScheme ↘ Spec (.of K) =
      (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) ≫ (projectiveLine K ↘ Spec (.of K)) := by
    change ξ ≫ h0.left ≫ B.toOver.hom = _; rw [Over.w h0]; dsimp only [Over.mk_hom]
    rw [← projectiveLine.torusInclusion_over K, ← Category.assoc, hξ_comp]
  let hbar : projectiveLine K ⟶ B.toScheme := Scheme.homOfFunctionField hP1Val (ξ ≫ h0.left) hφ
  have hbar_over : hbar ≫ B.toOver.hom = projectiveLine K ↘ Spec (.of K) :=
    (@Scheme.Hom.isOver_iff (projectiveLine K) B.toScheme (Spec (.of K)) _ _ hbar).mp (Scheme.isOver_homOfFunctionField hP1Val _ hφ)
  have : IsIntegral (projectiveLine.scalingBase K) := inferInstanceAs (IsIntegral (Spec (.of (LaurentPolynomial K))))
  have hξ_dom : IsDominant ξ := isDominant_iff_genericPoint_eq.mpr <| j.isOpenEmbedding.injective <| by
    rw [j.genericPoint_eq_of_isDominant, ← Scheme.Hom.comp_apply, hξ_comp, Scheme.Hom.genericPoint_eq_of_isDominant]
  have hj_hbar : j ≫ hbar = h0.left := ext_of_isDominant_of_isSeparated B.toOver.hom
    (by rw [Category.assoc, hbar_over, Over.w h0]; exact projectiveLine.torusInclusion_over K)
    ξ (by rw [← Category.assoc, hξ_comp, Scheme.fromSpecStalk_homOfFunctionField])
  let hbarOver : projectiveLine.toOver K ⟶ B.toOver := Over.homMk hbar hbar_over
  let ptOver : 𝟙_ (Over (Spec (.of K))) ⟶ projectiveLine.toOver K :=
    Over.homMk ((η[(DiagonalizableGroup.multiplicativeGroupScheme K).X] ≫ eGm.inv).left ≫ j) (by
      rw [Category.assoc]; dsimp only [projectiveLine.toOver, Over.mk_hom]
      rw [projectiveLine.torusInclusion_over]
      exact Over.w (η[(DiagonalizableGroup.multiplicativeGroupScheme K).X] ≫ eGm.inv))
  have hpt : ptOver ≫ hbarOver = η[B.toOver] := by
    apply Over.OverMorphism.ext
    have h0unit : (η[(DiagonalizableGroup.multiplicativeGroupScheme K).X] ≫ eGm.inv) ≫ h0 = η[B.toOver] := by
      dsimp only [h0]; simp only [Category.assoc, Iso.inv_hom_id_assoc, IsMonHom.one_hom]
    change ((η[(DiagonalizableGroup.multiplicativeGroupScheme K).X] ≫ eGm.inv).left ≫ j) ≫ hbar = η[B.toOver].left
    rw [Category.assoc, hj_hbar]; exact congrArg Over.Hom.left h0unit
  have h0_one : h0 = 1 := by
    apply Over.OverMorphism.ext
    have hj : h0.left = j ≫ (1 : projectiveLine.toOver K ⟶ B.toOver).left :=
      hj_hbar.symm.trans (congrArg (fun x : projectiveLine.toOver K ⟶ B.toOver ↦ j ≫ x.left)
        (projectiveLine.eq_one_of_comp_eq_one B hbarOver hpt))
    conv_rhs at hj =>
      rw [Hom.one_def, Over.comp_left, Over.toUnit_left, ← Category.assoc]
      dsimp only [projectiveLine.toOver, Over.mk_hom]; rw [projectiveLine.torusInclusion_over]
    exact hj.trans (by simp [Hom.one_def, Over.comp_left, Over.toUnit_left])
  rw [← cancel_epi eGm.hom]; change h0 = eGm.hom ≫ 1; rw [h0_one, MonObj.comp_one, Hom.one_def]

private lemma splitTorus_to_abelianVariety_eq_one {K : Type} [Field K] {σ : Type} [Finite σ]
    (B : AbelianVariety K) (g : SplitTorus.groupScheme K σ ⟶ Grp.mk B.toOver) :
    g.hom.hom = toUnit _ ≫ η[B.toOver] := by
  have := Fintype.ofFinite σ; have := Classical.decEq σ
  let A := MonoidAlgebra K (SplitTorus.characterGroup σ)
  let T : Over (Spec (.of K)) := (Spec (.of A)).asOver (Spec (.of K))
  let e : (SplitTorus.groupScheme K σ).X ≅ T :=
    (Grp.forget _).mapIso (eqToIso (DiagonalizableGroup.groupScheme_def K _))
  let c := SplitTorus.schemePointsMulEquiv (R := K) (A := A) e.inv
  let ψ (i : σ) : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ := (Finsupp.applyAddHom i).toMultiplicative
  let q (i : σ) := (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := K) (A := A)).symm (c i)
  have hp_prod : e.inv = ∏ i : σ, (q i ≫ (SplitTorus.cocharacterGroupSchemeMap (R := K) (ψ i)).hom.hom) := by
    apply (SplitTorus.schemePointsMulEquiv (R := K) (A := A)).injective; rw [map_prod]; funext j; rw [Finset.prod_apply]
    have hcoord (i : σ) : SplitTorus.schemePointsMulEquiv (R := K) (A := A)
        (q i ≫ (SplitTorus.cocharacterGroupSchemeMap (R := K) (ψ i)).hom.hom) j = if j = i then c i else 1 := by
      rw [SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap, SplitTorus.cocharEquiv_applyAddHom, Pi.single_apply]
      simp only [q, MulEquiv.apply_symm_apply]; split_ifs <;> simp
    simp_rw [hcoord]; simp [c]
  have hcomp : e.inv ≫ g.hom.hom = 1 := by
    have := congrArg (IsMonHom.monoidHom g.hom.hom T) hp_prod
    rw [map_prod] at this; simp only [IsMonHom.monoidHom_apply] at this; rw [this]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := multiplicativeGroupScheme_to_abelianVariety_eq_one B (SplitTorus.cocharacterGroupSchemeMap (R := K) (ψ i) ≫ g)
    rw [Category.assoc]; change q i ≫ (SplitTorus.cocharacterGroupSchemeMap (R := K) (ψ i) ≫ g).hom.hom = 1
    rw [hi, ← Hom.one_def, MonObj.comp_one]
  rw [← cancel_epi e.inv]; change e.inv ≫ g.hom.hom = e.inv ≫ 1; rw [hcomp, MonObj.comp_one]

/-- Every group-scheme homomorphism from a torus over `k` to an abelian variety over `k` is trivial. -/
theorem hom_torus_to_abelianVariety_eq_one {k : Type} [Field k]
    {S : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hS : torusAffineGroupSchemeProperty k S) (B : AbelianVariety k)
    (f : S.obj.obj ⟶ Grp.mk B.toOver) : f.hom.hom = toUnit S.obj.obj.X ≫ η[B.toOver] := by
  let K := AlgebraicClosure k; let p : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  apply overHom_eq_of_pullback_specMap_eq (K := K)
  let HS := ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj S).unop
  obtain ⟨n, ⟨i⟩⟩ := (torusCommHopfAlgProperty_iff k HS).mp ((torusAffineGroupSchemeProperty_iff k S).mp hS)
  let i' := (forget₂ (FiniteTypeCommHopfAlgCat.{0, 0} K) (CommHopfAlgCat.{0} K)).mapIso i
  let isoSplit : SplitTorus.groupScheme K (ULift.{0} (Fin n)) ≅ (Over.pullback p).mapGrp.obj S.obj.obj :=
    eqToIso (DiagonalizableGroup.groupScheme_def K _) ≪≫ (hopfSpec (.of K)).mapIso i'.symm.op ≪≫
      (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso HS.obj).symm ≪≫
      (Over.pullback p).mapGrp.mapIso (hopfSpecCoordinateIso S)
  let isoB : (Over.pullback p).mapGrp.obj (Grp.mk B.toOver) ≅ Grp.mk (B.baseChange K).toOver :=
    (Grp.mkIso ⟨eqToHom (AbelianVariety.baseChange_toOver B K), eqToHom (AbelianVariety.baseChange_toOver B K).symm,
        (eqToIso (AbelianVariety.baseChange_toOver B K)).hom_inv_id,
        (eqToIso (AbelianVariety.baseChange_toOver B K)).inv_hom_id⟩
      (AbelianVariety.baseChange_one B K) (AbelianVariety.baseChange_mul B K)).symm
  let g : SplitTorus.groupScheme K (ULift.{0} (Fin n)) ⟶ Grp.mk (B.baseChange K).toOver :=
    isoSplit.hom ≫ (Over.pullback p).mapGrp.map f ≫ isoB.hom
  have hf_zero : (Over.pullback p).mapGrp.map f = 0 := by
    rw [← cancel_epi isoSplit.hom, ← cancel_mono isoB.hom]
    have hg : g = 0 := by
      apply Grp.hom_ext; apply Over.OverMorphism.ext; rw [Grp.zero_hom]
      exact congrArg Over.Hom.left (splitTorus_to_abelianVariety_eq_one (B.baseChange K) g)
    simpa [g] using hg
  have hf_hom := congrArg
    (fun k : (Over.pullback p).mapGrp.obj S.obj.obj ⟶ (Over.pullback p).mapGrp.obj (Grp.mk B.toOver) ↦ k.hom.hom) hf_zero
  rw [Functor.mapGrp_map_hom_hom, Grp.zero_hom, Mon.zero_hom] at hf_hom
  change (Over.pullback p).map f.hom.hom =
    toUnit ((Over.pullback p).obj S.obj.obj.X) ≫ Functor.LaxMonoidal.ε (Over.pullback p) ≫ (Over.pullback p).map η[B.toOver] at hf_hom
  have hε : toUnit ((Over.pullback p).obj S.obj.obj.X) ≫ Functor.LaxMonoidal.ε (Over.pullback p) =
      (Over.pullback p).map (toUnit S.obj.obj.X) := by
    rw [← cancel_mono (Functor.Monoidal.εIso (Over.pullback p)).inv]; exact toUnit_unique _ _
  rw [← Category.assoc, hε, ← Functor.map_comp] at hf_hom; exact hf_hom

end TorusToAbelianVariety

/-! ### 2. No nontrivial homomorphism from a torus to a smooth unipotent group -/

section TorusToUnipotent

private lemma torus_isSemisimplePoint {k : Type} [Field k]
    (H : FiniteTypeCommHopfAlgCat.{0, 0} k) (hH : torusCommHopfAlgProperty k H)
    (g : WithConv (H →ₐ[k] AlgebraicClosure k)) : HopfAlgebra.IsSemisimplePoint g := by
  let K := AlgebraicClosure k; obtain ⟨n, ⟨i⟩⟩ := (torusCommHopfAlgProperty_iff k H).mp hH
  rw [← HopfAlgebra.isSemisimplePoint_baseChangePointsMulEquiv_iff]
  let e : MonoidAlgebra K (SplitTorus.characterGroup (ULift.{0} (Fin n))) ≃ₐc[K] (CommHopfAlgCat.baseChange (K := K) H.obj : Type) :=
    CommHopfAlgCat.ofIso ((forget₂ (FiniteTypeCommHopfAlgCat.{0, 0} K) (CommHopfAlgCat.{0} K)).mapIso i)
  rw [← HopfAlgebra.isSemisimplePoint_mapDomain_iff e]; exact DiagonalizableGroup.isSemisimplePoint _

/-- Every group-scheme homomorphism from a torus over `k` to a smooth unipotent affine group scheme over `k` is trivial. -/
theorem hom_torus_to_unipotent_eq_one {k : Type} [Field k]
    {S U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hS : torusAffineGroupSchemeProperty k S) (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (f : S.obj.obj ⟶ U.obj.obj) : f.hom.hom = toUnit S.obj.obj.X ≫ η[U.obj.obj.X] := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let HS := (E.inverse.obj S).unop; let HU := (E.inverse.obj U).unop
  have hHS : torusCommHopfAlgProperty k HS := (torusAffineGroupSchemeProperty_iff k S).mp hS
  have hHU_unip := ((smoothUnipotentAffineGroupSchemeProperty_iff k U).mp hU).2
  have : _root_.IsReduced HS := hHS.geometricallyReduced.isReduced
  let eS := hopfSpecCoordinateIso S; let eU := hopfSpecCoordinateIso U
  let f' : (hopfSpec (.of k)).obj (.op HS.obj) ⟶ (hopfSpec (.of k)).obj (.op HU.obj) := eS.hom ≫ f ≫ eU.inv
  let φ : HU.obj ⟶ HS.obj := ((hopfSpec.fullyFaithful (R := CommRingCat.of k)).preimage f').unop
  have hφ : φ = CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k HS.obj).comp (Bialgebra.counitBialgHom k HU.obj)) := by
    apply CommHopfAlgCat.hom_ext; apply BialgHom.ext; intro x
    apply eq_of_forall_algHom_apply_eq (k := k) (K := AlgebraicClosure k); intro g
    have h1 := ((torus_isSemisimplePoint HS hHS (toConv g)).mapDomain φ.hom).eq_one_of_isUnipotent
      (hHU_unip (BialgHom.mapDomain φ.hom (toConv g)))
    simpa [BialgHom.mapDomain_apply, AlgHom.convOne_apply, Bialgebra.unitBialgHom] using
      congrArg (fun p : WithConv (HU.obj →ₐ[k] AlgebraicClosure k) ↦ p.ofConv x) h1
  have hf'_one : f' = 0 := by
    rw [← (hopfSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage f']
    change (hopfSpec (.of k)).map φ.op = 0; rw [hφ]; apply Grp.hom_ext; apply Over.OverMorphism.ext; rw [Grp.zero_hom]
    have h1 : (toUnit ((Spec (.of HS.obj)).asOver (Spec (.of k)))).left = Spec.map (CommRingCat.ofHom (algebraMap k HS.obj)) := rfl
    have h2 : η[(Spec (.of HU.obj)).asOver (Spec (.of k))].left =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k HU.obj).toRingHom) :=
      AlgebraicGeometry.one_spec_asOver_spec_left (R := CommRingCat.of k) (A := CommRingCat.of HU.obj)
    change Spec.map (CommRingCat.ofHom ((Bialgebra.unitBialgHom k HS.obj).comp (Bialgebra.counitBialgHom k HU.obj)).toAlgHom.toRingHom) =
      (toUnit ((Spec (.of HS.obj)).asOver (Spec (.of k))) ≫ η[(Spec (.of HU.obj)).asOver (Spec (.of k))]).left
    rw [Over.comp_left, h1, h2]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap k HS.obj)) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k HU.obj).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  rw [← cancel_epi eS.hom.hom.hom, ← cancel_mono eU.inv.hom.hom]
  have hf' : eS.hom.hom.hom ≫ f.hom.hom ≫ eU.inv.hom.hom = toUnit _ ≫ η[_] := congrArg
    (fun q : (hopfSpec (.of k)).obj (.op HS.obj) ⟶ (hopfSpec (.of k)).obj (.op HU.obj) ↦ q.hom.hom) hf'_one
  rw [Category.assoc, hf']; simp only [Category.assoc, IsMonHom.one_hom]
  rw [← Category.assoc, toUnit_unique (eS.hom.hom.hom ≫ toUnit _) (toUnit _)]

end TorusToUnipotent

/-! ### 3. Universal property and characteristicity of the Chevalley torus -/

section ChevalleyTorus

variable {k : Type} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver)
  {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
  (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))

/-- The canonical inclusion of the torus factor `T` into `G` from a `ChevalleyLite` decomposition. -/
def chevalleyTorusInclusion : T.obj.obj ⟶ Grp.mk G :=
  Grp.ofHom (lift (𝟙 T.obj.obj.X) (toUnit T.obj.obj.X ≫ η[U.obj.obj.X])) ≫ e.inv ≫ Limits.kernel.ι q

/-- The Chevalley torus inclusion is a closed immersion on underlying schemes. -/
lemma isClosedImmersion_chevalleyTorusInclusion : IsClosedImmersion (chevalleyTorusInclusion q e).hom.hom.left := by
  have : IsClosedImmersion η[B.toOver].left := isClosedImmersion_of_comp_eq_id B.toOver.hom _ (Over.w η[B.toOver])
  have : IsClosedImmersion (Limits.kernel.ι q).hom.hom.left :=
    MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left q).flip inferInstance
  have : IsSeparated (T.obj.obj.X ⊗ U.obj.obj.X).hom := TauCeti.AlgebraicGeometry.isSeparated_of_grpObj _
  have : IsSeparated (fst T.obj.obj.X U.obj.obj.X).left := by
    have : IsSeparated ((fst T.obj.obj.X U.obj.obj.X).left ≫ T.obj.obj.X.hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp _ T.obj.obj.X.hom
  have : IsClosedImmersion (lift (𝟙 T.obj.obj.X) (toUnit T.obj.obj.X ≫ η[U.obj.obj.X])).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id (f := (fst T.obj.obj.X U.obj.obj.X).left) _
      (by rw [← Over.comp_left, lift_fst, Over.id_left])
  simp only [chevalleyTorusInclusion, Grp.comp_hom_hom, Grp.ofHom_hom_hom, Over.comp_left]; infer_instance

/-- The Chevalley torus inclusion is a monomorphism of group schemes over `Spec k`. -/
instance mono_chevalleyTorusInclusion : Mono (chevalleyTorusInclusion q e) := by
  have : IsSplitMono (Grp.ofHom (lift (𝟙 T.obj.obj.X) (toUnit T.obj.obj.X ≫ η[U.obj.obj.X]))) :=
    ⟨⟨⟨Grp.ofHom (fst T.obj.obj.X U.obj.obj.X), by apply Grp.hom_ext; simp⟩⟩⟩
  dsimp [chevalleyTorusInclusion]; infer_instance

/-- **Universal property of the Chevalley torus**: every homomorphism from a torus `S` to `G`
factors uniquely through `chevalleyTorusInclusion q e`. -/
theorem ChevalleyLite.existsUnique_factor_through_torus (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    {S : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)} (hS : torusAffineGroupSchemeProperty k S)
    (f : S.obj.obj ⟶ Grp.mk G) : ∃! f' : S.obj.obj ⟶ T.obj.obj, f' ≫ chevalleyTorusInclusion q e = f := by
  have hfq : f ≫ q = 0 := by apply Grp.hom_ext; rw [Grp.zero_hom]; exact hom_torus_to_abelianVariety_eq_one hS B (f ≫ q)
  let f2 := Limits.kernel.lift q f hfq ≫ e.hom
  have hfU : (f2 ≫ Grp.ofHom (snd T.obj.obj.X U.obj.obj.X)).hom.hom = toUnit S.obj.obj.X ≫ η[U.obj.obj.X] :=
    hom_torus_to_unipotent_eq_one hS hU _
  let f' := f2 ≫ Grp.ofHom (fst T.obj.obj.X U.obj.obj.X)
  have hfac : f' ≫ chevalleyTorusInclusion q e = f := by
    have h1 : f' ≫ Grp.ofHom (lift (𝟙 T.obj.obj.X) (toUnit T.obj.obj.X ≫ η[U.obj.obj.X])) = f2 := by
      apply Grp.hom_ext; simp only [f', Grp.comp_hom_hom, Grp.ofHom_hom_hom, Category.assoc]
      apply hom_ext <;> [simp; simpa using hfU.symm]
    rw [chevalleyTorusInclusion, ← Category.assoc, h1]; simp [f2, Category.assoc]
  exact ⟨f', hfac, fun g hg ↦ (cancel_mono (chevalleyTorusInclusion q e)).1 (hg.trans hfac.symm)⟩

/-- **Characteristicity of the Chevalley torus**: every endomorphism of `G` restricts uniquely to an endomorphism of `T`. -/
theorem ChevalleyLite.end_stabilizes_torus (hT : torusAffineGroupSchemeProperty k T)
    (hU : smoothUnipotentAffineGroupSchemeProperty k U) (φ : Grp.mk G ⟶ Grp.mk G) :
    ∃! φ_T : T.obj.obj ⟶ T.obj.obj, φ_T ≫ chevalleyTorusInclusion q e = chevalleyTorusInclusion q e ≫ φ :=
  ChevalleyLite.existsUnique_factor_through_torus q e hU hT (chevalleyTorusInclusion q e ≫ φ)

/-- A torus affine group scheme over a field is a commutative group object. -/
lemma isCommMonObj_of_torus (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T) : IsCommMonObj T.obj.obj.X := by
  let HT := ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj T).unop
  have : Coalgebra.IsCocomm k HT.obj := ((torusAffineGroupSchemeProperty_iff k T).mp hT).isCocomm k HT
  let eT := hopfSpecCoordinateIso T
  have hid : eT.inv.hom.hom ≫ eT.hom.hom.hom = 𝟙 _ := congrArg (fun q : T.obj.obj ⟶ T.obj.obj ↦ q.hom.hom) eT.inv_hom_id
  refine (isCommMonObj_iff_isMulCommutative _).2 fun Z ↦ ⟨⟨fun a b ↦ ?_⟩⟩
  simpa [map_mul, IsMonHom.monoidHom_apply, Category.assoc, hid] using
    congrArg (IsMonHom.monoidHom eT.hom.hom.hom Z) (mul_comm (a ≫ eT.inv.hom.hom) (b ≫ eT.inv.hom.hom))

/-- Restriction of endomorphisms of a commutative group `G` to its Chevalley torus `T`, as a ring
homomorphism `End (CommGrp.mk G) →+* End (CommGrp.mk T.obj.obj.X)`. -/
def chevalleyTorusEndRingHom [IsCommMonObj G]
    (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U) :
    letI : IsCommMonObj T.obj.obj.X := isCommMonObj_of_torus T hT
    End (CommGrp.mk G) →+* End (CommGrp.mk T.obj.obj.X) :=
  letI : IsCommMonObj T.obj.obj.X := isCommMonObj_of_torus T hT
  let incl := chevalleyTorusInclusion q e
  let r (φ : End (CommGrp.mk G)) := (ChevalleyLite.end_stabilizes_torus q e hT hU φ.asHom.hom).choose
  let hr (φ : End (CommGrp.mk G)) : r φ ≫ incl = incl ≫ φ.asHom.hom :=
    (ChevalleyLite.end_stabilizes_torus q e hT hU φ.asHom.hom).choose_spec.1
  let uniq (φ : End (CommGrp.mk G)) {ψ : T.obj.obj ⟶ T.obj.obj} (h : ψ ≫ incl = incl ≫ φ.asHom.hom) : r φ = ψ :=
    (cancel_mono incl).1 ((hr φ).trans h.symm)
  let mk (f : T.obj.obj ⟶ T.obj.obj) : End (CommGrp.mk T.obj.obj.X) :=
    End.of (CommGrp.homMk (A := CommGrp.mk T.obj.obj.X) (B := CommGrp.mk T.obj.obj.X) f.hom.hom)
  { toFun := fun φ ↦ mk (r φ)
    map_one' := by
      apply End.ext; apply CommGrp.hom_ext; simp only [mk, End.one_asHom, CommGrp.homMk_hom_hom_hom]
      exact congrArg (fun k : T.obj.obj ⟶ T.obj.obj ↦ k.hom.hom) <| uniq 1 (by simp [End.one_asHom])
    map_mul' := fun φ ψ ↦ by
      apply End.ext; apply CommGrp.hom_ext; simp only [mk, End.mul_asHom, CommGrp.comp_hom, Grp.comp_hom_hom, CommGrp.homMk_hom_hom_hom]
      exact congrArg (fun k : T.obj.obj ⟶ T.obj.obj ↦ k.hom.hom) <| uniq (φ * ψ) (ψ := r ψ ≫ r φ) <| by
        rw [Category.assoc, hr φ, ← Category.assoc, hr ψ, Category.assoc]; apply Grp.hom_ext; simp [End.mul_asHom]
    map_zero' := by
      apply End.ext; apply CommGrp.hom_ext; simp only [mk, CommGrp.homMk_hom_hom_hom]
      exact congrArg (fun k : T.obj.obj ⟶ T.obj.obj ↦ k.hom.hom) <| uniq 0 (ψ := 0) <| by
        apply Grp.hom_ext; simp only [Grp.comp_hom_hom, Grp.zero_hom, Mon.zero_hom, End.zero_asHom,
          CommGrp.zero_hom_hom_hom, Hom.one_def, Category.assoc, IsMonHom.one_hom]
        rw [← Category.assoc, toUnit_unique (incl.hom.hom ≫ toUnit _) (toUnit _)]
    map_add' := fun φ ψ ↦ by
      apply End.ext; apply CommGrp.hom_ext; simp only [mk, End.add_asHom, CommGrp.add_hom_hom_hom, CommGrp.homMk_hom_hom_hom]
      have hadd : ((mk (r φ) + mk (r ψ)).asHom.hom : T.obj.obj ⟶ T.obj.obj).hom.hom = (r φ).hom.hom * (r ψ).hom.hom := by
        simp [mk, End.add_asHom, CommGrp.add_hom_hom_hom, CommGrp.homMk_hom_hom_hom]
      rw [← hadd]; exact congrArg (fun k : T.obj.obj ⟶ T.obj.obj ↦ k.hom.hom) <| uniq (φ + ψ) (ψ := (mk (r φ) + mk (r ψ)).asHom.hom) <| by
        apply Grp.hom_ext; have hφ' := congrArg (fun k : T.obj.obj ⟶ Grp.mk G ↦ k.hom.hom) (hr φ)
        have hψ' := congrArg (fun k : T.obj.obj ⟶ Grp.mk G ↦ k.hom.hom) (hr ψ); simp only [Grp.comp_hom_hom] at hφ' hψ' ⊢
        rw [hadd, MonObj.mul_comp, hφ', hψ', ← MonObj.comp_mul, ← CommGrp.add_hom_hom_hom φ.asHom ψ.asHom, ← End.add_asHom] }

/-- The endomorphism induced on `T` by `chevalleyTorusEndRingHom` intertwines `ι_T`. -/
lemma chevalleyTorusEndRingHom_spec [IsCommMonObj G]
    (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U) (φ : End (CommGrp.mk G)) :
    letI : IsCommMonObj T.obj.obj.X := isCommMonObj_of_torus T hT
    (chevalleyTorusEndRingHom q e hT hU φ).asHom.hom ≫ chevalleyTorusInclusion q e = chevalleyTorusInclusion q e ≫ φ.asHom.hom := by
  let : IsCommMonObj T.obj.obj.X := isCommMonObj_of_torus T hT
  have h : (chevalleyTorusEndRingHom q e hT hU φ).asHom.hom = (ChevalleyLite.end_stabilizes_torus q e hT hU φ.asHom.hom).choose := by
    apply Grp.hom_ext; exact CommGrp.homMk_hom_hom_hom (A := CommGrp.mk T.obj.obj.X) (B := CommGrp.mk T.obj.obj.X)
      (ChevalleyLite.end_stabilizes_torus q e hT hU φ.asHom.hom).choose.hom.hom
  rw [h]; exact (ChevalleyLite.end_stabilizes_torus q e hT hU φ.asHom.hom).choose_spec.1

end ChevalleyTorus

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
