module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.EllDivisible
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.MaximalTorusRM
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientSliceAux
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Coheight and Unipotent Torsion Helpers for `EllDivisibleAdapter`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite WithConv TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
open scoped TensorProduct CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

lemma coheight_zeroPoint_abelianVariety {k : Type} [Field k] (B : AbelianVariety k) :
    (Order.coheight (η[B.toOver].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) =
      (Module.finrank k B.TangentSpace : WithBot ℕ∞) := by
  let cp : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  have : T1Space (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (T1Space (Spec (.of k)))
  have hcl : IsClosed ({η[B.toOver].left cp} : Set B.toOver.left) := by
    have : IsClosedImmersion η[B.toOver].left :=
      η[B.toOver].left.isClosedImmersion_of_comp_eq_id (by rw [← Over.tensorUnit_hom]; exact Over.w η[B.toOver])
    rw [← Set.image_singleton]
    exact this.isClosedEmbedding.isClosedMap _ isClosed_singleton
  have : IsIntegral B.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton B.toOver.hom
  rw [← ringKrullDim_stalk_eq_coheight,
    ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed B.toOver.hom hcl,
    B.finrank_tangentSpace_eq_dim]

lemma coheight_zeroPoint_torus {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T) :
    (Order.coheight (η[T.obj.obj.X].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) =
      (torusDim k T : WithBot ℕ∞) := by
  have : Smooth T.obj.obj.X.hom := smooth_of_torusAffineGroupSchemeProperty k T hT
  have : GeometricallyConnected T.obj.obj.X.hom :=
    geometricallyConnected_of_torusAffineGroupSchemeProperty k T hT
  have : GeometricallyIntegral T.obj.obj.X.hom := Smooth.geometricallyIntegral T.obj.obj.X.hom
  have : IsIntegral T.obj.obj.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton T.obj.obj.X.hom
  have : LocallyOfFiniteType T.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) T.obj).mp T.property
  let cp : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  have : T1Space (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (T1Space (Spec (.of k)))
  have hcl : IsClosed ({η[T.obj.obj.X].left cp} : Set T.obj.obj.X.left) := by
    have : IsClosedImmersion η[T.obj.obj.X].left :=
      η[T.obj.obj.X].left.isClosedImmersion_of_comp_eq_id
        (by rw [← Over.tensorUnit_hom]; exact Over.w η[T.obj.obj.X])
    rw [← Set.image_singleton]
    exact this.isClosedEmbedding.isClosedMap _ isClosed_singleton
  rw [← ringKrullDim_stalk_eq_coheight,
    ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed T.obj.obj.X.hom hcl,
    ← torusDim_eq_topologicalKrullDim T hT]

lemma coheight_zeroPoint_chevalley_add {k : Type} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] [IsSeparated G.hom]
    {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver)
    (hq_flat : Flat q.hom.hom.left)
    {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hT : torusAffineGroupSchemeProperty k T) (_hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) :
    (Order.coheight (η[G].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) =
      (Order.coheight (η[B.toOver].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) +
        (Order.coheight (η[T.obj.obj.X].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) +
        (Order.coheight (η[U.obj.obj.X].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) := by
  let pt : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  let eG := η[G].left pt
  let eB := η[B.toOver].left pt
  have hq_e : q.hom.hom.left eG = eB := by
    change (η[G] ≫ q.hom.hom).left pt = eB; rw [IsMonHom.one_hom]
  have hpb := TauCeti.GroupScheme.isPullback_kernel_hom q
  let eSch : (Over.forget _).obj (Limits.kernel q).toMon.X ≅ (T.obj.obj.X ⊗ U.obj.obj.X).left :=
    (Over.forget _).mapIso ((Mon.forget _).mapIso ((Grp.forget₂Mon _).mapIso e))
  let inc : (T.obj.obj.X ⊗ U.obj.obj.X).left ⟶ G.left :=
    e.inv.hom.hom.left ≫ (Limits.kernel.ι q).hom.hom.left
  have hpb_TU : IsPullback inc (T.obj.obj.X ⊗ U.obj.obj.X).hom q.hom.hom.left η[B.toOver].left := by
    refine (hpb.map (Over.forget _)).of_iso eSch (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
    · dsimp; rw [Category.comp_id]
      change (Limits.kernel.ι q).hom.hom.left =
        (eSch.hom ≫ (e.inv.hom.hom.left)) ≫ (Limits.kernel.ι q).hom.hom.left
      have he : eSch.hom ≫ e.inv.hom.hom.left = 𝟙 _ := by
        change ((Over.forget _).map ((Mon.forget _).map ((Grp.forget₂Mon _).map e.hom))) ≫
          ((Over.forget _).map ((Mon.forget _).map ((Grp.forget₂Mon _).map e.inv))) = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id]
      rw [he, Category.id_comp]
    · dsimp; change (toUnit (Limits.kernel q).toMon.X).left ≫ 𝟙 _ =
        eSch.hom ≫ (T.obj.obj.X ⊗ U.obj.obj.X).hom
      rw [Category.comp_id]
      have h1 : (toUnit (Limits.kernel q).toMon.X).left = (Limits.kernel q).toMon.X.hom := by
        simp
      rw [h1]; exact (Over.w e.hom.hom.hom).symm
  have : IsClosedImmersion η[B.toOver].left :=
    η[B.toOver].left.isClosedImmersion_of_comp_eq_id
      (by simp [Over.tensorUnit_hom] : η[B.toOver].left ≫ B.toOver.hom = 𝟙 _)
  have hinc_cl : IsClosedImmersion inc := MorphismProperty.of_isPullback hpb_TU.flip inferInstance
  have hrange : Set.range inc = q.hom.hom.left ⁻¹' {eB} := by
    rw [Scheme.Pullback.range_fst_of_isPullback hpb_TU]
    congr 1; ext s; simp [eB]
    exact ⟨fun ⟨t, ht⟩ ↦ Subsingleton.elim t pt ▸ ht.symm, fun h ↦ ⟨pt, h.symm⟩⟩
  let g : (T.obj.obj.X ⊗ U.obj.obj.X).left → q.hom.hom.left ⁻¹' {eB} :=
    Set.codRestrict inc _ fun x ↦ hrange ▸ ⟨x, rfl⟩
  have hg_ind : Topology.IsInducing g := hinc_cl.isClosedEmbedding.isInducing.codRestrict _
  have hg_gen : GeneralizingMap g := fun a ⟨y, hy⟩ hb ↦ by
    obtain ⟨a', rfl⟩ := hrange.ge hy; exact ⟨a', hg_ind.specializes_iff.mp hb, rfl⟩
  let eTU := η[T.obj.obj.X ⊗ U.obj.obj.X].left pt
  have hge : g eTU = ⟨eG, hq_e⟩ := Subtype.ext <| by
    change (η[T.obj.obj.X ⊗ U.obj.obj.X] ≫ e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom).left pt = _
    rw [← Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
  have hco : (Order.coheight (⟨eG, hq_e⟩ : q.hom.hom.left ⁻¹' {eB}) : WithBot ℕ∞) =
      (Order.coheight eTU : WithBot ℕ∞) := by
    rw [← hge, ← specializationPreorder_subtype]; exact congrArg _ (hg_ind.coheight_apply_eq_coheight hg_gen eTU)
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have hq_dim : (Order.coheight eG : WithBot ℕ∞) =
      (Order.coheight eB : WithBot ℕ∞) + (Order.coheight eTU : WithBot ℕ∞) := by
    have hco' : (Order.coheight (⟨eG, rfl⟩ : q.hom.hom.left ⁻¹' {q.hom.hom.left eG}) : WithBot ℕ∞) =
        (Order.coheight eTU : WithBot ℕ∞) := by
      clear_value eB; subst hq_e; exact hco
    rw [q.hom.hom.left.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap q.hom.hom.left) eG,
      WithBot.coe_add, hco', hq_e]
  have : Smooth T.obj.obj.X.hom := smooth_of_torusAffineGroupSchemeProperty k T hT
  have : LocallyOfFiniteType T.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) T.obj).mp T.property
  have : LocallyOfFiniteType U.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) U.obj).mp U.property
  have hTU_dim : (Order.coheight eTU : WithBot ℕ∞) =
      (Order.coheight (η[T.obj.obj.X].left pt) : WithBot ℕ∞) +
        (Order.coheight (η[U.obj.obj.X].left pt) : WithBot ℕ∞) := by
    have h1 := ringKrullDim_stalk_tensor_eq_add T.obj.obj.X U.obj.obj.X η[T.obj.obj.X] η[U.obj.obj.X] pt
    have heq_m : lift η[T.obj.obj.X] η[U.obj.obj.X] = η[T.obj.obj.X ⊗ U.obj.obj.X] := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, ← Category.id_comp η[T.obj.obj.X ⊗ U.obj.obj.X],
          toUnit_unique (𝟙 _) (toUnit _), ← Hom.one_def, comp_isMonHom_one,
          Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
      · rw [lift_snd, ← Category.id_comp η[T.obj.obj.X ⊗ U.obj.obj.X],
          toUnit_unique (𝟙 _) (toUnit _), ← Hom.one_def, comp_isMonHom_one,
          Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have heq : (lift η[T.obj.obj.X] η[U.obj.obj.X]).left pt = eTU := by rw [heq_m]
    rw [heq, ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
    rw [h1, add_comm]
  rw [hq_dim, hTU_dim, add_assoc]

lemma unipotent_kbar_pow_ell_eq_one {k : Type} [Field k]
    (U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hU : smoothUnipotentAffineGroupSchemeProperty k U) [IsCommMonObj U.obj.obj.X]
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) (n : ℕ)
    (x : Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ U.obj.obj.X))
    (hx : ℓ ^ n • x = 0) : x = 0 := by
  let K := AlgebraicClosure k
  let φK : K →ₐ[k] Kbar := IsAlgClosed.lift
  let : Algebra K Kbar := φK.toRingHom.toAlgebra
  have : IsScalarTower k K Kbar := .of_algebraMap_eq fun c ↦ (φK.commutes c).symm
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let H := (E.inverse.obj U).unop
  let H₀ := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).inverse.obj U.obj).unop
  let HK := CommHopfAlgCat.of K (K ⊗[k] H₀)
  have : LocallyOfFiniteType U.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) U.obj).mp U.property
  have : Smooth U.obj.obj.X.hom := smooth_of_smoothUnipotentAffineGroupSchemeProperty k U hU
  let eSpec := AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso k U.obj
  have : LocallyOfFiniteType ((hopfSpec (CommRingCat.of k)).obj (op H₀)).X.hom := by
    rw [← Over.w eSpec.hom.hom.hom]; infer_instance
  have : Smooth ((hopfSpec (CommRingCat.of k)).obj (op H₀)).X.hom := by
    rw [← Over.w eSpec.hom.hom.hom]; infer_instance
  have : Algebra.FiniteType k H₀ := (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k H₀).mpr inferInstance
  have : Algebra.Smooth k H₀ := (smoothCommHopfAlgProperty_iff H₀).mp
    ((algebraSmooth_iff_smooth_hopfSpec k H₀).mpr (by rw [smoothAffineGroupSchemeProperty_iff]; infer_instance))
  have : Algebra.Smooth K HK := Algebra.Smooth.baseChange k H₀ K
  have : IsReduced HK := TauCeti.isReduced_of_smooth K HK
  have hgeom : geometricallyUnipotentPointsCommHopfAlgProperty K HK := by
    let e₁ := (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorObjIso k (op H.obj)) ≪≫
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso
        ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso k (op H)).symm ≪≫ E.counitIso.app U)
    let eH : H.obj ≅ H₀ := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).functor.preimageIso
      (e₁ ≪≫ ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).counitIso.app U.obj).symm)).unop.symm
    have hH₀ := (geometricallyUnipotentPointsCommHopfAlgProperty k).prop_of_iso eH
      ((geometricallyUnipotentPointsCommHopfAlgProperty_iff k H.obj).mpr ((smoothUnipotentAffineGroupSchemeProperty_iff k U).mp hU).2)
    rw [geometricallyUnipotentPointsCommHopfAlgProperty_iff]
    intro y
    let ψ : K ≃ₐ[K] AlgebraicClosure K := AlgEquiv.ofBijective (Algebra.ofId K (AlgebraicClosure K))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let : Algebra K K := Algebra.id K
    let y₀ := AlgHom.mapValue ψ.symm.toAlgHom y
    have hy : y = AlgHom.mapValue ψ.toAlgHom y₀ := WithConv.ext (AlgHom.ext fun a ↦ by simp [y₀])
    rw [hy, TauCeti.HopfAlgebra.isUnipotentPoint_mapValue_iff_of_injective y₀ ψ.toAlgHom ψ.injective,
      ← (AlgHom.baseChangePointsMulEquiv (K := K)).apply_symm_apply y₀]
    exact TauCeti.HopfAlgebra.IsUnipotentPoint.baseChangePointsMulEquiv (((geometricallyUnipotentPointsCommHopfAlgProperty_iff k H₀).mp hH₀) _)
  obtain ⟨m, inj, hclosed⟩ :=
    geometricallyUnipotentPointsCommHopfAlgProperty.exists_isClosedImmersion_upperUnitriangularGroupScheme (k := K) (H := HK) hgeom
  let φ : CommHopfAlgCat.of K (UpperUnitriangular.coordinateHopfAlgebra K (Fin m)) ⟶ HK :=
    ((hopfSpec.fullyFaithful (R := CommRingCat.of K)).preimage (inj ≫ eqToHom (UpperUnitriangular.groupScheme_def K (Fin m)))).unop
  have hφ_surj : Function.Surjective φ.hom := by
    rw [← CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff (S := CommRingCat.of K) φ,
      show (hopfSpec (CommRingCat.of K)).map φ.op = inj ≫ eqToHom (UpperUnitriangular.groupScheme_def K (Fin m)) from
        by simpa [φ] using (hopfSpec.fullyFaithful (R := CommRingCat.of K)).map_preimage _]
    simpa [Grp.comp', Mon.comp_hom', Over.comp_left, MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] using hclosed
  let T₀ := (Spec (.of Kbar)).asOver (Spec (.of k))
  let eT : Over.mk (Spec.algebraMap k Kbar) ≅ T₀ :=
    (algSpecObjIsoOverMk (R := CommRingCat.of k) (CommAlgCat.of k Kbar)).symm
  let φpt_inv := (AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor k U.obj).inv.app (CommAlgCat.of k Kbar)
  obtain ⟨g₀, hg₀⟩ := (ConcreteCategory.bijective_of_isIso φpt_inv).2 (eT.inv ≫ Additive.toMul x)
  let g : WithConv (H₀ →ₐ[k] Kbar) := g₀
  have hgpow : g ^ (ℓ ^ n) = 1 := by
    have hpow : (Additive.toMul x) ^ (ℓ ^ n) = 1 :=
      Additive.ofMul.injective (by simpa [nsmul_eq_smul] using hx)
    have h1 : (eT.inv ≫ Additive.toMul x) ^ (ℓ ^ n) = 1 := by
      rw [← MonObj.comp_pow, hpow, MonObj.comp_one]
    have h2 : φpt_inv.hom (g₀ ^ (ℓ ^ n)) = φpt_inv.hom 1 := by
      rw [φpt_inv.hom.map_pow, φpt_inv.hom.map_one, hg₀]
      exact h1
    exact (ConcreteCategory.bijective_of_isIso φpt_inv).1 h2
  let gK : WithConv (HK →ₐ[K] Kbar) := (AlgHom.baseChangePointsMulEquiv (K := K)) g
  let gU : WithConv (UpperUnitriangular.coordinateHopfAlgebra K (Fin m) →ₐ[K] Kbar) :=
    BialgHom.mapDomain (A := Kbar) φ.hom gK
  let A := UpperUnitriangular.pointsMulEquiv K (Fin m) gU
  have hApow : A ^ (ℓ ^ n) = 1 := by
    rw [← map_pow, show gU ^ (ℓ ^ n) = 1 from by
      dsimp only [gU, gK]
      rw [← map_pow, ← map_pow, hgpow, map_one, map_one]]
    exact map_one _
  have hUmat := UpperUnitriangularGroup.isUpperUnitriangular A
  let M : Matrix (Fin m) (Fin m) Kbar := (A : GL (Fin m) Kbar)
  obtain ⟨r, hr⟩ := hUmat.isNilpotent_sub_one
  have hMpow : M ^ (ℓ ^ n) = 1 := by
    have := congrArg (fun u : upperUnitriangularGroup (Fin m) Kbar ↦ ((u : GL (Fin m) Kbar) : Matrix (Fin m) (Fin m) Kbar)) hApow
    simpa [M] using this
  have hℓK : ((ℓ ^ n : ℕ) : Kbar) ≠ 0 := by
    rw [Nat.cast_pow, ne_eq, pow_eq_zero_iff', not_and_or]; left
    exact fun h ↦ hℓ ((algebraMap k Kbar).injective (by simpa using h))
  let Q := ∑ i ∈ Finset.range (ℓ ^ n), ∑ j ∈ Finset.range i, M ^ j
  have hcomm : Commute (M - 1) Q := Commute.sum_right _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((Commute.refl M).sub_left (Commute.one_left M)).pow_right j
  have hsum : ∑ i ∈ Finset.range (ℓ ^ n), M ^ i = ((ℓ ^ n : ℕ) : Matrix (Fin m) (Fin m) Kbar) + (M - 1) * Q := by
    calc ∑ i ∈ Finset.range (ℓ ^ n), M ^ i = ∑ i ∈ Finset.range (ℓ ^ n), (1 + (M - 1) * ∑ j ∈ Finset.range i, M ^ j) :=
          Finset.sum_congr rfl fun i _ ↦ eq_add_of_sub_eq' (mul_geom_sum M i).symm
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, _root_.mul_one, ← Finset.mul_sum]
  have hu : IsUnit (∑ i ∈ Finset.range (ℓ ^ n), M ^ i) := by
    rw [hsum]
    have hnil : IsNilpotent ((M - 1) * Q) := ⟨r, by rw [hcomm.mul_pow, hr, zero_mul]⟩
    have hunit : IsUnit ((ℓ ^ n : ℕ) : Matrix (Fin m) (Fin m) Kbar) := by
      rw [show ((ℓ ^ n : ℕ) : Matrix (Fin m) (Fin m) Kbar) =
        algebraMap Kbar (Matrix (Fin m) (Fin m) Kbar) ((ℓ ^ n : ℕ) : Kbar) from by simp]
      exact (Ne.isUnit hℓK).map (algebraMap Kbar _)
    have hcomm_nat : Commute ((ℓ ^ n : ℕ) : Matrix (Fin m) (Fin m) Kbar) ((M - 1) * Q) := by
      rw [show ((ℓ ^ n : ℕ) : Matrix (Fin m) (Fin m) Kbar) =
        algebraMap Kbar (Matrix (Fin m) (Fin m) Kbar) ((ℓ ^ n : ℕ) : Kbar) from by simp]
      exact Algebra.commute_algebraMap_left _ _
    exact hnil.isUnit_add_left_of_commute hunit hcomm_nat.symm
  have hzero : (M - 1) * ∑ i ∈ Finset.range (ℓ ^ n), M ^ i = 0 := by rw [mul_geom_sum, hMpow, sub_self]
  have hM1 : M = 1 := sub_eq_zero.mp (hu.mul_left_eq_zero.mp hzero)
  have hA1 : A = 1 := UpperUnitriangularGroup.ext fun i j _ ↦ congrFun (congrFun hM1 i) j
  have hgU1 : gU = 1 := (UpperUnitriangular.pointsMulEquiv K (Fin m)).injective (hA1.trans (map_one _).symm)
  have hinj_dom : Function.Injective (BialgHom.mapDomain (A := Kbar) φ.hom) := fun a b hab ↦
    WithConv.ext (AlgHom.ext fun z ↦ by obtain ⟨w, rfl⟩ := hφ_surj z; simpa [BialgHom.mapDomain_apply] using AlgHom.congr_fun (congrArg WithConv.ofConv hab) w)
  have hgK1 : gK = 1 := hinj_dom (hgU1.trans (map_one _).symm)
  have hg1 : g = 1 := (AlgHom.baseChangePointsMulEquiv (K := K)).injective (hgK1.trans (map_one _).symm)
  have hx1 : eT.inv ≫ Additive.toMul x = 1 := by
    have h0 : (ConcreteCategory.hom φpt_inv) g₀ = (ConcreteCategory.hom φpt_inv) 1 :=
      congrArg (ConcreteCategory.hom φpt_inv) (hg1 : g₀ = 1)
    rw [map_one] at h0
    exact hg₀.symm.trans h0
  exact Additive.toMul.injective ((cancel_epi eT.inv).mp (hx1.trans (MonObj.comp_one eT.inv).symm))

end Lib.HilbertModularForms.Geometry.Engine.Compactification
