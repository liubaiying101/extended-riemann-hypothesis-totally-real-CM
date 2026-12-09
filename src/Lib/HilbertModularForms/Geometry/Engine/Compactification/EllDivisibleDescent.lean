module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.MaximalTorusRM
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Lib.Shimura.AbelianScheme.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Properness of Chevalley Kernel for `t = 0, u = 0` and Algebraic Closure Point Descent

Proves the auxiliary descent lemmas used by `EllDivisibleAdapter.lean`:
1. `isIso_hom_of_isAffine_isIntegral_krullDim_zero`
2. `isProper_of_t_zero_u_zero`
3. `algClosureLiftOver` and `finite_scheme_points_algClosure`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj TauCeti TauCeti.AlgebraicGeometry
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

private lemma isIso_hom_of_isAffine_isIntegral_krullDim_zero {k : Type} [Field k]
    (X : Over (Spec (.of k))) [IsAffine X.left] [IsIntegral X.left]
    (hdim : topologicalKrullDim X.left = (0 : WithBot ℕ∞))
    (sec : 𝟙_ (Over (Spec (.of k))) ⟶ X) : IsIso X.hom := by
  have hsec : sec.left ≫ X.hom = 𝟙 (Spec (.of k)) := by
    rw [← Over.tensorUnit_hom]; exact Over.w sec
  have : IsClosedImmersion sec.left := sec.left.isClosedImmersion_of_comp_eq_id hsec
  have hsurj : Surjective sec.left := by
    refine ⟨fun y ↦ ?_⟩; by_contra hy
    have hnd : ¬ DenseRange sec.left := fun hd ↦ hy <| by
      have hcl : Set.range sec.left = Set.univ := by
        rw [← sec.left.isClosedEmbedding.isClosed_range.closure_eq, hd.closure_eq]
      rw [← Set.mem_range, hcl]; trivial
    have : IrreducibleSpace (𝟙_ (Over (Spec (.of k)))).left :=
      inferInstanceAs (IrreducibleSpace (Spec (.of k)))
    have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
      inferInstanceAs (Subsingleton (Spec (.of k)))
    have h0 : topologicalKrullDim (𝟙_ (Over (Spec (.of k)))).left = 0 :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance
    have hlt := sec.left.isClosedEmbedding.isInducing.topologicalKrullDim_lt hnd
      (by rw [h0]; exact fun h ↦ absurd (WithBot.coe_inj.mp h) (ENat.natCast_ne_top 0))
    rw [hdim] at hlt
    exact (lt_of_lt_of_le hlt (by simp)).false
  have : IsIso sec.left := isIso_of_isClosedImmersion_of_surjective sec.left
  exact ⟨⟨sec.left, by rw [← cancel_epi sec.left, ← Category.assoc, hsec]; simp, hsec⟩⟩

private lemma rank_relativeDifferentials_pullback_eq' {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {X X' : Scheme.{0}} [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))]
    {g : X' ⟶ X} (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.algebraMap R S))
    [Smooth (X ↘ Spec (.of R))] [Smooth (X' ↘ Spec (.of S))] (x' : X') :
    (FiniteLocallyFreeSheaf.relativeDifferentials S X').rank x' =
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank (g x') := by
  have H' : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := H
  have hIso : ((FiniteLocallyFreeSheaf.pullback g).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R X)).obj ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials S X').obj :=
    eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
      (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))) ≪≫
      relativeDifferentialsBaseChangeIso H' ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S X').symm
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply g (FiniteLocallyFreeSheaf.relativeDifferentials R X) x',
    FiniteLocallyFreeSheaf.rank_eq_of_iso hIso]

private lemma rank_relativeDifferentials_eq_of_overIso' {R : Type} [CommRing R]
    {X Y : Over (Spec (.of R))} (e : X ≅ Y) [X.left.Over (Spec (.of R))]
    [Y.left.Over (Spec (.of R))] (hX : X.left ↘ Spec (.of R) = X.hom)
    (hY : Y.left ↘ Spec (.of R) = Y.hom) [Smooth (X.left ↘ Spec (.of R))]
    [Smooth (Y.left ↘ Spec (.of R))] (x : X.left) :
    (FiniteLocallyFreeSheaf.relativeDifferentials R X.left).rank x =
      (FiniteLocallyFreeSheaf.relativeDifferentials R Y.left).rank (e.hom.left x) := by
  have hPb : IsPullback e.hom.left (X.left ↘ Spec (.of R)) (Y.left ↘ Spec (.of R))
      (Spec.algebraMap R R) := by
    have h1 : Spec.algebraMap R R = 𝟙 (Spec (.of R)) := by simp [Spec.algebraMap]
    rw [h1]
    exact IsPullback.of_iso (IsPullback.of_id_fst (f := Y.left ↘ Spec (.of R)))
      ((Over.forget _).mapIso e).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp [hX, hY, Over.w e.inv]) (by simp) (by simp)
  exact rank_relativeDifferentials_pullback_eq' hPb x

private lemma coheight_eq_rank_of_smooth_isClosed {k : Type} [Field k]
    (X : Scheme.{0}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (x : X) (hx : IsClosed ({x} : Set X)) :
    Order.coheight x = (FiniteLocallyFreeSheaf.relativeDifferentials k X).rank x := by
  let n := (FiniteLocallyFreeSheaf.relativeDifferentials k X).rank x
  let V := smoothLocusOfDim k X n
  have hxV : x ∈ V := (mem_smoothLocusOfDim_iff_of_smooth (R := k) (X := X)).mpr rfl
  let xW : V.toScheme := ⟨x, hxV⟩
  have hclW : IsClosed ({xW} : Set V.toScheme) := by
    have hpre : ({xW} : Set V.toScheme) = V.ι ⁻¹' {x} :=
      Set.ext fun z ↦ ⟨fun hz ↦ by simp only [Set.mem_singleton_iff] at hz; subst hz; rfl,
        fun hz ↦ Subtype.ext hz⟩
    rw [hpre]; exact hx.preimage V.ι.continuous
  have hcoW : Order.coheight xW = n :=
    coheight_eq_of_isClosed_of_smoothOfRelativeDimension (V.toScheme ↘ Spec (.of k)) hclW
  have hind : Topology.IsInducing V.ι := V.ι.isOpenEmbedding.isInducing
  have hgen : GeneralizingMap V.ι := V.ι.isOpenEmbedding.generalizingMap
  have heq := (hind.coheight_apply_eq_coheight hgen xW).trans hcoW
  simpa [xW] using heq

private lemma module_finite_of_finiteType_of_stalk_zero (K : Type) [Field K]
    (Y : Scheme.{0}) [IsAffine Y] [Y.Over (Spec (.of K))]
    (f : Y ⟶ Spec (.of K)) (_hY : Y ↘ Spec (.of K) = f)
    [LocallyOfFiniteType f]
    (hco_all : ∀ y : Y, IsClosed ({y} : Set Y) → Order.coheight y = 0)
    [Algebra K Γ(Y, ⊤)]
    (hfin_alg : Algebra.FiniteType K Γ(Y, ⊤)) :
    Module.Finite K Γ(Y, ⊤) := by
  have : IsNoetherianRing Γ(Y, ⊤) := Algebra.FiniteType.isNoetherianRing K Γ(Y, ⊤)
  have : Ring.KrullDimLE 0 Γ(Y, ⊤) := by
    rw [Ring.krullDimLE_zero_iff]
    intro p hp
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    let q : Spec Γ(Y, ⊤) := ⟨m, hm.isPrime⟩
    let y : Y := Y.isoSpec.inv q
    have hy_cl : IsClosed ({y} : Set Y) := by
      have hq_cl : IsClosed ({q} : Set (Spec Γ(Y, ⊤))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hm
      rw [show ({y} : Set Y) = Y.isoSpec.inv '' {q} from Set.image_singleton.symm]
      exact Y.isoSpec.inv.homeomorph.isClosedEmbedding.isClosedMap _ hq_cl
    have hst_dim : ringKrullDim (Y.presheaf.stalk y) = 0 := by
      rw [ringKrullDim_stalk_eq_coheight y, hco_all y hy_cl]; rfl
    have : IsOpenImmersion Y.isoSpec.inv := inferInstance
    have : IsIso (Y.isoSpec.inv.stalkMap q) := inferInstance
    let eSt := (StructureSheaf.stalkIso (Γ(Y, ⊤)) q).toRingEquiv.trans
      (asIso (Y.isoSpec.inv.stalkMap q)).symm.commRingCatIsoToRingEquiv
    have hloc_dim : ringKrullDim (Localization.AtPrime m) = 0 := by
      rw [ringKrullDim_eq_of_ringEquiv eSt]; exact hst_dim
    have : Ring.KrullDimLE 0 (Localization.AtPrime m) := Ring.krullDimLE_iff.mpr (le_of_eq hloc_dim)
    let iso := IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime m) m
    have hsub : Subsingleton { r : Ideal (Localization.AtPrime m) // r.IsPrime } := by
      refine ⟨fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ Subtype.ext ?_⟩
      have hm₁ : r₁.IsMaximal := Ring.krullDimLE_zero_iff.mp ‹_› r₁ hr₁
      have hm₂ : r₂.IsMaximal := Ring.krullDimLE_zero_iff.mp ‹_› r₂ hr₂
      dsimp only; rw [IsLocalRing.eq_maximalIdeal hm₁, IsLocalRing.eq_maximalIdeal hm₂]
    have heq := congrArg (fun u : { r : Ideal Γ(Y, ⊤) // r.IsPrime ∧ r ≤ m } ↦ (u : Ideal Γ(Y, ⊤)))
      (iso.symm.injective (Subsingleton.elim (iso.symm ⟨p, hp, hpm⟩) (iso.symm ⟨m, hm.isPrime, le_rfl⟩)))
    dsimp only at heq; rw [heq]; exact hm
  have : IsArtinianRing Γ(Y, ⊤) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  exact (Module.finite_iff_isArtinianRing (R := K) (A := Γ(Y, ⊤))).mpr inferInstance

private lemma isProper_unipotent_of_coheight_zero_aux {k K : Type} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K]
    (U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (hu0 : Order.coheight (η[U.obj.obj.X].left (IsLocalRing.closedPoint k)) = 0)
    [U.obj.obj.X.left.Over (Spec (.of k))]
    (hUo : U.obj.obj.X.left ↘ Spec (.of k) = U.obj.obj.X.hom)
    [((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).left.Over (Spec (.of K))]
    (hUKo : ((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).left ↘ Spec (.of K) =
      ((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).hom)
    [LocallyOfFiniteType ((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).hom]
    [Smooth ((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).hom]
    [IsAffine ((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).left] :
    IsProper ((Over.pullback (Spec.algebraMap k K)).obj U.obj.obj.X).hom := by
  let sK := Spec.algebraMap k K
  let UK := (Over.pullback sK).obj U.obj.obj.X
  have hsmU : Smooth U.obj.obj.X.hom := smooth_of_smoothUnipotentAffineGroupSchemeProperty k U hU
  have hlftU : LocallyOfFiniteType U.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) U.obj).mp U.property
  have : Smooth (U.obj.obj.X.left ↘ Spec (.of k)) := by rw [hUo]; exact hsmU
  have : LocallyOfFiniteType (U.obj.obj.X.left ↘ Spec (.of k)) := by rw [hUo]; exact hlftU
  have : Smooth (UK.left ↘ Spec (.of K)) := by rw [hUKo]; exact ‹Smooth UK.hom›
  have : LocallyOfFiniteType (UK.left ↘ Spec (.of K)) := by
    rw [hUKo]; exact ‹LocallyOfFiniteType UK.hom›
  let cp : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  let cpK : (𝟙_ (Over (Spec (.of K)))).left := IsLocalRing.closedPoint K
  have : T1Space (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (T1Space (Spec (.of k)))
  have : T1Space (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (T1Space (Spec (.of K)))
  have hcl_u : IsClosed ({η[U.obj.obj.X].left cp} : Set U.obj.obj.X.left) := by
    have : IsClosedImmersion η[U.obj.obj.X].left :=
      η[U.obj.obj.X].left.isClosedImmersion_of_comp_eq_id
        (by rw [← Over.tensorUnit_hom]; exact Over.w η[U.obj.obj.X])
    rw [← Set.image_singleton]
    exact this.isClosedEmbedding.isClosedMap _ isClosed_singleton
  have hrank_u : (FiniteLocallyFreeSheaf.relativeDifferentials k U.obj.obj.X.left).rank
      (η[U.obj.obj.X].left cp) = 0 := by
    have hco := coheight_eq_rank_of_smooth_isClosed (k := k) U.obj.obj.X.left _ hcl_u
    rw [hu0] at hco
    exact Nat.cast_injective hco.symm
  let fstK : UK.left ⟶ U.obj.obj.X.left := pullback.fst U.obj.obj.X.hom sK
  have hpbK : IsPullback fstK (UK.left ↘ Spec (.of K)) (U.obj.obj.X.left ↘ Spec (.of k)) sK := by
    rw [hUKo, hUo]
    exact IsPullback.of_hasPullback U.obj.obj.X.hom sK
  have hrank_eK : (FiniteLocallyFreeSheaf.relativeDifferentials K UK.left).rank (η[UK].left cpK) = 0 := by
    rw [rank_relativeDifferentials_pullback_eq' hpbK]
    have hfst : fstK (η[UK].left cpK) = η[U.obj.obj.X].left cp := by
      have hw : η[UK].left ≫ fstK = sK ≫ η[U.obj.obj.X].left := by
        simp [UK, fstK]
      have := congrArg (· cpK) hw
      simpa [Scheme.Hom.comp_apply, Subsingleton.elim (sK cpK) cp] using this
    rw [hfst, hrank_u]
  have hco_all : ∀ y : UK.left, IsClosed ({y} : Set UK.left) → Order.coheight y = 0 := by
    intro y hy_cl
    let sy : 𝟙_ (Over (Spec (.of K))) ⟶ UK :=
      Over.homMk (pointOfClosedPoint UK.hom y hy_cl)
        (by rw [Over.tensorUnit_hom]; exact pointOfClosedPoint_comp UK.hom y hy_cl)
    have htrans := rank_relativeDifferentials_eq_of_overIso' (R := K) (TauCeti.leftTranslation sy)
      hUKo hUKo (η[UK].left cpK)
    have himg : (TauCeti.leftTranslation sy).hom.left (η[UK].left cpK) = y := by
      have h1 : toUnit (𝟙_ (Over (Spec (.of K)))) = 𝟙 _ := toUnit_unique _ _
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, TauCeti.comp_leftTranslation_hom,
        h1, Category.id_comp, ← Category.id_comp η[UK], h1.symm, ← Hom.one_def, _root_.mul_one]
      exact pointOfClosedPoint_apply UK.hom y hy_cl cpK
    have hco_y := coheight_eq_rank_of_smooth_isClosed (k := K) UK.left y hy_cl
    rw [hco_y, ← himg, ← htrans, hrank_eK]; rfl
  let φ : CommRingCat.of K ⟶ Γ(UK.left, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ UK.hom.appTop
  have hft_spec : LocallyOfFiniteType (Spec.map φ) := by
    have heq : Spec.map UK.hom.appTop = UK.left.isoSpec.inv ≫ UK.hom ≫ (Spec (.of K)).isoSpec.hom := by
      rw [← Category.comp_id (Spec.map UK.hom.appTop), ← (Spec (.of K)).isoSpec.inv_hom_id,
        ← Category.assoc, Scheme.isoSpec_inv_naturality, Category.assoc]
    have : LocallyOfFiniteType (Spec.map UK.hom.appTop) := by rw [heq]; infer_instance
    dsimp only [φ]; rw [Spec.map_comp]; infer_instance
  have hφ_ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp hft_spec
  have hmod_fin : @Module.Finite K Γ(UK.left, ⊤) _ _ φ.hom.toAlgebra.toModule :=
    @module_finite_of_finiteType_of_stalk_zero K _ UK.left _ _ UK.hom hUKo _ hco_all
      φ.hom.toAlgebra ((@RingHom.finiteType_algebraMap K Γ(UK.left, ⊤) _ _ φ.hom.toAlgebra).mp hφ_ft)
  have hφ_fin : φ.hom.Finite :=
    (@RingHom.finite_algebraMap K Γ(UK.left, ⊤) _ _ φ.hom.toAlgebra).mpr hmod_fin
  have hfin_spec : IsFinite (Spec.map φ) := by rw [IsFinite.SpecMap_iff]; exact hφ_fin
  have hfin_app : IsFinite (Spec.map UK.hom.appTop) :=
    (MorphismProperty.cancel_right_of_respectsIso (P := @IsFinite)
      (Spec.map UK.hom.appTop) (Spec.map (Scheme.ΓSpecIso (.of K)).inv)).mp
      (by dsimp only [φ] at hfin_spec; rwa [Spec.map_comp] at hfin_spec)
  have hUK_eq : UK.left.toSpecΓ ≫ Spec.map UK.hom.appTop ≫ (Spec (.of K)).isoSpec.inv = UK.hom := by
    rw [← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  have : IsFinite UK.hom := by rw [← hUK_eq]; infer_instance
  infer_instance

private lemma isProper_unipotent_of_coheight_zero {k : Type} [Field k]
    (U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (hu0 : Order.coheight (η[U.obj.obj.X].left (IsLocalRing.closedPoint k)) = 0) :
    IsProper U.obj.obj.X.hom := by
  let K := AlgebraicClosure k
  let sK := Spec.algebraMap k K
  let UK := (Over.pullback sK).obj U.obj.obj.X
  have hsmU : Smooth U.obj.obj.X.hom := smooth_of_smoothUnipotentAffineGroupSchemeProperty k U hU
  have hlftU : LocallyOfFiniteType U.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) U.obj).mp U.property
  have hlftUK : LocallyOfFiniteType UK.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback U.obj.obj.X.hom sK) hlftU
  have hsmUK : Smooth UK.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback U.obj.obj.X.hom sK) hsmU
  have : IsAffineHom U.obj.obj.X.hom := inferInstance
  have : IsAffineHom UK.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback U.obj.obj.X.hom sK) inferInstance
  have haffUK : IsAffine UK.left := isAffine_of_isAffineHom UK.hom
  have hUK_prop : IsProper UK.hom :=
    @isProper_unipotent_of_coheight_zero_aux k K _ _ _ _ U hU hu0
      ⟨U.obj.obj.X.hom⟩ rfl ⟨UK.hom⟩ rfl hlftUK hsmUK haffUK
  have hsK : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) sK :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (IsPullback.of_hasPullback U.obj.obj.X.hom sK).flip hsK hUK_prop

lemma isProper_of_t_zero_u_zero {k : Type} [Field k] [PerfectField k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver)
    (hq_flat : Flat q.hom.hom.left) (hq_surj : Surjective q.hom.hom.left)
    {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))
    (ht0 : torusDim k T = 0)
    (hu0 : Order.coheight (η[U.obj.obj.X].left (IsLocalRing.closedPoint k)) = 0) :
    IsProper G.hom := by
  have : Smooth T.obj.obj.X.hom := smooth_of_torusAffineGroupSchemeProperty k T hT
  have : GeometricallyConnected T.obj.obj.X.hom :=
    geometricallyConnected_of_torusAffineGroupSchemeProperty k T hT
  have : GeometricallyIntegral T.obj.obj.X.hom := Smooth.geometricallyIntegral T.obj.obj.X.hom
  have : IsIntegral T.obj.obj.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton T.obj.obj.X.hom
  have hT_iso : IsIso T.obj.obj.X.hom := isIso_hom_of_isAffine_isIntegral_krullDim_zero T.obj.obj.X
    (by rw [← torusDim_eq_topologicalKrullDim T hT, ht0]; rfl) η[T.obj.obj.X]
  have : LocallyOfFiniteType U.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) U.obj).mp U.property
  have : IsProper U.obj.obj.X.hom := isProper_unipotent_of_coheight_zero U hU hu0
  have : IsProper (T.obj.obj.X ⊗ U.obj.obj.X).hom := by
    have : (T.obj.obj.X ⊗ U.obj.obj.X).hom =
        pullback.snd T.obj.obj.X.hom U.obj.obj.X.hom ≫ U.obj.obj.X.hom := by
      rw [Over.tensorObj_hom, pullback.condition]
    rw [this]
    have : IsProper (pullback.snd T.obj.obj.X.hom U.obj.obj.X.hom) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.obj.obj.X.hom U.obj.obj.X.hom)
        inferInstance
    infer_instance
  let eKer : (Limits.kernel q).toMon.X ≅ T.obj.obj.X ⊗ U.obj.obj.X :=
    (Mon.forget _).mapIso ((Grp.forget₂Mon _).mapIso e)
  have hker_prop : IsProper (Limits.kernel q).toMon.X.hom := by
    rw [← Over.w eKer.hom]; infer_instance
  have h1 := (TauCeti.isPullback_mul_of_isPullback_one q.hom.hom
    (Limits.kernel.ι q).hom.hom (TauCeti.GroupScheme.isPullback_kernel_hom q)).map (Over.forget _)
  have hs_prop : IsProper (snd (Limits.kernel q).X G).left := by
    rw [Over.snd_left]
    exact MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (Limits.kernel q).X.hom G.hom) hker_prop
  have hqc_q : QuasiCompact q.hom.hom.left := by
    have : QuasiCompact (q.hom.hom.left ≫ B.toOver.hom) := by
      rw [Over.w q.hom.hom]; exact ‹QuasiCompact G.hom›
    exact QuasiCompact.of_comp q.hom.hom.left B.toOver.hom
  have hq_desc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) q.hom.hom.left :=
    ⟨⟨hq_surj, hq_flat⟩, hqc_q⟩
  have hq_prop : IsProper q.hom.hom.left :=
    MorphismProperty.of_isPullback_of_descendsAlong h1.flip hq_desc hs_prop
  rw [← Over.w q.hom.hom]; infer_instance

end Lib.HilbertModularForms.Geometry.Engine.Compactification
