module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torus
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Unipotent
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.CommutativeAffineSplit
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.MaximalAffineSubgroup
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Descent
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Descent of Maximal Affine Subgroups Over Perfect Fields (`ChevalleyDescentAux`)

For a smooth geometrically connected separated finite-type commutative algebraic group `G` over a
perfect field `k`, descends the maximal smooth connected affine closed subgroup `L_K ↪ G_K` from
`K = AlgebraicClosure k` to a smooth geometrically connected finite-type affine closed subgroup
`L ↪ G` over `k`, and splits `L ≅ T × U` over `k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

section Helpers

private lemma algebra_isReduced_tensor_of_smooth_of_perfectField
    (k : Type) [Field k] [PerfectField k]
    (B : Type) [CommRing B] [Algebra k B] [Algebra (AlgebraicClosure k) B]
    [IsScalarTower k (AlgebraicClosure k) B] [Algebra.Smooth (AlgebraicClosure k) B] :
    IsReduced (AlgebraicClosure k ⊗[k] B) := by
  classical
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨n, hxn⟩ := hx
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  let k' := IntermediateField.adjoin k (s.image Prod.fst : Set (AlgebraicClosure k))
  have : FiniteDimensional k k' :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := k) z).isIntegral
  have : Algebra.FormallyEtale k k' := Algebra.FormallyEtale.of_isSeparable k k'
  have : Algebra.FinitePresentation k k' := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale k k' := {}
  have : Algebra.Smooth k k' := inferInstance
  have : Algebra.Smooth (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] k') :=
    Algebra.Smooth.baseChange k k' (AlgebraicClosure k)
  have : Algebra.Smooth (AlgebraicClosure k) (B ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] k')) :=
    Algebra.Smooth.comp (AlgebraicClosure k) B _
  have : IsReduced (B ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] k')) :=
    TauCeti.isReduced_of_smooth (AlgebraicClosure k) _
  let e₁ : B ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] k') ≃ₐ[AlgebraicClosure k] B ⊗[k] k' :=
    Algebra.TensorProduct.cancelBaseChange k (AlgebraicClosure k) (AlgebraicClosure k) B k'
  let e₂ : k' ⊗[k] B ≃ₐ[k] B ⊗[k] k' := Algebra.TensorProduct.comm k k' B
  let eComp : k' ⊗[k] B →ₐ[k] B ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] k') :=
    (e₁.symm.restrictScalars k).toAlgHom.comp e₂.toAlgHom
  have : IsReduced (k' ⊗[k] B) :=
    isReduced_of_injective eComp.toRingHom (e₁.symm.injective.comp e₂.injective)
  let incl : k' ⊗[k] B →ₐ[k] AlgebraicClosure k ⊗[k] B :=
    Algebra.TensorProduct.map k'.val (AlgHom.id k B)
  have hincl : Function.Injective incl := by
    change Function.Injective (LinearMap.rTensor B k'.val.toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap k'.val.toLinearMap k'.val.injective
  have hmem : ∀ i ∈ s, i.1 ∈ k' := fun i hi ↦
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
  let y : k' ⊗[k] B := ∑ i ∈ s.attach, (⟨i.1.1, hmem i.1 i.2⟩ : k') ⊗ₜ[k] i.1.2
  have hy : incl y = x := by
    rw [hs]; simp only [y, map_sum, incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact Finset.sum_attach s fun p ↦ p.1 ⊗ₜ[k] p.2
  have hy0 : y = 0 := IsReduced.eq_zero y ⟨n, hincl (by rw [map_pow, map_zero, hy, hxn])⟩
  rw [← hy, hy0, map_zero]

private lemma isReduced_pullback_left_of_smooth_of_perfectField
    (k : Type) [Field k] [PerfectField k]
    {L : Over (Spec (.of (AlgebraicClosure k)))} [IsAffine L.left] [Smooth L.hom] :
    let p : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    IsReduced (pullback p (L.hom ≫ p)) := by
  intro p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (L.left.isoSpec.inv ≫ L.hom)
  let B := Γ(L.left, ⊤)
  let _ : Algebra (AlgebraicClosure k) B := φ.hom.toAlgebra
  have hφ' : Smooth (Spec.map φ) := hφ ▸ inferInstance
  have : Algebra.Smooth (AlgebraicClosure k) B := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hφ'
    exact RingHom.smooth_algebraMap.mp hφ'
  let _ : Algebra k B := Algebra.compHom B (algebraMap k (AlgebraicClosure k))
  have : IsScalarTower k (AlgebraicClosure k) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsReduced (AlgebraicClosure k ⊗[k] B) :=
    algebra_isReduced_tensor_of_smooth_of_perfectField k B
  have hLhom : L.left.isoSpec.inv ≫ L.hom ≫ p = Spec.algebraMap k B := by
    rw [← Category.assoc, ← hφ, Spec.algebraMap]; dsimp only [p]; rw [← Spec.map_comp]; rfl
  let m : pullback p (L.hom ≫ p) ⟶ pullback p (Spec.algebraMap k B) :=
    pullback.map p (L.hom ≫ p) p (Spec.algebraMap k B) (𝟙 _) L.left.isoSpec.hom (𝟙 _)
      (by simp) (by simp [← hLhom])
  have : IsIso m :=
    pullback.map_isIso p (L.hom ≫ p) p (Spec.algebraMap k B) (𝟙 _) L.left.isoSpec.hom (𝟙 _)
      (by simp) (by simp [← hLhom])
  exact isReduced_of_isOpenImmersion (asIso m ≪≫ pullbackSpecIso k (AlgebraicClosure k) B).hom

private lemma exists_lift_of_isReduced_of_range_subset {Z Y L : Scheme} [IsReduced Z]
    (i : L ⟶ Y) [IsClosedImmersion i] (f : Z ⟶ Y) (hf : Set.range f ⊆ Set.range i) :
    ∃ g : Z ⟶ L, g ≫ i = f := by
  have hle : i.ker ≤ f.ker := by
    rw [← Scheme.IdealSheafData.map_bot f, ← Scheme.nilradical_eq_bot (X := Z),
      ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal,
      TopologicalSpace.Closeds.closure_le, Scheme.Hom.support_ker]
    simpa [Set.image_univ] using hf.trans subset_closure
  exact ⟨IsClosedImmersion.lift i f hle, IsClosedImmersion.lift_fac i f hle⟩

private lemma geometricallyConnected_of_pullback_algClosure
    {k : Type} [Field k] (L : Over (Spec (.of k)))
    (hLK : GeometricallyConnected
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).obj L).hom) :
    GeometricallyConnected L.hom := by
  rw [GeometricallyConnected.eq_geometrically] at hLK ⊢
  have hdesc := geometrically_descendsAlong_surjective (ConnectedSpace ·)
    (fun p _ _ _ hW ↦ p.surjective.connectedSpace p.continuous)
  exact hdesc.of_isPullback
    (IsPullback.of_hasPullback L.hom (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).flip
    inferInstance hLK

attribute [local instance] Functor.grpObjObj in
/-- Twisting by an automorphism of the base keeps points inside a maximal affine subgroup.

Let `p : S' ⟶ S`, let `G` be a group scheme over `S`, and let `iK : LK ↪ G_{S'}` be a smooth
connected affine closed subgroup of the base change through which every such subgroup factors.
Let `sσ : S' ⟶ S'` be a morphism over `S` and `sw = (𝟙, sσ) : S' ⟶ S' ×_S S'`. If `f` is the
restriction to `S' ×_S LK` of the canonical descent action on `G_{S'}`, then `f` sends every
point lying over the image of `sw` into `LK`: on the fibre over `sw` the map `f` is the
inclusion of the twist `sσ^* LK`, which is again a smooth connected affine closed subgroup.

The schemes and maps are variables here; the caller instantiates `p` and `sσ` with maps of
spectra of fields, where the same argument run inline is not checkable by the kernel. -/
private lemma mem_range_of_twist_of_maximal {S S' : Scheme.{0}} [IsAffine S'] (p : S' ⟶ S)
    (G : Over S) [GrpObj G] (LK : Over S') [GrpObj LK] [IsAffine LK.left] [Smooth LK.hom]
    [GeometricallyConnected LK.hom] [LocallyOfFiniteType LK.hom]
    (iK : LK ⟶ (Over.pullback p).obj G) [IsMonHom iK] [IsClosedImmersion iK.left]
    (hmax : ∀ (H : Over S') [GrpObj H] [IsAffine H.left] [Smooth H.hom]
      [GeometricallyConnected H.hom] [LocallyOfFiniteType H.hom]
      (h : H ⟶ (Over.pullback p).obj G) [IsMonHom h] [IsClosedImmersion h.left],
      ∃ g : H ⟶ LK, g ≫ iK = h)
    (f : pullback p (LK.hom ≫ p) ⟶ ((Over.pullback p).obj G).left)
    (hf_fst : f ≫ pullback.fst G.hom p =
      (pullback.snd p (LK.hom ≫ p) ≫ iK.left) ≫ pullback.fst G.hom p)
    (hf_snd : f ≫ pullback.snd G.hom p = pullback.fst p (LK.hom ≫ p))
    (qZ : pullback p (LK.hom ≫ p) ⟶ pullback p p)
    (hqZ_fst : qZ ≫ pullback.fst p p = pullback.fst p (LK.hom ≫ p))
    (hqZ_snd : qZ ≫ pullback.snd p p = pullback.snd p (LK.hom ≫ p) ≫ LK.hom)
    (sσ : S' ⟶ S') (hsσ_p : sσ ≫ p = p) (sw : S' ⟶ pullback p p)
    (hsw_fst : sw ≫ pullback.fst p p = 𝟙 S') (hsw_snd : sw ≫ pullback.snd p p = sσ)
    (z : ↥(pullback p (LK.hom ≫ p))) (x₀ : S') (hx₀ : sw x₀ = qZ z) :
    f z ∈ Set.range iK.left := by
  let Lσ := (Over.pullback sσ).obj LK
  have : IsAffine Lσ.left := IsAffine.of_isPullback (IsPullback.of_hasPullback LK.hom sσ).flip
  have : Smooth Lσ.hom := inferInstanceAs (Smooth (pullback.snd LK.hom sσ))
  have : GeometricallyConnected Lσ.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd LK.hom sσ))
  have : LocallyOfFiniteType Lσ.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd LK.hom sσ))
  let u : Lσ.left ⟶ pullback p (LK.hom ≫ p) :=
    pullback.lift (pullback.snd LK.hom sσ) (pullback.fst LK.hom sσ)
      (by rw [pullback.condition_assoc, hsσ_p])
  let cG : (Over.pullback sσ).obj ((Over.pullback p).obj G) ≅ (Over.pullback p).obj G :=
    (Over.pullbackCompIsoOfEq hsσ_p).app G
  have hcG_fst : cG.hom.left ≫ pullback.fst G.hom p =
      pullback.fst ((Over.pullback p).obj G).hom sσ ≫ pullback.fst G.hom p :=
    Over.pullbackCompIsoOfEq_hom_app_left_fst hsσ_p G
  have hcG_snd : cG.hom.left ≫ pullback.snd G.hom p =
      pullback.snd ((Over.pullback p).obj G).hom sσ :=
    Over.pullbackCompIsoOfEq_hom_app_left_snd hsσ_p G
  have hcG_mon : IsMonHom cG.hom :=
    NatTrans.isMonHom_app (F := Over.pullback p ⋙ Over.pullback sσ)
      (G := Over.pullback p) (X := G)
      (hF := Functor.monObjObj (F := Over.pullback sσ) ((Over.pullback p).obj G))
      (one := η[G]) (mul := μ[G]) (Over.pullbackCompIsoOfEq hsσ_p).hom
      (by simp) (by simp) (by simp) (by simp)
  let jσ : Lσ ⟶ (Over.pullback p).obj G := (Over.pullback sσ).map iK ≫ cG.hom
  have huf : u ≫ f = jσ.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, hf_fst]
      dsimp only [jσ, Over.comp_left]
      simp [u, hcG_fst]
    · rw [Category.assoc, hf_snd]
      dsimp only [jσ, Over.comp_left]
      simp [u, hcG_snd]
  have hpb_iK : IsPullback ((Over.pullback sσ).map iK).left (pullback.fst LK.hom sσ)
      (pullback.fst ((Over.pullback p).obj G).hom sσ) iK.left := by
    refine IsPullback.of_right ?_ (by simp)
      (IsPullback.of_hasPullback ((Over.pullback p).obj G).hom sσ).flip
    simp only [Over.pullback_map_left, pullback.lift_snd]; rw [iK.w]
    exact (IsPullback.of_hasPullback LK.hom sσ).flip
  have : IsClosedImmersion ((Over.pullback sσ).map iK).left :=
    MorphismProperty.of_isPullback hpb_iK.flip inferInstance
  have : IsIso cG.hom.left := (Over.forget S').map_isIso cG.hom
  have : IsClosedImmersion jσ.left := IsClosedImmersion.comp _ _
  obtain ⟨gσ, hgσ_eq⟩ := hmax Lσ jσ
  have hu_pb : IsPullback u (pullback.snd LK.hom sσ) qZ sw := by
    refine IsPullback.of_isLimit' ⟨pullback.hom_ext
      (by rw [Category.assoc, hqZ_fst, pullback.lift_fst, Category.assoc, hsw_fst,
            Category.comp_id])
      (by rw [Category.assoc, hqZ_snd, pullback.lift_snd_assoc, Category.assoc, hsw_snd,
            pullback.condition])⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift (c.fst ≫ pullback.snd p (LK.hom ≫ p)) c.snd
        (by simpa only [Category.assoc, hqZ_snd, hsw_snd] using
          congrArg (· ≫ pullback.snd p p) c.condition))
      (fun c ↦ pullback.hom_ext
        (by have h := congrArg (· ≫ pullback.fst p p) c.condition
            simp only [Category.assoc, hqZ_fst, hsw_fst, Category.comp_id] at h; simp [u, h])
        (by simp [u]))
      (fun _ ↦ by simp)
      (fun _ _ hm₁ hm₂ ↦ pullback.hom_ext
        (by simpa [u] using congrArg (· ≫ pullback.snd p (LK.hom ≫ p)) hm₁) (by simp [hm₂]))
  obtain ⟨t₀, ht₀, _⟩ := @Scheme.Pullback.exists_preimage_pullback _ _ _ qZ sw z x₀ hx₀.symm
  let t := hu_pb.isoPullback.inv t₀
  have hut : u t = z := by
    dsimp only [t]; rw [← Scheme.Hom.comp_apply, hu_pb.isoPullback_inv_fst, ht₀]
  refine ⟨gσ.left t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hgσ_eq, ← huf, Scheme.Hom.comp_apply, hut]

end Helpers

section MaximalAffineDescent

/-- **Descent of the Maximal Affine Subgroup over Perfect Fields:**
For any smooth geometrically connected separated finite-type commutative algebraic group `G` over
a perfect field `k`, the maximal smooth geometrically connected affine closed subgroup `L_K ↪ G_K`
over `K = AlgebraicClosure k` descends to a smooth geometrically connected finite-type affine closed
subgroup `L ↪ G` over `k`, whose base change to `K` satisfies the maximality universal property. -/
theorem exists_maximal_affine_closedSubgroup_descent
    (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] :
    ∃ (L : Over (Spec (.of k))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (j : L ⟶ G),
      IsMonHom j ∧ IsClosedImmersion j.left ∧
        let p := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
        let GK := (Over.pullback p).mapGrp.obj (Grp.mk G)
        let LK' := (Over.pullback p).mapGrp.obj (Grp.mk L)
        ∀ (H : Over (Spec (.of (AlgebraicClosure k)))) [GrpObj H] [IsAffine H.left] [Smooth H.hom]
          [GeometricallyConnected H.hom] [LocallyOfFiniteType H.hom]
          (h : H ⟶ GK.X) [IsMonHom h] [IsClosedImmersion h.left],
          ∃! g : H ⟶ LK'.X, IsMonHom g ∧ g ≫ (Over.pullback p).map j = h := by
  let K := AlgebraicClosure k; let S := Spec (.of k)
  -- `S'` is spelled with `AlgebraicClosure k` rather than `K` so that it carries the same
  -- `CommRing` instance as the statement; through `K` Lean finds the one coming from `Field K`.
  let S' : Scheme := Spec (.of (AlgebraicClosure k))
  let p : S' ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK := (Over.pullback p).obj G
  let _ : GrpObj GK := Functor.grpObjObj (F := Over.pullback p) (G := G)
  have : IsCommMonObj GK := ((Over.pullback p).mapCommGrp.obj (CommGrp.mk G)).comm
  have : Smooth GK.hom := inferInstanceAs (Smooth (pullback.snd G.hom p))
  have : GeometricallyConnected GK.hom := inferInstanceAs (GeometricallyConnected (pullback.snd G.hom p))
  have : LocallyOfFiniteType GK.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom p))
  have : QuasiCompact GK.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom p))
  have : IsSeparated GK.hom := inferInstanceAs (IsSeparated (pullback.snd G.hom p))
  obtain ⟨LK, _, _, _, _, _, _, iK, hiK_mon, hiK_cl, hmax⟩ := exists_maximal_affine_closedSubgroup (G := GK)
  let Z := pullback p (LK.hom ≫ p); let DG := DescentDatum.baseChange p G
  let m : Z ⟶ pullback p (GK.hom ≫ p) :=
    pullback.map p (LK.hom ≫ p) p (GK.hom ≫ p) (𝟙 S') iK.left (𝟙 S) (by simp) (by simp)
  let f : Z ⟶ GK.left := m ≫ DG.act
  have : IsReduced Z := isReduced_pullback_left_of_smooth_of_perfectField k
  have hrange : Set.range f ⊆ Set.range iK.left := by
    rintro _ ⟨z, rfl⟩
    let qZ : Z ⟶ pullback p p :=
      pullback.map p (LK.hom ≫ p) p p (𝟙 S') LK.hom (𝟙 S) (by simp) (by simp)
    let isoKK : pullback p p ≅ Spec (.of (K ⊗[k] K)) := pullbackSpecIso k K K
    have : Algebra.IsIntegral K (K ⊗[k] K) := ⟨fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add _ _ hx hy => exact hx.add hy
      | tmul a b =>
        rw [← _root_.mul_one a, ← _root_.one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul]
        have h1 : IsIntegral K (a ⊗ₜ[k] (1 : K)) := by
          simpa [Algebra.TensorProduct.algebraMap_apply] using
            isIntegral_algebraMap (R := K) (A := K ⊗[k] K) (x := a)
        exact h1.mul (((Algebra.IsIntegral.isIntegral (R := k) b).map
          (Algebra.TensorProduct.includeRight : K →ₐ[k] K ⊗[k] K)).tower_top)⟩
    let w : PrimeSpectrum (K ⊗[k] K) := isoKK.hom (qZ z)
    let φ : K ⊗[k] K →ₐ[K] K :=
      (TauCeti.algHomEquivPrimeSpectrumOfIsIntegral K (K ⊗[k] K) K).symm w
    let σHom : K →ₐ[k] K := (φ.restrictScalars k).comp Algebra.TensorProduct.includeRight
    let σ : K ≃ₐ[k] K := AlgEquiv.ofBijective σHom (AlgHom.normal_bijective k K K σHom)
    let sσ : S' ⟶ S' := Spec.map (CommRingCat.ofHom σ.toRingHom)
    have hsσ_p : sσ ≫ p = p := by
      dsimp only [sσ, p]; rw [← Spec.map_comp]; congr 1; ext x; exact σ.commutes x
    let sw : S' ⟶ pullback p p := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ isoKK.inv
    have hsw_fst : sw ≫ pullback.fst p p = 𝟙 S' := by
      dsimp only [sw, isoKK]
      have hcomp : CommRingCat.ofHom (algebraMap K (K ⊗[k] K)) ≫ CommRingCat.ofHom φ.toRingHom =
          𝟙 (CommRingCat.of K) := by ext c; exact φ.commutes c
      rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, hcomp, Spec.map_id]
    have hsw_snd : sw ≫ pullback.snd p p = sσ := by
      dsimp only [sw, isoKK, sσ]; rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]; rfl
    have hsw_pt : sw (IsLocalRing.closedPoint K) = qZ z := by
      have hker : RingHom.ker φ.toRingHom = w.asIdeal := by
        change RingHom.ker φ = w.asIdeal
        rw [← TauCeti.algHomEquivPrimeSpectrumOfIsIntegral_apply_asIdeal (k := K) (A := K ⊗[k] K)
          (Ω := K) φ, Equiv.apply_symm_apply]
      have hmaxK : IsLocalRing.maximalIdeal K = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.maximalIdeal.isMaximal K).ne_top
      have hspec : Spec.map (CommRingCat.ofHom φ.toRingHom)
          (IsLocalRing.closedPoint K : S') = w := by
        apply PrimeSpectrum.ext
        change Ideal.comap φ.toRingHom (IsLocalRing.maximalIdeal K) = w.asIdeal
        rw [hmaxK, ← RingHom.ker_eq_comap_bot]; exact hker
      change isoKK.inv (Spec.map (CommRingCat.ofHom φ.toRingHom)
        (IsLocalRing.closedPoint K : S')) = qZ z
      rw [hspec, ← Scheme.Hom.comp_apply, isoKK.hom_inv_id]; rfl
    have hm_fst : m ≫ pullback.fst p (GK.hom ≫ p) = pullback.fst p (LK.hom ≫ p) := by
      dsimp [m]; simp
    have hm_snd : m ≫ pullback.snd p (GK.hom ≫ p) = pullback.snd p (LK.hom ≫ p) ≫ iK.left := by
      dsimp [m]; simp
    have hf_fst : f ≫ pullback.fst G.hom p =
        (pullback.snd p (LK.hom ≫ p) ≫ iK.left) ≫ pullback.fst G.hom p := by
      dsimp only [f]
      rw [Category.assoc, DescentDatum.baseChange_act_fst, ← Category.assoc, hm_snd]
    have hf_snd : f ≫ pullback.snd G.hom p = pullback.fst p (LK.hom ≫ p) := by
      dsimp only [f]
      rw [Category.assoc, DescentDatum.baseChange_act_snd]
      exact hm_fst
    have hqZ_fst : qZ ≫ pullback.fst p p = pullback.fst p (LK.hom ≫ p) := by dsimp [qZ]; simp
    have hqZ_snd : qZ ≫ pullback.snd p p = pullback.snd p (LK.hom ≫ p) ≫ LK.hom := by
      dsimp [qZ]; simp
    exact mem_range_of_twist_of_maximal p G LK iK
      (fun H _ _ _ _ _ h _ _ ↦ (hmax H h).exists.imp fun _ hg ↦ hg.2)
      f hf_fst hf_snd qZ hqZ_fst hqZ_snd sσ hsσ_p sw hsw_fst hsw_snd z _ hsw_pt
  obtain ⟨actL, hactL⟩ := exists_lift_of_isReduced_of_range_subset iK.left f hrange
  have : Mono iK.left := inferInstance
  have hactL_hom : actL ≫ LK.hom = pullback.fst p (LK.hom ≫ p) := by
    conv_lhs => rw [← iK.w, ← Category.assoc, hactL]
    rw [Category.assoc, DG.act_hom]; dsimp only [m, GK]; simp
  let DL : DescentDatum p LK :=
    { act := actL
      act_hom := hactL_hom
      lift_act := by
        rw [← cancel_mono iK.left, Category.assoc, hactL, Category.id_comp]
        have hl : pullback.lift LK.hom (𝟙 LK.left) (by simp) ≫ m =
            iK.left ≫ pullback.lift GK.hom (𝟙 GK.left) (by simp) := by
          apply pullback.hom_ext <;> simp [m, iK.w]
        dsimp only [f]; rw [← Category.assoc, hl, Category.assoc, DG.lift_act, Category.comp_id]
      act_assoc := by
        rw [← cancel_mono iK.left, Category.assoc, Category.assoc, hactL, ← Category.assoc _ m,
          ← Category.assoc _ m]
        let m₂ := pullback.map p (pullback.fst p (LK.hom ≫ p) ≫ p)
          p (pullback.fst p (GK.hom ≫ p) ≫ p) (𝟙 S') m (𝟙 S) (by simp) (by simp [m])
        have h1 : pullback.lift (pullback.fst p (pullback.fst p (LK.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (LK.hom ≫ p) ≫ p) ≫ actL)
              (by rw [Category.assoc, ← Category.assoc actL LK.hom p, hactL_hom]
                  exact pullback.condition) ≫ m =
            m₂ ≫ pullback.lift (pullback.fst p (pullback.fst p (GK.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (GK.hom ≫ p) ≫ p) ≫ DG.act)
              (by rw [Category.assoc, DG.act_hom_assoc]; exact pullback.condition) := by
          apply pullback.hom_ext <;> simp [f, m, m₂, hactL]
        have h2 : pullback.lift (pullback.fst p (pullback.fst p (LK.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (LK.hom ≫ p) ≫ p) ≫ pullback.snd p (LK.hom ≫ p))
              (by rw [Category.assoc, ← pullback.condition (f := p) (g := LK.hom ≫ p)]; exact pullback.condition) ≫ m =
            m₂ ≫ pullback.lift (pullback.fst p (pullback.fst p (GK.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (GK.hom ≫ p) ≫ p) ≫ pullback.snd p (GK.hom ≫ p))
              (by rw [Category.assoc, ← pullback.condition (f := p) (g := GK.hom ≫ p)]; exact pullback.condition) := by
          apply pullback.hom_ext <;> simp [m, m₂]
        rw [h1, Category.assoc, DG.act_assoc, ← Category.assoc, ← h2] }
  let iHom : DescentDatum.Hom DL (DescentDatum.baseChange p (Grp.mk G).X) := ⟨iK, hactL.symm⟩
  have : IsClosedImmersion iHom.hom.left := hiK_cl
  obtain ⟨LGrp, jGrp, eL, hjcl, heL, heL_mon, hfac⟩ :=
    DescentDatum.Hom.exists_grp_baseChange_hom_isIso_of_isClosedImmersion (G := Grp.mk G) iHom
  let L : Over S := LGrp.X; let j : L ⟶ G := jGrp.hom.hom
  let _ : GrpObj L := inferInstance; have : IsMonHom j := inferInstanceAs (IsMonHom jGrp.hom.hom)
  have : Mono j := Over.mono_of_mono_left j
  have : IsCommMonObj L := ⟨by
    rw [← cancel_mono j, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      ← BraidedCategory.braiding_naturality j j, Category.assoc, IsCommMonObj.mul_comm]⟩
  have : IsAffineHom L.hom := eL.mem_of_descendsAlong (P := @IsAffineHom) inferInstance
  have : IsAffine L.left := isAffine_of_isAffineHom L.hom
  have : Smooth L.hom := eL.mem_of_descendsAlong (P := @Smooth) inferInstance
  have : LocallyOfFiniteType L.hom := eL.mem_of_descendsAlong (P := @LocallyOfFiniteType) inferInstance
  have : GeometricallyConnected L.hom := geometricallyConnected_of_pullback_algClosure L <| by
    have : IsIso eL.hom.left := (Over.forget S').map_isIso eL.hom; rw [← Over.w eL.hom]
    exact MorphismProperty.RespectsIso.precomp @GeometricallyConnected eL.hom.left LK.hom inferInstance
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, inferInstance, hjcl, fun H _ _ _ _ _ h hmon hcl ↦ ?_⟩
  have heq : (Over.pullback p).map j = eL.hom ≫ iK := by simpa [j, iHom] using congrArg DescentDatum.Hom.hom hfac.symm
  let h' : H ⟶ GK := h; obtain ⟨g₀, ⟨hg₀_mon, hg₀_eq⟩, hg₀_uniq⟩ := @hmax H _ _ _ _ _ h' hmon hcl
  let LK' := (Over.pullback p).mapGrp.obj (Grp.mk L)
  let _ : GrpObj LK'.X := LK'.grp
  let eL' : LK'.X ⟶ LK := eL.hom
  have : IsIso eL' := heL
  have : IsMonHom eL' := heL_mon
  have : IsMonHom (inv eL') := inferInstanceAs (IsMonHom (asIso eL').inv)
  refine ⟨g₀ ≫ inv eL', ⟨inferInstance, ?_⟩, fun g' ⟨hg'_mon, hg'_eq⟩ ↦ ?_⟩
  · have heq' : ((Over.pullback p).map j : LK'.X ⟶ GK) = eL' ≫ iK := heq
    rw [show (g₀ ≫ inv eL') ≫ (Over.pullback p).map j = (g₀ ≫ inv eL') ≫ eL' ≫ iK from
      congrArg ((g₀ ≫ inv eL') ≫ ·) heq', Category.assoc, ← Category.assoc (inv eL') eL' iK,
      IsIso.inv_hom_id, Category.id_comp, hg₀_eq]
  · have hg'' : IsMonHom (g' ≫ eL') := inferInstance
    have huniq := hg₀_uniq (g' ≫ eL') ⟨hg'', by
      rw [Category.assoc, show eL' ≫ iK = (Over.pullback p).map j from heq.symm]; exact hg'_eq⟩
    rw [← huniq, Category.assoc, IsIso.hom_inv_id eL', Category.comp_id]

/-- **Descent and Splitting of the Maximal Affine Subgroup over Perfect Fields:**
Combines `exists_maximal_affine_closedSubgroup_descent` with `exists_torus_unipotent_iso_of_perfectField`
to split the descended maximal affine subgroup `L ↪ G` as `T × U` over `k`. -/
theorem exists_maximal_affine_split_of_perfectField
    (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] :
    ∃ (L : Over (Spec (.of k))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (j : L ⟶ G)
      (T U : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)),
      IsMonHom j ∧ IsClosedImmersion j.left ∧
        TauCeti.torusAffineGroupSchemeProperty k T ∧
        TauCeti.smoothUnipotentAffineGroupSchemeProperty k U ∧
        Nonempty (Grp.mk L ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) := by
  obtain ⟨L, _, _, _, _, _, _, j, hj_mon, hj_cl, _⟩ := exists_maximal_affine_closedSubgroup_descent k G
  let L_aff : TauCeti.AffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨Grp.mk L, (affineGroupSchemeProperty_iff (Grp.mk L)).mpr inferInstance⟩
  let L_ft : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨L_aff, (finiteTypeAffineGroupSchemeProperty_iff (S := CommRingCat.of k) L_aff).mpr inferInstance⟩
  obtain ⟨T, U, hT, hU, hTU⟩ := exists_torus_unipotent_iso_of_perfectField k L_ft
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, T, U, hj_mon, hj_cl, hT, hU, hTU⟩

end MaximalAffineDescent

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
