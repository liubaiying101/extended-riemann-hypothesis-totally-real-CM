module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Descent of `Smooth` and `IsSeparated` along Cofiltered Limits (EGA IV §8.10)

Establishes:
- `RingHom.Smooth.preIndSpreads`: smooth ring homomorphisms spread out of filtered colimits
  (using `Algebra.Smooth.exists_subalgebra_fg`, mirroring `RingHom.Etale.preIndSpreads`);
- `exists_smooth_pullback_of_isLimit`: if a finitely presented qcqs morphism `p : Y ⟶ D.obj i₀`
  over a cofiltered affine-transition diagram becomes `Smooth` over the limit `c.pt`, then its
  base change `Y_j ⟶ D.obj j` is already `Smooth` at some finite stage `j ⟶ i₀`;
- `exists_isSeparated_pullback_of_isLimit`: the analogous finite-stage descent for `IsSeparated`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

open scoped TensorProduct

/-! ### 1. Ring-level spreading out of `RingHom.Smooth` -/

/-- Smooth ring homomorphisms spread out of small filtered colimits of commutative rings
(Stacks, Tag 00U2 / EGA IV 17.7.8). -/
instance smooth_preIndSpreads :
    MorphismProperty.PreIndSpreads.{u}
      (RingHom.toMorphismProperty @RingHom.Smooth : MorphismProperty CommRingCat.{u}) where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    let := f.hom.toAlgebra
    have : Algebra.Smooth c.pt T := hf
    obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ c.pt T
    have : Algebra.FinitePresentation ℤ A₀ :=
      Algebra.FinitePresentation.of_finiteType.mp ((Subalgebra.fg_iff_finiteType A₀).mp hA₀)
    let α : (Functor.const J).obj (CommRingCat.of (ULift.{u} ℤ)) ⟶ D :=
      { app _ := CommRingCat.isInitial.to _
        naturality _ _ _ := CommRingCat.isInitial.hom_ext _ _ }
    have hfp : (CommRingCat.isInitial.to (CommRingCat.of A₀)).hom.FinitePresentation :=
      (RingHom.finitePresentation_algebraMap.mpr this).comp
        (RingHom.FinitePresentation.of_bijective ULift.ringEquiv.bijective)
    obtain ⟨i, a, -, ha⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ D α _ c hc hfp
      (CommRingCat.ofHom (algebraMap A₀ c.pt)) fun _ ↦ CommRingCat.isInitial.hom_ext _ _
    let : Algebra A₀ (D.obj i) := a.hom.toAlgebra
    have s : IsPushout (CommRingCat.ofHom (algebraMap A₀ (D.obj i)) ≫ c.ι.app i)
        (CommRingCat.ofHom (algebraMap A₀ B₀)) f
        (CommRingCat.ofHom ((e.symm : c.pt ⊗[A₀] B₀ ≃+* T).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom)) := by
      refine (CommRingCat.isPushout_tensorProduct A₀ c.pt B₀).of_iso (Iso.refl _) (Iso.refl _)
        (Iso.refl _) (e.symm : c.pt ⊗[A₀] B₀ ≃+* T).toCommRingCatIso
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; exact ha) (by simp)
        (by ext x; exact (by simpa using e.symm.commutes x : e.symm (x ⊗ₜ[A₀] 1) = algebraMap c.pt T x))
        (by simp)
    refine ⟨i, _, _, _, s.of_left' (CommRingCat.isPushout_tensorProduct A₀ (D.obj i) B₀), ?_⟩
    change RingHom.Smooth (algebraMap (D.obj i) (D.obj i ⊗[A₀] B₀))
    rw [RingHom.smooth_algebraMap]; infer_instance

/-! ### 2. Scheme-level descent of `Smooth` and `IsSeparated` -/

private lemma isCompact_compl_range_of_isClosedImmersion_spec {R : CommRingCat.{u}}
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsClosedImmersion f] [LocallyOfFinitePresentation f] :
    IsCompact (Set.range f)ᶜ := by
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.mp ‹IsClosedImmersion f›
  have : MorphismProperty.RespectsIso @LocallyOfFinitePresentation :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFinitePresentation)
      e.hom _).mp inferInstance
  have : Algebra.FinitePresentation R (R ⧸ I) :=
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff _).mp hfp)
  have hI : I.FG := by
    simpa [Ideal.mk_ker] using Algebra.FinitePresentation.ker_fG_of_surjective
      (Algebra.ofId R (R ⧸ I)) Ideal.Quotient.mk_surjective
  have he_range : Set.range e.hom = Set.univ := Set.range_eq_univ.mpr e.hom.homeomorph.surjective
  have hrange : Set.range (e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) =
      (PrimeSpectrum.zeroLocus (I : Set R) : Set (Spec R)) := by
    change Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ∘ e.hom) = _
    rw [Set.range_comp, he_range, Set.image_univ]
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = PrimeSpectrum.zeroLocus (I : Set R)
    ext p
    simp only [Set.mem_range, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨q, rfl⟩ x hx
      change Ideal.Quotient.mk I x ∈ q.asIdeal
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]; exact q.asIdeal.zero_mem
    · have : p.asIdeal.IsPrime := p.isPrime
      refine ⟨⟨Ideal.map (Ideal.Quotient.mk I) p.asIdeal, Ideal.map_isPrime_of_surjective
        Ideal.Quotient.mk_surjective (by simpa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker])⟩,
        PrimeSpectrum.ext ?_⟩
      change Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) p.asIdeal) =
        p.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp]
  rw [hrange]
  exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hI).isCompact

private lemma isCompact_compl_range_of_isClosedImmersion {X Y : Scheme.{u}} [CompactSpace Y]
    (f : X ⟶ Y) [IsClosedImmersion f] [LocallyOfFinitePresentation f] :
    IsCompact (Set.range f)ᶜ := by
  let 𝒰 := Y.affineCover.finiteSubcover
  have hcov : (Set.range f)ᶜ =
      ⋃ i : 𝒰.I₀, (𝒰.f i).opensRange.ι '' (Set.range (f ∣_ (𝒰.f i).opensRange))ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_iUnion, Set.mem_image, not_exists]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := 𝒰.covers y
      refine ⟨𝒰.idx y, ⟨y, ⟨x, hx⟩⟩, ?_, rfl⟩
      intro w heq
      have h := congrArg (𝒰.f (𝒰.idx y)).opensRange.ι heq
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h
      exact hy _ h
    · rintro ⟨i, y', hnot, rfl⟩ w hw
      have hw' : w ∈ f ⁻¹ᵁ (𝒰.f i).opensRange := by
        change f w ∈ (𝒰.f i).opensRange; rw [hw]; exact y'.2
      refine hnot ⟨w, hw'⟩ ((𝒰.f i).opensRange.ι.isOpenEmbedding.injective ?_)
      exact (Scheme.Hom.comp_apply (f ∣_ (𝒰.f i).opensRange) _ _).symm.trans
        (by rw [morphismRestrict_ι]; exact hw)
  rw [hcov]
  refine isCompact_iUnion fun i ↦ ?_
  let U := (𝒰.f i).opensRange
  have : IsAffine U.toScheme := isAffineOpen_opensRange (𝒰.f i)
  let e : U.toScheme ≅ Spec Γ(U.toScheme, ⊤) := U.toScheme.isoSpec
  have hcl : IsClosedImmersion (f ∣_ U ≫ e.hom) :=
    (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) (f ∣_ U) e.hom).mpr
      inferInstance
  have hfp : LocallyOfFinitePresentation (f ∣_ U ≫ e.hom) := locallyOfFinitePresentation_comp _ _
  have hcomp : IsCompact (Set.range (f ∣_ U ≫ e.hom))ᶜ :=
    @isCompact_compl_range_of_isClosedImmersion_spec _ _ (f ∣_ U ≫ e.hom) hcl hfp
  have hpre : (Set.range (f ∣_ U))ᶜ = e.inv '' (Set.range (f ∣_ U ≫ e.hom))ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_image, not_exists]
    refine ⟨fun hz ↦ ⟨e.hom z, fun w hw ↦ hz w (e.hom.homeomorph.injective
      (by simpa [Scheme.Hom.comp_apply] using hw)),
      by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩ w hw
    exact hu w (by rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl)
  rw [hpre]
  exact (hcomp.image e.inv.continuous).image U.ι.continuous

section LimitDescent

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
  {c : Cone D} (hc : IsLimit c)
include hc

/-- **Affine smooth descent**: if an affine morphism `p : Y ⟶ D.obj i₀` of finite presentation
becomes `Smooth` after base change to the limit `c.pt`, then it is already `Smooth` after base
change to some finite stage `D.obj j`. -/
theorem exists_smooth_pullback_of_isAffine [∀ i : I, IsAffine (D.obj i)]
    {i₀ : I} {Y : Scheme.{u}} [IsAffine Y] (p : Y ⟶ D.obj i₀)
    [LocallyOfFinitePresentation p] [Smooth (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (u : j ⟶ i₀), Smooth (pullback.snd p (D.map u)) := by
  have : IsAffine (((Functor.const I).obj c.pt).obj i₀) := Scheme.isAffine_of_isLimit c hc
  have : IsAffineHom (pullback.snd p (c.π.app i₀)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p _) (isAffineHom_of_isAffine p)
  have : IsAffine (pullback p (c.π.app i₀)) := isAffine_of_isAffineHom (pullback.snd p _)
  obtain ⟨k, Zk, hZk, fk, hfk, g, hsq⟩ :=
    Functor.exists_isPullback_of_hasRingHomProperty_of_isAffine D c hc @Smooth (Q := @RingHom.Smooth)
      (pullback.snd p (c.π.app i₀)) inferInstance
  let l := IsCofiltered.min i₀ k
  let li₀ : l ⟶ i₀ := IsCofiltered.minToLeft i₀ k
  let lk : l ⟶ k := IsCofiltered.minToRight i₀ k
  let pl : pullback (D.map li₀) p ⟶ D.obj l := pullback.fst _ _
  let ql : pullback (D.map lk) fk ⟶ D.obj l := pullback.fst _ _
  let a : pullback (c.π.app l) pl ≅ pullback (c.π.app l) ql :=
    c.pullbackOverIso li₀ p ≪≫ pullbackSymmetry (c.π.app i₀) p ≪≫
      hsq.flip.isoPullback ≪≫ (c.pullbackOverIso lk fk).symm
  obtain ⟨j, t, e, he₁, -⟩ := hc.exists_iso_pullback_of_iso a (by simp [a, pl, ql])
  have hsm : Smooth (pullback.fst (D.map t) pl) := by rw [← he₁]; infer_instance
  let ψ : pullback p (D.map (t ≫ li₀)) ≅ pullback (D.map t) pl :=
    pullbackSymmetry p (D.map (t ≫ li₀)) ≪≫ pullback.congrHom (D.map_comp t li₀) rfl ≪≫
      (pullbackRightPullbackFstIso (D.map li₀) p (D.map t)).symm
  have hψ : ψ.hom ≫ pullback.fst (D.map t) pl = pullback.snd p (D.map (t ≫ li₀)) := by simp [ψ, pl]
  exact ⟨j, t ≫ li₀, hψ ▸ inferInstance⟩

/-- **Global smooth descent** (EGA IV §17.7.8): if a locally finitely presented, quasi-compact,
quasi-separated morphism `p : Y ⟶ D.obj i₀` over a cofiltered limit of affine schemes becomes
`Smooth` over `c.pt`, then its base change is already `Smooth` over some finite stage `D.obj j`. -/
theorem exists_smooth_pullback_of_isLimit [∀ i : I, IsAffine (D.obj i)]
    {i₀ : I} {Y : Scheme.{u}} (p : Y ⟶ D.obj i₀)
    [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
    [Smooth (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (u : j ⟶ i₀), Smooth (pullback.snd p (D.map u)) := by
  classical
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  let 𝒰 := Y.affineCover.finiteSubcover
  have : ∀ a : 𝒰.I₀, IsAffine (𝒰.X a) := fun a ↦ inferInstanceAs (IsAffine (Spec _))
  have hsm_a (a : 𝒰.I₀) : Smooth (pullback.snd (𝒰.f a ≫ p) (c.π.app i₀)) := by
    let m := pullback.map (𝒰.f a ≫ p) (c.π.app i₀) p (c.π.app i₀) (𝒰.f a) (𝟙 _) (𝟙 _)
      (by simp) (by simp)
    have hm : IsPullback (pullback.fst (𝒰.f a ≫ p) (c.π.app i₀)) m (𝒰.f a)
        (pullback.fst p (c.π.app i₀)) :=
      IsPullback.of_bot (by simpa [m] using IsPullback.of_hasPullback (𝒰.f a ≫ p) (c.π.app i₀))
        (by simp [m]) (IsPullback.of_hasPullback p (c.π.app i₀))
    have : IsOpenImmersion m := MorphismProperty.of_isPullback hm inferInstance
    have hcomp : m ≫ pullback.snd p (c.π.app i₀) = pullback.snd (𝒰.f a ≫ p) (c.π.app i₀) := by
      simp [m]
    exact hcomp ▸ inferInstance
  choose ja ua hua using fun a : 𝒰.I₀ ↦
    have := hsm_a a
    exists_smooth_pullback_of_isAffine hc (𝒰.f a ≫ p)
  cases nonempty_fintype 𝒰.I₀
  let O : Finset I := insert i₀ (Finset.univ.image ja)
  obtain ⟨k, fk, hfk⟩ := IsCofiltered.inf_exists O
    (Finset.univ.image fun a : 𝒰.I₀ ↦
      ⟨ja a, i₀, Finset.mem_insert_of_mem (Finset.mem_image_of_mem ja (Finset.mem_univ a)),
        Finset.mem_insert_self i₀ _, ua a⟩)
  let v : k ⟶ i₀ := fk (Finset.mem_insert_self i₀ _)
  have hv (a : 𝒰.I₀) :
      fk (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ja (Finset.mem_univ a))) ≫ ua a = v :=
    hfk _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hsm_v (a : 𝒰.I₀) : Smooth (pullback.snd (𝒰.f a ≫ p) (D.map v)) := by
    have := hua a
    let fa := fk (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ja (Finset.mem_univ a)))
    let e : pullback (𝒰.f a ≫ p) (D.map v) ≅
        pullback (pullback.snd (𝒰.f a ≫ p) (D.map (ua a))) (D.map fa) :=
      pullback.congrHom rfl (by rw [← hv a, D.map_comp]) ≪≫
        (pullbackLeftPullbackSndIso (𝒰.f a ≫ p) (D.map (ua a)) (D.map fa)).symm
    exact (show e.hom ≫ pullback.snd _ _ = pullback.snd (𝒰.f a ≫ p) (D.map v) by simp [e]) ▸
      inferInstance
  refine ⟨k, v, ?_⟩
  let 𝒲 : (pullback p (D.map v)).OpenCover := 𝒰.pullback₁ (pullback.fst p (D.map v))
  have h𝒲 (a : 𝒲.I₀) : Smooth (𝒲.f a ≫ pullback.snd p (D.map v)) := by
    have := hsm_v a
    have sq : IsPullback (pullback.snd (pullback.fst p (D.map v)) (𝒰.f a))
        (𝒲.f a ≫ pullback.snd p (D.map v)) (𝒰.f a ≫ p) (D.map v) :=
      (IsPullback.of_hasPullback (pullback.fst p (D.map v)) (𝒰.f a)).flip.paste_vert
        (IsPullback.of_hasPullback p (D.map v))
    have : Smooth (sq.isoPullback.hom ≫ pullback.snd (𝒰.f a ≫ p) (D.map v)) := inferInstance
    exact sq.isoPullback_hom_snd ▸ this
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  intro x _
  obtain ⟨y, hy⟩ := 𝒲.covers x
  have := h𝒲 (𝒲.idx x)
  have hy' : y ∈ (𝒲.f (𝒲.idx x) ≫ pullback.snd p (D.map v)).smoothLocus :=
    (Scheme.Hom.smoothLocus_eq_top _).ge trivial
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at hy'
  exact hy ▸ hy'

/-- **Global separatedness descent** (EGA IV §8.10.5): if a locally finitely presented,
quasi-compact, quasi-separated morphism `p : Y ⟶ D.obj i₀` becomes `IsSeparated` after base
change to `c.pt`, then its base change is already `IsSeparated` at some finite stage `D.obj j`. -/
theorem exists_isSeparated_pullback_of_isLimit
    {i₀ : I} {Y : Scheme.{u}} (p : Y ⟶ D.obj i₀)
    [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
    [IsSeparated (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (u : j ⟶ i₀), IsSeparated (pullback.snd p (D.map u)) := by
  let q : pullback p p ⟶ D.obj i₀ := pullback.fst p p ≫ p
  let Δ₀ : Y ⟶ pullback p p := pullback.diagonal p
  have hΔ₀ : Δ₀ ≫ q = p := by simp [q, Δ₀]
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated p
  have : CompactSpace ↑(pullback p p) := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace ↑(pullback p p) := quasiSeparatedSpace_of_quasiSeparated q
  have : LocallyOfFinitePresentation Δ₀ := by
    have : LocallyOfFinitePresentation (Δ₀ ≫ pullback.fst p p) := by simp [Δ₀]; infer_instance
    exact locallyOfFinitePresentation_of_comp Δ₀ (pullback.fst p p)
  have : QuasiCompact Δ₀ := inferInstance
  let φ {T : Scheme.{u}} (t : T ⟶ D.obj i₀) : pullback t p ⟶ pullback t q :=
    pullback.map t p t q (𝟙 T) Δ₀ (𝟙 _) (by simp) (by simp [hΔ₀])
  have hsq {T : Scheme.{u}} (t : T ⟶ D.obj i₀) :
      IsPullback (φ t) (pullback.snd t p) (pullback.snd t q) Δ₀ := by
    refine IsPullback.of_right ?_ (by simp [φ]) (IsPullback.of_hasPullback t q)
    simpa [φ, hΔ₀] using IsPullback.of_hasPullback t p
  have hsep_iff {T : Scheme.{u}} (t : T ⟶ D.obj i₀) :
      IsClosedImmersion (φ t) ↔ IsSeparated (pullback.snd p t) := by
    rw [isSeparated_iff]
    let e₁ : pullback t p ≅ pullback p t := pullbackSymmetry t p
    let e₂ : pullback t q ≅ pullback (pullback.snd p t) (pullback.snd p t) :=
      pullbackSymmetry t q ≪≫ pullbackBaseChangeIso p p t
    have hcomm : φ t ≫ e₂.hom = e₁.hom ≫ pullback.diagonal (pullback.snd p t) := by
      apply pullback.hom_ext <;>
        · apply pullback.hom_ext <;> simp [φ, e₁, e₂, Δ₀, q]
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₂.hom,
      hcomm, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
  let 𝒰 := (D.obj i₀).affineCover
  let 𝒱 (a : 𝒰.I₀) := (pullback p (𝒰.f a)).affineCover
  let U₀ : (pullback p p).Opens := Scheme.Pullback.diagonalCoverDiagonalRange p 𝒰 𝒱
  have hU₀_closed : IsClosedImmersion (Δ₀ ∣_ U₀) :=
    isClosedImmersion_diagonal_restrict_diagonalCoverDiagonalRange p 𝒰 𝒱
  have hU₀_range : Set.range Δ₀ ⊆ U₀ :=
    Scheme.Pullback.range_diagonal_subset_diagonalCoverDiagonalRange p 𝒰 𝒱
  let ψ₀ : Y ⟶ U₀.toScheme := IsOpenImmersion.lift U₀.ι Δ₀ (by simpa [Scheme.Opens.range_ι])
  have hψ₀_closed : IsClosedImmersion ψ₀ := by
    have htop : Δ₀ ⁻¹ᵁ U₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ hU₀_range ⟨x, rfl⟩
    have : IsIso (Δ₀ ⁻¹ᵁ U₀).ι := by rw [htop, ← Scheme.topIso_hom]; infer_instance
    have heq : (Δ₀ ⁻¹ᵁ U₀).ι ≫ ψ₀ = Δ₀ ∣_ U₀ := by
      rw [← cancel_mono U₀.ι, Category.assoc, IsOpenImmersion.lift_fac, morphismRestrict_ι]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) _ ψ₀).mp
      (heq ▸ hU₀_closed)
  have hU_closed {T : Scheme.{u}} (t : T ⟶ D.obj i₀) :
      IsClosedImmersion (φ t ∣_ (pullback.snd t q ⁻¹ᵁ U₀)) := by
    set Ut := pullback.snd t q ⁻¹ᵁ U₀
    have hrange : Set.range (φ t) ⊆ Ut := by
      rintro _ ⟨x, rfl⟩
      change (pullback.snd t q) (φ t x) ∈ U₀
      rw [← Scheme.Hom.comp_apply, (hsq t).w, Scheme.Hom.comp_apply]; exact hU₀_range ⟨_, rfl⟩
    let ψt : pullback t p ⟶ Ut.toScheme :=
      IsOpenImmersion.lift Ut.ι (φ t) (by simpa [Scheme.Opens.range_ι])
    have hcomm : pullback.snd t p ≫ ψ₀ = ψt ≫ (pullback.snd t q ∣_ U₀) := by
      rw [← cancel_mono U₀.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
        morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc]; exact (hsq t).w.symm
    have hpb : IsPullback (pullback.snd t p) ψt ψ₀ (pullback.snd t q ∣_ U₀) :=
      IsPullback.of_bot (by simpa only [ψt, ψ₀, Ut, IsOpenImmersion.lift_fac] using (hsq t).flip)
        hcomm (isPullback_morphismRestrict (pullback.snd t q) U₀)
    have : IsClosedImmersion ψt := MorphismProperty.of_isPullback hpb hψ₀_closed
    have htop : φ t ⁻¹ᵁ Ut = ⊤ := eq_top_iff.mpr fun x _ ↦ hrange ⟨x, rfl⟩
    have : IsIso (φ t ⁻¹ᵁ Ut).ι := by rw [htop, ← Scheme.topIso_hom]; infer_instance
    have heq : (φ t ⁻¹ᵁ Ut).ι ≫ ψt = φ t ∣_ Ut := by
      rw [← cancel_mono Ut.ι, Category.assoc, IsOpenImmersion.lift_fac, morphismRestrict_ι]
    exact heq ▸ inferInstance
  let Dp := D.pullbackOver p; let Dq := D.pullbackOver q
  let cp := c.pullbackOver p; let cq := c.pullbackOver q
  let φLim := φ (c.π.app i₀)
  let φB (j : Over i₀) : Dp.obj j ⟶ Dq.obj j := φ (D.map j.hom)
  have π_φB (j : Over i₀) : cp.π.app j ≫ φB j = φLim ≫ cq.π.app j := by
    apply pullback.hom_ext <;> simp [φB, φLim, φ, cp, cq]
  have map_φB {j k : Over i₀} (f : j ⟶ k) : Dp.map f ≫ φB k = φB j ≫ Dq.map f := by
    apply pullback.hom_ext <;> simp [φB, φ, Dp, Dq]
  have := isAffineHom_π_app D c hc i₀
  have : CompactSpace cq.pt := QuasiCompact.compactSpace_of_compactSpace (pullback.snd _ q)
  have : IsClosedImmersion φLim := (hsep_iff (c.π.app i₀)).mpr inferInstance
  have : LocallyOfFinitePresentation φLim :=
    MorphismProperty.of_isPullback (hsq (c.π.app i₀)).flip inferInstance
  let VLim : cq.pt.Opens := ⟨(Set.range φLim)ᶜ, φLim.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨k, Vk, hVk_cpt, hVk_eq⟩ := exists_preimage_eq Dq cq (hc.pullbackOver q) VLim
    (isCompact_compl_range_of_isClosedImmersion φLim)
  have : QuasiCompact (φB k) := MorphismProperty.of_isPullback (hsq (D.map k.hom)).flip inferInstance
  have hφVk_bot : cp.π.app k ⁻¹ᵁ (φB k ⁻¹ᵁ Vk) ≤ cp.π.app k ⁻¹ᵁ (⊥ : (Dp.obj k).Opens) := by
    rw [← Scheme.Hom.comp_preimage, π_φB, Scheme.Hom.comp_preimage, hVk_eq]
    exact fun x hx ↦ hx ⟨x, rfl⟩
  obtain ⟨l, flk, hl⟩ := exists_map_preimage_le_map_preimage Dp cp (hc.pullbackOver p)
    (QuasiCompact.isCompact_preimage (f := φB k) _ Vk.isOpen hVk_cpt) hφVk_bot
  let Vl : (Dq.obj l).Opens := Dq.map flk ⁻¹ᵁ Vk
  have hφVl_bot : φB l ⁻¹ᵁ Vl = ⊥ := by
    rw [← Scheme.Hom.comp_preimage, ← map_φB, Scheme.Hom.comp_preimage]
    exact le_bot_iff.mp (hl.trans (by simp))
  have hVl_eq : cq.π.app l ⁻¹ᵁ Vl = VLim := by rw [← Scheme.Hom.comp_preimage, cq.w flk, hVk_eq]
  let Ul : (Dq.obj l).Opens := pullback.snd (D.map l.hom) q ⁻¹ᵁ U₀
  have hUV_top : cq.π.app l ⁻¹ᵁ (Ul ⊔ Vl) = ⊤ := by
    rw [eq_top_iff]; intro z _
    by_cases hz : z ∈ Set.range φLim
    · obtain ⟨x, rfl⟩ := hz
      left
      change (cq.π.app l ≫ pullback.snd (D.map l.hom) q) (φLim x) ∈ U₀
      rw [Cone.pullbackOver_π_app_snd, ← Scheme.Hom.comp_apply, (hsq (c.π.app i₀)).w,
        Scheme.Hom.comp_apply]
      exact hU₀_range ⟨_, rfl⟩
    · right; change z ∈ cq.π.app l ⁻¹ᵁ Vl; rwa [hVl_eq]
  obtain ⟨m, fml, hm⟩ := exists_map_eq_top Dq cq (hc.pullbackOver q) (Ul ⊔ Vl) hUV_top
  let Um : (Dq.obj m).Opens := pullback.snd (D.map m.hom) q ⁻¹ᵁ U₀
  let Vm : (Dq.obj m).Opens := Dq.map fml ⁻¹ᵁ Vl
  have hUmVm_top : Um ⊔ Vm = ⊤ := by
    have hUm_eq : Dq.map fml ⁻¹ᵁ Ul = Um := by
      rw [← Scheme.Hom.comp_preimage, Functor.pullbackOver_map_snd]
    ext x; simpa [← hUm_eq, Vm] using SetLike.ext_iff.mp hm x
  have hφVm_bot : φB m ⁻¹ᵁ Vm = ⊥ := by
    rw [← Scheme.Hom.comp_preimage, ← map_φB, Scheme.Hom.comp_preimage, hφVl_bot]; simp
  have hVm_closed : IsClosedImmersion (φB m ∣_ Vm) := by
    have : IsEmpty (φB m ⁻¹ᵁ Vm).toScheme := ⟨fun x ↦ (SetLike.ext_iff.mp hφVm_bot x.1).mp x.2⟩
    infer_instance
  have hφm_closed : IsClosedImmersion (φB m) := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (fun b : Bool ↦ cond b Um Vm) ?_ (Bool.rec hVm_closed (hU_closed (D.map m.hom)))
    rw [eq_top_iff, ← hUmVm_top]
    exact sup_le (le_iSup (fun b : Bool ↦ cond b Um Vm) true)
      (le_iSup (fun b : Bool ↦ cond b Um Vm) false)
  exact ⟨m.left, m.hom, (hsep_iff (D.map m.hom)).mp hφm_closed⟩

end LimitDescent

end Lib.AlgebraicGeometry.Neron.Existence
