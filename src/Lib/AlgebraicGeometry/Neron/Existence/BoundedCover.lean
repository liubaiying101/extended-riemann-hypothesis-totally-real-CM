module

public import Lib.AlgebraicGeometry.Neron.Existence.BoundedCoverModel
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Blowup.CartierSeparation
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Etale.IndEtale
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Bounded Flat Cover of an Abelian Variety over a Henselian DVR

Blows up `I_Z ⊔ fY^*(𝔪_R^c)` on `ProperBoundedCoverData R K A`, separates `R`-sections from
the boundary in `ℬ \ V(D'₁)`, and takes the flat scheme-theoretic closure of the generic fibre
to obtain a flat, separated, finite-type `R`-scheme `X` (immersed in the proper `R`-scheme `ℬ`)
whose generic fibre is `U ⊆ A` and whose `R`-sections cover `A(K)` via translates.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-- A flat, separated, finite-type `R`-scheme `X` (immersed in a proper `R`-scheme `B`) whose
generic fibre is identified with a nonempty open `U ⊆ A`, together with finitely many `K`-point
translates `a : Fin r → A(K)` covering `A` such that every `K`-point of `A` translates into `U`
and extends to an `R`-section of `X`. -/
structure BoundedCoverData (R K : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  X : Scheme.{u}
  fX : X ⟶ Spec (.of R)
  flat_fX : Flat fX
  separated_fX : IsSeparated fX
  locallyOfFiniteType_fX : LocallyOfFiniteType fX
  quasiCompact_fX : QuasiCompact fX
  B : Scheme.{u}
  fB : B ⟶ Spec (.of R)
  proper_fB : IsProper fB
  jXB : X ⟶ B
  immersion_jXB : IsImmersion jXB
  jXB_fB : jXB ≫ fB = fX
  U : A.toScheme.Opens
  nonempty_U : Nonempty U
  openIso : TauCeti.genericFiber R K fX ≅ Over.mk (U.ι ≫ A.toOver.hom)
  r : ℕ
  a : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
  cover : (⨆ i : Fin r, (TauCeti.leftTranslation (a i)).inv.left ⁻¹ᵁ U) = ⊤
  section_lift : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
    ∃ (i : Fin r) (s : Spec (.of R) ⟶ X), s ≫ fX = 𝟙 (Spec (.of R)) ∧
      ∃ sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K fX).left,
        sK ≫ TauCeti.genericFiberι R K fX = Spec.algebraMap R K ≫ s ∧
        sK ≫ openIso.hom.left ≫ U.ι = x.left ≫ (TauCeti.leftTranslation (a i)).inv.left

private lemma mem_support_maximalIdealPowSheaf_eq_closedPoint {R : Type u} [CommRing R]
    [IsLocalRing R] (c : ℕ) {z : Spec (.of R)}
    (hz : z ∈ (maximalIdealPowSheaf R c).support) : z = closedPoint R := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (Set.mem_univ _),
    maximalIdealPowSheaf, Scheme.IdealSheafData.equivOfIsAffine_symm_apply, Spec_zeroLocus,
    Scheme.IdealSheafData.ofIdealTop_ideal,
    show (homOfLE _ : (⟨⊤, isAffineOpen_top _⟩ : (Spec (.of R)).affineOpens).val ⟶ ⊤) = 𝟙 _ from rfl,
    op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at hz
  have hsub : maximalIdeal R ^ c ≤ z.asIdeal :=
    fun a ha ↦ hz (Set.mem_preimage.mpr (Ideal.mem_map_of_mem _ ha))
  apply PrimeSpectrum.ext
  refine le_antisymm (le_maximalIdeal z.isPrime.ne_top) fun a ha ↦ ?_
  rcases Nat.eq_zero_or_pos c with rfl | _
  · exact False.elim (z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hsub (by simp)) isUnit_one))
  · exact z.isPrime.mem_of_pow_mem c (hsub (Ideal.pow_mem_pow ha c))

private lemma isEffectiveCartier_of_genericPoint_notMem_support {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] (J : (Spec (.of R)).IdealSheafData)
    (hgen : genericPoint (Spec (.of R)) ∉ J.support) : J.IsEffectiveCartier := by
  let J₀ : Ideal R := (J.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of R)).inv.hom
  have hJtop : J.ideal ⟨⊤, isAffineOpen_top _⟩ = J₀.map (Scheme.ΓSpecIso (.of R)).inv.hom :=
    (Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2 _).symm
  have hJ : J = Scheme.IdealSheafData.ofIdealTop (J₀.map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
    apply Scheme.IdealSheafData.ext_of_isAffine; simp only [Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [show (homOfLE _ : (⟨⊤, isAffineOpen_top _⟩ : (Spec (.of R)).affineOpens).val ⟶ ⊤) = 𝟙 _ from rfl,
      op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id, ← hJtop]
  have hne : J₀ ≠ ⊥ := fun hbot ↦ hgen <| by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (Set.mem_univ _),
      hJtop, hbot, Ideal.map_bot, Scheme.mem_zeroLocus_iff]
    intro f hf; rw [SetLike.mem_coe, Ideal.mem_bot] at hf; subst hf
    simp only [Scheme.basicOpen_zero]; exact fun h ↦ h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hπ
  rw [hJ, hk, Ideal.map_span, Set.image_singleton]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
    (IsSMulRegular.of_ne_zero (pow_ne_zero k hπ.ne_zero))

private def flatClosureGenericIso {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {𝒳 : Scheme.{u}} (f𝒳 : 𝒳 ⟶ Spec (.of R))
    [QuasiCompact (TauCeti.genericFiberι R K f𝒳)] :
    TauCeti.genericFiber R K ((TauCeti.genericFiberι R K f𝒳).imageι ≫ f𝒳) ≅ TauCeti.genericFiber R K f𝒳 :=
  let q𝒳 := TauCeti.genericFiberι R K f𝒳; let q_flat := TauCeti.genericFiberι R K (q𝒳.imageι ≫ f𝒳)
  let to_flat_K := pullback.lift q𝒳.toImage (TauCeti.genericFiber R K f𝒳).hom (by
    dsimp only [Over.mk_hom]; rw [← Category.assoc, q𝒳.toImage_imageι, TauCeti.genericFiberι_toBase, TauCeti.genericFiber_hom])
  let from_flat_K := pullback.lift (q_flat ≫ q𝒳.imageι) (TauCeti.genericFiber R K (q𝒳.imageι ≫ f𝒳)).hom (by
    dsimp only [Over.mk_hom]; rw [Category.assoc, TauCeti.genericFiberι_toBase, TauCeti.genericFiber_hom])
  have : IsOpenImmersion q𝒳 := TauCeti.isOpenImmersion_genericFiberι R K f𝒳
  have : IsOpenImmersion q_flat := TauCeti.isOpenImmersion_genericFiberι R K (q𝒳.imageι ≫ f𝒳)
  { hom := Over.homMk from_flat_K (pullback.lift_snd _ _ _), inv := Over.homMk to_flat_K (pullback.lift_snd _ _ _)
    hom_inv_id := by
      ext1; simp only [Over.comp_left, Over.id_left, Over.homMk_left]
      rw [← cancel_mono q_flat, ← cancel_mono q𝒳.imageι, Category.assoc, Category.assoc, Category.id_comp, ← Category.assoc to_flat_K,
        show to_flat_K ≫ q_flat = q𝒳.toImage from pullback.lift_fst _ _ _, q𝒳.toImage_imageι,
        show from_flat_K ≫ q𝒳 = q_flat ≫ q𝒳.imageι from pullback.lift_fst _ _ _]
    inv_hom_id := by
      ext1; simp only [Over.comp_left, Over.id_left, Over.homMk_left]
      rw [← cancel_mono q𝒳, Category.assoc, Category.id_comp, show from_flat_K ≫ q𝒳 = q_flat ≫ q𝒳.imageι from pullback.lift_fst _ _ _,
        ← Category.assoc to_flat_K, show to_flat_K ≫ q_flat = q𝒳.toImage from pullback.lift_fst _ _ _, q𝒳.toImage_imageι] }

private lemma flatClosureGenericIso_inv_comp {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {𝒳 : Scheme.{u}} (f𝒳 : 𝒳 ⟶ Spec (.of R))
    [QuasiCompact (TauCeti.genericFiberι R K f𝒳)] :
    (flatClosureGenericIso f𝒳).inv.left ≫ TauCeti.genericFiberι R K ((TauCeti.genericFiberι R K f𝒳).imageι ≫ f𝒳) =
      (TauCeti.genericFiberι R K f𝒳).toImage := by
  dsimp only [flatClosureGenericIso, Over.homMk_left, TauCeti.genericFiberι]
  exact pullback.lift_fst _ _ _

private lemma exists_flat_section_lift {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {𝒳 : Scheme.{u}} (f𝒳 : 𝒳 ⟶ Spec (.of R))
    [QuasiCompact (TauCeti.genericFiberι R K f𝒳)] (s𝒳 : Spec (.of R) ⟶ 𝒳) (hs𝒳 : s𝒳 ≫ f𝒳 = 𝟙 (Spec (.of R)))
    (s𝒳_K : Spec (.of K) ⟶ (TauCeti.genericFiber R K f𝒳).left) (hs𝒳_K : s𝒳_K ≫ TauCeti.genericFiberι R K f𝒳 = Spec.algebraMap R K ≫ s𝒳) :
    ∃ s_flat : Spec (.of R) ⟶ (TauCeti.genericFiberι R K f𝒳).image,
      s_flat ≫ (TauCeti.genericFiberι R K f𝒳).imageι = s𝒳 ∧
      s_flat ≫ (TauCeti.genericFiberι R K f𝒳).imageι ≫ f𝒳 = 𝟙 (Spec (.of R)) ∧
      (s𝒳_K ≫ (flatClosureGenericIso f𝒳).inv.left) ≫
        TauCeti.genericFiberι R K ((TauCeti.genericFiberι R K f𝒳).imageι ≫ f𝒳) = Spec.algebraMap R K ≫ s_flat := by
  let q𝒳 := TauCeti.genericFiberι R K f𝒳
  have hdom : IsSchemeTheoreticallyDominant (Spec.algebraMap R K) := by
    rw [isSchemeTheoreticallyDominant_SpecMap_iff, CommRingCat.hom_ofHom]; exact IsFractionRing.injective R K
  have hker_le : q𝒳.imageι.ker ≤ s𝒳.ker := by
    refine (Scheme.IdealSheafData.comap_le_ker_iff_of_isSchemeTheoreticallyDominant q𝒳.imageι.ker (Spec.algebraMap R K)
      (by rw [Category.comp_id, ← hs𝒳_K, Category.assoc, q𝒳.toImage_imageι] :
        ((s𝒳_K ≫ q𝒳.toImage) ≫ q𝒳.imageι) ≫ 𝟙 𝒳 = Spec.algebraMap R K ≫ s𝒳)).mp ?_
    rw [Scheme.IdealSheafData.comap_id, ← Scheme.IdealSheafData.map_ker]
    exact (Scheme.IdealSheafData.map_bot (f := q𝒳.imageι)).symm.trans_le (Scheme.IdealSheafData.map_mono q𝒳.imageι bot_le)
  let s_flat := IsClosedImmersion.lift q𝒳.imageι s𝒳 hker_le
  have hs_flat : s_flat ≫ q𝒳.imageι = s𝒳 := IsClosedImmersion.lift_fac _ _ _
  refine ⟨s_flat, hs_flat, by rw [← Category.assoc, hs_flat, hs𝒳], ?_⟩
  rw [← cancel_mono q𝒳.imageι, Category.assoc s𝒳_K, flatClosureGenericIso_inv_comp,
    Category.assoc, q𝒳.toImage_imageι, hs𝒳_K, Category.assoc, hs_flat]

private lemma disjoint_Vgen_sup_support {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ) :
    Disjoint ((fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange : Y.Opens) : Set Y)
      ((D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).support : Set Y) := by
  have hdisj : Disjoint ((fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange : Y.Opens) : Set Y)
      (((maximalIdealPowSheaf R c).comap fY).support : Set Y) := by
    rw [Set.disjoint_left]; intro y hyV hyD₂; rw [Scheme.IdealSheafData.support_comap] at hyD₂
    have hcl := mem_support_maximalIdealPowSheaf_eq_closedPoint c hyD₂
    have hy' : fY y ∈ (Spec.algebraMap R K).opensRange := hyV; rw [mem_opensRange_specAlgebraMap_iff R K] at hy'; exact hy' hcl
  exact hdisj.mono_right (by rw [Scheme.IdealSheafData.support_sup]; exact inf_le_right)

private lemma eq_of_comp_blowupToBase_eq_in_Vgen {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ)
    {Z : Scheme.{u}} {u v : Z ⟶ (D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).blowup}
    (hu : ∀ z : Z, (D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).blowupToBase (u z) ∈ fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange)
    (hv : ∀ z : Z, (D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).blowupToBase (v z) ∈ fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange)
    (h : u ≫ (D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).blowupToBase = v ≫ (D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).blowupToBase) :
    u = v := by
  let D₂ := (maximalIdealPowSheaf R c).comap fY; let p := (D₁ ⊔ D₂).blowupToBase; let Vgen := fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange
  have : IsIso (p ∣_ Vgen) := (D₁ ⊔ D₂).isIso_blowupToBase_restrict_of_disjoint_support (disjoint_Vgen_sup_support (K := K) fY D₁ c)
  have hu' : Set.range u ⊆ Set.range (p ⁻¹ᵁ Vgen).ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hu z
  have hv' : Set.range v ⊆ Set.range (p ⁻¹ᵁ Vgen).ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hv z
  have hlift : IsOpenImmersion.lift (p ⁻¹ᵁ Vgen).ι u hu' = IsOpenImmersion.lift (p ⁻¹ᵁ Vgen).ι v hv' := by
    rw [← cancel_mono (p ∣_ Vgen), ← cancel_mono Vgen.ι, Category.assoc, morphismRestrict_ι,
      Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, h]
  rw [← IsOpenImmersion.lift_fac (p ⁻¹ᵁ Vgen).ι u hu', ← IsOpenImmersion.lift_fac (p ⁻¹ᵁ Vgen).ι v hv', hlift]

private def blowupOpenToGeneric {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ) :
    let D₂ := (maximalIdealPowSheaf R c).comap fY; let 𝒳open := supportCompl (D₁.blowupSupResidualLeft D₂)
    TauCeti.genericFiber R K (𝒳open.ι ≫ (D₁ ⊔ D₂).blowupToBase ≫ fY) ⟶ TauCeti.genericFiber R K ((supportCompl D₁).ι ≫ fY) := by
  intro D₂ 𝒳open
  let D'₁ := D₁.blowupSupResidualLeft D₂; let p := (D₁ ⊔ D₂).blowupToBase
  let f𝒳 := 𝒳open.ι ≫ p ≫ fY; let q𝒳 := TauCeti.genericFiberι R K f𝒳
  have hdisj := disjoint_Vgen_sup_support (K := K) fY D₁ c
  have hq𝒳_U₀ : ∀ w, p (𝒳open.ι (q𝒳 w)) ∈ supportCompl D₁ := fun w hmem ↦ by
    have hnotF : 𝒳open.ι (q𝒳 w) ∉ ((D₁ ⊔ D₂).comap p).support := by
      rw [Scheme.IdealSheafData.support_comap]; refine Set.disjoint_left.mp hdisj ?_
      change (q𝒳 ≫ f𝒳) w ∈ (Spec.algebraMap R K).opensRange; rw [TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
    have hnotMul : 𝒳open.ι (q𝒳 w) ∉ (((D₁ ⊔ D₂).comap p) * D'₁).support := by
      rw [Scheme.IdealSheafData.support_mul]; exact fun h ↦ h.elim hnotF (q𝒳 w).property
    have hfac : ((D₁ ⊔ D₂).comap p) * D'₁ = D₁.comap p := by
      rw [Scheme.IdealSheafData.comap_sup]; exact D₁.comap_blowupToBase_sup_mul_blowupSupResidualLeft D₂
    rw [hfac, Scheme.IdealSheafData.support_comap] at hnotMul; exact hnotMul hmem
  have hrange : Set.range (q𝒳 ≫ 𝒳open.ι ≫ p) ⊆ Set.range (supportCompl D₁).ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact hq𝒳_U₀ w
  let lift_U₀ := IsOpenImmersion.lift (supportCompl D₁).ι (q𝒳 ≫ 𝒳open.ι ≫ p) hrange
  have hlift_U₀ : lift_U₀ ≫ (supportCompl D₁).ι = q𝒳 ≫ 𝒳open.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
  exact Over.homMk (pullback.lift lift_U₀ (TauCeti.genericFiber R K f𝒳).hom (calc
    lift_U₀ ≫ (Over.mk ((supportCompl D₁).ι ≫ fY)).hom = (lift_U₀ ≫ (supportCompl D₁).ι) ≫ fY := (Category.assoc _ _ _).symm
    _ = q𝒳 ≫ f𝒳 := by rw [hlift_U₀, Category.assoc, Category.assoc]
    _ = _ := TauCeti.genericFiberι_toBase R K f𝒳)) (pullback.lift_snd _ _ _)

private def blowupOpenFromGeneric {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ) :
    let D₂ := (maximalIdealPowSheaf R c).comap fY; let 𝒳open := supportCompl (D₁.blowupSupResidualLeft D₂)
    TauCeti.genericFiber R K ((supportCompl D₁).ι ≫ fY) ⟶ TauCeti.genericFiber R K (𝒳open.ι ≫ (D₁ ⊔ D₂).blowupToBase ≫ fY) := by
  intro D₂ 𝒳open
  let D'₁ := D₁.blowupSupResidualLeft D₂; let p := (D₁ ⊔ D₂).blowupToBase
  let fU₀ := (supportCompl D₁).ι ≫ fY; let qU₀ := TauCeti.genericFiberι R K fU₀; let Vgen := fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange
  have : IsIso (p ∣_ Vgen) := (D₁ ⊔ D₂).isIso_blowupToBase_restrict_of_disjoint_support (disjoint_Vgen_sup_support (K := K) fY D₁ c)
  have hrangeV : Set.range (qU₀ ≫ (supportCompl D₁).ι) ⊆ Set.range Vgen.ι := by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
    change (qU₀ ≫ fU₀) z ∈ (Spec.algebraMap R K).opensRange; rw [TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
  let gV := IsOpenImmersion.lift Vgen.ι (qU₀ ≫ (supportCompl D₁).ι) hrangeV
  have hgV : gV ≫ Vgen.ι = qU₀ ≫ (supportCompl D₁).ι := IsOpenImmersion.lift_fac _ _ _
  let gℬ := gV ≫ inv (p ∣_ Vgen) ≫ (p ⁻¹ᵁ Vgen).ι
  have hgℬ_p : gℬ ≫ p = qU₀ ≫ (supportCompl D₁).ι := by
    dsimp only [gℬ]; rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc (inv (p ∣_ Vgen)),
      IsIso.inv_hom_id, Category.id_comp, hgV]
  have hrange𝒳 : Set.range gℬ ⊆ Set.range 𝒳open.ι := by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; intro hmem
    have hle : D₁.comap p ≤ D'₁ := (D₁.comap_blowupToBase_sup_mul_blowupSupResidualLeft D₂) ▸ mul_le_of_le_one_left bot_le le_top
    have hz1 := Scheme.IdealSheafData.support_antitone hle hmem; rw [Scheme.IdealSheafData.support_comap] at hz1
    change p (gℬ z) ∈ (D₁.support : Set Y) at hz1
    rw [← Scheme.Hom.comp_apply, hgℬ_p, Scheme.Hom.comp_apply] at hz1; exact (qU₀ z).property hz1
  let lift_𝒳 := IsOpenImmersion.lift 𝒳open.ι gℬ hrange𝒳
  have hlift_𝒳 : lift_𝒳 ≫ 𝒳open.ι = gℬ := IsOpenImmersion.lift_fac _ _ _
  exact Over.homMk (pullback.lift lift_𝒳 (TauCeti.genericFiber R K fU₀).hom (calc
    lift_𝒳 ≫ (Over.mk (𝒳open.ι ≫ p ≫ fY)).hom = (lift_𝒳 ≫ 𝒳open.ι) ≫ p ≫ fY := (Category.assoc _ _ _).symm
    _ = (gℬ ≫ p) ≫ fY := by rw [hlift_𝒳, ← Category.assoc]
    _ = qU₀ ≫ fU₀ := by rw [hgℬ_p, Category.assoc]
    _ = _ := TauCeti.genericFiberι_toBase R K fU₀)) (pullback.lift_snd _ _ _)

private lemma blowupOpenToGeneric_comp {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ) :
    let D₂ := (maximalIdealPowSheaf R c).comap fY; let p := (D₁ ⊔ D₂).blowupToBase; let 𝒳open := supportCompl (D₁.blowupSupResidualLeft D₂)
    (blowupOpenToGeneric fY D₁ c).left ≫ TauCeti.genericFiberι R K ((supportCompl D₁).ι ≫ fY) ≫ (supportCompl D₁).ι =
      TauCeti.genericFiberι R K (𝒳open.ι ≫ p ≫ fY) ≫ 𝒳open.ι ≫ p := by
  dsimp only [blowupOpenToGeneric, Over.homMk_left]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (IsOpenImmersion.lift_fac _ _ _)

private lemma blowupOpenFromGeneric_comp {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ) :
    let D₂ := (maximalIdealPowSheaf R c).comap fY; let p := (D₁ ⊔ D₂).blowupToBase; let 𝒳open := supportCompl (D₁.blowupSupResidualLeft D₂)
    (blowupOpenFromGeneric fY D₁ c).left ≫ TauCeti.genericFiberι R K (𝒳open.ι ≫ p ≫ fY) ≫ 𝒳open.ι ≫ p =
      TauCeti.genericFiberι R K ((supportCompl D₁).ι ≫ fY) ≫ (supportCompl D₁).ι := by
  let Vgen := fY ⁻¹ᵁ (Spec.algebraMap R K).opensRange
  have : IsIso ((D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).blowupToBase ∣_ Vgen) :=
    (D₁ ⊔ (maximalIdealPowSheaf R c).comap fY).isIso_blowupToBase_restrict_of_disjoint_support
      (disjoint_Vgen_sup_support (K := K) fY D₁ c)
  dsimp only [blowupOpenFromGeneric, Over.homMk_left]
  refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_
  rw [← Category.assoc]; refine (congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _)).trans ?_
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc (inv (_ ∣_ _)), IsIso.inv_hom_id, Category.id_comp]
  exact IsOpenImmersion.lift_fac _ _ _

private def blowupOpenGenericIso {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ) :
    let D₂ := (maximalIdealPowSheaf R c).comap fY; let 𝒳open := supportCompl (D₁.blowupSupResidualLeft D₂)
    TauCeti.genericFiber R K (𝒳open.ι ≫ (D₁ ⊔ D₂).blowupToBase ≫ fY) ≅ TauCeti.genericFiber R K ((supportCompl D₁).ι ≫ fY) := by
  intro D₂ 𝒳open
  let p := (D₁ ⊔ D₂).blowupToBase; let f𝒳 := 𝒳open.ι ≫ p ≫ fY
  have hhh := blowupOpenToGeneric_comp (K := K) fY D₁ c; have hinv := blowupOpenFromGeneric_comp (K := K) fY D₁ c
  dsimp only [TauCeti.genericFiberι] at hhh hinv
  have hmain : (blowupOpenToGeneric fY D₁ c).left ≫ (blowupOpenFromGeneric fY D₁ c).left ≫
      pullback.fst (𝒳open.ι ≫ p ≫ fY) (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ 𝒳open.ι ≫ p =
      pullback.fst (𝒳open.ι ≫ p ≫ fY) (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ 𝒳open.ι ≫ p := by
    dsimp only [p, 𝒳open, D₂]; rw [hinv, hhh]
  exact
    { hom := blowupOpenToGeneric fY D₁ c, inv := blowupOpenFromGeneric fY D₁ c
      hom_inv_id := by
        ext1; apply pullback.hom_ext
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]; dsimp only [Over.mk_hom]
          rw [← cancel_mono 𝒳open.ι, Category.assoc]
          refine eq_of_comp_blowupToBase_eq_in_Vgen (K := K) fY D₁ c (fun w ↦ ?_) (fun w ↦ ?_)
            (by simpa only [Category.assoc] using hmain)
          · change fY (((blowupOpenToGeneric fY D₁ c).left ≫ (blowupOpenFromGeneric fY D₁ c).left ≫
              pullback.fst (𝒳open.ι ≫ p ≫ fY) (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ 𝒳open.ι ≫ p) w) ∈
              (Spec.algebraMap R K).opensRange
            rw [hmain]; change (TauCeti.genericFiberι R K f𝒳 ≫ f𝒳) w ∈ (Spec.algebraMap R K).opensRange
            rw [TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
          · change (TauCeti.genericFiberι R K f𝒳 ≫ f𝒳) w ∈ (Spec.algebraMap R K).opensRange
            rw [TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          change _ ≫ _ ≫ (TauCeti.genericFiber R K f𝒳).hom = _; rw [Over.w, Over.w]; rfl
      inv_hom_id := by
        ext1; apply pullback.hom_ext
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]; dsimp only [Over.mk_hom]
          rw [← cancel_mono (supportCompl D₁).ι, Category.assoc, Category.assoc, hhh, hinv]
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          change _ ≫ _ ≫ (TauCeti.genericFiber R K ((supportCompl D₁).ι ≫ fY)).hom = _; rw [Over.w, Over.w]; rfl }

private lemma exists_blowupOpen_section_lift {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) (D₁ : Y.IdealSheafData) (c : ℕ)
    (s : Spec (.of R) ⟶ Y) (hs_base : s ≫ fY = 𝟙 (Spec (.of R))) (hs_bd : maximalIdealPowSheaf R c ≤ D₁.comap s)
    (sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K ((supportCompl D₁).ι ≫ fY)).left)
    (hsK_Y : sK ≫ TauCeti.genericFiberι R K ((supportCompl D₁).ι ≫ fY) ≫ (supportCompl D₁).ι = Spec.algebraMap R K ≫ s) :
    let D₂ := (maximalIdealPowSheaf R c).comap fY; let 𝒳open := supportCompl (D₁.blowupSupResidualLeft D₂)
    ∃ s𝒳 : Spec (.of R) ⟶ 𝒳open.toScheme, s𝒳 ≫ 𝒳open.ι ≫ (D₁ ⊔ D₂).blowupToBase ≫ fY = 𝟙 (Spec (.of R)) ∧
      (sK ≫ (blowupOpenGenericIso fY D₁ c).inv.left) ≫
        TauCeti.genericFiberι R K (𝒳open.ι ≫ (D₁ ⊔ D₂).blowupToBase ≫ fY) = Spec.algebraMap R K ≫ s𝒳 := by
  intro D₂ 𝒳open
  let D'₁ := D₁.blowupSupResidualLeft D₂; let p := (D₁ ⊔ D₂).blowupToBase; let f𝒳 := 𝒳open.ι ≫ p ≫ fY
  let ptK : Spec (.of K) := closedPoint K
  have hgen_not : genericPoint (Spec (.of R)) ∉ (D₁.comap s).support := by
    rw [Scheme.IdealSheafData.support_comap, genericPoint_spec_eq_specAlgebraMap R K]
    change s (Spec.algebraMap R K ptK) ∉ (D₁.support : Set Y)
    rw [← Scheme.Hom.comp_apply, ← hsK_Y, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact ((sK ≫ TauCeti.genericFiberι R K ((supportCompl D₁).ι ≫ fY)) ptK).property
  have hD₁_ec := isEffectiveCartier_of_genericPoint_notMem_support (D₁.comap s) hgen_not
  have hD₂_le : D₂.comap s ≤ D₁.comap s := by
    dsimp only [D₂]; rwa [← Scheme.IdealSheafData.comap_comp, hs_base, Scheme.IdealSheafData.comap_id]
  have hsup_eq : (D₁ ⊔ D₂).comap s = D₁.comap s := by rw [Scheme.IdealSheafData.comap_sup, sup_eq_left.mpr hD₂_le]
  let sℬ := (D₁ ⊔ D₂).blowupLift s (hsup_eq ▸ hD₁_ec); have hsℬ : sℬ ≫ p = s := (D₁ ⊔ D₂).blowupLift_blowupToBase s _
  have hD'₁_top : D'₁.comap sℬ = ⊤ := hD₁_ec.mul_left_cancel <| calc
    D₁.comap s * D'₁.comap sℬ = (D₁ ⊔ D₂).comap (sℬ ≫ p) * D'₁.comap sℬ := by rw [hsℬ, hsup_eq]
    _ = (((D₁ ⊔ D₂).comap p) * D'₁).comap sℬ := by rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_mul]
    _ = (D₁.comap p).comap sℬ := by rw [Scheme.IdealSheafData.comap_sup, D₁.comap_blowupToBase_sup_mul_blowupSupResidualLeft D₂]
    _ = D₁.comap s * ⊤ := by rw [← Scheme.IdealSheafData.comap_comp, hsℬ, Scheme.IdealSheafData.mul_top]
  let s𝒳 := IsOpenImmersion.lift 𝒳open.ι sℬ (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; change z ∈ sℬ ⁻¹ᵁ 𝒳open
    rw [(Scheme.IdealSheafData.comap_eq_top_iff D'₁ sℬ).mp hD'₁_top]; trivial)
  have hs𝒳 : s𝒳 ≫ 𝒳open.ι = sℬ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨s𝒳, by rw [← Category.assoc, hs𝒳, ← Category.assoc sℬ p fY, hsℬ, hs_base], ?_⟩
  rw [← cancel_mono 𝒳open.ι, Category.assoc, Category.assoc]
  refine eq_of_comp_blowupToBase_eq_in_Vgen (K := K) fY D₁ c (fun z ↦ ?_) (fun z ↦ ?_) ?_
  · change ((sK ≫ (blowupOpenGenericIso fY D₁ c).inv.left ≫ TauCeti.genericFiberι R K f𝒳) ≫ f𝒳) z ∈
      (Spec.algebraMap R K).opensRange
    rw [Category.assoc, Category.assoc, TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
  · change (Spec.algebraMap R K ≫ s𝒳 ≫ 𝒳open.ι ≫ p ≫ fY) z ∈ (Spec.algebraMap R K).opensRange
    rw [← Category.assoc s𝒳, hs𝒳, ← Category.assoc sℬ p, hsℬ, hs_base, Category.comp_id]; exact ⟨z, rfl⟩
  · have hinv : (blowupOpenGenericIso fY D₁ c).inv.left ≫ TauCeti.genericFiberι R K f𝒳 ≫ 𝒳open.ι ≫ p =
        TauCeti.genericFiberι R K ((supportCompl D₁).ι ≫ fY) ≫ (supportCompl D₁).ι := by
      dsimp only [blowupOpenGenericIso]; exact blowupOpenFromGeneric_comp (K := K) fY D₁ c
    rw [Category.assoc, Category.assoc, Category.assoc, hinv, hsK_Y,
      Category.assoc (Spec.algebraMap R K) s𝒳, hs𝒳, Category.assoc (Spec.algebraMap R K) sℬ, hsℬ]

/-- Every `ProperBoundedCoverData` produces `BoundedCoverData` by blowing up `I_Z ⊔ fY^*(𝔪_R^c)`
and taking the flat scheme-theoretic closure of the generic fibre inside `ℬ \ V(D'₁)`. -/
theorem exists_boundedCoverData_of_proper {R K : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (D : ProperBoundedCoverData R K A) :
    Nonempty (BoundedCoverData R K A) := by
  have := D.proper_fY
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian D.Y := LocallyOfFiniteType.isLocallyNoetherian D.fY
  let D₂ := (maximalIdealPowSheaf R D.c).comap D.fY; let ℬ := (D.I_Z ⊔ D₂).blowup
  let fℬ := (D.I_Z ⊔ D₂).blowupToBase ≫ D.fY
  have hproper_fℬ : IsProper fℬ := MorphismProperty.comp_mem (W := @IsProper) _ D.fY inferInstance D.proper_fY
  have : IsNoetherian ℬ := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType fℬ
  let 𝒳open : ℬ.Opens := supportCompl (D.I_Z.blowupSupResidualLeft D₂)
  let f𝒳 := 𝒳open.ι ≫ fℬ; let q𝒳 := TauCeti.genericFiberι R K f𝒳
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_specAlgebraMap R K
  have : QuasiCompact (Spec.algebraMap R K) := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : QuasiCompact q𝒳 := MorphismProperty.of_isPullback (TauCeti.isPullback_genericFiber R K f𝒳).flip inferInstance
  have : CompactSpace 𝒳open.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have : CompactSpace q𝒳.image := QuasiCompact.compactSpace_of_compactSpace q𝒳.imageι
  let openIso := flatClosureGenericIso f𝒳 ≪≫ blowupOpenGenericIso D.fY D.I_Z D.c ≪≫ D.openIso
  refine ⟨⟨q𝒳.image, q𝒳.imageι ≫ f𝒳, q𝒳.flat_imageι_comp f𝒳 _ (TauCeti.genericFiberι_toBase R K f𝒳), inferInstance,
    inferInstance, (quasiCompact_iff_compactSpace _).mpr inferInstance, ℬ, fℬ, hproper_fℬ, q𝒳.imageι ≫ 𝒳open.ι,
    inferInstance, rfl, D.U, D.nonempty_U, openIso, D.r, D.a, D.cover, fun x ↦ ?_⟩⟩
  obtain ⟨i, s, hs_base, hs_bd, sK, hsK_Y, hsK_U⟩ := D.bounded_lift x
  obtain ⟨s𝒳, hs𝒳_base, hs𝒳_K⟩ := exists_blowupOpen_section_lift D.fY D.I_Z D.c s hs_base hs_bd sK hsK_Y
  obtain ⟨s_flat, _, hs_flat_base, hsK_flat⟩ :=
    exists_flat_section_lift f𝒳 s𝒳 hs𝒳_base (sK ≫ (blowupOpenGenericIso D.fY D.I_Z D.c).inv.left) hs𝒳_K
  refine ⟨i, s_flat, hs_flat_base, sK ≫ (blowupOpenGenericIso D.fY D.I_Z D.c).inv.left ≫
    (flatClosureGenericIso f𝒳).inv.left, by simpa only [Category.assoc] using hsK_flat, ?_⟩
  simp only [openIso, Iso.trans_hom, Over.comp_left, Category.assoc]
  rw [← Category.assoc (flatClosureGenericIso f𝒳).inv.left, ← Over.comp_left, (flatClosureGenericIso f𝒳).inv_hom_id,
    Over.id_left, Category.id_comp, ← Category.assoc (blowupOpenGenericIso D.fY D.I_Z D.c).inv.left,
    ← Over.comp_left, (blowupOpenGenericIso D.fY D.I_Z D.c).inv_hom_id, Over.id_left, Category.id_comp, hsK_U]

/-- Every abelian variety over the fraction field `K` of a henselian DVR `R` admits
`BoundedCoverData R K A`. -/
theorem exists_boundedCoverData (R K : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (BoundedCoverData R K A) :=
  let ⟨D⟩ := exists_properBoundedCoverData R K A; exists_boundedCoverData_of_proper D

end Lib.AlgebraicGeometry.Neron.Existence
