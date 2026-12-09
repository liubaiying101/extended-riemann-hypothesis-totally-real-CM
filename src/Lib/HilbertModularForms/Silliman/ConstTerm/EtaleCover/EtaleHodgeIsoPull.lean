module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base-Change Compatibility for Local Étale Hodge-Line Isomorphisms

Proves that `hodgeLineEtaleIso` commutes with `hodgeLinePullbackIso` along affine base changes
`u : Spec R₂ ⟶ Spec R₁` over an arbitrary base scheme `S : Scheme.{0}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

universe u

section PullbackCompatibility

lemma fullSubcat_eqToHom_hom' {C : Type*} [Category C] (P : ObjectProperty C)
    {X Y : ObjectProperty.FullSubcategory P} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

/-- Base change of an étale morphism of abelian schemes remains étale. -/
lemma etale_baseChangeFunctor_map {S T : Scheme.{u}} {A B : AbelianScheme S} (φ : A ⟶ B)
    [Etale (AbelianScheme.toOverHom φ).left] (p : T ⟶ S) :
    Etale (AbelianScheme.toOverHom
      (show A.baseChange p ⟶ B.baseChange p from (AbelianScheme.baseChangeFunctor p).map φ)).left := by
  let f := (AbelianScheme.toOverHom φ).left
  let f₁ := (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor p).map φ)).left
  have hcomm : f₁ ≫ pullback.fst B.toOver.hom p = pullback.fst A.toOver.hom p ≫ f := by
    rw [show f₁ = ((Over.pullback p).map (AbelianScheme.toOverHom φ)).left from rfl]
    dsimp [Over.pullback]
    exact pullback.lift_fst _ _ _
  have hsnd : f₁ ≫ pullback.snd B.toOver.hom p = pullback.snd A.toOver.hom p :=
    Over.w (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor p).map φ))
  have hOuter : IsPullback (f₁ ≫ pullback.snd B.toOver.hom p) (pullback.fst A.toOver.hom p)
      p (f ≫ B.toOver.hom) := by
    rw [hsnd, Over.w (AbelianScheme.toOverHom φ)]
    exact (IsPullback.of_hasPullback A.toOver.hom p).flip
  have hpb : IsPullback f₁ (pullback.fst A.toOver.hom p) (pullback.fst B.toOver.hom p) f :=
    IsPullback.of_right hOuter hcomm (IsPullback.of_hasPullback B.toOver.hom p).flip
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

/-- Base change lifts commute with the pulled-back morphisms of an abelian-scheme homomorphism. -/
lemma baseChangeLift_etale_comm {S : Scheme.{0}} {A B : AbelianScheme S} (φ : A ⟶ B)
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (u : Spec R₂ ⟶ Spec R₁) (hu : u ≫ p₁ = p₂) :
    baseChangeLift A p₁ p₂ u hu ≫
        (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor p₁).map φ)).left =
      (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor p₂).map φ)).left ≫
        baseChangeLift B p₁ p₂ u hu := by
  change baseChangeLift A p₁ p₂ u hu ≫
      ((Over.pullback p₁).map (AbelianScheme.toOverHom φ)).left =
    ((Over.pullback p₂).map (AbelianScheme.toOverHom φ)).left ≫
      baseChangeLift B p₁ p₂ u hu
  change pullback.lift (pullback.fst A.toOver.hom p₂) (pullback.snd A.toOver.hom p₂ ≫ u) _ ≫
      pullback.lift (pullback.fst A.toOver.hom p₁ ≫ (AbelianScheme.toOverHom φ).left)
        (pullback.snd A.toOver.hom p₁) _ =
    pullback.lift (pullback.fst A.toOver.hom p₂ ≫ (AbelianScheme.toOverHom φ).left)
        (pullback.snd A.toOver.hom p₂) _ ≫
      pullback.lift (pullback.fst B.toOver.hom p₂) (pullback.snd B.toOver.hom p₂ ≫ u) _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]; simp
  · rw [Category.assoc, Category.assoc]; simp

/-- `FixedRank` relative differentials base-change isomorphism using `abelianFixedRankRelDiff`. -/
def abelianFixedRankMapIso {R S : Type u} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of S) ⟶ Spec (.of R)) (p : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p B.toOver.hom A.toOver.hom φ) :
    (FiniteLocallyFreeSheaf.FixedRank.pullback p).obj (abelianFixedRankRelDiff R A g) ≅
      abelianFixedRankRelDiff S B g :=
  let a : Algebra R S := (Spec.preimage φ).hom.toAlgebra
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  letI : B.toScheme.Over (Spec (.of S)) := ⟨B.toOver.hom⟩
  haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  haveI : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of S)) := ‹_›
  have H' : IsPullback p (B.toScheme ↘ Spec (.of S)) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R S _ _ a))) := by
    rw [RingHom.algebraMap_toAlgebra (Spec.preimage φ).hom, CommRingCat.ofHom_hom, Spec.map_preimage]
    exact H
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (eqToIso ((fixedRankPullback_obj_obj p g (abelianFixedRankRelDiff R A g)).trans
        (congrArg (Scheme.Modules.pullback p).obj (abelianFixedRankRelDiff_obj_obj R A g))) ≪≫
      relativeDifferentialsBaseChangeIso H' ≪≫
      eqToIso (abelianFixedRankRelDiff_obj_obj S B g).symm))

lemma abelianTopDiffMapIso_hom_eq {R S : Type u} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of S) ⟶ Spec (.of R)) (p : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p B.toOver.hom A.toOver.hom φ) :
    (abelianTopDiffMapIso g φ p H).hom =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso p g).hom.app
          (abelianFixedRankRelDiff R A g) ≫
        (FiniteLocallyFreeSheaf.determinant B.toScheme g).map
          (abelianFixedRankMapIso g φ p H).hom := by
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let : B.toScheme.Over (Spec (.of S)) := ⟨B.toOver.hom⟩
  have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of S)) := ‹_›
  have h0 : abelianFixedRankMapIso g φ p H =
      fixedRankRelDiffIso (Spec.preimage φ).hom.toAlgebra A.toScheme B.toScheme g (by
        rw [RingHom.algebraMap_toAlgebra (Spec.preimage φ).hom, CommRingCat.ofHom_hom,
          Spec.map_preimage]
        exact H) := by
    apply Iso.ext; apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
    dsimp only [abelianFixedRankMapIso, fixedRankRelDiffIso, abelianFixedRankRelDiff]
  change (FiniteLocallyFreeSheaf.pullbackDeterminantIso p g).hom.app _ ≫
      (FiniteLocallyFreeSheaf.determinant B.toScheme g).map
        (fixedRankRelDiffIso (Spec.preimage φ).hom.toAlgebra A.toScheme B.toScheme g _).hom =
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso p g).hom.app
        (abelianFixedRankRelDiff R A g) ≫
      (FiniteLocallyFreeSheaf.determinant B.toScheme g).map
        (abelianFixedRankMapIso g φ p H).hom
  rw [h0]
  rfl

lemma fixedRankCotangentIso_pull_comm {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    {A₁ B₁ : AbelianScheme (Spec (.of R₁))} {A₂ B₂ : AbelianScheme (Spec (.of R₂))} (g : ℕ)
    [SmoothOfRelativeDimension g A₁.toOver.hom] [SmoothOfRelativeDimension g B₁.toOver.hom]
    [SmoothOfRelativeDimension g A₂.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (φ₁ : A₁ ⟶ B₁) (φ₂ : A₂ ⟶ B₂)
    [Etale (AbelianScheme.toOverHom φ₁).left] [Etale (AbelianScheme.toOverHom φ₂).left]
    (u : Spec (.of R₂) ⟶ Spec (.of R₁))
    (pA : A₂.toScheme ⟶ A₁.toScheme) (pB : B₂.toScheme ⟶ B₁.toScheme)
    (HA : IsPullback pA A₂.toOver.hom A₁.toOver.hom u)
    (HB : IsPullback pB B₂.toOver.hom B₁.toOver.hom u)
    (w : pA ≫ (AbelianScheme.toOverHom φ₁).left =
      (AbelianScheme.toOverHom φ₂).left ≫ pB) :
    (FiniteLocallyFreeSheaf.FixedRank.pullback pA).map (fixedRankCotangentIso R₁ g φ₁).hom ≫
        (abelianFixedRankMapIso g u pA HA).hom =
      (FiniteLocallyFreeSheaf.FixedRank.pullbackComp pA _).hom.app _ ≫
        eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj
          (abelianFixedRankRelDiff R₁ B₁ g)) w) ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp _ pB).inv.app _ ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback _).map
          (abelianFixedRankMapIso g u pB HB).hom ≫
        (fixedRankCotangentIso R₂ g φ₂).hom := by
  let f₁ := (AbelianScheme.toOverHom φ₁).left
  let f₂ := (AbelianScheme.toOverHom φ₂).left
  let a : Algebra R₁ R₂ := (Spec.preimage u).hom.toAlgebra
  let : Algebra R₁ R₂ := a
  let : A₁.toScheme.Over (Spec (.of R₁)) := ⟨A₁.toOver.hom⟩
  let : B₁.toScheme.Over (Spec (.of R₁)) := ⟨B₁.toOver.hom⟩
  let : A₂.toScheme.Over (Spec (.of R₂)) := ⟨A₂.toOver.hom⟩
  let : B₂.toScheme.Over (Spec (.of R₂)) := ⟨B₂.toOver.hom⟩
  have hf₁ : f₁.IsOver (Spec (.of R₁)) := ⟨Over.w (AbelianScheme.toOverHom φ₁)⟩
  have hf₂ : f₂.IsOver (Spec (.of R₂)) := ⟨Over.w (AbelianScheme.toOverHom φ₂)⟩
  have hu : Spec.map (CommRingCat.ofHom (@algebraMap R₁ R₂ _ _ a)) = u := by
    rw [RingHom.algebraMap_toAlgebra (Spec.preimage u).hom, CommRingCat.ofHom_hom, Spec.map_preimage]
  have HA' : IsPullback pA (A₂.toScheme ↘ Spec (.of R₂)) (A₁.toScheme ↘ Spec (.of R₁))
      (Spec.map (CommRingCat.ofHom (@algebraMap R₁ R₂ _ _ a))) := hu.symm ▸ HA
  have HB' : IsPullback pB (B₂.toScheme ↘ Spec (.of R₂)) (B₁.toScheme ↘ Spec (.of R₁))
      (Spec.map (CommRingCat.ofHom (@algebraMap R₁ R₂ _ _ a))) := hu.symm ▸ HB
  have hbase := pullback_cotangentMap_comp_relativeDifferentialsPullbackHom (R := R₁) (S := R₂)
    (f := f₁) (f' := f₂) (g_X := pA) (g_Y := pB) w HA'.toCommSq HB'.toCommSq
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, fixedRankCotangentIso,
    abelianFixedRankMapIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, eqToIso.hom, asIso_hom,
    FiniteLocallyFreeSheaf.FixedRank.pullback_map_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.FixedRank.pullbackComp_hom_app_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.FixedRank.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    fullSubcat_eqToHom_hom', eqToHom_trans_assoc, Category.assoc]
  have hMod : ∀ {M_B₁ : B₁.toScheme.Modules} (eB₁ : M_B₁ = B₁.toScheme.relativeDifferentials R₁)
      {M_A₁ : A₁.toScheme.Modules} (eA₁ : M_A₁ = A₁.toScheme.relativeDifferentials R₁)
      {M_B₂ : B₂.toScheme.Modules} (eB₂ : M_B₂ = B₂.toScheme.relativeDifferentials R₂)
      {M_A₂ : A₂.toScheme.Modules} (eA₂ : M_A₂ = A₂.toScheme.relativeDifferentials R₂),
      (Scheme.Modules.pullback pA).map
          (eqToHom (congrArg (Scheme.Modules.pullback f₁).obj eB₁) ≫
            cotangentMap R₁ f₁ ≫ eqToHom eA₁.symm) ≫
        eqToHom (congrArg (Scheme.Modules.pullback pA).obj eA₁) ≫
        relativeDifferentialsPullbackHom HA'.toCommSq ≫ eqToHom eA₂.symm =
      (Scheme.Modules.pullbackComp pA f₁).hom.app M_B₁ ≫
        (Scheme.Modules.pullbackCongr w).hom.app M_B₁ ≫
        (Scheme.Modules.pullbackComp f₂ pB).inv.app M_B₁ ≫
        (Scheme.Modules.pullback f₂).map
          (eqToHom (congrArg (Scheme.Modules.pullback pB).obj eB₁) ≫
            relativeDifferentialsPullbackHom HB'.toCommSq ≫ eqToHom eB₂.symm) ≫
        eqToHom (congrArg (Scheme.Modules.pullback f₂).obj eB₂) ≫
        cotangentMap R₂ f₂ ≫ eqToHom eA₂.symm := by
    intro _ eB₁ _ eA₁ _ eB₂ _ eA₂
    subst eB₁; subst eA₁; subst eB₂; subst eA₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hbase
  have h1 := hMod (abelianFixedRankRelDiff_obj_obj R₁ B₁ g)
    (abelianFixedRankRelDiff_obj_obj R₁ A₁ g)
    (abelianFixedRankRelDiff_obj_obj R₂ B₂ g)
    (abelianFixedRankRelDiff_obj_obj R₂ A₂ g)
  simp only [relativeDifferentialsBaseChangeIso_hom]
  simp only [Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, Category.assoc] at h1 ⊢
  dsimp only [f₁, f₂] at h1
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app] at h1
  have hdom : ((FiniteLocallyFreeSheaf.FixedRank.pullback pA).obj
      ((FiniteLocallyFreeSheaf.FixedRank.pullback (AbelianScheme.toOverHom φ₁).left).obj
        (abelianFixedRankRelDiff R₁ B₁ g))).obj.obj =
      (Scheme.Modules.pullback pA).obj
        ((Scheme.Modules.pullback (AbelianScheme.toOverHom φ₁).left).obj
          (abelianFixedRankRelDiff R₁ B₁ g).obj.obj) :=
    (fixedRankPullback_obj_obj pA g _).trans
      (congrArg (Scheme.Modules.pullback pA).obj (fixedRankPullback_obj_obj _ g _))
  have h2 := congrArg (eqToHom hdom ≫ ·) h1
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h2

lemma abelianTopDiffEtaleIso_pull_comm {S : Scheme.{0}} {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (u : Spec R₂ ⟶ Spec R₁) (hu : u ≫ p₁ = p₂) :
    letI := smooth_baseChange A g p₁
    letI := smooth_baseChange B g p₁
    letI := smooth_baseChange A g p₂
    letI := smooth_baseChange B g p₂
    let φ₁ : A.baseChange p₁ ⟶ B.baseChange p₁ := (AbelianScheme.baseChangeFunctor p₁).map φ
    let φ₂ : A.baseChange p₂ ⟶ B.baseChange p₂ := (AbelianScheme.baseChangeFunctor p₂).map φ
    letI : Etale (AbelianScheme.toOverHom φ₁).left := etale_baseChangeFunctor_map φ p₁
    letI : Etale (AbelianScheme.toOverHom φ₂).left := etale_baseChangeFunctor_map φ p₂
    let pA := baseChangeLift A p₁ p₂ u hu
    let pB := baseChangeLift B p₁ p₂ u hu
    have HA := isPullback_baseChangeLift A p₁ p₂ u hu
    have HB := isPullback_baseChangeLift B p₁ p₂ u hu
    let f₁ : (A.baseChange p₁).toScheme ⟶ (B.baseChange p₁).toScheme :=
      (AbelianScheme.toOverHom φ₁).left
    let f₂ : (A.baseChange p₂).toScheme ⟶ (B.baseChange p₂).toScheme :=
      (AbelianScheme.toOverHom φ₂).left
    have w : pA ≫ f₁ = f₂ ≫ pB := baseChangeLift_etale_comm φ p₁ p₂ u hu
    (InvertibleSheaf.pullback pA).map (abelianTopDiffEtaleIso R₁ g φ₁).hom ≫
        (abelianTopDiffMapIso g u pA HA).hom =
      (InvertibleSheaf.pullbackComp pA f₁).hom.app
          (abelianTopDiff R₁ (B.baseChange p₁) g) ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj
          (abelianTopDiff R₁ (B.baseChange p₁) g)) w) ≫
        (InvertibleSheaf.pullbackComp f₂ pB).inv.app
          (abelianTopDiff R₁ (B.baseChange p₁) g) ≫
        (InvertibleSheaf.pullback f₂).map
          (abelianTopDiffMapIso g u pB HB).hom ≫
        (abelianTopDiffEtaleIso R₂ g φ₂).hom := by
  have := smooth_baseChange A g p₁; have := smooth_baseChange B g p₁
  have := smooth_baseChange A g p₂; have := smooth_baseChange B g p₂
  intro φ₁ φ₂ pA pB HA HB f₁ f₂ w
  have : Etale (AbelianScheme.toOverHom φ₁).left := etale_baseChangeFunctor_map φ p₁
  have : Etale (AbelianScheme.toOverHom φ₂).left := etale_baseChangeFunctor_map φ p₂
  have w' : pA ≫ f₁ = f₂ ≫ pB := w
  let E_B₁ := abelianFixedRankRelDiff R₁ (B.baseChange p₁) g
  let M_B₁ := (FiniteLocallyFreeSheaf.determinant (B.baseChange p₁).toScheme g).obj E_B₁
  have hfc := fixedRankCotangentIso_pull_comm g φ₁ φ₂ u pA pB HA HB w'
  change (FiniteLocallyFreeSheaf.FixedRank.pullback pA).map (fixedRankCotangentIso R₁ g φ₁).hom ≫
      (abelianFixedRankMapIso g u pA HA).hom =
    (FiniteLocallyFreeSheaf.FixedRank.pullbackComp pA f₁).hom.app E_B₁ ≫
      eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_B₁) w') ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f₂ pB).inv.app E_B₁ ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback f₂).map (abelianFixedRankMapIso g u pB HB).hom ≫
      (fixedRankCotangentIso R₂ g φ₂).hom at hfc
  have hdet_comp₁ := FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_comp pA f₁ E_B₁
  have hdet_comp₂ := FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_comp f₂ pB E_B₁
  have hdet_nat₁ := (FiniteLocallyFreeSheaf.pullbackDeterminantIso pA g).hom.naturality
    (fixedRankCotangentIso R₁ g φ₁).hom
  change (InvertibleSheaf.pullback pA).map
        ((FiniteLocallyFreeSheaf.determinant (A.baseChange p₁).toScheme g).map
          (fixedRankCotangentIso R₁ g φ₁).hom) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso pA g).hom.app
        (abelianFixedRankRelDiff R₁ (A.baseChange p₁) g) =
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso pA g).hom.app
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f₁).obj E_B₁) ≫
      (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
        ((FiniteLocallyFreeSheaf.FixedRank.pullback pA).map
          (fixedRankCotangentIso R₁ g φ₁).hom) at hdet_nat₁
  have hdet_nat₂ := (FiniteLocallyFreeSheaf.pullbackDeterminantIso f₂ g).hom.naturality
    (abelianFixedRankMapIso g u pB HB).hom
  change (InvertibleSheaf.pullback f₂).map
        ((FiniteLocallyFreeSheaf.determinant (B.baseChange p₂).toScheme g).map
          (abelianFixedRankMapIso g u pB HB).hom) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso f₂ g).hom.app
        (abelianFixedRankRelDiff R₂ (B.baseChange p₂) g) =
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso f₂ g).hom.app
        ((FiniteLocallyFreeSheaf.FixedRank.pullback pB).obj E_B₁) ≫
      (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f₂).map
          (abelianFixedRankMapIso g u pB HB).hom) at hdet_nat₂
  have hmapA := abelianTopDiffMapIso_hom_eq g u pA HA
  have hmapB := abelianTopDiffMapIso_hom_eq g u pB HB
  have hmain :
      (InvertibleSheaf.pullback pA).map
          ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f₁ g).hom.app E_B₁ ≫
            (FiniteLocallyFreeSheaf.determinant (A.baseChange p₁).toScheme g).map
              (fixedRankCotangentIso R₁ g φ₁).hom) ≫
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso pA g).hom.app
            (abelianFixedRankRelDiff R₁ (A.baseChange p₁) g) ≫
          (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
            (abelianFixedRankMapIso g u pA HA).hom) =
      (InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_B₁) w') ≫
        (InvertibleSheaf.pullbackComp f₂ pB).inv.app M_B₁ ≫
        (InvertibleSheaf.pullback f₂).map
          ((FiniteLocallyFreeSheaf.pullbackDeterminantIso pB g).hom.app E_B₁ ≫
            (FiniteLocallyFreeSheaf.determinant (B.baseChange p₂).toScheme g).map
              (abelianFixedRankMapIso g u pB HB).hom) ≫
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso f₂ g).hom.app
          (abelianFixedRankRelDiff R₂ (B.baseChange p₂) g) ≫
        (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
          (fixedRankCotangentIso R₂ g φ₂).hom := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    slice_lhs 2 3 => rw [hdet_nat₁]
    have hPull₁ : (InvertibleSheaf.pullback pA).map
          ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f₁ g).hom.app E_B₁) ≫
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso pA g).hom.app
          ((FiniteLocallyFreeSheaf.FixedRank.pullback f₁).obj E_B₁) =
        (InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫
          (FiniteLocallyFreeSheaf.pullbackDeterminantIso (pA ≫ f₁) g).hom.app E_B₁ ≫
          (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
            ((FiniteLocallyFreeSheaf.FixedRank.pullbackComp pA f₁).inv.app E_B₁) := by
      have h := congrArg ((InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫ ·) hdet_comp₁
      simp only [← Category.assoc] at h
      have hcancel : (InvertibleSheaf.pullbackComp pA f₁).hom.app M_B₁ ≫
          (InvertibleSheaf.pullbackComp pA f₁).inv.app M_B₁ = 𝟙 _ :=
        Iso.hom_inv_id_app (InvertibleSheaf.pullbackComp pA f₁) M_B₁
      rw [hcancel, Category.id_comp] at h
      exact h.symm
    slice_lhs 1 2 => rw [hPull₁]
    simp only [Category.assoc, ← Functor.map_comp]
    have hfc' : (FiniteLocallyFreeSheaf.FixedRank.pullbackComp pA f₁).inv.app E_B₁ ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback pA).map (fixedRankCotangentIso R₁ g φ₁).hom ≫
        (abelianFixedRankMapIso g u pA HA).hom =
      eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_B₁) w') ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f₂ pB).inv.app E_B₁ ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback f₂).map
          (abelianFixedRankMapIso g u pB HB).hom ≫
        (fixedRankCotangentIso R₂ g φ₂).hom := by
      rw [hfc, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    rw [hfc']
    have hcongr : (FiniteLocallyFreeSheaf.pullbackDeterminantIso (pA ≫ f₁) g).hom.app E_B₁ ≫
        (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
          (eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_B₁) w')) =
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_B₁) w') ≫
          (FiniteLocallyFreeSheaf.pullbackDeterminantIso (f₂ ≫ pB) g).hom.app E_B₁ := by
      have : ∀ {h₁ h₂ : (A.baseChange p₂).toScheme ⟶ (B.baseChange p₁).toScheme} (w'' : h₁ = h₂),
          (FiniteLocallyFreeSheaf.pullbackDeterminantIso h₁ g).hom.app E_B₁ ≫
            (FiniteLocallyFreeSheaf.determinant (A.baseChange p₂).toScheme g).map
              (eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_B₁) w'')) =
            eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_B₁) w'') ≫
              (FiniteLocallyFreeSheaf.pullbackDeterminantIso h₂ g).hom.app E_B₁ := by
        intro h₁ h₂ w''; subst w''; simp
      exact this w'
    simp only [Functor.map_comp, Category.assoc]
    slice_lhs 2 3 => rw [hcongr]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [hdet_comp₂]
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [← hdet_nat₂]
    simp only [Category.assoc]
    rfl
  rw [← hmapA, ← hmapB] at hmain
  exact hmain

end PullbackCompatibility

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
