module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import Mathlib.Tactic.Lemma

/-!
# Affine Coherence of the Hodge Determinant Line Bundle

Provides canonical base-change isomorphisms `fixedRankRelDiffIso`, `abelianTopDiffMapIso`,
and `hodgeLineMapIso` for `ω_A = e^* (⋀^g Ω¹_{A/R})` over affine bases `Spec R`, proves their
unitality, functoriality (cocycle coherence), and congruence properties, and packages basic
`AbelianScheme.baseChange` lifting lemmas needed for fpqc/Zariski descent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

lemma hodgeLine_obj (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    (hodgeLine R A g).obj = (Scheme.Modules.pullback A.zeroSection).obj (abelianTopDiff R A g).obj :=
  InvertibleSheaf.pullback_obj_obj A.zeroSection (abelianTopDiff R A g)

def fixedRankRelDiffIso {R S : Type u} [CommRing R] [CommRing S] (a : Algebra R S)
    (X Y : Scheme.{u}) [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] (g : ℕ)
    [SmoothOfRelativeDimension g (X ↘ Spec (.of R))]
    [SmoothOfRelativeDimension g (Y ↘ Spec (.of S))] {p : Y ⟶ X}
    (H : IsPullback p (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R S _ _ a)))) :
    (FiniteLocallyFreeSheaf.FixedRank.pullback p).obj
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R X g) ≅
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials S Y g :=
  letI : Algebra R S := a
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (eqToIso (by simp) ≪≫ relativeDifferentialsBaseChangeIso H ≪≫
      eqToIso (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj S Y g).symm))

def abelianTopDiffMapIso {R S : Type u} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of S) ⟶ Spec (.of R)) (p : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p B.toOver.hom A.toOver.hom φ) :
    (InvertibleSheaf.pullback p).obj (abelianTopDiff R A g) ≅ abelianTopDiff S B g :=
  let a : Algebra R S := (Spec.preimage φ).hom.toAlgebra
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  letI : B.toScheme.Over (Spec (.of S)) := ⟨B.toOver.hom⟩
  haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  haveI : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of S)) := ‹_›
  have H' : IsPullback p (B.toScheme ↘ Spec (.of S)) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R S _ _ a))) := by
    rw [RingHom.algebraMap_toAlgebra (Spec.preimage φ).hom, CommRingCat.ofHom_hom, Spec.map_preimage]
    exact H
  (FiniteLocallyFreeSheaf.pullbackDeterminantIso p g).app _ ≪≫
    (FiniteLocallyFreeSheaf.determinant B.toScheme g).mapIso
      (fixedRankRelDiffIso a A.toScheme B.toScheme g H')

def hodgeLineMapIso {R S : Type u} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of S) ⟶ Spec (.of R)) (p : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p = φ ≫ A.zeroSection) :
    (InvertibleSheaf.pullback φ).obj (hodgeLine R A g) ≅ hodgeLine S B g :=
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)) ≪≫
      (Scheme.Modules.pullback φ).mapIso (eqToIso (hodgeLine_obj R A g)) ≪≫
      (Scheme.Modules.pullbackComp φ A.zeroSection).app (abelianTopDiff R A g).obj ≪≫
      (Scheme.Modules.pullbackCongr hz.symm).app (abelianTopDiff R A g).obj ≪≫
      ((Scheme.Modules.pullbackComp B.zeroSection p).app (abelianTopDiff R A g).obj).symm ≪≫
      (Scheme.Modules.pullback B.zeroSection).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj p (abelianTopDiff R A g)).symm ≪≫
          (SheafOfModules.isInvertible _).ι.mapIso (abelianTopDiffMapIso g φ p H)) ≪≫
      eqToIso (hodgeLine_obj S B g).symm)

lemma hodgeLineMapIso_hom_hom {R S : Type u} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of S) ⟶ Spec (.of R)) (p : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p = φ ≫ A.zeroSection) :
    (hodgeLineMapIso g φ p H hz).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)) ≫
        (Scheme.Modules.pullback φ).map (eqToHom (hodgeLine_obj R A g)) ≫
        (Scheme.Modules.pullbackComp φ A.zeroSection).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackComp B.zeroSection p).inv.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj p (abelianTopDiff R A g)).symm ≫
            (abelianTopDiffMapIso g φ p H).hom.hom) ≫
        eqToHom (hodgeLine_obj S B g).symm := rfl

lemma abelianTopDiffMapIso_id {R : Type u} [CommRing R]
    {A : AbelianScheme (Spec (.of R))} (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (H : IsPullback (𝟙 A.toScheme) A.toOver.hom A.toOver.hom (𝟙 (Spec (.of R)))) :
    (abelianTopDiffMapIso g (𝟙 (Spec (.of R))) (𝟙 A.toScheme) H).hom =
      (InvertibleSheaf.pullbackId A.toScheme).hom.app (abelianTopDiff R A g) := by
  let a : Algebra R R := (Spec.preimage (𝟙 (Spec (.of R)))).hom.toAlgebra
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have ha : Spec.map (CommRingCat.ofHom (@algebraMap R R _ _ a)) = 𝟙 (Spec (.of R)) := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  let H' : IsPullback (𝟙 A.toScheme) (A.toScheme ↘ Spec (.of R)) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R R _ _ a))) := by rw [ha]; exact H
  have hdiff : (@relativeDifferentialsBaseChangeIso R R _ _ a A.toScheme A.toScheme _ _
      (𝟙 A.toScheme) H').hom = (Scheme.Modules.pullbackId A.toScheme).hom.app _ := by
    rw [relativeDifferentialsBaseChangeIso_hom H']
    apply pullback_relativeDifferentials_hom_ext
    intro V b
    rw [@relativeDifferentialsPullbackHom_app_pullbackSections_d R R _ _ a]
    have hid := congrArg (fun ψ : (Scheme.Modules.pullback (𝟙 A.toScheme)).obj
          (A.toScheme.relativeDifferentials R) ⟶ A.toScheme.relativeDifferentials R ↦
        ψ.app (𝟙 A.toScheme ⁻¹ᵁ V) (Scheme.Hom.pullbackSections (𝟙 A.toScheme) _ V
          ((A.toScheme.universalDerivation R).d (X := Opposite.op V) b)))
      (relativeDifferentialsPullbackHom_id R A.toScheme (CommSq.mk (by simp)))
    rw [@relativeDifferentialsPullbackHom_app_pullbackSections_d R R _ _ (Algebra.id R)] at hid
    exact hid
  have hFR : (fixedRankRelDiffIso a A.toScheme A.toScheme g H').hom =
      (FiniteLocallyFreeSheaf.FixedRank.pullbackId A.toScheme g).hom.app _ := by
    apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
    simp only [fixedRankRelDiffIso, ObjectProperty.isoMk_hom, Iso.trans_hom, eqToIso.hom,
      ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.FixedRank.pullbackId_hom_app_hom]
    rw [hdiff]; simp
  change (FiniteLocallyFreeSheaf.pullbackDeterminantIso (𝟙 A.toScheme) g).hom.app _ ≫
      (FiniteLocallyFreeSheaf.determinant A.toScheme g).map _ = _
  rw [hFR]; exact FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_id _

lemma hodgeLineMapIso_id {R : Type u} [CommRing R]
    {A : AbelianScheme (Spec (.of R))} (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (H : IsPullback (𝟙 A.toScheme) A.toOver.hom A.toOver.hom (𝟙 (Spec (.of R))))
    (hz : A.zeroSection ≫ 𝟙 A.toScheme = 𝟙 (Spec (.of R)) ≫ A.zeroSection) :
    (hodgeLineMapIso g (𝟙 (Spec (.of R))) (𝟙 A.toScheme) H hz).hom =
      (InvertibleSheaf.pullbackId (Spec (.of R))).hom.app (hodgeLine R A g) := by
  apply ObjectProperty.hom_ext
  rw [hodgeLineMapIso_hom_hom, InvertibleSheaf.pullbackId_hom_app_hom]
  have hid : eqToHom (InvertibleSheaf.pullback_obj_obj (𝟙 A.toScheme) (abelianTopDiff R A g)).symm ≫
      (abelianTopDiffMapIso g (𝟙 (Spec (.of R))) (𝟙 A.toScheme) H).hom.hom =
      (Scheme.Modules.pullbackId A.toScheme).hom.app (abelianTopDiff R A g).obj := by
    rw [abelianTopDiffMapIso_id g H, InvertibleSheaf.pullbackId_hom_app_hom]; simp
  have hru : (Scheme.Modules.pullbackId (Spec (.of R))).hom.app
      ((Scheme.Modules.pullback A.zeroSection).obj (abelianTopDiff R A g).obj) =
      (Scheme.Modules.pullbackComp (𝟙 (Spec (.of R))) A.zeroSection).hom.app _ ≫
        eqToHom (by simp) := by
    rw [← Scheme.Modules.pseudofunctor_right_unitality_app A.zeroSection (abelianTopDiff R A g).obj,
      Iso.hom_inv_id_app_assoc]
  have hnat := (Scheme.Modules.pullbackId (Spec (.of R))).hom.naturality (eqToHom (hodgeLine_obj R A g))
  rw [Functor.id_map, hru, ← Category.assoc] at hnat
  have hnat' : (Scheme.Modules.pullback (𝟙 (Spec (.of R)))).map (eqToHom (hodgeLine_obj R A g)) ≫
      (Scheme.Modules.pullbackComp (𝟙 (Spec (.of R))) A.zeroSection).hom.app
        (abelianTopDiff R A g).obj =
      (Scheme.Modules.pullbackId (Spec (.of R))).hom.app (hodgeLine R A g).obj ≫
        eqToHom (by simp [hodgeLine_obj]) := by
    rw [← cancel_mono (eqToHom (by simp : (Scheme.Modules.pullback (𝟙 (Spec (.of R)) ≫ A.zeroSection)).obj
        (abelianTopDiff R A g).obj = (Scheme.Modules.pullback A.zeroSection).obj (abelianTopDiff R A g).obj))]
    simpa [Category.assoc, eqToHom_trans] using hnat
  rw [hid, Scheme.Modules.pseudofunctor_left_unitality_app_assoc, reassoc_of% hnat']
  simp [Scheme.Modules.pullbackCongr]

lemma abelianTopDiffMapIso_comp {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {A : AbelianScheme (Spec (.of R))} {B₁ : AbelianScheme (Spec (.of S₁))}
    {B₂ : AbelianScheme (Spec (.of S₂))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B₁.toOver.hom]
    [SmoothOfRelativeDimension g B₂.toOver.hom]
    (φ₁ : Spec (.of S₁) ⟶ Spec (.of R)) (φ₂ : Spec (.of S₂) ⟶ Spec (.of S₁))
    (p₁ : B₁.toScheme ⟶ A.toScheme) (p₂ : B₂.toScheme ⟶ B₁.toScheme)
    (H₁ : IsPullback p₁ B₁.toOver.hom A.toOver.hom φ₁)
    (H₂ : IsPullback p₂ B₂.toOver.hom B₁.toOver.hom φ₂)
    (H₁₂ : IsPullback (p₂ ≫ p₁) B₂.toOver.hom A.toOver.hom (φ₂ ≫ φ₁)) :
    (abelianTopDiffMapIso g (φ₂ ≫ φ₁) (p₂ ≫ p₁) H₁₂).hom =
      (InvertibleSheaf.pullbackComp p₂ p₁).inv.app (abelianTopDiff R A g) ≫
        (InvertibleSheaf.pullback p₂).map (abelianTopDiffMapIso g φ₁ p₁ H₁).hom ≫
        (abelianTopDiffMapIso g φ₂ p₂ H₂).hom := by
  let a₁ : Algebra R S₁ := (Spec.preimage φ₁).hom.toAlgebra
  let a₂ : Algebra S₁ S₂ := (Spec.preimage φ₂).hom.toAlgebra
  let a₁₂ : Algebra R S₂ := (Spec.preimage (φ₂ ≫ φ₁)).hom.toAlgebra
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let : B₁.toScheme.Over (Spec (.of S₁)) := ⟨B₁.toOver.hom⟩
  let : B₂.toScheme.Over (Spec (.of S₂)) := ⟨B₂.toOver.hom⟩
  have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have : SmoothOfRelativeDimension g (B₁.toScheme ↘ Spec (.of S₁)) := ‹_›
  have : SmoothOfRelativeDimension g (B₂.toScheme ↘ Spec (.of S₂)) := ‹_›
  have h₁ : Spec.map (CommRingCat.ofHom (@algebraMap R S₁ _ _ a₁)) = φ₁ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  have h₂ : Spec.map (CommRingCat.ofHom (@algebraMap S₁ S₂ _ _ a₂)) = φ₂ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  have h₁₂ : Spec.map (CommRingCat.ofHom (@algebraMap R S₂ _ _ a₁₂)) = φ₂ ≫ φ₁ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  let H₁' : IsPullback p₁ (B₁.toScheme ↘ Spec (.of S₁)) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R S₁ _ _ a₁))) := by rw [h₁]; exact H₁
  let H₂' : IsPullback p₂ (B₂.toScheme ↘ Spec (.of S₂)) (B₁.toScheme ↘ Spec (.of S₁))
      (Spec.map (CommRingCat.ofHom (@algebraMap S₁ S₂ _ _ a₂))) := by rw [h₂]; exact H₂
  let H₁₂' : IsPullback (p₂ ≫ p₁) (B₂.toScheme ↘ Spec (.of S₂)) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R S₂ _ _ a₁₂))) := by rw [h₁₂]; exact H₁₂
  have hdiff : (@relativeDifferentialsBaseChangeIso R S₂ _ _ a₁₂ A.toScheme B₂.toScheme _ _
      (p₂ ≫ p₁) H₁₂').hom =
      (Scheme.Modules.pullbackComp p₂ p₁).inv.app _ ≫
        (Scheme.Modules.pullback p₂).map
          (@relativeDifferentialsBaseChangeIso R S₁ _ _ a₁ A.toScheme B₁.toScheme _ _ p₁ H₁').hom ≫
        (@relativeDifferentialsBaseChangeIso S₁ S₂ _ _ a₂ B₁.toScheme B₂.toScheme _ _ p₂ H₂').hom := by
    rw [relativeDifferentialsBaseChangeIso_hom H₁₂',
      relativeDifferentialsBaseChangeIso_hom H₁', relativeDifferentialsBaseChangeIso_hom H₂']
    exact @relativeDifferentialsPullbackHom_comp R S₁ S₂ _ _ _ a₁ a₂ a₁₂
      B₂.toScheme B₁.toScheme A.toScheme _ _ _ p₂ p₁ H₂'.toCommSq H₁'.toCommSq H₁₂'.toCommSq
  have hFR : (fixedRankRelDiffIso a₁₂ A.toScheme B₂.toScheme g H₁₂').hom =
      (FiniteLocallyFreeSheaf.FixedRank.pullbackComp p₂ p₁).inv.app _ ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback p₂).map
          (fixedRankRelDiffIso a₁ A.toScheme B₁.toScheme g H₁').hom ≫
        (fixedRankRelDiffIso a₂ B₁.toScheme B₂.toScheme g H₂').hom := by
    apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
    simp only [fixedRankRelDiffIso, ObjectProperty.isoMk_hom, Iso.trans_hom, eqToIso.hom,
      ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.FixedRank.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.FixedRank.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc]
    rw [hdiff]; simp [eqToHom_map]
  change (FiniteLocallyFreeSheaf.pullbackDeterminantIso (p₂ ≫ p₁) g).hom.app _ ≫
      (FiniteLocallyFreeSheaf.determinant B₂.toScheme g).map
        (fixedRankRelDiffIso a₁₂ A.toScheme B₂.toScheme g H₁₂').hom =
    (InvertibleSheaf.pullbackComp p₂ p₁).inv.app _ ≫
      (InvertibleSheaf.pullback p₂).map
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso p₁ g).hom.app _ ≫
          (FiniteLocallyFreeSheaf.determinant B₁.toScheme g).map
            (fixedRankRelDiffIso a₁ A.toScheme B₁.toScheme g H₁').hom) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso p₂ g).hom.app _ ≫
        (FiniteLocallyFreeSheaf.determinant B₂.toScheme g).map
          (fixedRankRelDiffIso a₂ B₁.toScheme B₂.toScheme g H₂').hom
  rw [hFR, Functor.map_comp, Functor.map_comp,
    FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_comp_assoc]
  have hnat := (FiniteLocallyFreeSheaf.pullbackDeterminantIso p₂ g).hom.naturality
    (fixedRankRelDiffIso a₁ A.toScheme B₁.toScheme g H₁').hom
  dsimp at hnat
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hnat]

lemma hodgeLineMapIso_comp {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {A : AbelianScheme (Spec (.of R))} {B₁ : AbelianScheme (Spec (.of S₁))}
    {B₂ : AbelianScheme (Spec (.of S₂))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B₁.toOver.hom]
    [SmoothOfRelativeDimension g B₂.toOver.hom]
    (φ₁ : Spec (.of S₁) ⟶ Spec (.of R)) (φ₂ : Spec (.of S₂) ⟶ Spec (.of S₁))
    (p₁ : B₁.toScheme ⟶ A.toScheme) (p₂ : B₂.toScheme ⟶ B₁.toScheme)
    (H₁ : IsPullback p₁ B₁.toOver.hom A.toOver.hom φ₁)
    (H₂ : IsPullback p₂ B₂.toOver.hom B₁.toOver.hom φ₂)
    (H₁₂ : IsPullback (p₂ ≫ p₁) B₂.toOver.hom A.toOver.hom (φ₂ ≫ φ₁))
    (hz₁ : B₁.zeroSection ≫ p₁ = φ₁ ≫ A.zeroSection)
    (hz₂ : B₂.zeroSection ≫ p₂ = φ₂ ≫ B₁.zeroSection)
    (hz₁₂ : B₂.zeroSection ≫ (p₂ ≫ p₁) = (φ₂ ≫ φ₁) ≫ A.zeroSection) :
    (hodgeLineMapIso g (φ₂ ≫ φ₁) (p₂ ≫ p₁) H₁₂ hz₁₂).hom =
      (InvertibleSheaf.pullbackComp φ₂ φ₁).inv.app (hodgeLine R A g) ≫
        (InvertibleSheaf.pullback φ₂).map (hodgeLineMapIso g φ₁ p₁ H₁ hz₁).hom ≫
        (hodgeLineMapIso g φ₂ p₂ H₂ hz₂).hom := by
  apply ObjectProperty.hom_ext
  let e₁ := eqToHom (InvertibleSheaf.pullback_obj_obj p₁ (abelianTopDiff R A g)).symm ≫
      (abelianTopDiffMapIso g φ₁ p₁ H₁).hom.hom
  let e₂ := eqToHom (InvertibleSheaf.pullback_obj_obj p₂ (abelianTopDiff S₁ B₁ g)).symm ≫
      (abelianTopDiffMapIso g φ₂ p₂ H₂).hom.hom
  let e₁₂ := eqToHom (InvertibleSheaf.pullback_obj_obj (p₂ ≫ p₁) (abelianTopDiff R A g)).symm ≫
      (abelianTopDiffMapIso g (φ₂ ≫ φ₁) (p₂ ≫ p₁) H₁₂).hom.hom
  have hab : e₁₂ = (Scheme.Modules.pullbackComp p₂ p₁).inv.app (abelianTopDiff R A g).obj ≫
      (Scheme.Modules.pullback p₂).map e₁ ≫ e₂ := by
    have h := congrArg (·.hom) (abelianTopDiffMapIso_comp g φ₁ φ₂ p₁ p₂ H₁ H₂ H₁₂)
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
      InvertibleSheaf.pullback_map, Category.assoc] at h
    dsimp [e₁, e₂, e₁₂]; rw [h]; simp [eqToHom_map]
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, hodgeLineMapIso_hom_hom, Category.assoc]
  rw [show eqToHom (InvertibleSheaf.pullback_obj_obj (p₂ ≫ p₁) (abelianTopDiff R A g)).symm ≫
      (abelianTopDiffMapIso g (φ₂ ≫ φ₁) (p₂ ≫ p₁) H₁₂).hom.hom = e₁₂ from rfl,
    show eqToHom (InvertibleSheaf.pullback_obj_obj p₁ (abelianTopDiff R A g)).symm ≫
      (abelianTopDiffMapIso g φ₁ p₁ H₁).hom.hom = e₁ from rfl,
    show eqToHom (InvertibleSheaf.pullback_obj_obj p₂ (abelianTopDiff S₁ B₁ g)).symm ≫
      (abelianTopDiffMapIso g φ₂ p₂ H₂).hom.hom = e₂ from rfl,
    hab, Functor.map_comp, Functor.map_comp]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  have hn1 := (Scheme.Modules.pullbackComp φ₂ B₁.zeroSection).hom.naturality e₁
  have hn2 := (Scheme.Modules.pullbackCongr hz₂.symm).hom.naturality e₁
  have hn3 := (Scheme.Modules.pullbackComp B₂.zeroSection p₂).inv.naturality e₁
  dsimp only [Functor.comp_map] at hn1 hn2 hn3
  rw [reassoc_of% hn1, reassoc_of% hn2, reassoc_of% hn3,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
      B₂.zeroSection p₂ p₁ _]
  have h1 : (Scheme.Modules.pullback φ₂).map
      ((Scheme.Modules.pullbackComp B₁.zeroSection p₁).inv.app (abelianTopDiff R A g).obj) ≫
      (Scheme.Modules.pullbackComp φ₂ B₁.zeroSection).hom.app _ =
      (Scheme.Modules.pullbackComp φ₂ (B₁.zeroSection ≫ p₁)).hom.app _ ≫ eqToHom (by simp) ≫
        (Scheme.Modules.pullbackComp (φ₂ ≫ B₁.zeroSection) p₁).inv.app _ := by
    rw [← cancel_epi ((Scheme.Modules.pullback φ₂).map
        ((Scheme.Modules.pullbackComp B₁.zeroSection p₁).hom.app _)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, ← cancel_mono ((Scheme.Modules.pullbackComp (φ₂ ≫ B₁.zeroSection) p₁).hom.app _)]
    simp [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  have h2 : (Scheme.Modules.pullbackComp (φ₂ ≫ B₁.zeroSection) p₁).inv.app (abelianTopDiff R A g).obj ≫
      (Scheme.Modules.pullbackCongr hz₂.symm).hom.app
        ((Scheme.Modules.pullback p₁).obj (abelianTopDiff R A g).obj) =
      (Scheme.Modules.pullbackCongr (congrArg (· ≫ p₁) hz₂.symm)).hom.app _ ≫
        (Scheme.Modules.pullbackComp (B₂.zeroSection ≫ p₂) p₁).inv.app _ := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (φ₂ ≫ B₁.zeroSection) p₁).hom.app _),
      Iso.hom_inv_id_app_assoc,
      ← cancel_mono ((Scheme.Modules.pullbackComp (B₂.zeroSection ≫ p₂) p₁).hom.app _)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    simpa [Scheme.Modules.pullbackCongr] using
      pullbackCongr_hom_app_comp_pullbackComp_hom_app hz₂.symm p₁ (abelianTopDiff R A g).obj
  have h3 : (Scheme.Modules.pullback φ₂).map
        ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app (abelianTopDiff R A g).obj) ≫
      (Scheme.Modules.pullbackComp φ₂ (B₁.zeroSection ≫ p₁)).hom.app _ =
      (Scheme.Modules.pullbackComp φ₂ (φ₁ ≫ A.zeroSection)).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (congrArg (φ₂ ≫ ·) hz₁.symm)).hom.app _ := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp φ₂ (φ₁ ≫ A.zeroSection)).inv.app _),
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
      Iso.inv_hom_id_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3,
    Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  have hnat₁ := (Scheme.Modules.pullbackComp φ₂ φ₁).inv.naturality (eqToHom (hodgeLine_obj R A g))
  simp only [Functor.comp_map, eqToHom_map] at hnat₁
  rw [← reassoc_of% hnat₁, Iso.inv_hom_id_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

lemma hodgeLineMapIso_congr {R S : Type u} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {φ : Spec (.of S) ⟶ Spec (.of R)} {p p' : B.toScheme ⟶ A.toScheme} (hp : p = p')
    (H : IsPullback p B.toOver.hom A.toOver.hom φ)
    (H' : IsPullback p' B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p = φ ≫ A.zeroSection)
    (hz' : B.zeroSection ≫ p' = φ ≫ A.zeroSection) :
    hodgeLineMapIso g φ p H hz = hodgeLineMapIso g φ p' H' hz' := by
  subst hp; rfl

def baseChangeLift {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S) (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S)
    (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂) : (A.baseChange p₂).toScheme ⟶ (A.baseChange p₁).toScheme :=
  show pullback A.toOver.hom p₂ ⟶ pullback A.toOver.hom p₁ from
    pullback.lift (pullback.fst A.toOver.hom p₂) (pullback.snd A.toOver.hom p₂ ≫ φ)
      (by rw [pullback.condition, Category.assoc, hφ])

lemma isPullback_baseChangeLift {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S)
    (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S) (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂) :
    IsPullback (baseChangeLift A p₁ p₂ φ hφ) (A.baseChange p₂).toOver.hom
      (A.baseChange p₁).toOver.hom φ :=
  IsPullback.of_right
    (IsPullback.of_iso (IsPullback.of_hasPullback A.toOver.hom p₂)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by erw [pullback.lift_fst, Category.id_comp]; rfl)
      (by erw [Category.comp_id]) (by simp) (by simp [hφ]))
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A.toOver.hom p₁)

lemma zeroSection_baseChangeLift {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S)
    (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S) (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂) :
    (A.baseChange p₂).zeroSection ≫ baseChangeLift A p₁ p₂ φ hφ =
      φ ≫ (A.baseChange p₁).zeroSection := by
  rw [A.zeroSection_baseChange p₂, A.zeroSection_baseChange p₁]
  show (pullback.lift (p₂ ≫ A.zeroSection) (𝟙 T₂) _ ≫ pullback.lift _ _ _ :
      T₂ ⟶ pullback A.toOver.hom p₁) = φ ≫ pullback.lift (p₁ ≫ A.zeroSection) (𝟙 T₁) _
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst]; rw [← Category.assoc, hφ]
  · simp

lemma baseChangeLift_id {S T : Scheme.{0}} (A : AbelianScheme S) (p : T ⟶ S) :
    baseChangeLift A p p (𝟙 T) (Category.id_comp p) = 𝟙 (A.baseChange p).toScheme :=
  show (pullback.lift _ _ _ : pullback A.toOver.hom p ⟶ pullback A.toOver.hom p) = 𝟙 _ by
    refine pullback.hom_ext ?_ ?_ <;> simp

lemma baseChangeLift_comp {S T₁ T₂ T₃ : Scheme.{0}} (A : AbelianScheme S)
    (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S) (p₃ : T₃ ⟶ S) (φ : T₂ ⟶ T₁) (ψ : T₃ ⟶ T₂)
    (hφ : φ ≫ p₁ = p₂) (hψ : ψ ≫ p₂ = p₃) :
    baseChangeLift A p₂ p₃ ψ hψ ≫ baseChangeLift A p₁ p₂ φ hφ =
      baseChangeLift A p₁ p₃ (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ]) :=
  show (pullback.lift _ _ _ ≫ pullback.lift _ _ _ :
      pullback A.toOver.hom p₃ ⟶ pullback A.toOver.hom p₁) = pullback.lift _ _ _ by
    refine pullback.hom_ext ?_ ?_ <;> simp

lemma smooth_baseChange {S T : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (p : T ⟶ S) :
    SmoothOfRelativeDimension g (A.baseChange p).toOver.hom :=
  inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom p))

end Lib.HilbertModularForms.Geometry.Engine
