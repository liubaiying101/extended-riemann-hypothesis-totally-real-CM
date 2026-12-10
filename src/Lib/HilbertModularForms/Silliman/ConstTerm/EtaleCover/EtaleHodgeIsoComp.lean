module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Composition Coherence for Local Étale Hodge-Line Isomorphisms

Proves `hodgeLineEtaleIso_comp` (`hodgeLineEtaleIso R g (φ ≫ ψ) = ...`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

universe u

section Composition

private lemma fullSubcat_eqToHom_hom {C : Type*} [Category C] (P : ObjectProperty C)
    {X Y : ObjectProperty.FullSubcategory P} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

lemma fixedRankCotangentIso_comp (R : Type u) [CommRing R]
    {A B C : AbelianScheme (Spec (.of R))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    [SmoothOfRelativeDimension g C.toOver.hom] (φ : A ⟶ B) (ψ : B ⟶ C)
    [Etale (AbelianScheme.toOverHom φ).left] [Etale (AbelianScheme.toOverHom ψ).left] :
    let f := (AbelianScheme.toOverHom φ).left
    let k := (AbelianScheme.toOverHom ψ).left
    let E_C := abelianFixedRankRelDiff R C g
    have hcomp : (AbelianScheme.toOverHom (φ ≫ ψ)).left = f ≫ k := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]
    have : Etale (AbelianScheme.toOverHom (φ ≫ ψ)).left := by
      rw [hcomp]; exact inferInstance
    (fixedRankCotangentIso R g (φ ≫ ψ)).hom =
      eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_C) hcomp) ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f k).inv.app E_C ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback f).map (fixedRankCotangentIso R g ψ).hom ≫
        (fixedRankCotangentIso R g φ).hom := by
  intro f k E_C hcomp he
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
  let : C.toScheme.Over (Spec (.of R)) := ⟨C.toOver.hom⟩
  have hf : f.IsOver (Spec (.of R)) := ⟨Over.w (AbelianScheme.toOverHom φ)⟩
  have hk : k.IsOver (Spec (.of R)) := ⟨Over.w (AbelianScheme.toOverHom ψ)⟩
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, fixedRankCotangentIso,
    ObjectProperty.isoMk_hom, Iso.trans_hom, eqToIso.hom, asIso_hom,
    FiniteLocallyFreeSheaf.FixedRank.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom]
  have hcot : cotangentMap R (AbelianScheme.toOverHom (φ ≫ ψ)).left =
      eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj
        (C.toScheme.relativeDifferentials R)) hcomp) ≫
        (Scheme.Modules.pullbackComp f k).inv.app (C.toScheme.relativeDifferentials R) ≫
        (Scheme.Modules.pullback f).map (cotangentMap R k) ≫ cotangentMap R f := by
    have h1 := cotangentMap_comp R f k
    have h2 : cotangentMap R (AbelianScheme.toOverHom (φ ≫ ψ)).left =
        eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj
          (C.toScheme.relativeDifferentials R)) hcomp) ≫ cotangentMap R (f ≫ k) := by
      have : ∀ {h₁ h₂ : A.toScheme ⟶ C.toScheme} [h₁.IsOver (Spec (.of R))]
          [h₂.IsOver (Spec (.of R))] (w : h₁ = h₂),
          cotangentMap R h₁ = eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj
            (C.toScheme.relativeDifferentials R)) w) ≫ cotangentMap R h₂ := by
        intro h₁ h₂ _ _ w; subst w; simp
      exact this hcomp
    exact h2.trans (by rw [h1])
  have hMod : ∀ {u : A.toScheme ⟶ C.toScheme} (w : u = f ≫ k) [u.IsOver (Spec (.of R))]
      (hcot_u : cotangentMap R u =
        eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj
          (C.toScheme.relativeDifferentials R)) w) ≫
          (Scheme.Modules.pullbackComp f k).inv.app (C.toScheme.relativeDifferentials R) ≫
          (Scheme.Modules.pullback f).map (cotangentMap R k) ≫ cotangentMap R f),
      eqToHom (fixedRankPullback_obj_obj u g E_C) ≫
          eqToHom (congrArg (Scheme.Modules.pullback u).obj (abelianFixedRankRelDiff_obj_obj R C g)) ≫
          cotangentMap R u ≫
          eqToHom (abelianFixedRankRelDiff_obj_obj R A g).symm =
        ((eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_C) w) ≫
          (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f k).inv.app E_C).hom).hom ≫
          eqToHom (fixedRankPullback_obj_obj f g ((FiniteLocallyFreeSheaf.FixedRank.pullback k).obj E_C)) ≫
          (Scheme.Modules.pullback f).map
            (eqToHom (fixedRankPullback_obj_obj k g E_C) ≫
              eqToHom (congrArg (Scheme.Modules.pullback k).obj (abelianFixedRankRelDiff_obj_obj R C g)) ≫
              cotangentMap R k ≫
              eqToHom (abelianFixedRankRelDiff_obj_obj R B g).symm) ≫
          eqToHom (congrArg (Scheme.Modules.pullback f).obj (abelianFixedRankRelDiff_obj_obj R B g)) ≫
          cotangentMap R f ≫
          eqToHom (abelianFixedRankRelDiff_obj_obj R A g).symm := by
    intro u w _ hcot_u; subst w; rw [hcot_u]
    simp only [eqToHom_refl, Category.id_comp,
      ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.FixedRank.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, Functor.map_comp,
      fullSubcat_eqToHom_hom, eqToHom_map, Category.assoc]
    have hinv_nat := ((Scheme.Modules.pullbackComp f k).inv.naturality
      (eqToHom (abelianFixedRankRelDiff_obj_obj R C g)))
    dsimp only [Functor.comp_map, E_C] at hinv_nat ⊢
    simp only [eqToHom_map] at hinv_nat
    slice_lhs 2 3 => rw [hinv_nat]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hRHS := hMod hcomp hcot
  dsimp only [ObjectProperty.homMk]
  simp only [Category.assoc, fullSubcat_eqToHom_hom, eqToHom_trans_assoc] at hRHS ⊢
  exact hRHS

lemma abelianTopDiffEtaleIso_comp (R : Type u) [CommRing R]
    {A B C : AbelianScheme (Spec (.of R))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    [SmoothOfRelativeDimension g C.toOver.hom] (φ : A ⟶ B) (ψ : B ⟶ C)
    [Etale (AbelianScheme.toOverHom φ).left] [Etale (AbelianScheme.toOverHom ψ).left] :
    let f := (AbelianScheme.toOverHom φ).left
    let k := (AbelianScheme.toOverHom ψ).left
    have hcomp : (AbelianScheme.toOverHom (φ ≫ ψ)).left = f ≫ k := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]
    have : Etale (AbelianScheme.toOverHom (φ ≫ ψ)).left := by
      rw [hcomp]; exact inferInstance
    (abelianTopDiffEtaleIso R g (φ ≫ ψ)).hom =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (abelianTopDiff R C g)) hcomp) ≫
        (InvertibleSheaf.pullbackComp f k).inv.app (abelianTopDiff R C g) ≫
        (InvertibleSheaf.pullback f).map (abelianTopDiffEtaleIso R g ψ).hom ≫
        (abelianTopDiffEtaleIso R g φ).hom := by
  intro f k hcomp he
  let E_C := abelianFixedRankRelDiff R C g
  let M_C := (FiniteLocallyFreeSheaf.determinant C.toScheme g).obj E_C
  have hdet_comp := FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_comp f k E_C
  have hdet_nat := (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.naturality
    (fixedRankCotangentIso R g ψ).hom
  change (InvertibleSheaf.pullback f).map
        ((FiniteLocallyFreeSheaf.determinant B.toScheme g).map (fixedRankCotangentIso R g ψ).hom) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app (abelianFixedRankRelDiff R B g) =
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app
        ((FiniteLocallyFreeSheaf.FixedRank.pullback k).obj E_C) ≫
      (FiniteLocallyFreeSheaf.determinant A.toScheme g).map
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).map (fixedRankCotangentIso R g ψ).hom) at hdet_nat
  have hfc := fixedRankCotangentIso_comp R g φ ψ
  change (fixedRankCotangentIso R g (φ ≫ ψ)).hom =
      eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_C) hcomp) ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f k).inv.app E_C ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback f).map (fixedRankCotangentIso R g ψ).hom ≫
        (fixedRankCotangentIso R g φ).hom at hfc
  change (FiniteLocallyFreeSheaf.pullbackDeterminantIso
        (AbelianScheme.toOverHom (φ ≫ ψ)).left g).hom.app E_C ≫
      (FiniteLocallyFreeSheaf.determinant A.toScheme g).map (fixedRankCotangentIso R g (φ ≫ ψ)).hom =
    eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_C) hcomp) ≫
      (InvertibleSheaf.pullbackComp f k).inv.app M_C ≫
      (InvertibleSheaf.pullback f).map
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso k g).hom.app E_C ≫
          (FiniteLocallyFreeSheaf.determinant B.toScheme g).map (fixedRankCotangentIso R g ψ).hom) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app (abelianFixedRankRelDiff R B g) ≫
      (FiniteLocallyFreeSheaf.determinant A.toScheme g).map (fixedRankCotangentIso R g φ).hom
  rw [hfc]
  simp only [Functor.map_comp, Category.assoc]
  have hdet_eq : (FiniteLocallyFreeSheaf.pullbackDeterminantIso
        (AbelianScheme.toOverHom (φ ≫ ψ)).left g).hom.app E_C ≫
      (FiniteLocallyFreeSheaf.determinant A.toScheme g).map
        (eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_C) hcomp)) =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_C) hcomp) ≫
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso (f ≫ k) g).hom.app E_C := by
    have : ∀ {h₁ h₂ : A.toScheme ⟶ C.toScheme} (w : h₁ = h₂),
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso h₁ g).hom.app E_C ≫
          (FiniteLocallyFreeSheaf.determinant A.toScheme g).map
            (eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E_C) w)) =
          eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj M_C) w) ≫
            (FiniteLocallyFreeSheaf.pullbackDeterminantIso h₂ g).hom.app E_C := by
      intro h₁ h₂ w; subst w; simp
    exact this hcomp
  slice_lhs 1 2 => rw [hdet_eq]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [hdet_comp]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [← hdet_nat]
  simp only [Category.assoc]
  exact (rfl)

lemma hodgeLineEtaleIso_comp (R : Type u) [CommRing R]
    {A B C : AbelianScheme (Spec (.of R))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    [SmoothOfRelativeDimension g C.toOver.hom] (φ : A ⟶ B) (ψ : B ⟶ C)
    [Etale (AbelianScheme.toOverHom φ).left] [Etale (AbelianScheme.toOverHom ψ).left] :
    have : Etale (AbelianScheme.toOverHom (φ ≫ ψ)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]
      exact inferInstance
    hodgeLineEtaleIso R g (φ ≫ ψ) = hodgeLineEtaleIso R g ψ ≪≫ hodgeLineEtaleIso R g φ := by
  intro he
  apply Iso.ext; apply ObjectProperty.hom_ext
  let f := (AbelianScheme.toOverHom φ).left
  let k := (AbelianScheme.toOverHom ψ).left
  let M := (abelianTopDiff R C g).obj
  have hcomp : (AbelianScheme.toOverHom (φ ≫ ψ)).left = f ≫ k := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]
  have hz_φ : A.zeroSection ≫ f = B.zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ))
  have hz_ψ : B.zeroSection ≫ k = C.zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom ψ))
  have hz_comp : A.zeroSection ≫ (AbelianScheme.toOverHom (φ ≫ ψ)).left = C.zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom (φ ≫ ψ)))
  have hab := congrArg (fun (m : (InvertibleSheaf.pullback _).obj (abelianTopDiff R C g) ⟶ _) ↦
    m.hom) (abelianTopDiffEtaleIso_comp R g φ ψ)
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, fullSubcat_eqToHom_hom, Category.assoc] at hab
  rw [hodgeLineEtaleIso_hom_hom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    hodgeLineEtaleIso_hom_hom, hodgeLineEtaleIso_hom_hom]
  simp only [Category.assoc]
  have hid₁ : eqToHom (hodgeLine_obj R B g).symm ≫ eqToHom (hodgeLine_obj R B g) = 𝟙 _ := by simp
  rw [reassoc_of% hid₁]
  let e_φ := eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff R B g)).symm ≫
    (abelianTopDiffEtaleIso R g φ).hom.hom
  let e_ψ := eqToHom (InvertibleSheaf.pullback_obj_obj k (abelianTopDiff R C g)).symm ≫
    (abelianTopDiffEtaleIso R g ψ).hom.hom
  have hStep : ∀ {fk : A.toScheme ⟶ C.toScheme} (w : fk = f ≫ k)
      (hz_fk : A.zeroSection ≫ fk = C.zeroSection)
      (m₀ : ((InvertibleSheaf.pullback fk).obj (abelianTopDiff R C g)).obj ⟶
        (abelianTopDiff R A g).obj)
      (hm₀ : eqToHom (InvertibleSheaf.pullback_obj_obj fk (abelianTopDiff R C g)).symm ≫ m₀ =
        eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj M) w) ≫
          (Scheme.Modules.pullbackComp f k).inv.app M ≫
          (Scheme.Modules.pullback f).map e_ψ ≫ e_φ),
      eqToHom (hodgeLine_obj R C g) ≫
        (Scheme.Modules.pullbackCongr hz_fk.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp A.zeroSection fk).inv.app M ≫
        (Scheme.Modules.pullback A.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj fk (abelianTopDiff R C g)).symm ≫ m₀) ≫
        eqToHom (hodgeLine_obj R A g).symm =
      eqToHom (hodgeLine_obj R C g) ≫
        (Scheme.Modules.pullbackCongr hz_ψ.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp B.zeroSection k).inv.app M ≫
        (Scheme.Modules.pullback B.zeroSection).map e_ψ ≫
        (Scheme.Modules.pullbackCongr hz_φ.symm).hom.app (abelianTopDiff R B g).obj ≫
        (Scheme.Modules.pullbackComp A.zeroSection f).inv.app (abelianTopDiff R B g).obj ≫
        (Scheme.Modules.pullback A.zeroSection).map e_φ ≫
        eqToHom (hodgeLine_obj R A g).symm := by
    intro fk w hz_fk m₀ hm₀
    subst w
    rw [hm₀]
    simp only [eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc]
    have hinv_nat := ((Scheme.Modules.pullbackComp A.zeroSection f).inv.naturality e_ψ)
    have hcongr_nat := ((Scheme.Modules.pullbackCongr hz_φ.symm).hom.naturality e_ψ)
    dsimp only [Functor.comp_map] at hinv_nat hcongr_nat
    change (Scheme.Modules.pullback (A.zeroSection ≫ f)).map e_ψ ≫
        (Scheme.Modules.pullbackComp A.zeroSection f).inv.app (abelianTopDiff R B g).obj =
      (Scheme.Modules.pullbackComp A.zeroSection f).inv.app ((Scheme.Modules.pullback k).obj M) ≫
        (Scheme.Modules.pullback A.zeroSection).map ((Scheme.Modules.pullback f).map e_ψ) at hinv_nat
    change (Scheme.Modules.pullback B.zeroSection).map e_ψ ≫
        (Scheme.Modules.pullbackCongr hz_φ.symm).hom.app (abelianTopDiff R B g).obj =
      (Scheme.Modules.pullbackCongr hz_φ.symm).hom.app ((Scheme.Modules.pullback k).obj M) ≫
        (Scheme.Modules.pullback (A.zeroSection ≫ f)).map e_ψ at hcongr_nat
    have hcongr_comp : ∀ (b₀ : Spec (.of R) ⟶ B.toScheme) (hb₀ : A.zeroSection ≫ f = b₀)
        (hbc : b₀ ≫ k = C.zeroSection)
        (hz_eq : C.zeroSection = A.zeroSection ≫ (f ≫ k)),
        (Scheme.Modules.pullbackCongr hz_eq).hom.app M ≫
          eqToHom (by simp) ≫
          (Scheme.Modules.pullbackComp (A.zeroSection ≫ f) k).inv.app M =
        (Scheme.Modules.pullbackCongr hbc.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp b₀ k).inv.app M ≫
          (Scheme.Modules.pullbackCongr hb₀.symm).hom.app ((Scheme.Modules.pullback k).obj M) := by
      intro b₀ hb₀ hbc _; subst hb₀; simp [Scheme.Modules.pullbackCongr]
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
      A.zeroSection f k M]
    slice_lhs 2 4 => rw [hcongr_comp B.zeroSection hz_φ hz_ψ hz_fk.symm]
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [← hinv_nat]
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [← hcongr_nat]
    simp only [Category.assoc]
  exact hStep hcomp hz_comp (abelianTopDiffEtaleIso R g (φ ≫ ψ)).hom.hom (by
    dsimp [e_ψ, e_φ, M, f, k] at hab ⊢; rw [hab]; simp [eqToHom_map])

end Composition

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
