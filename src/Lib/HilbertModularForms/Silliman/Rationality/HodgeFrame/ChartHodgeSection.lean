module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSpecCoherence
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeOrbit
import Mathlib.Tactic.Lemma

/-!
# Chart Differential Wedge Sections (`ChartHodgeSection`)

1. `detPullbackIso R A g`: canonical isomorphism
   `⋀^g (A.zeroSection^* Ω¹_{A/R}) ≅ (hodgeLine R A g).obj` over `Spec (.of R)`.
2. `chartHodgeSection R A g U f`: algebraic top differential wedge `e^*(df_1 ∧ … ∧ df_g)` on
   `A.zeroSection ⁻¹ᵁ U ⊆ Spec (.of R)`.
3. Clean morphism decompositions (`detPullbackIso_hom_clean`, `detPullbackIso_inv_clean`,
   `abelianTopDiffMapIso_hom_clean`, `detPullbackIso_ℂ`) and exterior-power pullback helpers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

/-- Canonical isomorphism `⋀^g (e^* Ω¹_{A/R}) ≅ (hodgeLine R A g).obj` on `Spec (.of R)`. -/
def detPullbackIso (R : Type) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    (SheafOfModules.exteriorPower (Spec (.of R)).sheaf g).obj
      ((Scheme.Modules.pullback A.zeroSection).obj
        (letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
         A.toScheme.relativeDifferentials R)) ≅
      (hodgeLine R A g).obj :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  let E := (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g)
  have hE : (Scheme.Modules.pullback A.zeroSection).obj (A.toScheme.relativeDifferentials R) =
      E.obj.obj := by
    dsimp only [E]
    rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  (SheafOfModules.exteriorPower (Spec (.of R)).sheaf g).mapIso (eqToIso hE) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E).symm ≪≫
    (SheafOfModules.isInvertible (Spec (.of R))).ι.mapIso
      (((FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).app
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g)).symm)

/-- Wedge section `e^*(df_1 ∧ … ∧ df_g)` of `hodgeLine R A g` on `A.zeroSection ⁻¹ᵁ U`. -/
def chartHodgeSection (R : Type) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (U : A.toScheme.Opens)
    (f : Fin g → Γ(A.toScheme, U)) :
    Γ((hodgeLine R A g).obj, A.zeroSection ⁻¹ᵁ U) :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  Scheme.Modules.Hom.app (detPullbackIso R A g).hom (A.zeroSection ⁻¹ᵁ U)
    (((Scheme.Modules.pullback A.zeroSection).obj (A.toScheme.relativeDifferentials R)).exteriorPowerMk
      (R := (Spec (.of R)).sheaf) (op (A.zeroSection ⁻¹ᵁ U))
      fun j ↦ A.zeroSection.pullbackSections (A.toScheme.relativeDifferentials R) U
        ((A.toScheme.universalDerivation R).d (X := op U) (f j)))

lemma pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk
    {X Y : Scheme.{0}} (φ : X ⟶ Y) (g : ℕ) (M : Y.Modules) (V : Y.Opens) (W : X.Opens)
    (hWV : W ≤ φ ⁻¹ᵁ V) (m : Fin g → Γ(M, V)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app M) W
        (φ.pullbackSectionsLE _ V W hWV (M.exteriorPowerMk (R := Y.sheaf) (op V) m)) =
      ((Scheme.Modules.pullback φ).obj M).exteriorPowerMk (R := X.sheaf) (op W)
        (fun j ↦ φ.pullbackSectionsLE M V W hWV (m j)) := by
  have hunit := Scheme.Modules.unit_comp_pushforward_map_pullbackExteriorPowerComparison_app φ g M
  have hL : Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app M) (φ ⁻¹ᵁ V)
      (φ.pullbackSections _ V (M.exteriorPowerMk (R := Y.sheaf) (op V) m)) =
      ((Scheme.Modules.pullback φ).obj M).exteriorPowerMk (R := X.sheaf) (op (φ ⁻¹ᵁ V))
        (fun j ↦ φ.pullbackSections M V (m j)) := by
    have hu := congrArg
      (fun α ↦ Scheme.Modules.Hom.app α V (M.exteriorPowerMk (R := Y.sheaf) (op V) m)) hunit
    have hfull' : Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app M) (φ ⁻¹ᵁ V)
        (φ.pullbackSections _ V (M.exteriorPowerMk (R := Y.sheaf) (op V) m)) =
        Scheme.Modules.Hom.app
          ((SheafOfModules.pushforwardExteriorPowerComparison φ.toRingCatSheafHom g).app
            ((Scheme.Modules.pullback φ).obj M)) V
          (Scheme.Modules.Hom.app
            ((SheafOfModules.exteriorPower Y.sheaf g).map
              ((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M)) V
            (M.exteriorPowerMk (R := Y.sheaf) (op V) m)) := by
      erw [Scheme.Hom.pullbackSections_apply]
      erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.pushforward_map_app,
        ← Scheme.Modules.Hom.comp_app]
      erw [hunit, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hfull']
    erw [SheafOfModules.exteriorPower_map_val_app_mk (R := Y.sheaf) g
      ((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M) (op V) m]
    erw [SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
      (S := Y.sheaf) (R := X.sheaf) φ.toRingCatSheafHom g ((Scheme.Modules.pullback φ).obj M)
      (op V) _]
    change ((Scheme.Modules.pullback φ).obj M).exteriorPowerMk (R := X.sheaf) (op (φ ⁻¹ᵁ V)) _ = _
    congr 1
    funext j
    exact (Scheme.Hom.pullbackSections_apply φ M V (m j)).symm
  erw [Scheme.Hom.pullbackSectionsLE_apply]
  have hn := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app M).val (homOfLE hWV).op
    (φ.pullbackSections _ V (M.exteriorPowerMk (R := Y.sheaf) (op V) m))
  let W_X : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf g
  have hn' : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app M) W
      (((Scheme.Modules.pullback φ).obj ((SheafOfModules.exteriorPower Y.sheaf g).obj M)).presheaf.map
        (homOfLE hWV).op
        (φ.pullbackSections _ V (M.exteriorPowerMk (R := Y.sheaf) (op V) m))) =
      (W_X.obj ((Scheme.Modules.pullback φ).obj M)).val.map
        (homOfLE hWV).op
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app M)
          (φ ⁻¹ᵁ V) (φ.pullbackSections _ V (M.exteriorPowerMk (R := Y.sheaf) (op V) m))) := hn
  rw [hn', hL]
  erw [SheafOfModules.exteriorPower_obj_map_mk ((Scheme.Modules.pullback φ).obj M) (homOfLE hWV).op]
  congr 1
  funext j
  exact (Scheme.Hom.pullbackSectionsLE_apply φ M V W hWV (m j)).symm

lemma pullbackCongr_comp_pullbackExteriorPowerComparison {X Y : Scheme.{0}}
    {f f' : X ⟶ Y} (h : f = f') (g : ℕ) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app ((SheafOfModules.exteriorPower Y.sheaf g).obj M) ≫
      (Scheme.Modules.pullbackExteriorPowerComparison f' g).app M =
    (Scheme.Modules.pullbackExteriorPowerComparison f g).app M ≫
      (SheafOfModules.exteriorPower X.sheaf g).map ((Scheme.Modules.pullbackCongr h).hom.app M) := by
  subst h
  let W_Y : Y.Modules ⥤ Y.Modules := SheafOfModules.exteriorPower Y.sheaf g
  let W_X : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf g
  change (Scheme.Modules.pullbackCongr rfl).hom.app (W_Y.obj M) ≫ _ = _ ≫ W_X.map _
  dsimp [Scheme.Modules.pullbackCongr]
  rw [Category.id_comp, W_X.map_id, Category.comp_id]

lemma pullbackExteriorPowerComparison_inv_comp_pullbackComp {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (h : Y ⟶ Z) (g : ℕ) (M : Z.Modules) :
    (Scheme.Modules.pullback f).map
        (inv ((Scheme.Modules.pullbackExteriorPowerComparison h g).app M)) ≫
      (Scheme.Modules.pullbackComp f h).hom.app ((SheafOfModules.exteriorPower Z.sheaf g).obj M) ≫
      (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ h) g).app M =
    (Scheme.Modules.pullbackExteriorPowerComparison f g).app ((Scheme.Modules.pullback h).obj M) ≫
      (SheafOfModules.exteriorPower X.sheaf g).map
        ((Scheme.Modules.pullbackComp f h).hom.app M) := by
  let W₁ : Z.Modules ⥤ Z.Modules := SheafOfModules.exteriorPower Z.sheaf g
  let W₃ : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf g
  have hc := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp f h g M
  change (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ h) g).app M ≫
      W₃.map ((Scheme.Modules.pullbackComp f h).inv.app M) =
    (Scheme.Modules.pullbackComp f h).inv.app (W₁.obj M) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackExteriorPowerComparison h g).app M) ≫
      (Scheme.Modules.pullbackExteriorPowerComparison f g).app ((Scheme.Modules.pullback h).obj M) at hc
  have hc1 := congrArg (fun k ↦ k ≫ W₃.map ((Scheme.Modules.pullbackComp f h).hom.app M)) hc
  change _ ≫ W₃.map _ ≫ W₃.map _ = _ at hc1
  rw [Category.assoc, ← W₃.map_comp, Iso.inv_hom_id_app, W₃.map_id, Category.comp_id] at hc1
  change (Scheme.Modules.pullback f).map _ ≫
      (Scheme.Modules.pullbackComp f h).hom.app (W₁.obj M) ≫ _ =
    _ ≫ W₃.map _
  rw [hc1]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Underlying fixed-rank relative differentials sheaf of an abelian scheme. -/
abbrev abFixedRelDiff (R : Type) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    FiniteLocallyFreeSheaf.FixedRank A.toScheme g :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g

/-- Pullback square over `Algebra` induced by `φ : Spec (.of ℂ) ⟶ Spec (.of R)`. -/
lemma isPullback_of_specℂ {R : Type} [CommRing R] {A : AbelianScheme (Spec (.of R))}
    {B : AbelianScheme (Spec (.of ℂ))} {φ : Spec (.of ℂ) ⟶ Spec (.of R)}
    {p_φ : B.toScheme ⟶ A.toScheme} (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
    IsPullback p_φ (B.toScheme ↘ Spec (.of ℂ)) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R ℂ _ _ (Spec.preimage φ).hom.toAlgebra))) := by
  rw [RingHom.algebraMap_toAlgebra (Spec.preimage φ).hom, CommRingCat.ofHom_hom, Spec.map_preimage]
  exact H

lemma detPullbackIso_hom_clean {R : Type} [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    (detPullbackIso R A g).hom =
      letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
      inv ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app
          (A.toScheme.relativeDifferentials R)) ≫
        (Scheme.Modules.pullback A.zeroSection).map
          ((SheafOfModules.exteriorPower A.toScheme.sheaf g).map
              (eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
                R A.toScheme g).symm) ≫
            eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj
              (abFixedRelDiff R A g)).symm) ≫
        eqToHom (hodgeLine_obj R A g).symm := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  let EA₀ := abFixedRelDiff R A g
  let h_rel : EA₀.obj.obj = A.toScheme.relativeDifferentials R :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A.toScheme g
  let E := (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj EA₀
  have hE : (Scheme.Modules.pullback A.zeroSection).obj (A.toScheme.relativeDifferentials R) =
      E.obj.obj := by
    dsimp only [E, EA₀, abFixedRelDiff]
    erw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  have hnat := (Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).naturality
    (eqToHom h_rel.symm)
  let W_S : (Spec (.of R)).Modules ⥤ (Spec (.of R)).Modules :=
    SheafOfModules.exteriorPower (Spec (.of R)).sheaf g
  let W_A : A.toScheme.Modules ⥤ A.toScheme.Modules :=
    SheafOfModules.exteriorPower A.toScheme.sheaf g
  have hnat' : inv ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app
        (A.toScheme.relativeDifferentials R)) ≫
      (Scheme.Modules.pullback A.zeroSection).map (W_A.map (eqToHom h_rel.symm)) =
      W_S.map ((Scheme.Modules.pullback A.zeroSection).map (eqToHom h_rel.symm)) ≫
      inv ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app EA₀.obj.obj) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app
      (A.toScheme.relativeDifferentials R)), IsIso.hom_inv_id_assoc]
    rw [← cancel_mono ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app EA₀.obj.obj)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    change _ = _ ≫ W_S.map ((Scheme.Modules.pullback A.zeroSection).map (eqToHom h_rel.symm))
    exact hnat
  rw [show detPullbackIso R A g =
      W_S.mapIso (eqToIso hE) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E).symm ≪≫
        (SheafOfModules.isInvertible (Spec (.of R))).ι.mapIso
          (((FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).app EA₀).symm) from rfl]
  dsimp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, ObjectProperty.ι_map]
  erw [FiniteLocallyFreeSheaf.pullbackDeterminantIso_inv_app_hom]
  rw [show W_S.map (eqToHom hE) = eqToHom (congrArg W_S.obj hE) from eqToHom_map W_S hE]
  simp only [eqToHom_trans_assoc]
  have hL_eq : eqToHom (show W_S.obj ((Scheme.Modules.pullback A.zeroSection).obj
      (A.toScheme.relativeDifferentials R)) =
      W_S.obj ((Scheme.Modules.pullback A.zeroSection).obj EA₀.obj.obj) from
      congrArg (fun M ↦ W_S.obj ((Scheme.Modules.pullback A.zeroSection).obj M)) h_rel.symm) =
      W_S.map ((Scheme.Modules.pullback A.zeroSection).map (eqToHom h_rel.symm)) := by
    rw [eqToHom_map, eqToHom_map]
  erw [hL_eq, ← reassoc_of% hnat']
  congr 1
  erw [CategoryTheory.Functor.map_comp, Category.assoc]
  congr 1
  erw [eqToHom_map (Scheme.Modules.pullback A.zeroSection), eqToHom_trans]
  rfl

lemma detPullbackIso_inv_clean {R : Type} [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    (detPullbackIso R A g).inv =
      letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
      eqToHom (hodgeLine_obj R A g) ≫
        (Scheme.Modules.pullback A.zeroSection).map
          (eqToHom (show (abelianTopDiff R A g).obj =
              (SheafOfModules.exteriorPower A.toScheme.sheaf g).obj
                (abFixedRelDiff R A g).obj.obj by
                dsimp only [abelianTopDiff, abFixedRelDiff]
                exact FiniteLocallyFreeSheaf.determinant_obj_obj (abFixedRelDiff R A g)) ≫
            (SheafOfModules.exteriorPower A.toScheme.sheaf g).map
              (eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
                R A.toScheme g))) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app
          (A.toScheme.relativeDifferentials R) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  let W_A : A.toScheme.Modules ⥤ A.toScheme.Modules :=
    SheafOfModules.exteriorPower A.toScheme.sheaf g
  let rhs : (hodgeLine R A g).obj ⟶
      (SheafOfModules.exteriorPower (Spec (.of R)).sheaf g).obj
        ((Scheme.Modules.pullback A.zeroSection).obj (A.toScheme.relativeDifferentials R)) :=
    eqToHom (hodgeLine_obj R A g) ≫
      (Scheme.Modules.pullback A.zeroSection).map
        (eqToHom (show (abelianTopDiff R A g).obj =
            (SheafOfModules.exteriorPower A.toScheme.sheaf g).obj
              (abFixedRelDiff R A g).obj.obj by
              dsimp only [abelianTopDiff, abFixedRelDiff]
              exact FiniteLocallyFreeSheaf.determinant_obj_obj (abFixedRelDiff R A g)) ≫
          W_A.map
            (eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
              R A.toScheme g))) ≫
      (Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app
        (A.toScheme.relativeDifferentials R)
  have hprod : rhs ≫ (detPullbackIso R A g).hom = 𝟙 (hodgeLine R A g).obj := by
    dsimp only [rhs]
    rw [detPullbackIso_hom_clean]
    erw [Category.assoc, Category.assoc]
    erw [IsIso.hom_inv_id_assoc]
    change eqToHom _ ≫ (Scheme.Modules.pullback A.zeroSection).map (eqToHom _ ≫ W_A.map (eqToHom _)) ≫
      (Scheme.Modules.pullback A.zeroSection).map (W_A.map (eqToHom _) ≫ eqToHom _) ≫ eqToHom _ = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp_assoc, Category.assoc, ← W_A.map_comp_assoc, eqToHom_trans,
      eqToHom_refl, W_A.map_id, Category.id_comp, eqToHom_trans]
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  rw [← Category.id_comp (detPullbackIso R A g).inv]
  erw [← hprod, Category.assoc, (detPullbackIso R A g).hom_inv_id, Category.comp_id]

lemma abelianTopDiffMapIso_hom_clean {R : Type} [CommRing R]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of ℂ))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of ℂ) ⟶ Spec (.of R)) (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ) :
    (abelianTopDiffMapIso g φ p_φ H).hom.hom =
      letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
      haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
      haveI : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of ℂ)) := ‹_›
      letI : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
      eqToHom (InvertibleSheaf.pullback_obj_obj p_φ (abelianTopDiff R A g)) ≫
        (Scheme.Modules.pullback p_φ).map
          (eqToHom (show (abelianTopDiff R A g).obj =
              (SheafOfModules.exteriorPower A.toScheme.sheaf g).obj
                (abFixedRelDiff R A g).obj.obj by
                dsimp only [abelianTopDiff, abFixedRelDiff]
                exact FiniteLocallyFreeSheaf.determinant_obj_obj (abFixedRelDiff R A g)) ≫
            (SheafOfModules.exteriorPower A.toScheme.sheaf g).map
              (eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
                R A.toScheme g))) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app
          (A.toScheme.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower B.toScheme.sheaf g).map
          (relativeDifferentialsPullbackHom (isPullback_of_specℂ H).toCommSq) ≫
        (SheafOfModules.exteriorPower B.toScheme.sheaf g).map
          (eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
            ℂ B.toScheme g).symm) ≫
        eqToHom (show (SheafOfModules.exteriorPower B.toScheme.sheaf g).obj
            (abFixedRelDiff ℂ B g).obj.obj = (abelianTopDiff ℂ B g).obj by
              dsimp only [abelianTopDiff, abFixedRelDiff]
              exact (FiniteLocallyFreeSheaf.determinant_obj_obj (abFixedRelDiff ℂ B g)).symm) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let a : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
  let _ : Algebra R ℂ := a
  let H' := isPullback_of_specℂ H
  let EA₀ := abFixedRelDiff R A g
  let EB₀ := abFixedRelDiff ℂ B g
  let W_B : B.toScheme.Modules ⥤ B.toScheme.Modules :=
    SheafOfModules.exteriorPower B.toScheme.sheaf g
  let h_relA := FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A.toScheme g
  let h_relB := FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj ℂ B.toScheme g
  rw [show abelianTopDiffMapIso g φ p_φ H =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso p_φ g).app EA₀ ≪≫
      (FiniteLocallyFreeSheaf.determinant B.toScheme g).mapIso
        (fixedRankRelDiffIso a A.toScheme B.toScheme g H') from rfl]
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom]
  erw [FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_hom,
    FiniteLocallyFreeSheaf.determinant_map_hom]
  have hfx : (fixedRankRelDiffIso a A.toScheme B.toScheme g H').hom.hom.hom =
      eqToHom (show ((FiniteLocallyFreeSheaf.FixedRank.pullback p_φ).obj EA₀).obj.obj =
        (Scheme.Modules.pullback p_φ).obj (A.toScheme.relativeDifferentials R) by
          erw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj, h_relA]) ≫
        (relativeDifferentialsBaseChangeIso H').hom ≫ eqToHom h_relB.symm := rfl
  rw [hfx, relativeDifferentialsBaseChangeIso_hom H']
  have hnat_p := (Scheme.Modules.pullbackExteriorPowerComparison p_φ g).naturality
    (eqToHom h_relA)
  rw [Category.assoc, Category.assoc]
  erw [(SheafOfModules.exteriorPower B.toScheme.sheaf g).map_comp,
    (SheafOfModules.exteriorPower B.toScheme.sheaf g).map_comp]
  have hmid : (Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app EA₀.obj.obj ≫
      eqToHom (show W_B.obj ((Scheme.Modules.pullback p_φ).obj EA₀.obj.obj) =
        W_B.obj ((Scheme.Modules.pullback p_φ).obj (A.toScheme.relativeDifferentials R)) from
        congrArg (fun M ↦ W_B.obj ((Scheme.Modules.pullback p_φ).obj M)) h_relA) =
      (Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app EA₀.obj.obj ≫
      W_B.map ((Scheme.Modules.pullback p_φ).map (eqToHom h_relA)) := by
    rw [eqToHom_map, eqToHom_map]
  erw [eqToHom_trans_assoc]
  erw [eqToHom_map (SheafOfModules.exteriorPower B.toScheme.sheaf g)]
  conv_lhs => arg 2; arg 2; arg 2; erw [Category.assoc]
  erw [eqToHom_trans_assoc,
    ← Category.assoc ((Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app EA₀.obj.obj),
    hmid, Category.assoc, ← reassoc_of% hnat_p]
  erw [CategoryTheory.Functor.map_comp, Category.assoc]
  conv_rhs =>
    erw [eqToHom_map (Scheme.Modules.pullback p_φ), eqToHom_trans_assoc]
  rfl

lemma detPullbackIso_ℂ (B : AbelianScheme (Spec (.of ℂ))) (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] :
    detPullbackIso ℂ B g = cotangentDetIso B g :=
  rfl

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
