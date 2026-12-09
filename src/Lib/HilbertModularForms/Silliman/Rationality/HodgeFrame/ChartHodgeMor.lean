module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeSection
import Mathlib.Tactic.Lemma

/-!
# Morphism Coherence for Pullback of Chart Differential Wedges (`ChartHodgeMor`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

/-- Canonical relative-differentials comparison morphism at the zero section under base change. -/
def chartEtaRel {R : Type} [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (φ : Spec (.of ℂ) ⟶ Spec (.of R)) (B : AbelianScheme (Spec (.of ℂ)))
    (p_φ : B.toScheme ⟶ A.toScheme) (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
    let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
    (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback A.zeroSection).obj
      (A.toScheme.relativeDifferentials R)) ⟶
      (Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials ℂ) :=
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
  let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
  let ΩA := A.toScheme.relativeDifferentials R
  (Scheme.Modules.pullbackComp φ A.zeroSection).hom.app ΩA ≫
    (Scheme.Modules.pullbackCongr hz.symm).hom.app ΩA ≫
    (Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.app ΩA ≫
    (Scheme.Modules.pullback B.zeroSection).map
      (relativeDifferentialsPullbackHom (isPullback_of_specℂ H).toCommSq)

/-- Morphism-level compatibility between `detPullbackIso`, `hodgeLineMapIso`, and `chartEtaRel`. -/
lemma pullback_chart_hcomp_mor {R : Type} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (φ : Spec (.of ℂ) ⟶ Spec (.of R)) (B : AbelianScheme (Spec (.of ℂ)))
    [New.AddObj B.toOver] [SmoothOfRelativeDimension g B.toOver.hom]
    (p_φ : B.toScheme ⟶ A.toScheme) (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let ΩA := A.toScheme.relativeDifferentials R
    (Scheme.Modules.pullback φ).map (detPullbackIso R A g).hom ≫
      (eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≫
        (hodgeLineMapIso g φ p_φ H hz).hom.hom) ≫ (detPullbackIso ℂ B g).inv =
      (Scheme.Modules.pullbackExteriorPowerComparison φ g).app
        ((Scheme.Modules.pullback A.zeroSection).obj ΩA) ≫
      (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map
        (chartEtaRel A φ B p_φ H hz) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
  let H' := isPullback_of_specℂ H
  let ΩA := A.toScheme.relativeDifferentials R
  let ΩB := B.toScheme.relativeDifferentials ℂ
  let EA₀ := abFixedRelDiff R A g
  let EB₀ := abFixedRelDiff ℂ B g
  have h_relA : EA₀.obj.obj = ΩA :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A.toScheme g
  have h_relB : EB₀.obj.obj = ΩB :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj ℂ B.toScheme g
  have hdetA : (abelianTopDiff R A g).obj =
      (SheafOfModules.exteriorPower A.toScheme.sheaf g).obj EA₀.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj EA₀
  have hdetB : (SheafOfModules.exteriorPower B.toScheme.sheaf g).obj EB₀.obj.obj =
      (abelianTopDiff ℂ B g).obj :=
    (FiniteLocallyFreeSheaf.determinant_obj_obj EB₀).symm
  let tA := (SheafOfModules.exteriorPower A.toScheme.sheaf g).map (eqToHom h_relA.symm) ≫
    eqToHom hdetA.symm
  let tA_inv := eqToHom hdetA ≫
    (SheafOfModules.exteriorPower A.toScheme.sheaf g).map (eqToHom h_relA)
  have htA_id : tA ≫ tA_inv = 𝟙 _ := by
    let W_A : A.toScheme.Modules ⥤ A.toScheme.Modules :=
      SheafOfModules.exteriorPower A.toScheme.sheaf g
    change (W_A.map (eqToHom h_relA.symm) ≫ eqToHom hdetA.symm) ≫
      (eqToHom hdetA ≫ W_A.map (eqToHom h_relA)) = 𝟙 _
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← W_A.map_comp,
      eqToHom_trans, eqToHom_refl, W_A.map_id]
  have hmap_pb : ∀ {X Y : Scheme.{0}} (ψ : X ⟶ Y) {M N P : Y.Modules} (a : M ⟶ N) (b : N ⟶ P),
      (Scheme.Modules.pullback ψ).map (a ≫ b) =
        (Scheme.Modules.pullback ψ).map a ≫ (Scheme.Modules.pullback ψ).map b :=
    fun {_ _} ψ {_ _ _} a b ↦ (Scheme.Modules.pullback ψ).map_comp a b
  have hmap_pb_eq : ∀ {X Y : Scheme.{0}} (ψ : X ⟶ Y) {M N : Y.Modules} (p : M = N),
      (Scheme.Modules.pullback ψ).map (eqToHom p) = eqToHom (congrArg _ p) :=
    fun {_ _} ψ {_ _} p ↦ eqToHom_map (Scheme.Modules.pullback ψ) p
  have h_pb_detA_comp : ∀ {M : (Spec (.of ℂ)).Modules}
      (k : (Scheme.Modules.pullback φ).obj (hodgeLine R A g).obj ⟶ M),
      (Scheme.Modules.pullback φ).map (detPullbackIso R A g).hom ≫ k =
      (Scheme.Modules.pullback φ).map
        (inv ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app ΩA)) ≫
        (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullback A.zeroSection).map tA) ≫
        eqToHom (congrArg ((Scheme.Modules.pullback φ).obj) (hodgeLine_obj R A g).symm) ≫ k := by
    intro M k
    rw [detPullbackIso_hom_clean]
    erw [hmap_pb φ, hmap_pb φ, hmap_pb_eq φ, Category.assoc, Category.assoc]
  have h_pb_detB : (detPullbackIso ℂ B g).inv =
      eqToHom (hodgeLine_obj ℂ B g) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom hdetB.symm ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB :=
    detPullbackIso_inv_clean B g
  have h_pb_ab_comp : ∀ {M : (Spec (.of ℂ)).Modules}
      (k : (Scheme.Modules.pullback B.zeroSection).obj (abelianTopDiff ℂ B g).obj ⟶ M),
      (Scheme.Modules.pullback B.zeroSection).map (abelianTopDiffMapIso g φ p_φ H).hom.hom ≫ k =
      eqToHom (congrArg ((Scheme.Modules.pullback B.zeroSection).obj)
        (InvertibleSheaf.pullback_obj_obj p_φ (abelianTopDiff R A g))) ≫
        (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA_inv) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app ΩA) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((SheafOfModules.exteriorPower B.toScheme.sheaf g).map
            (relativeDifferentialsPullbackHom H'.toCommSq) ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB.symm) ≫
            eqToHom hdetB) ≫ k := by
    intro M k
    rw [abelianTopDiffMapIso_hom_clean]
    erw [hmap_pb B.zeroSection, hmap_pb B.zeroSection, hmap_pb B.zeroSection,
      hmap_pb_eq B.zeroSection]
    simp only [Category.assoc]
    rfl
  have h_mid :
      eqToHom (congrArg ((Scheme.Modules.pullback φ).obj) (hodgeLine_obj R A g).symm) ≫
        (eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≫
          (hodgeLineMapIso g φ p_φ H hz).hom.hom) ≫ (detPullbackIso ℂ B g).inv =
      (Scheme.Modules.pullbackComp φ A.zeroSection).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA_inv) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app ΩA) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((SheafOfModules.exteriorPower B.toScheme.sheaf g).map
            (relativeDifferentialsPullbackHom H'.toCommSq) ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB.symm) ≫
            eqToHom hdetB) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom hdetB.symm ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB := by
    have heq_r : ∀ {M N P : (Spec (.of ℂ)).Modules} (p : M = N) (f : M ⟶ P),
        eqToHom p ≫ eqToHom p.symm ≫ f = f := fun p f ↦ by subst p; simp
    have h_mid0 : (eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≫
        (hodgeLineMapIso g φ p_φ H hz).hom.hom) =
      (eqToHom (congrArg ((Scheme.Modules.pullback φ).obj) (hodgeLine_obj R A g)) ≫
        (Scheme.Modules.pullbackComp φ A.zeroSection).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.app (abelianTopDiff R A g).obj ≫
        eqToHom (congrArg ((Scheme.Modules.pullback B.zeroSection).obj)
          (InvertibleSheaf.pullback_obj_obj p_φ (abelianTopDiff R A g)).symm) ≫
        (Scheme.Modules.pullback B.zeroSection).map (abelianTopDiffMapIso g φ p_φ H).hom.hom ≫
        eqToHom (hodgeLine_obj ℂ B g).symm :
        (Scheme.Modules.pullback φ).obj (hodgeLine R A g).obj ⟶ (hodgeLine ℂ B g).obj) := by
      rw [hodgeLineMapIso_hom_hom, hmap_pb_eq φ, hmap_pb B.zeroSection, hmap_pb_eq B.zeroSection]
      erw [← Category.assoc (eqToHom _), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl
    have h_end : (Scheme.Modules.pullback B.zeroSection).map (abelianTopDiffMapIso g φ p_φ H).hom.hom ≫
        eqToHom (hodgeLine_obj ℂ B g).symm ≫ (detPullbackIso ℂ B g).inv =
        eqToHom (congrArg ((Scheme.Modules.pullback B.zeroSection).obj)
          (InvertibleSheaf.pullback_obj_obj p_φ (abelianTopDiff R A g))) ≫
        (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA_inv) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app ΩA) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((SheafOfModules.exteriorPower B.toScheme.sheaf g).map
            (relativeDifferentialsPullbackHom H'.toCommSq) ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB.symm) ≫
            eqToHom hdetB) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom hdetB.symm ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB := by
      rw [h_pb_detB]; erw [heq_r (hodgeLine_obj ℂ B g).symm]; erw [h_pb_ab_comp]
    have h_assoc7 : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : (Spec (.of ℂ)).Modules}
        (f1 : X₀ ⟶ X₁) (f2 : X₁ ⟶ X₂) (f3 : X₂ ⟶ X₃) (f4 : X₃ ⟶ X₄)
        (f5 : X₄ ⟶ X₅) (f6 : X₅ ⟶ X₆) (f7 : X₆ ⟶ X₇) (k : X₇ ⟶ X₈),
        (f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7) ≫ k =
          f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7 ≫ k := by
      intros; simp only [Category.assoc]
    have heq_id : ∀ {M P : (Spec (.of ℂ)).Modules} (p : M = M) (f : M ⟶ P),
        eqToHom p ≫ f = f := fun p f ↦ by simp
    erw [congrArg (· ≫ (detPullbackIso ℂ B g).inv) h_mid0, h_assoc7, h_end]
    erw [heq_id, heq_id]
  erw [h_pb_detA_comp, h_mid]
  have hn1 := ((Scheme.Modules.pullbackComp φ A.zeroSection).hom.naturality tA)
  have hn2 := ((Scheme.Modules.pullbackCongr hz.symm).hom.naturality tA)
  have hn3 := ((Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.naturality tA)
  change (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullback A.zeroSection).map tA) ≫ _ = _
    at hn1
  change (Scheme.Modules.pullback (φ ≫ A.zeroSection)).map tA ≫ _ = _ at hn2
  change _ = _ ≫ (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA)
    at hn3
  erw [reassoc_of% hn1]
  erw [reassoc_of% hn2]
  erw [reassoc_of% hn3]
  have ht_pb : (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA) ≫
      (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA_inv) =
      𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, htA_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  erw [reassoc_of% ht_pb]
  have hid_B : ((relativeDifferentialsPullbackHom H'.toCommSq ≫ eqToHom h_relB.symm) ≫
      eqToHom h_relB) = relativeDifferentialsPullbackHom H'.toCommSq := by simp
  have hB_clean : (Scheme.Modules.pullback B.zeroSection).map
        ((SheafOfModules.exteriorPower B.toScheme.sheaf g).map
          (relativeDifferentialsPullbackHom H'.toCommSq) ≫
          (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB.symm) ≫
          eqToHom hdetB) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom hdetB.symm ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB =
      (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app
        ((Scheme.Modules.pullback p_φ).obj ΩA) ≫
        (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map
          ((Scheme.Modules.pullback B.zeroSection).map
            (relativeDifferentialsPullbackHom H'.toCommSq)) := by
    let W_B : B.toScheme.Modules ⥤ B.toScheme.Modules :=
      SheafOfModules.exteriorPower B.toScheme.sheaf g
    have hid_det : eqToHom hdetB ≫ eqToHom hdetB.symm ≫ W_B.map (eqToHom h_relB) =
        W_B.map (eqToHom h_relB) := by
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hm : (W_B.map (relativeDifferentialsPullbackHom H'.toCommSq) ≫
        W_B.map (eqToHom h_relB.symm) ≫ eqToHom hdetB) ≫
        (eqToHom hdetB.symm ≫ W_B.map (eqToHom h_relB)) =
        W_B.map (relativeDifferentialsPullbackHom H'.toCommSq) := by
      erw [Category.assoc, Category.assoc, hid_det, ← W_B.map_comp, ← W_B.map_comp,
        ← Category.assoc, hid_B]
    have hpb_hm : (Scheme.Modules.pullback B.zeroSection).map
          (W_B.map (relativeDifferentialsPullbackHom H'.toCommSq) ≫
            W_B.map (eqToHom h_relB.symm) ≫ eqToHom hdetB) ≫
          (Scheme.Modules.pullback B.zeroSection).map
            (eqToHom hdetB.symm ≫ W_B.map (eqToHom h_relB)) =
          (Scheme.Modules.pullback B.zeroSection).map
            ((SheafOfModules.exteriorPower B.toScheme.sheaf g).map
              (relativeDifferentialsPullbackHom H'.toCommSq)) := by
      rw [← CategoryTheory.Functor.map_comp, hm]
    erw [reassoc_of% hpb_hm]
    have hnat := ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).naturality
      (relativeDifferentialsPullbackHom H'.toCommSq)).symm
    erw [hnat]
    rfl
  erw [hB_clean]
  have h_a3 : ∀ {X₀ X₁ X₂ X₃ : (Spec (.of ℂ)).Modules} (x : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (z : X₂ ⟶ X₃),
      (x ≫ y) ≫ z = x ≫ y ≫ z := fun _ _ _ ↦ Category.assoc _ _ _
  have hcomp_B := (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp
    B.zeroSection p_φ g ΩA).symm
  erw [reassoc_of% hcomp_B,
    h_a3 ((Scheme.Modules.pullbackExteriorPowerComparison (B.zeroSection ≫ p_φ) g).app ΩA)]
  have hcongr_hz := pullbackCongr_comp_pullbackExteriorPowerComparison hz.symm g ΩA
  erw [reassoc_of% hcongr_hz,
    h_a3 ((Scheme.Modules.pullbackExteriorPowerComparison (φ ≫ A.zeroSection) g).app ΩA)]
  have hcomp_A := pullbackExteriorPowerComparison_inv_comp_pullbackComp φ A.zeroSection g ΩA
  erw [reassoc_of% hcomp_A]
  erw [h_a3 ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app
    ((Scheme.Modules.pullback A.zeroSection).obj ΩA))]
  let W_ℂ : (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules :=
    SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g
  have h_eta : W_ℂ.map (chartEtaRel A φ B p_φ H hz) =
      W_ℂ.map ((Scheme.Modules.pullbackComp φ A.zeroSection).hom.app ΩA) ≫
        W_ℂ.map ((Scheme.Modules.pullbackCongr hz.symm).hom.app ΩA) ≫
        W_ℂ.map ((Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.app ΩA) ≫
        W_ℂ.map ((Scheme.Modules.pullback B.zeroSection).map
          (relativeDifferentialsPullbackHom H'.toCommSq)) := by
    dsimp only [chartEtaRel]
    rw [W_ℂ.map_comp, W_ℂ.map_comp, W_ℂ.map_comp]
  dsimp only
  congr 1
  exact h_eta.symm

/-- Action of `chartEtaRel` on a pulled-back universal differential `d x`. -/
lemma eta_rel_app_cotangent {R : Type} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (U : A.toScheme.Opens)
    (φ : Spec (.of ℂ) ⟶ Spec (.of R)) (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U))
    (B : AbelianScheme (Spec (.of ℂ))) (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection)
    (hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U) = ⊤) (x : Γ(A.toScheme, U)) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
    let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
    let ΩA := A.toScheme.relativeDifferentials R
    Scheme.Modules.Hom.app (chartEtaRel A φ B p_φ H hz) ⊤
      (φ.pullbackSectionsLE ((Scheme.Modules.pullback A.zeroSection).obj ΩA)
        (A.zeroSection ⁻¹ᵁ U) ⊤ ((landsIn_iff_preimage_eq_top φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge
        (A.zeroSection.pullbackSections ΩA U ((A.toScheme.universalDerivation R).d (X := op U) x))) =
      (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
        (cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U x)) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
  let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
  let H' := isPullback_of_specℂ H
  let ΩA := A.toScheme.relativeDifferentials R
  let d := (A.toScheme.universalDerivation R).d (X := op U) x
  have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom A.zeroSection ΩA U φ (A.zeroSection ⁻¹ᵁ U)
    le_rfl ((landsIn_iff_preimage_eq_top φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge d
  have h2 := Scheme.Hom.pullbackSectionsLE_congr (φ ≫ A.zeroSection) ΩA U ⊤
    ((landsIn_iff_preimage_eq_top (φ ≫ A.zeroSection) U).mp (by rwa [← New.landsIn_preimage])).ge
    hz.symm d
  have h3 := Scheme.Hom.pullbackSectionsLE_comp p_φ ΩA U B.zeroSection (p_φ ⁻¹ᵁ U) le_rfl
    hB_top.ge d
  dsimp only [chartEtaRel]
  have happ : ∀ {M N P : (Spec (.of ℂ)).Modules} (α : M ⟶ N) (β : N ⟶ P) (s : Γ(M, ⊤)),
      Scheme.Modules.Hom.app (α ≫ β) ⊤ s =
        Scheme.Modules.Hom.app β ⊤ (Scheme.Modules.Hom.app α ⊤ s) := fun _ _ _ ↦ rfl
  erw [happ, happ, happ, ← Scheme.Hom.pullbackSectionsLE_self, h1, h2, h3,
    Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_naturality]
  dsimp only [ΩA, d]
  erw [relativeDifferentialsPullbackHom_app_pullbackSections_d H'.toCommSq U x,
    Scheme.Hom.pullbackSectionsLE_apply]
  rfl

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
