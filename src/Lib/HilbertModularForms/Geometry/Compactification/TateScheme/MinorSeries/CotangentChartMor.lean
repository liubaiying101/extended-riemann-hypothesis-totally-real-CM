module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeSection
import Mathlib.Tactic.Lemma

/-!
# Chart Morphism Compatibility over Arbitrary Base Rings (`CotangentChartMor`)

Generalises `abelianTopDiffMapIso_hom_clean`, `chartEtaRel`, and `pullback_chart_hcomp_mor`
from `ℂ` to arbitrary commutative rings `R'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New
open scoped Classical nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section GenChartMor

lemma isPullback_of_spec_gen {R R' : Type} [CommRing R] [CommRing R']
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of R'))}
    {φ : Spec (.of R') ⟶ Spec (.of R)} {p_φ : B.toScheme ⟶ A.toScheme}
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
    IsPullback p_φ (B.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ (Spec.preimage φ).hom.toAlgebra))) := by
  rw [RingHom.algebraMap_toAlgebra (Spec.preimage φ).hom, CommRingCat.ofHom_hom, Spec.map_preimage]
  exact H

lemma abelianTopDiffMapIso_hom_clean_gen {R R' : Type} [CommRing R] [CommRing R']
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of R'))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec (.of R') ⟶ Spec (.of R)) (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ) :
    (abelianTopDiffMapIso g φ p_φ H).hom.hom =
      letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
      haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
      haveI : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R')) := ‹_›
      letI : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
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
          (relativeDifferentialsPullbackHom (isPullback_of_spec_gen H).toCommSq) ≫
        (SheafOfModules.exteriorPower B.toScheme.sheaf g).map
          (eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj
            R' B.toScheme g).symm) ≫
        eqToHom (show (SheafOfModules.exteriorPower B.toScheme.sheaf g).obj
            (abFixedRelDiff R' B g).obj.obj = (abelianTopDiff R' B g).obj by
              dsimp only [abelianTopDiff, abFixedRelDiff]
              exact (FiniteLocallyFreeSheaf.determinant_obj_obj (abFixedRelDiff R' B g)).symm) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R')) := ‹_›
  let a : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
  let _ : Algebra R R' := a
  let H' := isPullback_of_spec_gen H
  let EA₀ := abFixedRelDiff R A g
  let EB₀ := abFixedRelDiff R' B g
  let W_B : B.toScheme.Modules ⥤ B.toScheme.Modules :=
    SheafOfModules.exteriorPower B.toScheme.sheaf g
  let h_relA := FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A.toScheme g
  let h_relB := FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R' B.toScheme g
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
  erw [eqToHom_trans_assoc, eqToHom_map (SheafOfModules.exteriorPower B.toScheme.sheaf g)]
  conv_lhs => arg 2; arg 2; arg 2; erw [Category.assoc]
  erw [eqToHom_trans_assoc,
    ← Category.assoc ((Scheme.Modules.pullbackExteriorPowerComparison p_φ g).app EA₀.obj.obj),
    hmid, Category.assoc, ← reassoc_of% hnat_p]
  erw [CategoryTheory.Functor.map_comp, Category.assoc]
  conv_rhs => erw [eqToHom_map (Scheme.Modules.pullback p_φ), eqToHom_trans_assoc]
  rfl

/-- Canonical relative-differentials comparison morphism at the zero section under base change
over arbitrary base rings `R →+* R'`. -/
def chartEtaRelGen {R R' : Type} [CommRing R] [CommRing R'] (A : AbelianScheme (Spec (.of R)))
    (φ : Spec (.of R') ⟶ Spec (.of R)) (B : AbelianScheme (Spec (.of R')))
    (p_φ : B.toScheme ⟶ A.toScheme) (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
    let _ : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
    (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback A.zeroSection).obj
      (A.toScheme.relativeDifferentials R)) ⟶
      (Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials R') :=
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  let _ : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
  let ΩA := A.toScheme.relativeDifferentials R
  (Scheme.Modules.pullbackComp φ A.zeroSection).hom.app ΩA ≫
    (Scheme.Modules.pullbackCongr hz.symm).hom.app ΩA ≫
    (Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.app ΩA ≫
    (Scheme.Modules.pullback B.zeroSection).map
      (relativeDifferentialsPullbackHom (isPullback_of_spec_gen H).toCommSq)

lemma pullback_chart_hcomp_mor_gen {R R' : Type} [CommRing R] [CommRing R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (φ : Spec (.of R') ⟶ Spec (.of R)) (B : AbelianScheme (Spec (.of R')))
    [SmoothOfRelativeDimension g B.toOver.hom]
    (p_φ : B.toScheme ⟶ A.toScheme) (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let ΩA := A.toScheme.relativeDifferentials R
    (Scheme.Modules.pullback φ).map (detPullbackIso R A g).hom ≫
      (eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≫
        (hodgeLineMapIso g φ p_φ H hz).hom.hom) ≫ (detPullbackIso R' B g).inv =
      (Scheme.Modules.pullbackExteriorPowerComparison φ g).app
        ((Scheme.Modules.pullback A.zeroSection).obj ΩA) ≫
      (SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map
        (chartEtaRelGen A φ B p_φ H hz) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R')) := ‹_›
  let _ : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
  let H' := isPullback_of_spec_gen H
  let ΩA := A.toScheme.relativeDifferentials R
  let ΩB := B.toScheme.relativeDifferentials R'
  let EA₀ := abFixedRelDiff R A g
  let EB₀ := abFixedRelDiff R' B g
  have h_relA : EA₀.obj.obj = ΩA :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A.toScheme g
  have h_relB : EB₀.obj.obj = ΩB :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R' B.toScheme g
  have hdetA : (abelianTopDiff R A g).obj =
      (SheafOfModules.exteriorPower A.toScheme.sheaf g).obj EA₀.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj EA₀
  have hdetB : (SheafOfModules.exteriorPower B.toScheme.sheaf g).obj EB₀.obj.obj =
      (abelianTopDiff R' B g).obj :=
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
  have h_pb_detA_comp : ∀ {M : (Spec (.of R')).Modules}
      (k : (Scheme.Modules.pullback φ).obj (hodgeLine R A g).obj ⟶ M),
      (Scheme.Modules.pullback φ).map (detPullbackIso R A g).hom ≫ k =
      (Scheme.Modules.pullback φ).map
        (inv ((Scheme.Modules.pullbackExteriorPowerComparison A.zeroSection g).app ΩA)) ≫
        (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullback A.zeroSection).map tA) ≫
        eqToHom (congrArg ((Scheme.Modules.pullback φ).obj) (hodgeLine_obj R A g).symm) ≫ k := by
    intro M k
    rw [detPullbackIso_hom_clean]
    erw [hmap_pb φ, hmap_pb φ, hmap_pb_eq φ, Category.assoc, Category.assoc]
  have h_pb_detB : (detPullbackIso R' B g).inv =
      eqToHom (hodgeLine_obj R' B g) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom hdetB.symm ≫
            (SheafOfModules.exteriorPower B.toScheme.sheaf g).map (eqToHom h_relB)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB :=
    detPullbackIso_inv_clean B g
  have h_pb_ab_comp : ∀ {M : (Spec (.of R')).Modules}
      (k : (Scheme.Modules.pullback B.zeroSection).obj (abelianTopDiff R' B g).obj ⟶ M),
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
    rw [abelianTopDiffMapIso_hom_clean_gen]
    erw [hmap_pb B.zeroSection, hmap_pb B.zeroSection, hmap_pb B.zeroSection,
      hmap_pb_eq B.zeroSection]
    simp only [Category.assoc]; rfl
  have h_mid :
      eqToHom (congrArg ((Scheme.Modules.pullback φ).obj) (hodgeLine_obj R A g).symm) ≫
        (eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≫
          (hodgeLineMapIso g φ p_φ H hz).hom.hom) ≫ (detPullbackIso R' B g).inv =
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
    have heq_r : ∀ {M N P : (Spec (.of R')).Modules} (p : M = N) (f : M ⟶ P),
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
        eqToHom (hodgeLine_obj R' B g).symm :
        (Scheme.Modules.pullback φ).obj (hodgeLine R A g).obj ⟶ (hodgeLine R' B g).obj) := by
      rw [hodgeLineMapIso_hom_hom, hmap_pb_eq φ, hmap_pb B.zeroSection, hmap_pb_eq B.zeroSection]
      erw [← Category.assoc (eqToHom _), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl
    have h_end : (Scheme.Modules.pullback B.zeroSection).map (abelianTopDiffMapIso g φ p_φ H).hom.hom ≫
        eqToHom (hodgeLine_obj R' B g).symm ≫ (detPullbackIso R' B g).inv =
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
      rw [h_pb_detB]; erw [heq_r (hodgeLine_obj R' B g).symm]; erw [h_pb_ab_comp]
    have h_assoc7 : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : (Spec (.of R')).Modules}
        (f1 : X₀ ⟶ X₁) (f2 : X₁ ⟶ X₂) (f3 : X₂ ⟶ X₃) (f4 : X₃ ⟶ X₄)
        (f5 : X₄ ⟶ X₅) (f6 : X₅ ⟶ X₆) (f7 : X₆ ⟶ X₇) (k : X₇ ⟶ X₈),
        (f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7) ≫ k =
          f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7 ≫ k := by
      intros; simp only [Category.assoc]
    have heq_id : ∀ {M P : (Spec (.of R')).Modules} (p : M = M) (f : M ⟶ P),
        eqToHom p ≫ f = f := fun p f ↦ by simp
    erw [congrArg (· ≫ (detPullbackIso R' B g).inv) h_mid0, h_assoc7, h_end, heq_id, heq_id]
  erw [h_pb_detA_comp, h_mid]
  have hn1 := ((Scheme.Modules.pullbackComp φ A.zeroSection).hom.naturality tA)
  have hn2 := ((Scheme.Modules.pullbackCongr hz.symm).hom.naturality tA)
  have hn3 := ((Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.naturality tA)
  change (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullback A.zeroSection).map tA) ≫ _ = _ at hn1
  change (Scheme.Modules.pullback (φ ≫ A.zeroSection)).map tA ≫ _ = _ at hn2
  change _ = _ ≫ (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA) at hn3
  erw [reassoc_of% hn1, reassoc_of% hn2, reassoc_of% hn3]
  have ht_pb : (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA) ≫
      (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback p_φ).map tA_inv) = 𝟙 _ := by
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
        (SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map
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
      erw [Category.assoc, Category.assoc, hid_det, ← W_B.map_comp, ← W_B.map_comp, ← Category.assoc, hid_B]
    have hpb_hm : (Scheme.Modules.pullback B.zeroSection).map
          (W_B.map (relativeDifferentialsPullbackHom H'.toCommSq) ≫
            W_B.map (eqToHom h_relB.symm) ≫ eqToHom hdetB) ≫
          (Scheme.Modules.pullback B.zeroSection).map (eqToHom hdetB.symm ≫ W_B.map (eqToHom h_relB)) =
          (Scheme.Modules.pullback B.zeroSection).map
            ((SheafOfModules.exteriorPower B.toScheme.sheaf g).map
              (relativeDifferentialsPullbackHom H'.toCommSq)) := by
      rw [← CategoryTheory.Functor.map_comp, hm]
    erw [reassoc_of% hpb_hm, ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).naturality
      (relativeDifferentialsPullbackHom H'.toCommSq)).symm]; rfl
  erw [hB_clean]
  have h_a3 : ∀ {X₀ X₁ X₂ X₃ : (Spec (.of R')).Modules} (x : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (z : X₂ ⟶ X₃),
      (x ≫ y) ≫ z = x ≫ y ≫ z := fun _ _ _ ↦ Category.assoc _ _ _
  have hcomp_B := (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp B.zeroSection p_φ g ΩA).symm
  erw [reassoc_of% hcomp_B, h_a3 ((Scheme.Modules.pullbackExteriorPowerComparison (B.zeroSection ≫ p_φ) g).app ΩA)]
  have hcongr_hz := pullbackCongr_comp_pullbackExteriorPowerComparison hz.symm g ΩA
  erw [reassoc_of% hcongr_hz, h_a3 ((Scheme.Modules.pullbackExteriorPowerComparison (φ ≫ A.zeroSection) g).app ΩA)]
  have hcomp_A := pullbackExteriorPowerComparison_inv_comp_pullbackComp φ A.zeroSection g ΩA
  erw [reassoc_of% hcomp_A, h_a3 ((Scheme.Modules.pullbackExteriorPowerComparison φ g).app
      ((Scheme.Modules.pullback A.zeroSection).obj ΩA))]
  let W_R' : (Spec (.of R')).Modules ⥤ (Spec (.of R')).Modules :=
    SheafOfModules.exteriorPower (Spec (.of R')).sheaf g
  have h_eta : W_R'.map (chartEtaRelGen A φ B p_φ H hz) =
      W_R'.map ((Scheme.Modules.pullbackComp φ A.zeroSection).hom.app ΩA) ≫
        W_R'.map ((Scheme.Modules.pullbackCongr hz.symm).hom.app ΩA) ≫
        W_R'.map ((Scheme.Modules.pullbackComp B.zeroSection p_φ).inv.app ΩA) ≫
        W_R'.map ((Scheme.Modules.pullback B.zeroSection).map
          (relativeDifferentialsPullbackHom H'.toCommSq)) := by
    dsimp only [chartEtaRelGen]; rw [W_R'.map_comp, W_R'.map_comp, W_R'.map_comp]
  dsimp only; congr 1; exact h_eta.symm

end GenChartMor

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme