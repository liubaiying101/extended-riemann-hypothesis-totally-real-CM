module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeSection
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Auxiliary Cotangent-Determinant Commutation for Complex Étale Evaluation

Defines `etaEtale` on `cotangentAtZero B`, proves `etaEtale_app_cotangent` and
`detPullbackIso_etale_comm` over `Spec (.of ℂ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New New.PointFn
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section ComplexEvalAux

def etaEtale {B : AbelianScheme (Spec (.of ℂ))} (ψ : B ⟶ B)
    (hz : B.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B.zeroSection) :
    cotangentAtZero B ⟶ cotangentAtZero B :=
  let _ := abelianOverSpecC B
  let f := (AbelianScheme.toOverHom ψ).left
  let ΩB := B.toScheme.relativeDifferentials ℂ
  (Scheme.Modules.pullbackCongr hz.symm).hom.app ΩB ≫
    (Scheme.Modules.pullbackComp B.zeroSection f).inv.app ΩB ≫
    (Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)

lemma etaEtale_app_cotangent {B : AbelianScheme (Spec (.of ℂ))} (ψ : B ⟶ B)
    (hz : B.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B.zeroSection)
    (U : B.toScheme.Opens) (hU : B.zeroSection ⁻¹ᵁ U = ⊤)
    (hBU : B.zeroSection ⁻¹ᵁ ((AbelianScheme.toOverHom ψ).left ⁻¹ᵁ U) = ⊤)
    (x : Γ(B.toScheme, U)) :
    (etaEtale ψ hz).app ⊤ ((cotangentAtZero B).presheaf.map (eqToHom hU.symm).op
        (cotangentPullbackD B U x)) =
      (cotangentAtZero B).presheaf.map (eqToHom hBU.symm).op
        (cotangentPullbackD B ((AbelianScheme.toOverHom ψ).left ⁻¹ᵁ U)
          ((AbelianScheme.toOverHom ψ).left.app U x)) := by
  let _ := abelianOverSpecC B
  let f := (AbelianScheme.toOverHom ψ).left
  let ΩB : B.toScheme.Modules := B.toScheme.relativeDifferentials ℂ
  have _ : f.IsOver (Spec (.of ℂ)) := ⟨Over.w (AbelianScheme.toOverHom ψ)⟩
  let d : Γ(ΩB, U) := (B.toScheme.universalDerivation ℂ).d (X := op U) x
  have hm1 : ∀ {V₁ V₂ : (Spec (.of ℂ)).Opens} (h : V₁ = V₂) (h1 : V₁ ≤ B.zeroSection ⁻¹ᵁ U)
      (h2 : V₂ ≤ B.zeroSection ⁻¹ᵁ U),
      (cotangentAtZero B).presheaf.map (eqToHom h.symm).op
          (B.zeroSection.pullbackSectionsLE ΩB U V₁ h1 d) =
        B.zeroSection.pullbackSectionsLE ΩB U V₂ h2 d := fun h _ _ ↦ by subst h; simp
  have hm2 : ∀ {V₁ V₂ : (Spec (.of ℂ)).Opens} (h : V₁ = V₂)
      (h1 : V₁ ≤ B.zeroSection ⁻¹ᵁ (f ⁻¹ᵁ U)) (h2 : V₂ ≤ B.zeroSection ⁻¹ᵁ (f ⁻¹ᵁ U))
      (s : Γ(B.toOver.left.relativeDifferentials ℂ, f ⁻¹ᵁ U)),
      (cotangentAtZero B).presheaf.map (eqToHom h.symm).op
          (B.zeroSection.pullbackSectionsLE (B.toOver.left.relativeDifferentials ℂ) (f ⁻¹ᵁ U) V₁ h1 s) =
        B.zeroSection.pullbackSectionsLE (B.toOver.left.relativeDifferentials ℂ) (f ⁻¹ᵁ U) V₂ h2 s :=
    fun h _ _ _ ↦ by subst h; simp
  have h2 := Scheme.Hom.pullbackSectionsLE_congr B.zeroSection ΩB U ⊤ hU.ge hz.symm d
  have h3 := Scheme.Hom.pullbackSectionsLE_comp f ΩB U B.zeroSection (f ⁻¹ᵁ U) le_rfl hBU.ge d
  dsimp only [etaEtale]
  change ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)).app ⊤
      (((Scheme.Modules.pullbackComp B.zeroSection f).inv.app ΩB).app ⊤
        (((Scheme.Modules.pullbackCongr hz.symm).hom.app ΩB).app ⊤
          ((cotangentAtZero B).presheaf.map (eqToHom hU.symm).op
            (B.zeroSection.pullbackSections ΩB U d)))) = _
  rw [← Scheme.Hom.pullbackSectionsLE_self, hm1 hU le_rfl hU.ge, h2, h3,
    Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_naturality,
    ← hm2 hBU le_rfl hBU.ge, Scheme.Hom.pullbackSectionsLE_self]
  change (cotangentAtZero B).presheaf.map (eqToHom hBU.symm).op
      (B.zeroSection.pullbackSections ΩB (f ⁻¹ᵁ U) ((cotangentMap ℂ f).app (f ⁻¹ᵁ U)
        (f.pullbackSections ΩB U d))) = _
  rw [cotangentMap_app_pullbackSections_d ℂ f U x]

lemma detPullbackIso_etale_comm {B : AbelianScheme (Spec (.of ℂ))} (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (ψ : B ⟶ B)
    [Etale (AbelianScheme.toOverHom ψ).left]
    (hz : B.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B.zeroSection) :
    ((detPullbackIso ℂ B g).hom :
        ((SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g :
          (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules).obj (cotangentAtZero B)) ⟶
          (hodgeLine ℂ B g).obj) ≫
      (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫ (detPullbackIso ℂ B g).inv =
      (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map (etaEtale ψ hz) := by
  let _ := abelianOverSpecC B
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let f := (AbelianScheme.toOverHom ψ).left
  have _ : f.IsOver (Spec (.of ℂ)) := ⟨Over.w (AbelianScheme.toOverHom ψ)⟩
  let ΩB := B.toScheme.relativeDifferentials ℂ
  let EB₀ := abelianFixedRankRelDiff ℂ B g
  have h_relB : EB₀.obj.obj = ΩB :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj ℂ B.toScheme g
  have hdetB : (abelianTopDiff ℂ B g).obj =
      (SheafOfModules.exteriorPower B.toScheme.sheaf g).obj EB₀.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj EB₀
  let W_B : B.toScheme.Modules ⥤ B.toScheme.Modules :=
    SheafOfModules.exteriorPower B.toScheme.sheaf g
  let W_C : (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules :=
    SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g
  let tB : W_B.obj ΩB ⟶ (abelianTopDiff ℂ B g).obj :=
    W_B.map (eqToHom h_relB.symm) ≫ eqToHom hdetB.symm
  let tB_inv : (abelianTopDiff ℂ B g).obj ⟶ W_B.obj ΩB :=
    eqToHom hdetB ≫ W_B.map (eqToHom h_relB)
  have htB_id : tB ≫ tB_inv = 𝟙 _ := by
    change (W_B.map (eqToHom h_relB.symm) ≫ eqToHom hdetB.symm) ≫
      (eqToHom hdetB ≫ W_B.map (eqToHom h_relB)) = 𝟙 _
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← W_B.map_comp,
      eqToHom_trans, eqToHom_refl, W_B.map_id]
  have h_top_eq : (abelianTopDiffEtaleIso ℂ g ψ).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B g)) ≫
        (Scheme.Modules.pullback f).map tB_inv ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB ≫
        W_B.map (cotangentMap ℂ f) ≫ tB := by
    dsimp only [abelianTopDiffEtaleIso, fixedRankCotangentIso]
    erw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_hom,
      FiniteLocallyFreeSheaf.determinant_map_hom]
    simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
      eqToIso.hom, asIso_hom]
    have hnat :
        (Scheme.Modules.pullbackExteriorPowerComparison f g).app EB₀.obj.obj ≫
          W_B.map ((Scheme.Modules.pullback f).map (eqToHom h_relB)) =
        (Scheme.Modules.pullback f).map (W_B.map (eqToHom h_relB)) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB :=
      ((Scheme.Modules.pullbackExteriorPowerComparison f g).naturality (eqToHom h_relB)).symm
    have h_mid :
        ∀ (p : W_B.obj ((Scheme.Modules.pullback f).obj EB₀.obj.obj) =
              ((FiniteLocallyFreeSheaf.determinant B.toScheme g).obj
                ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj EB₀)).obj)
          {M₁ : B.toScheme.Modules}
          (q₁ : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj EB₀).obj.obj = M₁)
          (q₂ : M₁ = (Scheme.Modules.pullback f).obj ΩB),
        eqToHom p ≫
          eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj _) ≫
            W_B.map (eqToHom q₁ ≫ eqToHom q₂ ≫ cotangentMap ℂ f ≫ eqToHom h_relB.symm) ≫
              eqToHom hdetB.symm =
        W_B.map ((Scheme.Modules.pullback f).map (eqToHom h_relB)) ≫
          W_B.map (cotangentMap ℂ f) ≫ tB := by
      intro p M₁ q₁ q₂
      have assoc_B : ∀ {A' B' C' D' : B.toScheme.Modules}
          (k₁ : A' ⟶ B') (k₂ : B' ⟶ C') (k₃ : C' ⟶ D'), (k₁ ≫ k₂) ≫ k₃ = k₁ ≫ k₂ ≫ k₃ :=
        fun k₁ k₂ k₃ ↦ Category.assoc k₁ k₂ k₃
      have heq_f : eqToHom q₁ ≫ eqToHom q₂ =
          eqToHom ((congrArg ObjectProperty.FullSubcategory.obj
            (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f EB₀)).trans
            (FiniteLocallyFreeSheaf.pullback_obj_obj f EB₀.obj)) ≫
            (Scheme.Modules.pullback f).map (eqToHom h_relB) := by
        rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
      rw [← Category.assoc (eqToHom q₁), heq_f, W_B.map_comp, W_B.map_comp, W_B.map_comp]
      erw [assoc_B, assoc_B, assoc_B]
      have hcoll :
          eqToHom p ≫
            eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj
              ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj EB₀)) ≫
            W_B.map (eqToHom ((congrArg ObjectProperty.FullSubcategory.obj
              (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f EB₀)).trans
              (FiniteLocallyFreeSheaf.pullback_obj_obj f EB₀.obj))) = 𝟙 _ := by
        erw [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
      rw [← assoc_B (eqToHom _) (W_B.map _) _, ← assoc_B (eqToHom p) _ _, hcoll,
        Category.id_comp]
    have hfront :
        ∀ (p : ((InvertibleSheaf.pullback f).obj
              ((FiniteLocallyFreeSheaf.determinant B.toScheme g).obj EB₀)).obj =
            (Scheme.Modules.pullback f).obj (W_B.obj EB₀.obj.obj)),
        eqToHom p = eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B g)) ≫
          (Scheme.Modules.pullback f).map (eqToHom hdetB) := by
      intro p; erw [eqToHom_map, eqToHom_trans]; rfl
    erw [Category.assoc, Category.assoc, h_mid _ _ _]
    rw [← Category.assoc ((Scheme.Modules.pullbackExteriorPowerComparison f g).app EB₀.obj.obj),
      hnat, Category.assoc, ← Category.assoc (eqToHom _), hfront _, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback f).map (eqToHom hdetB))]
    erw [← (Scheme.Modules.pullback f).map_comp]; rfl
  have h_hodge_eq : (hodgeLineEtaleIso ℂ g ψ).hom.hom =
      eqToHom (hodgeLine_obj ℂ B g) ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app (abelianTopDiff ℂ B g).obj ≫
        (Scheme.Modules.pullbackComp B.zeroSection f).inv.app (abelianTopDiff ℂ B g).obj ≫
        (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B g)).symm ≫
            (abelianTopDiffEtaleIso ℂ g ψ).hom.hom) ≫
        eqToHom (hodgeLine_obj ℂ B g).symm := by
    dsimp only [hodgeLineEtaleIso]
    simp only [ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, eqToIso.hom]; rfl
  let dHom : W_C.obj (cotangentAtZero B) ⟶ (hodgeLine ℂ B g).obj := (detPullbackIso ℂ B g).hom
  let dInv : (hodgeLine ℂ B g).obj ⟶ W_C.obj (cotangentAtZero B) := (detPullbackIso ℂ B g).inv
  have hdHom : dHom = inv ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB) ≫
      (Scheme.Modules.pullback B.zeroSection).map tB ≫ eqToHom (hodgeLine_obj ℂ B g).symm :=
    detPullbackIso_hom_clean B g
  have hdInv : dInv = eqToHom (hodgeLine_obj ℂ B g) ≫
      (Scheme.Modules.pullback B.zeroSection).map tB_inv ≫
      (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB :=
    detPullbackIso_inv_clean B g
  have h_eq1 : eqToHom (hodgeLine_obj ℂ B g).symm ≫ eqToHom (hodgeLine_obj ℂ B g) =
      𝟙 ((Scheme.Modules.pullback B.zeroSection).obj (abelianTopDiff ℂ B g).obj) := by
    rw [eqToHom_trans, eqToHom_refl]
  have h_eq2 :
      (Scheme.Modules.pullback B.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B g)).symm ≫
            (abelianTopDiffEtaleIso ℂ g ψ).hom.hom) =
      (Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback f).map tB_inv) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB) ≫
        (Scheme.Modules.pullback B.zeroSection).map (W_B.map (cotangentMap ℂ f)) ≫
        (Scheme.Modules.pullback B.zeroSection).map tB := by
    rw [h_top_eq, ← Category.assoc (eqToHom (InvertibleSheaf.pullback_obj_obj f _).symm),
      eqToHom_trans, eqToHom_refl, Category.id_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
  have h_slide1 := (Scheme.Modules.pullbackCongr hz.symm).hom.naturality tB
  have h_slide2 := (Scheme.Modules.pullbackComp B.zeroSection f).inv.naturality tB
  have h_tB_cancel : (Scheme.Modules.pullback B.zeroSection).map tB ≫
      (Scheme.Modules.pullback B.zeroSection).map tB_inv = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, htB_id, CategoryTheory.Functor.map_id]
  have h_mid_conj :
      ((Scheme.Modules.pullback B.zeroSection).map tB ≫ eqToHom (hodgeLine_obj ℂ B g).symm) ≫
        (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
        (eqToHom (hodgeLine_obj ℂ B g) ≫ (Scheme.Modules.pullback B.zeroSection).map tB_inv) =
      (Scheme.Modules.pullbackCongr hz.symm).hom.app (W_B.obj ΩB) ≫
        (Scheme.Modules.pullbackComp B.zeroSection f).inv.app (W_B.obj ΩB) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB) ≫
        (Scheme.Modules.pullback B.zeroSection).map (W_B.map (cotangentMap ℂ f)) := by
    rw [h_hodge_eq, h_eq2]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (hodgeLine_obj ℂ B g).symm), h_eq1, Category.id_comp,
      ← Category.assoc ((Scheme.Modules.pullback B.zeroSection).map tB),
      ← Category.assoc ((Scheme.Modules.pullback B.zeroSection).map tB),
      h_slide1, Category.assoc, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback (B.zeroSection ≫ f)).map tB),
      h_slide2, Category.assoc]
    erw [← Category.assoc ((Scheme.Modules.pullback B.zeroSection).map ((Scheme.Modules.pullback f).map tB)),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, htB_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc (eqToHom (hodgeLine_obj ℂ B g).symm), h_eq1, Category.id_comp,
      h_tB_cancel, Category.comp_id]
  have hnat_C := (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).naturality
    (cotangentMap ℂ f)
  have hcomp_C :=
    (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp B.zeroSection f g ΩB).symm
  have hcongr_C : ∀ {g₁ g₂ : Spec (.of ℂ) ⟶ B.toScheme} (h : g₁ = g₂),
      (Scheme.Modules.pullbackCongr h).hom.app (W_B.obj ΩB) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g₂ g).app ΩB =
      (Scheme.Modules.pullbackExteriorPowerComparison g₁ g).app ΩB ≫
        W_C.map ((Scheme.Modules.pullbackCongr h).hom.app ΩB) := fun h ↦ by
    subst h; dsimp [Scheme.Modules.pullbackCongr]; erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have assoc_m : ∀ {A' B' C' D' : (Spec (.of ℂ)).Modules}
      (k₁ : A' ⟶ B') (k₂ : B' ⟶ C') (k₃ : C' ⟶ D'), (k₁ ≫ k₂) ≫ k₃ = k₁ ≫ k₂ ≫ k₃ :=
    fun k₁ k₂ k₃ ↦ Category.assoc k₁ k₂ k₃
  change dHom ≫ (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫ dInv = W_C.map (etaEtale ψ hz)
  rw [hdHom, hdInv]
  have h_reassoc :
      (inv ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB) ≫
          (Scheme.Modules.pullback B.zeroSection).map tB ≫ eqToHom (hodgeLine_obj ℂ B g).symm) ≫
        (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
        (eqToHom (hodgeLine_obj ℂ B g) ≫
          (Scheme.Modules.pullback B.zeroSection).map tB_inv ≫
          (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB) =
      inv ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB) ≫
        (((Scheme.Modules.pullback B.zeroSection).map tB ≫ eqToHom (hodgeLine_obj ℂ B g).symm) ≫
          (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
          (eqToHom (hodgeLine_obj ℂ B g) ≫ (Scheme.Modules.pullback B.zeroSection).map tB_inv)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB := by
    simp only [assoc_m]
  rw [h_reassoc, h_mid_conj]
  have h_step1 :
      ((Scheme.Modules.pullback B.zeroSection).map (W_B.map (cotangentMap ℂ f))) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB =
      (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app
          ((Scheme.Modules.pullback f).obj ΩB) ≫
        W_C.map ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)) := by
    erw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map] at hnat_C
    exact hnat_C
  have h_step2 :
      (Scheme.Modules.pullbackComp B.zeroSection f).inv.app (W_B.obj ΩB) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app
          ((Scheme.Modules.pullback f).obj ΩB) ≫
        W_C.map ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)) =
      (Scheme.Modules.pullbackExteriorPowerComparison (B.zeroSection ≫ f) g).app ΩB ≫
        W_C.map ((Scheme.Modules.pullbackComp B.zeroSection f).inv.app ΩB) ≫
        W_C.map ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)) := by
    rw [← assoc_m ((Scheme.Modules.pullbackComp B.zeroSection f).inv.app (W_B.obj ΩB)),
      ← assoc_m (((Scheme.Modules.pullbackComp B.zeroSection f).inv.app (W_B.obj ΩB)) ≫
        (Scheme.Modules.pullback B.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB))]
    have hcomp_C' :
        ((Scheme.Modules.pullbackComp B.zeroSection f).inv.app (W_B.obj ΩB) ≫
          (Scheme.Modules.pullback B.zeroSection).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB)) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app
            ((Scheme.Modules.pullback f).obj ΩB) =
        (Scheme.Modules.pullbackExteriorPowerComparison (B.zeroSection ≫ f) g).app ΩB ≫
          W_C.map ((Scheme.Modules.pullbackComp B.zeroSection f).inv.app ΩB) := by
      rw [assoc_m]; exact hcomp_C
    rw [hcomp_C', assoc_m]
  have h_step3 :
      (Scheme.Modules.pullbackCongr hz.symm).hom.app (W_B.obj ΩB) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison (B.zeroSection ≫ f) g).app ΩB ≫
        W_C.map ((Scheme.Modules.pullbackComp B.zeroSection f).inv.app ΩB) ≫
        W_C.map ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)) =
      (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB ≫
        W_C.map ((Scheme.Modules.pullbackCongr hz.symm).hom.app ΩB) ≫
        W_C.map ((Scheme.Modules.pullbackComp B.zeroSection f).inv.app ΩB) ≫
        W_C.map ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)) := by
    rw [← assoc_m ((Scheme.Modules.pullbackCongr hz.symm).hom.app (W_B.obj ΩB)),
      hcongr_C hz.symm, assoc_m]
  have h_step1' :
      (Scheme.Modules.pullback B.zeroSection).map (W_B.map (cotangentMap ℂ f)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB =
      (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app
          ((Scheme.Modules.pullback f).obj ΩB) ≫
        W_C.map ((Scheme.Modules.pullback B.zeroSection).map (cotangentMap ℂ f)) := h_step1
  change inv ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB) ≫
      (Scheme.Modules.pullbackCongr hz.symm).hom.app (W_B.obj ΩB) ≫
      (Scheme.Modules.pullbackComp B.zeroSection f).inv.app (W_B.obj ΩB) ≫
      (Scheme.Modules.pullback B.zeroSection).map
        ((Scheme.Modules.pullbackExteriorPowerComparison f g).app ΩB) ≫
      ((Scheme.Modules.pullback B.zeroSection).map (W_B.map (cotangentMap ℂ f)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app ΩB) = _
  rw [h_step1', h_step2, h_step3, IsIso.inv_hom_id_assoc, ← W_C.map_comp, ← W_C.map_comp]
  rfl

end ComplexEvalAux

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
