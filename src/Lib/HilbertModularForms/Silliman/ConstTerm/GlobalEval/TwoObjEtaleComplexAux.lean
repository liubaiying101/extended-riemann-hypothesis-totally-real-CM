module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeSection
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Two-Object Cotangent-Determinant Commutation over `Spec (.of ℂ)` (`GlobalEval/TwoObjEtaleComplexAux`)

Generalizes `RMEtaleDiamondComplexAux.lean` from an étale endomorphism `B ⟶ B` to an arbitrary
étale morphism `ψ : B₁ ⟶ B₂` of abelian schemes over `Spec (.of ℂ)`:
1. `etaEtale₂ ψ hz : cotangentAtZero B₂ ⟶ cotangentAtZero B₁`.
2. `etaEtale₂_app_cotangent`: action of `etaEtale₂ ψ hz` on `cotangentPullbackD`.
3. `detPullbackIso_etale_comm₂`: `(detPullbackIso ℂ B₂ g).hom ≫ (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
   (detPullbackIso ℂ B₁ g).inv = (exteriorPower g).map (etaEtale₂ ψ hz)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section TwoObjComplexEvalAux

/-- Pullback on cotangent spaces at zero induced by a morphism `ψ : B₁ ⟶ B₂` over `Spec (.of ℂ)`. -/
def etaEtale₂ {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} (ψ : B₁ ⟶ B₂)
    (hz : B₁.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B₂.zeroSection) :
    cotangentAtZero B₂ ⟶ cotangentAtZero B₁ :=
  let _ := abelianOverSpecC B₁
  let _ := abelianOverSpecC B₂
  let f := (AbelianScheme.toOverHom ψ).left
  let Ω₂ := B₂.toScheme.relativeDifferentials ℂ
  (Scheme.Modules.pullbackCongr hz.symm).hom.app Ω₂ ≫
    (Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app Ω₂ ≫
    (Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)

lemma etaEtale₂_app_cotangent {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} (ψ : B₁ ⟶ B₂)
    (hz : B₁.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B₂.zeroSection)
    (U : B₂.toScheme.Opens) (hU : B₂.zeroSection ⁻¹ᵁ U = ⊤)
    (hBU : B₁.zeroSection ⁻¹ᵁ ((AbelianScheme.toOverHom ψ).left ⁻¹ᵁ U) = ⊤)
    (x : Γ(B₂.toScheme, U)) :
    (etaEtale₂ ψ hz).app ⊤ ((cotangentAtZero B₂).presheaf.map (eqToHom hU.symm).op
        (cotangentPullbackD B₂ U x)) =
      (cotangentAtZero B₁).presheaf.map (eqToHom hBU.symm).op
        (cotangentPullbackD B₁ ((AbelianScheme.toOverHom ψ).left ⁻¹ᵁ U)
          ((AbelianScheme.toOverHom ψ).left.app U x)) := by
  let _ := abelianOverSpecC B₁
  let _ := abelianOverSpecC B₂
  let f := (AbelianScheme.toOverHom ψ).left
  let Ω₂ : B₂.toScheme.Modules := B₂.toScheme.relativeDifferentials ℂ
  have _ : f.IsOver (Spec (.of ℂ)) := ⟨Over.w (AbelianScheme.toOverHom ψ)⟩
  let d : Γ(Ω₂, U) := (B₂.toScheme.universalDerivation ℂ).d (X := op U) x
  have hm1 : ∀ {V₁ V₂ : (Spec (.of ℂ)).Opens} (h : V₁ = V₂) (h1 : V₁ ≤ B₂.zeroSection ⁻¹ᵁ U)
      (h2 : V₂ ≤ B₂.zeroSection ⁻¹ᵁ U),
      (cotangentAtZero B₂).presheaf.map (eqToHom h.symm).op
          (B₂.zeroSection.pullbackSectionsLE Ω₂ U V₁ h1 d) =
        B₂.zeroSection.pullbackSectionsLE Ω₂ U V₂ h2 d := fun h _ _ ↦ by subst h; simp
  have hm2 : ∀ {V₁ V₂ : (Spec (.of ℂ)).Opens} (h : V₁ = V₂)
      (h1 : V₁ ≤ B₁.zeroSection ⁻¹ᵁ (f ⁻¹ᵁ U)) (h2 : V₂ ≤ B₁.zeroSection ⁻¹ᵁ (f ⁻¹ᵁ U))
      (s : Γ(B₁.toOver.left.relativeDifferentials ℂ, f ⁻¹ᵁ U)),
      (cotangentAtZero B₁).presheaf.map (eqToHom h.symm).op
          (B₁.zeroSection.pullbackSectionsLE (B₁.toOver.left.relativeDifferentials ℂ) (f ⁻¹ᵁ U) V₁ h1 s) =
        B₁.zeroSection.pullbackSectionsLE (B₁.toOver.left.relativeDifferentials ℂ) (f ⁻¹ᵁ U) V₂ h2 s :=
    fun h _ _ _ ↦ by subst h; simp
  have h2 := Scheme.Hom.pullbackSectionsLE_congr B₂.zeroSection Ω₂ U ⊤ hU.ge hz.symm d
  have h3 := Scheme.Hom.pullbackSectionsLE_comp f Ω₂ U B₁.zeroSection (f ⁻¹ᵁ U) le_rfl hBU.ge d
  dsimp only [etaEtale₂]
  change ((Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)).app ⊤
      (((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app Ω₂).app ⊤
        (((Scheme.Modules.pullbackCongr hz.symm).hom.app Ω₂).app ⊤
          ((cotangentAtZero B₂).presheaf.map (eqToHom hU.symm).op
            (B₂.zeroSection.pullbackSections Ω₂ U d)))) = _
  rw [← Scheme.Hom.pullbackSectionsLE_self, hm1 hU le_rfl hU.ge, h2, h3,
    Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_naturality,
    ← hm2 hBU le_rfl hBU.ge, Scheme.Hom.pullbackSectionsLE_self]
  change (cotangentAtZero B₁).presheaf.map (eqToHom hBU.symm).op
      (B₁.zeroSection.pullbackSections (B₁.toScheme.relativeDifferentials ℂ) (f ⁻¹ᵁ U)
        ((cotangentMap ℂ f).app (f ⁻¹ᵁ U) (f.pullbackSections Ω₂ U d))) = _
  rw [cotangentMap_app_pullbackSections_d ℂ f U x]

lemma detPullbackIso_etale_comm₂ {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} (g : ℕ)
    [SmoothOfRelativeDimension g B₁.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (ψ : B₁ ⟶ B₂) [Etale (AbelianScheme.toOverHom ψ).left]
    (hz : B₁.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B₂.zeroSection) :
    ((detPullbackIso ℂ B₂ g).hom :
        ((SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g :
          (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules).obj (cotangentAtZero B₂)) ⟶
          (hodgeLine ℂ B₂ g).obj) ≫
      (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫ (detPullbackIso ℂ B₁ g).inv =
      (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map (etaEtale₂ ψ hz) := by
  let _ := abelianOverSpecC B₁
  let _ := abelianOverSpecC B₂
  have _ : SmoothOfRelativeDimension g (B₁.toScheme ↘ Spec (.of ℂ)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B₂.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let f := (AbelianScheme.toOverHom ψ).left
  have _ : f.IsOver (Spec (.of ℂ)) := ⟨Over.w (AbelianScheme.toOverHom ψ)⟩
  let Ω₁ := B₁.toScheme.relativeDifferentials ℂ
  let Ω₂ := B₂.toScheme.relativeDifferentials ℂ
  let E₁ := abelianFixedRankRelDiff ℂ B₁ g
  let E₂ := abelianFixedRankRelDiff ℂ B₂ g
  have h_rel₁ : E₁.obj.obj = Ω₁ :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj ℂ B₁.toScheme g
  have h_rel₂ : E₂.obj.obj = Ω₂ :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj ℂ B₂.toScheme g
  have hdet₁ : (abelianTopDiff ℂ B₁ g).obj =
      (SheafOfModules.exteriorPower B₁.toScheme.sheaf g).obj E₁.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj E₁
  have hdet₂ : (abelianTopDiff ℂ B₂ g).obj =
      (SheafOfModules.exteriorPower B₂.toScheme.sheaf g).obj E₂.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj E₂
  let W₁ : B₁.toScheme.Modules ⥤ B₁.toScheme.Modules :=
    SheafOfModules.exteriorPower B₁.toScheme.sheaf g
  let W₂ : B₂.toScheme.Modules ⥤ B₂.toScheme.Modules :=
    SheafOfModules.exteriorPower B₂.toScheme.sheaf g
  let W_C : (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules :=
    SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g
  let t₁ : W₁.obj Ω₁ ⟶ (abelianTopDiff ℂ B₁ g).obj :=
    W₁.map (eqToHom h_rel₁.symm) ≫ eqToHom hdet₁.symm
  let t₁_inv : (abelianTopDiff ℂ B₁ g).obj ⟶ W₁.obj Ω₁ :=
    eqToHom hdet₁ ≫ W₁.map (eqToHom h_rel₁)
  let t₂ : W₂.obj Ω₂ ⟶ (abelianTopDiff ℂ B₂ g).obj :=
    W₂.map (eqToHom h_rel₂.symm) ≫ eqToHom hdet₂.symm
  let t₂_inv : (abelianTopDiff ℂ B₂ g).obj ⟶ W₂.obj Ω₂ :=
    eqToHom hdet₂ ≫ W₂.map (eqToHom h_rel₂)
  have ht₁_id : t₁ ≫ t₁_inv = 𝟙 _ := by
    change (W₁.map (eqToHom h_rel₁.symm) ≫ eqToHom hdet₁.symm) ≫
      (eqToHom hdet₁ ≫ W₁.map (eqToHom h_rel₁)) = 𝟙 _
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← W₁.map_comp,
      eqToHom_trans, eqToHom_refl, W₁.map_id]
  have ht₂_id : t₂ ≫ t₂_inv = 𝟙 _ := by
    change (W₂.map (eqToHom h_rel₂.symm) ≫ eqToHom hdet₂.symm) ≫
      (eqToHom hdet₂ ≫ W₂.map (eqToHom h_rel₂)) = 𝟙 _
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← W₂.map_comp,
      eqToHom_trans, eqToHom_refl, W₂.map_id]
  have h_top_eq : (abelianTopDiffEtaleIso ℂ g ψ).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B₂ g)) ≫
        (Scheme.Modules.pullback f).map t₂_inv ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂ ≫
        W₁.map (cotangentMap ℂ f) ≫ t₁ := by
    dsimp only [abelianTopDiffEtaleIso, fixedRankCotangentIso]
    erw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_hom,
      FiniteLocallyFreeSheaf.determinant_map_hom]
    simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
      eqToIso.hom, asIso_hom]
    have hnat :
        (Scheme.Modules.pullbackExteriorPowerComparison f g).app E₂.obj.obj ≫
          W₁.map ((Scheme.Modules.pullback f).map (eqToHom h_rel₂)) =
        (Scheme.Modules.pullback f).map (W₂.map (eqToHom h_rel₂)) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂ :=
      ((Scheme.Modules.pullbackExteriorPowerComparison f g).naturality (eqToHom h_rel₂)).symm
    have h_mid :
        ∀ (p : W₁.obj ((Scheme.Modules.pullback f).obj E₂.obj.obj) =
              ((FiniteLocallyFreeSheaf.determinant B₁.toScheme g).obj
                ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E₂)).obj)
          {M₁ : B₁.toScheme.Modules}
          (q₁ : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E₂).obj.obj = M₁)
          (q₂ : M₁ = (Scheme.Modules.pullback f).obj Ω₂),
        eqToHom p ≫
          eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj _) ≫
            W₁.map (eqToHom q₁ ≫ eqToHom q₂ ≫ cotangentMap ℂ f ≫ eqToHom h_rel₁.symm) ≫
              eqToHom hdet₁.symm =
        W₁.map ((Scheme.Modules.pullback f).map (eqToHom h_rel₂)) ≫
          W₁.map (cotangentMap ℂ f) ≫ t₁ := by
      intro p M₁ q₁ q₂
      have assoc_B : ∀ {A' B' C' D' : B₁.toScheme.Modules}
          (k₁ : A' ⟶ B') (k₂ : B' ⟶ C') (k₃ : C' ⟶ D'), (k₁ ≫ k₂) ≫ k₃ = k₁ ≫ k₂ ≫ k₃ :=
        fun k₁ k₂ k₃ ↦ Category.assoc k₁ k₂ k₃
      have heq_f : eqToHom q₁ ≫ eqToHom q₂ =
          eqToHom ((congrArg ObjectProperty.FullSubcategory.obj
            (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f E₂)).trans
            (FiniteLocallyFreeSheaf.pullback_obj_obj f E₂.obj)) ≫
            (Scheme.Modules.pullback f).map (eqToHom h_rel₂) := by
        rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
      rw [← Category.assoc (eqToHom q₁), heq_f, W₁.map_comp, W₁.map_comp, W₁.map_comp]
      erw [assoc_B, assoc_B, assoc_B]
      have hcoll :
          eqToHom p ≫
            eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj
              ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E₂)) ≫
            W₁.map (eqToHom ((congrArg ObjectProperty.FullSubcategory.obj
              (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f E₂)).trans
              (FiniteLocallyFreeSheaf.pullback_obj_obj f E₂.obj))) = 𝟙 _ := by
        erw [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
      rw [← assoc_B (eqToHom _) (W₁.map _) _, ← assoc_B (eqToHom p) _ _, hcoll,
        Category.id_comp]
    have hfront :
        ∀ (p : ((InvertibleSheaf.pullback f).obj
              ((FiniteLocallyFreeSheaf.determinant B₂.toScheme g).obj E₂)).obj =
            (Scheme.Modules.pullback f).obj (W₂.obj E₂.obj.obj)),
        eqToHom p = eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B₂ g)) ≫
          (Scheme.Modules.pullback f).map (eqToHom hdet₂) := by
      intro p; erw [eqToHom_map, eqToHom_trans]; rfl
    erw [Category.assoc, Category.assoc, h_mid _ _ _]
    rw [← Category.assoc ((Scheme.Modules.pullbackExteriorPowerComparison f g).app E₂.obj.obj),
      hnat, Category.assoc, ← Category.assoc (eqToHom _), hfront _, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback f).map (eqToHom hdet₂))]
    erw [← (Scheme.Modules.pullback f).map_comp]; rfl
  have h_hodge_eq : (hodgeLineEtaleIso ℂ g ψ).hom.hom =
      eqToHom (hodgeLine_obj ℂ B₂ g) ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app (abelianTopDiff ℂ B₂ g).obj ≫
        (Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (abelianTopDiff ℂ B₂ g).obj ≫
        (Scheme.Modules.pullback B₁.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B₂ g)).symm ≫
            (abelianTopDiffEtaleIso ℂ g ψ).hom.hom) ≫
        eqToHom (hodgeLine_obj ℂ B₁ g).symm := by
    dsimp only [hodgeLineEtaleIso]
    simp only [ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, eqToIso.hom]; rfl
  let dHom : W_C.obj (cotangentAtZero B₂) ⟶ (hodgeLine ℂ B₂ g).obj := (detPullbackIso ℂ B₂ g).hom
  let dInv : (hodgeLine ℂ B₁ g).obj ⟶ W_C.obj (cotangentAtZero B₁) := (detPullbackIso ℂ B₁ g).inv
  have hdHom : dHom = inv ((Scheme.Modules.pullbackExteriorPowerComparison B₂.zeroSection g).app Ω₂) ≫
      (Scheme.Modules.pullback B₂.zeroSection).map t₂ ≫ eqToHom (hodgeLine_obj ℂ B₂ g).symm :=
    detPullbackIso_hom_clean B₂ g
  have hdInv : dInv = eqToHom (hodgeLine_obj ℂ B₁ g) ≫
      (Scheme.Modules.pullback B₁.zeroSection).map t₁_inv ≫
      (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app Ω₁ :=
    detPullbackIso_inv_clean B₁ g
  have h_eq1 : eqToHom (hodgeLine_obj ℂ B₁ g).symm ≫ eqToHom (hodgeLine_obj ℂ B₁ g) =
      𝟙 ((Scheme.Modules.pullback B₁.zeroSection).obj (abelianTopDiff ℂ B₁ g).obj) := by
    rw [eqToHom_trans, eqToHom_refl]
  have h_eq2' : eqToHom (hodgeLine_obj ℂ B₂ g).symm ≫ eqToHom (hodgeLine_obj ℂ B₂ g) =
      𝟙 ((Scheme.Modules.pullback B₂.zeroSection).obj (abelianTopDiff ℂ B₂ g).obj) := by
    rw [eqToHom_trans, eqToHom_refl]
  have h_eq2 :
      (Scheme.Modules.pullback B₁.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff ℂ B₂ g)).symm ≫
            (abelianTopDiffEtaleIso ℂ g ψ).hom.hom) =
      (Scheme.Modules.pullback B₁.zeroSection).map ((Scheme.Modules.pullback f).map t₂_inv) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map (W₁.map (cotangentMap ℂ f)) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map t₁ := by
    rw [h_top_eq, ← Category.assoc (eqToHom (InvertibleSheaf.pullback_obj_obj f _).symm),
      eqToHom_trans, eqToHom_refl, Category.id_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
  have h_slide1 := (Scheme.Modules.pullbackCongr hz.symm).hom.naturality t₂
  have h_slide2 := (Scheme.Modules.pullbackComp B₁.zeroSection f).inv.naturality t₂
  have h_t1_cancel : (Scheme.Modules.pullback B₁.zeroSection).map t₁ ≫
      (Scheme.Modules.pullback B₁.zeroSection).map t₁_inv = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ht₁_id, CategoryTheory.Functor.map_id]
  have h_mid_conj :
      ((Scheme.Modules.pullback B₂.zeroSection).map t₂ ≫ eqToHom (hodgeLine_obj ℂ B₂ g).symm) ≫
        (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
        (eqToHom (hodgeLine_obj ℂ B₁ g) ≫ (Scheme.Modules.pullback B₁.zeroSection).map t₁_inv) =
      (Scheme.Modules.pullbackCongr hz.symm).hom.app (W₂.obj Ω₂) ≫
        (Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (W₂.obj Ω₂) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map (W₁.map (cotangentMap ℂ f)) := by
    rw [h_hodge_eq, h_eq2]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (hodgeLine_obj ℂ B₂ g).symm), h_eq2', Category.id_comp,
      ← Category.assoc ((Scheme.Modules.pullback B₂.zeroSection).map t₂),
      h_slide1, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback (B₁.zeroSection ≫ f)).map t₂),
      h_slide2, Category.assoc]
    erw [← Category.assoc ((Scheme.Modules.pullback B₁.zeroSection).map ((Scheme.Modules.pullback f).map t₂)),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ht₂_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc (eqToHom (hodgeLine_obj ℂ B₁ g).symm), h_eq1, Category.id_comp,
      h_t1_cancel, Category.comp_id]
  have hnat_C := (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).naturality
    (cotangentMap ℂ f)
  have hcomp_C :=
    (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp B₁.zeroSection f g Ω₂).symm
  have hcongr_C : ∀ {g₁ g₂ : Spec (.of ℂ) ⟶ B₂.toScheme} (h : g₁ = g₂),
      (Scheme.Modules.pullbackCongr h).hom.app (W₂.obj Ω₂) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g₂ g).app Ω₂ =
      (Scheme.Modules.pullbackExteriorPowerComparison g₁ g).app Ω₂ ≫
        W_C.map ((Scheme.Modules.pullbackCongr h).hom.app Ω₂) := fun h ↦ by
    subst h; dsimp [Scheme.Modules.pullbackCongr]; erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have assoc_m : ∀ {A' B' C' D' : (Spec (.of ℂ)).Modules}
      (k₁ : A' ⟶ B') (k₂ : B' ⟶ C') (k₃ : C' ⟶ D'), (k₁ ≫ k₂) ≫ k₃ = k₁ ≫ k₂ ≫ k₃ :=
    fun k₁ k₂ k₃ ↦ Category.assoc k₁ k₂ k₃
  change dHom ≫ (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫ dInv = W_C.map (etaEtale₂ ψ hz)
  rw [hdHom, hdInv]
  have h_reassoc :
      (inv ((Scheme.Modules.pullbackExteriorPowerComparison B₂.zeroSection g).app Ω₂) ≫
          (Scheme.Modules.pullback B₂.zeroSection).map t₂ ≫ eqToHom (hodgeLine_obj ℂ B₂ g).symm) ≫
        (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
        (eqToHom (hodgeLine_obj ℂ B₁ g) ≫
          (Scheme.Modules.pullback B₁.zeroSection).map t₁_inv ≫
          (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app Ω₁) =
      inv ((Scheme.Modules.pullbackExteriorPowerComparison B₂.zeroSection g).app Ω₂) ≫
        (((Scheme.Modules.pullback B₂.zeroSection).map t₂ ≫ eqToHom (hodgeLine_obj ℂ B₂ g).symm) ≫
          (hodgeLineEtaleIso ℂ g ψ).hom.hom ≫
          (eqToHom (hodgeLine_obj ℂ B₁ g) ≫ (Scheme.Modules.pullback B₁.zeroSection).map t₁_inv)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app Ω₁ := by
    simp only [assoc_m]
  rw [h_reassoc, h_mid_conj]
  have h_step1 :
      ((Scheme.Modules.pullback B₁.zeroSection).map (W₁.map (cotangentMap ℂ f))) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app Ω₁ =
      (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app
          ((Scheme.Modules.pullback f).obj Ω₂) ≫
        W_C.map ((Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)) := by
    erw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map] at hnat_C
    exact hnat_C
  have h_step2 :
      (Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (W₂.obj Ω₂) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app
          ((Scheme.Modules.pullback f).obj Ω₂) ≫
        W_C.map ((Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)) =
      (Scheme.Modules.pullbackExteriorPowerComparison (B₁.zeroSection ≫ f) g).app Ω₂ ≫
        W_C.map ((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app Ω₂) ≫
        W_C.map ((Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)) := by
    rw [← assoc_m ((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (W₂.obj Ω₂)),
      ← assoc_m (((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (W₂.obj Ω₂)) ≫
        (Scheme.Modules.pullback B₁.zeroSection).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂))]
    have hcomp_C' :
        ((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (W₂.obj Ω₂) ≫
          (Scheme.Modules.pullback B₁.zeroSection).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂)) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app
            ((Scheme.Modules.pullback f).obj Ω₂) =
        (Scheme.Modules.pullbackExteriorPowerComparison (B₁.zeroSection ≫ f) g).app Ω₂ ≫
          W_C.map ((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app Ω₂) := by
      rw [assoc_m]; exact hcomp_C
    rw [hcomp_C', assoc_m]
  have h_step3 :
      (Scheme.Modules.pullbackCongr hz.symm).hom.app (W₂.obj Ω₂) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison (B₁.zeroSection ≫ f) g).app Ω₂ ≫
        W_C.map ((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app Ω₂) ≫
        W_C.map ((Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)) =
      (Scheme.Modules.pullbackExteriorPowerComparison B₂.zeroSection g).app Ω₂ ≫
        W_C.map ((Scheme.Modules.pullbackCongr hz.symm).hom.app Ω₂) ≫
        W_C.map ((Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app Ω₂) ≫
        W_C.map ((Scheme.Modules.pullback B₁.zeroSection).map (cotangentMap ℂ f)) := by
    rw [← assoc_m ((Scheme.Modules.pullbackCongr hz.symm).hom.app (W₂.obj Ω₂)),
      hcongr_C hz.symm, assoc_m]
  change inv ((Scheme.Modules.pullbackExteriorPowerComparison B₂.zeroSection g).app Ω₂) ≫
      (Scheme.Modules.pullbackCongr hz.symm).hom.app (W₂.obj Ω₂) ≫
      (Scheme.Modules.pullbackComp B₁.zeroSection f).inv.app (W₂.obj Ω₂) ≫
      (Scheme.Modules.pullback B₁.zeroSection).map
        ((Scheme.Modules.pullbackExteriorPowerComparison f g).app Ω₂) ≫
      ((Scheme.Modules.pullback B₁.zeroSection).map (W₁.map (cotangentMap ℂ f)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison B₁.zeroSection g).app Ω₁) = _
  rw [h_step1, h_step2, h_step3, IsIso.inv_hom_id_assoc, ← W_C.map_comp, ← W_C.map_comp]
  rfl

end TwoObjComplexEvalAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
