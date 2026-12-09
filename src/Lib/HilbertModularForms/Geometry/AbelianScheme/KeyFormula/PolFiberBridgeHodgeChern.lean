module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeOverId
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChangeCoh
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift

/-!
# Restriction Compatibility of `polLieChern` on Affine Opens

`polLieChern_overId`: compatibility of `polLieChern` with an isomorphism `e : B₁ ≅ B₂` over
`Spec (.of R')`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section OverId

variable (R' : Type) [CommRing R'] {B₁ B₂ : AbelianScheme (Spec (.of R'))}
  (e : B₁.toScheme ≅ B₂.toScheme)

private lemma prodCotangentMulProj_overId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (eProd : (B₁.prod B₁).toScheme ⟶ (B₂.prod B₂).toScheme)
    (H_P : letI : (B₁.prod B₁).toScheme.Over (Spec (.of R')) := ⟨(B₁.prod B₁).toOver.hom⟩
      letI : (B₂.prod B₂).toScheme.Over (Spec (.of R')) := ⟨(B₂.prod B₂).toOver.hom⟩
      IsPullback eProd ((B₁.prod B₁).toScheme ↘ Spec (.of R'))
        ((B₂.prod B₂).toScheme ↘ Spec (.of R')) (Spec.map (CommRingCat.ofHom (algebraMap R' R'))))
    (hp₁ : eProd ≫ pullback.fst B₂.toOver.hom B₂.toOver.hom =
      pullback.fst B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hp₂ : eProd ≫ pullback.snd B₂.toOver.hom B₂.toOver.hom =
      pullback.snd B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hmul : eProd ≫ μ[B₂.toOver].left = μ[B₁.toOver].left ≫ e.hom) :
    let _ : B₁.toScheme.Over (Spec (.of R')) := ⟨B₁.toOver.hom⟩
    let _ : B₂.toScheme.Over (Spec (.of R')) := ⟨B₂.toOver.hom⟩
    let _ : e.hom.IsOver (Spec (.of R')) := ⟨he⟩
    let _ : CompactSpace B₁.toScheme := QuasiCompact.compactSpace_of_compactSpace B₁.toOver.hom
    let _ : CompactSpace B₂.toScheme := QuasiCompact.compactSpace_of_compactSpace B₂.toOver.hom
    let _ : IsSeparated (B₁.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated B₁.toOver.hom)
    let _ : IsSeparated (B₂.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated B₂.toOver.hom)
    let _ : IsAffineHom e.hom := inferInstance
    let H_e := isPullback_overId_self R' e he
    (cotangentSourceBaseChangeIso H_e hmul).hom ≫ prodCotangentMulProj R' B₁ =
      (Scheme.Modules.pullback eProd).map (prodCotangentMulProj R' B₂) ≫
        (cotangentSourceBaseChangeIso H_e hp₂).hom := by
  intro _ _ _ _ _ _ _ _ H_e
  let P₁ := (B₁.prod B₁).toScheme
  let P₂ := (B₂.prod B₂).toScheme
  let _ : P₁.Over (Spec (.of R')) := ⟨(B₁.prod B₁).toOver.hom⟩
  let _ : P₂.Over (Spec (.of R')) := ⟨(B₂.prod B₂).toOver.hom⟩
  let p₁_1 : P₁ ⟶ B₁.toScheme := pullback.fst B₁.toOver.hom B₁.toOver.hom
  let p₂_1 : P₁ ⟶ B₁.toScheme := pullback.snd B₁.toOver.hom B₁.toOver.hom
  let p₁_2 : P₂ ⟶ B₂.toScheme := pullback.fst B₂.toOver.hom B₂.toOver.hom
  let p₂_2 : P₂ ⟶ B₂.toScheme := pullback.snd B₂.toOver.hom B₂.toOver.hom
  have : p₁_1.IsOver (Spec (.of R')) := ⟨rfl⟩
  have : p₂_1.IsOver (Spec (.of R')) := ⟨pullback.condition.symm⟩
  have : p₁_2.IsOver (Spec (.of R')) := ⟨rfl⟩
  have : p₂_2.IsOver (Spec (.of R')) := ⟨pullback.condition.symm⟩
  let m₁ : P₁ ⟶ B₁.toScheme := μ[B₁.toOver].left
  let m₂ : P₂ ⟶ B₂.toScheme := μ[B₂.toOver].left
  have : m₁.IsOver (Spec (.of R')) := ⟨Over.w μ[B₁.toOver]⟩
  have : m₂.IsOver (Spec (.of R')) := ⟨Over.w μ[B₂.toOver]⟩
  have _ := isIso_biprodDesc_cotangentMap_prod R' B₁
  have _ := isIso_biprodDesc_cotangentMap_prod R' B₂
  let b₁ := asIso (biprod.desc (cotangentMap R' p₁_1) (cotangentMap R' p₂_1))
  let b₂ := asIso (biprod.desc (cotangentMap R' p₁_2) (cotangentMap R' p₂_2))
  have hm_sq : (cotangentSourceBaseChangeIso H_e hmul).hom ≫ cotangentMap R' m₁ =
      (Scheme.Modules.pullback eProd).map (cotangentMap R' m₂) ≫ (relativeDifferentialsBaseChangeIso H_P).hom :=
    cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_P H_e hmul
  have hp₁_sq : (cotangentSourceBaseChangeIso H_e hp₁).hom ≫ cotangentMap R' p₁_1 =
      (Scheme.Modules.pullback eProd).map (cotangentMap R' p₁_2) ≫ (relativeDifferentialsBaseChangeIso H_P).hom :=
    cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_P H_e hp₁
  have hp₂_sq : (cotangentSourceBaseChangeIso H_e hp₂).hom ≫ cotangentMap R' p₂_1 =
      (Scheme.Modules.pullback eProd).map (cotangentMap R' p₂_2) ≫ (relativeDifferentialsBaseChangeIso H_P).hom :=
    cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_P H_e hp₂
  have hb_sq : (relativeDifferentialsBaseChangeIso H_P).hom ≫ b₁.inv ≫ biprod.snd =
      (Scheme.Modules.pullback eProd).map (b₂.inv ≫ biprod.snd) ≫ (cotangentSourceBaseChangeIso H_e hp₂).hom := by
    let F := Scheme.Modules.pullback eProd
    apply (cancel_epi (F.map b₂.hom)).1
    have hinl : F.map biprod.inl ≫ F.map b₂.hom ≫ (relativeDifferentialsBaseChangeIso H_P).hom ≫
          b₁.inv ≫ biprod.snd =
        F.map biprod.inl ≫ F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd) ≫
          (cotangentSourceBaseChangeIso H_e hp₂).hom := by
      have hL1 : F.map biprod.inl ≫ F.map b₂.hom = F.map (cotangentMap R' p₁_2) := by
        rw [← Functor.map_comp]; exact congrArg F.map (biprod.inl_desc _ _)
      have hL2 : cotangentMap R' p₁_1 ≫ b₁.inv ≫ biprod.snd = 0 := by
        have h : cotangentMap R' p₁_1 = biprod.inl ≫ b₁.hom := (biprod.inl_desc _ _).symm
        rw [h, Category.assoc, b₁.hom_inv_id_assoc, biprod.inl_snd]
      rw [← Category.assoc (F.map biprod.inl), hL1,
        ← Category.assoc _ (relativeDifferentialsBaseChangeIso H_P).hom _]
      dsimp only [F]; rw [← hp₁_sq, Category.assoc, hL2, comp_zero]
      have hR1 : F.map biprod.inl ≫ F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd) = 0 := by
        rw [← Functor.map_comp, ← Functor.map_comp, b₂.hom_inv_id_assoc, biprod.inl_snd, Functor.map_zero]
      exact (congrArg (· ≫ (cotangentSourceBaseChangeIso H_e hp₂).hom) hR1).trans zero_comp |>.symm
    have hinr : F.map biprod.inr ≫ F.map b₂.hom ≫ (relativeDifferentialsBaseChangeIso H_P).hom ≫
          b₁.inv ≫ biprod.snd =
        F.map biprod.inr ≫ F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd) ≫
          (cotangentSourceBaseChangeIso H_e hp₂).hom := by
      have hL1 : F.map biprod.inr ≫ F.map b₂.hom = F.map (cotangentMap R' p₂_2) := by
        rw [← Functor.map_comp]; exact congrArg F.map (biprod.inr_desc _ _)
      have hL2 : cotangentMap R' p₂_1 ≫ b₁.inv ≫ biprod.snd = 𝟙 _ := by
        have h : cotangentMap R' p₂_1 = biprod.inr ≫ b₁.hom := (biprod.inr_desc _ _).symm
        rw [h, Category.assoc, b₁.hom_inv_id_assoc, biprod.inr_snd]
      rw [← Category.assoc (F.map biprod.inr), hL1,
        ← Category.assoc _ (relativeDifferentialsBaseChangeIso H_P).hom _]
      dsimp only [F]; rw [← hp₂_sq, Category.assoc, hL2, Category.comp_id]
      have hR1 : F.map biprod.inr ≫ F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd) = 𝟙 _ := by
        rw [← Functor.map_comp, ← Functor.map_comp, b₂.hom_inv_id_assoc, biprod.inr_snd, CategoryTheory.Functor.map_id]
      calc (cotangentSourceBaseChangeIso H_e hp₂).hom
          = 𝟙 _ ≫ (cotangentSourceBaseChangeIso H_e hp₂).hom := (Category.id_comp _).symm
        _ = (F.map biprod.inr ≫ F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd)) ≫
              (cotangentSourceBaseChangeIso H_e hp₂).hom := by rw [hR1]
        _ = F.map biprod.inr ≫ F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd) ≫
              (cotangentSourceBaseChangeIso H_e hp₂).hom := by simp only [Category.assoc]
    let Y₁ := (Scheme.Modules.pullback p₁_2).obj (B₂.toScheme.relativeDifferentials R')
    let Y₂ := (Scheme.Modules.pullback p₂_2).obj (B₂.toScheme.relativeDifferentials R')
    have hsplit (f0 : F.obj (Y₁ ⊞ Y₂) ⟶ ((Scheme.Modules.pullback p₂_1).obj (B₁.toScheme.relativeDifferentials R'))) :
        f0 = F.map (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁) ≫ (F.map (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) ≫ f0) +
          F.map (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂) ≫ (F.map (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂) ≫ f0) := by
      calc f0 = F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f0 := by
            rw [biprod.total, CategoryTheory.Functor.map_id, Category.id_comp]
        _ = _ := by rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Preadditive.add_comp, Category.assoc, Category.assoc]
    rw [hsplit (F.map b₂.hom ≫ (relativeDifferentialsBaseChangeIso H_P).hom ≫ b₁.inv ≫ biprod.snd),
      hsplit (F.map b₂.hom ≫ F.map (b₂.inv ≫ biprod.snd) ≫ (cotangentSourceBaseChangeIso H_e hp₂).hom), hinl, hinr]
  dsimp [prodCotangentMulProj]
  rw [← Category.assoc, hm_sq, Category.assoc]
  erw [hb_sq]
  have hb_eq : b₂.inv = inv (biprod.desc (cotangentMap R' p₁_2) (cotangentMap R' p₂_2)) := rfl
  rw [Functor.map_comp, ← Functor.map_comp, ← hb_eq, ← Category.assoc, ← Functor.map_comp]

private lemma prodZeroSectionLeft_overId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection)
    (eProd : (B₁.prod B₁).toScheme ⟶ (B₂.prod B₂).toScheme)
    (hp₁ : eProd ≫ pullback.fst B₂.toOver.hom B₂.toOver.hom =
      pullback.fst B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hp₂ : eProd ≫ pullback.snd B₂.toOver.hom B₂.toOver.hom =
      pullback.snd B₁.toOver.hom B₁.toOver.hom ≫ e.hom) :
    e.hom ≫ prodZeroSectionLeft R' B₂ = prodZeroSectionLeft R' B₁ ≫ eProd := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hp₁, ← Category.assoc]
    change e.hom ≫ (lift (𝟙 B₂.toOver) (toUnit B₂.toOver ≫ η[B₂.toOver]) ≫
        fst B₂.toOver B₂.toOver).left =
      (lift (𝟙 B₁.toOver) (toUnit B₁.toOver ≫ η[B₁.toOver]) ≫
        fst B₁.toOver B₁.toOver).left ≫ e.hom
    simp
  · rw [Category.assoc e.hom, prodZeroSectionLeft_comp_snd,
      Category.assoc (prodZeroSectionLeft R' B₁), hp₂, ← Category.assoc (prodZeroSectionLeft R' B₁),
      prodZeroSectionLeft_comp_snd, Category.assoc, ← Category.assoc e.hom, he, ← hz]

private lemma invCotangentProj_overId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection)
    (eProd : (B₁.prod B₁).toScheme ⟶ (B₂.prod B₂).toScheme)
    (H_P : letI : (B₁.prod B₁).toScheme.Over (Spec (.of R')) := ⟨(B₁.prod B₁).toOver.hom⟩
      letI : (B₂.prod B₂).toScheme.Over (Spec (.of R')) := ⟨(B₂.prod B₂).toOver.hom⟩
      IsPullback eProd ((B₁.prod B₁).toScheme ↘ Spec (.of R'))
        ((B₂.prod B₂).toScheme ↘ Spec (.of R')) (Spec.map (CommRingCat.ofHom (algebraMap R' R'))))
    (hp₁ : eProd ≫ pullback.fst B₂.toOver.hom B₂.toOver.hom =
      pullback.fst B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hp₂ : eProd ≫ pullback.snd B₂.toOver.hom B₂.toOver.hom =
      pullback.snd B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hmul : eProd ≫ μ[B₂.toOver].left = μ[B₁.toOver].left ≫ e.hom) :
    let _ : B₁.toScheme.Over (Spec (.of R')) := ⟨B₁.toOver.hom⟩
    let _ : B₂.toScheme.Over (Spec (.of R')) := ⟨B₂.toOver.hom⟩
    let _ : e.hom.IsOver (Spec (.of R')) := ⟨he⟩
    let _ : CompactSpace B₁.toScheme := QuasiCompact.compactSpace_of_compactSpace B₁.toOver.hom
    let _ : CompactSpace B₂.toScheme := QuasiCompact.compactSpace_of_compactSpace B₂.toOver.hom
    let _ : IsSeparated (B₁.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated B₁.toOver.hom)
    let _ : IsSeparated (B₂.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated B₂.toOver.hom)
    let _ : IsAffineHom e.hom := inferInstance
    let H_e := isPullback_overId_self R' e he
    (relativeDifferentialsBaseChangeIso H_e).hom ≫ invCotangentProj R' B₁ =
      (Scheme.Modules.pullback e.hom).map (invCotangentProj R' B₂) ≫
        (Scheme.Modules.pullbackComp e.hom B₂.toOver.hom).hom.app (abelianHodgeSheaf R' B₂) ≫
        (Scheme.Modules.pullbackCongr (he.trans (Category.comp_id _).symm)).hom.app
          (abelianHodgeSheaf R' B₂) ≫
        (Scheme.Modules.pullbackComp B₁.toOver.hom (𝟙 (Spec (.of R')))).inv.app
          (abelianHodgeSheaf R' B₂) ≫
        (Scheme.Modules.pullback B₁.toOver.hom).map
          (abelianHodgeSheafPullIsoOverId R' e he hz).hom := by
  intro _ _ _ _ _ _ _ _ H_e
  let Ω₂ := B₂.toScheme.relativeDifferentials R'
  let α := relativeDifferentialsBaseChangeIso H_e
  have hσ_w := prodZeroSectionLeft_overId R' e he hz eProd hp₁ hp₂
  have hmid : prodCotangentMulProj R' B₁ =
      ((Scheme.Modules.pullback (μ[B₁.toOver].left)).map α.inv ≫
          (Scheme.Modules.pullbackComp (μ[B₁.toOver].left) e.hom).hom.app Ω₂ ≫
          (Scheme.Modules.pullbackCongr hmul).inv.app Ω₂ ≫
          (Scheme.Modules.pullbackComp eProd (μ[B₂.toOver].left)).inv.app Ω₂) ≫
        (Scheme.Modules.pullback eProd).map (prodCotangentMulProj R' B₂) ≫
        ((Scheme.Modules.pullbackComp eProd (pullback.snd B₂.toOver.hom B₂.toOver.hom)).hom.app Ω₂ ≫
          (Scheme.Modules.pullbackCongr hp₂).hom.app Ω₂ ≫
          (Scheme.Modules.pullbackComp (pullback.snd B₁.toOver.hom B₁.toOver.hom) e.hom).inv.app Ω₂ ≫
          (Scheme.Modules.pullback (pullback.snd B₁.toOver.hom B₁.toOver.hom)).map α.hom) := by
    have hm1 : prodCotangentMulProj R' B₁ =
        (cotangentSourceBaseChangeIso H_e hmul).inv ≫
          (Scheme.Modules.pullback eProd).map (prodCotangentMulProj R' B₂) ≫
          (cotangentSourceBaseChangeIso H_e hp₂).hom := by
      rw [← cancel_epi (cotangentSourceBaseChangeIso H_e hmul).hom, Iso.hom_inv_id_assoc]
      exact prodCotangentMulProj_overId R' e he eProd H_P hp₁ hp₂ hmul
    rw [hm1, cotangentSourceBaseChangeIso_inv, cotangentSourceBaseChangeIso_hom,
      ← relativeDifferentialsBaseChangeIso_hom H_e]
  have hleft := pullback_sectionRetract_coh e.hom eProd (prodZeroSectionLeft R' B₂)
    (prodZeroSectionLeft R' B₁) μ[B₂.toOver].left μ[B₁.toOver].left
    (prodZeroSectionLeft_comp_mul R' B₂) (prodZeroSectionLeft_comp_mul R' B₁)
    hσ_w hmul Ω₂ (B₁.toScheme.relativeDifferentials R') α
  have hright := pullback_commSq_coh e.hom eProd (𝟙 (Spec (.of R'))) (prodZeroSectionLeft R' B₂)
    (prodZeroSectionLeft R' B₁) (pullback.snd B₂.toOver.hom B₂.toOver.hom)
    (pullback.snd B₁.toOver.hom B₁.toOver.hom) B₂.toOver.hom B₁.toOver.hom B₂.zeroSection B₁.zeroSection
    (prodZeroSectionLeft_comp_snd R' B₂) (prodZeroSectionLeft_comp_snd R' B₁)
    hσ_w hp₂ (he.trans (Category.comp_id _).symm) (hz.trans (Category.id_comp _).symm)
    Ω₂ (B₁.toScheme.relativeDifferentials R') α
  dsimp only [invCotangentProj, abelianHodgeSheafPullIsoOverId, abelianHodgeSheaf, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [hmid, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackCompIsoId _).inv.app _),
    ← Category.assoc α.hom, hleft,
    Functor.map_comp (Scheme.Modules.pullback (prodZeroSectionLeft R' B₁))
      ((Scheme.Modules.pullback eProd).map (prodCotangentMulProj R' B₂))]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp (prodZeroSectionLeft R' B₁) eProd).inv.app _),
    ← Category.assoc ((Scheme.Modules.pullbackCongr hσ_w).hom.app _),
    ← Category.assoc ((Scheme.Modules.pullbackComp e.hom (prodZeroSectionLeft R' B₂)).hom.app _)]
  have hnat_mid : (Scheme.Modules.pullbackComp e.hom (prodZeroSectionLeft R' B₂)).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app _ ≫
        (Scheme.Modules.pullbackComp (prodZeroSectionLeft R' B₁) eProd).inv.app _ ≫
        (Scheme.Modules.pullback (prodZeroSectionLeft R' B₁)).map
          ((Scheme.Modules.pullback eProd).map (prodCotangentMulProj R' B₂)) =
      (Scheme.Modules.pullback e.hom).map
          ((Scheme.Modules.pullback (prodZeroSectionLeft R' B₂)).map (prodCotangentMulProj R' B₂)) ≫
        (Scheme.Modules.pullbackComp e.hom (prodZeroSectionLeft R' B₂)).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app _ ≫
        (Scheme.Modules.pullbackComp (prodZeroSectionLeft R' B₁) eProd).inv.app _ := by
    have hn1 := (Scheme.Modules.pullbackComp (prodZeroSectionLeft R' B₁) eProd).inv.naturality
      (prodCotangentMulProj R' B₂)
    have hn2 := (Scheme.Modules.pullbackCongr hσ_w).hom.naturality (prodCotangentMulProj R' B₂)
    have hn3 := (Scheme.Modules.pullbackComp e.hom (prodZeroSectionLeft R' B₂)).hom.naturality
      (prodCotangentMulProj R' B₂)
    dsimp only [Functor.comp_map] at hn1 hn3
    rw [hn1.symm, reassoc_of% hn2.symm, reassoc_of% hn3.symm]
  rw [hnat_mid]
  simp only [Category.assoc]
  rw [hright, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rfl

theorem polLieChern_overId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection)
    (eProd : (B₁.prod B₁).toScheme ⟶ (B₂.prod B₂).toScheme)
    (H_P : letI : (B₁.prod B₁).toScheme.Over (Spec (.of R')) := ⟨(B₁.prod B₁).toOver.hom⟩
      letI : (B₂.prod B₂).toScheme.Over (Spec (.of R')) := ⟨(B₂.prod B₂).toOver.hom⟩
      IsPullback eProd ((B₁.prod B₁).toScheme ↘ Spec (.of R'))
        ((B₂.prod B₂).toScheme ↘ Spec (.of R')) (Spec.map (CommRingCat.ofHom (algebraMap R' R'))))
    (hp₁ : eProd ≫ pullback.fst B₂.toOver.hom B₂.toOver.hom =
      pullback.fst B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hp₂ : eProd ≫ pullback.snd B₂.toOver.hom B₂.toOver.hom =
      pullback.snd B₁.toOver.hom B₁.toOver.hom ≫ e.hom)
    (hmul : eProd ≫ μ[B₂.toOver].left = μ[B₁.toOver].left ≫ e.hom)
    (M₂ : InvertibleSheaf B₂.toScheme) (v : lieAlg R' B₂) :
    let _ : B₁.toScheme.Over (Spec (.of R')) := ⟨B₁.toOver.hom⟩
    let _ : B₂.toScheme.Over (Spec (.of R')) := ⟨B₂.toOver.hom⟩
    let _ : e.hom.IsOver (Spec (.of R')) := ⟨he⟩
    let _ : CompactSpace B₁.toScheme := QuasiCompact.compactSpace_of_compactSpace B₁.toOver.hom
    let _ : CompactSpace B₂.toScheme := QuasiCompact.compactSpace_of_compactSpace B₂.toOver.hom
    let _ : IsSeparated (B₁.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated B₁.toOver.hom)
    let _ : IsSeparated (B₂.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated B₂.toOver.hom)
    let _ : IsAffineHom e.hom := inferInstance
    exposedCechPullbackHom R' e.hom 1 (polLieChern R' B₂ M₂ v) =
      polLieChern R' B₁ ((InvertibleSheaf.pullback e.hom).obj M₂)
        (lieAlgEquivOverId R' e he hz v) := by
  intro _ _ _ _ _ _ _ _
  let H_e := isPullback_overId_self R' e he
  have hcot : (relativeDifferentialsBaseChangeIso H_e).hom ≫
        lieToCotangentHom R' B₁ (lieAlgEquivOverId R' e he hz v) =
      (Scheme.Modules.pullback e.hom).map (lieToCotangentHom R' B₂ v) ≫
        (Scheme.Modules.pullbackObjUnitIso e.hom).hom := by
    dsimp only [lieToCotangentHom]
    rw [← Category.assoc, invCotangentProj_overId R' e he hz eProd H_P hp₁ hp₂ hmul]
    simp only [Category.assoc, Functor.map_comp]
    congr 1
    rw [← Category.assoc ((Scheme.Modules.pullback B₁.toOver.hom).map _),
      ← Functor.map_comp, hodgeDualSheafHom_overId R' e he hz v, Functor.map_comp]
    simp only [Category.assoc]
    have hn1 := (Scheme.Modules.pullbackComp B₁.toOver.hom (𝟙 (Spec (.of R')))).inv.naturality (hodgeDualSheafHom R' B₂ v)
    have hn2 := (Scheme.Modules.pullbackCongr (he.trans (Category.comp_id _).symm)).hom.naturality (hodgeDualSheafHom R' B₂ v)
    have hn3 := (Scheme.Modules.pullbackComp e.hom B₂.toOver.hom).hom.naturality (hodgeDualSheafHom R' B₂ v)
    dsimp only [Functor.comp_map] at hn1 hn3
    rw [← Category.assoc ((Scheme.Modules.pullbackComp B₁.toOver.hom (𝟙 _)).inv.app _), ← hn1,
      Category.assoc, ← Category.assoc ((Scheme.Modules.pullbackCongr _).hom.app _), ← hn2,
      Category.assoc, ← Category.assoc ((Scheme.Modules.pullbackComp e.hom B₂.toOver.hom).hom.app _),
      ← hn3]; simp only [Category.assoc]; congr 1
    rw [Scheme.Modules.pullbackObjUnitIso_comp,
      Scheme.Modules.pullbackObjUnitIso_congr (he.trans (Category.comp_id _).symm),
      ← cancel_epi ((Scheme.Modules.pullbackComp e.hom B₂.toOver.hom).inv.app _),
      Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackObjUnitIso_comp]
  have hrel : PolDer.IsRelated e.hom (lieToPolDer R' B₂ v)
      (lieToPolDer R' B₁ (lieAlgEquivOverId R' e he hz v)) := by
    intro W a
    have hh := congrArg (fun α ↦ α.app (e.hom ⁻¹ᵁ W)
      (e.hom.pullbackSections (B₂.toScheme.relativeDifferentials R') W
        ((B₂.toScheme.universalDerivation R').d (X := op W) a))) hcot
    conv_lhs at hh => rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    conv_rhs at hh => rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    erw [relativeDifferentialsBaseChangeIso_hom, relativeDifferentialsPullbackHom_app_pullbackSections_d] at hh
    have hnat := e.hom.pullbackSections_naturality (B₂.toScheme.relativeDifferentials R') W
      (lieToCotangentHom R' B₂ v) ((B₂.toScheme.universalDerivation R').d (X := op W) a)
    erw [hnat] at hh
    have hε := e.hom.pullbackObjUnitIso_hom_app_pullbackSections_ε W
      ((lieToCotangentHom R' B₂ v).app W ((B₂.toScheme.universalDerivation R').d (X := op W) a))
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    erw [hε, ConcreteCategory.id_apply] at hh
    dsimp only [lieToPolDer, LinearMap.coe_mk, AddHom.coe_mk, polDerOfDerivation_d]
    rw [Scheme.relativeDifferentialsHomEquiv_apply, Scheme.relativeDifferentialsHomEquiv_apply]
    exact hh
  exact exposedCechPullbackHom_exposedPolChern R' e.hom M₂.obj _ _ hrel
end OverId
end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
