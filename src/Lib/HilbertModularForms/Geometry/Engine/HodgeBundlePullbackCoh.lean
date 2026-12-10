module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSpecCoherence
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.BigZariski
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Pullback Coherence and Affine-Cover Descent Helpers for the Hodge Bundle

Packages the pullback coherence isomorphisms `hodgeLinePullbackIso` and `qcohHodgePullIso`
for `A.baseChange p` along affine morphisms `Spec R₂ ⟶ Spec R₁` over an arbitrary base
scheme `S : Scheme.{0}`, proves their unitality and composition cocycle identities in
`Descent.qcohPseudofunctor`, and provides the `mapComp'` coherence lemmas and affine-cover
fpqc extensionality helper `affCoverF_pullHom_ext` used in global descent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

def hodgeLinePullbackIso {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂) :
    letI := smooth_baseChange A g p₁
    letI := smooth_baseChange A g p₂
    (InvertibleSheaf.pullback φ).obj (hodgeLine R₁ (A.baseChange p₁) g) ≅
      hodgeLine R₂ (A.baseChange p₂) g :=
  letI := smooth_baseChange A g p₁
  letI := smooth_baseChange A g p₂
  hodgeLineMapIso g φ (baseChangeLift A p₁ p₂ φ hφ)
    (isPullback_baseChangeLift A p₁ p₂ φ hφ) (zeroSection_baseChangeLift A p₁ p₂ φ hφ)

lemma hodgeLinePullbackIso_id {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R : CommRingCat.{0}} (p : Spec R ⟶ S) :
    letI := smooth_baseChange A g p
    (hodgeLinePullbackIso A g p p (𝟙 _) (Category.id_comp p)).hom =
      (InvertibleSheaf.pullbackId (Spec R)).hom.app (hodgeLine R (A.baseChange p) g) := by
  have := smooth_baseChange A g p
  dsimp [hodgeLinePullbackIso]
  rw [hodgeLineMapIso_congr g (baseChangeLift_id A p) _ (.id_horiz _) _ (by simp)]
  exact hodgeLineMapIso_id g (.id_horiz _) (by simp)

lemma hodgeLinePullbackIso_comp {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    {R₁ R₂ R₃ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S) (p₃ : Spec R₃ ⟶ S)
    (φ : Spec R₂ ⟶ Spec R₁) (ψ : Spec R₃ ⟶ Spec R₂)
    (hφ : φ ≫ p₁ = p₂) (hψ : ψ ≫ p₂ = p₃) :
    letI := smooth_baseChange A g p₁
    letI := smooth_baseChange A g p₃
    (hodgeLinePullbackIso A g p₁ p₃ (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ])).hom =
      (InvertibleSheaf.pullbackComp ψ φ).inv.app (hodgeLine R₁ (A.baseChange p₁) g) ≫
        (InvertibleSheaf.pullback ψ).map (hodgeLinePullbackIso A g p₁ p₂ φ hφ).hom ≫
        (hodgeLinePullbackIso A g p₂ p₃ ψ hψ).hom := by
  have := smooth_baseChange A g p₁
  have := smooth_baseChange A g p₂
  have := smooth_baseChange A g p₃
  dsimp [hodgeLinePullbackIso]
  have H₁₂ : IsPullback (baseChangeLift A p₂ p₃ ψ hψ ≫ baseChangeLift A p₁ p₂ φ hφ)
      (A.baseChange p₃).toOver.hom (A.baseChange p₁).toOver.hom (ψ ≫ φ) :=
    (isPullback_baseChangeLift A p₂ p₃ ψ hψ).paste_horiz (isPullback_baseChangeLift A p₁ p₂ φ hφ)
  have hz₁₂ : (A.baseChange p₃).zeroSection ≫
      (baseChangeLift A p₂ p₃ ψ hψ ≫ baseChangeLift A p₁ p₂ φ hφ) =
      (ψ ≫ φ) ≫ (A.baseChange p₁).zeroSection := by
    rw [← Category.assoc, zeroSection_baseChangeLift, Category.assoc, zeroSection_baseChangeLift,
      ← Category.assoc]
  rw [hodgeLineMapIso_congr g (baseChangeLift_comp A p₁ p₂ p₃ φ ψ hφ hψ).symm _ H₁₂ _ hz₁₂]
  exact hodgeLineMapIso_comp g φ ψ _ _ (isPullback_baseChangeLift A p₁ p₂ φ hφ)
    (isPullback_baseChangeLift A p₂ p₃ ψ hψ) H₁₂ (zeroSection_baseChangeLift A p₁ p₂ φ hφ)
    (zeroSection_baseChangeLift A p₂ p₃ ψ hψ) hz₁₂

def qcohHodgeObj {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R : CommRingCat.{0}} (p : Spec R ⟶ S) :
    Descent.qcohPseudofunctor.obj ⟨Opposite.op (Spec R)⟩ :=
  letI := smooth_baseChange A g p
  (InvertibleSheaf.toQuasicoherent (Spec R)).obj (hodgeLine R (A.baseChange p) g)

lemma qcohHodgePull_obj_eq {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (φ : Spec R₂ ⟶ Spec R₁) :
    letI := smooth_baseChange A g p₁
    (((Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.obj
        (qcohHodgeObj A g p₁) : QuasicoherentSheaf (Spec R₂)).obj) =
      ((InvertibleSheaf.pullback φ).obj (hodgeLine R₁ (A.baseChange p₁) g)).obj :=
  letI := smooth_baseChange A g p₁
  (Descent.qcohPseudofunctor_map_toFunctor_obj_obj φ.op.toLoc (qcohHodgeObj A g p₁)).trans
    (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R₁ (A.baseChange p₁) g)).symm

def qcohHodgePullIso {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂) :
    (Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁) ≅
      qcohHodgeObj A g p₂ :=
  ObjectProperty.isoMk _ (eqToIso (qcohHodgePull_obj_eq A g p₁ φ)) ≪≫
    (InvertibleSheaf.toQuasicoherent (Spec R₂)).mapIso (hodgeLinePullbackIso A g p₁ p₂ φ hφ)

lemma qcohHodgePullIso_id {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R : CommRingCat.{0}} (p : Spec R ⟶ S) :
    (qcohHodgePullIso A g p p (𝟙 _) (Category.id_comp p)).hom =
      (Descent.qcohPseudofunctor.mapId ⟨Opposite.op (Spec R)⟩).hom.toNatTrans.app
        (qcohHodgeObj A g p) := by
  have := smooth_baseChange A g p
  refine ObjectProperty.hom_ext _ ?_
  have hid := congrArg (·.hom) (hodgeLinePullbackIso_id A g p)
  change eqToHom (qcohHodgePull_obj_eq A g p (𝟙 (Spec R))) ≫
      (hodgeLinePullbackIso A g p p (𝟙 (Spec R)) (Category.id_comp p)).hom.hom =
    ((Descent.qcohPseudofunctor.mapId ⟨Opposite.op (Spec R)⟩).hom.toNatTrans.app
      (qcohHodgeObj A g p)).hom
  rw [hid, InvertibleSheaf.pullbackId_hom_app_hom]
  erw [Descent.qcohPseudofunctor_mapId_hom_toNatTrans_app_hom]
  rfl

lemma qcohPullIso_comp_modules {X₁ X₂ X₃ : Scheme.{0}}
    (φ : X₂ ⟶ X₁) (ψ : X₃ ⟶ X₂) (L₁ : InvertibleSheaf X₁) (L₂ : InvertibleSheaf X₂)
    (L₃ : InvertibleSheaf X₃)
    (e₁ : (InvertibleSheaf.pullback φ).obj L₁ ≅ L₂)
    (e₂ : (InvertibleSheaf.pullback ψ).obj L₂ ≅ L₃)
    (e₁₂ : (InvertibleSheaf.pullback (ψ ≫ φ)).obj L₁ ≅ L₃)
    (hc : e₁₂.hom = (InvertibleSheaf.pullbackComp ψ φ).inv.app L₁ ≫
      (InvertibleSheaf.pullback ψ).map e₁.hom ≫ e₂.hom)
    (h₁₂ : ((Descent.qcohPseudofunctor.map (ψ ≫ φ).op.toLoc).toFunctor.obj
        ((InvertibleSheaf.toQuasicoherent X₁).obj L₁)).obj =
      ((InvertibleSheaf.pullback (ψ ≫ φ)).obj L₁).obj)
    (h₁ : ((Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.obj
        ((InvertibleSheaf.toQuasicoherent X₁).obj L₁)).obj =
      ((InvertibleSheaf.pullback φ).obj L₁).obj)
    (h₂ : ((Descent.qcohPseudofunctor.map ψ.op.toLoc).toFunctor.obj
        ((InvertibleSheaf.toQuasicoherent X₂).obj L₂)).obj =
      ((InvertibleSheaf.pullback ψ).obj L₂).obj) :
    eqToHom h₁₂ ≫ e₁₂.hom.hom =
      ((Descent.qcohPseudofunctor.mapComp' φ.op.toLoc ψ.op.toLoc (ψ ≫ φ).op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app
          ((InvertibleSheaf.toQuasicoherent X₁).obj L₁)).hom ≫
        (Scheme.Modules.pullback ψ).map (eqToHom h₁ ≫ e₁.hom.hom) ≫
        eqToHom h₂ ≫ e₂.hom.hom := by
  have hc' := congrArg (·.hom) hc
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, Category.assoc] at hc'
  have hmc : ((Descent.qcohPseudofunctor.mapComp' φ.op.toLoc ψ.op.toLoc (ψ ≫ φ).op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app
        ((InvertibleSheaf.toQuasicoherent X₁).obj L₁)).hom =
      (Scheme.Modules.pullbackComp ψ φ).inv.app L₁.obj := by
    have h := @Descent.qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom X₃ X₂ X₁ φ ψ (ψ ≫ φ) rfl
      ((InvertibleSheaf.toQuasicoherent X₁).obj L₁)
    erw [h]
    simp [Scheme.Modules.pullbackCongr]
    rfl
  rw [hc', hmc]
  erw [CategoryTheory.Functor.map_comp, eqToHom_map]
  simp only [eqToHom_trans_assoc]
  rfl

lemma qcohHodgePullIso_comp {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    {R₁ R₂ R₃ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S) (p₃ : Spec R₃ ⟶ S)
    (φ : Spec R₂ ⟶ Spec R₁) (ψ : Spec R₃ ⟶ Spec R₂)
    (hφ : φ ≫ p₁ = p₂) (hψ : ψ ≫ p₂ = p₃) :
    (qcohHodgePullIso A g p₁ p₃ (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ])).hom =
      (Descent.qcohPseudofunctor.mapComp' φ.op.toLoc ψ.op.toLoc (ψ ≫ φ).op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app
          (qcohHodgeObj A g p₁) ≫
      (Descent.qcohPseudofunctor.map ψ.op.toLoc).toFunctor.map
        (qcohHodgePullIso A g p₁ p₂ φ hφ).hom ≫
      (qcohHodgePullIso A g p₂ p₃ ψ hψ).hom :=
  letI := smooth_baseChange A g p₁
  letI := smooth_baseChange A g p₂
  letI := smooth_baseChange A g p₃
  ObjectProperty.hom_ext _
    (qcohPullIso_comp_modules φ ψ (hodgeLine R₁ (A.baseChange p₁) g)
      (hodgeLine R₂ (A.baseChange p₂) g) (hodgeLine R₃ (A.baseChange p₃) g)
      (hodgeLinePullbackIso A g p₁ p₂ φ hφ) (hodgeLinePullbackIso A g p₂ p₃ ψ hψ)
      (hodgeLinePullbackIso A g p₁ p₃ (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ]))
      (hodgeLinePullbackIso_comp A g p₁ p₂ p₃ φ ψ hφ hψ)
      (qcohHodgePull_obj_eq A g p₁ (ψ ≫ φ))
      (qcohHodgePull_obj_eq A g p₁ φ) (qcohHodgePull_obj_eq A g p₂ ψ))

lemma qcohHodgePullIso_comp_inv {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    {R₁ R₂ R₃ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S) (p₃ : Spec R₃ ⟶ S)
    (φ : Spec R₂ ⟶ Spec R₁) (ψ : Spec R₃ ⟶ Spec R₂)
    (hφ : φ ≫ p₁ = p₂) (hψ : ψ ≫ p₂ = p₃) :
    (qcohHodgePullIso A g p₂ p₃ ψ hψ).hom ≫
        (qcohHodgePullIso A g p₁ p₃ (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ])).inv =
      (Descent.qcohPseudofunctor.map ψ.op.toLoc).toFunctor.map
          (qcohHodgePullIso A g p₁ p₂ φ hφ).inv ≫
        (Descent.qcohPseudofunctor.mapComp' φ.op.toLoc ψ.op.toLoc (ψ ≫ φ).op.toLoc
          (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app
          (qcohHodgeObj A g p₁) := by
  have hc := congrArg
    (fun k ↦ (Descent.qcohPseudofunctor.map ψ.op.toLoc).toFunctor.map
      (qcohHodgePullIso A g p₁ p₂ φ hφ).inv ≫
      (Descent.qcohPseudofunctor.mapComp' φ.op.toLoc ψ.op.toLoc (ψ ≫ φ).op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app
        (qcohHodgeObj A g p₁) ≫ k ≫
      (qcohHodgePullIso A g p₁ p₃ (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ])).inv)
    (qcohHodgePullIso_comp A g p₁ p₂ p₃ φ ψ hφ hψ)
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id] at hc
  exact hc.symm

def mapCompIso {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : g ≫ f = gf) (M : Descent.qcohPseudofunctor.obj ⟨Opposite.op X⟩) :
    (Descent.qcohPseudofunctor.map gf.op.toLoc).toFunctor.obj M ≅
      (Descent.qcohPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((Descent.qcohPseudofunctor.map f.op.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (Descent.qcohPseudofunctor.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).app M

lemma mapCompIso_hom {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : g ≫ f = gf) (M : Descent.qcohPseudofunctor.obj ⟨Opposite.op X⟩) :
    (mapCompIso f g gf h M).hom =
      (Descent.qcohPseudofunctor.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, h])).hom.toNatTrans.app M := rfl

lemma mapCompIso_inv {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : g ≫ f = gf) (M : Descent.qcohPseudofunctor.obj ⟨Opposite.op X⟩) :
    (mapCompIso f g gf h M).inv =
      (Descent.qcohPseudofunctor.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, h])).inv.toNatTrans.app M := rfl

lemma mapComp'_pull_inv {X₀ X₁ X₂ X₃ : Scheme.{0}}
    (a : X₁ ⟶ X₀) (b : X₂ ⟶ X₁) (c : X₃ ⟶ X₂) (ab : X₂ ⟶ X₀) (bc : X₃ ⟶ X₁) (abc : X₃ ⟶ X₀)
    (hab : b ≫ a = ab) (hbc : c ≫ b = bc) (habc : c ≫ ab = abc)
    (M : Descent.qcohPseudofunctor.obj ⟨Opposite.op X₀⟩) :
    (Descent.qcohPseudofunctor.mapComp' b.op.toLoc c.op.toLoc bc.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hbc])).hom.toNatTrans.app
        ((Descent.qcohPseudofunctor.map a.op.toLoc).toFunctor.obj M) ≫
      (Descent.qcohPseudofunctor.map c.op.toLoc).toFunctor.map
        ((Descent.qcohPseudofunctor.mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
          (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hab])).inv.toNatTrans.app M) =
      (Descent.qcohPseudofunctor.mapComp' a.op.toLoc bc.op.toLoc abc.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, ← hbc, ← habc, hab])).inv.toNatTrans.app
          M ≫
      (Descent.qcohPseudofunctor.mapComp' ab.op.toLoc c.op.toLoc abc.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, habc])).hom.toNatTrans.app M := by
  let F := Descent.qcohPseudofunctor.{0}
  have h := F.mapComp'₀₂₃_hom_app a.op.toLoc b.op.toLoc c.op.toLoc ab.op.toLoc bc.op.toLoc
    abc.op.toLoc (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hab])
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hbc])
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, habc]) M
  have h2 := congrArg ((F.mapComp' a.op.toLoc bc.op.toLoc abc.op.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, ← hbc, ← habc, hab])).inv.toNatTrans.app M ≫ ·)
    h.symm
  simpa only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc] using h2

lemma mapComp'_pull_hom {X₀ X₁ X₂ X₃ : Scheme.{0}}
    (a : X₁ ⟶ X₀) (b : X₂ ⟶ X₁) (c : X₃ ⟶ X₂) (ab : X₂ ⟶ X₀) (bc : X₃ ⟶ X₁) (abc : X₃ ⟶ X₀)
    (hab : b ≫ a = ab) (hbc : c ≫ b = bc) (habc : c ≫ ab = abc)
    (M : Descent.qcohPseudofunctor.obj ⟨Opposite.op X₀⟩) :
    (Descent.qcohPseudofunctor.map c.op.toLoc).toFunctor.map
        ((Descent.qcohPseudofunctor.mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
          (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hab])).hom.toNatTrans.app M) ≫
      (Descent.qcohPseudofunctor.mapComp' b.op.toLoc c.op.toLoc bc.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hbc])).inv.toNatTrans.app
        ((Descent.qcohPseudofunctor.map a.op.toLoc).toFunctor.obj M) =
      (Descent.qcohPseudofunctor.mapComp' ab.op.toLoc c.op.toLoc abc.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, habc])).inv.toNatTrans.app M ≫
      (Descent.qcohPseudofunctor.mapComp' a.op.toLoc bc.op.toLoc abc.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, ← hbc, ← habc, hab])).hom.toNatTrans.app
          M :=
  congrArg Iso.inv <| Iso.ext (X := (Descent.qcohPseudofunctor.map bc.op.toLoc).toFunctor.obj
      ((Descent.qcohPseudofunctor.map a.op.toLoc).toFunctor.obj M))
    (Y := (Descent.qcohPseudofunctor.map c.op.toLoc).toFunctor.obj
      ((Descent.qcohPseudofunctor.map ab.op.toLoc).toFunctor.obj M))
    (α := mapCompIso b c bc hbc ((Descent.qcohPseudofunctor.map a.op.toLoc).toFunctor.obj M) ≪≫
      ((Descent.qcohPseudofunctor.map c.op.toLoc).toFunctor.mapIso
        (mapCompIso a b ab hab M)).symm)
    (β := (mapCompIso a bc abc (by rw [← hbc, ← habc, Category.assoc, hab]) M).symm ≪≫
      mapCompIso ab c abc habc M)
    (mapComp'_pull_inv a b c ab bc abc hab hbc habc M)

def affCoverX (Y : Scheme.{0}) (j : Y.affineCover.I₀) : CommRingCat.{0} :=
  (Y.exists_spec_affineCover_X j).choose

def affCoverF (Y : Scheme.{0}) (j : Y.affineCover.I₀) : Spec (affCoverX Y j) ⟶ Y :=
  (eqToIso (Y.exists_spec_affineCover_X j).choose_spec).inv ≫ Y.affineCover.f j

lemma affCoverF_mem_fpqc (Y : Scheme.{0}) :
    Sieve.ofArrows (fun j ↦ Spec (affCoverX Y j)) (affCoverF Y) ∈ Scheme.fpqcTopology Y := by
  refine (Scheme.fpqcTopology).superset_covering ?_
    (Scheme.zariskiTopology_le_fpqcTopology Y Y.affineCover.mem_grothendieckTopology)
  intro Z g hg
  obtain ⟨W, a, b, hb, rfl⟩ := hg
  cases hb with
  | mk j =>
    exact ⟨Spec (affCoverX Y j), a ≫ (eqToIso (Y.exists_spec_affineCover_X j).choose_spec).hom,
      affCoverF Y j, Presieve.ofArrows.mk j,
      by erw [affCoverF, Category.assoc, Iso.hom_inv_id_assoc]⟩

lemma affCoverF_pullHom_ext {S₁ S₂ Y : Scheme.{0}}
    {M₁ : Descent.qcohPseudofunctor.obj ⟨Opposite.op S₁⟩}
    {M₂ : Descent.qcohPseudofunctor.obj ⟨Opposite.op S₂⟩}
    {f₁ : Y ⟶ S₁} {f₂ : Y ⟶ S₂}
    {φ ψ : (Descent.qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (Descent.qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂}
    (h : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ u (u ≫ f₁) (u ≫ f₂) rfl rfl =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom ψ u (u ≫ f₁) (u ≫ f₂) rfl rfl) :
    φ = ψ := by
  refine Pseudofunctor.IsPrestack.pullHom_ext (affCoverF_mem_fpqc Y) fun Z g hg ↦ ?_
  obtain ⟨W, a, b, hb, rfl⟩ := hg
  cases hb with
  | mk j =>
    rw [← Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom φ (affCoverF Y j)
        (affCoverF Y j ≫ f₁) (affCoverF Y j ≫ f₂) a ((a ≫ affCoverF Y j) ≫ f₁)
        ((a ≫ affCoverF Y j) ≫ f₂) rfl rfl (by simp) (by simp),
      ← Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom ψ (affCoverF Y j)
        (affCoverF Y j ≫ f₁) (affCoverF Y j ≫ f₂) a ((a ≫ affCoverF Y j) ≫ f₁)
        ((a ≫ affCoverF Y j) ≫ f₂) rfl rfl (by simp) (by simp),
      h (affCoverF Y j)]

end Lib.HilbertModularForms.Geometry.Engine
