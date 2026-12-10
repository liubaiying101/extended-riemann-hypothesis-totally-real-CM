module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCTools
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Coherent Pullback of `globalHodgeLinePow` & Chart Differentials (`GlobalHodgePullback`)

1. `monoidalTensorPowIso`, `monoidalTensorPowIso_natural`, `monoidalTensorPowIso_comp`,
   `monoidalTensorPowIso_natIso`: canonical functorial tensor-power comparisons.
2. `globalHodgeLinePullbackIso`, `globalHodgeLinePowPullbackIso`, `globalHodgeLinePowPullbackIso_comp`:
   coherent pullback isomorphisms extracted from `exists_globalHodgeLine_with_data`.
3. `globalHodgeLinePullbackModIso`, `hodgeLinePullbackModIso`, `transport_open_hodge_section`:
   transport of local sections of `hodgeLine` over an affine open `V ⊆ S` to `globalHodgeLine`,
   compatibly with pullback along `Spec (.of ℂ) ⟶ S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section MonoidalTensorPow

/-- Canonical tensor-power comparison `F(L^{⊗ k}) ≅ F(L)^{⊗ k}` for a monoidal functor `F`. -/
def monoidalTensorPowIso {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (L : C) :
    ∀ k : ℕ, F.obj (TauCeti.tensorPow L k) ≅ TauCeti.tensorPow (F.obj L) k
  | 0 => (Functor.Monoidal.εIso F).symm
  | k + 1 =>
      (Functor.Monoidal.μIso F L (TauCeti.tensorPow L k)).symm ≪≫
        (Iso.refl (F.obj L) ⊗ᵢ monoidalTensorPowIso F L k)

lemma monoidalTensorPowIso_natural {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {L K : C} (φ : L ≅ K) (k : ℕ) :
    F.map (TauCeti.tensorPowMapIso φ k).hom ≫ (monoidalTensorPowIso F K k).hom =
      (monoidalTensorPowIso F L k).hom ≫ (TauCeti.tensorPowMapIso (F.mapIso φ) k).hom := by
  induction k with
  | zero =>
    simp only [monoidalTensorPowIso, Iso.symm_hom, TauCeti.tensorPowMapIso_hom,
      TauCeti.tensorPowMap_zero, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  | succ k ih =>
    have ih' : F.map (TauCeti.tensorPowMap φ.hom k) ≫ (monoidalTensorPowIso F K k).hom =
        (monoidalTensorPowIso F L k).hom ≫ TauCeti.tensorPowMap (F.map φ.hom) k := by
      simpa only [TauCeti.tensorPowMapIso_hom, Functor.mapIso_hom] using ih
    simp only [monoidalTensorPowIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ, Functor.mapIso_hom,
      tensorIso_hom, Iso.refl_hom]
    have h1 : F.map (φ.hom ⊗ₘ TauCeti.tensorPowMap φ.hom k) ≫
        Functor.OplaxMonoidal.δ F K (TauCeti.tensorPow K k) =
        Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L k) ≫
          (F.map φ.hom ⊗ₘ F.map (TauCeti.tensorPowMap φ.hom k)) :=
      (Functor.OplaxMonoidal.δ_natural F φ.hom (TauCeti.tensorPowMap φ.hom k)).symm
    rw [reassoc_of% h1, tensorHom_comp_tensorHom, Category.comp_id, ih']
    nth_rw 1 [← Category.id_comp (F.map φ.hom)]
    rw [← tensorHom_comp_tensorHom, Category.assoc]

lemma monoidalTensorPowIso_comp {C D E : Type*} [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal] (L : C) (k : ℕ) :
    (monoidalTensorPowIso (F ⋙ G) L k).hom =
      G.map (monoidalTensorPowIso F L k).hom ≫ (monoidalTensorPowIso G (F.obj L) k).hom := by
  induction k with
  | zero =>
    simp only [monoidalTensorPowIso, Iso.symm_hom, Functor.Monoidal.εIso_inv,
      Functor.OplaxMonoidal.comp_η]
  | succ k ih =>
    simp only [monoidalTensorPowIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      Functor.OplaxMonoidal.comp_δ, Functor.map_comp, Category.assoc, tensorIso_hom, Iso.refl_hom]
    congr 1
    have hnat : G.map (𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L k).hom) ≫
        Functor.OplaxMonoidal.δ G (F.obj L) (TauCeti.tensorPow (F.obj L) k) =
        Functor.OplaxMonoidal.δ G (F.obj L) (F.obj (TauCeti.tensorPow L k)) ≫
          (𝟙 (G.obj (F.obj L)) ⊗ₘ G.map (monoidalTensorPowIso F L k).hom) := by
      have h := (Functor.OplaxMonoidal.δ_natural G (𝟙 (F.obj L))
        (monoidalTensorPowIso F L k).hom).symm
      rwa [CategoryTheory.Functor.map_id] at h
    rw [reassoc_of% hnat, ih]
    change Functor.OplaxMonoidal.δ G (F.obj L) (F.obj (TauCeti.tensorPow L k)) ≫
        (𝟙 (G.obj (F.obj L)) ⊗ₘ (G.map (monoidalTensorPowIso F L k).hom ≫
          (monoidalTensorPowIso G (F.obj L) k).hom)) = _
    nth_rw 1 [← Category.id_comp (𝟙 (G.obj (F.obj L)))]
    rw [← tensorHom_comp_tensorHom]

lemma monoidalTensorPowIso_natIso {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (α : F ≅ G) [NatTrans.IsMonoidal α.hom] (L : C) (k : ℕ) :
    α.hom.app (TauCeti.tensorPow L k) ≫ (monoidalTensorPowIso G L k).hom =
      (monoidalTensorPowIso F L k).hom ≫ (TauCeti.tensorPowMapIso (α.app L) k).hom := by
  induction k with
  | zero =>
    simp only [monoidalTensorPowIso, Iso.symm_hom, Functor.Monoidal.εIso_inv,
      TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero]
    rw [← cancel_mono (Functor.LaxMonoidal.ε G), Category.assoc, Functor.Monoidal.η_ε,
      Category.comp_id, ← NatTrans.IsMonoidal.unit (τ := α.hom)]
    simp only [Category.comp_id]
    rw [← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp]
  | succ k ih =>
    have ih' : α.hom.app (TauCeti.tensorPow L k) ≫ (monoidalTensorPowIso G L k).hom =
        (monoidalTensorPowIso F L k).hom ≫ TauCeti.tensorPowMap (α.app L).hom k := by
      simpa only [TauCeti.tensorPowMapIso_hom] using ih
    simp only [monoidalTensorPowIso, Iso.trans_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_inv, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
      tensorIso_hom, Iso.refl_hom]
    have hδ : α.hom.app (L ⊗ TauCeti.tensorPow L k) ≫
        Functor.OplaxMonoidal.δ G L (TauCeti.tensorPow L k) =
        Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L k) ≫
          (α.hom.app L ⊗ₘ α.hom.app (TauCeti.tensorPow L k)) := by
      rw [← cancel_mono (Functor.LaxMonoidal.μ G L (TauCeti.tensorPow L k)), Category.assoc,
        Functor.Monoidal.δ_μ, Category.comp_id,
        ← cancel_epi (Functor.LaxMonoidal.μ F L (TauCeti.tensorPow L k)),
        ← Category.assoc, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp,
        NatTrans.IsMonoidal.tensor (τ := α.hom)]
    rw [reassoc_of% hδ, tensorHom_comp_tensorHom, Category.comp_id, ih']
    change Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L k) ≫
      ((α.app L).hom ⊗ₘ (monoidalTensorPowIso F L k).hom ≫
        TauCeti.tensorPowMap (α.app L).hom k) = _
    nth_rw 1 [← Category.id_comp ((α.app L).hom)]
    rw [← tensorHom_comp_tensorHom, Category.assoc]

end MonoidalTensorPow

section GlobalHodgePullback

/-- Coherent pullback isomorphism for `globalHodgeLine S A g` along `p : Spec (.of R) ⟶ S`
extracted from `exists_globalHodgeLine_with_data`. -/
def globalHodgeLinePullbackIso (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S) :
    haveI := smooth_baseChange A g p
    (InvertibleSheaf.pullback p).obj (globalHodgeLine S A g) ≅ hodgeLine R (A.baseChange p) g :=
  letI := smooth_baseChange A g p
  let E : Descent.qcohPseudofunctor.obj ⟨Opposite.op S⟩ :=
    (InvertibleSheaf.toQuasicoherent S).obj (globalHodgeLine S A g)
  let e := (exists_globalHodgeLine_with_data S A g).choose_spec.choose p
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj p (globalHodgeLine S A g)) ≪≫
      eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj p.op.toLoc E).symm ≪≫
      (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).ι.mapIso e)

lemma globalHodgeLinePullbackIso_comp (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S) (φ : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    have := smooth_baseChange A g p₁
    have := smooth_baseChange A g (φ ≫ p₁)
    (globalHodgeLinePullbackIso S A g R₂ (φ ≫ p₁)).hom =
      (InvertibleSheaf.pullbackComp φ p₁).inv.app (globalHodgeLine S A g) ≫
        (InvertibleSheaf.pullback φ).map (globalHodgeLinePullbackIso S A g R₁ p₁).hom ≫
        (hodgeLinePullbackIso A g p₁ (φ ≫ p₁) φ rfl).hom := by
  have := smooth_baseChange A g p₁
  have := smooth_baseChange A g (φ ≫ p₁)
  let E : Descent.qcohPseudofunctor.obj ⟨Opposite.op S⟩ :=
    (InvertibleSheaf.toQuasicoherent S).obj (globalHodgeLine S A g)
  let e₂ := (exists_globalHodgeLine_with_data S A g).choose_spec.choose (φ ≫ p₁)
  have hcomm := (exists_globalHodgeLine_with_data S A g).choose_spec.choose_spec
    p₁ (φ ≫ p₁) φ rfl
  let mc := Descent.qcohPseudofunctor.mapComp' p₁.op.toLoc φ.op.toLoc (φ ≫ p₁).op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
  have hmc_hom : (mc.hom.toNatTrans.app E).hom =
      (Scheme.Modules.pullbackComp φ p₁).inv.app (globalHodgeLine S A g).obj := by
    have h := @Descent.qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom (Spec (.of R₂))
      (Spec (.of R₁)) S p₁ φ (φ ≫ p₁) rfl E
    erw [h]
    rfl
  have hcomm0 :
      (mc.hom.toNatTrans.app E) ≫
        ((Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.map
          ((exists_globalHodgeLine_with_data S A g).choose_spec.choose p₁).hom ≫
          (qcohHodgePullIso A g p₁ (φ ≫ p₁) φ rfl).hom) = e₂.hom := by
    erw [hcomm]
    change (mc.hom.toNatTrans.app E) ≫ (mc.inv.toNatTrans.app E) ≫ e₂.hom = e₂.hom
    erw [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
  have hcomm' := congrArg (·.hom) hcomm0
  apply ObjectProperty.hom_ext
  have h_eq : (globalHodgeLinePullbackIso S A g R₂ (φ ≫ p₁)).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (φ ≫ p₁) (globalHodgeLine S A g)) ≫
        eqToHom (Descent.qcohPseudofunctor_map_toFunctor_obj_obj (φ ≫ p₁).op.toLoc E).symm ≫
        e₂.hom.hom := rfl
  have hsplit : (mc.hom.toNatTrans.app E ≫
      ((Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.map
          ((exists_globalHodgeLine_with_data S A g).choose_spec.choose p₁).hom ≫
        (qcohHodgePullIso A g p₁ (φ ≫ p₁) φ rfl).hom)).hom =
      (mc.hom.toNatTrans.app E).hom ≫
      ((Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.map
          ((exists_globalHodgeLine_with_data S A g).choose_spec.choose p₁).hom).hom ≫
      (qcohHodgePullIso A g p₁ (φ ≫ p₁) φ rfl).hom.hom := rfl
  have hq_hom : (qcohHodgePullIso A g p₁ (φ ≫ p₁) φ rfl).hom.hom =
      eqToHom (qcohHodgePull_obj_eq A g p₁ φ) ≫
        (hodgeLinePullbackIso A g p₁ (φ ≫ p₁) φ rfl).hom.hom := rfl
  have he1 : (globalHodgeLinePullbackIso S A g R₁ p₁).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj p₁ (globalHodgeLine S A g)) ≫
        eqToHom (Descent.qcohPseudofunctor_map_toFunctor_obj_obj p₁.op.toLoc E).symm ≫
        ((exists_globalHodgeLine_with_data S A g).choose_spec.choose p₁).hom.hom := rfl
  rw [h_eq, ← hcomm', hsplit, hq_hom]
  erw [hmc_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, he1, Category.assoc, eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Coherent pullback isomorphism for `globalHodgeLinePow S A g k` along `p : Spec (.of R) ⟶ S`. -/
def globalHodgeLinePowPullbackIso (S : Scheme.{0}) (A : AbelianScheme S) (g k : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S) :
    haveI := smooth_baseChange A g p
    (InvertibleSheaf.pullback p).obj (globalHodgeLinePow S A g k) ≅
      hodgeLinePow R (A.baseChange p) g k :=
  haveI := smooth_baseChange A g p
  monoidalTensorPowIso (InvertibleSheaf.pullback p) (globalHodgeLine S A g) k ≪≫
    TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso S A g R p) k

lemma globalHodgeLinePowPullbackIso_comp (S : Scheme.{0}) (A : AbelianScheme S) (g k : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S) (φ : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    have := smooth_baseChange A g p₁
    have := smooth_baseChange A g (φ ≫ p₁)
    (globalHodgeLinePowPullbackIso S A g k R₂ (φ ≫ p₁)).hom =
      (InvertibleSheaf.pullbackComp φ p₁).inv.app (globalHodgeLinePow S A g k) ≫
        (InvertibleSheaf.pullback φ).map
          (globalHodgeLinePowPullbackIso S A g k R₁ p₁).hom ≫
        (monoidalTensorPowIso (InvertibleSheaf.pullback φ) _ k).hom ≫
        (TauCeti.tensorPowMapIso (hodgeLinePullbackIso A g p₁ (φ ≫ p₁) φ rfl) k).hom := by
  have := smooth_baseChange A g p₁
  have := smooth_baseChange A g (φ ≫ p₁)
  unfold globalHodgeLinePowPullbackIso globalHodgeLinePow
  have hcomp_nat := monoidalTensorPowIso_natIso (InvertibleSheaf.pullbackComp φ p₁)
    (globalHodgeLine S A g) k
  have hinv : (InvertibleSheaf.pullbackComp φ p₁).inv.app
        (TauCeti.tensorPow (globalHodgeLine S A g) k) ≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback p₁ ⋙ InvertibleSheaf.pullback φ)
        (globalHodgeLine S A g) k).hom =
      (monoidalTensorPowIso (InvertibleSheaf.pullback (φ ≫ p₁)) (globalHodgeLine S A g) k).hom ≫
        (TauCeti.tensorPowMapIso
          (((InvertibleSheaf.pullbackComp φ p₁).app (globalHodgeLine S A g)).symm) k).hom := by
    rw [← cancel_epi ((InvertibleSheaf.pullbackComp φ p₁).hom.app
        (TauCeti.tensorPow (globalHodgeLine S A g) k)),
      Iso.hom_inv_id_app_assoc, reassoc_of% hcomp_nat]
    simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp, Iso.symm_hom,
      Iso.app_hom, Iso.app_inv, Iso.hom_inv_id_app]
    erw [TauCeti.tensorPowMap_id, Category.comp_id]
  have hmon : (monoidalTensorPowIso (InvertibleSheaf.pullback p₁ ⋙ InvertibleSheaf.pullback φ)
        (globalHodgeLine S A g) k).hom =
      (InvertibleSheaf.pullback φ).map
          (monoidalTensorPowIso (InvertibleSheaf.pullback p₁) (globalHodgeLine S A g) k).hom ≫
        (monoidalTensorPowIso (InvertibleSheaf.pullback φ) _ k).hom :=
    monoidalTensorPowIso_comp (InvertibleSheaf.pullback p₁) (InvertibleSheaf.pullback φ)
      (globalHodgeLine S A g) k
  dsimp only [Iso.trans_hom]
  rw [Functor.map_comp, Category.assoc,
    reassoc_of% (monoidalTensorPowIso_natural (InvertibleSheaf.pullback φ)
      (globalHodgeLinePullbackIso S A g R₁ p₁) k),
    ← Category.assoc ((InvertibleSheaf.pullback φ).map _), ← hmon, reassoc_of% hinv]
  congr 1
  simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv]
  congr 1
  exact globalHodgeLinePullbackIso_comp S A g p₁ φ

/-- Underlying module isomorphism `(Scheme.Modules.pullback p).obj (globalHodgeLine S A g).obj ≅
(hodgeLine R (A.baseChange p) g).obj`. -/
def globalHodgeLinePullbackModIso (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S) :
    haveI := smooth_baseChange A g p
    (Scheme.Modules.pullback p).obj (globalHodgeLine S A g).obj ≅
      (hodgeLine R (A.baseChange p) g).obj :=
  haveI := smooth_baseChange A g p
  eqToIso (InvertibleSheaf.pullback_obj_obj p (globalHodgeLine S A g)).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso (globalHodgeLinePullbackIso S A g R p)

/-- Underlying module isomorphism `(Scheme.Modules.pullback φ).obj (hodgeLine R₁ _ g).obj ≅
(hodgeLine R₂ _ g).obj`. -/
def hodgeLinePullbackModIso {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S) (p₂ : Spec (.of R₂) ⟶ S)
    (φ : Spec (.of R₂) ⟶ Spec (.of R₁)) (hφ : φ ≫ p₁ = p₂) :
    haveI := smooth_baseChange A g p₁
    haveI := smooth_baseChange A g p₂
    (Scheme.Modules.pullback φ).obj (hodgeLine R₁ (A.baseChange p₁) g).obj ≅
      (hodgeLine R₂ (A.baseChange p₂) g).obj :=
  haveI := smooth_baseChange A g p₁
  haveI := smooth_baseChange A g p₂
  eqToIso (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R₁ (A.baseChange p₁) g)).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso (hodgeLinePullbackIso A g p₁ p₂ φ hφ)

lemma globalHodgeLinePullbackModIso_comp (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S) (φ : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    have := smooth_baseChange A g p₁
    have := smooth_baseChange A g (φ ≫ p₁)
    (globalHodgeLinePullbackModIso S A g R₂ (φ ≫ p₁)).hom =
      (Scheme.Modules.pullbackComp φ p₁).inv.app (globalHodgeLine S A g).obj ≫
        (Scheme.Modules.pullback φ).map (globalHodgeLinePullbackModIso S A g R₁ p₁).hom ≫
        (hodgeLinePullbackModIso A g p₁ (φ ≫ p₁) φ rfl).hom := by
  have := smooth_baseChange A g p₁
  have := smooth_baseChange A g (φ ≫ p₁)
  have hc := congrArg (·.hom) (globalHodgeLinePullbackIso_comp S A g p₁ φ)
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, Category.assoc] at hc
  dsimp only [globalHodgeLinePullbackModIso, hodgeLinePullbackModIso, Iso.trans_hom,
    eqToIso.hom, Functor.mapIso_hom, ObjectProperty.ι_map]
  erw [hc]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Transport a local section of `hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g` on an open
`W ⊆ Spec (.of Γ(S, V))` to `globalHodgeLine S A g` on `hV.fromSpec ''ᵁ W`, compatibly with
pullback along any `f = φ ≫ hV.fromSpec` landing in `W`. -/
theorem transport_open_hodge_section {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (V : S.Opens) (hV : IsAffineOpen V)
    (W : (Spec (.of Γ(S, V))).Opens)
    (s : haveI := smooth_baseChange A g hV.fromSpec
      Γ((hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj, W)) :
    ∃ s_S : Γ((globalHodgeLine S A g).obj, hV.fromSpec ''ᵁ W),
      ∀ (f : Spec (.of ℂ) ⟶ S) (φ : Spec (.of ℂ) ⟶ Spec (.of Γ(S, V)))
        (hφ : φ ≫ hV.fromSpec = f) (hW : New.LandsIn φ W),
        have := smooth_baseChange A g hV.fromSpec
        have := smooth_baseChange A g f
        (globalHodgeLinePullbackModIso S A g ℂ f).hom.app ⊤
          (f.pullbackSectionsLE (globalHodgeLine S A g).obj (hV.fromSpec ''ᵁ W) ⊤
            ((landsIn_iff_preimage_eq_top f (hV.fromSpec ''ᵁ W)).mp (by
              rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW (Set.mem_univ x), rfl⟩)).ge s_S) =
        (hodgeLinePullbackModIso A g hV.fromSpec f φ hφ).hom.app ⊤
          (φ.pullbackSectionsLE (hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj W ⊤
            ((landsIn_iff_preimage_eq_top φ W).mp hW).ge s) := by
  have := smooth_baseChange A g hV.fromSpec
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let M := (globalHodgeLine S A g).obj
  let e_V := globalHodgeLinePullbackModIso S A g Γ(S, V) hV.fromSpec
  let s_M : Γ(M.restrict hV.fromSpec, W) :=
    ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app M).app W (e_V.inv.app W s)
  let s_S : Γ(M, hV.fromSpec ''ᵁ W) := (M.restrictAppIso hV.fromSpec W).hom s_M
  refine ⟨s_S, fun f φ hφ hW ↦ ?_⟩
  subst hφ
  have := smooth_baseChange A g (φ ≫ hV.fromSpec)
  have h1 : hV.fromSpec.pullbackSectionsLE M (hV.fromSpec ''ᵁ W) W
      (hV.fromSpec.preimage_image_eq W).ge s_S = e_V.inv.app W s := by
    have hr := M.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv hV.fromSpec W s_S
    rw [← hr]
    have hinv : (M.restrictAppIso hV.fromSpec W).inv s_S = s_M := by
      dsimp only [s_S]
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
    rw [hinv]
    exact congrArg (fun a : (Scheme.Modules.pullback hV.fromSpec).obj M ⟶
        (Scheme.Modules.pullback hV.fromSpec).obj M ↦ a.app W (e_V.inv.app W s))
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app M).inv_hom_id
  rw [globalHodgeLinePullbackModIso_comp S A g hV.fromSpec φ]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_comp hV.fromSpec M (hV.fromSpec ''ᵁ W) φ W
    (hV.fromSpec.preimage_image_eq W).ge ((landsIn_iff_preimage_eq_top φ W).mp hW).ge s_S,
    h1, Scheme.Hom.pullbackSectionsLE_naturality]
  congr 1
  dsimp only [e_V]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

end GlobalHodgePullback

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
