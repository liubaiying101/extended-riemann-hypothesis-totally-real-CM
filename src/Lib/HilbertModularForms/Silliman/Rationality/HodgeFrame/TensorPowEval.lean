module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import Mathlib.Tactic.Lemma

/-!
# Tensor Powers of Line Bundle Sections, Pullback, & Complex Evaluation (`TensorPowEval`)

1. `sectionTensorPow L k σ`: `σ^{⊗ k} : Γ((TauCeti.tensorPow L k).obj, U)` for `L : InvertibleSheaf X`.
2. `exists_smul_sectionTensorPow`: over any open `W ≤ L.obj.nonvanishingLocus σ`, every section
   of `(TauCeti.tensorPow L k).obj` on `W` is `a • sectionTensorPow L k (σ|_W)`.
3. `tensorPowMapIso_hom_app_sectionTensorPow`: naturality along isomorphisms of invertible sheaves.
4. `monoidalTensorPowIso_pullback_sectionTensorPow`: compatibility with `InvertibleSheaf.pullback`.
5. `hodgeLinePowComplexEval_sectionTensorPow`: `hodgeLinePowComplexEval ... k (σ^{⊗ k}) =
   (hodgeLinePowComplexEval ... 1 ((ρ_ _).inv.hom.app ⊤ σ)) ^ k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section SectionTensorPow

/-- The `k`-th tensor power `σ^{⊗ k}` of a local section `σ` of an invertible sheaf `L`. -/
def sectionTensorPow {X : Scheme.{0}} (L : InvertibleSheaf X) :
    ∀ k : ℕ, {U : X.Opens} → Γ(L.obj, U) → Γ((TauCeti.tensorPow L k).obj, U)
  | 0, _, _ => (1 : Γ(X, _))
  | k + 1, _, σ => Scheme.Modules.tmulRight L.obj (sectionTensorPow L k σ) σ

@[simp]
lemma sectionTensorPow_zero {X : Scheme.{0}} (L : InvertibleSheaf X) {U : X.Opens}
    (σ : Γ(L.obj, U)) :
    sectionTensorPow L 0 σ = (1 : Γ(X, U)) := rfl

@[simp]
lemma sectionTensorPow_succ {X : Scheme.{0}} (L : InvertibleSheaf X) (k : ℕ) {U : X.Opens}
    (σ : Γ(L.obj, U)) :
    sectionTensorPow L (k + 1) σ = Scheme.Modules.tmulRight L.obj (sectionTensorPow L k σ) σ := rfl

lemma sectionTensorPow_eq_tensorPowSection {X : Scheme.{0}} (L : InvertibleSheaf X) (k : ℕ)
    {U : X.Opens} (σ : Γ(L.obj, U)) :
    sectionTensorPow L k σ =
      (eqToIso (InvertibleSheaf.tensorPow_obj L k)).inv.app U
        (Scheme.Modules.tensorPowSection σ k) := by
  induction k with
  | zero =>
    rw [sectionTensorPow_zero, Scheme.Modules.tensorPowSection_zero]
    erw [Scheme.Modules.Hom.id_app]
    rfl
  | succ k ih =>
    have hinv : (eqToIso (InvertibleSheaf.tensorPow_obj L (k + 1))).inv =
        L.obj ◁ (eqToIso (InvertibleSheaf.tensorPow_obj L k)).inv := by
      have hk : ∀ {M N : X.Modules} (h : M = N),
          eqToHom (congrArg (L.obj ⊗ ·) h) = L.obj ◁ eqToHom h := by
        intro M N h; subst h; simp
      exact hk (InvertibleSheaf.tensorPow_obj L k).symm
    rw [sectionTensorPow_succ, Scheme.Modules.tensorPowSection_succ, hinv,
      Scheme.Modules.whiskerLeft_app_tmulRight, ih]

lemma map_sectionTensorPow {X : Scheme.{0}} (L : InvertibleSheaf X) (k : ℕ) {U W : X.Opens}
    (i : W ⟶ U) (σ : Γ(L.obj, U)) :
    (TauCeti.tensorPow L k).obj.presheaf.map i.op (sectionTensorPow L k σ) =
      sectionTensorPow L k (L.obj.presheaf.map i.op σ) := by
  induction k with
  | zero => exact map_one (X.presheaf.map i.op).hom
  | succ k ih =>
    rw [sectionTensorPow_succ, sectionTensorPow_succ, ← ih]
    exact Scheme.Modules.map_tmulRight L.obj i (sectionTensorPow L k σ) σ

lemma exists_smul_sectionTensorPow {X : Scheme.{0}} (L : InvertibleSheaf X) {V W : X.Opens}
    (σ : Γ(L.obj, V)) (hW : W ≤ L.obj.nonvanishingLocus σ) (k : ℕ)
    (t : Γ((TauCeti.tensorPow L k).obj, W)) :
    ∃ a : Γ(X, W),
      t = a • sectionTensorPow L k
        (L.obj.presheaf.map (homOfLE (hW.trans (L.obj.nonvanishingLocus_le σ))).op σ) := by
  let i : W ⟶ V := homOfLE (hW.trans (L.obj.nonvanishingLocus_le σ))
  let σ_W : Γ(L.obj, W) := L.obj.presheaf.map i.op σ
  have hW_nv : W ≤ L.obj.nonvanishingLocus σ_W := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl hW
  have hbij := Scheme.Modules.bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus
    (𝟙_ X.Modules) σ_W hW_nv k
  let t' : Γ(𝟙_ X.Modules ⊗ TauCeti.tensorPow L.obj k, W) :=
    (λ_ (TauCeti.tensorPow L.obj k)).inv.app W
      ((eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom.app W t)
  obtain ⟨a, ha⟩ := hbij.2 t'
  refine ⟨(a : Γ(X, W)), ?_⟩
  have h_left : (λ_ (TauCeti.tensorPow L.obj k)).hom.app W t' =
      (eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom.app W t := by
    dsimp only [t']
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have ha' := congrArg ((λ_ (TauCeti.tensorPow L.obj k)).hom.app W) ha
  erw [Scheme.Modules.leftUnitor_hom_app_tmulRight, h_left] at ha'
  have ht := congrArg ((eqToIso (InvertibleSheaf.tensorPow_obj L k)).inv.app W) ha'.symm
  have hl : (eqToIso (InvertibleSheaf.tensorPow_obj L k)).inv.app W
      ((eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom.app W t) = t := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [hl] at ht
  erw [((eqToIso (InvertibleSheaf.tensorPow_obj L k)).inv).app_smul,
    ← sectionTensorPow_eq_tensorPowSection] at ht
  exact ht

end SectionTensorPow

section Compatibility

lemma tensorPowMapIso_hom_app_sectionTensorPow {X : Scheme.{0}} {L₁ L₂ : InvertibleSheaf X}
    (φ : L₁ ≅ L₂) (k : ℕ) {U : X.Opens} (σ : Γ(L₁.obj, U)) :
    (TauCeti.tensorPowMapIso φ k).hom.hom.app U (sectionTensorPow L₁ k σ) =
      sectionTensorPow L₂ k (φ.hom.hom.app U σ) := by
  induction k with
  | zero =>
    simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero]
    erw [Scheme.Modules.Hom.id_app]
    rfl
  | succ k ih =>
    simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ]
    change Scheme.Modules.Hom.app (φ.hom.hom ⊗ₘ (TauCeti.tensorPowMap φ.hom k).hom) U
        (Scheme.Modules.tmulRight L₁.obj (sectionTensorPow L₁ k σ) σ) =
      Scheme.Modules.tmulRight L₂.obj (sectionTensorPow L₂ k (φ.hom.hom.app U σ))
        (φ.hom.hom.app U σ)
    rw [tensorHom_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change Scheme.Modules.Hom.app (L₂.obj ◁ (TauCeti.tensorPowMap φ.hom k).hom) U
        (Scheme.Modules.Hom.app (φ.hom.hom ▷ (TauCeti.tensorPow L₁ k).obj) U
          (Scheme.Modules.tmulRight L₁.obj (sectionTensorPow L₁ k σ) σ)) = _
    have hwhiskR : ∀ {M₁ M₂ N : X.Modules} (f : M₁ ⟶ M₂) (y : Γ(N, U)) (x : Γ(M₁, U)),
        (f ▷ N).app U (Scheme.Modules.tmulRight M₁ y x) =
          Scheme.Modules.tmulRight M₂ y (f.app U x) := by
      intro M₁ M₂ N f y x
      have h := congrArg (fun α : _ ↦ α.hom (x ⊗ₜ y))
        (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) f N)
      rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
      exact h.symm
    rw [hwhiskR, Scheme.Modules.whiskerLeft_app_tmulRight]
    exact congrArg (fun t ↦ Scheme.Modules.tmulRight L₂.obj t (φ.hom.hom.app U σ))
      (by simpa only [TauCeti.tensorPowMapIso_hom] using ih)

lemma monoidalTensorPowIso_pullback_sectionTensorPow {X Y : Scheme.{0}} (g : Y ⟶ X)
    (L : InvertibleSheaf X) (k : ℕ) {U : X.Opens} {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (σ : Γ(L.obj, U)) :
    (monoidalTensorPowIso (InvertibleSheaf.pullback g) L k).hom.hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow L k).obj U V hV (sectionTensorPow L k σ)) =
      sectionTensorPow ((InvertibleSheaf.pullback g).obj L) k
        (g.pullbackSectionsLE L.obj U V hV σ) := by
  induction k with
  | zero =>
    have hunit := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε g U (1 : Γ(X, U))
    simp only [Scheme.Modules.sectionsFunctor_ε] at hunit
    let oneU : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    have hn := (Scheme.Modules.pullbackObjUnitIso g).hom.naturality_apply (homOfLE hV)
      (g.pullbackSections (𝟙_ X.Modules) U oneU)
    let oneV : Γ(𝟙_ Y.Modules, V) := (1 : Γ(Y, V))
    have h0 : (Scheme.Modules.pullbackObjUnitIso g).hom.app V
        (((Scheme.Modules.pullback g).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hV).op
          (g.pullbackSections (𝟙_ X.Modules) U oneU)) = oneV := by
      rw [hn]
      change Y.presheaf.map (homOfLE hV).op
        ((Scheme.Modules.pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U)
          (g.pullbackSections (𝟙_ X.Modules) U oneU)) = oneV
      erw [hunit]
      change Y.presheaf.map (homOfLE hV).op ((g.app U).hom 1) = (1 : Γ(Y, V))
      rw [map_one, map_one]
    have hη : (monoidalTensorPowIso (InvertibleSheaf.pullback g) L 0).hom.hom =
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
      simp only [monoidalTensorPowIso, Iso.symm_hom, Functor.Monoidal.εIso_inv,
        InvertibleSheaf.pullback_η_hom]
      change eqToHom (rfl : (Scheme.Modules.pullback g).obj (𝟙_ X.Modules) = _) ≫ _ = _
      rw [eqToHom_refl]; exact Category.id_comp _
    have hlhs : ((monoidalTensorPowIso (InvertibleSheaf.pullback g) L 0).hom.hom.app V)
        (g.pullbackSectionsLE (TauCeti.tensorPow L 0).obj U V hV (sectionTensorPow L 0 σ)) =
        (Scheme.Modules.pullbackObjUnitIso g).hom.app V
          (((Scheme.Modules.pullback g).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hV).op
            (g.pullbackSections (𝟙_ X.Modules) U oneU)) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      exact congrArg (fun φ : (Scheme.Modules.pullback g).obj (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules ↦
        φ.app V (((Scheme.Modules.pullback g).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hV).op
          (g.pullbackSections (𝟙_ X.Modules) U oneU))) hη
    exact hlhs.trans h0
  | succ k ih =>
    have hδ : (Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback g) L (TauCeti.tensorPow L k)).hom =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj (TauCeti.tensorPow L k).obj := by
      rw [InvertibleSheaf.pullback_δ_hom]
      change eqToHom (rfl : (Scheme.Modules.pullback g).obj (L.obj ⊗ (TauCeti.tensorPow L k).obj) = _) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj (TauCeti.tensorPow L k).obj ≫
          (eqToHom (rfl : (Scheme.Modules.pullback g).obj L.obj = _) ⊗ₘ
            eqToHom (rfl : (Scheme.Modules.pullback g).obj (TauCeti.tensorPow L k).obj = _)) = _
      simp
    have hμ : Scheme.Modules.tmulRight L.obj (sectionTensorPow L k σ) σ =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          L.obj (TauCeti.tensorPow L k).obj (σ ⊗ₜ sectionTensorPow L k σ) :=
      Scheme.Modules.tmulRight_apply L.obj (sectionTensorPow L k σ) σ
    let x := g.pullbackSections (L.obj ⊗ (TauCeti.tensorPow L k).obj) U
      (Scheme.Modules.tmulRight L.obj (sectionTensorPow L k σ) σ)
    let xV := ((Scheme.Modules.pullback g).obj (L.obj ⊗ (TauCeti.tensorPow L k).obj)).presheaf.map
      (homOfLE hV).op x
    have hn := (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj
      (TauCeti.tensorPow L k).obj).naturality_apply (homOfLE hV) x
    have hδ_app : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj
          (TauCeti.tensorPow L k).obj).app V xV =
        Scheme.Modules.tmulRight ((Scheme.Modules.pullback g).obj L.obj)
          (g.pullbackSectionsLE (TauCeti.tensorPow L k).obj U V hV (sectionTensorPow L k σ))
          (g.pullbackSectionsLE L.obj U V hV σ) := by
      dsimp only [xV]
      rw [hn]
      dsimp only [x]
      rw [hμ, Scheme.Hom.δ_app_pullbackSections_μ, ← Scheme.Modules.tmulRight_apply,
        Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
      exact Scheme.Modules.map_tmulRight ((Scheme.Modules.pullback g).obj L.obj) (homOfLE hV)
        (g.pullbackSections (TauCeti.tensorPow L k).obj U (sectionTensorPow L k σ))
        (g.pullbackSections L.obj U σ)
    have hcomp_app : ((monoidalTensorPowIso (InvertibleSheaf.pullback g) L (k + 1)).hom.hom.app V)
        (g.pullbackSectionsLE (TauCeti.tensorPow L (k + 1)).obj U V hV
          (sectionTensorPow L (k + 1) σ)) =
        ((((InvertibleSheaf.pullback g).obj L).obj ◁
          (monoidalTensorPowIso (InvertibleSheaf.pullback g) L k).hom.hom).app V)
          (((Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback g) L
            (TauCeti.tensorPow L k)).hom.app V) xV) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, sectionTensorPow_succ]
      change ((monoidalTensorPowIso (InvertibleSheaf.pullback g) L (k + 1)).hom.hom.app V) xV = _
      simp only [monoidalTensorPowIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
        tensorIso_hom, Iso.refl_hom, id_tensorHom, ObjectProperty.FullSubcategory.comp_hom,
        Scheme.Modules.Hom.comp_app]
      rfl
    have h_δ_eq : ((Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback g) L
          (TauCeti.tensorPow L k)).hom.app V) xV =
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) L.obj
          (TauCeti.tensorPow L k).obj).app V xV :=
      congrArg (fun φ : (Scheme.Modules.pullback g).obj (L.obj ⊗ (TauCeti.tensorPow L k).obj) ⟶
          (Scheme.Modules.pullback g).obj L.obj ⊗
            (Scheme.Modules.pullback g).obj (TauCeti.tensorPow L k).obj ↦ φ.app V xV) hδ
    rw [hcomp_app, h_δ_eq, hδ_app]
    erw [Scheme.Modules.whiskerLeft_app_tmulRight]
    exact congrArg (fun t ↦ Scheme.Modules.tmulRight ((InvertibleSheaf.pullback g).obj L).obj t
      (g.pullbackSectionsLE L.obj U V hV σ)) ih

lemma hodgeLinePowComplexEval_sectionTensorPow {F : Type} [Field F] [NumberField F]
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left)
    (k : ℕ) (σ : Γ((hodgeLine ℂ B g).obj, ⊤)) :
    hodgeLinePowComplexEval u h0 g hg k (sectionTensorPow (hodgeLine ℂ B g) k σ) =
      (hodgeLinePowComplexEval u h0 g hg 1 (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) σ)) ^ k := by
  let c : ℂ := hodgeLinePowComplexEval u h0 g hg 1 (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) σ)
  let _ : Module ℂ Γ((hodgeLine ℂ B g).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (hodgeLine ℂ B g).obj
  let _ : Module ℂ Γ((hodgeLinePow ℂ B g 1).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (hodgeLinePow ℂ B g 1).obj
  let ψ := (hodgeLineComplexIso u h0 g hg).symm
  have hcomp : (ρ_ (hodgeLine ℂ B g)).inv ≫
      (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom = ψ.hom := by
    simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
      TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_succ_hom, TauCeti.tensorPowUnitIso_zero,
      Iso.refl_hom, Category.comp_id]
    rw [unitors_equal, tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hψσ : ψ.hom.hom.app ⊤ σ =
      ((toSpecℂ ⊤ c • (1 : Γ(Spec (.of ℂ), ⊤)) : Γ(Spec (.of ℂ), ⊤)) :
        Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤)) := by
    have hev : fromUnitSpecℂ (ψ.hom.hom.app ⊤ σ) = c := by
      change fromUnitSpecℂ (ψ.hom.hom.app ⊤ σ) =
        fromUnitSpecℂ (((TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom.app ⊤)
          (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) σ))
      congr 1
      erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
      exact congrArg (fun a : (hodgeLine ℂ B g).obj ⟶ 𝟙_ (Spec (.of ℂ)).Modules ↦ a.app ⊤ σ)
        (congrArg (·.hom) hcomp).symm
    rw [← hev, fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply,
      smul_eq_mul, mul_one, toSpecℂ, RingHom.comp_apply,
      Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id, (Spec (.of ℂ)).presheaf.map_id,
      CommRingCat.id_apply]
    exact ((Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply _).symm
  have hmap : ((TauCeti.tensorPowMapIso ψ k ≪≫ TauCeti.tensorPowUnitIso k).hom.hom.app ⊤)
      (sectionTensorPow (hodgeLine ℂ B g) k σ) =
      (toSpecℂ ⊤ (c ^ k) • (1 : Γ(Spec (.of ℂ), ⊤)) : Γ(Spec (.of ℂ), ⊤)) := by
    rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, tensorPowMapIso_hom_app_sectionTensorPow, hψσ]
    clear hcomp
    let s₀ : Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤) :=
      (toSpecℂ ⊤ c • (1 : Γ(Spec (.of ℂ), ⊤)) : Γ(Spec (.of ℂ), ⊤))
    change ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app ⊤)
        (sectionTensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k s₀) = _
    induction k with
    | zero =>
      rw [pow_zero, map_one, TauCeti.tensorPowUnitIso_zero, sectionTensorPow_zero]
      change (1 : Γ(Spec (.of ℂ), ⊤)) = (1 : Γ(Spec (.of ℂ), ⊤)) • (1 : Γ(Spec (.of ℂ), ⊤))
      rw [one_smul]
    | succ k ih =>
      rw [TauCeti.tensorPowUnitIso_succ_hom, ObjectProperty.FullSubcategory.comp_hom,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, sectionTensorPow_succ]
      change ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app ⊤)
          (((λ_ (TauCeti.tensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k).obj).hom.app ⊤)
            (Scheme.Modules.tmulRight (𝟙_ (Spec (.of ℂ)).Modules)
              (sectionTensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k s₀)
              (toSpecℂ ⊤ c • (1 : Γ(Spec (.of ℂ), ⊤))))) = _
      erw [Scheme.Modules.leftUnitor_hom_app_tmulRight,
        (TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app_smul, ih]
      change (toSpecℂ ⊤ c • (1 : Γ(Spec (.of ℂ), ⊤))) • (toSpecℂ ⊤ (c ^ k) • (1 : Γ(Spec (.of ℂ), ⊤))) = _
      simp only [smul_eq_mul, mul_one, ← map_mul, pow_succ']
  change fromUnitSpecℂ
      (((TauCeti.tensorPowMapIso ψ k ≪≫ TauCeti.tensorPowUnitIso k).hom.hom.app ⊤)
        (sectionTensorPow (hodgeLine ℂ B g) k σ)) = c ^ k
  rw [hmap, smul_eq_mul, mul_one]
  erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply,
    fromSpecℂTop_toSpecℂ]

end Compatibility

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
