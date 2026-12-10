module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Section Multiplication & Tensor-Power Addition Isomorphism (`TensorAddEval`)

1. `mulSections`: `Γ(M, W) →ₗ[Γ(X, W)] (Γ(N, W) →ₗ[Γ(X, W)] Γ(M ⊗ N, W))` via `sectionsFunctor W`,
   with naturality and pullback compatibility (`δ_app_pullbackSectionsLE_mulSections`).
2. `tensorPowAddIso`: explicit inductive isomorphism `L^{⊗ (a + b)} ≅ L^{⊗ a} ⊗ L^{⊗ b}`,
   with naturality along isomorphisms, monoidal functors, and `tensorPowUnitIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
   New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section MulSections

/-- Bilinear multiplication on sections over an open `W : X.Opens` induced by the lax monoidal
structure of `Scheme.Modules.sectionsFunctor W`. -/
def mulSections {X : Scheme.{0}} (M N : X.Modules) (W : X.Opens) :
    Γ(M, W) →ₗ[Γ(X, W)] (Γ(N, W) →ₗ[Γ(X, W)] Γ(M ⊗ N, W)) :=
  TensorProduct.curry
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M N).hom

lemma mulSections_natural {X : Scheme.{0}} {M M' N N' : X.Modules} (W : X.Opens)
    (α : M ⟶ M') (β : N ⟶ N') (s : Γ(M, W)) (t : Γ(N, W)) :
    (α ⊗ₘ β).app W (mulSections M N W s t) =
      mulSections M' N' W (α.app W s) (β.app W t) := by
  have h := congrArg (fun φ ↦ φ.hom (s ⊗ₜ[Γ(X, W)] t))
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) α β)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

lemma mulSections_smul_left {X : Scheme.{0}} (M N : X.Modules) (W : X.Opens)
    (a : Γ(X, W)) (s : Γ(M, W)) (t : Γ(N, W)) :
    mulSections M N W (a • s) t = a • mulSections M N W s t := by
  rw [LinearMap.map_smul]; rfl

lemma mulSections_smul_right {X : Scheme.{0}} (M N : X.Modules) (W : X.Opens)
    (a : Γ(X, W)) (s : Γ(M, W)) (t : Γ(N, W)) :
    mulSections M N W s (a • t) = a • mulSections M N W s t :=
  (mulSections M N W s).map_smul a t

lemma leftUnitor_hom_app_mulSections_unit {X : Scheme.{0}} (W : X.Opens) (x y : Γ(X, W)) :
    ((λ_ (𝟙_ X.Modules)).hom.app W)
      (mulSections (𝟙_ X.Modules) (𝟙_ X.Modules) W x y) = x * y := by
  let y' : Γ(𝟙_ X.Modules, W) := y
  have hμ : mulSections (𝟙_ X.Modules) (𝟙_ X.Modules) W x y =
      Scheme.Modules.tmulRight (𝟙_ X.Modules) y' x :=
    (Scheme.Modules.tmulRight_apply (𝟙_ X.Modules) y' x).symm
  change ((λ_ (𝟙_ X.Modules)).hom.app W) (mulSections (𝟙_ X.Modules) (𝟙_ X.Modules) W x y) =
    x • y'
  rw [hμ]
  erw [Scheme.Modules.leftUnitor_hom_app_tmulRight]

lemma δ_app_pullbackSectionsLE_mulSections {X Y : Scheme.{0}} (g : Y ⟶ X)
    (M N : X.Modules) {U : X.Opens} {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).app V
        (g.pullbackSectionsLE (M ⊗ N) U V hV (mulSections M N U s t)) =
      mulSections ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) V
        (g.pullbackSectionsLE M U V hV s) (g.pullbackSectionsLE N U V hV t) := by
  let x := g.pullbackSections (M ⊗ N) U (mulSections M N U s t)
  have hn := (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).naturality_apply
    (homOfLE hV) x
  have hμ : mulSections M N U s t =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (s ⊗ₜ[Γ(X, U)] t) := rfl
  have hδ : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).app (g ⁻¹ᵁ U) x =
      Scheme.Modules.tmulRight ((Scheme.Modules.pullback g).obj M)
        (g.pullbackSections N U t) (g.pullbackSections M U s) := by
    dsimp only [x]
    rw [hμ, Scheme.Hom.δ_app_pullbackSections_μ]
    exact (Scheme.Modules.tmulRight_apply ((Scheme.Modules.pullback g).obj M)
      (g.pullbackSections N U t) (g.pullbackSections M U s)).symm
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  change (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).app V
      (((Scheme.Modules.pullback g).obj (M ⊗ N)).presheaf.map (homOfLE hV).op x) = _
  rw [hn, hδ, Scheme.Modules.map_tmulRight, ← Scheme.Hom.pullbackSectionsLE_apply,
    ← Scheme.Hom.pullbackSectionsLE_apply]
  exact Scheme.Modules.tmulRight_apply ((Scheme.Modules.pullback g).obj M) _ _

end MulSections

section TensorPowAdd

/-- Explicit inductive isomorphism `L^{⊗ (a + b)} ≅ L^{⊗ a} ⊗ L^{⊗ b}` in any monoidal
category. -/
def tensorPowAddIso {C : Type*} [Category C] [MonoidalCategory C] (L : C) :
    ∀ a b : ℕ, TauCeti.tensorPow L (a + b) ≅ TauCeti.tensorPow L a ⊗ TauCeti.tensorPow L b
  | 0, b =>
      eqToIso (congrArg (TauCeti.tensorPow L) (Nat.zero_add b)) ≪≫
        (λ_ (TauCeti.tensorPow L b)).symm
  | a + 1, b =>
      eqToIso (congrArg (TauCeti.tensorPow L) (Nat.succ_add a b)) ≪≫
        (Iso.refl L ⊗ᵢ tensorPowAddIso L a b) ≪≫
        (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).symm

lemma eqToIso_tensorPowMap {C : Type*} [Category C] [MonoidalCategory C]
    {L₁ L₂ : C} (φ : L₁ ≅ L₂) {n m : ℕ} (h : n = m) :
    (TauCeti.tensorPowMapIso φ n).hom ≫ (eqToIso (congrArg (TauCeti.tensorPow L₂) h)).hom =
      (eqToIso (congrArg (TauCeti.tensorPow L₁) h)).hom ≫ (TauCeti.tensorPowMapIso φ m).hom := by
  subst h; simp

lemma map_eqToIso_tensorPow {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) (L : C) {n m : ℕ} (h : n = m) :
    F.map (eqToIso (congrArg (TauCeti.tensorPow L) h)).hom =
      eqToHom (congrArg (fun k ↦ F.obj (TauCeti.tensorPow L k)) h) := by
  subst h; simp

lemma monoidal_eqToIso_pull {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (L : C)
    {n m : ℕ} (h : n = m) :
    eqToHom (congrArg (fun k ↦ F.obj (TauCeti.tensorPow L k)) h) ≫
        (monoidalTensorPowIso F L m).hom =
      (monoidalTensorPowIso F L n).hom ≫
        (eqToIso (congrArg (TauCeti.tensorPow (F.obj L)) h)).hom := by
  subst h; simp

lemma tensorPowAddIso_natural {C : Type*} [Category C] [MonoidalCategory C]
    {L₁ L₂ : C} (φ : L₁ ≅ L₂) (a b : ℕ) :
    (TauCeti.tensorPowMapIso φ (a + b)).hom ≫ (tensorPowAddIso L₂ a b).hom =
      (tensorPowAddIso L₁ a b).hom ≫
        ((TauCeti.tensorPowMapIso φ a).hom ⊗ₘ (TauCeti.tensorPowMapIso φ b).hom) := by
  induction a with
  | zero =>
    simp only [tensorPowAddIso, Iso.trans_hom, Iso.symm_hom, TauCeti.tensorPowMapIso_hom,
      TauCeti.tensorPowMap_zero]
    have h0 := eqToIso_tensorPowMap φ (Nat.zero_add b)
    simp only [TauCeti.tensorPowMapIso_hom] at h0
    rw [reassoc_of% h0, leftUnitor_inv_naturality, id_tensorHom]
    simp only [Category.assoc]
  | succ a ih =>
    simp only [tensorPowAddIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ]
    have hs := eqToIso_tensorPowMap φ (Nat.succ_add a b)
    simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ] at hs
    rw [reassoc_of% hs, Category.assoc]
    have hmid : (φ.hom ⊗ₘ TauCeti.tensorPowMap φ.hom (a + b)) ≫
        (𝟙 L₂ ⊗ₘ (tensorPowAddIso L₂ a b).hom) =
        (𝟙 L₁ ⊗ₘ (tensorPowAddIso L₁ a b).hom) ≫
          (φ.hom ⊗ₘ (TauCeti.tensorPowMap φ.hom a ⊗ₘ TauCeti.tensorPowMap φ.hom b)) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      simpa only [TauCeti.tensorPowMapIso_hom] using congrArg (φ.hom ⊗ₘ ·) ih
    rw [reassoc_of% hmid, associator_inv_naturality]
    simp only [Category.assoc]

lemma monoidal_tensorPowAddIso {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (L : C) (a b : ℕ) :
    F.map (tensorPowAddIso L a b).hom ≫
        (Functor.Monoidal.μIso F (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).inv ≫
        ((monoidalTensorPowIso F L a).hom ⊗ₘ (monoidalTensorPowIso F L b).hom) =
      (monoidalTensorPowIso F L (a + b)).hom ≫ (tensorPowAddIso (F.obj L) a b).hom := by
  induction a with
  | zero =>
    simp only [tensorPowAddIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
      Functor.Monoidal.μIso_inv, monoidalTensorPowIso, Functor.Monoidal.εIso_inv,
      Category.assoc]
    rw [map_eqToIso_tensorPow F L (Nat.zero_add b)]
    have hlu := Functor.OplaxMonoidal.left_unitality F (TauCeti.tensorPow L b)
    have h1 : F.map (λ_ (TauCeti.tensorPow L b)).inv ≫
        Functor.OplaxMonoidal.δ F (𝟙_ C) (TauCeti.tensorPow L b) ≫
        (Functor.OplaxMonoidal.η F ⊗ₘ (monoidalTensorPowIso F L b).hom) =
        (λ_ (F.obj (TauCeti.tensorPow L b))).inv ≫
          (𝟙 (𝟙_ D) ⊗ₘ (monoidalTensorPowIso F L b).hom) := by
      have h1a : F.map (λ_ (TauCeti.tensorPow L b)).inv ≫
          Functor.OplaxMonoidal.δ F (𝟙_ C) (TauCeti.tensorPow L b) ≫
          (Functor.OplaxMonoidal.η F ▷ F.obj (TauCeti.tensorPow L b)) =
          (λ_ (F.obj (TauCeti.tensorPow L b))).inv := hlu.symm
      rw [← Category.comp_id (Functor.OplaxMonoidal.η F)]
      nth_rw 1 [← Category.id_comp (monoidalTensorPowIso F L b).hom]
      rw [← tensorHom_comp_tensorHom, tensorHom_id, reassoc_of% h1a]
    have hnat : (λ_ (F.obj (TauCeti.tensorPow L b))).inv ≫
        (𝟙 (𝟙_ D) ⊗ₘ (monoidalTensorPowIso F L b).hom) =
        (monoidalTensorPowIso F L b).hom ≫ (λ_ (TauCeti.tensorPow (F.obj L) b)).inv := by
      rw [id_tensorHom]; exact (leftUnitor_inv_naturality (monoidalTensorPowIso F L b).hom).symm
    change eqToHom _ ≫ F.map (λ_ (TauCeti.tensorPow L b)).inv ≫
        Functor.OplaxMonoidal.δ F (𝟙_ C) (TauCeti.tensorPow L b) ≫
        (Functor.OplaxMonoidal.η F ⊗ₘ (monoidalTensorPowIso F L b).hom) = _
    rw [h1, hnat, ← Category.assoc, monoidal_eqToIso_pull F L (Nat.zero_add b), Category.assoc]
  | succ a ih =>
    simp only [tensorPowAddIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
      tensorIso_hom, Iso.refl_hom, Functor.Monoidal.μIso_inv]
    rw [map_eqToIso_tensorPow F L (Nat.succ_add a b)]
    have hnatδ : F.map (𝟙 L ⊗ₘ (tensorPowAddIso L a b).hom) ≫
        Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L a ⊗ TauCeti.tensorPow L b) =
        Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L (a + b)) ≫
          (𝟙 (F.obj L) ⊗ₘ F.map (tensorPowAddIso L a b).hom) := by
      have h := (Functor.OplaxMonoidal.δ_natural F (𝟙 L) (tensorPowAddIso L a b).hom).symm
      rwa [CategoryTheory.Functor.map_id] at h
    have hassoc : F.map (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).inv ≫
        Functor.OplaxMonoidal.δ F (L ⊗ TauCeti.tensorPow L a) (TauCeti.tensorPow L b) ≫
        (Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L a) ▷ F.obj (TauCeti.tensorPow L b)) =
        Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L a ⊗ TauCeti.tensorPow L b) ≫
        (F.obj L ◁ Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)) ≫
        (α_ (F.obj L) (F.obj (TauCeti.tensorPow L a)) (F.obj (TauCeti.tensorPow L b))).inv := by
      have h := Functor.OplaxMonoidal.associativity F L (TauCeti.tensorPow L a)
        (TauCeti.tensorPow L b)
      have h' := congrArg (fun x ↦ F.map (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).inv ≫
        x ≫ (α_ (F.obj L) (F.obj (TauCeti.tensorPow L a)) (F.obj (TauCeti.tensorPow L b))).inv) h
      simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
      rw [Category.id_comp] at h'
      exact h'
    have hsplit : ((monoidalTensorPowIso F L (a + 1)).hom ⊗ₘ (monoidalTensorPowIso F L b).hom) =
        (Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L a) ▷ F.obj (TauCeti.tensorPow L b)) ≫
        (((𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L a).hom) ⊗ₘ (monoidalTensorPowIso F L b).hom)) := by
      simp only [monoidalTensorPowIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
        tensorIso_hom, Iso.refl_hom]
      nth_rw 1 [← Category.id_comp (monoidalTensorPowIso F L b).hom]
      rw [← tensorHom_comp_tensorHom, tensorHom_id]
    have hpull := monoidal_eqToIso_pull F L (Nat.succ_add a b)
    have hmid : (𝟙 (F.obj L) ⊗ₘ F.map (tensorPowAddIso L a b).hom) ≫
        (F.obj L ◁ Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)) ≫
        (α_ (F.obj L) (F.obj (TauCeti.tensorPow L a)) (F.obj (TauCeti.tensorPow L b))).inv ≫
        ((𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L a).hom) ⊗ₘ (monoidalTensorPowIso F L b).hom) =
        (𝟙 (F.obj L) ⊗ₘ ((monoidalTensorPowIso F L (a + b)).hom ≫ (tensorPowAddIso (F.obj L) a b).hom)) ≫
        (α_ (F.obj L) (TauCeti.tensorPow (F.obj L) a) (TauCeti.tensorPow (F.obj L) b)).inv := by
      have hassoc_nat := associator_inv_naturality (𝟙 (F.obj L))
        (monoidalTensorPowIso F L a).hom (monoidalTensorPowIso F L b).hom
      have ih' : F.map (tensorPowAddIso L a b).hom ≫
          Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L a) (TauCeti.tensorPow L b) ≫
          ((monoidalTensorPowIso F L a).hom ⊗ₘ (monoidalTensorPowIso F L b).hom) =
          (monoidalTensorPowIso F L (a + b)).hom ≫ (tensorPowAddIso (F.obj L) a b).hom := ih
      rw [← hassoc_nat, id_tensorHom (X := F.obj L) (F.map _), id_tensorHom (X := F.obj L) (_ ⊗ₘ _)]
      simp only [← Category.assoc]
      rw [← Category.assoc] at ih'
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, ih', ← id_tensorHom]
    calc (eqToHom (congrArg (fun k ↦ F.obj (TauCeti.tensorPow L k)) (Nat.succ_add a b)) ≫
            F.map (𝟙 L ⊗ₘ (tensorPowAddIso L a b).hom) ≫
            F.map (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).inv) ≫
          Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L (a + 1)) (TauCeti.tensorPow L b) ≫
          ((monoidalTensorPowIso F L (a + 1)).hom ⊗ₘ (monoidalTensorPowIso F L b).hom)
        = eqToHom (congrArg (fun k ↦ F.obj (TauCeti.tensorPow L k)) (Nat.succ_add a b)) ≫
            F.map (𝟙 L ⊗ₘ (tensorPowAddIso L a b).hom) ≫
            (F.map (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).inv ≫
              Functor.OplaxMonoidal.δ F (L ⊗ TauCeti.tensorPow L a) (TauCeti.tensorPow L b) ≫
              (Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L a) ▷ F.obj (TauCeti.tensorPow L b))) ≫
            ((𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L a).hom) ⊗ₘ (monoidalTensorPowIso F L b).hom) := by
          rw [hsplit]; simp only [Category.assoc]
      _ = eqToHom (congrArg (fun k ↦ F.obj (TauCeti.tensorPow L k)) (Nat.succ_add a b)) ≫
            (F.map (𝟙 L ⊗ₘ (tensorPowAddIso L a b).hom) ≫
              Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L a ⊗ TauCeti.tensorPow L b)) ≫
            (F.obj L ◁ Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)) ≫
            (α_ (F.obj L) (F.obj (TauCeti.tensorPow L a)) (F.obj (TauCeti.tensorPow L b))).inv ≫
            ((𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L a).hom) ⊗ₘ (monoidalTensorPowIso F L b).hom) := by
          rw [hassoc]; simp only [Category.assoc]
      _ = eqToHom (congrArg (fun k ↦ F.obj (TauCeti.tensorPow L k)) (Nat.succ_add a b)) ≫
            Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L (a + b)) ≫
            ((𝟙 (F.obj L) ⊗ₘ F.map (tensorPowAddIso L a b).hom) ≫
              (F.obj L ◁ Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)) ≫
              (α_ (F.obj L) (F.obj (TauCeti.tensorPow L a)) (F.obj (TauCeti.tensorPow L b))).inv ≫
              ((𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L a).hom) ⊗ₘ (monoidalTensorPowIso F L b).hom)) := by
          rw [hnatδ]; simp only [Category.assoc]
      _ = _ := by
          rw [hmid]
          have hm : Functor.OplaxMonoidal.δ F L (TauCeti.tensorPow L (a + b)) ≫
              (𝟙 (F.obj L) ⊗ₘ (monoidalTensorPowIso F L (a + b)).hom) =
              (monoidalTensorPowIso F L (a + b + 1)).hom := by
            simp [monoidalTensorPowIso]
          rw [← Category.id_comp (𝟙 (F.obj L)), ← tensorHom_comp_tensorHom, Category.id_comp]
          simp only [Category.assoc]
          rw [reassoc_of% hm, ← Category.assoc (eqToHom _), hpull, Category.assoc]

lemma tensorPowUnitIso_tensorPowAddIso {C : Type*} [Category C] [MonoidalCategory C]
    (a b : ℕ) :
    (tensorPowAddIso (𝟙_ C) a b).hom ≫
        ((TauCeti.tensorPowUnitIso a).hom ⊗ₘ (TauCeti.tensorPowUnitIso b).hom) ≫
        (λ_ (𝟙_ C)).hom =
      (TauCeti.tensorPowUnitIso (a + b)).hom := by
  induction a with
  | zero =>
    simp only [tensorPowAddIso, Iso.trans_hom, Iso.symm_hom, TauCeti.tensorPowUnitIso_zero,
      Iso.refl_hom, Category.assoc]
    have heq : ∀ {n m : ℕ} (h : n = m),
        (eqToIso (congrArg (TauCeti.tensorPow (𝟙_ C)) h)).hom ≫
          (TauCeti.tensorPowUnitIso m).hom = (TauCeti.tensorPowUnitIso n).hom := by
      intro n m h; subst h; simp
    have hnat := (leftUnitor_inv_naturality (TauCeti.tensorPowUnitIso (C := C) b).hom).symm
    rw [← id_tensorHom (X := 𝟙_ C)] at hnat
    rw [← Category.assoc _ _ (λ_ (𝟙_ C)).hom, hnat, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, heq (Nat.zero_add b)]
  | succ a ih =>
    simp only [tensorPowAddIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      TauCeti.tensorPowUnitIso_succ_hom, Category.assoc]
    have heq : ∀ {n m : ℕ} (h : n = m),
        (eqToIso (congrArg (TauCeti.tensorPow (𝟙_ C)) h)).hom ≫
          (TauCeti.tensorPowUnitIso m).hom = (TauCeti.tensorPowUnitIso n).hom := by
      intro n m h; subst h; simp
    have hsplit : (((λ_ (TauCeti.tensorPow (𝟙_ C) a)).hom ≫ (TauCeti.tensorPowUnitIso a).hom) ⊗ₘ
          (TauCeti.tensorPowUnitIso b).hom) =
        ((λ_ (TauCeti.tensorPow (𝟙_ C) a)).hom ▷ TauCeti.tensorPow (𝟙_ C) b) ≫
          ((TauCeti.tensorPowUnitIso a).hom ⊗ₘ (TauCeti.tensorPowUnitIso b).hom) := by
      rw [← Category.id_comp (TauCeti.tensorPowUnitIso b).hom, ← tensorHom_comp_tensorHom,
        tensorHom_id, Category.id_comp]
    have hl_ten : (α_ (𝟙_ C) (TauCeti.tensorPow (𝟙_ C) a) (TauCeti.tensorPow (𝟙_ C) b)).inv ≫
        ((λ_ (TauCeti.tensorPow (𝟙_ C) a)).hom ▷ TauCeti.tensorPow (𝟙_ C) b) =
        (λ_ (TauCeti.tensorPow (𝟙_ C) a ⊗ TauCeti.tensorPow (𝟙_ C) b)).hom := by
      rw [← leftUnitor_tensor_hom]
    have hnat : (𝟙 (𝟙_ C) ⊗ₘ (tensorPowAddIso (𝟙_ C) a b).hom) ≫
        (λ_ (TauCeti.tensorPow (𝟙_ C) a ⊗ TauCeti.tensorPow (𝟙_ C) b)).hom =
        (λ_ (TauCeti.tensorPow (𝟙_ C) (a + b))).hom ≫ (tensorPowAddIso (𝟙_ C) a b).hom := by
      rw [id_tensorHom]; exact leftUnitor_naturality (tensorPowAddIso (𝟙_ C) a b).hom
    rw [hsplit]
    simp only [Category.assoc]
    rw [reassoc_of% hl_ten, reassoc_of% hnat, ih, ← TauCeti.tensorPowUnitIso_succ_hom]
    exact heq (Nat.succ_add a b)

end TensorPowAdd

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
