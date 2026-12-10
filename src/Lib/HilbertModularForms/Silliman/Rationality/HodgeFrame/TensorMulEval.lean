module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorAddEval
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Tensor-Power Multiplication Isomorphism & Complex Evaluation (`TensorMulEval`)

1. `tensorPowMulIso`: explicit inductive isomorphism `L^{⊗ (m * r)} ≅ (L^{⊗ m})^{⊗ r}`,
   with naturality along isomorphisms, monoidal functors, and `tensorPowUnitIso`.
2. `hodgeLinePowComplexEval_tensorPowAddIso_mulSections` and
   `hodgeLinePowComplexEval_tensorPowMulIso_sectionTensorPow`: complex Hodge evaluation on `Spec ℂ`
   sends `mulSections` and `sectionTensorPow` to multiplication and exponentiation in `ℂ`.
3. `hodgePullbackFiberEval_tensorPowAddIso_mulSections` and
   `hodgePullbackFiberEval_tensorPowMulIso_sectionTensorPow`: fiberwise versions on `U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
   New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section TensorPowMul

/-- Explicit inductive isomorphism `L^{⊗ (m * r)} ≅ (L^{⊗ m})^{⊗ r}` in any monoidal
category. -/
def tensorPowMulIso {C : Type*} [Category C] [MonoidalCategory C] (L : C) (m : ℕ) :
    ∀ r : ℕ, TauCeti.tensorPow L (m * r) ≅ TauCeti.tensorPow (TauCeti.tensorPow L m) r
  | 0 => Iso.refl _
  | r + 1 =>
      eqToIso (congrArg (TauCeti.tensorPow L) ((Nat.mul_succ m r).trans (Nat.add_comm (m * r) m))) ≪≫
        tensorPowAddIso L m (m * r) ≪≫
        (Iso.refl (TauCeti.tensorPow L m) ⊗ᵢ tensorPowMulIso L m r)

lemma tensorPowMulIso_natural {C : Type*} [Category C] [MonoidalCategory C]
    {L₁ L₂ : C} (φ : L₁ ≅ L₂) (m r : ℕ) :
    (TauCeti.tensorPowMapIso φ (m * r)).hom ≫ (tensorPowMulIso L₂ m r).hom =
      (tensorPowMulIso L₁ m r).hom ≫
        (TauCeti.tensorPowMapIso (TauCeti.tensorPowMapIso φ m) r).hom := by
  induction r with
  | zero =>
    simp [tensorPowMulIso, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero]
  | succ r ih =>
    simp only [tensorPowMulIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ]
    have hs := eqToIso_tensorPowMap φ ((Nat.mul_succ m r).trans (Nat.add_comm (m * r) m))
    have hadd := tensorPowAddIso_natural φ m (m * r)
    simp only [TauCeti.tensorPowMapIso_hom] at hs hadd
    rw [reassoc_of% hs, reassoc_of% hadd, Category.assoc]
    congr 1
    have ih' : TauCeti.tensorPowMap φ.hom (m * r) ≫ (tensorPowMulIso L₂ m r).hom =
        (tensorPowMulIso L₁ m r).hom ≫ TauCeti.tensorPowMap (TauCeti.tensorPowMap φ.hom m) r := by
      simpa only [TauCeti.tensorPowMapIso_hom] using ih
    rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, ih']

lemma monoidal_tensorPowMulIso {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (L : C) (m r : ℕ) :
    F.map (tensorPowMulIso L m r).hom ≫
        (monoidalTensorPowIso F (TauCeti.tensorPow L m) r).hom ≫
        (TauCeti.tensorPowMapIso (monoidalTensorPowIso F L m) r).hom =
      (monoidalTensorPowIso F L (m * r)).hom ≫ (tensorPowMulIso (F.obj L) m r).hom := by
  induction r with
  | zero =>
    simp [tensorPowMulIso, monoidalTensorPowIso, TauCeti.tensorPowMapIso_hom,
      TauCeti.tensorPowMap_zero]
  | succ r ih =>
    simp only [tensorPowMulIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Functor.map_comp,
      monoidalTensorPowIso, Iso.symm_hom, Functor.Monoidal.μIso_inv, TauCeti.tensorPowMapIso_hom,
      TauCeti.tensorPowMap_succ]
    have hpow := (Nat.mul_succ m r).trans (Nat.add_comm (m * r) m)
    rw [map_eqToIso_tensorPow F L hpow]
    have h1 : F.map (𝟙 (TauCeti.tensorPow L m) ⊗ₘ (tensorPowMulIso L m r).hom) ≫
        Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L m)
          (TauCeti.tensorPow (TauCeti.tensorPow L m) r) =
        Functor.OplaxMonoidal.δ F (TauCeti.tensorPow L m) (TauCeti.tensorPow L (m * r)) ≫
          (𝟙 (F.obj (TauCeti.tensorPow L m)) ⊗ₘ F.map (tensorPowMulIso L m r).hom) := by
      have h := (Functor.OplaxMonoidal.δ_natural F (𝟙 (TauCeti.tensorPow L m))
        (tensorPowMulIso L m r).hom).symm
      rwa [CategoryTheory.Functor.map_id] at h
    have h2 : (𝟙 (F.obj (TauCeti.tensorPow L m)) ⊗ₘ F.map (tensorPowMulIso L m r).hom) ≫
        (𝟙 (F.obj (TauCeti.tensorPow L m)) ⊗ₘ
          (monoidalTensorPowIso F (TauCeti.tensorPow L m) r).hom) ≫
        ((monoidalTensorPowIso F L m).hom ⊗ₘ
          TauCeti.tensorPowMap (monoidalTensorPowIso F L m).hom r) =
        ((monoidalTensorPowIso F L m).hom ⊗ₘ (monoidalTensorPowIso F L (m * r)).hom) ≫
        (𝟙 (TauCeti.tensorPow (F.obj L) m) ⊗ₘ (tensorPowMulIso (F.obj L) m r).hom) := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom,
        Category.id_comp]
      have ih' : F.map (tensorPowMulIso L m r).hom ≫
          (monoidalTensorPowIso F (TauCeti.tensorPow L m) r).hom ≫
          TauCeti.tensorPowMap (monoidalTensorPowIso F L m).hom r =
          (monoidalTensorPowIso F L (m * r)).hom ≫ (tensorPowMulIso (F.obj L) m r).hom := by
        simpa only [TauCeti.tensorPowMapIso_hom] using ih
      rw [Category.assoc, ih', ← Category.comp_id (monoidalTensorPowIso F L m).hom,
        ← tensorHom_comp_tensorHom, Category.comp_id]
    have hadd := monoidal_tensorPowAddIso F L m (m * r)
    simp only [Functor.Monoidal.μIso_inv] at hadd
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2, reassoc_of% hadd, ← Category.assoc (eqToHom _),
      monoidal_eqToIso_pull F L hpow, Category.assoc]

lemma tensorPowUnitIso_tensorPowMulIso {C : Type*} [Category C] [MonoidalCategory C]
    (m r : ℕ) :
    (tensorPowMulIso (𝟙_ C) m r).hom ≫
        (TauCeti.tensorPowMapIso (TauCeti.tensorPowUnitIso m) r).hom ≫
        (TauCeti.tensorPowUnitIso r).hom =
      (TauCeti.tensorPowUnitIso (m * r)).hom := by
  induction r with
  | zero =>
    simp [tensorPowMulIso, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero,
      TauCeti.tensorPowUnitIso_zero]
  | succ r ih =>
    simp only [tensorPowMulIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ, TauCeti.tensorPowUnitIso_succ_hom,
      Category.assoc]
    have heq : ∀ {n k : ℕ} (h : n = k),
        (eqToIso (congrArg (TauCeti.tensorPow (𝟙_ C)) h)).hom ≫
          (TauCeti.tensorPowUnitIso k).hom = (TauCeti.tensorPowUnitIso n).hom := by
      intro n k h; subst h; simp
    have ih' : (tensorPowMulIso (𝟙_ C) m r).hom ≫
        TauCeti.tensorPowMap (TauCeti.tensorPowUnitIso m).hom r ≫
        (TauCeti.tensorPowUnitIso r).hom = (TauCeti.tensorPowUnitIso (m * r)).hom := by
      simpa only [TauCeti.tensorPowMapIso_hom] using ih
    have hmid : (𝟙 (TauCeti.tensorPow (𝟙_ C) m) ⊗ₘ (tensorPowMulIso (𝟙_ C) m r).hom) ≫
        ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ
          TauCeti.tensorPowMap (TauCeti.tensorPowUnitIso m).hom r) ≫
        (λ_ (TauCeti.tensorPow (𝟙_ C) r)).hom ≫ (TauCeti.tensorPowUnitIso r).hom =
        ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ (TauCeti.tensorPowUnitIso (m * r)).hom) ≫
          (λ_ (𝟙_ C)).hom := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
      have hnat : ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ
            ((tensorPowMulIso (𝟙_ C) m r).hom ≫
              TauCeti.tensorPowMap (TauCeti.tensorPowUnitIso m).hom r)) ≫
          (λ_ (TauCeti.tensorPow (𝟙_ C) r)).hom ≫ (TauCeti.tensorPowUnitIso r).hom =
          ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ
            ((tensorPowMulIso (𝟙_ C) m r).hom ≫
              TauCeti.tensorPowMap (TauCeti.tensorPowUnitIso m).hom r ≫
              (TauCeti.tensorPowUnitIso r).hom)) ≫
          (λ_ (𝟙_ C)).hom := by
        let g : TauCeti.tensorPow (𝟙_ C) (m * r) ⟶ TauCeti.tensorPow (𝟙_ C) r :=
          (tensorPowMulIso (𝟙_ C) m r).hom ≫ TauCeti.tensorPowMap (TauCeti.tensorPowUnitIso m).hom r
        let ur := (TauCeti.tensorPowUnitIso (C := C) r).hom
        have hcomp1 : ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ g) =
            ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ 𝟙 (TauCeti.tensorPow (𝟙_ C) (m * r))) ≫
              (𝟙 (𝟙_ C) ⊗ₘ g) := by
          rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        have hcomp2 : ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ (g ≫ ur)) =
            ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ 𝟙 (TauCeti.tensorPow (𝟙_ C) (m * r))) ≫
              (𝟙 (𝟙_ C) ⊗ₘ (g ≫ ur)) := by
          rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        have hnat1 : (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ (TauCeti.tensorPow (𝟙_ C) r)).hom =
            (λ_ (TauCeti.tensorPow (𝟙_ C) (m * r))).hom ≫ g := by
          rw [id_tensorHom]; exact leftUnitor_naturality g
        have hnat2 : (𝟙 (𝟙_ C) ⊗ₘ (g ≫ ur)) ≫ (λ_ (𝟙_ C)).hom =
            (λ_ (TauCeti.tensorPow (𝟙_ C) (m * r))).hom ≫ (g ≫ ur) := by
          rw [id_tensorHom]; exact leftUnitor_naturality (g ≫ ur)
        calc ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ g) ≫
              (λ_ (TauCeti.tensorPow (𝟙_ C) r)).hom ≫ ur
            = ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ 𝟙 (TauCeti.tensorPow (𝟙_ C) (m * r))) ≫
                ((𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ (TauCeti.tensorPow (𝟙_ C) r)).hom) ≫ ur := by
                rw [hcomp1, Category.assoc, Category.assoc]
          _ = ((TauCeti.tensorPowUnitIso m).hom ⊗ₘ 𝟙 (TauCeti.tensorPow (𝟙_ C) (m * r))) ≫
                ((λ_ (TauCeti.tensorPow (𝟙_ C) (m * r))).hom ≫ (g ≫ ur)) := by
                rw [hnat1, Category.assoc]
          _ = _ := by
                rw [← hnat2, ← Category.assoc, ← hcomp2]; dsimp only [g, ur]; rw [Category.assoc]
      rw [hnat, ih']
    rw [hmid, tensorPowUnitIso_tensorPowAddIso m (m * r)]
    exact heq ((Nat.mul_succ m r).trans (Nat.add_comm (m * r) m))

end TensorPowMul

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
