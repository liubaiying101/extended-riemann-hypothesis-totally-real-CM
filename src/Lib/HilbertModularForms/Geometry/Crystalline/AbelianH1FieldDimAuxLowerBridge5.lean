module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPic
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge3
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-!
# Additivity of the dual-number Picard kernel class under `Spec L[ε₁, ε₂]`-families
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite DualNumber TrivSqZeroExt TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private lemma tsze2_ringHom_ext {A B : Type*} [CommRing A] [CommRing B] {f g : TrivSqZeroExt A (A × A) →+* B}
    (hinl : ∀ a, f (inl a) = g (inl a)) (he1 : f (inr (1, 0)) = g (inr (1, 0))) (he2 : f (inr (0, 1)) = g (inr (0, 1))) : f = g :=
  RingHom.ext fun z ↦ by rw [show z = inl z.fst + inl z.snd.1 * inr (1, 0) + inl z.snd.2 * inr (0, 1) from by ext <;> simp]; simp [hinl, he1, he2]

private def tsze2TensorEquiv (L A : Type u) [Field L] [CommRing A] [Algebra L A] :
    TrivSqZeroExt A (A × A) ≃ₐ[L] TrivSqZeroExt L (L × L) ⊗[L] A :=
  let toF (x : TrivSqZeroExt A (A × A)) : TrivSqZeroExt L (L × L) ⊗[L] A :=
    (1 : TrivSqZeroExt L (L × L)) ⊗ₜ[L] x.fst + (inr (1, 0) : TrivSqZeroExt L (L × L)) ⊗ₜ[L] x.snd.1 +
      (inr (0, 1) : TrivSqZeroExt L (L × L)) ⊗ₜ[L] x.snd.2
  let fE : TrivSqZeroExt L (L × L) →ₐ[L] TrivSqZeroExt A (A × A) :=
    { toFun := fun e ↦ inl (algebraMap L A e.fst) + inr (algebraMap L A e.snd.1, algebraMap L A e.snd.2)
      map_one' := by apply TrivSqZeroExt.ext <;> simp
      map_mul' := fun x y ↦ by
        apply TrivSqZeroExt.ext
        · simp [TrivSqZeroExt.fst_mul]
        · apply Prod.ext <;> simp [TrivSqZeroExt.snd_mul, Algebra.smul_def] <;> ring
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' := fun x y ↦ by
        apply TrivSqZeroExt.ext
        · simp
        · apply Prod.ext <;> simp
      commutes' := fun _ ↦ by
        apply TrivSqZeroExt.ext
        · simp [IsScalarTower.algebraMap_apply L A (TrivSqZeroExt A (A × A)), TrivSqZeroExt.algebraMap_eq_inl]
        · apply Prod.ext <;> simp [IsScalarTower.algebraMap_apply L A (TrivSqZeroExt A (A × A)), TrivSqZeroExt.algebraMap_eq_inl] }
  let fA : A →ₐ[L] TrivSqZeroExt A (A × A) :=
    { toFun := inl, map_one' := by simp, map_mul' := by simp, map_zero' := by simp, map_add' := by simp, commutes' := fun _ ↦ rfl }
  have hfE (e : TrivSqZeroExt L (L × L)) :
      fE e = inl (algebraMap L A e.fst) + inr (algebraMap L A e.snd.1, algebraMap L A e.snd.2) := rfl
  have hfA (a : A) : fA a = inl a := rfl
  let invF : TrivSqZeroExt L (L × L) ⊗[L] A →ₐ[L] TrivSqZeroExt A (A × A) :=
    Algebra.TensorProduct.lift fE fA (fun _ _ ↦ Commute.all _ _)
  AlgEquiv.symm
    { __ := invF
      invFun := toF
      left_inv := fun z ↦ by
        change toF (invF z) = z
        induction z using TensorProduct.inductionOn with
        | tmul e a =>
          dsimp only [invF]; rw [Algebra.TensorProduct.lift_tmul, hfE, hfA]
          dsimp only [toF]
          have he : e = e.fst • (1 : TrivSqZeroExt L (L × L)) + e.snd.1 • (inr (1, 0) : TrivSqZeroExt L (L × L)) +
              e.snd.2 • (inr (0, 1) : TrivSqZeroExt L (L × L)) := by
            apply TrivSqZeroExt.ext
            · simp
            · apply Prod.ext <;> simp
          conv_rhs => rw [he, TensorProduct.add_tmul, TensorProduct.add_tmul,
            TensorProduct.smul_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
          simp [Algebra.smul_def]
        | add x y hx hy =>
          dsimp [toF] at hx hy ⊢
          simp only [map_add, fst_add, snd_add, Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]
          conv_rhs => rw [← hx, ← hy]
          abel
      right_inv := fun x ↦ by
        change invF (toF x) = x
        dsimp only [toF, invF]
        rw [map_add, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
          Algebra.TensorProduct.lift_tmul, hfE, hfE, hfE, hfA, hfA, hfA]
        apply TrivSqZeroExt.ext
        · simp
        · apply Prod.ext <;> simp }

private lemma tsze2TensorEquiv_apply (L A : Type u) [Field L] [CommRing A] [Algebra L A] (x : TrivSqZeroExt A (A × A)) :
    tsze2TensorEquiv L A x = (1 : TrivSqZeroExt L (L × L)) ⊗ₜ[L] x.fst +
      (inr (1, 0) : TrivSqZeroExt L (L × L)) ⊗ₜ[L] x.snd.1 +
      (inr (0, 1) : TrivSqZeroExt L (L × L)) ⊗ₜ[L] x.snd.2 := rfl

private def sec12Equiv (L : Type u) [Field L] (B : AbelianVariety L) {W : B.toScheme.Opens} (hW : IsAffineOpen W) :
    TrivSqZeroExt Γ(B.toScheme, W) (Γ(B.toScheme, W) × Γ(B.toScheme, W)) ≃+* Γ((dualBase2 L ⊗ B.toOver).left, dualProj2 L B ⁻¹ᵁ W) :=
  let E := TrivSqZeroExt L (L × L); let X₁₂ := (dualBase2 L ⊗ B.toOver).left; let π₁₂ := dualProj2 L B; let A := Γ(B.toScheme, W)
  let _ : X₁₂.Over (Spec (.of E)) := ⟨(fst (dualBase2 L) B.toOver).left⟩; let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  let _ : Algebra L A := ((B.toScheme.baseRingToStructurePresheaf L).app (op W)).hom.toAlgebra
  let _ : Algebra E Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := ((X₁₂.baseRingToStructurePresheaf E).app (op (π₁₂ ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := (π₁₂.app W).hom.toAlgebra
  let _ : Algebra L Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := ((π₁₂.app W).hom.comp (algebraMap L A)).toAlgebra
  have : IsScalarTower L A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have H := (IsPullback.of_hasPullback (dualBase2 L).hom B.toOver.hom).flip
  have : IsScalarTower L E Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app π₁₂ W H.toCommSq
  have : Algebra.IsPushout L E A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW
  ((tsze2TensorEquiv L A).trans ((Algebra.IsPushout.equiv L E A Γ(X₁₂, π₁₂ ⁻¹ᵁ W)).restrictScalars L)).toRingEquiv

private lemma sec12Equiv_spec (L : Type u) [Field L] (B : AbelianVariety L) {W : B.toScheme.Opens} (hW : IsAffineOpen W) :
    let _ : (dualBase2 L ⊗ B.toOver).left.Over (Spec (.of (TrivSqZeroExt L (L × L)))) := ⟨(fst (dualBase2 L) B.toOver).left⟩
    (∀ a : Γ(B.toScheme, W), sec12Equiv L B hW (inl a) = ((dualProj2 L B).app W).hom a) ∧
      sec12Equiv L B hW (inr (1, 0)) = (((dualBase2 L ⊗ B.toOver).left.baseRingToStructurePresheaf (TrivSqZeroExt L (L × L))).app (op (dualProj2 L B ⁻¹ᵁ W))).hom (inr (1, 0)) ∧
      sec12Equiv L B hW (inr (0, 1)) = (((dualBase2 L ⊗ B.toOver).left.baseRingToStructurePresheaf (TrivSqZeroExt L (L × L))).app (op (dualProj2 L B ⁻¹ᵁ W))).hom (inr (0, 1)) := by
  let E := TrivSqZeroExt L (L × L); let X₁₂ := (dualBase2 L ⊗ B.toOver).left; let π₁₂ := dualProj2 L B; let A := Γ(B.toScheme, W)
  let _ : X₁₂.Over (Spec (.of E)) := ⟨(fst (dualBase2 L) B.toOver).left⟩; let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  let _ : Algebra L A := ((B.toScheme.baseRingToStructurePresheaf L).app (op W)).hom.toAlgebra
  let _ : Algebra E Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := ((X₁₂.baseRingToStructurePresheaf E).app (op (π₁₂ ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := (π₁₂.app W).hom.toAlgebra
  let _ : Algebra L Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := ((π₁₂.app W).hom.comp (algebraMap L A)).toAlgebra
  have : IsScalarTower L A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have H := (IsPullback.of_hasPullback (dualBase2 L).hom B.toOver.hom).flip
  have : IsScalarTower L E Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app π₁₂ W H.toCommSq
  have : Algebra.IsPushout L E A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) := Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW
  refine ⟨fun a ↦ ?_, ?_, ?_⟩
  · change Algebra.IsPushout.equiv L E A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) (tsze2TensorEquiv L A (inl a)) = _
    rw [tsze2TensorEquiv_apply, map_add, map_add, Algebra.IsPushout.equiv_tmul,
      Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul]
    simp only [fst_inl, snd_inl, Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero, add_zero, map_one, one_mul]
    rfl
  · change Algebra.IsPushout.equiv L E A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) (tsze2TensorEquiv L A (inr (1, 0))) = _
    rw [tsze2TensorEquiv_apply, map_add, map_add, Algebra.IsPushout.equiv_tmul,
      Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul]
    simp only [fst_inr, snd_inr, map_zero, mul_zero, zero_add, add_zero, map_one, mul_one]
    rfl
  · change Algebra.IsPushout.equiv L E A Γ(X₁₂, π₁₂ ⁻¹ᵁ W) (tsze2TensorEquiv L A (inr (0, 1))) = _
    rw [tsze2TensorEquiv_apply, map_add, map_add, Algebra.IsPushout.equiv_tmul,
      Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul]
    simp only [fst_inr, snd_inr, map_zero, mul_zero, zero_add, add_zero, map_one, mul_one]
    rfl

private lemma appLE_incl2_comp_sec12 {L : Type u} [Field L] (B : AbelianVariety L) {W : B.toScheme.Opens} (hW : IsAffineOpen W) (hle : W ≤ dualIncl2 L B ⁻¹ᵁ (dualProj2 L B ⁻¹ᵁ W)) :
    ((dualIncl2 L B).appLE (dualProj2 L B ⁻¹ᵁ W) W hle).hom.comp (sec12Equiv L B hW).toRingHom = (TrivSqZeroExt.fstHom ℤ Γ(B.toScheme, W) (Γ(B.toScheme, W) × Γ(B.toScheme, W))).toRingHom := by
  let _ : (dualBase2 L ⊗ B.toOver).left.Over (Spec (.of (TrivSqZeroExt L (L × L)))) := ⟨(fst (dualBase2 L) B.toOver).left⟩
  let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  have hsec : dualIncl2 L B ≫ dualProj2 L B = 𝟙 B.toScheme := by rw [Category.assoc, ← Over.comp_left, whiskerRight_snd, ← leftUnitor_hom B.toOver, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hov : dualIncl2 L B ≫ ((dualBase2 L ⊗ B.toOver).left ↘ Spec (.of (TrivSqZeroExt L (L × L)))) = (B.toScheme ↘ Spec (.of L)) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L (L × L)).toRingHom) := by
    change dualIncl2 L B ≫ (fst (dualBase2 L) B.toOver).left = B.toOver.hom ≫ _
    rw [Category.assoc, ← Over.comp_left, whiskerRight_fst, Over.comp_left]
    have hw : ((λ_ B.toOver).inv ≫ fst (𝟙_ (Over (Spec (.of L)))) B.toOver).left = B.toOver.hom := by simp
    rw [← Category.assoc, ← Over.comp_left, hw]; rfl
  refine tsze2_ringHom_ext (fun a ↦ ?_) ?_ ?_
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, fstHom_apply, fst_inl, (sec12Equiv_spec L B hW).1]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.appLE_eq_app (dualProj2 L B), Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_eq_id_of_eq_id hsec]; rfl
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, (sec12Equiv_spec L B hW).2.1,
      Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    have happ := @app_baseRing_of_comp_specMap L (TrivSqZeroExt L (L × L)) _ _ B.toScheme (dualBase2 L ⊗ B.toOver).left _ _
      (dualIncl2 L B) (TrivSqZeroExt.fstHom L L (L × L)).toRingHom hov (dualProj2 L B ⁻¹ᵁ W) (inr (1, 0))
    rw [happ, show (TrivSqZeroExt.fstHom L L (L × L)).toRingHom (inr (1, 0)) = 0 from rfl, map_zero, map_zero]; simp
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, (sec12Equiv_spec L B hW).2.2,
      Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    have happ := @app_baseRing_of_comp_specMap L (TrivSqZeroExt L (L × L)) _ _ B.toScheme (dualBase2 L ⊗ B.toOver).left _ _
      (dualIncl2 L B) (TrivSqZeroExt.fstHom L L (L × L)).toRingHom hov (dualProj2 L B ⁻¹ᵁ W) (inr (0, 1))
    rw [happ, show (TrivSqZeroExt.fstHom L L (L × L)).toRingHom (inr (0, 1)) = 0 from rfl, map_zero, map_zero]; simp

private lemma appLE_evalSqZeroMap_comp_sec12 {L : Type u} [Field L] (B : AbelianVariety L) (f : L × L →ₗ[L] L) {W : B.toScheme.Opens} (hW : IsAffineOpen W)
    (hle : dualNumberDeformationProj L B.toScheme ⁻¹ᵁ W ≤ evalSqZeroMap B f ⁻¹ᵁ (dualProj2 L B ⁻¹ᵁ W)) :
    let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
    let β := ((B.toScheme.baseRingToStructurePresheaf L).app (op W)).hom
    ((evalSqZeroMap B f).appLE (dualProj2 L B ⁻¹ᵁ W) (dualNumberDeformationProj L B.toScheme ⁻¹ᵁ W) hle).hom.comp (sec12Equiv L B hW).toRingHom =
      (dualNumberToSections L B.toScheme W).comp ({ toFun := fun x ↦ inl x.fst + inr (β (f (1, 0)) * x.snd.1 + β (f (0, 1)) * x.snd.2), map_one' := by simp, map_mul' := fun _ _ ↦ TrivSqZeroExt.ext (by simp) (by simp; ring), map_zero' := by simp, map_add' := fun _ _ ↦ TrivSqZeroExt.ext (by simp) (by simp; ring) } : TrivSqZeroExt Γ(B.toScheme, W) (Γ(B.toScheme, W) × Γ(B.toScheme, W)) →+* (Γ(B.toScheme, W))[ε]) := by
  let _ : (dualBase2 L ⊗ B.toOver).left.Over (Spec (.of (TrivSqZeroExt L (L × L)))) := ⟨(fst (dualBase2 L) B.toOver).left⟩
  let _ := dualNumberOver L B.toScheme; let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  have hov : evalSqZeroMap B f ≫ ((dualBase2 L ⊗ B.toOver).left ↘ Spec (.of (TrivSqZeroExt L (L × L)))) = (dualNumberDeformationScheme L B.toScheme ↘ Spec (.of L[ε])) ≫ Spec.map (CommRingCat.ofHom (evalSqZero f).toRingHom) := by
    change (dualIso L B).hom ≫ (evalSqZeroOver f ▷ B.toOver).left ≫ (fst (dualBase2 L) B.toOver).left = dualNumberDeformationOver L B.toScheme ≫ _
    rw [← Over.comp_left, whiskerRight_fst, Over.comp_left, ← Category.assoc]
    exact congrArg (· ≫ (evalSqZeroOver f).left) (pullbackSymmetry_hom_comp_fst B.toOver.hom (dualBase L).hom)
  have hbase (e : TrivSqZeroExt L (L × L)) (c : L) (hc : evalSqZero f e = c • ε) :
      ((dualNumberDeformationScheme L B.toScheme).presheaf.map (homOfLE hle).op).hom (((evalSqZeroMap B f).app (dualProj2 L B ⁻¹ᵁ W)).hom ((((dualBase2 L ⊗ B.toOver).left.baseRingToStructurePresheaf (TrivSqZeroExt L (L × L))).app (op (dualProj2 L B ⁻¹ᵁ W))).hom e)) = dualNumberToSections L B.toScheme W (inr (((B.toScheme.baseRingToStructurePresheaf L).app (op W)).hom c)) := by
    have happ := @app_baseRing_of_comp_specMap L[ε] (TrivSqZeroExt L (L × L)) _ _
      (dualNumberDeformationScheme L B.toScheme) (dualBase2 L ⊗ B.toOver).left _ _
      (evalSqZeroMap B f) (evalSqZero f).toRingHom hov (dualProj2 L B ⁻¹ᵁ W) e
    rw [happ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc]
    have hnat := ConcreteCategory.congr_hom ((dualNumberDeformationScheme L B.toScheme).baseRingToStructurePresheaf L[ε] |>.naturality (homOfLE hle).op) (c • ε)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] at hnat
    rw [← hnat, show (c • ε : L[ε]) = algebraMap L L[ε] c * ε from by rw [Algebra.smul_def, algebraMap_eq_inl, inl_mul_eq_smul], map_mul, show inr (((B.toScheme.baseRingToStructurePresheaf L).app (op W)).hom c) = inl (((B.toScheme.baseRingToStructurePresheaf L).app (op W)).hom c) * ε from by ext <;> simp, map_mul, dualNumberToSections_inl, dualNumberToSections_eps]
    congr 1; exact (@app_baseRing_of_comp_specMap L[ε] L _ _ (dualNumberDeformationScheme L B.toScheme) B.toScheme _ _
      (dualNumberDeformationProj L B.toScheme) (algebraMap L L[ε])
      (IsPullback.of_hasPullback B.toOver.hom (dualBase L).hom).w W c).symm
  refine tsze2_ringHom_ext (fun a ↦ ?_) ?_ ?_
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_inl, snd_inl, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, inr_zero, dualNumberToSections_inl, (sec12Equiv_spec L B hW).1]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.appLE_eq_app (dualProj2 L B), Scheme.Hom.appLE_comp_appLE]
    erw [Scheme.Hom.congr_appLE _ (evalSqZeroMap_comp_proj B f) W _ _ le_rfl]
    rw [Scheme.Hom.appLE_eq_app]; rfl
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_inr, fst_inr, inl_zero, zero_add, add_zero, mul_one, mul_zero, (sec12Equiv_spec L B hW).2.1]
    exact hbase (inr (1, 0)) (f (1, 0)) (by ext <;> simp [evalSqZero])
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_inr, fst_inr, inl_zero, zero_add, mul_one, mul_zero, (sec12Equiv_spec L B hW).2.2]
    exact hbase (inr (0, 1)) (f (0, 1)) (by ext <;> simp [evalSqZero])

lemma dualNumberPicKerToH1_sqZeroAdd {L : Type u} [Field L] (B : AbelianVariety L) [B.toScheme.IsSeparated] (K₁₂ : InvertibleSheaf (dualBase2 L ⊗ B.toOver).left)
    (hK₁₂ : LineBundleClass.pullback (dualIncl2 L B) (LineBundleClass.mk K₁₂) = 1) :
    let mk_pt (f : L × L →ₗ[L] L) : (LineBundleClass.pullbackHom (dualNumberIncl L B.toScheme)).ker :=
      ⟨LineBundleClass.pullback (evalSqZeroMap B f) (LineBundleClass.mk K₁₂), by rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, dualIncl_comp_evalSqZeroMap, hK₁₂]⟩
    dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt (LinearMap.fst L L L + LinearMap.snd L L L))) =
      dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt (LinearMap.fst L L L))) + dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt (LinearMap.snd L L L))) := by
  intro mk_pt; let X₁₂ := (dualBase2 L ⊗ B.toOver).left; let π₁₂ := dualProj2 L B; let ι₁₂ := dualIncl2 L B
  let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  have hsec : ι₁₂ ≫ π₁₂ = 𝟙 B.toScheme := by rw [Category.assoc, ← Over.comp_left, whiskerRight_snd, ← leftUnitor_hom B.toOver, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hle2 (W : B.toScheme.Opens) : W ≤ ι₁₂ ⁻¹ᵁ (π₁₂ ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, hsec]; rfl
  have : IsAffine (dualBase2 L).left := isAffine_Spec _
  have : IsAffineHom (dualBase2 L).hom := isAffineHom_of_isAffine _; have : IsAffineHom π₁₂ := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (dualBase2 L).hom B.toOver.hom) inferInstance
  obtain ⟨eα₀⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [LineBundleClass.pullback_mk] at hK₁₂); let α₀ : (𝟙_ B.toScheme.Modules) ≅ (Scheme.Modules.pullback ι₁₂).obj K₁₂.obj := eα₀.symm
  have hu12 : ∀ i : B.toScheme.affineOpens, ∃ u : SheafOfModules.unit (π₁₂ ⁻¹ᵁ i.1).toScheme.ringCatSheaf ≅ K₁₂.obj.restrict (π₁₂ ⁻¹ᵁ i.1).ι,
      ι₁₂.pullbackSectionsLE K₁₂.obj (π₁₂ ⁻¹ᵁ i.1) i.1 (hle2 i.1) (frameSection K₁₂.obj u) = α₀.hom.app i.1 (unitOne B.toScheme i.1) := fun i ↦ by
    let W := π₁₂ ⁻¹ᵁ i.1; have : IsAffine W.toScheme := i.2.preimage π₁₂; have : IsAffine i.1.toScheme := i.2
    let ιU : i.1.toScheme ⟶ W.toScheme := ι₁₂.resLE W i.1 (hle2 i.1); let πU : W.toScheme ⟶ i.1.toScheme := π₁₂ ∣_ i.1
    have hιπU : ιU ≫ πU = 𝟙 i.1.toScheme := by rw [← cancel_mono i.1.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc, hsec, Category.id_comp, Category.comp_id]
    let ψW := (sec12Equiv L B i.2).trans (RingEquiv.ofBijective W.topIso.inv.hom (ConcreteCategory.bijective_of_isIso W.topIso.inv))
    let ψU := RingEquiv.ofBijective i.1.topIso.inv.hom (ConcreteCategory.bijective_of_isIso i.1.topIso.inv)
    have hcomm : ιU.appTop.hom.comp ψW.toRingHom = ψU.toRingHom.comp (TrivSqZeroExt.fstHom ℤ _ _).toRingHom := RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ψW, ψU, RingEquiv.trans_apply, RingEquiv.coe_ofBijective, Scheme.Hom.appTop]
      rw [Scheme.Hom.resLE_app_top]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.inv_hom_id_apply]
      exact congrArg i.1.topIso.inv.hom (RingHom.congr_fun (appLE_incl2_comp_sec12 B i.2 (hle2 i.1)) x)
    have hsq : (RingHom.ker ιU.appTop.hom) ^ 2 = ⊥ := le_bot_iff.mp <| pow_two (RingHom.ker ιU.appTop.hom) ▸ Ideal.mul_le.mpr fun a ha b hb ↦ by
      have ha0 : (ψW.symm a).fst = 0 := by
        have h := congrArg ψU.symm (RingHom.mem_ker.mp ha)
        rw [← ψW.apply_symm_apply a] at h
        change ψU.symm ((ιU.appTop.hom.comp ψW.toRingHom) (ψW.symm a)) = _ at h
        rw [hcomm, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ψU.symm_apply_apply] at h
        simpa using h
      have hb0 : (ψW.symm b).fst = 0 := by
        have h := congrArg ψU.symm (RingHom.mem_ker.mp hb)
        rw [← ψW.apply_symm_apply b] at h
        change ψU.symm ((ιU.appTop.hom.comp ψW.toRingHom) (ψW.symm b)) = _ at h
        rw [hcomm, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ψU.symm_apply_apply] at h
        simpa using h
      rw [Ideal.mem_bot, ← ψW.symm.map_eq_zero_iff, map_mul]; ext <;> simp [ha0, hb0]
    let LW : InvertibleSheaf W.toScheme := (InvertibleSheaf.pullback W.ι).obj K₁₂
    have hLW1 : LineBundleClass.pullback ιU (LineBundleClass.mk LW) = 1 := by rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, Scheme.Hom.resLE_comp_ι, ← LineBundleClass.pullback_comp, hK₁₂, LineBundleClass.pullback_one]
    have hfree : Module.Free Γ(W.toScheme, ⊤) (LineBundleClass.equivPicOfIsAffine W.toScheme (LineBundleClass.mk LW)) :=
      module_free_of_sqZero ιU.appTop.hom πU.appTop.hom (by rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hιπU, Scheme.Hom.id_appTop]; rfl) hsq _
        (by rw [CommRing.Pic.mk_eq_iff.mpr ⟨LinearEquiv.refl _ _⟩, ← LineBundleClass.equivPicOfIsAffine_pullback, hLW1, map_one])
    obtain ⟨e0⟩ := LineBundleClass.mk_eq_one_iff.mp ((LineBundleClass.equivPicOfIsAffine W.toScheme).injective (by rw [map_one]; exact (CommRing.Pic.mk_eq_iff.mpr ⟨LinearEquiv.refl _ _⟩).symm.trans (CommRing.Pic.mk_eq_one_iff_free.mpr hfree)))
    let u0 : SheafOfModules.unit (π₁₂ ⁻¹ᵁ i.1).toScheme.ringCatSheaf ≅ K₁₂.obj.restrict (π₁₂ ⁻¹ᵁ i.1).ι :=
      e0.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm.app K₁₂.obj
    obtain ⟨r, hr, -⟩ := existsUnique_unit_smul_frameSection ((Scheme.Modules.pullback ι₁₂).obj K₁₂.obj) (pullbackUnitIso ι₁₂ K₁₂.obj (hle2 i.1) u0) (𝟙 i.1) (α₀.hom.app i.1 (unitOne B.toScheme i.1)) (bijective_smul_iso_one α₀ i.1)
    rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hr
    let liftR : Γ(X₁₂, W)ˣ := Units.map ((sec12Equiv L B i.2).toRingHom.toMonoidHom.comp
      (algebraMap Γ(B.toScheme, i.1) (TrivSqZeroExt Γ(B.toScheme, i.1) (Γ(B.toScheme, i.1) × Γ(B.toScheme, i.1))) : _ →* _)) r
    have h_incl : (ι₁₂.appLE W i.1 (hle2 i.1)).hom (liftR : Γ(X₁₂, W)) = (r : Γ(B.toScheme, i.1)) :=
      RingHom.congr_fun (appLE_incl2_comp_sec12 B i.2 (hle2 i.1)) (inl (r : Γ(B.toScheme, i.1)))
    refine ⟨unitSmulIso W liftR ≪≫ u0, ?_⟩; rw [frameSection_unitSmulIso K₁₂.obj u0 liftR, map_smulₛₗ, h_incl, pullbackSectionsLE_frameSection ι₁₂ K₁₂.obj (hle2 i.1) u0]; exact hr
  choose u12 hu12 using hu12
  let L_f (f : L × L →ₗ[L] L) : InvertibleSheaf (dualNumberDeformationScheme L B.toScheme) :=
    ⟨(Scheme.Modules.pullback (evalSqZeroMap B f)).obj K₁₂.obj, ((InvertibleSheaf.pullback (evalSqZeroMap B f)).obj K₁₂).property⟩
  let hι (f : L × L →ₗ[L] L) : ι₁₂ = dualNumberIncl L B.toScheme ≫ evalSqZeroMap B f := (dualIncl_comp_evalSqZeroMap B f).symm
  let α_f (f : L × L →ₗ[L] L) :=
    α₀ ≪≫ ((Scheme.Modules.pullbackCongr (hι f)).app K₁₂.obj) ≪≫ ((Scheme.Modules.pullbackComp (dualNumberIncl L B.toScheme) (evalSqZeroMap B f)).app K₁₂.obj).symm
  have hpre_f (f : L × L →ₗ[L] L) (W : B.toScheme.Opens) : preU L B.toScheme W ≤ evalSqZeroMap B f ⁻¹ᵁ (π₁₂ ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, evalSqZeroMap_comp_proj]; exact le_rfl
  let F_f (f : L × L →ₗ[L] L) : NormalizedFrame L B.toScheme (L_f f) (α_f f) :=
    { triv := fun i ↦ pullbackUnitIso (evalSqZeroMap B f) K₁₂.obj (hpre_f f i.1) (u12 i)
      hnorm := fun i ↦ by
        change (dualNumberIncl L B.toScheme).pullbackSectionsLE ((Scheme.Modules.pullback (evalSqZeroMap B f)).obj K₁₂.obj) (preU L B.toScheme i.1) i.1 (le_preimage_preU L B.toScheme i.1) (frameSection ((Scheme.Modules.pullback (evalSqZeroMap B f)).obj K₁₂.obj) (pullbackUnitIso (evalSqZeroMap B f) K₁₂.obj (hpre_f f i.1) (u12 i))) = _
        rw [← pullbackSectionsLE_frameSection (evalSqZeroMap B f) K₁₂.obj (hpre_f f i.1) (u12 i),
          ← Scheme.Hom.pullbackSectionsLE_comp (evalSqZeroMap B f) K₁₂.obj (π₁₂ ⁻¹ᵁ i.1) (dualNumberIncl L B.toScheme) (preU L B.toScheme i.1) (hpre_f f i.1) (le_preimage_preU L B.toScheme i.1)]
        have hcongr := Scheme.Hom.pullbackSectionsLE_congr ι₁₂ K₁₂.obj (π₁₂ ⁻¹ᵁ i.1) i.1 (hle2 i.1)
          (hι f) (frameSection K₁₂.obj (u12 i))
        rw [hu12 i] at hcongr
        refine (congrArg (((Scheme.Modules.pullbackComp (dualNumberIncl L B.toScheme)
          (evalSqZeroMap B f)).inv.app K₁₂.obj).app i.1) hcongr.symm).trans ?_
        have h_hom : (α_f f).hom = α₀.hom ≫ ((Scheme.Modules.pullbackCongr (hι f)).hom.app K₁₂.obj) ≫
            ((Scheme.Modules.pullbackComp (dualNumberIncl L B.toScheme) (evalSqZeroMap B f)).inv.app K₁₂.obj) :=
          (Iso.trans_hom α₀ _).trans (congrArg (α₀.hom ≫ ·)
            ((Iso.trans_hom _ _).trans (congrArg₂ (· ≫ ·) (Iso.app_hom _ _) ((Iso.symm_hom _).trans (Iso.app_inv _ _)))))
        have h_app {X Y Z : B.toScheme.Modules} (p : X ⟶ Y) (q : Y ⟶ Z) (s : X.presheaf.obj (op i.1)) :
            ((p ≫ q).app i.1) s = (q.app i.1) ((p.app i.1) s) := rfl
        have ha1 := h_app α₀.hom (((Scheme.Modules.pullbackCongr (hι f)).hom.app K₁₂.obj) ≫ ((Scheme.Modules.pullbackComp (dualNumberIncl L B.toScheme) (evalSqZeroMap B f)).inv.app K₁₂.obj)) (unitOne B.toScheme i.1)
        have ha2 := h_app ((Scheme.Modules.pullbackCongr (hι f)).hom.app K₁₂.obj) ((Scheme.Modules.pullbackComp (dualNumberIncl L B.toScheme) (evalSqZeroMap B f)).inv.app K₁₂.obj) ((α₀.hom.app i.1) (unitOne B.toScheme i.1))
        rw [h_hom, ha1]
        exact ha2.symm }
  let u12_ex (k : Fin 2 → B.toScheme.affineOpens) :=
    existsUnique_unit_smul_frameSection K₁₂.obj (u12 (k 0)) (homOfLE (π₁₂.preimage_mono (Pi.π (fun j ↦ coverU B.toScheme (k j)) 0).le))
      (K₁₂.obj.presheaf.map (homOfLE (π₁₂.preimage_mono (Pi.π (fun j ↦ coverU B.toScheme (k j)) 1).le)).op (frameSection K₁₂.obj (u12 (k 1))))
      (bijective_smul_frameSection K₁₂.obj (u12 (k 1)) (homOfLE (π₁₂.preimage_mono (Pi.π (fun j ↦ coverU B.toScheme (k j)) 1).le)))
  let u12_tr (k : Fin 2 → B.toScheme.affineOpens) : Γ(X₁₂, π₁₂ ⁻¹ᵁ cechOpen B.toScheme k)ˣ := (u12_ex k).choose
  have hu12_spec (k : Fin 2 → B.toScheme.affineOpens) := (u12_ex k).choose_spec.1
  have hu12_incl (k : Fin 2 → B.toScheme.affineOpens) : ((dualIncl2 L B).appLE (π₁₂ ⁻¹ᵁ cechOpen B.toScheme k) (cechOpen B.toScheme k) (hle2 _)).hom (u12_tr k : Γ(X₁₂, π₁₂ ⁻¹ᵁ cechOpen B.toScheme k)) = 1 := by
    have hp := congrArg (ι₁₂.pullbackSectionsLE K₁₂.obj (π₁₂ ⁻¹ᵁ cechOpen B.toScheme k) (cechOpen B.toScheme k) (hle2 _)) (hu12_spec k)
    have hnorm_res {a : B.toScheme.affineOpens} (pa : cechOpen B.toScheme k ⟶ a.1) : ι₁₂.pullbackSectionsLE K₁₂.obj (π₁₂ ⁻¹ᵁ cechOpen B.toScheme k) (cechOpen B.toScheme k) (hle2 _) (K₁₂.obj.presheaf.map (homOfLE (π₁₂.preimage_mono pa.le)).op (frameSection K₁₂.obj (u12 a))) = α₀.hom.app (cechOpen B.toScheme k) (unitOne B.toScheme _) := by
      have hle_a : cechOpen B.toScheme k ≤ ι₁₂ ⁻¹ᵁ (π₁₂ ⁻¹ᵁ a.1) := (hle2 _).trans (ι₁₂.preimage_mono (π₁₂.preimage_mono pa.le))
      rw [Scheme.Hom.pullbackSectionsLE_map ι₁₂ K₁₂.obj (i := homOfLE (π₁₂.preimage_mono pa.le)) (hV' := hle2 _), ← Scheme.Hom.pullbackSectionsLE_map ι₁₂ K₁₂.obj (i := 𝟙 _) (hV' := hle_a), op_id, K₁₂.obj.presheaf.map_id, ConcreteCategory.id_apply]
      have hpres : ι₁₂.pullbackSectionsLE K₁₂.obj (π₁₂ ⁻¹ᵁ a.1) (cechOpen B.toScheme k) hle_a (frameSection K₁₂.obj (u12 a)) =
          ((Scheme.Modules.pullback ι₁₂).obj K₁₂.obj).presheaf.map pa.op
            (ι₁₂.pullbackSectionsLE K₁₂.obj (π₁₂ ⁻¹ᵁ a.1) a.1 (hle2 a.1) (frameSection K₁₂.obj (u12 a))) :=
        (Scheme.Hom.presheaf_map_pullbackSectionsLE ι₁₂ K₁₂.obj (π₁₂ ⁻¹ᵁ a.1) a.1 (hle2 a.1) pa (frameSection K₁₂.obj (u12 a))).symm
      rw [hpres, hu12 a]; have hnat := (α₀.hom.mapPresheaf.naturality_apply pa.op (unitOne B.toScheme a.1)).symm; change _ = α₀.hom.app (cechOpen B.toScheme k) (B.toScheme.presheaf.map pa.op 1) at hnat; rwa [map_one] at hnat
      exact hle_a
    rw [map_smulₛₗ, hnorm_res (Pi.π _ 0), hnorm_res (Pi.π _ 1)] at hp; exact (bijective_smul_iso_one α₀ _).1 (hp.trans (one_smul _ _).symm)
  have htr (f : L × L →ₗ[L] L) (k : Fin 2 → B.toScheme.affineOpens) :
      Units.map ((evalSqZeroMap B f).appLE (π₁₂ ⁻¹ᵁ cechOpen B.toScheme k) (preU L B.toScheme (cechOpen B.toScheme k)) (hpre_f f _)).hom.toMonoidHom (u12_tr k) =
        cechTransitionUnit (F_f f) (Pi.π (fun j ↦ coverU B.toScheme (k j)) 0) (Pi.π (fun j ↦ coverU B.toScheme (k j)) 1) := by
    refine cechTransitionUnit_unique (F_f f) _ _ _ ?_
    have hpm {a : B.toScheme.affineOpens} (pa : cechOpen B.toScheme k ⟶ a.1) : (L_f f).obj.presheaf.map (preMap L B.toScheme pa).op (frameSection (L_f f).obj ((F_f f).triv a)) = (evalSqZeroMap B f).pullbackSectionsLE K₁₂.obj _ _ (hpre_f f _) (K₁₂.obj.presheaf.map (homOfLE (π₁₂.preimage_mono pa.le)).op (frameSection K₁₂.obj (u12 a))) := by
      have h1 := congrArg (((Scheme.Modules.pullback (evalSqZeroMap B f)).obj K₁₂.obj).presheaf.map (preMap L B.toScheme pa).op) (pullbackSectionsLE_frameSection (evalSqZeroMap B f) K₁₂.obj (hpre_f f a.1) (u12 a))
      change (((Scheme.Modules.pullback (evalSqZeroMap B f)).obj K₁₂.obj).presheaf.map (preMap L B.toScheme pa).op) (frameSection ((Scheme.Modules.pullback (evalSqZeroMap B f)).obj K₁₂.obj) (pullbackUnitIso (evalSqZeroMap B f) K₁₂.obj (hpre_f f a.1) (u12 a))) = _
      rw [← h1]
      have hpres := Scheme.Hom.presheaf_map_pullbackSectionsLE (evalSqZeroMap B f) K₁₂.obj (π₁₂ ⁻¹ᵁ a.1)
        (preU L B.toScheme a.1) (hpre_f f a.1) (preMap L B.toScheme pa) (frameSection K₁₂.obj (u12 a))
      exact hpres.trans (Scheme.Hom.pullbackSectionsLE_map (evalSqZeroMap B f) K₁₂.obj _ _ _ (homOfLE (π₁₂.preimage_mono pa.le)) (hpre_f f _) (frameSection K₁₂.obj (u12 a))).symm
    rw [hpm (Pi.π _ 0), hpm (Pi.π _ 1)]; have hsp := congrArg ((evalSqZeroMap B f).pullbackSectionsLE K₁₂.obj _ _ (hpre_f f _)) (hu12_spec k); rwa [map_smulₛₗ] at hsp
  have heq_f (f : L × L →ₗ[L] L) : dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt f)) =
      (Scheme.Modules.homologyCechComplexLinearEquiv (coverU B.toScheme) (hU_cech B.toScheme) (hcoverU B.toScheme) (SheafOfModules.unit B.toScheme.ringCatSheaf) 1)
        (((cechComplexFunctor (coverU B.toScheme)).obj (unitBasePresheaf L B.toScheme)).homologyπ 1 (cech1Cocycle (F_f f))) :=
    dualNumberPicKerToH1Fun_eq_of_frame (by change LineBundleClass.mk ((InvertibleSheaf.pullback (evalSqZeroMap B f)).obj K₁₂) = _; rw [← LineBundleClass.pullback_mk]; rfl) (F_f f)
  change dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt _)) = dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt _)) + dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (mk_pt _))
  rw [heq_f _, heq_f _, heq_f _, ← map_add, ← map_add]; congr 2
  refine (ModuleCat.mono_iff_injective (((cechComplexFunctor (coverU B.toScheme)).obj (unitBasePresheaf L B.toScheme)).iCycles 1)).mp inferInstance (cech_ext L B.toScheme fun k ↦ ?_)
  dsimp only [cech1Cocycle]
  rw [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech, map_add, pi_mkCech, pi_mkCech]
  let w := (sec12Equiv L B (isAffineOpen_cechOpen B.toScheme k)).symm (u12_tr k : Γ(X₁₂, π₁₂ ⁻¹ᵁ cechOpen B.toScheme k))
  have hw : sec12Equiv L B (isAffineOpen_cechOpen B.toScheme k) w = u12_tr k := (sec12Equiv L B (isAffineOpen_cechOpen B.toScheme k)).apply_symm_apply _
  have hwfst : w.fst = 1 := by
    have h1 := congrArg ((dualIncl2 L B).appLE (π₁₂ ⁻¹ᵁ cechOpen B.toScheme k) (cechOpen B.toScheme k) (hle2 _)).hom hw
    have h2 := RingHom.congr_fun (appLE_incl2_comp_sec12 B (isAffineOpen_cechOpen B.toScheme k) (hle2 _)) w
    exact h2.symm.trans (h1.trans (hu12_incl k))
  have hcoord (f : L × L →ₗ[L] L) : cechCocycleEntry (F_f f) k =
      ((B.toScheme.baseRingToStructurePresheaf L).app (op (cechOpen B.toScheme k))).hom (f (1, 0)) * w.snd.1 +
      ((B.toScheme.baseRingToStructurePresheaf L).app (op (cechOpen B.toScheme k))).hom (f (0, 1)) * w.snd.2 := by
    dsimp only [cechCocycleEntry]; rw [← htr f k]; refine dualNumberSectionCoord_eq_of_eq L B.toScheme (isAffineOpen_cechOpen B.toScheme k) _ _ ?_
    have hs := RingHom.congr_fun (appLE_evalSqZeroMap_comp_sec12 B f (isAffineOpen_cechOpen B.toScheme k) (hpre_f f _)) w
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hw] at hs
    change _ = ((evalSqZeroMap B f).appLE (dualProj2 L B ⁻¹ᵁ cechOpen B.toScheme k) (preU L B.toScheme (cechOpen B.toScheme k)) (hpre_f f _)).hom (u12_tr k : Γ(X₁₂, π₁₂ ⁻¹ᵁ cechOpen B.toScheme k))
    rw [hs]; congr 1; ext
    · simp only [coe_dualNumberUnit, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, hwfst]
    · simp only [coe_dualNumberUnit, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  simp only [hcoord, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]; rfl

end Lib.HilbertModularForms.Geometry.Crystalline
