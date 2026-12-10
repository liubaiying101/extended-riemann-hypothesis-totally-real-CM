module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalPuncturedBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PullbackTrivAlong
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorMulEval
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Tensor-Power Arithmetic for `pullbackPowUnitIso` and `FormalTateHodgeTriv.trivPow`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.HasseOdd
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section MonoidalTrivPow

/-- `FormalTateHodgeTriv.trivPow` agrees with `pullbackPowUnitIso` for every weight `k : ℕ`. -/
theorem formalTateTrivPow_eq_pullbackPowUnitIso {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T} (D : FormalTateHodgeTriv ω T I) (k : ℕ) :
    eqToHom (InvertibleSheaf.pullback_obj_obj D.ι (TauCeti.tensorPow ω k)).symm ≫
        ((ObjectProperty.ι _).mapIso (D.trivPow k) ≪≫
          InvertibleSheaf.trivialObjIsoUnit _).hom =
      (pullbackPowUnitIso D.ι D.triv k).hom := by
  let Z := (formalPuncturedSpec T I).toScheme
  let u := InvertibleSheaf.trivialIsoTensorUnit Z
  have htriv_unit : ∀ n : ℕ,
      (D.trivPow n).hom ≫ u.hom =
        (mapTensorPowIso (InvertibleSheaf.pullback D.ι) ω n).hom ≫
          (TauCeti.tensorPowMapIso (D.triv ≪≫ u) n).hom ≫
          (TauCeti.tensorPowUnitIso n).hom := fun n ↦ by
    dsimp only [FormalTateHodgeTriv.trivPow, FormalTateHodgeTriv.tensorPowTrivialIso, u, Z]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    congr 1
    rw [← Category.assoc]
    congr 1
    simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp, Iso.trans_hom]
  have hobj : ∀ n : ℕ,
      ((ObjectProperty.ι _).mapIso (D.trivPow n) ≪≫ InvertibleSheaf.trivialObjIsoUnit Z).hom =
        (SheafOfModules.isInvertible Z).ι.map ((D.trivPow n).hom ≫ u.hom) := fun n ↦ by
    simp [u, Z, InvertibleSheaf.trivialIsoTensorUnit_hom_hom]
  induction k with
  | zero =>
    rw [hobj 0, htriv_unit 0, pullbackPowUnitIso_zero_hom]
    simp only [mapTensorPowIso, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero,
      TauCeti.tensorPowUnitIso_zero, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
      Iso.refl_hom, Category.comp_id, Functor.map_comp]
    have hη : (SheafOfModules.isInvertible Z).ι.map
        (Functor.OplaxMonoidal.η (InvertibleSheaf.pullback D.ι)) =
        eqToHom (InvertibleSheaf.pullback_obj_obj D.ι (𝟙_ _)) ≫ (pullbackObjUnitIso D.ι).hom :=
      InvertibleSheaf.pullback_η_hom D.ι
    rw [eqToIso.hom, eqToHom_refl, (SheafOfModules.isInvertible Z).ι.map_id, Category.id_comp,
      eqToIso.hom, eqToHom_refl, (SheafOfModules.isInvertible Z).ι.map_id, Category.comp_id, hη,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_refl, (pullback D.ι).map_id,
      Category.id_comp]
  | succ k ih =>
    rw [hobj (k + 1), htriv_unit (k + 1), pullbackPowUnitIso_succ_hom, ← ih, hobj k, htriv_unit k]
    simp only [mapTensorPowIso, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
      TauCeti.tensorPowUnitIso_succ, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      tensorIso_hom, Iso.refl_hom, Category.assoc]
    have hs : (pullback D.ι).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ω (k + 1)).trans
          ((TauCeti.tensorPow_succ ω.obj k).trans
            (congrArg (ω.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj ω k).symm)))) = 𝟙 _ :=
      (pullback D.ι).map_id _
    rw [hs, Category.id_comp]
    have hmid : (𝟙 _ ⊗ₘ (mapTensorPowIso (InvertibleSheaf.pullback D.ι) ω k).hom) ≫
        (eqToIso (TauCeti.tensorPow_succ ((InvertibleSheaf.pullback D.ι).obj ω) k).symm).hom ≫
        ((D.triv.hom ≫ u.hom) ⊗ₘ TauCeti.tensorPowMap (D.triv.hom ≫ u.hom) k) ≫
        (𝟙_ _ ◁ (TauCeti.tensorPowUnitIso k).hom) ≫
        (λ_ (𝟙_ _)).hom =
        ((D.triv.hom ≫ u.hom) ⊗ₘ
          ((mapTensorPowIso (InvertibleSheaf.pullback D.ι) ω k).hom ≫
            TauCeti.tensorPowMap (D.triv.hom ≫ u.hom) k ≫
            (TauCeti.tensorPowUnitIso k).hom)) ≫
        (λ_ (𝟙_ _)).hom := by
      rw [eqToIso.hom, eqToHom_refl, Category.id_comp, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id, Category.assoc]
    rw [eqToIso.hom, eqToHom_refl, Category.id_comp, ← leftUnitor_naturality, hmid]
    simp only [Functor.map_comp]
    have hδ : eqToHom (InvertibleSheaf.pullback_obj_obj D.ι (TauCeti.tensorPow ω (k + 1))).symm ≫
        (SheafOfModules.isInvertible Z).ι.map
          (Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback D.ι) ω (TauCeti.tensorPow ω k)) =
        Functor.OplaxMonoidal.δ (pullback D.ι) ω.obj (TauCeti.tensorPow ω k).obj ≫
          (eqToHom (InvertibleSheaf.pullback_obj_obj D.ι ω).symm ⊗ₘ
            eqToHom (InvertibleSheaf.pullback_obj_obj D.ι (TauCeti.tensorPow ω k)).symm) := by
      rw [ObjectProperty.ι_map, InvertibleSheaf.pullback_δ_hom D.ι ω (TauCeti.tensorPow ω k),
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, hδ, Category.assoc]
    congr 1
    change (_ ⊗ₘ _) ≫ ((_ ⊗ₘ _) ≫ _) = _
    rw [tensorHom_comp_tensorHom_assoc]
    rfl

theorem pullbackPowUnitIso_eqToHom {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (ι : Z ⟶ U') (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z)
    {a b : ℕ} (h : a = b) :
    (pullback ι).map (eqToIso (congrArg (fun k ↦ TauCeti.tensorPow ω k) h)).hom.hom ≫
        (pullbackPowUnitIso ι triv b).hom =
      (pullbackPowUnitIso ι triv a).hom := by
  subst h
  change (pullback ι).map (𝟙 _) ≫ _ = _
  rw [(pullback ι).map_id, Category.id_comp]

theorem pullbackPowUnitIso_tensorPowAddIso_inv {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (ι : Z ⟶ U') (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z)
    (a b : ℕ) :
    (pullback ι).map (Rationality.HodgeFrame.tensorPowAddIso ω a b).inv.hom ≫
        (pullbackPowUnitIso ι triv (a + b)).hom =
      Functor.OplaxMonoidal.δ (pullback ι) (TauCeti.tensorPow ω a).obj (TauCeti.tensorPow ω b).obj ≫
        ((pullbackPowUnitIso ι triv a).hom ⊗ₘ (pullbackPowUnitIso ι triv b).hom) ≫
        (λ_ (𝟙_ Z.Modules)).hom := by
  induction a with
  | zero =>
    have hadd : (Rationality.HodgeFrame.tensorPowAddIso ω 0 b).inv.hom =
        (λ_ (TauCeti.tensorPow ω b).obj).hom ≫
          (eqToIso (congrArg (TauCeti.tensorPow ω) (Nat.zero_add b).symm)).hom.hom := by
      simp [Rationality.HodgeFrame.tensorPowAddIso]
    rw [hadd, Functor.map_comp, Category.assoc, pullbackPowUnitIso_eqToHom ι triv (Nat.zero_add b).symm,
      pullbackPowUnitIso_zero_hom]
    have h0 : (pullback ι).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ω 0).trans (TauCeti.tensorPow_zero ω.obj))) = 𝟙 _ :=
      (pullback ι).map_id _
    rw [h0, Category.id_comp, ← pullback_η ι,
      show (Functor.OplaxMonoidal.η (pullback ι) ⊗ₘ (pullbackPowUnitIso ι triv b).hom) =
        (Functor.OplaxMonoidal.η (pullback ι) ▷ _) ≫ (𝟙 _ ⊗ₘ (pullbackPowUnitIso ι triv b).hom) from by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp],
      Category.assoc, id_tensorHom, leftUnitor_naturality,
      ← cancel_epi ((pullback ι).map (λ_ (TauCeti.tensorPow ω b).obj).inv)]
    have hlu := (Functor.OplaxMonoidal.left_unitality (pullback ι) (TauCeti.tensorPow ω b).obj).symm
    have hδ0 : Functor.OplaxMonoidal.δ (pullback ι) (TauCeti.tensorPow ω 0).obj
          (TauCeti.tensorPow ω b).obj =
        Functor.OplaxMonoidal.δ (pullback ι) (𝟙_ U'.Modules) (TauCeti.tensorPow ω b).obj := rfl
    simp only [← Category.assoc] at hlu ⊢
    rw [hδ0, hlu, Iso.inv_hom_id, Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id,
      (pullback ι).map_id, Category.id_comp]
  | succ a ih =>
    have hadd : (Rationality.HodgeFrame.tensorPowAddIso ω (a + 1) b).inv.hom =
        (α_ ω.obj (TauCeti.tensorPow ω a).obj (TauCeti.tensorPow ω b).obj).hom ≫
          (𝟙 ω.obj ⊗ₘ (Rationality.HodgeFrame.tensorPowAddIso ω a b).inv.hom) ≫
          (eqToIso (congrArg (TauCeti.tensorPow ω) (Nat.succ_add a b).symm)).hom.hom := by
      simp [Rationality.HodgeFrame.tensorPowAddIso]
    rw [hadd, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      pullbackPowUnitIso_eqToHom ι triv (Nat.succ_add a b).symm,
      pullbackPowUnitIso_succ_hom ι triv (a + b), pullbackPowUnitIso_succ_hom ι triv a]
    have hs1 : (pullback ι).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ω (a + b + 1)).trans
          ((TauCeti.tensorPow_succ ω.obj (a + b)).trans
            (congrArg (ω.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj ω (a + b)).symm)))) = 𝟙 _ :=
      (pullback ι).map_id _
    have hs2 : (pullback ι).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ω (a + 1)).trans
          ((TauCeti.tensorPow_succ ω.obj a).trans
            (congrArg (ω.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj ω a).symm)))) = 𝟙 _ :=
      (pullback ι).map_id _
    rw [hs1, Category.id_comp, hs2, Category.id_comp]
    let α := eqToHom (InvertibleSheaf.pullback_obj_obj ι ω).symm ≫
      ((SheafOfModules.isInvertible Z).ι.mapIso
        (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom
    let βa := (pullbackPowUnitIso ι triv a).hom
    let βb := (pullbackPowUnitIso ι triv b).hom
    have hnat := (Functor.OplaxMonoidal.δ_natural (pullback ι) (𝟙 ω.obj)
      (Rationality.HodgeFrame.tensorPowAddIso ω a b).inv.hom).symm
    rw [(pullback ι).map_id] at hnat
    rw [reassoc_of% hnat, tensorHom_comp_tensorHom_assoc, Category.id_comp, ih]
    have hassoc : (pullback ι).map
          (α_ ω.obj (TauCeti.tensorPow ω a).obj (TauCeti.tensorPow ω b).obj).hom ≫
          Functor.OplaxMonoidal.δ (pullback ι) ω.obj
            ((TauCeti.tensorPow ω a).obj ⊗ (TauCeti.tensorPow ω b).obj) ≫
          (𝟙 _ ⊗ₘ Functor.OplaxMonoidal.δ (pullback ι) (TauCeti.tensorPow ω a).obj
            (TauCeti.tensorPow ω b).obj) =
        Functor.OplaxMonoidal.δ (pullback ι) (ω.obj ⊗ (TauCeti.tensorPow ω a).obj)
            (TauCeti.tensorPow ω b).obj ≫
          (Functor.OplaxMonoidal.δ (pullback ι) ω.obj (TauCeti.tensorPow ω a).obj ⊗ₘ 𝟙 _) ≫
          (α_ _ _ _).hom := by
      have ha := Functor.OplaxMonoidal.associativity (pullback ι) ω.obj
        (TauCeti.tensorPow ω a).obj (TauCeti.tensorPow ω b).obj
      rw [← id_tensorHom, ← tensorHom_id] at ha
      exact ha.symm
    have hsplitL : (α ⊗ₘ
          (Functor.OplaxMonoidal.δ (pullback ι) (TauCeti.tensorPow ω a).obj
              (TauCeti.tensorPow ω b).obj ≫ (βa ⊗ₘ βb) ≫ (λ_ (𝟙_ Z.Modules)).hom)) =
        (𝟙 _ ⊗ₘ Functor.OplaxMonoidal.δ (pullback ι) (TauCeti.tensorPow ω a).obj
            (TauCeti.tensorPow ω b).obj) ≫
          (α ⊗ₘ (βa ⊗ₘ βb)) ≫ (𝟙 _ ⊗ₘ (λ_ (𝟙_ Z.Modules)).hom) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hsplitR : ((Functor.OplaxMonoidal.δ (pullback ι) ω.obj (TauCeti.tensorPow ω a).obj ≫
          (α ⊗ₘ βa) ≫ (λ_ (𝟙_ Z.Modules)).hom) ⊗ₘ βb) =
        (Functor.OplaxMonoidal.δ (pullback ι) ω.obj (TauCeti.tensorPow ω a).obj ⊗ₘ 𝟙 _) ≫
          ((α ⊗ₘ βa) ⊗ₘ βb) ≫ ((λ_ (𝟙_ Z.Modules)).hom ⊗ₘ 𝟙 _) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    change (pullback ι).map (α_ _ _ _).hom ≫ _ ≫ (α ⊗ₘ _) ≫ (λ_ _).hom =
      _ ≫ (_ ⊗ₘ βb) ≫ (λ_ _).hom
    have hδ1 : Functor.OplaxMonoidal.δ (pullback ι) ω.obj
          (TauCeti.tensorPow ω a ⊗ TauCeti.tensorPow ω b).obj =
        Functor.OplaxMonoidal.δ (pullback ι) ω.obj
          ((TauCeti.tensorPow ω a).obj ⊗ (TauCeti.tensorPow ω b).obj) := rfl
    have hδ2 : Functor.OplaxMonoidal.δ (pullback ι) (TauCeti.tensorPow ω (a + 1)).obj
          (TauCeti.tensorPow ω b).obj =
        Functor.OplaxMonoidal.δ (pullback ι) (ω.obj ⊗ (TauCeti.tensorPow ω a).obj)
          (TauCeti.tensorPow ω b).obj := rfl
    rw [hsplitL, hsplitR, hδ1, hδ2]
    simp only [Category.assoc]
    rw [reassoc_of% hassoc]
    congr 2
    rw [← associator_naturality_assoc α βa βb]
    congr 1
    rw [id_tensorHom, tensorHom_id]
    change (α_ (𝟙_ Z.Modules) (𝟙_ Z.Modules) (𝟙_ Z.Modules)).hom ≫
        𝟙_ Z.Modules ◁ (λ_ (𝟙_ Z.Modules)).hom ≫ (λ_ (𝟙_ Z.Modules)).hom =
      (λ_ (𝟙_ Z.Modules)).hom ▷ 𝟙_ Z.Modules ≫ (λ_ (𝟙_ Z.Modules)).hom
    rw [triangle_assoc, unitors_equal]

theorem pullbackPowUnitIso_tensorPowMulIso_inv {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (ι : Z ⟶ U') (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z)
    (m : ℕ)
    (triv_m : (InvertibleSheaf.pullback ι).obj (TauCeti.tensorPow ω m) ≅ InvertibleSheaf.trivial Z)
    (hm : eqToHom (InvertibleSheaf.pullback_obj_obj ι (TauCeti.tensorPow ω m)).symm ≫
        ((SheafOfModules.isInvertible Z).ι.mapIso
          (triv_m ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom =
      (pullbackPowUnitIso ι triv m).hom) (q : ℕ) :
    (pullback ι).map (Rationality.HodgeFrame.tensorPowMulIso ω m q).inv.hom ≫
        (pullbackPowUnitIso ι triv (m * q)).hom =
      (pullbackPowUnitIso ι triv_m q).hom := by
  induction q with
  | zero =>
    change (pullback ι).map (Rationality.HodgeFrame.tensorPowMulIso ω m 0).inv.hom ≫
        (pullbackPowUnitIso ι triv 0).hom =
      (pullbackPowUnitIso ι triv_m 0).hom
    rw [pullbackPowUnitIso_zero_hom, pullbackPowUnitIso_zero_hom]
    have h0a : (pullback ι).map (Rationality.HodgeFrame.tensorPowMulIso ω m 0).inv.hom = 𝟙 _ :=
      (pullback ι).map_id _
    rw [h0a, Category.id_comp, eqToHom_refl, (pullback ι).map_id, Category.id_comp]
  | succ q ih =>
    have hpow := ((Nat.mul_succ m q).trans (Nat.add_comm (m * q) m)).symm
    have hmul : (Rationality.HodgeFrame.tensorPowMulIso ω m (q + 1)).inv.hom =
        (𝟙 (TauCeti.tensorPow ω m).obj ⊗ₘ
            (Rationality.HodgeFrame.tensorPowMulIso ω m q).inv.hom) ≫
          (Rationality.HodgeFrame.tensorPowAddIso ω m (m * q)).inv.hom ≫
          (eqToIso (congrArg (TauCeti.tensorPow ω) hpow)).hom.hom := by
      simp [Rationality.HodgeFrame.tensorPowMulIso]
    rw [hmul, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      pullbackPowUnitIso_eqToHom ι triv hpow,
      pullbackPowUnitIso_tensorPowAddIso_inv ι triv m (m * q)]
    have hnat := (Functor.OplaxMonoidal.δ_natural (pullback ι) (𝟙 (TauCeti.tensorPow ω m).obj)
      (Rationality.HodgeFrame.tensorPowMulIso ω m q).inv.hom).symm
    rw [(pullback ι).map_id] at hnat
    rw [reassoc_of% hnat, tensorHom_comp_tensorHom_assoc, Category.id_comp, ih,
      pullbackPowUnitIso_succ_hom ι triv_m q, eqToHom_refl, (pullback ι).map_id, Category.id_comp, hm]

end MonoidalTrivPow

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
