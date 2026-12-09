module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux2
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 3)

Constructs `prodColH1Equiv`, proves restriction compatibility `prodCol_res_h1`, and proves
coordinate-level evaluation `cechPullbackHom_eval` for `cechPullbackHom` in degree `1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

def prodColH1Equiv (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens)
    (hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U'))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    {W : A.toScheme.Opens} (hW : IsAffineOpen W) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    letI : X.Over (Spec (.of R)) := ⟨π⟩
    letI : Algebra R Γ(X, W) := sectionsAlgebraOver R X W
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
    let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
    let C_W := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
    { eH : Γ(X, W) ⊗[R] C_X.homology 1 ≃+ C_W.homology 1 //
      ∀ (b : Γ(X, W)) (x : C_X.cycles 1), ∃ z : C_W.cycles 1,
        (C_W.iCycles 1).hom z =
          ((prodColIso R A U' hU' h0 hW).val.hom.f 1).hom (b ⊗ₜ[R] (C_X.iCycles 1).hom x) ∧
        eH (b ⊗ₜ[R] (C_X.homologyπ 1).hom x) = (C_W.homologyπ 1).hom z } := by
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
  let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
  letI : X.Over (Spec (.of R)) := ⟨π⟩
  let B := Γ(X, W); letI : Algebra R B := sectionsAlgebraOver R X W
  let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
  let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
  let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
  let C_W := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
  let E := ModuleCat.extendScalars.{u, u, u} (algebraMap R B)
  have hFlatB : Module.Flat R B := (prod_baseChange_open R A h0 hW).2.1
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr hFlatB)
  have : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E
  let G_B := forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u}
  let EC_X := (E.mapHomologicalComplex (.up ℕ)).obj C_X
  let GC_X := (G_B.mapHomologicalComplex (.up ℕ)).obj EC_X
  let iso₁ : E.obj (C_X.homology 1) ≅ EC_X.homology 1 := ((C_X.sc 1).mapHomologyIso E).symm
  let iso₂ : G_B.obj (EC_X.homology 1) ≅ GC_X.homology 1 := ((EC_X.sc 1).mapHomologyIso G_B).symm
  let iso₃ := HomologicalComplex.homologyMapIso (prodColIso R A U' hU' h0 hW).val 1
  let eH : B ⊗[R] C_X.homology 1 ≃+ _ :=
    AddEquiv.ofBijective ((G_B.mapIso iso₁ ≪≫ iso₂ ≪≫ iso₃).hom.hom)
      (ConcreteCategory.bijective_of_isIso _)
  refine ⟨eH, fun b x ↦ ?_⟩
  let zE : EC_X.cycles 1 := ((C_X.sc 1).mapCyclesIso E).inv.hom (b ⊗ₜ[R] x)
  let zG : GC_X.cycles 1 := ((EC_X.sc 1).mapCyclesIso G_B).inv.hom zE
  let zW : _ := (HomologicalComplex.cyclesMap (prodColIso R A U' hU' h0 hW).val.hom 1).hom zG
  refine ⟨zW, ?_, ?_⟩
  · have hi3 : (HomologicalComplex.iCycles C_W 1).hom zW =
        ((prodColIso R A U' hU' h0 hW).val.hom.f 1).hom ((GC_X.iCycles 1).hom zG) := by
      dsimp only [zW, HomologicalComplex.cyclesMap, HomologicalComplex.iCycles]
      rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply]; rfl
    have hi2 : (GC_X.iCycles 1).hom zG = (G_B.map (EC_X.iCycles 1)).hom zE := by
      have h := ConcreteCategory.congr_hom ((EC_X.sc 1).mapCyclesIso_hom_iCycles G_B) zG
      have heq : ((EC_X.sc 1).mapCyclesIso G_B).hom.hom zG = zE :=
        ConcreteCategory.congr_hom ((EC_X.sc 1).mapCyclesIso G_B).inv_hom_id zE
      rw [ConcreteCategory.comp_apply, heq] at h; exact h.symm
    have hi1 : (EC_X.iCycles 1).hom zE = (E.map (C_X.iCycles 1)).hom (b ⊗ₜ[R] x) := by
      have h := ConcreteCategory.congr_hom ((C_X.sc 1).mapCyclesIso_hom_iCycles E) zE
      have heq : ((C_X.sc 1).mapCyclesIso E).hom.hom zE = (b ⊗ₜ[R] x : E.obj (C_X.cycles 1)) :=
        ConcreteCategory.congr_hom ((C_X.sc 1).mapCyclesIso E).inv_hom_id _
      rw [ConcreteCategory.comp_apply, heq] at h; exact h.symm
    rw [hi3, hi2]
    change ((prodColIso R A U' hU' h0 hW).val.hom.f 1).hom ((EC_X.iCycles 1).hom zE) = _
    rw [hi1]; rfl
  · have hp1 := ConcreteCategory.congr_hom ((C_X.sc 1).map_homologyπ_comp_mapHomologyIso_inv E) (b ⊗ₜ[R] x)
    have hp2 := ConcreteCategory.congr_hom ((EC_X.sc 1).map_homologyπ_comp_mapHomologyIso_inv G_B) zE
    change (HomologicalComplex.homologyMap (prodColIso R A U' hU' h0 hW).val.hom 1).hom
      (iso₂.hom.hom ((G_B.map iso₁.hom).hom (b ⊗ₜ[R] (C_X.homologyπ 1).hom x))) = _
    rw [show (G_B.map iso₁.hom).hom (b ⊗ₜ[R] (C_X.homologyπ 1).hom x) = (EC_X.homologyπ 1).hom zE from hp1,
      show iso₂.hom.hom ((EC_X.homologyπ 1).hom zE) = (GC_X.homologyπ 1).hom zG from hp2]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (prodColIso R A U' hU' h0 hW).val.hom 1) zG

lemma prodCol_res_h1 (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens)
    (hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U'))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    {W₁ W₂ : A.toScheme.Opens} (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂) (hW : W₂ ≤ W₁) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    letI : X.Over (Spec (.of R)) := ⟨π⟩
    letI : Algebra R Γ(X, W₁) := sectionsAlgebraOver R X W₁
    letI : Algebra R Γ(X, W₂) := sectionsAlgebraOver R X W₂
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
    let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
    let C₁ := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W₁)).op ⋙ F_P.obj)
    let C₂ := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W₂)).op ⋙ F_P.obj)
    let resCol : C₁ ⟶ C₂ := (cechComplexFunctor U₂).map
      (Functor.whiskerRight (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_mono hW)))) F_P.obj)
    let resBase : Γ(X, W₁) →ₗ[R] Γ(X, W₂) := structurePresheafResLinearMap X hW
    ∀ t : Γ(X, W₁) ⊗[R] C_X.homology 1,
      (HomologicalComplex.homologyMap resCol 1).hom ((prodColH1Equiv R A U' hU' h0 hW₁).val t) =
        (prodColH1Equiv R A U' hU' h0 hW₂).val (resBase.rTensor (C_X.homology 1) t) := by
  intro X π P p₁ p₂ U₂ F_P C_X C₁ C₂ resCol resBase t
  let _ : Algebra R Γ(X, W₁) := sectionsAlgebraOver R X W₁
  let _ : Algebra R Γ(X, W₂) := sectionsAlgebraOver R X W₂
  refine TensorProduct.inductionOn t (fun b u ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
    rw [map_add, map_add, h₁, h₂, ← map_add, ← map_add])
  obtain ⟨x, rfl⟩ := C_X.moduleCat_homologyπ_surjective 1 u
  obtain ⟨z₁, hz₁_cyc, hz₁_hom⟩ := (prodColH1Equiv R A U' hU' h0 hW₁).prop b x
  obtain ⟨z₂, hz₂_cyc, hz₂_hom⟩ := (prodColH1Equiv R A U' hU' h0 hW₂).prop (resBase b) x
  rw [hz₁_hom, LinearMap.rTensor_tmul, hz₂_hom]
  have hπ : (HomologicalComplex.homologyMap resCol 1).hom ((C₁.homologyπ 1).hom z₁) =
      (C₂.homologyπ 1).hom ((HomologicalComplex.cyclesMap resCol 1).hom z₁) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality resCol 1) z₁
  change (HomologicalComplex.homologyMap resCol 1).hom ((C₁.homologyπ 1).hom z₁) = (C₂.homologyπ 1).hom z₂
  rw [hπ]; congr 1
  apply (AddCommGrpCat.mono_iff_injective (C₂.iCycles 1)).mp inferInstance
  let z₁' := (HomologicalComplex.cyclesMap resCol 1).hom z₁
  have hcy : (C₂.iCycles 1).hom z₁' = (resCol.f 1).hom ((C₁.iCycles 1).hom z₁) := by
    dsimp only [z₁', HomologicalComplex.cyclesMap, HomologicalComplex.iCycles]
    erw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i]; rfl
  change (C₂.iCycles 1).hom z₁' = (C₂.iCycles 1).hom z₂
  rw [hcy, hz₁_cyc, hz₂_cyc]
  apply (AddCommGrpCat.mono_iff_injective (cechXIso U₂ _ 1).hom).mp inferInstance
  refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨c⟩ ↦ ?_
  let v₁ := ((prodColIso R A U' hU' h0 hW₁).val.hom.f 1).hom (b ⊗ₜ[R] (C_X.iCycles 1).hom x)
  have hpi := ConcreteCategory.congr_hom
    (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂
      (Functor.whiskerRight (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_mono hW)))) F_P.obj) 1 c)
    v₁
  change (Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ F_P.obj.obj (op ((p₁ ⁻¹ᵁ W₂) ⨯ (∏ᶜ fun j ↦ U₂ (d j))))) c).hom
      ((cechXIso U₂ ((prod.functor.obj (p₁ ⁻¹ᵁ W₂)).op ⋙ F_P.obj) 1).hom.hom ((resCol.f 1).hom v₁)) =
    (Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ F_P.obj.obj (op ((p₁ ⁻¹ᵁ W₂) ⨯ (∏ᶜ fun j ↦ U₂ (d j))))) c).hom
      ((cechXIso U₂ ((prod.functor.obj (p₁ ⁻¹ᵁ W₂)).op ⋙ F_P.obj) 1).hom.hom
        (((prodColIso R A U' hU' h0 hW₂).val.hom.f 1).hom (resBase b ⊗ₜ[R] (C_X.iCycles 1).hom x)))
  erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hpi,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change (P.presheaf.map ((prod.functor.map (homOfLE (p₁.preimage_mono hW))).app
      (∏ᶜ fun j ↦ U₂ (c j))).op).hom _ = _
  erw [(prodColIso R A U' hU' h0 hW₁).prop 1 b ((C_X.iCycles 1).hom x) c,
    (prodColIso R A U' hU' h0 hW₂).prop 1 (resBase b) ((C_X.iCycles 1).hom x) c, map_mul]
  congr 1
  · have hnat := appLE_nat p₁ hW (p₁.preimage_mono hW) le_rfl le_rfl
    have hcomp1 : (P.presheaf.map ((prod.functor.map (homOfLE (p₁.preimage_mono hW))).app
          (∏ᶜ fun j ↦ U₂ (c j))).op).hom
          (P.presheaf.map (homOfLE (leOfHom Limits.prod.fst)).op (p₁.appLE W₁ (p₁ ⁻¹ᵁ W₁) le_rfl b)) =
        P.presheaf.map (homOfLE ((leOfHom Limits.prod.fst : (p₁ ⁻¹ᵁ W₂ ⨯ (∏ᶜ fun j ↦ U₂ (c j))) ≤ _).trans
          (p₁.preimage_mono hW))).op (p₁.appLE W₁ (p₁ ⁻¹ᵁ W₁) le_rfl b) := by
      rw [← ConcreteCategory.comp_apply, ← P.presheaf.map_comp]; rfl
    have hcomp2 : P.presheaf.map (homOfLE (leOfHom Limits.prod.fst :
          (p₁ ⁻¹ᵁ W₂ ⨯ (∏ᶜ fun j ↦ U₂ (c j))) ≤ _)).op (p₁.appLE W₂ (p₁ ⁻¹ᵁ W₂) le_rfl (resBase b)) =
        P.presheaf.map (homOfLE ((leOfHom Limits.prod.fst : (p₁ ⁻¹ᵁ W₂ ⨯ (∏ᶜ fun j ↦ U₂ (c j))) ≤ _).trans
          (p₁.preimage_mono hW))).op (p₁.appLE W₁ (p₁ ⁻¹ᵁ W₁) le_rfl b) := by
      change (P.presheaf.map (homOfLE _).op).hom ((p₁.appLE W₂ (p₁ ⁻¹ᵁ W₂) le_rfl).hom ((X.presheaf.map (homOfLE hW).op).hom b)) = _
      rw [← ConcreteCategory.comp_apply (X.presheaf.map (homOfLE hW).op) (p₁.appLE W₂ (p₁ ⁻¹ᵁ W₂) le_rfl),
        hnat, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← P.presheaf.map_comp]; rfl
    exact hcomp1.trans hcomp2.symm
  · erw [← ConcreteCategory.comp_apply, ← P.presheaf.map_comp, ← ConcreteCategory.comp_apply]

lemma cechPullbackHom_eval (R : Type u) [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))]
    [CompactSpace X] [CompactSpace P] [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (P ↘ Spec (.of R))]
    (f : P ⟶ X) [f.IsOver (Spec (.of R))] {κ₁ κ₂ : Type u}
    (U' : κ₁ → X.Opens) (V : κ₂ → P.Opens)
    (hU' : ∀ s : Finset κ₁, s.Nonempty → IsAffineOpen (s.inf U'))
    (hV : ∀ s : Finset κ₂, s.Nonempty → IsAffineOpen (s.inf V))
    (hcovU' : ⨆ i, U' i = ⊤) (hcovV : ⨆ k, V k = ⊤)
    (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U' i)) :
    let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
    let C_VP := (cechComplexFunctor V).obj (unitMod P).presheaf
    ∀ (x : C_X.cycles 1), ∃ z_P : C_VP.cycles 1,
      cohToCechGrp R P V hV hcovV
          (cechPullbackHom R f 1 (homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1
            ((C_X.homologyπ 1).hom x))) =
        (C_VP.homologyπ 1).hom z_P ∧
      ∀ c : Fin 2 → κ₂,
        (Pi.π (fun d : Fin 2 → κ₂ ↦ (unitMod P).presheaf.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
            ((cechXIso V (unitMod P).presheaf 1).hom.hom ((C_VP.iCycles 1).hom z_P)) =
          (P.presheaf.map (homOfLE (leOfHom ((Limits.Pi.lift fun j ↦
              Pi.π (fun l ↦ V (c l)) j ≫ φ.φ (c j)) ≫
                homOfLE (f.preimage_finite_product fun j ↦ U' (φ.f (c j))).ge) :
            (∏ᶜ fun j ↦ V (c j)) ≤ f ⁻¹ᵁ (∏ᶜ fun j ↦ U' (φ.f (c j))))).op).hom
            ((f.app (∏ᶜ fun j ↦ U' (φ.f (c j)))).hom
              ((Pi.π (fun d : Fin 2 → κ₁ ↦ ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj
                (op (∏ᶜ fun j ↦ U' (d j)))) (φ.f ∘ c)).hom
                ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).hom.hom
                  ((C_X.iCycles 1).hom x)))) := by
  intro C_X C_VP x
  let G_R := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let algP := structureAlgPresheaf R P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  let algX := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  let eX_alg := (cechComplexFunctor U').mapIso (structureAlgPresheafForgetIso R X)
  let eV_alg := (cechComplexFunctor V).mapIso (structureAlgPresheafForgetIso R P)
  let C_V := (cechComplexFunctor V).obj ((sectionsBasePresheafFunctor R).obj (unitMod P))
  let eV_cmp : (G_R.mapHomologicalComplex (.up ℕ)).obj C_V ≅ C_VP :=
    (cechComplexFunctorMapIso V G_R).app _ ≪≫
      (cechComplexFunctor V).mapIso (sectionsForgetIso R (unitMod P))
  let m_alg := cechPullbackChain R f U' ≫ cechComplexMap algP φ
  let m_C : C_X ⟶ C_V := eX_alg.inv ≫ m_alg ≫ eV_alg.hom
  let x_V : C_V.cycles 1 := (HomologicalComplex.cyclesMap m_C 1).hom x
  let x_G := ((C_V.sc 1).mapCyclesIso G_R).inv.hom x_V
  let z_P := (HomologicalComplex.cyclesMap eV_cmp.hom 1).hom x_G
  refine ⟨z_P, ?_, ?_⟩
  · have hpb := congrArg (fun (θ : Cohomology (unitMod X) 1 →ₗ[R] Cohomology (unitMod P) 1) ↦
        cohToCechGrp R P V hV hcovV
          (θ (homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1 ((C_X.homologyπ 1).hom x))))
      (cechPullbackHom_eq R f U' V hU' hV hcovU' hcovV φ 1)
    erw [hpb]
    dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      cechCohomologyLinearEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
    have hsymm : ((HomologicalComplex.homologyMapIso eX_alg 1).toLinearEquiv ≪≫ₗ
        homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1).symm
          (homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1 ((C_X.homologyπ 1).hom x)) =
        (HomologicalComplex.homologyMap eX_alg.inv 1).hom ((C_X.homologyπ 1).hom x) := by
      rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]; rfl
    erw [hsymm]
    have hm_hom : (HomologicalComplex.homologyMap eV_alg.hom 1).hom
        ((HomologicalComplex.homologyMap (cechComplexMap algP φ) 1).hom
          ((HomologicalComplex.homologyMap (cechPullbackChain R f U') 1).hom
            ((HomologicalComplex.homologyMap eX_alg.inv 1).hom ((C_X.homologyπ 1).hom x)))) =
        (C_V.homologyπ 1).hom x_V := by
      have hmC : HomologicalComplex.homologyMap m_C 1 =
          HomologicalComplex.homologyMap eX_alg.inv 1 ≫
            HomologicalComplex.homologyMap (cechPullbackChain R f U') 1 ≫
            HomologicalComplex.homologyMap (cechComplexMap algP φ) 1 ≫
            HomologicalComplex.homologyMap eV_alg.hom 1 := by
        simp only [m_C, m_alg, HomologicalComplex.homologyMap_comp, Category.assoc]
      exact (ConcreteCategory.congr_hom hmC ((C_X.homologyπ 1).hom x)).symm.trans
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m_C 1) x)
    erw [hm_hom, homologyCechComplexLinearEquiv_apply]
    change (HomologicalComplex.homologyMap ((cechComplexFunctor V).map
        ((sectionsForgetIso R (unitMod P)).symm ≪≫ sectionsBasePresheafCompForget₂Iso R (unitMod P)).inv) 1).hom
      ((homologyCechComplexIsoCohomology V hV hcovV (unitMod P) 1).inv.hom
        ((homologyCechComplexIsoCohomology V hV hcovV (unitMod P) 1).hom.hom _)) = _
    erw [← ConcreteCategory.comp_apply _ (homologyCechComplexIsoCohomology V hV hcovV (unitMod P) 1).inv,
      (homologyCechComplexIsoCohomology V hV hcovV (unitMod P) 1).hom_inv_id, ConcreteCategory.id_apply]
    have hmap_cancel : ((cechComplexFunctorMapIso V G_R).app ((sectionsBasePresheafFunctor R).obj (unitMod P)) ≪≫
          (cechComplexFunctor V).mapIso (sectionsBasePresheafCompForget₂Iso R (unitMod P))).hom ≫
        ((cechComplexFunctor V).map ((sectionsForgetIso R (unitMod P)).symm ≪≫
          sectionsBasePresheafCompForget₂Iso R (unitMod P)).inv) = eV_cmp.hom := by
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
        ← Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc, eV_cmp]
    have hcomp_eq : HomologicalComplex.homologyMap
          (((cechComplexFunctorMapIso V G_R).app _ ≪≫
            (cechComplexFunctor V).mapIso (sectionsBasePresheafCompForget₂Iso R (unitMod P))).hom) 1 ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor V).map
          ((sectionsForgetIso R (unitMod P)).symm ≪≫ sectionsBasePresheafCompForget₂Iso R (unitMod P)).inv) 1 =
        HomologicalComplex.homologyMap eV_cmp.hom 1 := by
      rw [← HomologicalComplex.homologyMap_comp, hmap_cancel]
    rw [← ConcreteCategory.comp_apply, hcomp_eq]
    have hp1 := ConcreteCategory.congr_hom ((C_V.sc 1).map_homologyπ_comp_mapHomologyIso_inv G_R) x_V
    have hp2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality eV_cmp.hom 1) x_G
    change (HomologicalComplex.homologyMap eV_cmp.hom 1).hom
        ((((C_V.sc 1).mapHomologyIso G_R).inv.hom ((C_V.homologyπ 1).hom x_V))) = (C_VP.homologyπ 1).hom z_P
    erw [← ConcreteCategory.comp_apply (G_R.map _) _, hp1, ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, hp2]; rfl
  · intro c
    have hz1 : (C_VP.iCycles 1).hom z_P = (eV_cmp.hom.f 1).hom ((C_V.iCycles 1).hom x_V) := by
      have hi3 : (C_VP.iCycles 1).hom z_P = (eV_cmp.hom.f 1).hom
          ((((G_R.mapHomologicalComplex (.up ℕ)).obj C_V).iCycles 1).hom x_G) := by
        dsimp only [z_P, HomologicalComplex.cyclesMap, HomologicalComplex.iCycles]
        erw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i]; rfl
      have hi2 : (((G_R.mapHomologicalComplex (.up ℕ)).obj C_V).iCycles 1).hom x_G =
          (C_V.iCycles 1).hom x_V := by
        have h := ConcreteCategory.congr_hom ((C_V.sc 1).mapCyclesIso_hom_iCycles G_R) x_G
        rw [ConcreteCategory.comp_apply] at h
        have heq : ((C_V.sc 1).mapCyclesIso G_R).hom.hom x_G = x_V :=
          ConcreteCategory.congr_hom ((C_V.sc 1).mapCyclesIso G_R).inv_hom_id x_V
        rw [heq] at h; exact h.symm
      rw [hi3, hi2]
    have hxV : (C_V.iCycles 1).hom x_V = (m_C.f 1).hom ((C_X.iCycles 1).hom x) := by
      dsimp only [x_V, HomologicalComplex.cyclesMap, HomologicalComplex.iCycles]
      erw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i]; rfl
    rw [hz1, hxV]
    let y0 := (m_alg.f 1).hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x))
    have hpi_eV : (Pi.π (fun d : Fin 2 → κ₂ ↦ (unitMod P).presheaf.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
        ((cechXIso V (unitMod P).presheaf 1).hom.hom ((eV_cmp.hom.f 1).hom ((eV_alg.hom.f 1).hom y0))) =
        (Pi.π (fun d : Fin 2 → κ₂ ↦ algP.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
          ((cechXIso V algP 1).hom.hom y0) := by
      have heV2 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_comp_cechXIso_hom_π V (sectionsForgetIso R (unitMod P)).hom 1 c)
        ((((cechComplexFunctorMapIso V G_R).app _).hom.f 1).hom ((eV_alg.hom.f 1).hom y0))
      have heV1 := ConcreteCategory.congr_hom
        (cechComplexFunctorMapIso_hom_app_f_π V G_R ((sectionsBasePresheafFunctor R).obj (unitMod P)) 1 c)
        ((eV_alg.hom.f 1).hom y0)
      have heV0 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_comp_cechXIso_hom_π V (structureAlgPresheafForgetIso R P).hom 1 c) y0
      rw [cechXIso_hom_π_assoc] at heV2
      rw [cechXIso_hom_π] at heV0
      dsimp only [eV_cmp]
      erw [heV2, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply _ (Pi.π _ c), heV1]
      change ((sectionsForgetIso R (unitMod P)).hom.app _).hom
          (((eV_alg.hom.f 1 ≫ Pi.π _ c)).hom y0) = _
      erw [heV0]; rfl
    have h_m_eq : (eV_cmp.hom.f 1).hom ((m_C.f 1).hom ((C_X.iCycles 1).hom x)) =
        (eV_cmp.hom.f 1).hom ((eV_alg.hom.f 1).hom y0) := rfl
    rw [h_m_eq, hpi_eV]
    let y1 := ((cechPullbackChain R f U').f 1).hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x))
    have hmap : (Pi.π (fun d : Fin 2 → κ₂ ↦ algP.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
          ((cechXIso V algP 1).hom.hom y0) =
        (P.presheaf.map (Limits.Pi.map fun j ↦ φ.φ (c j)).op).hom
          ((Pi.π (fun d : Fin 2 → κ₁ ↦ algP.obj (op (∏ᶜ fun j ↦ f ⁻¹ᵁ U' (d j)))) (φ.f ∘ c)).hom
            ((cechXIso (fun i ↦ f ⁻¹ᵁ U' i) algP 1).hom.hom y1)) := by
      have hm := ConcreteCategory.congr_hom (cechComplexMap_f_π algP φ 1 c) y1
      have hL : (Pi.π (fun d : Fin 2 → κ₂ ↦ algP.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
            ((cechXIso V algP 1).hom.hom y0) =
          ((cechComplexMap algP φ).f 1 ≫ Pi.π _ c).hom y1 := by
        dsimp only [y0, m_alg]; erw [← ConcreteCategory.comp_apply, cechXIso_hom_π]; rfl
      have hR : (Pi.π (fun d : Fin 2 → κ₁ ↦ algP.obj (op (∏ᶜ fun j ↦ f ⁻¹ᵁ U' (d j)))) (φ.f ∘ c)).hom
            ((cechXIso (fun i ↦ f ⁻¹ᵁ U' i) algP 1).hom.hom y1) =
          (Pi.π (fun i ↦ algP.obj (op ((unop ((Functor.rightOp
              ({ I := κ₁, obj := fun i ↦ f ⁻¹ᵁ U' i } : FormalCoproduct _).cech).obj { len := 1 })).obj i)))
            (φ.f ∘ c)).hom y1 := by
        erw [← ConcreteCategory.comp_apply, cechXIso_hom_π]; rfl
      erw [hL, hm, ConcreteCategory.comp_apply, ← hR]; rfl
    have hpb_c : (Pi.π (fun d : Fin 2 → κ₁ ↦ algP.obj (op (∏ᶜ fun j ↦ f ⁻¹ᵁ U' (d j)))) (φ.f ∘ c)).hom
          ((cechXIso (fun i ↦ f ⁻¹ᵁ U' i) algP 1).hom.hom y1) =
        (P.presheaf.map (inv (piComparison (TopologicalSpace.Opens.map f.base)
            fun j ↦ U' (φ.f (c j)))).op).hom
          ((f.app (∏ᶜ fun j ↦ U' (φ.f (c j)))).hom
            ((Pi.π (fun d : Fin 2 → κ₁ ↦ algX.obj (op (∏ᶜ fun j ↦ U' (d j)))) (φ.f ∘ c)).hom
              ((cechXIso U' algX 1).hom.hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x))))) := by
      have hp := ConcreteCategory.congr_hom
        (TopCat.Hom.cechComplexPullback_f_π f.base U' (structureAlgComapMod R f) 1 (φ.f ∘ c))
        ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x))
      have hL : (Pi.π (fun d : Fin 2 → κ₁ ↦ algP.obj (op (∏ᶜ fun j ↦ f ⁻¹ᵁ U' (d j)))) (φ.f ∘ c)).hom
            ((cechXIso (fun i ↦ f ⁻¹ᵁ U' i) algP 1).hom.hom y1) =
          ((TopCat.Hom.cechComplexPullback f.base U' (structureAlgComapMod R f)).f 1 ≫
            Pi.π _ (φ.f ∘ c)).hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x)) := by
        dsimp only [y1]; erw [← ConcreteCategory.comp_apply, cechXIso_hom_π]; rfl
      have hR : (Pi.π (fun d : Fin 2 → κ₁ ↦ algX.obj (op (∏ᶜ fun j ↦ U' (d j)))) (φ.f ∘ c)).hom
            ((cechXIso U' algX 1).hom.hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x))) =
          (Pi.π (fun i ↦ algX.obj (op ((unop ((Functor.rightOp
              ({ I := κ₁, obj := U' } : FormalCoproduct _).cech).obj { len := 1 })).obj i)))
            (φ.f ∘ c)).hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x)) := by
        erw [← ConcreteCategory.comp_apply, cechXIso_hom_π]; rfl
      erw [hL, hp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hR]; rfl
    have heX0 : (Pi.π (fun d : Fin 2 → κ₁ ↦ algX.obj (op (∏ᶜ fun j ↦ U' (d j)))) (φ.f ∘ c)).hom
          ((cechXIso U' algX 1).hom.hom ((eX_alg.inv.f 1).hom ((C_X.iCycles 1).hom x))) =
        (Pi.π (fun d : Fin 2 → κ₁ ↦ ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj
          (op (∏ᶜ fun j ↦ U' (d j)))) (φ.f ∘ c)).hom
          ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).hom.hom ((C_X.iCycles 1).hom x)) :=
      ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_comp_cechXIso_hom_π U' (structureAlgPresheafForgetIso R X).inv 1 (φ.f ∘ c))
        ((C_X.iCycles 1).hom x)
    have hsub_le : (Limits.Pi.map fun j ↦ φ.φ (c j)) ≫
          inv (piComparison (TopologicalSpace.Opens.map f.base) fun j ↦ U' (φ.f (c j))) =
        homOfLE (leOfHom ((Limits.Pi.lift fun j ↦ Pi.π (fun l ↦ V (c l)) j ≫ φ.φ (c j)) ≫
          homOfLE (f.preimage_finite_product fun j ↦ U' (φ.f (c j))).ge) :
          (∏ᶜ fun j ↦ V (c j)) ≤ f ⁻¹ᵁ (∏ᶜ fun j ↦ U' (φ.f (c j)))) :=
      Subsingleton.elim _ _
    rw [hmap, hpb_c, heX0, ← ConcreteCategory.comp_apply, ← P.presheaf.map_comp, ← op_comp, hsub_le]

end Lib.HilbertModularForms.Geometry.Crystalline
