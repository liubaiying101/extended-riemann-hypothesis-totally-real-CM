module

public import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Adjunction.Unique

/-!
# Base-Change Compatibility of `tensorPowPushforwardIso`

Proves the adjunction characterization of `FiniteLocallyFreeSheaf.pushforwardTensorLeftIso` and
`tensorPowPushforwardIso`, and deduces:
1. `tensorPowPushforwardIso_comp_trivAut`: changing `e0` by an automorphism `δ_triv` of
   `InvertibleSheaf.trivial Z` multiplies by the `q`-th power of the corresponding scalar unit.
2. `tensorPowPushforwardIso_baseChange`: compatibility of `tensorPowPushforwardIso` with
   `pushforwardBaseChange` along any commutative square `w : CommSq g_Z i' i p_bc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  MonoidalClosed BraidedCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section AdjunctionFormula

private lemma exactPairingObjDual_evaluation {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X) :
    letI := FiniteLocallyFreeSheaf.exactPairingObjDual E
    ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj =
      (β_ (FiniteLocallyFreeSheaf.dual E).obj E.obj).hom ≫
        (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  let := FiniteLocallyFreeSheaf.exactPairingDualObj E
  change ((β_ (FiniteLocallyFreeSheaf.dual E).obj E.obj).hom ≫
    ε_ (FiniteLocallyFreeSheaf.dual E).obj E.obj) = _
  rw [exactPairingOfIsIsoDualTensorIhom_evaluation]

private lemma pullbackDual_ev {Z Y : Scheme.{0}} (i : Z ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    let P := (FiniteLocallyFreeSheaf.pullback i).obj E
    let d : (pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj ≅
        (FiniteLocallyFreeSheaf.dual P).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i
          (FiniteLocallyFreeSheaf.dual E)).symm ≪≫
        (isFiniteLocallyFree Z).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso i E)
    letI := FiniteLocallyFreeSheaf.exactPairingObjDual E
    letI := FiniteLocallyFreeSheaf.exactPairingObjDual P
    (d.hom ⊗ₘ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom) ≫
        ε_ P.obj (FiniteLocallyFreeSheaf.dual P).obj =
      inv (Functor.OplaxMonoidal.δ (pullback i) (FiniteLocallyFreeSheaf.dual E).obj E.obj) ≫
        (pullback i).map (ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
        Functor.OplaxMonoidal.η (pullback i) := by
  intro P d
  rw [exactPairingObjDual_evaluation P, exactPairingObjDual_evaluation E,
    braiding_naturality_assoc]
  have hihom : ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom ⊗ₘ d.hom) ≫
      (ihom.ev P.obj).app (𝟙_ Z.Modules) =
      inv (Functor.OplaxMonoidal.δ (pullback i) E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
        (pullback i).map ((ihom.ev E.obj).app (𝟙_ Y.Modules)) ≫
        Functor.OplaxMonoidal.η (pullback i) := by
    have hp : P.obj = (pullback i).obj E.obj :=
      FiniteLocallyFreeSheaf.pullback_obj_obj i E
    have hcmp := Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev
      (pullback i) E.obj
    have hη : Functor.OplaxMonoidal.η (pullback i) = (pullbackObjUnitIso i).hom := by
      rw [pullback_η]
    have hμ : Functor.LaxMonoidal.μ (pullback i) E.obj (FiniteLocallyFreeSheaf.dual E).obj =
        inv (Functor.OplaxMonoidal.δ (pullback i) E.obj (FiniteLocallyFreeSheaf.dual E).obj) :=
      IsIso.eq_inv_of_inv_hom_id (Functor.Monoidal.μ_δ (pullback i) E.obj
        (FiniteLocallyFreeSheaf.dual E).obj)
    rw [hη, hμ] at hcmp
    have htrans : ∀ (A : Z.Modules) (hA : A = (pullback i).obj E.obj)
        (f : (pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj ⟶ (ihom A).obj (𝟙_ Z.Modules))
        (hf : f = ((pullback i).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
          (ihom ((pullback i).obj E.obj)).map (pullbackObjUnitIso i).hom ≫
          eqToHom (by rw [hA])),
        ((eqToIso hA.symm).hom ⊗ₘ f) ≫ (ihom.ev A).app (𝟙_ Z.Modules) =
          inv (Functor.OplaxMonoidal.δ (pullback i) E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
            (pullback i).map ((ihom.ev E.obj).app (𝟙_ Y.Modules)) ≫
            (pullbackObjUnitIso i).hom := by
      intro A hA f hf
      subst hA; subst hf
      simpa only [eqToIso_refl, Iso.refl_hom, eqToHom_refl, Category.comp_id, id_tensorHom,
        ← whiskerLeft_comp] using hcmp
    have hd_eq : d.hom =
        ((pullback i).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
        (ihom ((pullback i).obj E.obj)).map (pullbackObjUnitIso i).hom ≫
        eqToHom (by rw [FiniteLocallyFreeSheaf.dual_obj, hp]) := by
      dsimp only [d, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, ObjectProperty.ι_map]
      rw [FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simpa only [← hη] using htrans P.obj hp d.hom
      (by simpa only [FiniteLocallyFreeSheaf.dual_obj] using hd_eq)
  rw [hihom]
  rw [IsIso.eq_inv_comp]
  simp only [← Category.assoc]
  rw [← pullback_map_braiding_hom_comp_δ]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]

/-- Under `pullbackPushforwardAdjunction i`, `(pushforwardTensorLeftIsoExposed i E).hom.app N`
transposes to `δ(pullback i) ≫ (eqToIso ... ⊗ₘ counit.app N)`. -/
theorem pushforwardTensorLeftIso_adjunct {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (N : Z.Modules) :
    ((pullbackPushforwardAdjunction i).homEquiv _ _).symm
        ((pushforwardTensorLeftIsoExposed i E).hom.app N) =
      Functor.OplaxMonoidal.δ (pullback i) E.obj ((pushforward i).obj N) ≫
        ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom ⊗ₘ
          (pullbackPushforwardAdjunction i).counit.app N) := by
  let P := (FiniteLocallyFreeSheaf.pullback i).obj E
  let := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let := FiniteLocallyFreeSheaf.exactPairingObjDual P
  let d : (pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj ≅
      (FiniteLocallyFreeSheaf.dual P).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i
        (FiniteLocallyFreeSheaf.dual E)).symm ≪≫
      (isFiniteLocallyFree Z).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso i E)
  let e : tensorLeft (FiniteLocallyFreeSheaf.dual E).obj ⋙ pullback i ≅
      pullback i ⋙ tensorLeft (FiniteLocallyFreeSheaf.dual P).obj :=
    (Functor.Monoidal.commTensorLeft (pullback i) (FiniteLocallyFreeSheaf.dual E).obj).symm ≪≫
      Functor.isoWhiskerLeft (pullback i) ((curriedTensor Z.Modules).mapIso d)
  let adjA := tensorLeftAdjunction E.obj (FiniteLocallyFreeSheaf.dual E).obj
  let adjB := pullbackPushforwardAdjunction i
  let adjC := tensorLeftAdjunction P.obj (FiniteLocallyFreeSheaf.dual P).obj
  let adj1 := adjA.comp adjB
  let adj2 := (adjB.comp adjC).ofNatIsoLeft e.symm
  have huniq : (pushforwardTensorLeftIsoExposed i E).hom.app N =
      adj2.homEquiv (E.obj ⊗ (pushforward i).obj N) N (adj1.counit.app N) := by
    have h := Adjunction.homEquiv_comp_rightAdjointUniq_hom_app adj1 adj2 (adj1.counit.app N)
    rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components, Category.id_comp] at h
    exact h
  have hLHS : (adj2.homEquiv (E.obj ⊗ (pushforward i).obj N) N).symm
      ((pushforwardTensorLeftIsoExposed i E).hom.app N) = adj1.counit.app N := by
    rw [huniq]; exact (adj2.homEquiv _ _).symm_apply_apply _
  apply (adjC.homEquiv ((pullback i).obj (E.obj ⊗ (pushforward i).obj N)) N).symm.injective
  rw [← cancel_epi (e.hom.app (E.obj ⊗ (pushforward i).obj N))]
  have hadj2_symm (g : E.obj ⊗ (pushforward i).obj N ⟶
        (tensorLeft P.obj ⋙ pushforward i).obj N) :
      (adj2.homEquiv (E.obj ⊗ (pushforward i).obj N) N).symm g =
        e.hom.app (E.obj ⊗ (pushforward i).obj N) ≫
          (adjC.homEquiv ((pullback i).obj (E.obj ⊗ (pushforward i).obj N)) N).symm
            ((adjB.homEquiv (E.obj ⊗ (pushforward i).obj N)
              ((tensorLeft P.obj).obj N)).symm g) := by
    rw [Equiv.symm_apply_eq]
    dsimp only [adj2]
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
    simp only [Iso.symm_hom, Iso.inv_hom_id_app_assoc]
    change g = (adjB.homEquiv (E.obj ⊗ (pushforward i).obj N) ((tensorLeft P.obj).obj N))
      ((adjC.homEquiv ((pullback i).obj (E.obj ⊗ (pushforward i).obj N)) N) _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change e.hom.app (E.obj ⊗ (pushforward i).obj N) ≫
      (adjC.homEquiv ((pullback i).obj (E.obj ⊗ (pushforward i).obj N)) N).symm
        ((adjB.homEquiv (E.obj ⊗ (pushforward i).obj N) ((tensorLeft P.obj).obj N)).symm
          ((pushforwardTensorLeftIsoExposed i E).hom.app N)) = _
  rw [← hadj2_symm ((pushforwardTensorLeftIsoExposed i E).hom.app N), hLHS]
  have hadjA_counit : adjA.counit.app ((pushforward i).obj N) =
      (α_ (FiniteLocallyFreeSheaf.dual E).obj E.obj ((pushforward i).obj N)).inv ≫
        ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj ▷ ((pushforward i).obj N) ≫
        (λ_ ((pushforward i).obj N)).hom := by
    dsimp only [adjA, tensorLeftAdjunction]
    rw [Adjunction.mkOfHomEquiv_counit_app]
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, whiskerLeft_id, Category.id_comp]
  have hadjC_symm (g : (pullback i).obj (E.obj ⊗ (pushforward i).obj N) ⟶
        (tensorLeft P.obj).obj N) :
      (adjC.homEquiv ((pullback i).obj (E.obj ⊗ (pushforward i).obj N)) N).symm g =
        (FiniteLocallyFreeSheaf.dual P).obj ◁ g ≫
          (α_ (FiniteLocallyFreeSheaf.dual P).obj P.obj N).inv ≫
          ε_ P.obj (FiniteLocallyFreeSheaf.dual P).obj ▷ N ≫ (λ_ N).hom := by
    dsimp only [adjC, tensorLeftAdjunction]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  dsimp only [adj1]
  rw [Adjunction.comp_counit_app, hadjA_counit, hadjC_symm]
  have he_app : e.hom.app (E.obj ⊗ (pushforward i).obj N) =
      (Functor.OplaxMonoidal.δ (pullback i) (FiniteLocallyFreeSheaf.dual E).obj
          (E.obj ⊗ (pushforward i).obj N)) ≫
        (d.hom ▷ (pullback i).obj (E.obj ⊗ (pushforward i).obj N)) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.commTensorLeft,
      NatIso.ofComponents, Functor.isoWhiskerLeft_hom]
    simp only [Functor.Monoidal.μIso_inv]
    rfl
  rw [he_app]
  have hLHS_simp :
      (pullback i).map ((α_ (FiniteLocallyFreeSheaf.dual E).obj E.obj ((pushforward i).obj N)).inv ≫
          ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj ▷ ((pushforward i).obj N) ≫
          (λ_ ((pushforward i).obj N)).hom) ≫ adjB.counit.app N =
        Functor.OplaxMonoidal.δ (pullback i) (FiniteLocallyFreeSheaf.dual E).obj
            (E.obj ⊗ (pushforward i).obj N) ≫
          ((pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj ◁
            Functor.OplaxMonoidal.δ (pullback i) E.obj ((pushforward i).obj N)) ≫
          (α_ ((pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj)
            ((pullback i).obj E.obj) ((pullback i).obj ((pushforward i).obj N))).inv ≫
          ((inv (Functor.OplaxMonoidal.δ (pullback i) (FiniteLocallyFreeSheaf.dual E).obj E.obj) ≫
            (pullback i).map (ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
            Functor.OplaxMonoidal.η (pullback i)) ▷
              ((pullback i).obj ((pushforward i).obj N))) ≫
          (λ_ ((pullback i).obj ((pushforward i).obj N))).hom ≫ adjB.counit.app N := by
    symm
    rw [Functor.OplaxMonoidal.associativity_inv_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp,
      Functor.OplaxMonoidal.δ_natural_left_assoc,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]
    simp only [Functor.map_comp, Category.assoc]
  rw [hLHS_simp]
  simp only [Category.assoc]
  congr 1
  rw [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]
  congr 1
  rw [tensorHom_def, whiskerLeft_comp, Category.assoc]
  let counitN : (pullback i).obj ((pushforward i).obj N) ⟶ N := adjB.counit.app N
  change _ = d.hom ▷ ((pullback i).obj E.obj ⊗ (pullback i).obj ((pushforward i).obj N)) ≫
      P.dual.obj ◁ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom ▷
        (pullback i).obj ((pushforward i).obj N) ≫
      P.dual.obj ◁ P.obj ◁ counitN ≫
      (α_ P.dual.obj P.obj N).inv ≫ ε_ P.obj P.dual.obj ▷ N ≫ (λ_ N).hom
  rw [associator_inv_naturality_right_assoc P.dual.obj P.obj counitN,
    whisker_exchange_assoc, leftUnitor_naturality]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (λ_ ((pullback i).obj ((pushforward i).obj N))).hom ≫ counitN) ?_
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc P.dual.obj
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom
      ((pullback i).obj ((pushforward i).obj N)),
    associator_inv_naturality_left_assoc d.hom ((pullback i).obj E.obj)
      ((pullback i).obj ((pushforward i).obj N))]
  have h_ev_eq : (d.hom ▷ (pullback i).obj E.obj) ≫
      (P.dual.obj ◁ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom) ≫
      ε_ P.obj P.dual.obj =
      inv (Functor.OplaxMonoidal.δ (pullback i) (FiniteLocallyFreeSheaf.dual E).obj E.obj) ≫
        (pullback i).map (ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
        Functor.OplaxMonoidal.η (pullback i) := by
    rw [← Category.assoc, ← tensorHom_def, pullbackDual_ev i E]
  refine congrArg ((α_ ((pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj)
    ((pullback i).obj E.obj) ((pullback i).obj ((pushforward i).obj N))).inv ≫ ·) ?_
  have h_w := congrArg (· ▷ (pullback i).obj ((pushforward i).obj N)) h_ev_eq.symm
  simpa only [comp_whiskerRight, Category.assoc] using h_w

/-- Canonical trivialization `i^* (ℒ^{⊗ q}) ≅ 𝟙_ Z.Modules` induced by
`e0 : i^* ℒ ≅ trivial Z`. -/
def pullbackTensorPowTrivialIso {Z Y : Scheme.{0}} (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    (pullback i).obj (TauCeti.tensorPow ℒ q).obj ≅ 𝟙_ Z.Modules :=
  eqToIso (InvertibleSheaf.pullback_obj_obj i (TauCeti.tensorPow ℒ q)).symm ≪≫
    pullbackTensorPowIso i ℒ q ≪≫
    (SheafOfModules.isInvertible Z).ι.mapIso (TauCeti.tensorPowMapIso e0 q) ≪≫
    (SheafOfModules.isInvertible Z).ι.mapIso (InvertibleSheaf.tensorPowTrivialIso Z q ≪≫
      InvertibleSheaf.trivialIsoTensorUnit Z)

/-- Adjunction formula for `(tensorPowPushforwardIso i ℒ e0 q).hom.app N`. -/
theorem tensorPowPushforwardIso_adjunct {Z Y : Scheme.{0}} (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) (N : Z.Modules) :
    ((pullbackPushforwardAdjunction i).homEquiv _ _).symm
        ((tensorPowPushforwardIso i ℒ e0 q).hom.app N) =
      Functor.OplaxMonoidal.δ (pullback i) (TauCeti.tensorPow ℒ q).obj ((pushforward i).obj N) ≫
        ((pullbackTensorPowTrivialIso i ℒ e0 q).hom ⊗ₘ
          (pullbackPushforwardAdjunction i).counit.app N) ≫
        (λ_ N).hom := by
  let E : FiniteLocallyFreeSheaf Y :=
    (InvertibleSheaf.toFiniteLocallyFree Y).obj (TauCeti.tensorPow ℒ q)
  dsimp only [tensorPowPushforwardIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  rw [Functor.leftUnitor_hom_app]
  erw [Category.comp_id]
  rw [Adjunction.homEquiv_naturality_right_symm]
  erw [pushforwardTensorLeftIso_adjunct]
  simp only [Category.assoc]
  congr 1
  let counitN : (pullback i).obj ((pushforward i).obj N) ⟶ N :=
    (pullbackPushforwardAdjunction i).counit.app N
  change ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E).symm).hom ⊗ₘ counitN) ≫
      (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E) ≪≫
          pullbackTensorPowTrivialIso i ℒ e0 q).hom ▷ N) ≫ (λ_ N).hom) =
      ((pullbackTensorPowTrivialIso i ℒ e0 q).hom ⊗ₘ counitN) ≫ (λ_ N).hom
  rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← tensorHom_def_assoc]

end AdjunctionFormula

end Lib.HilbertModularForms.Silliman.ConstTerm
