module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ConjTensorLeft
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommChart
public import Lib.HilbertModularForms.Silliman.DegreeOne.ProjectionFormulaComp
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Abstract Projection-Formula Gluing Lemmas (`g = 1`)

Polymorphic categorical lemmas for collapsing nested `pfTensorLeftIso` compositions across:
1. `whiskerLeft_comp_pfTensorLeftIso`: adjunction formula for `(E ◁ π) ≫ pfTensorLeftIso`.
2. `pfTensorLeftIso_comp_solve`: inverse form of `pfTensorLeftIso_comp`.
3. `pfTensorLeftIso_colim_twist_step`: 3-step collapse along `colι ≫ e0 ≫ πMid`.
4. `pfTensorLeftIso_triv_sq_comm`: commutative square `iU ≫ π = q ≫ iV` with compatible
   trivializations `e_X` and `e_V`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractCommGlue

universe u

lemma whiskerLeft_comp_pfTensorLeftIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (A : Y.Modules) (B : X.Modules)
    (π : A ⟶ (Scheme.Modules.pushforward f).obj B) :
    (E.obj ◁ π) ≫ (pfTensorLeftIso f E).hom.app B =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (E.obj ⊗ A)
        (((FiniteLocallyFreeSheaf.pullback f).obj E).obj ⊗ B)
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj A ≫
          ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm).hom ⊗ₘ
            ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv A B).symm π)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv (E.obj ⊗ A) (((FiniteLocallyFreeSheaf.pullback f).obj E).obj ⊗ B)).symm.injective
  rw [Equiv.symm_apply_apply, adj.homEquiv_naturality_left_symm, pfTensorLeftIso_hom_app_eq f E B]
  dsimp only [adj, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, ← Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_right (Scheme.Modules.pullback f) E.obj π,
    Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    ← Adjunction.homEquiv_counit]

lemma pfTensorLeftIso_comp_solve {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) (M : X.Modules) :
    (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
        (Scheme.Modules.pushforward g).map
          ((pfTensorLeftIso f ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom.app M) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app _ =
      (E.obj ◁ (Scheme.Modules.pushforwardComp f g).hom.app M) ≫
        (pfTensorLeftIso (f ≫ g) E).hom.app M ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
            ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).inv) ▷ M) := by
  rw [pfTensorLeftIso_comp f g E M]
  simp only [Category.assoc]
  rw [← Category.assoc (E.obj ◁ _), ← whiskerLeft_comp, Iso.hom_inv_id_app,
    whiskerLeft_id, Category.id_comp, ← Functor.map_comp, ← comp_whiskerRight,
    Iso.hom_inv_id, id_whiskerRight]
  simp

lemma pfTensorLeftIso_colim_twist_step {X C Y0 Y : Scheme.{u}}
    (colι : X ⟶ C) (e0 : C ⟶ Y0) (πMid : Y0 ⟶ Y)
    (E_Y : FiniteLocallyFreeSheaf Y) (E_y0 : FiniteLocallyFreeSheaf Y0)
    (L_C : C.Modules) (L_X : X.Modules)
    (e_mid : (FiniteLocallyFreeSheaf.pullback πMid).obj E_Y ≅ E_y0)
    (e_C : ((FiniteLocallyFreeSheaf.pullback e0).obj E_y0).obj ≅ L_C)
    (e_col : (Scheme.Modules.pullback colι).obj L_C ≅ L_X)
    (D D' : C.Modules) (D_X D'_X : X.Modules)
    (πD : D ⟶ (Scheme.Modules.pushforward colι).obj D_X)
    (πD' : D' ⟶ (Scheme.Modules.pushforward colι).obj D'_X)
    (tw_C : L_C ⊗ D ⟶ D') (tw_X : L_X ⊗ D_X ⟶ D'_X)
    (htw : tw_C ≫ πD' = (Scheme.Modules.pullbackPushforwardAdjunction colι).homEquiv _ _
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback colι) L_C D ≫
        (e_col.hom ⊗ₘ ((Scheme.Modules.pullbackPushforwardAdjunction colι).homEquiv D D_X).symm πD) ≫
        tw_X)) :
    let π := colι ≫ e0 ≫ πMid
    let ρ : ∀ (M : C.Modules) (M_X : X.Modules), (M ⟶ (Scheme.Modules.pushforward colι).obj M_X) →
        ((Scheme.Modules.pushforward πMid).obj ((Scheme.Modules.pushforward e0).obj M) ⟶
          (Scheme.Modules.pushforward π).obj M_X) :=
      fun _ M_X πM ↦
        (Scheme.Modules.pushforward πMid).map
            ((Scheme.Modules.pushforward e0).map πM ≫
              (Scheme.Modules.pushforwardComp colι e0).hom.app M_X) ≫
          (Scheme.Modules.pushforwardComp (colι ≫ e0) πMid).hom.app M_X ≫
          (Scheme.Modules.pushforwardCongr (Category.assoc colι e0 πMid)).hom.app M_X
    let E_1 := (FiniteLocallyFreeSheaf.pullback πMid).obj E_Y
    let E_2 := (FiniteLocallyFreeSheaf.pullback e0).obj E_1
    let κ_1 : ((FiniteLocallyFreeSheaf.pullback (colι ≫ e0)).obj E_1).obj ⟶
        ((FiniteLocallyFreeSheaf.pullback colι).obj E_2).obj :=
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackComp colι e0).app E_1)).inv
    let κ_2 : ((FiniteLocallyFreeSheaf.pullback ((colι ≫ e0) ≫ πMid)).obj E_Y).obj ⟶
        ((FiniteLocallyFreeSheaf.pullback (colι ≫ e0)).obj E_1).obj :=
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackComp (colι ≫ e0) πMid).app E_Y)).inv
    let e_tot : ((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ⟶ L_X :=
      eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E_Y).obj)
          (Category.assoc colι e0 πMid).symm) ≫
        κ_2 ≫ κ_1 ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj colι E_2) ≫
        (Scheme.Modules.pullback colι).map
          (((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom) ≫
        e_col.hom
    (pfTensorLeftIso πMid E_Y).hom.app ((Scheme.Modules.pushforward e0).obj D) ≫
        (Scheme.Modules.pushforward πMid).map
          ((e_mid.hom.hom ▷ (Scheme.Modules.pushforward e0).obj D) ≫
            (pfTensorLeftIso e0 E_y0).hom.app D ≫
            (Scheme.Modules.pushforward e0).map ((e_C.hom ▷ D) ≫ tw_C)) ≫
        ρ D' D'_X πD' =
      (E_Y.obj ◁ ρ D D_X πD) ≫ (pfTensorLeftIso π E_Y).hom.app D_X ≫
        (Scheme.Modules.pushforward π).map ((e_tot ▷ D_X) ≫ tw_X) := by
  intro π ρ E_1 E_2 κ_1 κ_2 e_tot
  let adj := Scheme.Modules.pullbackPushforwardAdjunction colι
  let f_C : E_2.obj ⟶ L_C := ((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom
  let e_3 : ((FiniteLocallyFreeSheaf.pullback colι).obj E_2).obj ⟶ L_X :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj colι E_2) ≫
      (Scheme.Modules.pullback colι).map f_C ≫ e_col.hom
  have hcol_step : (f_C ▷ D) ≫ tw_C ≫ πD' =
      (E_2.obj ◁ πD) ≫ (pfTensorLeftIso colι E_2).hom.app D_X ≫
        (Scheme.Modules.pushforward colι).map ((e_3 ▷ D_X) ≫ tw_X) := by
    rw [htw, ← adj.homEquiv_naturality_left (f_C ▷ D), ← Category.assoc (E_2.obj ◁ πD),
      whiskerLeft_comp_pfTensorLeftIso colι E_2 D D_X πD, ← adj.homEquiv_naturality_right]
    refine congrArg (adj.homEquiv _ _) ?_
    rw [← Category.assoc ((Scheme.Modules.pullback colι).map (f_C ▷ D)),
      ← Functor.OplaxMonoidal.δ_natural_left (Scheme.Modules.pullback colι) f_C D,
      Category.assoc, Category.assoc]
    refine congrArg (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback colι) E_2.obj D ≫ ·) ?_
    rw [← Category.assoc ((Scheme.Modules.pullback colι).map f_C ▷ _),
      ← tensorHom_id ((Scheme.Modules.pullback colι).map f_C) _, tensorHom_comp_tensorHom,
      Category.id_comp, ← Category.assoc _ (e_3 ▷ D_X), ← tensorHom_id e_3 D_X,
      tensorHom_comp_tensorHom, Category.comp_id]
    congr 2; dsimp only [e_3, eqToIso.hom]; rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  dsimp only [ρ]
  rw [← Category.assoc ((Scheme.Modules.pushforward πMid).map _),
    ← (Scheme.Modules.pushforward πMid).map_comp]
  have hmid : (e_mid.hom.hom ▷ (Scheme.Modules.pushforward e0).obj D) ≫
        (pfTensorLeftIso e0 E_y0).hom.app D ≫
        (Scheme.Modules.pushforward e0).map ((e_C.hom ▷ D) ≫ tw_C) ≫
        (Scheme.Modules.pushforward e0).map πD' ≫
        (Scheme.Modules.pushforwardComp colι e0).hom.app D'_X =
      (E_1.obj ◁ ((Scheme.Modules.pushforward e0).map πD ≫
          (Scheme.Modules.pushforwardComp colι e0).hom.app D_X)) ≫
        (pfTensorLeftIso (colι ≫ e0) E_1).hom.app D_X ≫
        (Scheme.Modules.pushforward (colι ≫ e0)).map (((κ_1 ≫ e_3) ▷ D_X) ≫ tw_X) := by
    rw [← Category.assoc (e_mid.hom.hom ▷ _), pfTensorLeftIso_hom_natural_left e0 e_mid.hom D]
    simp only [Category.assoc]
    rw [← (Scheme.Modules.pushforward e0).map_comp_assoc,
      ← (Scheme.Modules.pushforward e0).map_comp_assoc,
      Category.assoc (((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ▷ D),
      Category.assoc (e_C.hom ▷ D),
      ← Category.assoc (((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ▷ D),
      ← comp_whiskerRight, show ((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom = f_C from rfl,
      hcol_step]
    rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    have hnat_e0 := (pfTensorLeftIso e0 E_1).hom.naturality πD
    dsimp only [Functor.comp_obj, Functor.comp_map, tensorLeft, curriedTensor_obj_map] at hnat_e0
    rw [← reassoc_of% hnat_e0, whiskerLeft_comp]
    simp only [Category.assoc]
    refine congrArg ((E_1.obj ◁ (Scheme.Modules.pushforward e0).map πD) ≫ ·) ?_
    have hnat_c := (Scheme.Modules.pushforwardComp colι e0).hom.naturality ((e_3 ▷ D_X) ≫ tw_X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_c
    have hsolve1 := reassoc_of% (pfTensorLeftIso_comp_solve colι e0 E_1 D_X)
    dsimp only [tensorLeft, curriedTensor_obj_obj] at hsolve1
    rw [hnat_c, hsolve1, ← Functor.map_comp, ← comp_whiskerRight_assoc]
  simp only [Category.assoc] at hmid ⊢
  rw [hmid, (Scheme.Modules.pushforward πMid).map_comp, (Scheme.Modules.pushforward πMid).map_comp]
  simp only [Category.assoc]
  have hnat_mid := (pfTensorLeftIso πMid E_Y).hom.naturality
    ((Scheme.Modules.pushforward e0).map πD ≫ (Scheme.Modules.pushforwardComp colι e0).hom.app D_X)
  dsimp only [Functor.comp_obj, Functor.comp_map, tensorLeft, curriedTensor_obj_map] at hnat_mid
  rw [← reassoc_of% hnat_mid, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  refine congrArg ((E_Y.obj ◁ _) ≫ ·) ?_
  have hnat_c2 := (Scheme.Modules.pushforwardComp (colι ≫ e0) πMid).hom.naturality
    (((κ_1 ≫ e_3) ▷ D_X) ≫ tw_X)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_c2
  have hsolve2 := reassoc_of% (pfTensorLeftIso_comp_solve (colι ≫ e0) πMid E_Y D_X)
  dsimp only [tensorLeft, curriedTensor_obj_obj] at hsolve2
  rw [reassoc_of% hnat_c2, hsolve2]
  refine congrArg ((E_Y.obj ◁ (Scheme.Modules.pushforwardComp (colι ≫ e0) πMid).hom.app D_X) ≫ ·) ?_
  have hnat_cg := (Scheme.Modules.pushforwardCongr (Category.assoc colι e0 πMid)).hom.naturality
    ((κ_2 ▷ D_X) ≫ ((κ_1 ≫ e_3) ▷ D_X) ≫ tw_X)
  have heq_cg := reassoc_of% (pfTensorLeftIso_eq_of_eq (Category.assoc colι e0 πMid) E_Y D_X)
  dsimp only [tensorLeft, curriedTensor_obj_obj] at heq_cg
  rw [← Functor.map_comp_assoc, hnat_cg, heq_cg]
  simp only [← Functor.map_comp, ← comp_whiskerRight_assoc]
  rfl

lemma pfTensorLeftIso_triv_sq_comm {U V X Y : Scheme.{u}}
    (q : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y) (π : X ⟶ Y) (hsq : iU ≫ π = q ≫ iV)
    (E_Y : FiniteLocallyFreeSheaf Y) (M_U : U.Modules) (M_V : V.Modules)
    (e_qM : (Scheme.Modules.pushforward q).obj M_U ⟶ M_V)
    (e_X : ((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ≅ 𝟙_ X.Modules)
    (e_V : ((FiniteLocallyFreeSheaf.pullback iV).obj E_Y).obj ≅ 𝟙_ V.Modules)
    (hcompat : (Scheme.Modules.pullbackCongr hsq.symm).hom.app E_Y.obj ≫
        (Scheme.Modules.pullbackComp iU π).inv.app E_Y.obj ≫
        (Scheme.Modules.pullback iU).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫ e_X.hom) ≫
        (Scheme.Modules.pullbackObjUnitIso iU).hom =
      (Scheme.Modules.pullbackComp q iV).inv.app E_Y.obj ≫
        (Scheme.Modules.pullback q).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj iV E_Y).symm ≫ e_V.hom) ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom) :
    let e_full : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward iU).obj M_U) ⟶
        (Scheme.Modules.pushforward iV).obj M_V :=
      (Scheme.Modules.pushforwardComp iU π).hom.app M_U ≫
        (Scheme.Modules.pushforwardCongr hsq).hom.app M_U ≫
        (Scheme.Modules.pushforwardComp q iV).inv.app M_U ≫
        (Scheme.Modules.pushforward iV).map e_qM
    (pfTensorLeftIso π E_Y).hom.app ((Scheme.Modules.pushforward iU).obj M_U) ≫
        (Scheme.Modules.pushforward π).map
          ((e_X.hom ▷ (Scheme.Modules.pushforward iU).obj M_U) ≫
            (λ_ ((Scheme.Modules.pushforward iU).obj M_U)).hom) ≫
        e_full =
      (E_Y.obj ◁ e_full) ≫ (pfTensorLeftIso iV E_Y).hom.app M_V ≫
        (Scheme.Modules.pushforward iV).map ((e_V.hom ▷ M_V) ≫ (λ_ M_V).hom) := by
  intro e_full
  let E_X := (FiniteLocallyFreeSheaf.pullback π).obj E_Y
  let E_V := (FiniteLocallyFreeSheaf.pullback iV).obj E_Y
  let e_U1 : ((FiniteLocallyFreeSheaf.pullback iU).obj E_X).obj ⟶ 𝟙_ U.Modules :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj iU E_X) ≫
      (Scheme.Modules.pullback iU).map e_X.hom ≫ (Scheme.Modules.pullbackObjUnitIso iU).hom
  let e_U2 : ((FiniteLocallyFreeSheaf.pullback q).obj E_V).obj ⟶ 𝟙_ U.Modules :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q E_V) ≫
      (Scheme.Modules.pullback q).map e_V.hom ≫ (Scheme.Modules.pullbackObjUnitIso q).hom
  let κ_U1 : ((FiniteLocallyFreeSheaf.pullback (iU ≫ π)).obj E_Y).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback iU).obj E_X).obj :=
    ((Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp iU π).app E_Y)).inv
  let κ_U2 : ((FiniteLocallyFreeSheaf.pullback (q ≫ iV)).obj E_Y).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback q).obj E_V).obj :=
    ((Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp q iV).app E_Y)).inv
  have htriv_X := pfTensorLeftIso_of_trivial iU E_X e_X M_U
  have htriv_V := pfTensorLeftIso_of_trivial q E_V e_V M_U
  have hmap_eq : ∀ {A B : Scheme.{u}} (f : A ⟶ B) {M₁ M₂ : B.Modules} (p : M₁ = M₂),
      (Scheme.Modules.pullback f).map (eqToHom p) =
        eqToHom (congrArg (Scheme.Modules.pullback f).obj p) := fun _ _ _ p ↦ by subst p; simp
  have hκ_inv : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (E : FiniteLocallyFreeSheaf C),
      ((Scheme.Modules.isFiniteLocallyFree A).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).inv =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g) E) ≫
        (Scheme.Modules.pullbackComp f g).inv.app E.obj ≫
        (Scheme.Modules.pullback f).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).symm := by
    intro A B C f g E
    rw [← cancel_epi ((Scheme.Modules.isFiniteLocallyFree A).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).hom, Iso.hom_inv_id]
    symm
    change ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.app E).hom ≫ _ = _
    rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_app_assoc, hmap_eq, eqToHom_trans]; rfl
  have hU_eq : eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E_Y).obj) hsq.symm) ≫
        κ_U1 ≫ e_U1 = κ_U2 ≫ e_U2 := by
    dsimp only [κ_U1, κ_U2, e_U1, e_U2, E_X, E_V]
    rw [hκ_inv iU π E_Y, hκ_inv q iV E_Y]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp_assoc]
    have hcg : eqToHom (Eq.trans (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E_Y).obj) hsq.symm)
          (FiniteLocallyFreeSheaf.pullback_obj_obj (iU ≫ π) E_Y)) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (q ≫ iV) E_Y) ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E_Y.obj := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hcg, Category.assoc, hcompat]
  dsimp only [e_full]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [htriv_X, (Scheme.Modules.pushforward π).map_comp_assoc]
  have hnat_c1 := (Scheme.Modules.pushforwardComp iU π).hom.naturality ((e_U1 ▷ M_U) ≫ (λ_ M_U).hom)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_c1
  have hsolve_U := reassoc_of% (pfTensorLeftIso_comp_solve iU π E_Y M_U)
  dsimp only [tensorLeft, curriedTensor_obj_obj] at hsolve_U
  rw [← Category.assoc _ ((Scheme.Modules.pushforwardComp iU π).hom.app M_U), hnat_c1,
    Category.assoc ((Scheme.Modules.pushforwardComp iU π).hom.app _), hsolve_U]
  refine congrArg ((E_Y.obj ◁ (Scheme.Modules.pushforwardComp iU π).hom.app M_U) ≫ ·) ?_
  have hnat_cg := (Scheme.Modules.pushforwardCongr hsq).hom.naturality
    ((κ_U1 ▷ M_U) ≫ (e_U1 ▷ M_U) ≫ (λ_ M_U).hom)
  have heq_cg := reassoc_of% (pfTensorLeftIso_eq_of_eq hsq E_Y M_U)
  dsimp only [tensorLeft, curriedTensor_obj_obj] at heq_cg
  rw [← Functor.map_comp_assoc, reassoc_of% hnat_cg, heq_cg]
  refine congrArg ((E_Y.obj ◁ (Scheme.Modules.pushforwardCongr hsq).hom.app M_U) ≫ ·) ?_
  rw [← Functor.map_comp_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc (eqToHom _), hU_eq, comp_whiskerRight_assoc, Functor.map_comp_assoc]
  have hnat_c2 := (Scheme.Modules.pushforwardComp q iV).inv.naturality ((e_U2 ▷ M_U) ≫ (λ_ M_U).hom)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_c2
  rw [reassoc_of% hnat_c2]
  have hsolve_V := pfTensorLeftIso_comp_solve q iV E_Y M_U
  have hV_inv : (pfTensorLeftIso (q ≫ iV) E_Y).hom.app M_U ≫
        (Scheme.Modules.pushforward (q ≫ iV)).map (κ_U2 ▷ M_U) ≫
        (Scheme.Modules.pushforwardComp q iV).inv.app _ =
      (E_Y.obj ◁ (Scheme.Modules.pushforwardComp q iV).inv.app M_U) ≫
        (pfTensorLeftIso iV E_Y).hom.app ((Scheme.Modules.pushforward q).obj M_U) ≫
        (Scheme.Modules.pushforward iV).map ((pfTensorLeftIso q E_V).hom.app M_U) := by
    rw [← cancel_epi (E_Y.obj ◁ (Scheme.Modules.pushforwardComp q iV).hom.app M_U),
      ← whiskerLeft_comp_assoc, Iso.hom_inv_id_app, whiskerLeft_id, Category.id_comp,
      ← cancel_mono ((Scheme.Modules.pushforwardComp q iV).hom.app _)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hsolve_V.symm
  rw [reassoc_of% hV_inv]
  refine congrArg ((E_Y.obj ◁ (Scheme.Modules.pushforwardComp q iV).inv.app M_U) ≫ ·) ?_
  rw [← (Scheme.Modules.pushforward iV).map_comp_assoc, ← htriv_V,
    ← (Scheme.Modules.pushforward iV).map_comp]
  have hnat_eV : ((e_V.hom ▷ (Scheme.Modules.pushforward q).obj M_U) ≫
        (λ_ ((Scheme.Modules.pushforward q).obj M_U)).hom) ≫ e_qM =
      (E_V.obj ◁ e_qM) ≫ (e_V.hom ▷ M_V) ≫ (λ_ M_V).hom := by
    rw [Category.assoc, ← MonoidalCategory.leftUnitor_naturality e_qM,
      ← Category.assoc (e_V.hom ▷ _), ← whisker_exchange, Category.assoc]
  have hnat_iV := (pfTensorLeftIso iV E_Y).hom.naturality e_qM
  dsimp only [Functor.comp_obj, Functor.comp_map, tensorLeft, curriedTensor_obj_map] at hnat_iV
  rw [hnat_eV, (Scheme.Modules.pushforward iV).map_comp, ← reassoc_of% hnat_iV]

end AbstractCommGlue

end Lib.HilbertModularForms.Silliman.DegreeOne
