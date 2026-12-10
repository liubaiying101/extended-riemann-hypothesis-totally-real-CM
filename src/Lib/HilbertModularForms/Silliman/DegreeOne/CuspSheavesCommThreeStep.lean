module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommCoherence
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommGlue
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwist
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Three-Step Pullback Twist Coherence (`g = 1`)

Proves `e_tot_eq_pullbackTwistIso`, identifying the 3-step pullback composition along
`colι ≫ e0 ≫ πMid` with `pullbackTwistIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section PullbackTwistThreeStep

private lemma pullback_map_eqToHom' {X Y : Scheme.{0}} (f : X ⟶ Y) {A B : Y.Modules} (p : A = B) :
    (Scheme.Modules.pullback f).map (eqToHom p) =
      eqToHom (congrArg (Scheme.Modules.pullback f).obj p) := by subst p; simp

private lemma flf_pullbackComp_inv_eq {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (E : FiniteLocallyFreeSheaf C) :
    ((Scheme.Modules.isFiniteLocallyFree A).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).inv =
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g) E) ≫
      (Scheme.Modules.pullbackComp f g).inv.app E.obj ≫
      (Scheme.Modules.pullback f).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((FiniteLocallyFreeSheaf.pullback g).obj E)).symm := by
  rw [← cancel_epi ((Scheme.Modules.isFiniteLocallyFree A).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).hom, Iso.hom_inv_id]
  symm
  change ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.app E).hom ≫ _ = _
  rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_app_assoc, pullback_map_eqToHom', eqToHom_trans]; rfl

lemma e_tot_eq_pullbackTwistIso {X C Y0 Y Z W : Scheme.{0}}
    (colι : X ⟶ C) (e0 : C ⟶ Y0) (πMid : Y0 ⟶ Y) (ν0 : Y0 ⟶ Z) (g : Y ⟶ W) (f : Z ⟶ W)
    (hY0 : πMid ≫ g = ν0 ≫ f)
    (E_Y : FiniteLocallyFreeSheaf Y) (E₀ : FiniteLocallyFreeSheaf Z) (M : W.Modules)
    (e1 : E_Y.obj ≅ (Scheme.Modules.pullback g).obj M)
    (e2 : (Scheme.Modules.pullback f).obj M ≅ E₀.obj) :
    let π := colι ≫ e0 ≫ πMid
    let νC := e0 ≫ ν0
    let νX := colι ≫ νC
    let hX : π ≫ g = νX ≫ f := by
      dsimp only [π, νX, νC]; simp only [Category.assoc, hY0]
    let E_1 := (FiniteLocallyFreeSheaf.pullback πMid).obj E_Y
    let E_2 := (FiniteLocallyFreeSheaf.pullback e0).obj E_1
    let E_y0 := (FiniteLocallyFreeSheaf.pullback ν0).obj E₀
    let e_ey0 : (Scheme.Modules.pullback ν0).obj E₀.obj ≅ E_y0.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ν0 E₀).symm
    let e_mid_mod : E_1.obj ≅ E_y0.obj :=
      pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2 ≪≫ e_ey0
    let e_mid : E_1 ≅ E_y0 := (Scheme.Modules.isFiniteLocallyFree Y0).ι.preimageIso e_mid_mod
    let e_C : ((FiniteLocallyFreeSheaf.pullback e0).obj E_y0).obj ≅
        (Scheme.Modules.pullback νC).obj E₀.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e0 E_y0) ≪≫
        (Scheme.Modules.pullback e0).mapIso e_ey0.symm ≪≫
        (Scheme.Modules.pullbackComp e0 ν0).app E₀.obj
    let e_col : (Scheme.Modules.pullback colι).obj ((Scheme.Modules.pullback νC).obj E₀.obj) ≅
        (Scheme.Modules.pullback νX).obj E₀.obj :=
      (Scheme.Modules.pullbackComp colι νC).app E₀.obj
    let κ_1 := ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp colι e0).app E_1)).inv
    let κ_2 := ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp (colι ≫ e0) πMid).app E_Y)).inv
    eqToHom (congrArg (fun k ↦ ((FiniteLocallyFreeSheaf.pullback k).obj E_Y).obj)
        (Category.assoc colι e0 πMid).symm) ≫
      κ_2 ≫ κ_1 ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj colι E_2) ≫
      (Scheme.Modules.pullback colι).map
        (((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom) ≫ e_col.hom =
      (pullbackTwistIso π νX g f hX E_Y M E₀.obj e1 e2).hom := by
  intro π νC νX hX E_1 E_2 E_y0 e_ey0 e_mid_mod e_mid e_C e_col κ_1 κ_2
  have he_mid_hom : e_mid.hom.hom =
      (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom ≫ e_ey0.hom :=
    Functor.map_preimage (Scheme.Modules.isFiniteLocallyFree Y0).ι e_mid_mod.hom
  have hinner : ((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj e0 E_1) ≫
        (Scheme.Modules.pullback e0).map
          (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom ≫
        (Scheme.Modules.pullbackComp e0 ν0).hom.app E₀.obj := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    dsimp only [e_C, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, eqToIso.hom, Functor.mapIso_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← (Scheme.Modules.pullback e0).map_comp_assoc, he_mid_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  dsimp only [κ_1, κ_2, e_col, Iso.app_hom]
  rw [hinner, flf_pullbackComp_inv_eq colι e0 E_1, flf_pullbackComp_inv_eq (colι ≫ e0) πMid E_Y]
  simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    pullback_map_eqToHom']
  have hstep1 : eqToHom (Eq.trans (congrArg (fun k ↦ ((FiniteLocallyFreeSheaf.pullback k).obj E_Y).obj)
        (Category.assoc colι e0 πMid).symm)
      (FiniteLocallyFreeSheaf.pullback_obj_obj ((colι ≫ e0) ≫ πMid) E_Y)) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y) ≫
        (Scheme.Modules.pullbackCongr (Category.assoc colι e0 πMid).symm).hom.app E_Y.obj := by
    simp [Scheme.Modules.pullbackCongr]
  rw [hstep1, Category.assoc]
  have hcomp_col : (Scheme.Modules.pullbackComp colι e0).inv.app E_1.obj ≫
        (Scheme.Modules.pullback colι).map
          ((Scheme.Modules.pullback e0).map
            (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom) =
      (Scheme.Modules.pullback (colι ≫ e0)).map
          (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom ≫
        (Scheme.Modules.pullbackComp colι e0).inv.app ((Scheme.Modules.pullback ν0).obj E₀.obj) :=
    ((Scheme.Modules.pullbackComp colι e0).inv.naturality
      (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom).symm
  have hcomp_col2 : (Scheme.Modules.pullbackComp colι e0).inv.app ((Scheme.Modules.pullback ν0).obj E₀.obj) ≫
        (Scheme.Modules.pullback colι).map ((Scheme.Modules.pullbackComp e0 ν0).hom.app E₀.obj) ≫
        (Scheme.Modules.pullbackComp colι νC).hom.app E₀.obj =
      (Scheme.Modules.pullbackComp (colι ≫ e0) ν0).hom.app E₀.obj ≫
        (Scheme.Modules.pullbackCongr (Category.assoc colι e0 ν0)).hom.app E₀.obj := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp colι e0).hom.app _), Iso.hom_inv_id_app_assoc,
      Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [reassoc_of% hcomp_col, hcomp_col2]
  have hpb_tw := pullbackTwistIso_comp_compat (𝟙 X) (colι ≫ e0) π πMid ν0 νX g f
    (by simp [π]) hY0 hX (by simp [νX, νC]) E_Y M E₀.obj e1 e2
  have hpb_id : ∀ {T : Scheme.{0}} (u : X ⟶ T) (A : T.Modules),
      (Scheme.Modules.pullbackComp (𝟙 X) u).inv.app A =
      (Scheme.Modules.pullbackCongr (Category.id_comp u)).hom.app A ≫
        (Scheme.Modules.pullbackId X).inv.app _ := fun u A ↦ by
    rw [← cancel_mono ((Scheme.Modules.pullbackId X).hom.app _), Category.assoc,
      Iso.inv_hom_id_app]
    dsimp only [Functor.id_obj]
    rw [Category.comp_id, Scheme.Modules.pseudofunctor_right_unitality_app]
    simp [Scheme.Modules.pullbackCongr]
  have hcancel_eq : eqToHom (congrArg (Scheme.Modules.pullback (colι ≫ e0)).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj πMid E_Y).symm) ≫
      (Scheme.Modules.pullback (colι ≫ e0)).map
        (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom =
      (Scheme.Modules.pullback (colι ≫ e0)).map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj πMid E_Y).symm ≫
          (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom) := by
    rw [Functor.map_comp, pullback_map_eqToHom']
  rw [reassoc_of% hcancel_eq]
  have hmid_main : (Scheme.Modules.pullbackCongr (Category.assoc colι e0 πMid).symm).hom.app E_Y.obj ≫
        (Scheme.Modules.pullbackComp (colι ≫ e0) πMid).inv.app E_Y.obj ≫
        (Scheme.Modules.pullback (colι ≫ e0)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj πMid E_Y).symm ≫
            (pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2).hom) ≫
        (Scheme.Modules.pullbackComp (colι ≫ e0) ν0).hom.app E₀.obj ≫
        (Scheme.Modules.pullbackCongr (Category.assoc colι e0 ν0)).hom.app E₀.obj =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫
        (pullbackTwistIso π νX g f hX E_Y M E₀.obj e1 e2).hom := by
    have hpb' := congrArg (· ≫ (Scheme.Modules.pullbackCongr (Category.assoc colι e0 ν0)).hom.app E₀.obj) hpb_tw
    simp only [Category.assoc] at hpb'
    have hrhs_simp : (Scheme.Modules.pullbackComp (𝟙 X) π).inv.app E_Y.obj ≫
          (Scheme.Modules.pullback (𝟙 X)).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫
              (pullbackTwistIso π νX g f hX E_Y M E₀.obj e1 e2).hom) ≫
          (Scheme.Modules.pullbackComp (𝟙 X) νX).hom.app E₀.obj ≫
          (Scheme.Modules.pullbackCongr (by simp [νX, νC] : (colι ≫ e0) ≫ ν0 = 𝟙 X ≫ νX).symm).hom.app E₀.obj ≫
          (Scheme.Modules.pullbackCongr (Category.assoc colι e0 ν0)).hom.app E₀.obj =
        (Scheme.Modules.pullbackCongr (Category.id_comp π)).hom.app E_Y.obj ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫
          (pullbackTwistIso π νX g f hX E_Y M E₀.obj e1 e2).hom := by
      have hnat_id := (Scheme.Modules.pullbackId X).inv.naturality
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫
          (pullbackTwistIso π νX g f hX E_Y M E₀.obj e1 e2).hom)
      dsimp only [Functor.id_obj, Functor.id_map] at hnat_id
      rw [hpb_id π E_Y.obj, Category.assoc, ← reassoc_of% hnat_id]
      have hpb_id_hom : (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback νX).obj E₀.obj) ≫
            (Scheme.Modules.pullbackComp (𝟙 X) νX).hom.app E₀.obj =
          (Scheme.Modules.pullbackCongr (Category.id_comp νX).symm).hom.app E₀.obj := by
        rw [← cancel_epi ((Scheme.Modules.pullbackCongr (Category.id_comp νX)).hom.app E₀.obj)]
        calc _ = ((Scheme.Modules.pullbackCongr (Category.id_comp νX)).hom.app E₀.obj ≫
                (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback νX).obj E₀.obj)) ≫
                (Scheme.Modules.pullbackComp (𝟙 X) νX).hom.app E₀.obj := (Category.assoc _ _ _).symm
          _ = (Scheme.Modules.pullbackComp (𝟙 X) νX).inv.app E₀.obj ≫
                (Scheme.Modules.pullbackComp (𝟙 X) νX).hom.app E₀.obj := by rw [hpb_id νX E₀.obj]
          _ = 𝟙 _ := Iso.inv_hom_id_app _ _
          _ = _ := by simp [Scheme.Modules.pullbackCongr]
      rw [reassoc_of% hpb_id_hom]
      have hcongr_id :
          (Scheme.Modules.pullbackCongr (Category.id_comp νX).symm).hom.app E₀.obj ≫
            (Scheme.Modules.pullbackCongr (by simp [νX, νC] : (colι ≫ e0) ≫ ν0 = 𝟙 X ≫ νX).symm).hom.app E₀.obj ≫
            (Scheme.Modules.pullbackCongr (Category.assoc colι e0 ν0)).hom.app E₀.obj = 𝟙 _ := by
        simp [Scheme.Modules.pullbackCongr]
      rw [hcongr_id, Category.comp_id]
    rw [hrhs_simp] at hpb'
    rw [← cancel_epi ((Scheme.Modules.pullbackCongr (Category.id_comp π)).hom.app E_Y.obj),
      ← hpb', ← Category.assoc ((Scheme.Modules.pullbackCongr (Category.id_comp π)).hom.app E_Y.obj)]
    congr 1
  rw [hmid_main, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

def pfTensorLeftIsoTriv {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (M : Z.Modules)
    (e : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ≅ 𝟙_ Z.Modules) :
    E.obj ⊗ (Scheme.Modules.pushforward i).obj M ≅ (Scheme.Modules.pushforward i).obj M :=
  (pfTensorLeftIso i E).app M ≪≫ (Scheme.Modules.pushforward i).mapIso ((e ⊗ᵢ Iso.refl M) ≪≫ λ_ M)

lemma pfTensorLeftIsoTriv_hom {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (M : Z.Modules)
    (e : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ≅ 𝟙_ Z.Modules) :
    (pfTensorLeftIsoTriv i E M e).hom =
      (pfTensorLeftIso i E).hom.app M ≫
        (Scheme.Modules.pushforward i).map ((e.hom ▷ M) ≫ (λ_ M).hom) := by
  dsimp only [pfTensorLeftIsoTriv, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    MonoidalCategory.tensorIso_hom, Iso.refl_hom]
  rw [tensorHom_id]

lemma pfTensorLeftIsoTriv_equivariant {Z Y : Scheme.{0}} {G : Type*} [Monoid G] (i : Z ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (M : Z.Modules)
    (e : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ≅ 𝟙_ Z.Modules)
    (ρM : G →* CategoryTheory.End M) (g : G) :
    (Lib.HilbertModularForms.Silliman.tensorLeftAction E.obj
          (Lib.HilbertModularForms.Geometry.Engine.pushforwardAction i ρM) g).asHom ≫
        (pfTensorLeftIsoTriv i E M e).hom =
      (pfTensorLeftIsoTriv i E M e).hom ≫
        (Lib.HilbertModularForms.Geometry.Engine.pushforwardAction i ρM g).asHom := by
  let f := (ρM g).asHom
  change (E.obj ◁ (Scheme.Modules.pushforward i).map f) ≫ (pfTensorLeftIsoTriv i E M e).hom =
    (pfTensorLeftIsoTriv i E M e).hom ≫ (Scheme.Modules.pushforward i).map f
  dsimp only [pfTensorLeftIsoTriv, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    MonoidalCategory.tensorIso_hom, Iso.refl_hom]
  have hnat : (E.obj ◁ (Scheme.Modules.pushforward i).map f) ≫ (pfTensorLeftIso i E).hom.app M =
      (pfTensorLeftIso i E).hom.app M ≫
        (Scheme.Modules.pushforward i).map (((FiniteLocallyFreeSheaf.pullback i).obj E).obj ◁ f) :=
    (pfTensorLeftIso i E).hom.naturality f
  rw [tensorHom_id, ← Category.assoc, hnat,
    Category.assoc, Category.assoc, ← (Scheme.Modules.pushforward i).map_comp,
    ← (Scheme.Modules.pushforward i).map_comp]
  refine congrArg (_ ≫ (Scheme.Modules.pushforward i).map ·) ?_
  rw [← Category.assoc _ (e.hom ▷ _), whisker_exchange, Category.assoc, Category.assoc,
    MonoidalCategory.leftUnitor_naturality f]

lemma e_can_triv_compat {R S₁ S₂ S₃ : Type} [CommRing R] [CommRing S₁] [CommRing S₂]
    [CommRing S₃]
    {Y W : Scheme.{0}} (n : ℕ)
    (q_mor : Spec (.of S₁) ⟶ Spec (.of S₃)) (i_col : Spec (.of S₁) ⟶ Spec (.of S₂))
    (i_bdry : Spec (.of S₃) ⟶ Y) (π_inf : Spec (.of S₂) ⟶ Y)
    (ν_inf : Spec (.of S₂) ⟶ projectiveLine R) (p_b : Spec (.of S₃) ⟶ projectiveLine R)
    (g : Y ⟶ W) (f : projectiveLine R ⟶ W)
    (hsq_i : i_col ≫ π_inf = q_mor ≫ i_bdry)
    (hsq_inf : π_inf ≫ g = ν_inf ≫ f)
    (hsq_b : i_bdry ≫ g = p_b ≫ f)
    (hUZ : i_col ≫ ν_inf = q_mor ≫ p_b)
    (hpre_inf : ν_inf ⁻¹ᵁ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R 1) = ⊤)
    (hpre_b : p_b ⁻¹ᵁ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R 1) = ⊤)
    (E : FiniteLocallyFreeSheaf Y) (M : W.Modules)
    (e1 : E.obj ≅ (Scheme.Modules.pullback g).obj M)
    (e2 : (Scheme.Modules.pullback f).obj M ≅ (𝒪_proj1 R (n : ℤ)).obj) :
    let e_inf := pullbackTwistIso π_inf ν_inf g f hsq_inf E M _ e1 e2 ≪≫
      trivializeChartGen R S₂ n ν_inf hpre_inf
    let e_b := pullbackTwistIso i_bdry p_b g f hsq_b E M _ e1 e2 ≪≫
      trivializeChartGen R S₃ n p_b hpre_b
    (Scheme.Modules.pullbackCongr hsq_i.symm).hom.app E.obj ≫
        (Scheme.Modules.pullbackComp i_col π_inf).inv.app E.obj ≫
        (Scheme.Modules.pullback i_col).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π_inf E).symm ≫ e_inf.hom) ≫
        (Scheme.Modules.pullbackObjUnitIso i_col).hom =
      (Scheme.Modules.pullbackComp q_mor i_bdry).inv.app E.obj ≫
        (Scheme.Modules.pullback q_mor).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj i_bdry E).symm ≫ e_b.hom) ≫
        (Scheme.Modules.pullbackObjUnitIso q_mor).hom := by
  intro e_inf e_b
  have hpre_U : (q_mor ≫ p_b) ⁻¹ᵁ
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
        (projectiveLine.coord R 1) = ⊤ := by
    rw [Scheme.Hom.comp_preimage, hpre_b]; rfl
  have htw := pullbackTwistIso_comp_compat q_mor i_col i_bdry π_inf ν_inf p_b g f
    hsq_i hsq_inf hsq_b hUZ E M _ e1 e2
  have htr_1 := trivializeChartGen_comp_compat n i_col ν_inf (q_mor ≫ p_b) hUZ hpre_inf hpre_U
  have htr_2 := trivializeChartGen_comp_compat n q_mor p_b (q_mor ≫ p_b) rfl hpre_b hpre_U
  dsimp only [e_inf, e_b, Iso.trans_hom]
  have hmap_comp : ∀ {A B : Scheme.{0}} (u : A ⟶ B) {X₁ X₂ X₃ : B.Modules}
      (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ 𝟙_ B.Modules),
      (Scheme.Modules.pullback u).map (a ≫ b ≫ c) =
        (Scheme.Modules.pullback u).map (a ≫ b) ≫ (Scheme.Modules.pullback u).map c := fun u _ _ _ a b c ↦ by
    rw [← Category.assoc, Functor.map_comp]
  rw [hmap_comp, hmap_comp]; simp only [Category.assoc]
  rw [← htr_1, ← htr_2]
  have htw' := congrArg (· ≫ (Scheme.Modules.pullbackCongr hUZ).hom.app _ ≫
    (trivializeChartGen R S₁ n (q_mor ≫ p_b) hpre_U).hom) htw
  simp only [Category.assoc] at htw'
  refine htw'.trans ?_; congr 2; simp [Scheme.Modules.pullbackCongr]

lemma chart_comm_abstract {X Y Z : Scheme.{0}}
    (π : X ⟶ Y) (i_col : Z ⟶ X) (E_Y : FiniteLocallyFreeSheaf Y)
    (F₁ F₂ : X.Modules) (M_f : Z.Modules)
    (P₁ P₂ : Y.Modules)
    (ρ₁ : P₁ ⟶ (Scheme.Modules.pushforward π).obj F₁)
    (ρ₂ : P₂ ⟶ (Scheme.Modules.pushforward π).obj F₂)
    (t_P : E_Y.obj ⊗ P₁ ⟶ P₂)
    (φ₁ : F₁ ⟶ (Scheme.Modules.pushforward i_col).obj M_f)
    (φ₂ : F₂ ⟶ (Scheme.Modules.pushforward i_col).obj M_f)
    (e_can : ((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ≅ 𝟙_ X.Modules)
    (ψ : ((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ⊗ F₁ ⟶ F₂)
    (ht : t_P ≫ ρ₂ = (E_Y.obj ◁ ρ₁) ≫ (pfTensorLeftIso π E_Y).hom.app F₁ ≫
      (Scheme.Modules.pushforward π).map ψ)
    (hψ : ψ ≫ φ₂ = (((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ◁ φ₁) ≫
      (e_can.hom ▷ (Scheme.Modules.pushforward i_col).obj M_f) ≫ (λ_ _).hom)
    (Q : Y.Modules) (hQ : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward i_col).obj M_f) ⟶ Q)
    (t_Q : E_Y.obj ⊗ Q ⟶ Q)
    (hsq : (pfTensorLeftIso π E_Y).hom.app ((Scheme.Modules.pushforward i_col).obj M_f) ≫
      (Scheme.Modules.pushforward π).map
        ((e_can.hom ▷ (Scheme.Modules.pushforward i_col).obj M_f) ≫ (λ_ _).hom) ≫ hQ =
      (E_Y.obj ◁ hQ) ≫ t_Q) :
    t_P ≫ (ρ₂ ≫ (Scheme.Modules.pushforward π).map φ₂ ≫ hQ) =
      (E_Y.obj ◁ (ρ₁ ≫ (Scheme.Modules.pushforward π).map φ₁ ≫ hQ)) ≫ t_Q := by
  rw [← Category.assoc t_P ρ₂, ht]
  simp only [Category.assoc, whiskerLeft_comp]
  refine congrArg ((E_Y.obj ◁ ρ₁) ≫ ·) ?_
  have hnat : (E_Y.obj ◁ (Scheme.Modules.pushforward π).map φ₁) ≫
        (pfTensorLeftIso π E_Y).hom.app ((Scheme.Modules.pushforward i_col).obj M_f) =
      (pfTensorLeftIso π E_Y).hom.app F₁ ≫
        (Scheme.Modules.pushforward π).map (((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ◁ φ₁) :=
    (pfTensorLeftIso π E_Y).hom.naturality φ₁
  rw [← (Scheme.Modules.pushforward π).map_comp_assoc, hψ,
    (Scheme.Modules.pushforward π).map_comp_assoc,
    ← Category.assoc ((pfTensorLeftIso π E_Y).hom.app F₁), ← hnat, Category.assoc]
  exact congrArg ((E_Y.obj ◁ (Scheme.Modules.pushforward π).map φ₁) ≫ ·) hsq

lemma pushforward_tilde_isoTop_equiv {R : CommRingCat} {X : Scheme.{0}}
    (i : Spec R ⟶ X) {M : ModuleCat R} (f : M ⟶ M) (b : M) :
    ((Scheme.Modules.pushforward i).map (tilde.map f)).app ⊤
        ((tilde.isoTop (R := R) M).hom.hom b) =
      (tilde.isoTop (R := R) M).hom.hom (f b) := by
  rw [ConcreteCategory.congr_hom (tilde.isoTop_hom (R := R) M),
    ConcreteCategory.congr_hom (tilde.isoTop_hom (R := R) M)]
  exact tilde_map_val_app_toOpen f ⊤ b

lemma sectionsIso_equivariant_of_hom {X : Scheme.{0}} {G : Type*} [Monoid G]
    {M N : X.Modules} (e : M ≅ N) (ρM : G →* CategoryTheory.End M)
    (ρN : G →* CategoryTheory.End N)
    (he : ∀ g, (ρM g).asHom ≫ e.hom = e.hom ≫ (ρN g).asHom)
    {B : Type*} [AddCommGroup B] [Module Γ(X, ⊤) B]
    (ρB : G →* Module.End Γ(X, ⊤) B)
    (eTop : Γ(N, ⊤) ≃ₗ[Γ(X, ⊤)] B)
    (hTop : ∀ (g : G) (b : B), eTop.symm (ρB g b) = (ρN g).asHom.app ⊤ (eTop.symm b)) :
    Lib.HilbertModularForms.Silliman.IsEquivariant ρB
      (Lib.HilbertModularForms.Silliman.sectionsAction ⊤ ρM)
      (eTop.symm.trans (sectionsIsoLinearEquiv e.symm)).toLinearMap := by
  intro g; ext b
  let eSec := sectionsIsoLinearEquiv e.symm
  change eSec (eTop.symm (ρB g b)) = (ρM g).asHom.app ⊤ (eSec (eTop.symm b))
  rw [hTop g b]
  apply eSec.symm.injective
  rw [eSec.symm_apply_apply]
  have hcomp := ConcreteCategory.congr_hom
    (congrArg (Scheme.Modules.Hom.app · ⊤) (he g)) (eSec (eTop.symm b))
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcomp
  exact (congrArg ((ρN g).asHom.app ⊤) (eSec.symm_apply_apply (eTop.symm b)).symm).trans hcomp.symm

lemma sectionsIso_comm_of_hom {X : Scheme.{0}} {M₁ M₂ N₁ N₂ : X.Modules}
    (eM : M₁ ≅ M₂) (eN : N₁ ≅ N₂) (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂)
    (hcomm : eM.hom ≫ f₂ = f₁ ≫ eN.hom)
    {A B : Type*} [AddCommGroup A] [Module Γ(X, ⊤) A] [AddCommGroup B] [Module Γ(X, ⊤) B]
    (eA : A ≃ₗ[Γ(X, ⊤)] Γ(M₂, ⊤)) (eB : Γ(N₂, ⊤) ≃ₗ[Γ(X, ⊤)] B)
    (res : A →ₗ[Γ(X, ⊤)] B)
    (hres : ∀ a, res a = eB (f₂.app ⊤ (eA a))) :
    (eB.symm.trans (sectionsIsoLinearEquiv eN.symm)).toLinearMap ∘ₗ res =
      ((Scheme.Modules.sectionsFunctor ⊤).map f₁).hom ∘ₗ
        (eA.trans (sectionsIsoLinearEquiv eM.symm)).toLinearMap := by
  ext a
  let s' := (sectionsIsoLinearEquiv eM.symm) (eA a)
  change (sectionsIsoLinearEquiv eN.symm) (eB.symm (res a)) = f₁.app ⊤ s'
  rw [hres a, eB.symm_apply_apply]
  have hs' : eM.hom.app ⊤ s' = eA a := (sectionsIsoLinearEquiv eM.symm).symm_apply_apply (eA a)
  rw [← hs']
  apply (sectionsIsoLinearEquiv eN.symm).symm.injective
  rw [(sectionsIsoLinearEquiv eN.symm).symm_apply_apply]
  have hc := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤) hcomm) s'
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
  exact hc

end PullbackTwistThreeStep

end Lib.HilbertModularForms.Silliman.DegreeOne
