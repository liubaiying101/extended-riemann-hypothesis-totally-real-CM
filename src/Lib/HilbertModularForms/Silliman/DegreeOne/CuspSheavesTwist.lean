module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistProj
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistY0
public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Equivariant `ℒ_mid^{⊗ q}`-Twist Isomorphism on `ℰ₀` (`g = 1`)

Constructs:
1. `tensorPowℒMidℰ₀Iso`: isomorphism
   `(TauCeti.tensorPow (ℒ_mid B hmN) q).obj ⊗ ℰ₀ B W ≅ ℰ₀ B W'`
   for `W` of weight `w` and `W'` of weight `w + 12 * ((vgMid B (pe * m)).D * q)`.
2. `tensorPowℒMidℰ₀Equiv` and `tensorPowℒMidℰ₀Equiv_equivariant`: `Γ(yMid B hmN, ⊤)`-linear
   equivalence `Γ(ℰ₀ B W', ⊤) ≃ₗ[Γ(yMid B hmN, ⊤)] Γ((TauCeti.tensorPow (ℒ_mid B hmN) q).obj ⊗ ℰ₀ B W, ⊤)`
   intertwining `sectionsAction ⊤ (ρℰ₀ B W')` with
   `sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow (ℒ_mid B hmN) q).obj (ρℰ₀ B W))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.InvariantQuotient UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section TwistEquivarianceYMid

attribute [local instance] trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma midPushforward_global_app_top {X Y : Scheme.{0}} (π : X ⟶ Y) (M : X.Modules)
    {α : X ⟶ X} (hπ : α ≫ π = π) (L : (Scheme.Modules.pushforward α).obj M ⟶ M)
    (s : Γ((Scheme.Modules.pushforward π).obj M, ⊤)) :
    M.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op
        ((midPushforward π M hπ L).app ⊤ s) =
      L.app ⊤ (M.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op s) := by
  let hpre : π ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top π
  let s_m : M.presheaf.obj (op (π ⁻¹ᵁ ⊤)) := s
  have hU : α ⁻¹ᵁ π ⁻¹ᵁ ⊤ = π ⁻¹ᵁ ⊤ := by rw [← Scheme.Hom.comp_preimage, hπ]
  have happ : (midPushforward π M hπ L).app ⊤ s =
      L.app (π ⁻¹ᵁ ⊤) (M.presheaf.map (eqToHom hU).op s_m) := by
    dsimp only [midPushforward]
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change L.app (π ⁻¹ᵁ ⊤) (((Scheme.Modules.pushforwardCongr hπ.symm).hom.app M).app ⊤ s) = _
    congr 1
  change M.presheaf.map (eqToHom hpre.symm).op ((midPushforward π M hπ L).app ⊤ s) = _
  rw [happ]
  have hnat := (NatTrans.naturality_apply L.mapPresheaf (eqToHom hpre.symm).op)
    (M.presheaf.map (eqToHom hU).op s_m)
  have hL : ∀ (U V : X.Opens) (p : V = U) (y : M.presheaf.obj (op (α ⁻¹ᵁ U))),
      ((Scheme.Modules.pushforward α).obj M).presheaf.map (eqToHom p).op y =
        M.presheaf.map (eqToHom (congrArg (α ⁻¹ᵁ ·) p)).op y := fun _ _ _ _ ↦ rfl
  have hnat' : M.presheaf.map (eqToHom hpre.symm).op
      (L.app (π ⁻¹ᵁ ⊤) (M.presheaf.map (eqToHom hU).op s_m)) =
      L.app ⊤ (M.presheaf.map (eqToHom (congrArg (α ⁻¹ᵁ ·) hpre.symm)).op
        (M.presheaf.map (eqToHom hU).op s_m)) := by rw [← hL]; exact hnat.symm
  rw [hnat']; congr 1
  change M.presheaf.map _ (M.presheaf.map _ s_m) = M.presheaf.map _ s_m
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]; rfl

private lemma pushforward_iso_global_comm {X Y : Scheme.{0}} (π : X ⟶ Y) {M N : X.Modules}
    (φ : M ≅ N) (s : Γ((Scheme.Modules.pushforward π).obj M, ⊤)) :
    N.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op
        (((Scheme.Modules.pushforward π).mapIso φ).hom.app ⊤ s) =
      φ.hom.app ⊤ (M.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op s) := by
  rw [Functor.mapIso_hom, Scheme.Modules.pushforward_map_app]
  exact (NatTrans.naturality_apply φ.hom.mapPresheaf
    (eqToHom (Scheme.Hom.preimage_top π).symm).op s).symm

private lemma twist_whisker_eq_of_conj {X : Scheme.{0}} {α : X ⟶ X}
    (E' E_y0 : FiniteLocallyFreeSheaf X) (e : E' ≅ E_y0)
    (κ_mid : E'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback α).obj E').obj)
    (κ_y0 : E_y0.obj ⟶ ((FiniteLocallyFreeSheaf.pullback α).obj E_y0).obj)
    (hκ : κ_mid = e.hom.hom ≫ κ_y0 ≫ ((FiniteLocallyFreeSheaf.pullback α).map e.inv).hom)
    (D : X.Modules) (D_act : (Scheme.Modules.pushforward α).obj D ⟶ D) :
    let L_mid := (Scheme.Modules.pushforward α).map (κ_mid ▷ D) ≫
      (pfTensorLeftIso α E').inv.app D ≫ (E'.obj ◁ D_act)
    let L_y0 := (Scheme.Modules.pushforward α).map (κ_y0 ▷ D) ≫
      (pfTensorLeftIso α E_y0).inv.app D ≫ (E_y0.obj ◁ D_act)
    L_mid ≫ (e.hom.hom ▷ D) = (Scheme.Modules.pushforward α).map (e.hom.hom ▷ D) ≫ L_y0 := by
  intro L_mid L_y0
  dsimp only [L_mid, L_y0]; rw [hκ]
  simp only [comp_whiskerRight, Functor.map_comp, Category.assoc]
  congr 2
  have hpf_inv := pfTensorLeftIso_inv_natural_left α e.inv D
  rw [← Category.assoc ((Scheme.Modules.pushforward α).map _), hpf_inv, Category.assoc]
  congr 1
  rw [whisker_exchange e.hom.hom D_act, ← Category.assoc, ← comp_whiskerRight,
    show e.inv.hom ≫ e.hom.hom = 𝟙 _ from congrArg (·.hom) e.inv_hom_id, id_whiskerRight]
  exact Category.id_comp _

private lemma flfPullbackInvTri_conj_of_equiv {X Y Z : Scheme.{0}} (α : X ⟶ X) (π : X ⟶ Y)
    (ν : X ⟶ Z) (hπ : α ≫ π = π) (hν : α ≫ ν = ν)
    (E_mid : FiniteLocallyFreeSheaf Y) (E₀ : FiniteLocallyFreeSheaf Z)
    (e_mid_y0 : ((FiniteLocallyFreeSheaf.pullback π).obj E_mid).obj ≅
      (Scheme.Modules.pullback ν).obj E₀.obj)
    (hpull : e_mid_y0.hom ≫ (pullbackInvTri α ν hν E₀.obj).hom =
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid) ≫
        (pullbackInvTri α π hπ E_mid.obj).hom ≫
        (Scheme.Modules.pullback α).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid).symm)) ≫
      (Scheme.Modules.pullback α).map e_mid_y0.hom) :
    let E' := (FiniteLocallyFreeSheaf.pullback π).obj E_mid
    let E_y0 := (FiniteLocallyFreeSheaf.pullback ν).obj E₀
    let e_ey0 : (Scheme.Modules.pullback ν).obj E₀.obj ≅ E_y0.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀).symm
    let e_mid_Ey0 : E' ≅ E_y0 :=
      { hom := ⟨(e_mid_y0 ≪≫ e_ey0).hom⟩
        inv := ⟨(e_mid_y0 ≪≫ e_ey0).inv⟩
        hom_inv_id := by apply ObjectProperty.hom_ext; exact (e_mid_y0 ≪≫ e_ey0).hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact (e_mid_y0 ≪≫ e_ey0).inv_hom_id }
    let κ_mid : E'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback α).obj E').obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid) ≫
        (pullbackInvTri α π hπ E_mid.obj).hom ≫
        (Scheme.Modules.pullback α).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E').symm
    let κ_y0 := (flfPullbackInvTri α ν hν E₀).hom.hom
    κ_mid = e_mid_Ey0.hom.hom ≫ κ_y0 ≫
      ((FiniteLocallyFreeSheaf.pullback α).map e_mid_Ey0.inv).hom := by
  intro E' E_y0 e_ey0 e_mid_Ey0 κ_mid κ_y0
  have : IsIso ((FiniteLocallyFreeSheaf.pullback α).map e_mid_Ey0.hom).hom :=
    ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullback α).mapIso e_mid_Ey0)).isIso_hom
  have hinv_hom : ((FiniteLocallyFreeSheaf.pullback α).map e_mid_Ey0.inv).hom ≫
      ((FiniteLocallyFreeSheaf.pullback α).map e_mid_Ey0.hom).hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← CategoryTheory.Functor.map_comp,
      e_mid_Ey0.inv_hom_id, CategoryTheory.Functor.map_id]; rfl
  rw [← cancel_mono ((FiniteLocallyFreeSheaf.pullback α).map e_mid_Ey0.hom).hom,
    Category.assoc, Category.assoc, Category.assoc e_mid_Ey0.hom.hom,
    Category.assoc κ_y0, hinv_hom, Category.comp_id]
  have hflf := flfPullbackInvTri_hom_hom α ν hν E₀
  have hmap_flf : ((FiniteLocallyFreeSheaf.pullback α).map e_mid_Ey0.hom).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E') ≫
        (Scheme.Modules.pullback α).map (e_mid_y0.hom ≫ e_ey0.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E_y0).symm := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]; rfl
  dsimp only [κ_mid, κ_y0]; rw [hmap_flf, hflf]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h1 : e_mid_Ey0.hom.hom = e_mid_y0.hom ≫ e_ey0.hom := rfl
  have he_cancel : e_ey0.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀) = 𝟙 _ := by
    dsimp only [e_ey0]; simp
  rw [h1, Category.assoc, ← Category.assoc e_ey0.hom, he_cancel, Category.id_comp]
  have hp := reassoc_of% hpull
  rw [hp, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

private lemma midPushforward_twist_endpoints {X Y Z : Scheme.{0}}
    (α : X ⟶ X) (π : X ⟶ Y) (ν : X ⟶ Z) (hπ : α ≫ π = π) (hν : α ≫ ν = ν)
    (L_mid : InvertibleSheaf Y) (L₀ : InvertibleSheaf Z)
    (M N : X.Modules) (L_M : (Scheme.Modules.pushforward α).obj M ⟶ M)
    (L_N : (Scheme.Modules.pushforward α).obj N ⟶ N)
    (e_mid_y0 : ((FiniteLocallyFreeSheaf.pullback π).obj
        ((InvertibleSheaf.toFiniteLocallyFree Y).obj L_mid)).obj ≅
      (Scheme.Modules.pullback ν).obj L₀.obj)
    (e_tw : (Scheme.Modules.pullback ν).obj L₀.obj ⊗ M ≅ N)
    (hpull : e_mid_y0.hom ≫ (pullbackInvTri α ν hν L₀.obj).hom =
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π
          ((InvertibleSheaf.toFiniteLocallyFree Y).obj L_mid)) ≫
        (pullbackInvTri α π hπ L_mid.obj).hom ≫
        (Scheme.Modules.pullback α).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π
            ((InvertibleSheaf.toFiniteLocallyFree Y).obj L_mid)).symm)) ≫
      (Scheme.Modules.pullback α).map e_mid_y0.hom)
    (s : Γ(L_mid.obj ⊗ (Scheme.Modules.pushforward π).obj M, ⊤)) :
    let E_mid := (InvertibleSheaf.toFiniteLocallyFree Y).obj L_mid
    let E₀ := (InvertibleSheaf.toFiniteLocallyFree Z).obj L₀
    let E_y0 := (FiniteLocallyFreeSheaf.pullback ν).obj E₀
    let e_ey0 : (Scheme.Modules.pullback ν).obj L₀.obj ≅ E_y0.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀).symm
    let κ_y0 := (flfPullbackInvTri α ν hν E₀).hom.hom
    let L_twist_y0 := (Scheme.Modules.pushforward α).map (κ_y0 ▷ M) ≫
      (pfTensorLeftIso α E_y0).inv.app M ≫ (E_y0.obj ◁ L_M)
    let φ_y0 : E_y0.obj ⊗ M ≅ N := (e_ey0.symm ⊗ᵢ Iso.refl M) ≪≫ e_tw
    let φ : L_mid.obj ⊗ (Scheme.Modules.pushforward π).obj M ≅
        (Scheme.Modules.pushforward π).obj N :=
      (pfTensorLeftIso π E_mid).app M ≪≫
        (Scheme.Modules.pushforward π).mapIso ((e_mid_y0 ⊗ᵢ Iso.refl M) ≪≫ e_tw)
    ∃ z : Γ(E_y0.obj ⊗ M, ⊤),
      N.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op
          ((midPushforward π N hπ L_N).app ⊤ (φ.hom.app ⊤ s)) =
        L_N.app ⊤ (φ_y0.hom.app ⊤ z) ∧
      N.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op
          (φ.hom.app ⊤ ((L_mid.obj ◁ midPushforward π M hπ L_M).app ⊤ s)) =
        φ_y0.hom.app ⊤ (L_twist_y0.app ⊤ z) := by
  intro E_mid E₀ E_y0 e_ey0 κ_y0 L_twist_y0 φ_y0 φ
  let E' := (FiniteLocallyFreeSheaf.pullback π).obj E_mid
  let e_mid_Ey0 : E' ≅ E_y0 :=
    { hom := ⟨(e_mid_y0 ≪≫ e_ey0).hom⟩
      inv := ⟨(e_mid_y0 ≪≫ e_ey0).inv⟩
      hom_inv_id := by apply ObjectProperty.hom_ext; exact (e_mid_y0 ≪≫ e_ey0).hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext; exact (e_mid_y0 ≪≫ e_ey0).inv_hom_id }
  let κ_mid : E'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback α).obj E').obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid) ≫
      (pullbackInvTri α π hπ E_mid.obj).hom ≫
      (Scheme.Modules.pullback α).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid).symm) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E').symm
  have hκ_compat := flfPullbackInvTri_conj_of_equiv α π ν hπ hν E_mid E₀ e_mid_y0 hpull
  let L_twist_mid := (Scheme.Modules.pushforward α).map (κ_mid ▷ M) ≫
    (pfTensorLeftIso α E').inv.app M ≫ (E'.obj ◁ L_M)
  have hLw := twist_whisker_eq_of_conj E' E_y0 e_mid_Ey0 κ_mid κ_y0 hκ_compat M L_M
  let ψ_mid : E'.obj ⊗ M ≅ N := (e_mid_y0 ⊗ᵢ Iso.refl M) ≪≫ e_tw
  have hψ_eq : ψ_mid.hom = (e_mid_Ey0.hom.hom ▷ M) ≫ φ_y0.hom := by
    dsimp only [ψ_mid, φ_y0]
    rw [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
      Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
      ← Category.assoc (e_mid_Ey0.hom.hom ▷ M), ← comp_whiskerRight]
    have h1 : e_mid_Ey0.hom.hom ≫ e_ey0.symm.hom = e_mid_y0.hom := by
      change (e_mid_y0.hom ≫ e_ey0.hom) ≫ e_ey0.inv = _
      rw [Category.assoc, e_ey0.hom_inv_id, Category.comp_id]
    rw [h1]
  let s_pf : Γ((Scheme.Modules.pushforward π).obj (E'.obj ⊗ M), ⊤) :=
    ((pfTensorLeftIso π E_mid).hom.app M).app ⊤ s
  let s_top : Γ(E'.obj ⊗ M, ⊤) :=
    (E'.obj ⊗ M).presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op s_pf
  have hcomm_pf := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤)
    (midPushforward_tensorLeft_comm π E_mid M hπ L_M)) s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hcomm_pf
  have h_mid1 := midPushforward_global_app_top π (E'.obj ⊗ M) hπ L_twist_mid s_pf
  have h_mid2 := midPushforward_global_app_top π N hπ L_N (φ.hom.app ⊤ s)
  have h_iso1 := pushforward_iso_global_comm π ψ_mid s_pf
  have h_iso2 := pushforward_iso_global_comm π ψ_mid
    ((midPushforward π (E'.obj ⊗ M) hπ L_twist_mid).app ⊤ s_pf)
  have h0_lhs : φ.hom.app ⊤ s = ((Scheme.Modules.pushforward π).mapIso ψ_mid).hom.app ⊤ s_pf := by
    change ((pfTensorLeftIso π E_mid).hom.app M ≫
      ((Scheme.Modules.pushforward π).mapIso ψ_mid).hom).app ⊤ s = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h_lhs_eq : N.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op
      ((midPushforward π N hπ L_N).app ⊤ (φ.hom.app ⊤ s)) =
      L_N.app ⊤ (φ_y0.hom.app ⊤ ((e_mid_Ey0.hom.hom ▷ M).app ⊤ s_top)) := by
    rw [h_mid2, h0_lhs, h_iso1, hψ_eq, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h0_rhs : φ.hom.app ⊤ ((E_mid.obj ◁ midPushforward π M hπ L_M).app ⊤ s) =
      ((Scheme.Modules.pushforward π).mapIso ψ_mid).hom.app ⊤
        ((midPushforward π (E'.obj ⊗ M) hπ L_twist_mid).app ⊤ s_pf) := by
    change ((pfTensorLeftIso π E_mid).hom.app M ≫
      ((Scheme.Modules.pushforward π).mapIso ψ_mid).hom).app ⊤
        ((E_mid.obj ◁ midPushforward π M hπ L_M).app ⊤ s) = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hcomm_pf]
  let s_top' : Γ((Scheme.Modules.pushforward α).obj (E'.obj ⊗ M), ⊤) := s_top
  have hLw_app := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤) hLw) s_top'
  have hLw_top : (e_mid_Ey0.hom.hom ▷ M).app ⊤ (L_twist_mid.app ⊤ s_top) =
      L_twist_y0.app ⊤ ((e_mid_Ey0.hom.hom ▷ M).app ⊤ s_top) := by
    have hL : (L_twist_mid ≫ (e_mid_Ey0.hom.hom ▷ M)).app ⊤ s_top' =
        (e_mid_Ey0.hom.hom ▷ M).app ⊤ (L_twist_mid.app ⊤ s_top) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hR : ((Scheme.Modules.pushforward α).map (e_mid_Ey0.hom.hom ▷ M) ≫ L_twist_y0).app ⊤ s_top' =
        L_twist_y0.app ⊤ ((e_mid_Ey0.hom.hom ▷ M).app ⊤ s_top) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.pushforward_map_app]; rfl
    exact hL.symm.trans (hLw_app.trans hR)
  have h_rhs_eq : N.presheaf.map (eqToHom (Scheme.Hom.preimage_top π).symm).op
      (φ.hom.app ⊤ ((E_mid.obj ◁ midPushforward π M hπ L_M).app ⊤ s)) =
      φ_y0.hom.app ⊤ (L_twist_y0.app ⊤ ((e_mid_Ey0.hom.hom ▷ M).app ⊤ s_top)) := by
    rw [h0_rhs, h_iso2, h_mid1, hψ_eq, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      hLw_top]
  exact ⟨(e_mid_Ey0.hom.hom ▷ M).app ⊤ s_top, h_lhs_eq, h_rhs_eq⟩

/-- Convert a `Scheme.Modules` isomorphism into a `Γ(X, ⊤)`-linear equivalence on global sections. -/
def sectionsIsoLinearEquiv {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(N, ⊤) :=
  let eSec := (Scheme.Modules.sectionsFunctor ⊤).mapIso e
  { toFun := eSec.hom.hom
    invFun := eSec.inv.hom
    map_add' := eSec.hom.hom.map_add
    map_smul' := eSec.hom.hom.map_smul
    left_inv := fun s ↦ ConcreteCategory.congr_hom eSec.hom_inv_id s
    right_inv := fun s ↦ ConcreteCategory.congr_hom eSec.inv_hom_id s }

private lemma equivariant_sectionsIsoLinearEquiv {X : Scheme.{0}} {G : Type*} [Monoid G]
    {M N : X.Modules} (e : M ≅ N) (ρM : G →* CategoryTheory.End M)
    (ρN : G →* CategoryTheory.End N)
    (he : ∀ (g : G) (s : Γ(M, ⊤)),
      (ρN g).asHom.app ⊤ (e.hom.app ⊤ s) = e.hom.app ⊤ ((ρM g).asHom.app ⊤ s)) :
    IsEquivariant (sectionsAction ⊤ ρN) (sectionsAction ⊤ ρM)
      (sectionsIsoLinearEquiv e.symm).toLinearMap := by
  intro g; ext s
  let eqv := sectionsIsoLinearEquiv e.symm
  change eqv ((ρN g).asHom.app ⊤ s) = (ρM g).asHom.app ⊤ (eqv s)
  refine (eqv.eq_symm_apply).mp ?_
  have hs : e.hom.app ⊤ (eqv s) = s := eqv.symm_apply_apply s
  have h := he g (eqv s)
  rwa [hs] at h

/-- Isomorphism `(ℒ_mid^{⊗ q}) ⊗ ℰ₀ B W ≅ ℰ₀ B W'` for `w' = w + 12 * D * q`. -/
def tensorPowℒMidℰ₀Iso (B : RLocCyclotomicBridge p hm hcop E) {pe w q : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q)))) :
    (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B W ≅ ℰ₀ B W' :=
  let hmN := dvd_mul_left m pe
  let π := yMidProj B hmN
  let E_mid : FiniteLocallyFreeSheaf (yMid B hmN) :=
    (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
  let e_pf := (pfTensorLeftIso π E_mid).app (ℱ₀ B W)
  let e_mid_y0 := yMidProjPullbackTensorPowIso B hmN q
  let e_tw := twistPullbackProj1Iso B W W' haFin haInf
  e_pf ≪≫ (Scheme.Modules.pushforward π).mapIso ((e_mid_y0 ⊗ᵢ Iso.refl (ℱ₀ B W)) ≪≫ e_tw)

/-- Global sections identification `Γ(ℰ₀ B W', ⊤) ≃ₗ[Γ(yMid, ⊤)] Γ(ℒ_mid^{⊗ q} ⊗ ℰ₀ B W, ⊤)`. -/
def tensorPowℒMidℰ₀Equiv (B : RLocCyclotomicBridge p hm hcop E) {pe w q : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q)))) :
    Γ(ℰ₀ B W', ⊤) ≃ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)]
      Γ((TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B W, ⊤) :=
  sectionsIsoLinearEquiv (tensorPowℒMidℰ₀Iso B W W' haFin haInf).symm

lemma tensorPowℒMidℰ₀Iso_equivariant_top (B : RLocCyclotomicBridge p hm hcop E) {pe w q : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q))))
    (hF' : ∀ τ : ℍ,
      W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ ((vgMid B (pe * m)).D * q))
    (a : (ZMod (pe * m))ˣ)
    (s : Γ((TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B W, ⊤)) :
    let φ := tensorPowℒMidℰ₀Iso B W W' haFin haInf
    (ρℰ₀ B W' a).asHom.app ⊤ (φ.hom.app ⊤ s) =
      φ.hom.app ⊤ ((tensorLeftAction (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj
        (ρℰ₀ B W) a).asHom.app ⊤ s) := by
  let fW' : ℰ₀ B W' ⟶ ℰ₀ B W' := midPushforward (yMidProj B (dvd_mul_left m pe)) (ℱ₀ B W')
    (TauCeti.InvariantQuotient.asIso_hom_projection
      (hasInvariantAffineCover_yZero B (dvd_mul_left m pe)) a⁻¹) (ℱ₀_act B W' a)
  let fW : (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B W ⟶
      (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B W :=
    (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ◁ midPushforward
      (yMidProj B (dvd_mul_left m pe)) (ℱ₀ B W) (TauCeti.InvariantQuotient.asIso_hom_projection
        (hasInvariantAffineCover_yZero B (dvd_mul_left m pe)) a⁻¹) (ℱ₀_act B W a)
  let φ_typed : (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B W ≅ ℰ₀ B W' :=
    (pfTensorLeftIso (yMidProj B (dvd_mul_left m pe)) ((InvertibleSheaf.toFiniteLocallyFree
        (yMid B (dvd_mul_left m pe))).obj (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q))).app
      (ℱ₀ B W) ≪≫ (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).mapIso
      ((yMidProjPullbackTensorPowIso B (dvd_mul_left m pe) q ⊗ᵢ Iso.refl (ℱ₀ B W)) ≪≫
        twistPullbackProj1Iso B W W' haFin haInf)
  have hρW' : (ρℰ₀ B W' a).asHom = fW' := rfl
  have hρW : (tensorLeftAction (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj
      (ρℰ₀ B W) a).asHom = fW := rfl
  rw [show tensorPowℒMidℰ₀Iso B W W' haFin haInf = φ_typed from rfl, hρW', hρW]
  dsimp only [φ_typed, fW', fW]; delta ℰ₀ at s ⊢
  obtain ⟨z, hL, hR⟩ := midPushforward_twist_endpoints ((yZeroAut B (dvd_mul_left m pe)) a⁻¹).asIso.hom
    (yMidProj B (dvd_mul_left m pe)) (yZeroProj B (dvd_mul_left m pe))
    (TauCeti.InvariantQuotient.asIso_hom_projection (hasInvariantAffineCover_yZero B
      (dvd_mul_left m pe)) a⁻¹) (yZeroAut_comp_yZeroProj B (dvd_mul_left m pe) a⁻¹)
    (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q) (𝒪_proj1 B.RLoc
      (((vgMid B (pe * m)).D * q : ℕ) : ℤ)) (ℱ₀ B W) (ℱ₀ B W') (ℱ₀_act B W a) (ℱ₀_act B W' a)
    (yMidProjPullbackTensorPowIso B (dvd_mul_left m pe) q) (twistPullbackProj1Iso B W W' haFin haInf)
    (yMidProjPullbackTensorPowIso_equivariant B (dvd_mul_left m pe) q a) s
  have h_y0 := twistPullbackProj1Iso_equivariant B W W' (n := (vgMid B (pe * m)).D * q)
    haFin haInf hF' a z
  refine (ConcreteCategory.bijective_of_isIso ((ℱ₀ B W').presheaf.map (eqToHom
    (Scheme.Hom.preimage_top (yMidProj B (dvd_mul_left m pe))).symm).op)).1 ?_
  dsimp only [] at hL hR h_y0 ⊢; conv_lhs => rw [hL, h_y0]
  conv_rhs => rw [hR]

theorem tensorPowℒMidℰ₀Equiv_equivariant (B : RLocCyclotomicBridge p hm hcop E) {pe w q : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q))) (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) * ((((jUnit (N := pe * m)
        (dvd_mul_left m pe))⁻¹ : _) : LOneK (pe * m) m (dvd_mul_left m pe)) ^
          (12 * ((vgMid B (pe * m)).D * q))))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ ((vgMid B (pe * m)).D * q)) :
    IsEquivariant (sectionsAction ⊤ (ρℰ₀ B W')) (sectionsAction ⊤ (tensorLeftAction
      (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj (ρℰ₀ B W)))
      (tensorPowℒMidℰ₀Equiv B W W' haFin haInf).toLinearMap :=
  equivariant_sectionsIsoLinearEquiv (tensorPowℒMidℰ₀Iso B W W' haFin haInf) (tensorLeftAction
    (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj (ρℰ₀ B W)) (ρℰ₀ B W')
    (tensorPowℒMidℰ₀Iso_equivariant_top B W W' haFin haInf hF')

end TwistEquivarianceYMid

end Lib.HilbertModularForms.Silliman.DegreeOne
