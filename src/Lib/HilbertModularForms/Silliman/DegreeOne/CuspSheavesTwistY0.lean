module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ConjTensorLeft
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistColimEquiv
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistProj
import Mathlib.Tactic.Lemma

/-!
# `yZeroAut`-Equivariance of `twistPullbackProj1Iso` on Global Sections (`g = 1`)

Proves `twistPullbackProj1Iso_equivariant`: on global sections `⊤` of `yZero B hmN`,
`twistPullbackProj1Iso` intertwines the `(ZMod (pe * m))ˣ`-action on `E_y0 ⊗ ℱ₀ B W`
with `ℱ₀_act B W'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.InvariantQuotient UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section YZeroTwistEquivariance

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma conjPushforward_global_apply {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules)
    {α : X ⟶ X} {σ : Y ⟶ Y} (hsq : σ ≫ e.inv = e.inv ≫ α)
    (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) (s : Γ((Scheme.Modules.pushforward e.inv).obj M, ⊤)) :
    M.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op ((conjPushforward e M hsq L).app ⊤ s) =
      L.app ⊤ (M.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op s) := by
  let s_m : M.presheaf.obj (op (e.inv ⁻¹ᵁ α ⁻¹ᵁ ⊤)) := s
  let s' : Γ((Scheme.Modules.pushforward α).obj ((Scheme.Modules.pushforward e.inv).obj M), ⊤) := s
  have hU : σ ⁻¹ᵁ e.inv ⁻¹ᵁ ⊤ = e.inv ⁻¹ᵁ α ⁻¹ᵁ ⊤ := by rw [← Scheme.Hom.comp_preimage, hsq, Scheme.Hom.comp_preimage]
  have happ : (conjPushforward e M hsq L).app ⊤ s' =
      L.app (e.inv ⁻¹ᵁ ⊤) (M.presheaf.map (eqToHom hU).op s_m) := by
    dsimp only [conjPushforward]
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change L.app (e.inv ⁻¹ᵁ ⊤) (((Scheme.Modules.pushforwardCongr hsq).inv.app M).app ⊤ s') = _
    congr 1
  change M.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op
    ((conjPushforward e M hsq L).app ⊤ s') = _
  rw [happ]
  have hnat := (NatTrans.naturality_apply L.mapPresheaf (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op)
    (M.presheaf.map (eqToHom hU).op s_m)
  have hL : ∀ (U V : Y.Opens) (p : V = U) (y : M.presheaf.obj (op (σ ⁻¹ᵁ U))),
      ((Scheme.Modules.pushforward σ).obj M).presheaf.map (eqToHom p).op y =
        M.presheaf.map (eqToHom (congrArg (σ ⁻¹ᵁ ·) p)).op y := fun _ _ _ _ ↦ rfl
  have hnat' : M.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op
      (L.app (e.inv ⁻¹ᵁ ⊤) (M.presheaf.map (eqToHom hU).op s_m)) =
      L.app ⊤ (M.presheaf.map (eqToHom (congrArg (σ ⁻¹ᵁ ·) (Scheme.Hom.preimage_top e.inv).symm)).op
        (M.presheaf.map (eqToHom hU).op s_m)) := by rw [← hL]; exact hnat.symm
  rw [hnat']; congr 1
  change M.presheaf.map _ (M.presheaf.map _ s_m) = M.presheaf.map _ s_m
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]
  rfl

private lemma flf_comp_eq_module_comp {X Y Z : Scheme.{0}} (e : X ⟶ Y) (ν : Y ⟶ Z)
    (E₀ : FiniteLocallyFreeSheaf Z) :
    let E := (FiniteLocallyFreeSheaf.pullback ν).obj E₀
    let E_colim := (FiniteLocallyFreeSheaf.pullback (e ≫ ν)).obj E₀
    let e_ey0 : (Scheme.Modules.pullback ν).obj E₀.obj ≅ E.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ν E₀).symm
    let L_colim := (Scheme.Modules.pullback (e ≫ ν)).obj E₀.obj
    let eL : L_colim ≅ E_colim.obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ ν) E₀).symm
    let e_CE : (FiniteLocallyFreeSheaf.pullback e).obj E ≅ E_colim :=
      (FiniteLocallyFreeSheaf.pullbackComp e ν).app E₀
    let e_comp : ((FiniteLocallyFreeSheaf.pullback e).obj E).obj ≅ L_colim :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e E) ≪≫
        (Scheme.Modules.pullback e).mapIso e_ey0.symm ≪≫
        (Scheme.Modules.pullbackComp e ν).app E₀.obj
    e_comp.hom = e_CE.hom.hom ≫ eL.symm.hom := by
  intro E E_colim e_ey0 L_colim eL e_CE e_comp
  dsimp only [e_comp, e_CE, eL, e_ey0, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    eqToIso.hom, eqToIso.inv, Functor.mapIso_hom]
  have hmap : ∀ {A B : Y.Modules} (p : A = B),
      (Scheme.Modules.pullback e).map (eqToHom p) =
        eqToHom (congrArg (Scheme.Modules.pullback e).obj p) := fun p ↦ by subst p; simp
  rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, hmap]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

private lemma tensor_symm_cancel_pushforward {X Y : Scheme.{0}} {f : X ⟶ Y}
    {A B : Y.Modules} {M C_x L_x E_x D' : X.Modules}
    (e₁ : A ≅ B) (e_pf : B ⊗ (Scheme.Modules.pushforward f).obj M ≅ (Scheme.Modules.pushforward f).obj (C_x ⊗ M))
    (e_comp : C_x ≅ L_x) (φ_tw : L_x ⊗ M ≅ D')
    (e_CE : C_x ⟶ E_x) (eL : L_x ≅ E_x) (he : e_comp.hom = e_CE ≫ eL.symm.hom) :
    ((e₁.symm ⊗ᵢ Iso.refl ((Scheme.Modules.pushforward f).obj M)) ≪≫
      ((e₁ ⊗ᵢ Iso.refl ((Scheme.Modules.pushforward f).obj M)) ≪≫ e_pf ≪≫
        (Scheme.Modules.pushforward f).mapIso ((e_comp ⊗ᵢ Iso.refl M) ≪≫ φ_tw))).hom =
    e_pf.hom ≫ (Scheme.Modules.pushforward f).map
      ((e_CE ▷ M) ≫ ((eL.symm ⊗ᵢ Iso.refl M) ≪≫ φ_tw).hom) := by
  rw [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← comp_whiskerRight,
    Iso.symm_hom, e₁.inv_hom_id, id_whiskerRight, Category.id_comp]
  congr 1; congr 1
  rw [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
    ← Category.assoc (e_CE ▷ M), ← comp_whiskerRight, he]

private lemma conj_twist_whisker_eq {X : Scheme.{0}} {σ : X ⟶ X}
    (E' E_colim : FiniteLocallyFreeSheaf X) (e : E' ≅ E_colim)
    (κ_colim : E_colim.obj ⟶ ((FiniteLocallyFreeSheaf.pullback σ).obj E_colim).obj)
    (D : X.Modules) (D_act : (Scheme.Modules.pushforward σ).obj D ⟶ D) :
    let κ' : E'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback σ).obj E').obj :=
      (e.hom.hom ≫ κ_colim ≫ ((FiniteLocallyFreeSheaf.pullback σ).map e.inv).hom)
    let L_Y := (Scheme.Modules.pushforward σ).map (κ' ▷ D) ≫
      (pfTensorLeftIso σ E').inv.app D ≫ (E'.obj ◁ D_act)
    let L_twist_colim := (Scheme.Modules.pushforward σ).map (κ_colim ▷ D) ≫
      (pfTensorLeftIso σ E_colim).inv.app D ≫ (E_colim.obj ◁ D_act)
    L_Y ≫ (e.hom.hom ▷ D) = (Scheme.Modules.pushforward σ).map (e.hom.hom ▷ D) ≫ L_twist_colim := by
  intro κ' L_Y L_twist_colim
  dsimp only [L_Y, L_twist_colim, κ']
  simp only [comp_whiskerRight, Functor.map_comp, Category.assoc]
  congr 2
  have hpf_inv := pfTensorLeftIso_inv_natural_left σ e.inv D
  rw [← Category.assoc ((Scheme.Modules.pushforward σ).map _), hpf_inv, Category.assoc]
  congr 1
  rw [whisker_exchange e.hom.hom D_act, ← Category.assoc,
    ← comp_whiskerRight, show e.inv.hom ≫ e.hom.hom = 𝟙 _ from congrArg (·.hom) e.inv_hom_id,
    id_whiskerRight]
  exact Category.id_comp _

private lemma conjPushforward_global_twist_lhs {X Y : Scheme.{0}} (e : X ≅ Y) {α : X ⟶ X} {σ : Y ⟶ Y}
    (hsq : σ ≫ e.inv = e.inv ≫ α) {M_Y : X.Modules} {M_X D' : Y.Modules}
    (e_pf : M_Y ⟶ (Scheme.Modules.pushforward e.inv).obj M_X) (ψ : M_X ⟶ D')
    (φ : M_Y ⟶ (Scheme.Modules.pushforward e.inv).obj D') (hφ : φ = e_pf ≫ (Scheme.Modules.pushforward e.inv).map ψ)
    (D'_act : (Scheme.Modules.pushforward σ).obj D' ⟶ D') (s : Γ(M_Y, ⊤)) :
    let s_top : Γ(M_X, ⊤) := M_X.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op (e_pf.app ⊤ s)
    D'.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op
        ((conjPushforward e D' hsq D'_act).app ⊤ (φ.app ⊤ s)) =
      D'_act.app ⊤ (ψ.app ⊤ s_top) := by
  intro s_top
  rw [conjPushforward_global_apply e D' hsq D'_act (φ.app ⊤ s), hφ, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app]
  exact congrArg (D'_act.app ⊤) ((NatTrans.naturality_apply ψ.mapPresheaf
    (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op (e_pf.app ⊤ s)).symm)

private lemma conjPushforward_global_twist_rhs {X Y : Scheme.{0}} (e : X ≅ Y) {α : X ⟶ X} {σ : Y ⟶ Y}
    (hsq : σ ≫ e.inv = e.inv ≫ α) {M_Y : X.Modules} {M_X D' : Y.Modules}
    (e_pf : M_Y ⟶ (Scheme.Modules.pushforward e.inv).obj M_X) (ψ : M_X ⟶ D')
    (φ : M_Y ⟶ (Scheme.Modules.pushforward e.inv).obj D') (hφ : φ = e_pf ≫ (Scheme.Modules.pushforward e.inv).map ψ)
    (L_X : (Scheme.Modules.pushforward α).obj M_Y ⟶ M_Y)
    (L_Y : (Scheme.Modules.pushforward σ).obj M_X ⟶ M_X)
    (hcomm : L_X ≫ e_pf = (Scheme.Modules.pushforward α).map e_pf ≫ conjPushforward e M_X hsq L_Y)
    (s : Γ(M_Y, ⊤)) :
    let s_top : Γ(M_X, ⊤) := M_X.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op (e_pf.app ⊤ s)
    D'.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op (φ.app ⊤ (L_X.app ⊤ s)) =
      ψ.app ⊤ (L_Y.app ⊤ s_top) := by
  intro s_top
  let s' : Γ((Scheme.Modules.pushforward α).obj M_Y, ⊤) := s
  have hcomp_app := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤) hcomm) s'
  have hL1 : (L_X ≫ e_pf).app ⊤ s' = e_pf.app ⊤ (L_X.app ⊤ s) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hR1 : ((Scheme.Modules.pushforward α).map e_pf ≫ conjPushforward e M_X hsq L_Y).app ⊤ s' =
      (conjPushforward e M_X hsq L_Y).app ⊤ (e_pf.app ⊤ s) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app]
    rfl
  have heq_pf : e_pf.app ⊤ (L_X.app ⊤ s) = (conjPushforward e M_X hsq L_Y).app ⊤ (e_pf.app ⊤ s) :=
    hL1.symm.trans (hcomp_app.trans hR1)
  have hnat_ψ := (NatTrans.naturality_apply ψ.mapPresheaf
    (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op
    ((conjPushforward e M_X hsq L_Y).app ⊤ (e_pf.app ⊤ s))).symm
  have hg := conjPushforward_global_apply e M_X hsq L_Y (e_pf.app ⊤ s)
  have h0 : φ.app ⊤ (L_X.app ⊤ s) =
      ψ.app (e.inv ⁻¹ᵁ ⊤) ((conjPushforward e M_X hsq L_Y).app ⊤ (e_pf.app ⊤ s)) := by
    rw [hφ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app, heq_pf]
    rfl
  exact (congrArg (D'.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op) h0).trans
    (hnat_ψ.trans (congrArg (ψ.app ⊤) hg))

theorem twistPullbackProj1Iso_equivariant (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) : LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n)))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n)
    (a : (ZMod (pe * m))ˣ) :
    let hmN := dvd_mul_left m pe
    let α := (yZeroAut B hmN a⁻¹).asIso.hom
    let hν : α ≫ yZeroProj B hmN = yZeroProj B hmN := yZeroAut_comp_yZeroProj B hmN a⁻¹
    let E₀ : FiniteLocallyFreeSheaf (projectiveLine B.RLoc) :=
      (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
    let E_y0 := (FiniteLocallyFreeSheaf.pullback (yZeroProj B hmN)).obj E₀
    let e_ey0 : (Scheme.Modules.pullback (yZeroProj B hmN)).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj ≅ E_y0.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ E₀).symm
    let κ_y0 := (flfPullbackInvTri α (yZeroProj B hmN) hν E₀).hom.hom
    let L_twist : (Scheme.Modules.pushforward α).obj (E_y0.obj ⊗ ℱ₀ B W) ⟶ E_y0.obj ⊗ ℱ₀ B W :=
      (Scheme.Modules.pushforward α).map (κ_y0 ▷ ℱ₀ B W) ≫ (pfTensorLeftIso α E_y0).inv.app (ℱ₀ B W) ≫
        (E_y0.obj ◁ ℱ₀_act B W a)
    let φ_y0 : E_y0.obj ⊗ ℱ₀ B W ≅ ℱ₀ B W' :=
      (e_ey0.symm ⊗ᵢ Iso.refl (ℱ₀ B W)) ≪≫ twistPullbackProj1Iso B W W' haFin haInf
    ∀ s : Γ(E_y0.obj ⊗ ℱ₀ B W, ⊤),
      (ℱ₀_act B W' a).app ⊤ (φ_y0.hom.app ⊤ s) = φ_y0.hom.app ⊤ (L_twist.app ⊤ s) := by
  intro hmN α hν E₀ E_y0 e_ey0 κ_y0 L_twist φ_y0 s
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf; let _ := C.icInf
  let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK; let _ := C.algFin; let _ := C.fracFin
  let _ := C.algInf; let _ := C.fracInf; let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  let S := baseChartActionData B W a; let S' := baseChartActionData B W' a
  let σ : colimit (colimF B pe) ⟶ colimit (colimF B pe) := S.σ
  let D : TauCeti.ModulesGlueData (colimF B pe) := chartGlueDataW B W
  let D' : TauCeti.ModulesGlueData (colimF B pe) := chartGlueDataW B W'
  let D_act : (Scheme.Modules.pushforward σ).obj D.glued ⟶ D.glued := chartGlueDataOfRel_lift_end C.rFin
    C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) S
  let D'_act : (Scheme.Modules.pushforward σ).obj D'.glued ⟶ D'.glued := chartGlueDataOfRel_lift_end C.rFin
    C.rInf C.hFin C.hInf W'.aFin W'.aInf (C.rFin C.uFin) (C.rInf C.uInf) (w + 12 * n)
    (hj_mul_aux B (pe := pe)) (hrel_aux B W') S'
  let eY0 : yZero B hmN ≅ colimit (colimF B pe) := C.isoY0
  let hsq : σ ≫ eY0.inv = eY0.inv ≫ α := baseChartActionData_sq B W a
  let hσν : σ ≫ (eY0.inv ≫ yZeroProj B hmN) = eY0.inv ≫ yZeroProj B hmN := hσ_ν_aux B a
  let E_colim := (FiniteLocallyFreeSheaf.pullback (νColim B (pe := pe))).obj E₀
  let L_colim := (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
  let eL : L_colim ≅ E_colim.obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (νColim B) E₀).symm
  let e_CE : (FiniteLocallyFreeSheaf.pullback eY0.inv).obj E_y0 ≅ E_colim :=
    (FiniteLocallyFreeSheaf.pullbackComp eY0.inv (yZeroProj B hmN)).app E₀
  let κ_colim_flf := flfPullbackInvTri σ (νColim B) (hσ_ν_aux B a) E₀
  let κ_y0_flf := flfPullbackInvTri α (yZeroProj B hmN) hν E₀
  let κ' := e_CE.hom ≫ κ_colim_flf.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map e_CE.inv
  let E' := (FiniteLocallyFreeSheaf.pullback eY0.inv).obj E_y0
  let L_Y : (Scheme.Modules.pushforward σ).obj (E'.obj ⊗ D.glued) ⟶ E'.obj ⊗ D.glued :=
    (Scheme.Modules.pushforward σ).map (κ'.hom ▷ D.glued) ≫ (pfTensorLeftIso σ E').inv.app D.glued ≫
      (E'.obj ◁ D_act)
  have hcomm := conjPushforward_tensorLeft_comm eY0 E_y0 D.glued hsq D_act κ_y0_flf.hom κ'
    (flfPullbackInvTri_conj_compat eY0 (yZeroProj B hmN) E₀ hsq hν)
  let φ_colim : E_colim.obj ⊗ D.glued ≅ D'.glued := (eL.symm ⊗ᵢ Iso.refl D.glued) ≪≫ colimTwistIso B W W' haFin haInf
  let ψ_colim : E'.obj ⊗ D.glued ⟶ D'.glued := (e_CE.hom.hom ▷ D.glued) ≫ φ_colim.hom
  have hφ_y0 : φ_y0.hom = (pfTensorLeftIso eY0.inv E_y0).hom.app D.glued ≫
      (Scheme.Modules.pushforward eY0.inv).map ψ_colim := by
    let e_comp : E'.obj ≅ L_colim :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj eY0.inv E_y0) ≪≫
        (Scheme.Modules.pullback eY0.inv).mapIso e_ey0.symm ≪≫
        (Scheme.Modules.pullbackComp eY0.inv (yZeroProj B hmN)).app _
    have he_comp : e_comp.hom = e_CE.hom.hom ≫ eL.symm.hom :=
      flf_comp_eq_module_comp eY0.inv (yZeroProj B hmN) E₀
    exact tensor_symm_cancel_pushforward e_ey0 ((pfTensorLeftIso eY0.inv E_y0).app D.glued)
      e_comp (colimTwistIso B W W' haFin haInf) e_CE.hom.hom eL he_comp
  let s_colim : Γ(E'.obj ⊗ D.glued, eY0.inv ⁻¹ᵁ ⊤) :=
    ((pfTensorLeftIso eY0.inv E_y0).hom.app D.glued).app ⊤ s
  let s_top : Γ(E'.obj ⊗ D.glued, ⊤) :=
    (E'.obj ⊗ D.glued).presheaf.map (eqToHom (Scheme.Hom.preimage_top eY0.inv).symm).op s_colim
  have hLHS_top : (D'.glued.presheaf.map (eqToHom (Scheme.Hom.preimage_top eY0.inv).symm).op)
      ((ℱ₀_act B W' a).app ⊤ (φ_y0.hom.app ⊤ s)) =
      D'_act.app ⊤ (ψ_colim.app ⊤ s_top) :=
    conjPushforward_global_twist_lhs eY0 (baseChartActionData_sq B W' a)
      ((pfTensorLeftIso eY0.inv E_y0).hom.app D.glued) ψ_colim φ_y0.hom hφ_y0 D'_act s
  have hRHS_top : (D'.glued.presheaf.map (eqToHom (Scheme.Hom.preimage_top eY0.inv).symm).op)
      (φ_y0.hom.app ⊤ (L_twist.app ⊤ s)) =
      ψ_colim.app ⊤ (L_Y.app ⊤ s_top) :=
    conjPushforward_global_twist_rhs eY0 hsq ((pfTensorLeftIso eY0.inv E_y0).hom.app D.glued)
      ψ_colim φ_y0.hom hφ_y0 L_twist L_Y hcomm s
  have h_colim_eq : ∀ z : Γ(E'.obj ⊗ D.glued, ⊤),
      D'_act.app ⊤ (ψ_colim.app ⊤ z) = ψ_colim.app ⊤ (L_Y.app ⊤ z) := fun z ↦ by
    let L_twist_colim : (Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued) ⟶ E_colim.obj ⊗ D.glued :=
      (Scheme.Modules.pushforward σ).map (κ_colim_flf.hom.hom ▷ D.glued) ≫
        (pfTensorLeftIso σ E_colim).inv.app D.glued ≫ (E_colim.obj ◁ D_act)
    have hLY_eq : L_Y ≫ (e_CE.hom.hom ▷ D.glued) =
        (Scheme.Modules.pushforward σ).map (e_CE.hom.hom ▷ D.glued) ≫ L_twist_colim :=
      conj_twist_whisker_eq E' E_colim e_CE κ_colim_flf.hom.hom D.glued D_act
    have hce := colimTwistIso_equivariant B W W' haFin haInf hF' a ((e_CE.hom.hom ▷ D.glued).app ⊤ z)
    let κ_rhs : E_colim.obj ⟶ ((FiniteLocallyFreeSheaf.pullback σ).obj E_colim).obj :=
      eL.inv ≫ (pullbackInvTri σ (νColim B) (hσ_ν_aux B a) E₀.obj).hom ≫
        (Scheme.Modules.pullback σ).map eL.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E_colim).symm
    have hκ_eq : κ_colim_flf.hom.hom = κ_rhs := flfPullbackInvTri_hom_hom σ (νColim B) (hσ_ν_aux B a) E₀
    let L_twist_rhs : (Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued) ⟶ E_colim.obj ⊗ D.glued :=
      (Scheme.Modules.pushforward σ).map (κ_rhs ▷ D.glued) ≫
        (pfTensorLeftIso σ E_colim).inv.app D.glued ≫ (E_colim.obj ◁ D_act)
    have hLt_eq : L_twist_colim = L_twist_rhs :=
      congrArg (fun κ ↦ (Scheme.Modules.pushforward σ).map (κ ▷ D.glued) ≫
        (pfTensorLeftIso σ E_colim).inv.app D.glued ≫ (E_colim.obj ◁ D_act)) hκ_eq
    let z' : Γ((Scheme.Modules.pushforward σ).obj (E'.obj ⊗ D.glued), ⊤) := z
    have hL_act := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤) hLY_eq) z'
    have hL_act' : ((e_CE.hom.hom ▷ D.glued).app ⊤ (L_Y.app ⊤ z)) =
        L_twist_rhs.app ⊤ (((e_CE.hom.hom ▷ D.glued).app ⊤ z)) := by
      have h1 : (L_Y ≫ (e_CE.hom.hom ▷ D.glued)).app ⊤ z' = (e_CE.hom.hom ▷ D.glued).app ⊤ (L_Y.app ⊤ z) := by
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      have h2 : ((Scheme.Modules.pushforward σ).map (e_CE.hom.hom ▷ D.glued) ≫ L_twist_colim).app ⊤ z' =
          L_twist_rhs.app ⊤ ((e_CE.hom.hom ▷ D.glued).app ⊤ z) := by
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app, hLt_eq]
        rfl
      exact h1.symm.trans (hL_act.trans h2)
    have h_lhs : D'_act.app ⊤ (ψ_colim.app ⊤ z) =
        D'_act.app ⊤ (φ_colim.hom.app ⊤ ((e_CE.hom.hom ▷ D.glued).app ⊤ z)) := by
      dsimp only [ψ_colim]; rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have h_rhs : ψ_colim.app ⊤ (L_Y.app ⊤ z) =
        φ_colim.hom.app ⊤ (L_twist_rhs.app ⊤ ((e_CE.hom.hom ▷ D.glued).app ⊤ z)) := by
      have h1 : ψ_colim.app ⊤ (L_Y.app ⊤ z) = φ_colim.hom.app ⊤ ((e_CE.hom.hom ▷ D.glued).app ⊤ (L_Y.app ⊤ z)) := by
        dsimp only [ψ_colim]; rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact h1.trans (congrArg (φ_colim.hom.app ⊤) hL_act')
    dsimp only [φ_colim, L_twist_rhs, κ_rhs, eL, E_colim, L_colim, D, D', D_act, D'_act, σ, S, S', E₀, C] at h_lhs h_rhs
    exact h_lhs.trans (hce.trans h_rhs.symm)
  refine (ConcreteCategory.bijective_of_isIso
    (D'.glued.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top eY0.inv).symm).op).hom).1 ?_
  exact hLHS_top.trans ((h_colim_eq s_top).trans hRHS_top.symm)

end YZeroTwistEquivariance

end Lib.HilbertModularForms.Silliman.DegreeOne
