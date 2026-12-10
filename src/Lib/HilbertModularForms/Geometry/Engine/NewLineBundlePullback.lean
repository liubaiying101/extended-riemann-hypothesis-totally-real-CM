module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Tactic.Lemma

/-!
# Pullback Compatibility of `lineBundleToClass`

Proves that `lineBundleToClass (L.pull p) = LineBundleClass.pullback p (lineBundleToClass L)` for
every scheme morphism `p : Y ⟶ X` and every `L : New.LineBundle X ι`, via
`nonempty_iso_lineBundleToModule_of_trivializations` and TauCeti's `unitIsoRestrictPullback`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open New New.LineBundle TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

section

open Scheme.Modules hiding pullback

private lemma overToRestrict_app_top_one {X : Scheme.{0}} (M : X.Modules) (V : X.Opens)
    (e : _root_.SheafOfModules.unit (X.ringCatSheaf.over V) ≅ M.over V) :
    (M.restrictAppIso V.ι ⊤).hom (((overEquiv V).functor.mapIso e ≪≫
        (overFunctorEquiv V).app M).hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) =
      M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op
        (e.hom.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) := by
  let U₀ : Over V := V.overEquivalence.inverse.obj ⊤
  have hU₀ : U₀.left = V := by ext x; simp [U₀, TopologicalSpace.Opens.overEquivalence]
  have hnat := ConcreteCategory.congr_hom (e.hom.val.naturality
    (Over.homMk (eqToHom hU₀) (Subsingleton.elim _ _) : U₀ ⟶ Over.mk (𝟙 V)).op) (1 : Γ(X, V))
  dsimp at hnat
  change e.hom.val.app (op U₀) ((X.presheaf.map (eqToHom hU₀).op) (1 : Γ(X, V))) =
    M.presheaf.map (eqToHom hU₀).op (e.hom.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) at hnat
  rw [map_one] at hnat; exact hnat

open MonoidalCategory in
private lemma pullbackObjUnitIso_inv_app_one {A B : Scheme.{0}} (g : A ⟶ B) :
    (pullbackObjUnitIso g).inv.app ⊤ (1 : Γ(A, ⊤)) =
      ((pullbackPushforwardAdjunction g).unit.app (𝟙_ B.Modules)).app ⊤ (1 : Γ(B, ⊤)) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun f ↦ Hom.app f ⊤)
    (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom g)) (1 : Γ(B, ⊤))
  rw [Adjunction.homEquiv_unit] at h
  have h1 : (pullbackObjUnitIso g).hom.app ⊤ (((pullbackPushforwardAdjunction g).unit.app
      (𝟙_ B.Modules)).app ⊤ (1 : Γ(B, ⊤))) = (1 : Γ(A, ⊤)) := h.trans (map_one g.appTop.hom)
  have h2 := ConcreteCategory.congr_hom (congrArg (fun f ↦ Hom.app f ⊤)
    (pullbackObjUnitIso g).hom_inv_id)
    (((pullbackPushforwardAdjunction g).unit.app (𝟙_ B.Modules)).app ⊤ (1 : Γ(B, ⊤)))
  change (pullbackObjUnitIso g).inv.app ⊤ ((pullbackObjUnitIso g).hom.app ⊤ _) =
    ((pullbackPushforwardAdjunction g).unit.app (𝟙_ B.Modules)).app ⊤ (1 : Γ(B, ⊤)) at h2
  rw [h1] at h2; erw [← h2]

private lemma restrictFunctorIsoPullback_hom_app_restrictAppIso_inv
    {U Z : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j] (P : Z.Modules) (u : U.Opens)
    (s : Γ(P, j ''ᵁ u)) :
    ((restrictFunctorIsoPullback j).hom.app P).app u ((P.restrictAppIso j u).inv s) =
      ((Scheme.Modules.pullback j).obj P).presheaf.map (homOfLE (j.preimage_image_eq u).ge).op
        (((pullbackPushforwardAdjunction j).unit.app P).app (j ''ᵁ u) s) := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction j)
    (pullbackPushforwardAdjunction j) P
  rw [← restrictFunctorIsoPullback] at hu
  have hn := NatTrans.naturality_apply ((restrictFunctorIsoPullback j).hom.app P).mapPresheaf
    (homOfLE (j.preimage_image_eq u).ge).op (((restrictAdjunction j).unit.app P).app (j ''ᵁ u) s)
  rw [mapPresheaf_app, mapPresheaf_app] at hn; rw [← hu]
  refine Eq.trans ?_ (hn.trans rfl)
  apply congrArg (((restrictFunctorIsoPullback j).hom.app P).app u)
  rw [restrictAdjunction_unit_app_app]
  change (P.restrictAppIso j u).inv s = (P.restrict j).presheaf.map
    (homOfLE (j.preimage_image_eq u).ge).op ((P.restrictAppIso j (j ⁻¹ᵁ (j ''ᵁ u))).inv
      (P.presheaf.map (homOfLE (j.image_preimage_le (j ''ᵁ u))).op s))
  rw [← ConcreteCategory.comp_apply, restrictAppIso_inv_map, ConcreteCategory.comp_apply,
    ← P.presheaf.map_comp_apply, ← op_comp, homOfLE_comp,
    show homOfLE _ = 𝟙 (j ''ᵁ u) from homOfLE_refl _, op_id, P.presheaf.map_id,
    ConcreteCategory.id_apply]

private lemma pullbackComp_hom_app_unit {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (P : C.Modules) (U : C.Opens) (s : Γ(P, U)) :
    ((pullbackComp f g).hom.app P).app (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (((pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj P)).app (g ⁻¹ᵁ U)
          (((pullbackPushforwardAdjunction g).unit.app P).app U s)) =
      ((pullbackPushforwardAdjunction (f ≫ g)).unit.app P).app U s := by
  have h := ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a U)
    (unit_comp_pushforward_map_pullbackComp_inv_app f g P)) s
  change ((pullbackComp f g).inv.app P).app (f ⁻¹ᵁ (g ⁻¹ᵁ U))
      (((pullbackPushforwardAdjunction (f ≫ g)).unit.app P).app U s) =
    ((pullbackPushforwardAdjunction f).unit.app ((Scheme.Modules.pullback g).obj P)).app
      (g ⁻¹ᵁ U) (((pullbackPushforwardAdjunction g).unit.app P).app U s) at h
  rw [← h]; exact ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a (f ⁻¹ᵁ (g ⁻¹ᵁ U)))
    ((pullbackComp f g).app P).inv_hom_id) _

private lemma pullbackCongr_hom_app_unit {A B : Scheme.{0}} {f g : A ⟶ B} (hw : f = g)
    (P : B.Modules) (U : B.Opens) (s : Γ(P, U)) :
    ((pullbackCongr hw).hom.app P).app (f ⁻¹ᵁ U)
        (((pullbackPushforwardAdjunction f).unit.app P).app U s) =
      ((Scheme.Modules.pullback g).obj P).presheaf.map (eqToHom (by rw [hw])).op
        (((pullbackPushforwardAdjunction g).unit.app P).app U s) := by
  subst hw; simp [pullbackCongr]

private lemma unit_app_eqToHom {A B : Scheme.{0}} (g : A ⟶ B) (P : B.Modules)
    {U U' : B.Opens} (h : U = U') (s : Γ(P, U')) :
    ((pullbackPushforwardAdjunction g).unit.app P).app U (P.presheaf.map (eqToHom h).op s) =
      ((Scheme.Modules.pullback g).obj P).presheaf.map (eqToHom (by subst h; rfl)).op
        (((pullbackPushforwardAdjunction g).unit.app P).app U' s) := by subst h; simp

private lemma presheaf_map_homOfLE_comp_eqToHom {Z : Scheme.{0}} (P : Z.Modules)
    {A B C : Z.Opens} (hAB : A ≤ B) (hBC : B = C) (hAC : A = C) (x : Γ(P, C)) :
    P.presheaf.map (homOfLE hAB).op (P.presheaf.map (eqToHom hBC).op x) =
      P.presheaf.map (eqToHom hAC).op x := by
  subst hBC; simp only [eqToHom_refl, op_id, P.presheaf.map_id, ConcreteCategory.id_apply]; congr 1

private lemma hom_app_eqToHom {Z : Scheme.{0}} {P Q : Z.Modules} (φ : P ⟶ Q)
    {U U' : Z.Opens} (h : U = U') (x : Γ(P, U')) :
    φ.app U (P.presheaf.map (eqToHom h).op x) = Q.presheaf.map (eqToHom h).op (φ.app U' x) := by subst h; simp

private lemma restrict_unit_app_top {U Z : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j]
    (P : Z.Modules) {W : Z.Opens} (hW : j ''ᵁ ⊤ = W) (s : Γ(P, W)) :
    ((restrictFunctorIsoPullback j).hom.app P).app ⊤
        ((P.restrictAppIso j ⊤).inv (P.presheaf.map (eqToHom hW).op s)) =
      ((Scheme.Modules.pullback j).obj P).presheaf.map
          (eqToHom (by subst hW; exact (j.preimage_image_eq ⊤).symm : ⊤ = j ⁻¹ᵁ W)).op
        (((pullbackPushforwardAdjunction j).unit.app P).app W s) :=
  (restrictFunctorIsoPullback_hom_app_restrictAppIso_inv j P ⊤ _).trans
    ((congrArg (((Scheme.Modules.pullback j).obj P).presheaf.map (homOfLE (j.preimage_image_eq ⊤).ge).op)
      (unit_app_eqToHom j P hW s)).trans (presheaf_map_homOfLE_comp_eqToHom _ _ _ _ _))

private lemma restrictPullbackIso_inv_unit_top {X Y : Scheme.{0}} (p : Y ⟶ X)
    (M : X.Modules) (V : X.Opens) {s : Γ(M, V)} :
    let W : Y.Opens := p ⁻¹ᵁ V; let f₀ : W.toScheme ⟶ V.toScheme := p.resLE V W le_rfl
    let N := (Scheme.Modules.pullback p).obj M
    ((restrictPullbackIso p V W le_rfl).inv.app M).app ⊤
      (((pullbackPushforwardAdjunction f₀).unit.app (M.restrict V.ι)).app ⊤
        ((M.restrictAppIso V.ι ⊤).inv (M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op s))) =
    (N.restrictAppIso W.ι ⊤).inv (N.presheaf.map (eqToHom (by simp : W.ι ''ᵁ ⊤ = W)).op
      (((pullbackPushforwardAdjunction p).unit.app M).app V s)) := by
  intro W f₀ N
  let rhs0 := ((pullbackPushforwardAdjunction f₀).unit.app (M.restrict V.ι)).app ⊤
    ((M.restrictAppIso V.ι ⊤).inv (M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op s))
  apply (ConcreteCategory.bijective_of_isIso (((restrictPullbackIso p V W le_rfl).hom.app M).app ⊤)).1
  have hlhs : ((restrictPullbackIso p V W le_rfl).hom.app M).app ⊤
      (((restrictPullbackIso p V W le_rfl).inv.app M).app ⊤ rhs0) = rhs0 := by
    have h := ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a ⊤)
      ((restrictPullbackIso p V W le_rfl).inv_hom_id_app M)) rhs0
    rw [Hom.comp_app] at h; erw [ConcreteCategory.comp_apply] at h; exact h.trans (by simp; rfl)
  refine hlhs.trans (Eq.symm ?_)
  rw [restrictPullbackIso_hom_app]; simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  have h1 := restrict_unit_app_top W.ι N (by simp : W.ι ''ᵁ ⊤ = W) (((pullbackPushforwardAdjunction p).unit.app M).app V s)
  have hWp : (⊤ : W.toScheme.Opens) = (W.ι ≫ p) ⁻¹ᵁ V := by simp [W]
  have hfV : (⊤ : W.toScheme.Opens) = (f₀ ≫ V.ι) ⁻¹ᵁ V := by rw [p.resLE_comp_ι le_rfl]; exact hWp
  have h2 := (hom_app_eqToHom ((pullbackComp W.ι p).hom.app M) (by simp : ⊤ = W.ι ⁻¹ᵁ W) _).trans
    (congrArg (((Scheme.Modules.pullback (W.ι ≫ p)).obj M).presheaf.map (eqToHom _).op) (pullbackComp_hom_app_unit W.ι p M V s))
  have h3 := (hom_app_eqToHom ((pullbackCongr (p.resLE_comp_ι le_rfl).symm).hom.app M) hWp
    (((pullbackPushforwardAdjunction (W.ι ≫ p)).unit.app M).app V s)).trans
    ((congrArg (((Scheme.Modules.pullback (f₀ ≫ V.ι)).obj M).presheaf.map (eqToHom hWp).op)
      (pullbackCongr_hom_app_unit (p.resLE_comp_ι le_rfl).symm M V s)).trans
      (presheaf_map_homOfLE_comp_eqToHom _ hWp.le (by rw [p.resLE_comp_ι le_rfl]) hfV _))
  have h4 := (hom_app_eqToHom ((pullbackComp f₀ V.ι).inv.app M) hfV
    (((pullbackPushforwardAdjunction (f₀ ≫ V.ι)).unit.app M).app V s)).trans
    (congrArg (((Scheme.Modules.pullback f₀).obj ((Scheme.Modules.pullback V.ι).obj M)).presheaf.map (eqToHom hfV).op)
      (ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a V) (unit_comp_pushforward_map_pullbackComp_inv_app f₀ V.ι M)) s))
  change _ = ((Scheme.Modules.pullback f₀).obj ((Scheme.Modules.pullback V.ι).obj M)).presheaf.map (eqToHom hfV).op
    (((pullbackPushforwardAdjunction f₀).unit.app ((Scheme.Modules.pullback V.ι).obj M)).app (V.ι ⁻¹ᵁ V)
      (((pullbackPushforwardAdjunction V.ι).unit.app M).app V s)) at h4
  have hnat2 := ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a ⊤)
    ((pullbackPushforwardAdjunction f₀).unit.naturality ((restrictFunctorIsoPullback V.ι).inv.app M)))
    (((restrictFunctorIsoPullback V.ι).hom.app M).app ⊤
      ((M.restrictAppIso V.ι ⊤).inv (M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op s)))
  rw [Hom.comp_app, Hom.comp_app, Functor.id_map, Functor.comp_map, pushforward_map_app] at hnat2
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat2
  have hcancel := ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a ⊤)
    ((restrictFunctorIsoPullback V.ι).hom_inv_id_app M))
    ((M.restrictAppIso V.ι ⊤).inv (M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op s))
  rw [Hom.comp_app, Hom.id_app] at hcancel; erw [ConcreteCategory.comp_apply] at hcancel
  replace hcancel := hcancel.trans (ConcreteCategory.id_apply _)
  have h5a := (unit_app_eqToHom f₀ ((Scheme.Modules.pullback V.ι).obj M) (by simp : ⊤ = V.ι ⁻¹ᵁ V)
    (((pullbackPushforwardAdjunction V.ι).unit.app M).app V s)).symm
  have h5b := congrArg (((pullbackPushforwardAdjunction f₀).unit.app ((Scheme.Modules.pullback V.ι).obj M)).app ⊤)
    (restrict_unit_app_top V.ι M (by simp : V.ι ''ᵁ ⊤ = V) s).symm
  have h5 := (congrArg (fun a ↦ ((Scheme.Modules.pullback f₀).map ((restrictFunctorIsoPullback V.ι).inv.app M)).app ⊤ a)
    (h5a.trans h5b)).trans (hnat2.symm.trans (congrArg (((pullbackPushforwardAdjunction f₀).unit.app (M.restrict V.ι)).app ⊤) hcancel))
  let g4 := ((Scheme.Modules.pullback f₀).map ((restrictFunctorIsoPullback V.ι).inv.app M)).app ⊤
  let g3 x := g4 (((pullbackComp f₀ V.ι).inv.app M).app ⊤ x)
  let g2 x := g3 (((pullbackCongr (p.resLE_comp_ι le_rfl).symm).hom.app M).app ⊤ x)
  let g1 x := g2 (((pullbackComp W.ι p).hom.app M).app ⊤ x)
  exact (congrArg g1 h1).trans ((congrArg g2 h2).trans ((congrArg g3 h3).trans ((congrArg g4 h4).trans h5)))

open MonoidalCategory in
private lemma restrictPullbackComp_app_top_one {X Y : Scheme.{0}} (p : Y ⟶ X)
    (M : X.Modules) (V : X.Opens)
    (e : _root_.SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) {s : Γ(M, V)}
    (hs : (M.restrictAppIso V.ι ⊤).hom (e.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) =
      M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op s) :
    let W : Y.Opens := p ⁻¹ᵁ V
    let f₀ : W.toScheme ⟶ V.toScheme := p.resLE V W le_rfl
    let N := (Scheme.Modules.pullback p).obj M
    let ep := (pullbackObjUnitIso f₀).symm ≪≫ (Scheme.Modules.pullback f₀).mapIso e ≪≫
      ((restrictPullbackIso p V W le_rfl).app M).symm
    (N.restrictAppIso W.ι ⊤).hom (ep.hom.val.app (op ⊤) (1 : Γ(W.toScheme, ⊤))) =
    N.presheaf.map (eqToHom (by simp : W.ι ''ᵁ ⊤ = W)).op
      (((pullbackPushforwardAdjunction p).unit.app M).app V s) := by
  intro W f₀ N ep
  have hstep1 : ep.hom.val.app (op ⊤) (1 : Γ(W.toScheme, ⊤)) =
      ((restrictPullbackIso p V W le_rfl).inv.app M).app ⊤
        (((Scheme.Modules.pullback f₀).map e.hom).app ⊤
          ((pullbackObjUnitIso f₀).inv.app ⊤ (1 : Γ(W.toScheme, ⊤)))) := rfl
  have hnat1 := ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a ⊤)
    ((pullbackPushforwardAdjunction f₀).unit.naturality e.hom)) (1 : Γ(V.toScheme, ⊤))
  change ((pullbackPushforwardAdjunction f₀).unit.app (M.restrict V.ι)).app ⊤
        (e.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) =
      ((Scheme.Modules.pullback f₀).map e.hom).app ⊤ (((pullbackPushforwardAdjunction f₀).unit.app
        (𝟙_ V.toScheme.Modules)).app ⊤ (1 : Γ(V.toScheme, ⊤))) at hnat1
  have hs' : e.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤)) =
      (M.restrictAppIso V.ι ⊤).inv (M.presheaf.map (eqToHom (by simp : V.ι ''ᵁ ⊤ = V)).op s) := by
    rw [← hs]; exact (ConcreteCategory.congr_hom (M.restrictAppIso V.ι ⊤).hom_inv_id _).symm
  rw [hstep1, pullbackObjUnitIso_inv_app_one, ← hnat1, hs', restrictPullbackIso_inv_unit_top p M V]
  exact ConcreteCategory.congr_hom (N.restrictAppIso W.ι ⊤).inv_hom_id _

private lemma map_comp_homOfLE {Z : Scheme.{0}} {A B C : Z.Opens}
    (f : C ≤ B) (g : B ≤ A) (x : Γ(Z, A)) :
    Z.presheaf.map (homOfLE f).op (Z.presheaf.map (homOfLE g).op x) =
      Z.presheaf.map (homOfLE (f.trans g)).op x := by
  rw [← CommRingCat.comp_apply, ← Z.presheaf.map_comp]; rfl

private lemma map_refl_homOfLE {Z : Scheme.{0}} {A : Z.Opens} (h : A ≤ A) (x : Γ(Z, A)) :
    Z.presheaf.map (homOfLE h).op x = x := by change Z.presheaf.map (𝟙 _) _ = _; simp

private def lineBundleGen {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i : ι) :
    Γ(lineBundleToModule L, L.opens i) :=
  ⟨fun k ↦ X.presheaf.map (homOfLE (le_inf inf_le_right inf_le_left :
      L.opens i ⊓ L.opens k ≤ L.opens k ⊓ L.opens i)).op (lineBundleTransSection L k i),
    fun k l ↦ by
      simp only [map_comp_homOfLE]
      exact (lineBundleTransSection_trans L k l i
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) inf_le_left).symm⟩

private lemma lineBundleGen_cocycle {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i j : ι) :
    (lineBundleToModule L).presheaf.map
        (homOfLE (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j)).op (lineBundleGen L j) =
      lineBundleTransSection L i j • (lineBundleToModule L).presheaf.map
        (homOfLE (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)).op (lineBundleGen L i) := by
  apply Subtype.ext; funext k
  change X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k j)) =
    X.presheaf.map _ (lineBundleTransSection L i j) *
      X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k i))
  simp only [map_comp_homOfLE]; rw [mul_comm]
  exact (lineBundleTransSection_trans L k i j
    inf_le_right (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)).symm

private def lineBundleOverUnitIso {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i : ι) :
    _root_.SheafOfModules.unit (X.ringCatSheaf.over (L.opens i)) ≅
      (lineBundleToModule L).over (L.opens i) :=
  let M := lineBundleToModule L
  let eU (U : Over (L.opens i)) :
      Γ(X, U.left) ≃ₗ[Γ(X, U.left)] lineBundleSectionsSubmodule L U.left :=
    { toFun r := r • M.presheaf.map U.hom.op (lineBundleGen L i)
      invFun s := X.presheaf.map (homOfLE (le_inf le_rfl U.hom.le)).op (s.1 i)
      map_add' r₁ r₂ := add_smul r₁ r₂ _, map_smul' r₁ r₂ := mul_smul r₁ r₂ _
      left_inv r := by
        change X.presheaf.map _ (X.presheaf.map _ r *
          X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L i i))) = r
        rw [lineBundleTransSection_self, map_one, map_one, mul_one, map_comp_homOfLE,
          map_refl_homOfLE]
      right_inv s := Subtype.ext <| funext fun k ↦ by
        have hs := congrArg (X.presheaf.map (homOfLE (le_inf inf_le_left
          (le_inf inf_le_right (inf_le_left.trans U.hom.le)))).op) (s.2 k i)
        change X.presheaf.map _ (X.presheaf.map _ (s.1 i)) *
          X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k i)) = s.1 k
        simp only [map_mul, map_comp_homOfLE, map_refl_homOfLE] at hs ⊢
        rw [mul_comm]; exact hs.symm }
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
    (_root_.PresheafOfModules.isoMk (fun U ↦ (eU U.unop).toModuleIso) fun {U V} f ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; apply Subtype.ext; funext k
      let r' : Γ(X, U.unop.left) := r
      show X.presheaf.map (homOfLE inf_le_left).op (X.presheaf.map f.unop.left.op r') *
          X.presheaf.map (homOfLE (inf_le_inf_right _ V.unop.hom.le)).op ((lineBundleGen L i).1 k) =
        X.presheaf.map (homOfLE (inf_le_inf_right _ f.unop.left.le)).op
          (X.presheaf.map (homOfLE inf_le_left).op r' *
            X.presheaf.map (homOfLE (inf_le_inf_right _ U.unop.hom.le)).op ((lineBundleGen L i).1 k))
      have hf : f.unop.left = homOfLE f.unop.left.le := rfl
      rw [hf]; simp only [map_mul, map_comp_homOfLE])

private lemma unit_map_preimage {X Y : Scheme.{0}} (p : Y ⟶ X) (M : X.Modules)
    {U V : X.Opens} {WV : Y.Opens} (hV : WV = p ⁻¹ᵁ V) (hUV : V ≤ U) (hW : WV ≤ p ⁻¹ᵁ U)
    (s : Γ(M, U)) :
    ((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE hW).op
        (((pullbackPushforwardAdjunction p).unit.app M).app U s) =
      ((Scheme.Modules.pullback p).obj M).presheaf.map (eqToHom hV).op
        (((pullbackPushforwardAdjunction p).unit.app M).app V
          (M.presheaf.map (homOfLE hUV).op s)) := by
  subst hV; rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; erw [ConcreteCategory.id_apply]
  exact (((pullbackPushforwardAdjunction p).unit.app M).mapPresheaf.naturality_apply
    (homOfLE hUV).op s).symm

private lemma unit_app_smul_eq_appLE {X Y : Scheme.{0}} (p : Y ⟶ X) (M : X.Modules)
    {U : X.Opens} {W : Y.Opens} (hW : W = p ⁻¹ᵁ U) (r : Γ(X, U)) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback p).obj M).presheaf.map (eqToHom hW).op
        (((pullbackPushforwardAdjunction p).unit.app M).app U (r • s)) =
      p.appLE U W hW.le r • ((Scheme.Modules.pullback p).obj M).presheaf.map (eqToHom hW).op
        (((pullbackPushforwardAdjunction p).unit.app M).app U s) := by
  subst hW; rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  erw [ConcreteCategory.id_apply, ConcreteCategory.id_apply,
    ((pullbackPushforwardAdjunction p).unit.app M).app_smul]
  let x : Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    ((pullbackPushforwardAdjunction p).unit.app M).app U s
  change p.app U r • x = p.appLE U (p ⁻¹ᵁ U) le_rfl r • x; rw [Scheme.Hom.app_eq_appLE]

end

/-- Pulling back a `New.LineBundle` along `p : Y ⟶ X` commutes with `lineBundleToInvertibleSheaf`
up to isomorphism of `𝒪_Y`-modules. -/
theorem nonempty_iso_pullback_lineBundleToModule {X Y : Scheme.{0}} {ι : Type}
    (L : LineBundle X ι) (p : Y ⟶ X) :
    Nonempty (((InvertibleSheaf.pullback p).obj (lineBundleToInvertibleSheaf L)).obj ≅
      lineBundleToModule (L.pull p)) := by
  let M : X.Modules := lineBundleToModule L
  let N : Y.Modules := (Scheme.Modules.pullback p).obj M
  let W (i : ι) : Y.Opens := (L.pull p).opens i
  let e_res (i : ι) :
      _root_.SheafOfModules.unit (L.opens i).toScheme.ringCatSheaf ≅ M.restrict (L.opens i).ι :=
    (Scheme.Modules.overEquiv (L.opens i)).functor.mapIso (lineBundleOverUnitIso L i) ≪≫
      (Scheme.Modules.overFunctorEquiv (L.opens i)).app M
  let e_pull_res (i : ι) :
      _root_.SheafOfModules.unit (W i).toScheme.ringCatSheaf ≅ N.restrict (W i).ι :=
    (Scheme.Modules.pullbackObjUnitIso (p.resLE (L.opens i) (W i) le_rfl)).symm ≪≫
      (Scheme.Modules.pullback (p.resLE (L.opens i) (W i) le_rfl)).mapIso (e_res i) ≪≫
      ((Scheme.Modules.restrictPullbackIso p (L.opens i) (W i) le_rfl).app M).symm
  let e_Y (i : ι) :
      _root_.SheafOfModules.unit (Y.ringCatSheaf.over (W i)) ≅ N.over (W i) :=
    (Scheme.Modules.overEquiv (W i)).fullyFaithfulFunctor.preimageIso
      (e_pull_res i ≪≫ ((Scheme.Modules.overFunctorEquiv (W i)).app N).symm)
  have hgen_X (i : ι) : (lineBundleOverUnitIso L i).hom.val.app (op (Over.mk (𝟙 (L.opens i))))
      (1 : Γ(X, L.opens i)) = lineBundleGen L i := by
    change (1 : Γ(X, L.opens i)) • M.presheaf.map (𝟙 (L.opens i)).op (lineBundleGen L i) = _
    rw [one_smul, op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
  have hgen_Y (i : ι) : (e_Y i).hom.val.app (op (Over.mk (𝟙 (W i)))) (1 : Γ(Y, W i)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app (L.opens i)
        (lineBundleGen L i) := by
    have h1 := overToRestrict_app_top_one N (W i) (e_Y i)
    have hpre : (Scheme.Modules.overEquiv (W i)).functor.map (e_Y i).hom =
        (e_pull_res i ≪≫ ((Scheme.Modules.overFunctorEquiv (W i)).app N).symm).hom :=
      (Scheme.Modules.overEquiv (W i)).fullyFaithfulFunctor.map_preimage _
    have hiso : (Scheme.Modules.overEquiv (W i)).functor.mapIso (e_Y i) ≪≫
        (Scheme.Modules.overFunctorEquiv (W i)).app N = e_pull_res i := by
      ext1; change (Scheme.Modules.overEquiv (W i)).functor.map (e_Y i).hom ≫
        ((Scheme.Modules.overFunctorEquiv (W i)).app N).hom = (e_pull_res i).hom
      rw [hpre]; exact (Category.assoc _ _ _).trans (by
        rw [Iso.symm_hom, Iso.inv_hom_id ((Scheme.Modules.overFunctorEquiv (W i)).app N)]
        exact Category.comp_id _)
    rw [hiso] at h1
    have h2 := restrictPullbackComp_app_top_one p M (L.opens i) (e_res i)
      ((overToRestrict_app_top_one M (L.opens i) (lineBundleOverUnitIso L i)).trans
        (by rw [hgen_X i]))
    exact (ConcreteCategory.bijective_of_isIso
      (N.presheaf.map (eqToHom (by simp : (W i).ι ''ᵁ ⊤ = W i)).op)).1 (h1.symm.trans h2)
  refine nonempty_iso_lineBundleToModule_of_trivializations (L.pull p) N e_Y fun i j ↦ ?_
  have hinf : W i ⊓ W j = p ⁻¹ᵁ (L.opens i ⊓ L.opens j) := by rw [Scheme.Hom.preimage_inf]; rfl
  have hR := unit_map_preimage p M hinf inf_le_right (inf_le_right : W i ⊓ W j ≤ W j)
    (lineBundleGen L j)
  have hL := unit_map_preimage p M hinf inf_le_left (inf_le_left : W i ⊓ W j ≤ W i)
    (lineBundleGen L i)
  refine (congrArg _ (hgen_Y j)).trans (hR.trans ?_)
  rw [lineBundleGen_cocycle L i j, unit_app_smul_eq_appLE p M hinf, ← lineBundleTransSection_pull]
  exact congrArg (lineBundleTransSection (L.pull p) i j • ·)
    (hL.symm.trans (congrArg _ (hgen_Y i).symm))

/-- `lineBundleToClass` commutes with pullback along every scheme morphism `p : Y ⟶ X`. -/
theorem lineBundleToClass_pull {X Y : Scheme.{0}} {ι : Type}
    (L : LineBundle X ι) (p : Y ⟶ X) :
    lineBundleToClass (L.pull p) = LineBundleClass.pullback p (lineBundleToClass L) := by
  rw [lineBundleToClass, lineBundleToClass, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff]
  obtain ⟨e⟩ := nonempty_iso_pullback_lineBundleToModule L p
  exact ⟨e.symm⟩

end Lib.HilbertModularForms.Geometry.Engine
