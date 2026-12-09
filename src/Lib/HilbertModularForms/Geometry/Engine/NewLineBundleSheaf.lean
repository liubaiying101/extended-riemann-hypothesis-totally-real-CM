module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleCocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Associated `InvertibleSheaf` of a `New.LineBundle`

Constructs `lineBundleToModule L : X.Modules`, `lineBundleToInvertibleSheaf L : InvertibleSheaf X`,
`lineBundleToClass L : LineBundleClass X`, and the universal cocycle recognition theorem
`nonempty_iso_lineBundleToModule_of_trivializations`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open New New.LineBundle TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma presheaf_map_comp_apply {X : Scheme.{0}} {A B C : X.Opens}
    (f : C ≤ B) (g : B ≤ A) (x : Γ(X, A)) :
    X.presheaf.map (homOfLE f).op (X.presheaf.map (homOfLE g).op x) =
      X.presheaf.map (homOfLE (f.trans g)).op x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

private lemma mod_presheaf_map_comp_apply {X : Scheme.{0}} {M : X.Modules} {A B C : X.Opens}
    (f : C ≤ B) (g : B ≤ A) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE f).op (M.presheaf.map (homOfLE g).op m) =
      M.presheaf.map (homOfLE (f.trans g)).op m := by
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl

private lemma mod_presheaf_map_smul {X : Scheme.{0}} {M : X.Modules} {A B : X.Opens}
    (f : B ≤ A) (r : Γ(X, A)) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE f).op (r • m) =
      X.presheaf.map (homOfLE f).op r • M.presheaf.map (homOfLE f).op m :=
  (M.val.map (homOfLE f).op).hom.map_smul r m

/-- `AddSubgroup` of `∏ i, Γ(X, U ⊓ L.opens i)` cut out by `s_i = g_ij · s_j`. -/
def lineBundleSectionsSubmodule {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι)
    (U : X.Opens) : AddSubgroup (∀ i : ι, Γ(X, U ⊓ L.opens i)) where
  carrier := {s | ∀ i j : ι,
    X.presheaf.map (homOfLE (inf_le_inf_left U inf_le_left :
        U ⊓ (L.opens i ⊓ L.opens j) ≤ U ⊓ L.opens i)).op (s i) =
      X.presheaf.map (homOfLE inf_le_right).op (lineBundleTransSection L i j) *
        X.presheaf.map (homOfLE (inf_le_inf_left U inf_le_right :
          U ⊓ (L.opens i ⊓ L.opens j) ≤ U ⊓ L.opens j)).op (s j)}
  zero_mem' _ _ := by simp
  add_mem' ha hb i j := by simp only [Pi.add_apply, map_add, ha i j, hb i j, mul_add]
  neg_mem' ha i j := by simp only [Pi.neg_apply, map_neg, ha i j, mul_neg]

instance lineBundleSectionsModule {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι)
    (U : X.Opens) : Module Γ(X, U) (lineBundleSectionsSubmodule L U) where
  smul r s := ⟨fun i ↦ X.presheaf.map (homOfLE inf_le_left).op r * s.1 i, fun i j ↦ by
    have h1 : ∀ {W : X.Opens} (h : U ⊓ (L.opens i ⊓ L.opens j) ≤ W) (h' : W ≤ U),
        X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE h').op r) =
          X.presheaf.map (homOfLE (h.trans h')).op r := fun _ _ ↦ by
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
    simp only [map_mul, h1, s.2 i j]; ring⟩
  one_smul s := Subtype.ext <| funext fun i ↦ by
    change X.presheaf.map _ 1 * s.1 i = s.1 i; rw [map_one, one_mul]
  mul_smul _ _ s := Subtype.ext <| funext fun i ↦ by
    change X.presheaf.map _ (_ * _) * s.1 i = _; rw [map_mul, mul_assoc]; rfl
  smul_zero _ := Subtype.ext <| funext fun _ ↦ mul_zero _
  smul_add _ _ _ := Subtype.ext <| funext fun _ ↦ mul_add _ _ _
  add_smul _ _ s := Subtype.ext <| funext fun i ↦ by
    change X.presheaf.map _ (_ + _) * s.1 i = _; rw [map_add, add_mul]; rfl
  zero_smul s := Subtype.ext <| funext fun i ↦ by
    change X.presheaf.map _ 0 * s.1 i = 0; rw [map_zero, zero_mul]

/-- Presheaf of abelian groups of sections of `L : New.LineBundle X ι`. -/
def lineBundlePresheafInAb {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) :
    X.Opensᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (lineBundleSectionsSubmodule L U.unop)
  map {U V} h := AddCommGrpCat.ofHom
    { toFun s := ⟨fun i ↦ X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i) h.unop.le)).op (s.1 i),
        fun i j ↦ by
          have h1 := congrArg
            (X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i ⊓ L.opens j) h.unop.le)).op) (s.2 i j)
          have hc : ∀ {A B C : X.Opens} (f : C ≤ B) (g : B ≤ A) (x : Γ(X, A)),
              X.presheaf.map (homOfLE f).op (X.presheaf.map (homOfLE g).op x) =
                X.presheaf.map (homOfLE (f.trans g)).op x := fun _ _ _ ↦ by
            rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
          simpa only [map_mul, hc] using h1⟩
      map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
      map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _ }
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by
    change X.presheaf.map (𝟙 _) _ = _; simp
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by
    change X.presheaf.map _ _ = X.presheaf.map _ (X.presheaf.map _ _)
    rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

/-- Presheaf of `𝒪_X`-modules attached to `L : New.LineBundle X ι`. -/
def lineBundleToPresheaf {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) :
    PresheafOfModules.{0} X.ringCatSheaf.obj :=
  letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((lineBundlePresheafInAb L).obj U) :=
    inferInstanceAs (Module Γ(X, U.unop) (lineBundleSectionsSubmodule L U.unop))
  .ofPresheaf (lineBundlePresheafInAb L) fun {U V} h r s ↦ Subtype.ext <| funext fun i ↦ by
    change X.presheaf.map _ (X.presheaf.map _ r * s.1 i) =
      X.presheaf.map _ (X.presheaf.map h r) * X.presheaf.map _ (s.1 i)
    rw [map_mul, ← CommRingCat.comp_apply, ← X.presheaf.map_comp,
      ← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

theorem isSheaf_lineBundleToPresheaf {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (lineBundleToPresheaf L).presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (lineBundleToPresheaf L).presheaf).mpr ?_
  intro α U sf hsf
  have hcover : ∀ i : ι, (iSup U) ⊓ L.opens i ≤ ⨆ a : α, U a ⊓ L.opens i := fun _ ↦ by rw [← iSup_inf_eq]
  have huniq : ∀ i : ι, ∃! si : Γ(X, (iSup U) ⊓ L.opens i),
      ∀ a : α, X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i) (le_iSup U a))).op si =
        (sf a).1 i := fun i ↦ by
    refine X.sheaf.existsUnique_gluing' (fun a ↦ U a ⊓ L.opens i) ((iSup U) ⊓ L.opens i)
      (fun a ↦ homOfLE (inf_le_inf_right (L.opens i) (le_iSup U a))) (hcover i) (fun a ↦ (sf a).1 i) fun a b ↦ ?_
    have hM : (U a ⊓ L.opens i) ⊓ (U b ⊓ L.opens i) ≤ (U a ⊓ U b) ⊓ L.opens i :=
      le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)
    have h1 := congrArg (X.presheaf.map (homOfLE hM).op) (congrArg (fun x ↦ x.1 i) (hsf a b))
    change X.presheaf.map (homOfLE hM).op (X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i) inf_le_left)).op ((sf a).1 i)) =
      X.presheaf.map (homOfLE hM).op (X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i) inf_le_right)).op ((sf b).1 i)) at h1
    simp only [presheaf_map_comp_apply] at h1
    exact h1
  let s_fun : ∀ i : ι, Γ(X, (iSup U) ⊓ L.opens i) := fun i ↦ (huniq i).choose
  have hs_spec : ∀ i a, X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i) (le_iSup U a))).op (s_fun i) = (sf a).1 i :=
    fun i ↦ (huniq i).choose_spec.1
  have hs_mem : ∀ i j : ι,
      X.presheaf.map (homOfLE (inf_le_inf_left (iSup U) inf_le_left :
          (iSup U) ⊓ (L.opens i ⊓ L.opens j) ≤ (iSup U) ⊓ L.opens i)).op (s_fun i) =
        X.presheaf.map (homOfLE inf_le_right).op (lineBundleTransSection L i j) *
          X.presheaf.map (homOfLE (inf_le_inf_left (iSup U) inf_le_right :
            (iSup U) ⊓ (L.opens i ⊓ L.opens j) ≤ (iSup U) ⊓ L.opens j)).op (s_fun j) := fun i j ↦ by
    refine X.sheaf.eq_of_locally_eq' (fun a ↦ U a ⊓ (L.opens i ⊓ L.opens j)) ((iSup U) ⊓ (L.opens i ⊓ L.opens j))
      (fun a ↦ homOfLE (inf_le_inf_right (L.opens i ⊓ L.opens j) (le_iSup U a))) (by rw [← iSup_inf_eq]) _ _ fun a ↦ ?_
    change X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i ⊓ L.opens j) (le_iSup U a))).op
        (X.presheaf.map (homOfLE (inf_le_inf_left (iSup U) inf_le_left)).op (s_fun i)) =
      X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i ⊓ L.opens j) (le_iSup U a))).op
        (X.presheaf.map (homOfLE inf_le_right).op (lineBundleTransSection L i j) *
          X.presheaf.map (homOfLE (inf_le_inf_left (iSup U) inf_le_right)).op (s_fun j))
    simp only [map_mul, presheaf_map_comp_apply]
    have hs_i : X.presheaf.map (homOfLE ((inf_le_inf_right (L.opens i ⊓ L.opens j) (le_iSup U a)).trans
        (inf_le_inf_left (iSup U) inf_le_left))).op (s_fun i) =
        X.presheaf.map (homOfLE (inf_le_inf_left (U a) inf_le_left)).op ((sf a).1 i) := by rw [← hs_spec i a, presheaf_map_comp_apply]
    have hs_j : X.presheaf.map (homOfLE ((inf_le_inf_right (L.opens i ⊓ L.opens j) (le_iSup U a)).trans
        (inf_le_inf_left (iSup U) inf_le_right))).op (s_fun j) =
        X.presheaf.map (homOfLE (inf_le_inf_left (U a) inf_le_right)).op ((sf a).1 j) := by rw [← hs_spec j a, presheaf_map_comp_apply]
    rw [hs_i, hs_j, (sf a).2 i j]
  refine ⟨⟨s_fun, hs_mem⟩, fun a ↦ Subtype.ext <| funext fun i ↦ hs_spec i a, fun s' hs' ↦
    Subtype.ext <| funext fun i ↦ (huniq i).choose_spec.2 (s'.1 i) fun a ↦ congrArg (fun x ↦ x.1 i) (hs' a)⟩

/-- The `𝒪_X`-module sheaf associated to `L : New.LineBundle X ι`. -/
def lineBundleToModule {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) : X.Modules :=
  ⟨lineBundleToPresheaf L, isSheaf_lineBundleToPresheaf L⟩

theorem isInvertible_lineBundleToModule {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (lineBundleToModule L) := by
  let b : ∀ i : ι, (lineBundlePresheafInAb L).obj (op (L.opens i)) := fun i ↦
    ⟨fun j ↦ X.presheaf.map (homOfLE (le_of_eq (inf_comm _ _))).op (lineBundleTransSection L j i), fun j k ↦ by
      have htrans := lineBundleTransSection_trans L j k i (U := L.opens i ⊓ (L.opens j ⊓ L.opens k))
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) inf_le_left
      simp only [presheaf_map_comp_apply]; exact htrans.symm⟩
  let sec : ∀ i : ι, ((lineBundleToModule L).over (L.opens i)).sections := fun i ↦
    ⟨fun V ↦ (lineBundlePresheafInAb L).map V.unop.hom.op (b i), fun {V W} f ↦ by
      change (lineBundlePresheafInAb L).map f.unop.left.op ((lineBundlePresheafInAb L).map V.unop.hom.op (b i)) =
        (lineBundlePresheafInAb L).map W.unop.hom.op (b i)
      rw [← ConcreteCategory.comp_apply, ← (lineBundlePresheafInAb L).map_comp]; rfl⟩
  let trivs : ∀ i : ι, _root_.SheafOfModules.unit (X.ringCatSheaf.over (L.opens i)) ≅
      (lineBundleToModule L).over (L.opens i) := fun i ↦ by
    have : IsIso (((lineBundleToModule L).over (L.opens i)).unitHomEquiv.symm (sec i)) := by
      refine TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (sec i) fun V ↦ ?_
      let W : X.Opens := (Over.forget (L.opens i)).obj V.unop
      have hW : W ≤ L.opens i := V.unop.hom.le
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun s ↦ (X.presheaf.map (homOfLE (le_inf le_rfl hW)).op (s.1 i) : Γ(X, W)), ?_, ?_⟩
      · intro r; let r0 : Γ(X, W) := r
        have hsec_i : ((sec i).eval V).1 i = 1 := by
          change X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L i i)) = 1
          rw [lineBundleTransSection_self, map_one, map_one]
        have hmul : (r • (sec i).eval V).1 i = X.presheaf.map (homOfLE inf_le_left).op r0 * ((sec i).eval V).1 i := rfl
        change X.presheaf.map (homOfLE (le_inf le_rfl hW)).op ((r • (sec i).eval V).1 i) = r0
        rw [hmul, hsec_i, mul_one, presheaf_map_comp_apply]; change X.presheaf.map (𝟙 W).op r0 = r0; simp
      · intro s; let s0 : lineBundleSectionsSubmodule L W := s; refine Subtype.ext <| funext fun j ↦ ?_
        have hs := congrArg (X.presheaf.map (homOfLE
          (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hW)))).op) (s0.2 j i)
        simp only [map_mul, presheaf_map_comp_apply] at hs
        have hsec_j : ((sec i).eval V).1 j =
            X.presheaf.map (homOfLE (le_inf inf_le_right (inf_le_left.trans hW))).op (lineBundleTransSection L j i) := by
          change X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L j i)) = _; exact presheaf_map_comp_apply _ _ _
        let rs : (X.ringCatSheaf.over (L.opens i)).obj.obj V := X.presheaf.map (homOfLE (le_inf le_rfl hW)).op (s0.1 i)
        have hmul : (rs • (sec i).eval V).1 j =
            X.presheaf.map (homOfLE inf_le_left).op (rs : Γ(X, W)) * ((sec i).eval V).1 j := rfl
        change (rs • (sec i).eval V).1 j = s0.1 j
        rw [hmul, hsec_j, presheaf_map_comp_apply, mul_comm]
        exact hs.symm.trans (by change X.presheaf.map (𝟙 _).op (s0.1 j) = s0.1 j; simp)
    exact asIso (((lineBundleToModule L).over (L.opens i)).unitHomEquiv.symm (sec i))
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofIsOpenCover X L.opens
    (TopologicalSpace.IsOpenCover.mk L.cover) trivs).isInvertible

/-- The `InvertibleSheaf X` associated to `L : New.LineBundle X ι`. -/
def lineBundleToInvertibleSheaf {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) :
    InvertibleSheaf X := ⟨lineBundleToModule L, isInvertible_lineBundleToModule L⟩

/-- The `TauCeti.AlgebraicGeometry.LineBundleClass X` associated to `L : New.LineBundle X ι`. -/
def lineBundleToClass {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) : LineBundleClass X :=
  LineBundleClass.mk (lineBundleToInvertibleSheaf L)

/-- Universal cocycle recognition theorem: trivializations on `L.opens i` whose basis sections
satisfy `gen j = g_ij • gen i` on `L.opens i ⊓ L.opens j` yield `M ≅ lineBundleToModule L`. -/
theorem nonempty_iso_lineBundleToModule_of_trivializations {X : Scheme.{0}} {ι : Type}
    (L : LineBundle X ι) (M : X.Modules)
    (e : ∀ i : ι, _root_.SheafOfModules.unit (X.ringCatSheaf.over (L.opens i)) ≅ M.over (L.opens i))
    (hcocycle : ∀ i j : ι,
      M.presheaf.map (homOfLE (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j)).op
          ((e j).hom.val.app (op (Over.mk (𝟙 (L.opens j)))) (1 : Γ(X, L.opens j))) =
        lineBundleTransSection L i j •
          M.presheaf.map (homOfLE (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)).op
            ((e i).hom.val.app (op (Over.mk (𝟙 (L.opens i)))) (1 : Γ(X, L.opens i)))) :
    Nonempty (M ≅ lineBundleToModule L) := by
  let b : ∀ i : ι, Γ(M, L.opens i) := fun i ↦
    (e i).hom.val.app (op (Over.mk (𝟙 (L.opens i)))) (1 : Γ(X, L.opens i))
  have he_hom : ∀ (i : ι) {W : X.Opens} (hW : W ≤ L.opens i) (r : Γ(X, W)),
      (e i).hom.val.app (op (Over.mk (homOfLE hW))) r = r • M.presheaf.map (homOfLE hW).op (b i) := by
    intro i W hW r
    let one_i : (_root_.SheafOfModules.unit (X.ringCatSheaf.over (L.opens i))).val.obj
        (op (Over.mk (𝟙 (L.opens i)))) := (1 : Γ(X, L.opens i))
    have hnat := ((_root_.SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
      (e i).hom).naturality_apply (Over.homMk (homOfLE hW) :
        Over.mk (homOfLE hW) ⟶ Over.mk (𝟙 (L.opens i))).op one_i
    have h1 : (e i).hom.val.app (op (Over.mk (homOfLE hW))) (1 : Γ(X, W)) =
        M.presheaf.map (homOfLE hW).op (b i) := by
      have hu : ((_root_.SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).obj
          (_root_.SheafOfModules.unit (X.ringCatSheaf.over (L.opens i)))).map
            (Over.homMk (homOfLE hW) : Over.mk (homOfLE hW) ⟶ Over.mk (𝟙 (L.opens i))).op one_i =
          (1 : Γ(X, W)) := map_one (X.presheaf.map (homOfLE hW).op).hom
      change ((_root_.SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
          (e i).hom).app (op (Over.mk (homOfLE hW))) (1 : Γ(X, W)) = _
      rw [← hu, hnat]; rfl
    let r' : (X.ringCatSheaf.over (L.opens i)).obj.obj (op (Over.mk (homOfLE hW))) := r
    let one_W : (_root_.SheafOfModules.unit (X.ringCatSheaf.over (L.opens i))).val.obj
        (op (Over.mk (homOfLE hW))) := (1 : Γ(X, W))
    have hsm := ((e i).hom.val.app (op (Over.mk (homOfLE hW)))).hom.map_smul r' one_W
    conv_lhs => rw [← (mul_one r : r' • one_W = r)]
    change (e i).hom.val.app (op (Over.mk (homOfLE hW))) (r' • one_W) = _
    rw [hsm, h1]; rfl
  have he_inv_hom : ∀ (i : ι) {W : X.Opens} (hW : W ≤ L.opens i) (r : Γ(X, W)),
      (e i).inv.val.app (op (Over.mk (homOfLE hW)))
        ((e i).hom.val.app (op (Over.mk (homOfLE hW))) r) = r := fun i _ hW r ↦
    Iso.hom_inv_id_apply ((_root_.SheafOfModules.forget _ ⋙
      PresheafOfModules.toPresheaf _).mapIso (e i) |>.app (op (Over.mk (homOfLE hW)))) r
  have he_hom_inv : ∀ (i : ι) {W : X.Opens} (hW : W ≤ L.opens i) (m : Γ(M, W)),
      (e i).hom.val.app (op (Over.mk (homOfLE hW)))
        ((e i).inv.val.app (op (Over.mk (homOfLE hW))) m) = m := fun i _ hW m ↦
    Iso.inv_hom_id_apply ((_root_.SheafOfModules.forget _ ⋙
      PresheafOfModules.toPresheaf _).mapIso (e i) |>.app (op (Over.mk (homOfLE hW)))) m
  have hb_cocycle : ∀ (i j : ι) {W : X.Opens}
      (hi : W ≤ L.opens i) (hj : W ≤ L.opens j) (hij : W ≤ L.opens i ⊓ L.opens j),
      M.presheaf.map (homOfLE hj).op (b j) =
        X.presheaf.map (homOfLE hij).op (lineBundleTransSection L i j) •
          M.presheaf.map (homOfLE hi).op (b i) := fun i j _ _ _ hij ↦ by
    have h := congrArg (M.presheaf.map (homOfLE hij).op) (hcocycle i j)
    change M.presheaf.map (homOfLE hij).op (M.presheaf.map (homOfLE inf_le_right).op (b j)) =
      M.presheaf.map (homOfLE hij).op (lineBundleTransSection L i j • M.presheaf.map (homOfLE inf_le_left).op (b i)) at h
    rw [mod_presheaf_map_smul hij, mod_presheaf_map_comp_apply, mod_presheaf_map_comp_apply] at h
    exact h
  have he_inv_nat : ∀ (i : ι) {W W' : X.Opens} (hW : W ≤ L.opens i) (hWW' : W' ≤ W) (m : Γ(M, W)),
      (e i).inv.val.app (op (Over.mk (homOfLE (hWW'.trans hW))))
        (M.presheaf.map (homOfLE hWW').op m) =
        X.presheaf.map (homOfLE hWW').op ((e i).inv.val.app (op (Over.mk (homOfLE hW))) m) :=
    fun i _ _ hW hWW' m ↦ ((_root_.SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
      (e i).inv).naturality_apply (Over.homMk (homOfLE hWW') :
        Over.mk (homOfLE (hWW'.trans hW)) ⟶ Over.mk (homOfLE hW)).op m
  let φ_ab : M.val.presheaf ⟶ (lineBundleToPresheaf L).presheaf :=
    { app U := AddCommGrpCat.ofHom
        { toFun m :=
            ⟨fun i ↦ (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
              (M.presheaf.map (homOfLE inf_le_left).op (m : Γ(M, U.unop))),
            fun i j ↦ by
              let W := U.unop ⊓ (L.opens i ⊓ L.opens j)
              have hi : W ≤ L.opens i := inf_le_right.trans inf_le_left
              have hj : W ≤ L.opens j := inf_le_right.trans inf_le_right
              have hW_i : W ≤ U.unop ⊓ L.opens i := inf_le_inf_left U.unop inf_le_left
              have hW_j : W ≤ U.unop ⊓ L.opens j := inf_le_inf_left U.unop inf_le_right
              let m0 : Γ(M, U.unop) := m
              rw [← he_inv_nat i inf_le_right hW_i, ← he_inv_nat j inf_le_right hW_j]
              let m_i := M.presheaf.map (homOfLE hW_i).op (M.presheaf.map (homOfLE inf_le_left).op m0)
              let m_j := M.presheaf.map (homOfLE hW_j).op (M.presheaf.map (homOfLE inf_le_left).op m0)
              have hm_eq : m_i = m_j := by
                dsimp [m_i, m_j]; rw [mod_presheaf_map_comp_apply, mod_presheaf_map_comp_apply]
              let rj : Γ(X, W) := (e j).inv.val.app (op (Over.mk (homOfLE hj))) m_j
              have hm_rj : m_j = rj • M.presheaf.map (homOfLE hj).op (b j) := by
                rw [← he_hom j hj rj, he_hom_inv j hj]
              change (e i).inv.val.app (op (Over.mk (homOfLE hi))) m_i =
                X.presheaf.map (homOfLE inf_le_right).op (lineBundleTransSection L i j) * rj
              rw [hm_eq, hm_rj, hb_cocycle i j hi hj inf_le_right, smul_smul, mul_comm,
                ← he_hom i hi, he_inv_hom i hi]; rfl⟩
          map_zero' := Subtype.ext <| funext fun i ↦ by
            change (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
              (M.presheaf.map (homOfLE inf_le_left).op (0 : Γ(M, U.unop))) = 0
            rw [map_zero]; exact map_zero ((e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))).hom
          map_add' x y := Subtype.ext <| funext fun i ↦ by
            let x0 : Γ(M, U.unop) := x; let y0 : Γ(M, U.unop) := y
            change (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
              (M.presheaf.map (homOfLE inf_le_left).op (x0 + y0)) = _
            rw [map_add]; exact map_add ((e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))).hom _ _ }
      naturality {U V} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦
        Subtype.ext <| funext fun i ↦ by
          let m0 : Γ(M, U.unop) := m
          change (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
            (M.presheaf.map (homOfLE inf_le_left).op (M.presheaf.map f m0)) =
            X.presheaf.map (homOfLE (inf_le_inf_right (L.opens i) f.unop.le)).op
              ((e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
                (M.presheaf.map (homOfLE inf_le_left).op m0))
          rw [← he_inv_nat i inf_le_right (inf_le_inf_right (L.opens i) f.unop.le)]
          exact congrArg ((e i).inv.val.app (op (Over.mk (homOfLE _)))) (by
            rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
              ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl) }
  let φ : M ⟶ lineBundleToModule L :=
    ⟨PresheafOfModules.homMk φ_ab fun U r m ↦ Subtype.ext <| funext fun i ↦ by
      let r0 : Γ(X, U.unop) := r; let m0 : Γ(M, U.unop) := m
      let r' : (X.ringCatSheaf.over (L.opens i)).obj.obj (op (Over.mk (homOfLE inf_le_right))) :=
        X.presheaf.map (homOfLE inf_le_left).op r0
      have hsm := ((e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))).hom.map_smul r'
        (M.presheaf.map (homOfLE inf_le_left).op m0)
      change (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
        (M.presheaf.map (homOfLE inf_le_left).op (r0 • m0)) = _
      rw [mod_presheaf_map_smul inf_le_left r0 m0]; exact hsm⟩
  have hiso (U : X.Opensᵒᵖ) : IsIso (φ.val.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let MSh : TopCat.Sheaf AddCommGrpCat.{0} X := ⟨M.val.presheaf, M.isSheaf⟩
    have hcov : U.unop ≤ ⨆ i : ι, U.unop ⊓ L.opens i := by rw [← inf_iSup_eq, L.cover, inf_top_eq]
    constructor
    · intro m₁ m₂ hm
      refine MSh.eq_of_locally_eq' (fun i ↦ U.unop ⊓ L.opens i) U.unop
        (fun i ↦ homOfLE inf_le_left) hcov m₁ m₂ fun i ↦ ?_
      have hmi1 : (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
          (M.presheaf.map (homOfLE inf_le_left).op (m₁ : Γ(M, U.unop))) =
          (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
            (M.presheaf.map (homOfLE inf_le_left).op (m₂ : Γ(M, U.unop))) :=
        congrArg (fun x ↦ x.1 i) hm
      have hmi' := congrArg ((e i).hom.val.app (op (Over.mk (homOfLE inf_le_right)))) hmi1
      rw [he_hom_inv i inf_le_right, he_hom_inv i inf_le_right] at hmi'
      exact hmi'
    · intro s
      let s0 : lineBundleSectionsSubmodule L U.unop := s
      let mf : ∀ i : ι, Γ(M, U.unop ⊓ L.opens i) := fun i ↦
        (e i).hom.val.app (op (Over.mk (homOfLE inf_le_right))) (s0.1 i)
      have hcomp : TopCat.Presheaf.IsCompatible M.val.presheaf (fun i ↦ U.unop ⊓ L.opens i) mf := by
        intro i j
        let W := (U.unop ⊓ L.opens i) ⊓ (U.unop ⊓ L.opens j)
        have hW_i : W ≤ U.unop ⊓ L.opens i := inf_le_left
        have hW_j : W ≤ U.unop ⊓ L.opens j := inf_le_right
        have hW_Uij : W ≤ U.unop ⊓ (L.opens i ⊓ L.opens j) := le_inf
          (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
        have hi : W ≤ L.opens i := hW_i.trans inf_le_right
        have hj : W ≤ L.opens j := hW_j.trans inf_le_right
        have hij : W ≤ L.opens i ⊓ L.opens j := hW_Uij.trans inf_le_right
        change M.presheaf.map (homOfLE hW_i).op (mf i) = M.presheaf.map (homOfLE hW_j).op (mf j)
        simp only [mf]
        rw [he_hom i inf_le_right (s0.1 i), he_hom j inf_le_right (s0.1 j),
          mod_presheaf_map_smul hW_i, mod_presheaf_map_smul hW_j, mod_presheaf_map_comp_apply,
          mod_presheaf_map_comp_apply, hb_cocycle i j hi hj hij, smul_smul]
        have hs_eq := congrArg (X.presheaf.map (homOfLE hW_Uij).op) (s0.2 i j)
        simp only [map_mul, presheaf_map_comp_apply] at hs_eq
        have hs_eq' : X.presheaf.map (homOfLE hW_i).op (s0.1 i) =
            X.presheaf.map (homOfLE hW_j).op (s0.1 j) *
              X.presheaf.map (homOfLE hij).op (lineBundleTransSection L i j) := by
          rw [mul_comm]; exact hs_eq
        rw [hs_eq']
      obtain ⟨m, hm, -⟩ := MSh.existsUnique_gluing' (fun i ↦ U.unop ⊓ L.opens i) U.unop
        (fun i ↦ homOfLE inf_le_left) hcov mf hcomp
      refine ⟨m, Subtype.ext <| funext fun i ↦ ?_⟩
      change (e i).inv.val.app (op (Over.mk (homOfLE inf_le_right)))
        (MSh.obj.map (homOfLE inf_le_left).op m) = s0.1 i
      rw [hm i]; exact he_inv_hom i inf_le_right (s0.1 i)
  exact ⟨(_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
    (_root_.PresheafOfModules.isoMk (fun U ↦ @asIso _ _ _ _ (φ.val.app U) (hiso U))
      fun _ _ f ↦ φ.val.naturality f)⟩

end Lib.HilbertModularForms.Geometry.Engine
