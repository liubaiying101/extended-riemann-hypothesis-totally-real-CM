module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDerivation
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Base-Change Compatibility of `A ×_R A`

Establishes:
1. `isPullback_prodBaseChange`: `(A' ×_{R'} A') ≅ (A ×_R A) ×_R R'`.
2. `prodBaseChangeMap_comp_mul` and `prodZeroSectionLeft_baseChange`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- The canonical projection `(A' ×_{T₀} A') ⟶ (A ×_{S₀} A)` for `A' = A.baseChange f`. -/
def prodBaseChangeMap {S₀ T₀ : Scheme.{0}} (A : AbelianScheme S₀) (f : T₀ ⟶ S₀) :
    (A.baseChange f |>.prod (A.baseChange f)).toScheme ⟶ (A.prod A).toScheme :=
  let A' := A.baseChange f
  let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  let p₁' : (A'.prod A').toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom A'.toOver.hom
  let p₂' : (A'.prod A').toScheme ⟶ A'.toScheme := pullback.snd A'.toOver.hom A'.toOver.hom
  pullback.lift (p₁' ≫ gpb) (p₂' ≫ gpb) (by
    calc (p₁' ≫ gpb) ≫ A.toOver.hom
        = p₁' ≫ (gpb ≫ A.toOver.hom) := Category.assoc _ _ _
      _ = p₁' ≫ (A'.toOver.hom ≫ f) := congrArg (p₁' ≫ ·) pullback.condition
      _ = (p₁' ≫ A'.toOver.hom) ≫ f := (Category.assoc _ _ _).symm
      _ = (p₂' ≫ A'.toOver.hom) ≫ f := congrArg (· ≫ f) pullback.condition
      _ = p₂' ≫ (A'.toOver.hom ≫ f) := Category.assoc _ _ _
      _ = p₂' ≫ (gpb ≫ A.toOver.hom) := congrArg (p₂' ≫ ·) pullback.condition.symm
      _ = p₂' ≫ gpb ≫ A.toOver.hom := rfl)

lemma prodBaseChangeMap_comp_fst {S₀ T₀ : Scheme.{0}} (A : AbelianScheme S₀) (f : T₀ ⟶ S₀) :
    prodBaseChangeMap A f ≫ pullback.fst A.toOver.hom A.toOver.hom =
      pullback.fst (A.baseChange f).toOver.hom (A.baseChange f).toOver.hom ≫
        pullback.fst A.toOver.hom f :=
  pullback.lift_fst _ _ _

lemma prodBaseChangeMap_comp_snd {S₀ T₀ : Scheme.{0}} (A : AbelianScheme S₀) (f : T₀ ⟶ S₀) :
    prodBaseChangeMap A f ≫ pullback.snd A.toOver.hom A.toOver.hom =
      pullback.snd (A.baseChange f).toOver.hom (A.baseChange f).toOver.hom ≫
        pullback.fst A.toOver.hom f :=
  pullback.lift_snd _ _ _

lemma isPullback_prodBaseChange {S₀ T₀ : Scheme.{0}} (A : AbelianScheme S₀) (f : T₀ ⟶ S₀) :
    let A' := A.baseChange f
    IsPullback (prodBaseChangeMap A f) (A'.prod A').toOver.hom (A.prod A).toOver.hom f := by
  intro A'
  let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  let P := (A.prod A).toScheme
  let P' := (A'.prod A').toScheme
  let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
  let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
  let p₁' : P' ⟶ A'.toScheme := pullback.fst A'.toOver.hom A'.toOver.hom
  let p₂' : P' ⟶ A'.toScheme := pullback.snd A'.toOver.hom A'.toOver.hom
  refine IsPullback.of_isLimit (c := PullbackCone.mk (prodBaseChangeMap A f)
      (A'.prod A').toOver.hom ?_) ?_
  · change prodBaseChangeMap A f ≫ p₁ ≫ A.toOver.hom = (p₁' ≫ A'.toOver.hom) ≫ f
    rw [← Category.assoc, prodBaseChangeMap_comp_fst, Category.assoc]
    exact congrArg (p₁' ≫ ·) pullback.condition
  · refine PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift
        (pullback.lift (s.fst ≫ p₁) s.snd (by simpa [Category.assoc] using s.condition))
        (pullback.lift (s.fst ≫ p₂) s.snd (by
          simpa [Category.assoc, pullback.condition] using s.condition))
        (by
          change pullback.lift (s.fst ≫ p₁) s.snd _ ≫ A'.toOver.hom =
            pullback.lift (s.fst ≫ p₂) s.snd _ ≫ A'.toOver.hom
          exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
      (fun s ↦ by
        let l₁ := pullback.lift (s.fst ≫ p₁) s.snd (by simpa [Category.assoc] using s.condition)
        let l₂ := pullback.lift (s.fst ≫ p₂) s.snd (by
          simpa [Category.assoc, pullback.condition] using s.condition)
        let hw : l₁ ≫ A'.toOver.hom = l₂ ≫ A'.toOver.hom :=
          (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
        apply pullback.hom_ext
        · change (pullback.lift l₁ l₂ hw ≫ prodBaseChangeMap A f) ≫ p₁ = s.fst ≫ p₁
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (pullback.lift l₁ l₂ hw ≫ ·)
            (prodBaseChangeMap_comp_fst A f)).trans ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          exact (congrArg (· ≫ gpb) (pullback.lift_fst l₁ l₂ hw)).trans
            (pullback.lift_fst _ _ _)
        · change (pullback.lift l₁ l₂ hw ≫ prodBaseChangeMap A f) ≫ p₂ = s.fst ≫ p₂
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (pullback.lift l₁ l₂ hw ≫ ·)
            (prodBaseChangeMap_comp_snd A f)).trans ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          exact (congrArg (· ≫ gpb) (pullback.lift_snd l₁ l₂ hw)).trans
            (pullback.lift_fst _ _ _))
      (fun s ↦ by
        change pullback.lift _ _ _ ≫ p₁' ≫ A'.toOver.hom = s.snd
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ A'.toOver.hom) (pullback.lift_fst _ _ _)).trans
            (pullback.lift_snd _ _ _)))
      (fun s m hm₁ hm₂ ↦ by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · refine Eq.trans ?_ (congrArg (· ≫ gpb) (pullback.lift_fst _ _ _)).symm
            refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
            exact (Category.assoc _ _ _).trans
              ((congrArg (m ≫ ·) (prodBaseChangeMap_comp_fst A f)).symm.trans
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p₁) hm₁)))
          · refine Eq.trans ?_ (congrArg (· ≫ A'.toOver.hom) (pullback.lift_fst _ _ _)).symm
            refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
            exact (Category.assoc _ _ _).trans hm₂
        · apply pullback.hom_ext
          · refine Eq.trans ?_ (congrArg (· ≫ gpb) (pullback.lift_snd _ _ _)).symm
            refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
            exact (Category.assoc _ _ _).trans
              ((congrArg (m ≫ ·) (prodBaseChangeMap_comp_snd A f)).symm.trans
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p₂) hm₁)))
          · refine Eq.trans ?_ (congrArg (· ≫ A'.toOver.hom) (pullback.lift_snd _ _ _)).symm
            refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (m ≫ ·) (pullback.condition.symm :
              p₂' ≫ A'.toOver.hom = p₁' ≫ A'.toOver.hom)).trans ?_
            exact (Category.assoc _ _ _).symm.trans hm₂)

lemma prodBaseChangeMap_comp_mul {S₀ T₀ : Scheme.{0}} (A : AbelianScheme S₀) (f : T₀ ⟶ S₀) :
    prodBaseChangeMap A f ≫ μ[A.toOver].left =
      μ[(A.baseChange f).toOver].left ≫ pullback.fst A.toOver.hom f := by
  let A' := A.baseChange f
  let G : Grp (Over S₀) := Grp.mk A.toOver
  let T : Over T₀ := (A'.prod A').toOver
  let p : T ⟶ A'.toOver := fst A'.toOver A'.toOver
  let q : T ⟶ A'.toOver := snd A'.toOver A'.toOver
  have hmul := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst f G T p q
  have hpq : (p * q).left = μ[A'.toOver].left := by
    change (lift p q ≫ μ[A'.toOver]).left = μ[A'.toOver].left
    rw [lift_fst_snd, Category.id_comp]
  have h1 : prodBaseChangeMap A f =
      pullback.lift (p.left ≫ pullback.fst G.X.hom f) (q.left ≫ pullback.fst G.X.hom f)
        (by
          erw [Category.assoc, Category.assoc]
          exact (congrArg (p.left ≫ ·) pullback.condition).trans
            ((congrArg (· ≫ f) pullback.condition).trans
              (congrArg (q.left ≫ ·) pullback.condition.symm))) := by
    apply pullback.hom_ext
    · exact (prodBaseChangeMap_comp_fst A f).trans (pullback.lift_fst _ _ _).symm
    · exact (prodBaseChangeMap_comp_snd A f).trans (pullback.lift_snd _ _ _).symm
  calc prodBaseChangeMap A f ≫ μ[A.toOver].left
      = pullback.lift (p.left ≫ pullback.fst G.X.hom f) (q.left ≫ pullback.fst G.X.hom f) _ ≫
          μ[G.X].left := congrArg (· ≫ μ[A.toOver].left) h1
    _ = (p * q).left ≫ pullback.fst G.X.hom f := hmul.symm
    _ = μ[(A.baseChange f).toOver].left ≫ pullback.fst A.toOver.hom f := by
          erw [hpq]

lemma prodZeroSectionLeft_baseChange (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    let A' := A.baseChange f
    let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    prodZeroSectionLeft R' A' ≫ prodBaseChangeMap A f = gpb ≫ prodZeroSectionLeft R A := by
  intro f A' gpb
  apply pullback.hom_ext
  · change (prodZeroSectionLeft R' A' ≫ prodBaseChangeMap A f) ≫
        pullback.fst A.toOver.hom A.toOver.hom =
      (gpb ≫ prodZeroSectionLeft R A) ≫ pullback.fst A.toOver.hom A.toOver.hom
    rw [Category.assoc, prodBaseChangeMap_comp_fst]
    erw [← Category.assoc]
    change (lift (𝟙 A'.toOver) (toUnit A'.toOver ≫ η[A'.toOver]) ≫
        fst A'.toOver A'.toOver).left ≫ gpb =
      gpb ≫ (lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver]) ≫ fst A.toOver A.toOver).left
    simp
  · change (prodZeroSectionLeft R' A' ≫ prodBaseChangeMap A f) ≫
        pullback.snd A.toOver.hom A.toOver.hom =
      (gpb ≫ prodZeroSectionLeft R A) ≫ pullback.snd A.toOver.hom A.toOver.hom
    rw [Category.assoc, prodBaseChangeMap_comp_snd]
    erw [← Category.assoc]
    rw [prodZeroSectionLeft_comp_snd, Category.assoc, prodZeroSectionLeft_comp_snd]
    change (A'.toOver.hom ≫ A'.zeroSection) ≫ pullback.fst A.toOver.hom f =
      gpb ≫ A.toOver.hom ≫ A.zeroSection
    erw [Category.assoc, A.zeroSection_baseChange f, pullback.lift_fst, ← Category.assoc,
      ← Category.assoc, pullback.condition]
    rfl

lemma prodCotangentMulProj_baseChange (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    let A' := A.baseChange f
    let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    let H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
      IsPullback.of_hasPullback A.toOver.hom f
    let gP := prodBaseChangeMap A f
    (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_mul A f)).hom ≫
        prodCotangentMulProj R' A' =
      (Scheme.Modules.pullback gP).map (prodCotangentMulProj R A) ≫
        (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom := by
  intro f A' gpb _ _ H_A gP
  let P := (A.prod A).toScheme
  let P' := (A'.prod A').toScheme
  let _ : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  let _ : P'.Over (Spec (.of R')) := ⟨(A'.prod A').toOver.hom⟩
  let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
  let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
  let p₁' : P' ⟶ A'.toScheme := pullback.fst A'.toOver.hom A'.toOver.hom
  let p₂' : P' ⟶ A'.toScheme := pullback.snd A'.toOver.hom A'.toOver.hom
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : p₁'.IsOver (Spec (.of R')) := ⟨rfl⟩
  have : p₂'.IsOver (Spec (.of R')) := ⟨pullback.condition.symm⟩
  let m : P ⟶ A.toScheme := μ[A.toOver].left
  let m' : P' ⟶ A'.toScheme := μ[A'.toOver].left
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  have : m'.IsOver (Spec (.of R')) := ⟨Over.w μ[A'.toOver]⟩
  have H_P : IsPullback gP (P' ↘ Spec (.of R')) (P ↘ Spec (.of R)) f :=
    isPullback_prodBaseChange A f
  have _ := isIso_biprodDesc_cotangentMap_prod R A
  have _ := isIso_biprodDesc_cotangentMap_prod R' A'
  let b := asIso (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂))
  let b' := asIso (biprod.desc (cotangentMap R' p₁') (cotangentMap R' p₂'))
  have hm_sq : (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_mul A f)).hom ≫
      cotangentMap R' m' =
      (Scheme.Modules.pullback gP).map (cotangentMap R m) ≫
        (relativeDifferentialsBaseChangeIso H_P).hom :=
    cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_P H_A (prodBaseChangeMap_comp_mul A f)
  have hp₁_sq : (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_fst A f)).hom ≫
      cotangentMap R' p₁' =
      (Scheme.Modules.pullback gP).map (cotangentMap R p₁) ≫
        (relativeDifferentialsBaseChangeIso H_P).hom :=
    cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_P H_A (prodBaseChangeMap_comp_fst A f)
  have hp₂_sq : (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom ≫
      cotangentMap R' p₂' =
      (Scheme.Modules.pullback gP).map (cotangentMap R p₂) ≫
        (relativeDifferentialsBaseChangeIso H_P).hom :=
    cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_P H_A (prodBaseChangeMap_comp_snd A f)
  have hb_sq : (relativeDifferentialsBaseChangeIso H_P).hom ≫ b'.inv ≫ biprod.snd =
      (Scheme.Modules.pullback gP).map (b.inv ≫ biprod.snd) ≫
        (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom := by
    let F := Scheme.Modules.pullback gP
    apply (cancel_epi (F.map b.hom)).1
    have hinl : F.map biprod.inl ≫ F.map b.hom ≫
          (relativeDifferentialsBaseChangeIso H_P).hom ≫ b'.inv ≫ biprod.snd =
        F.map biprod.inl ≫ F.map b.hom ≫
          F.map (b.inv ≫ biprod.snd) ≫
            (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom := by
      have hL1 : F.map biprod.inl ≫ F.map b.hom = F.map (cotangentMap R p₁) := by
        rw [← Functor.map_comp]; exact congrArg F.map (biprod.inl_desc _ _)
      have hL2 : cotangentMap R' p₁' ≫ b'.inv ≫ biprod.snd = 0 := by
        have h : cotangentMap R' p₁' = biprod.inl ≫ b'.hom := (biprod.inl_desc _ _).symm
        rw [h, Category.assoc, b'.hom_inv_id_assoc, biprod.inl_snd]
      rw [← Category.assoc (F.map biprod.inl), hL1,
        ← Category.assoc _ (relativeDifferentialsBaseChangeIso H_P).hom _]
      dsimp only [F]
      rw [← hp₁_sq, Category.assoc, hL2, comp_zero]
      have hR1 : F.map biprod.inl ≫ F.map b.hom ≫ F.map (b.inv ≫ biprod.snd) = 0 := by
        rw [← Functor.map_comp, ← Functor.map_comp, b.hom_inv_id_assoc,
          biprod.inl_snd, Functor.map_zero]
      exact (congrArg (· ≫ (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom)
        hR1).trans (zero_comp) |>.symm
    have hinr : F.map biprod.inr ≫ F.map b.hom ≫
          (relativeDifferentialsBaseChangeIso H_P).hom ≫ b'.inv ≫ biprod.snd =
        F.map biprod.inr ≫ F.map b.hom ≫
          F.map (b.inv ≫ biprod.snd) ≫
            (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom := by
      have hL1 : F.map biprod.inr ≫ F.map b.hom = F.map (cotangentMap R p₂) := by
        rw [← Functor.map_comp]; exact congrArg F.map (biprod.inr_desc _ _)
      have hL2 : cotangentMap R' p₂' ≫ b'.inv ≫ biprod.snd = 𝟙 _ := by
        have h : cotangentMap R' p₂' = biprod.inr ≫ b'.hom := (biprod.inr_desc _ _).symm
        rw [h, Category.assoc, b'.hom_inv_id_assoc, biprod.inr_snd]
      rw [← Category.assoc (F.map biprod.inr), hL1,
        ← Category.assoc _ (relativeDifferentialsBaseChangeIso H_P).hom _]
      dsimp only [F]
      rw [← hp₂_sq, Category.assoc, hL2, Category.comp_id]
      have hR1 : F.map biprod.inr ≫ F.map b.hom ≫ F.map (b.inv ≫ biprod.snd) = 𝟙 _ := by
        rw [← Functor.map_comp, ← Functor.map_comp, b.hom_inv_id_assoc,
          biprod.inr_snd, CategoryTheory.Functor.map_id]
      have hR2 : (F.map biprod.inr ≫ F.map b.hom) ≫ F.map (b.inv ≫ biprod.snd) ≫
            (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom =
          (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom := by
        rw [Category.assoc (F.map biprod.inr), ← Category.assoc _ _
          (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom,
          ← Category.assoc (F.map biprod.inr), hR1, Category.id_comp]
      exact hR2.symm
    let Y₁ := (Scheme.Modules.pullback p₁).obj (A.toScheme.relativeDifferentials R)
    let Y₂ := (Scheme.Modules.pullback p₂).obj (A.toScheme.relativeDifferentials R)
    let L := F.map b.hom ≫ (relativeDifferentialsBaseChangeIso H_P).hom ≫ b'.inv ≫ biprod.snd
    let Rmap := F.map b.hom ≫ F.map (b.inv ≫ biprod.snd) ≫
      (cotangentSourceBaseChangeIso H_A (prodBaseChangeMap_comp_snd A f)).hom
    have hsplit (f0 : F.obj (Y₁ ⊞ Y₂) ⟶
          ((Scheme.Modules.pullback p₂').obj (A'.toScheme.relativeDifferentials R'))) :
        f0 = F.map (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁) ≫
              (F.map (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) ≫ f0) +
          F.map (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂) ≫
              (F.map (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂) ≫ f0) := by
      calc f0 = 𝟙 _ ≫ f0 := (Category.id_comp f0).symm
        _ = F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f0 := by
            rw [biprod.total, CategoryTheory.Functor.map_id]
        _ = (F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr) ≫ f0 := by
            rw [Functor.map_add, Functor.map_comp, Functor.map_comp]
        _ = F.map (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁) ≫
              (F.map (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) ≫ f0) +
            F.map (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂) ≫
              (F.map (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂) ≫ f0) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    have hLR : F.map (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁) ≫
          (F.map (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) ≫ L) +
        F.map (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂) ≫
          (F.map (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂) ≫ L) =
        F.map (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁) ≫
          (F.map (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) ≫ Rmap) +
        F.map (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂) ≫
          (F.map (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂) ≫ Rmap) := by
      rw [hinl, hinr]
    exact (hsplit L).trans (hLR.trans (hsplit Rmap).symm)
  dsimp [prodCotangentMulProj]
  rw [← Category.assoc, hm_sq, Category.assoc]
  erw [hb_sq]
  have hb_eq : b.inv = inv (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)) := rfl
  rw [Functor.map_comp, ← Functor.map_comp, ← hb_eq, ← Category.assoc, ← Functor.map_comp]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
