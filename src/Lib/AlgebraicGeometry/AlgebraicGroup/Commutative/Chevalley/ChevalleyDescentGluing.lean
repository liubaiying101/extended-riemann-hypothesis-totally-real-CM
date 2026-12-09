module

public import TauCeti.AlgebraicGeometry.Descent.Open
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Mathlib.Tactic.Lemma

/-! # Gluing Building Blocks for Chevalley Descent (`ChevalleyDescentGluing`) -/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

universe u

section StableAffineCoverDescent

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} {D : DescentDatum p X}

private lemma range_comp_eq {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range (f ≫ g) = g '' Set.range f := by ext y; simp

private lemma range_baseChangeHom {A B : Over S} (m : A ⟶ B) :
    Set.range (DescentDatum.baseChangeHom p m).hom.left = pullback.fst B.hom p ⁻¹' Set.range m.left := by
  simpa using Scheme.image_preimage_eq_of_isPullback (DescentDatum.isPullback_baseChangeHom p m).flip Set.univ

@[reassoc]
private lemma baseChangeHom_fst {A B : Over S} (m : A ⟶ B) :
    (DescentDatum.baseChangeHom p m).hom.left ≫ pullback.fst B.hom p = pullback.fst A.hom p ≫ m.left :=
  (DescentDatum.isPullback_baseChangeHom p m).w

@[reassoc]
private lemma baseChangeHom_snd {A B : Over S} (m : A ⟶ B) :
    (DescentDatum.baseChangeHom p m).hom.left ≫ pullback.snd B.hom p = pullback.snd A.hom p :=
  Over.w (DescentDatum.baseChangeHom p m).hom

section Glue

variable {I : Type u} (U : I → X.left.Opens) (hU : ∀ i, D.IsStable (U i))
  (Y : I → Over S) (g : ∀ i, DescentDatum.Hom (DescentDatum.baseChange p (Y i)) (D.restrict (U i) (hU i)))

private def pieceHom (i : I) : DescentDatum.Hom (DescentDatum.baseChange p (Y i)) D :=
  (D.restrictHom (U i) (hU i)).comp (g i)

private lemma pieceHom_hom_left (i : I) : (pieceHom U hU Y g i).hom.left = (g i).hom.left ≫ (U i).ι := by
  simp only [pieceHom, DescentDatum.Hom.comp_hom, Over.comp_left, DescentDatum.restrictHom_hom_left]

private instance [∀ i, IsIso (g i).hom] (i : I) : IsOpenImmersion (pieceHom U hU Y g i).hom.left := by
  have : IsIso (g i).hom.left := (Over.forget S').map_isIso (g i).hom
  rw [pieceHom_hom_left]; infer_instance

private lemma range_pieceHom [∀ i, IsIso (g i).hom] (i : I) :
    Set.range (pieceHom U hU Y g i).hom.left = (U i : Set X.left) := by
  have : IsIso (g i).hom.left := (Over.forget S').map_isIso (g i).hom
  rw [pieceHom_hom_left, ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]

variable [Surjective p] [Flat p] [QuasiCompact p]

private def homOfRangeEq {A B : Over S} (a : DescentDatum.Hom (DescentDatum.baseChange p A) D)
    (b : DescentDatum.Hom (DescentDatum.baseChange p B) D) [IsOpenImmersion a.hom.left]
    [IsOpenImmersion b.hom.left] (hr : Set.range a.hom.left = Set.range b.hom.left) :
    { t : A ⟶ B // b.comp (DescentDatum.baseChangeHom p t) = a } :=
  let he : (IsOpenImmersion.isoOfRangeEq a.hom.left b.hom.left hr).hom ≫ b.hom.left = a.hom.left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  let eOver : (Over.pullback p).obj A ⟶ (Over.pullback p).obj B :=
    Over.homMk (IsOpenImmersion.isoOfRangeEq a.hom.left b.hom.left hr).hom
      (by rw [← Over.w b.hom, ← Category.assoc, he, Over.w a.hom])
  let φ : DescentDatum.Hom (DescentDatum.baseChange p A) (DescentDatum.baseChange p B) :=
    { hom := eOver
      map_act := by
        have he' : eOver.left ≫ b.hom.left = a.hom.left := he
        rw [← cancel_mono b.hom.left, Category.assoc, Category.assoc, he', ← a.map_act, ← b.map_act,
          ← Category.assoc]
        congr 1; refine pullback.hom_ext ?_ ?_ <;> simp [he'] }
  ⟨φ.descend, by
    rw [DescentDatum.baseChangeHom_descend]
    exact DescentDatum.Hom.ext (Over.OverMorphism.ext (by
      simp [φ, eOver, DescentDatum.Hom.comp_hom, Over.comp_left, he]))⟩

private lemma eq_of_comp_baseChangeHom {A B : Over S}
    (b : DescentDatum.Hom (DescentDatum.baseChange p B) D) [IsOpenImmersion b.hom.left]
    {u v : A ⟶ B} (h : b.comp (DescentDatum.baseChangeHom p u) = b.comp (DescentDatum.baseChangeHom p v)) :
    u = v := by
  apply (DescentDatum.baseChangeHomEquiv p A B).injective
  refine DescentDatum.Hom.ext (Over.OverMorphism.ext ?_); rw [← cancel_mono b.hom.left]
  simpa only [DescentDatum.Hom.comp_hom, Over.comp_left, DescentDatum.baseChangeHom_hom,
    DescentDatum.baseChangeHomEquiv_apply] using congrArg (fun f ↦ f.hom.left) h

private def overlap (i j : I) : (Y i).left.Opens :=
  (DescentDatum.existsUnique_preimage_eq_of_isStable ((hU j).preimage (pieceHom U hU Y g i))).choose

private lemma preimage_overlap (i j : I) :
    pullback.fst (Y i).hom p ⁻¹ᵁ overlap U hU Y g i j = (pieceHom U hU Y g i).hom.left ⁻¹ᵁ U j :=
  (DescentDatum.existsUnique_preimage_eq_of_isStable ((hU j).preimage (pieceHom U hU Y g i))).choose_spec.1

private lemma overlap_self [∀ i, IsIso (g i).hom] (i : I) : overlap U hU Y g i i = ⊤ := by
  refine ((DescentDatum.existsUnique_preimage_eq_of_isStable
    ((hU i).preimage (pieceHom U hU Y g i))).choose_spec.2 ⊤ ?_).symm
  dsimp only; rw [Scheme.Hom.preimage_top]; refine Opens.ext (Set.eq_univ_of_forall fun z ↦ ?_).symm
  exact (range_pieceHom U hU Y g i).le ⟨z, rfl⟩

private abbrev overlapObj (i j : I) : Over S := Over.mk ((overlap U hU Y g i j).ι ≫ (Y i).hom)
private def overlapIncl (i j : I) : overlapObj U hU Y g i j ⟶ Y i := Over.homMk (overlap U hU Y g i j).ι rfl
private instance (i j : I) : IsOpenImmersion (overlapIncl U hU Y g i j).left := by
  change IsOpenImmersion (overlap U hU Y g i j).ι; infer_instance

private def overlapHom (i j : I) :=
  (pieceHom U hU Y g i).comp (DescentDatum.baseChangeHom p (overlapIncl U hU Y g i j))

private instance [∀ i, IsIso (g i).hom] (i j : I) : IsOpenImmersion (overlapHom U hU Y g i j).hom.left := by
  have : IsOpenImmersion (DescentDatum.baseChangeHom p (overlapIncl U hU Y g i j)).hom.left :=
    MorphismProperty.of_isPullback (DescentDatum.isPullback_baseChangeHom p _).flip inferInstance
  rw [overlapHom, DescentDatum.Hom.comp_hom, Over.comp_left]; infer_instance

private lemma range_overlapHom [∀ i, IsIso (g i).hom] (i j : I) :
    Set.range (overlapHom U hU Y g i j).hom.left = (U i : Set X.left) ∩ (U j : Set X.left) := by
  have hbase : Set.range (DescentDatum.baseChangeHom p (overlapIncl U hU Y g i j)).hom.left =
      ((pieceHom U hU Y g i).hom.left ⁻¹' (U j : Set X.left)) := by
    rw [range_baseChangeHom, show (overlapIncl U hU Y g i j).left = (overlap U hU Y g i j).ι from rfl,
      Scheme.Opens.range_ι]; exact congrArg SetLike.coe (preimage_overlap U hU Y g i j)
  rw [overlapHom, DescentDatum.Hom.comp_hom, Over.comp_left, range_comp_eq, hbase,
    Set.image_preimage_eq_inter_range, range_pieceHom, Set.inter_comm]

private def transitionPair [∀ i, IsIso (g i).hom] (i j : I) :=
  homOfRangeEq (overlapHom U hU Y g i j) (overlapHom U hU Y g j i)
    (by rw [range_overlapHom, range_overlapHom, Set.inter_comm])

private abbrev tripleObj (i j k : I) : Over S :=
  Over.mk (pullback.fst (overlap U hU Y g i j).ι (overlap U hU Y g i k).ι ≫ (overlap U hU Y g i j).ι ≫ (Y i).hom)

private def tripleFst (i j k : I) : tripleObj U hU Y g i j k ⟶ overlapObj U hU Y g i j :=
  Over.homMk (pullback.fst _ _) rfl

private instance (i j k : I) : IsOpenImmersion (tripleFst U hU Y g i j k).left := by
  change IsOpenImmersion (pullback.fst (overlap U hU Y g i j).ι (overlap U hU Y g i k).ι); infer_instance

private def tripleHom (i j k : I) :=
  (overlapHom U hU Y g i j).comp (DescentDatum.baseChangeHom p (tripleFst U hU Y g i j k))

private instance [∀ i, IsIso (g i).hom] (i j k : I) : IsOpenImmersion (tripleHom U hU Y g i j k).hom.left := by
  have : IsOpenImmersion (DescentDatum.baseChangeHom p (tripleFst U hU Y g i j k)).hom.left :=
    MorphismProperty.of_isPullback (DescentDatum.isPullback_baseChangeHom p _).flip inferInstance
  rw [tripleHom, DescentDatum.Hom.comp_hom, Over.comp_left]; infer_instance

private lemma range_tripleHom [∀ i, IsIso (g i).hom] (i j k : I) :
    Set.range (tripleHom U hU Y g i j k).hom.left = (U i : Set X.left) ∩ (U j : Set X.left) ∩ (U k : Set X.left) := by
  let m : tripleObj U hU Y g i j k ⟶ Y i := tripleFst U hU Y g i j k ≫ overlapIncl U hU Y g i j
  have hm_range : Set.range m.left = (overlap U hU Y g i j : Set (Y i).left) ∩ (overlap U hU Y g i k : Set (Y i).left) := by
    have hpb := Scheme.image_preimage_eq_of_isPullback
      (IsPullback.of_hasPullback (overlap U hU Y g i j).ι (overlap U hU Y g i k).ι).flip Set.univ
    rw [Set.preimage_univ, Set.image_univ, Set.image_univ, Scheme.Opens.range_ι] at hpb
    change Set.range (pullback.fst _ _ ≫ (overlap U hU Y g i j).ι) = _
    rw [range_comp_eq, hpb, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm]
  have h1 : ∀ a, ⇑(pullback.fst (Y i).hom p) ⁻¹' (overlap U hU Y g i a : Set (Y i).left) =
      (pieceHom U hU Y g i).hom.left ⁻¹' (U a : Set X.left) := fun a ↦ congrArg SetLike.coe (preimage_overlap U hU Y g i a)
  have hbase : Set.range (DescentDatum.baseChangeHom p m).hom.left =
      ((pieceHom U hU Y g i).hom.left ⁻¹' ((U j : Set X.left) ∩ (U k : Set X.left))) := by
    rw [range_baseChangeHom, hm_range, Set.preimage_inter, h1 j, h1 k]; rfl
  rw [tripleHom, overlapHom, DescentDatum.Hom.comp_assoc, ← DescentDatum.baseChangeHom_comp,
    DescentDatum.Hom.comp_hom, Over.comp_left, range_comp_eq, hbase, Set.image_preimage_eq_inter_range, range_pieceHom]
  ext x; simp only [Set.mem_inter_iff]; tauto

private def triplePair [∀ i, IsIso (g i).hom] (i j k : I) :=
  homOfRangeEq (tripleHom U hU Y g i j k) (tripleHom U hU Y g j k i)
    (by rw [range_tripleHom, range_tripleHom]; ext x; simp only [Set.mem_inter_iff]; tauto)

variable [∀ i, IsIso (g i).hom]

private def glueData : Scheme.GlueData.{u} where
  J := I; U i := (Y i).left; V ij := (overlap U hU Y g ij.1 ij.2).toScheme
  f i j := (overlap U hU Y g i j).ι; f_id i := overlap_self U hU Y g i ▸ (Scheme.topIso _).isIso_hom
  f_open _ _ := inferInstance; t i j := (transitionPair U hU Y g i j).1.left
  t_id i := congrArg CommaMorphism.left <| show (transitionPair U hU Y g i i).1 = 𝟙 _ from
    eq_of_comp_baseChangeHom (overlapHom U hU Y g i i) <| by
      rw [(transitionPair U hU Y g i i).2, DescentDatum.baseChangeHom_id, DescentDatum.Hom.comp_id]
  t' i j k := (triplePair U hU Y g i j k).1.left
  t_fac i j k := congrArg CommaMorphism.left <|
    show (triplePair U hU Y g i j k).1 ≫ (Over.homMk (pullback.snd _ _)
        (by simp [pullback.condition_assoc]) : tripleObj U hU Y g j k i ⟶ overlapObj U hU Y g j i) =
        tripleFst U hU Y g i j k ≫ (transitionPair U hU Y g i j).1 from
      eq_of_comp_baseChangeHom (overlapHom U hU Y g j i) <| by
        have hsnd : (Over.homMk (pullback.snd _ _) (by simp [pullback.condition_assoc]) :
            tripleObj U hU Y g j k i ⟶ overlapObj U hU Y g j i) ≫ overlapIncl U hU Y g j i =
            tripleFst U hU Y g j k i ≫ overlapIncl U hU Y g j k := Over.OverMorphism.ext pullback.condition.symm
        have hL : (overlapHom U hU Y g j i).comp (DescentDatum.baseChangeHom p (Over.homMk (pullback.snd _ _)
            (by simp [pullback.condition_assoc]) : tripleObj U hU Y g j k i ⟶ overlapObj U hU Y g j i)) =
            tripleHom U hU Y g j k i := by
          rw [overlapHom, DescentDatum.Hom.comp_assoc, ← DescentDatum.baseChangeHom_comp, hsnd,
            DescentDatum.baseChangeHom_comp, ← DescentDatum.Hom.comp_assoc, ← overlapHom, ← tripleHom]
        rw [DescentDatum.baseChangeHom_comp, ← DescentDatum.Hom.comp_assoc, hL,
          (triplePair U hU Y g i j k).2, DescentDatum.baseChangeHom_comp,
          ← DescentDatum.Hom.comp_assoc, (transitionPair U hU Y g i j).2, ← tripleHom]
  cocycle i j k := congrArg CommaMorphism.left <|
    show (triplePair U hU Y g i j k).1 ≫ (triplePair U hU Y g j k i).1 ≫ (triplePair U hU Y g k i j).1 = 𝟙 _ from
      eq_of_comp_baseChangeHom (tripleHom U hU Y g i j k) <| by
        rw [DescentDatum.baseChangeHom_comp, DescentDatum.baseChangeHom_comp, ← DescentDatum.Hom.comp_assoc,
          ← DescentDatum.Hom.comp_assoc, (triplePair U hU Y g k i j).2, (triplePair U hU Y g j k i).2,
          (triplePair U hU Y g i j k).2, DescentDatum.baseChangeHom_id, DescentDatum.Hom.comp_id]

private def glued : Over S :=
  Over.mk (Multicoequalizer.desc (glueData U hU Y g).diagram _
    (fun i ↦ (Y i).hom) (fun ⟨i, j⟩ ↦ (Over.w (transitionPair U hU Y g i j).1).symm))

private def ιGlued (i : I) : Y i ⟶ glued U hU Y g :=
  Over.homMk ((glueData U hU Y g).ι i) (Multicoequalizer.π_desc (glueData U hU Y g).diagram _ _ _ i)

private instance (i : I) : IsOpenImmersion (ιGlued U hU Y g i).left :=
  @Scheme.GlueData.ι_isOpenImmersion (glueData U hU Y g) i

private abbrev ιGluedBaseChange (i : I) := DescentDatum.baseChangeHom p (ιGlued U hU Y g i)

private instance (i : I) : IsOpenImmersion (ιGluedBaseChange U hU Y g i).hom.left :=
  MorphismProperty.of_isPullback
    (DescentDatum.isPullback_baseChangeHom p (ιGlued U hU Y g i)).flip inferInstance

private def cover : ((Over.pullback p).obj (glued U hU Y g)).left.OpenCover :=
  (glueData U hU Y g).openCover.pullback₁ (pullback.fst (glued U hU Y g).hom p)

private def coverComparison (i : I) :
    pullback (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g i).left ⟶ pullback (Y i).hom p :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd _ p) <| by
    rw [← Over.w (ιGlued U hU Y g i), ← Category.assoc, ← pullback.condition, Category.assoc,
      pullback.condition, ← Category.assoc]

private def toXPiece (i : I) : (cover U hU Y g).X i ⟶ X.left := coverComparison U hU Y g i ≫ (pieceHom U hU Y g i).hom.left

private lemma compat_toXPiece_aux (i j : I) :
    pullback.fst (pullback.fst (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g i).left)
        (pullback.fst (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g j).left) ≫
        (coverComparison U hU Y g i ≫ (pieceHom U hU Y g i).hom.left) =
      pullback.snd (pullback.fst (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g i).left)
        (pullback.fst (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g j).left) ≫
        (coverComparison U hU Y g j ≫ (pieceHom U hU Y g j).hom.left) := by
  let fi := pullback.fst (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g i).left
  let fj := pullback.fst (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g j).left
  have h1' : ∀ k : I, pullback.snd (pullback.fst (glued U hU Y g).hom p) (ιGlued U hU Y g k).left ≫
      (glueData U hU Y g).ι k = pullback.fst (pullback.fst (glued U hU Y g).hom p)
        (ιGlued U hU Y g k).left ≫ pullback.fst (glued U hU Y g).hom p := fun _ ↦ pullback.condition.symm
  let c : PullbackCone ((glueData U hU Y g).ι i) ((glueData U hU Y g).ι j) := PullbackCone.mk
    (pullback.fst fi fj ≫ pullback.snd _ _) (pullback.snd fi fj ≫ pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (pullback.fst fi fj ≫ ·) (h1' i)).trans
      ((pullback.condition_assoc _).trans ((congrArg (pullback.snd fi fj ≫ ·)
        (h1' j).symm).trans (Category.assoc _ _ _).symm))))
  let u : pullback fi fj ⟶ (overlap U hU Y g i j).toScheme := ((glueData U hU Y g).vPullbackConeIsLimit i j).lift c
  have hu₁ : u ≫ (overlap U hU Y g i j).ι = pullback.fst fi fj ≫ pullback.snd _ _ :=
    ((glueData U hU Y g).vPullbackConeIsLimit i j).fac c WalkingCospan.left
  have hu₂ : u ≫ (transitionPair U hU Y g i j).1.left ≫ (overlap U hU Y g j i).ι =
      pullback.snd fi fj ≫ pullback.snd _ _ := ((glueData U hU Y g).vPullbackConeIsLimit i j).fac c WalkingCospan.right
  let q : pullback fi fj ⟶ pullback (overlapObj U hU Y g i j).hom p :=
    pullback.lift u (pullback.fst fi fj ≫ (fi ≫ pullback.snd (glued U hU Y g).hom p)) <| by
      change u ≫ (overlap U hU Y g i j).ι ≫ (Y i).hom = _
      rw [← Category.assoc, hu₁, Category.assoc, ← Over.w (ιGlued U hU Y g i),
        ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc, pullback.condition]
      simp only [Category.assoc]; rfl
  have hqL : q ≫ (DescentDatum.baseChangeHom p (overlapIncl U hU Y g i j)).hom.left =
      pullback.fst fi fj ≫ coverComparison U hU Y g i := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, baseChangeHom_fst, ← Category.assoc]
      change (q ≫ pullback.fst _ _) ≫ (overlap U hU Y g i j).ι = _; dsimp only [q]
      rw [pullback.lift_fst, hu₁, Category.assoc, coverComparison, pullback.lift_fst]
    · rw [Category.assoc, baseChangeHom_snd]; dsimp only [q]
      rw [pullback.lift_snd, Category.assoc, coverComparison, pullback.lift_snd]
  have hqR : (q ≫ (DescentDatum.baseChangeHom p (transitionPair U hU Y g i j).1).hom.left) ≫
      (DescentDatum.baseChangeHom p (overlapIncl U hU Y g j i)).hom.left =
      pullback.snd fi fj ≫ coverComparison U hU Y g j := by
    rw [Category.assoc]; refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, baseChangeHom_fst, baseChangeHom_fst_assoc, ← Category.assoc]
      change ((q ≫ pullback.fst _ _) ≫ (transitionPair U hU Y g i j).1.left) ≫ (overlap U hU Y g j i).ι = _
      dsimp only [q]; rw [pullback.lift_fst, Category.assoc, hu₂, Category.assoc, coverComparison, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, baseChangeHom_snd, baseChangeHom_snd]; dsimp only [q]
      rw [pullback.lift_snd, Category.assoc, coverComparison, pullback.lift_snd, pullback.condition_assoc]
  have hcomp := congrArg (fun f ↦ f.hom.left) (transitionPair U hU Y g i j).2
  simp only [overlapHom, DescentDatum.Hom.comp_hom, Over.comp_left] at hcomp
  rw [← Category.assoc, ← hqL, Category.assoc, ← hcomp, ← Category.assoc, ← Category.assoc, hqR, Category.assoc]

private def toX : (Over.pullback p).obj (glued U hU Y g) ⟶ X :=
  Over.homMk ((cover U hU Y g).glueMorphisms (toXPiece U hU Y g) (fun i j ↦ compat_toXPiece_aux U hU Y g i j)) <| by
    refine (cover U hU Y g).hom_ext _ _ fun i ↦ ?_; let i' : I := i
    have hf := (cover U hU Y g).ι_glueMorphisms (toXPiece U hU Y g) (fun a b ↦ compat_toXPiece_aux U hU Y g a b) i
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) hf).trans ?_)
    change (coverComparison U hU Y g i' ≫ (pieceHom U hU Y g i').hom.left) ≫ X.hom = _
    rw [Category.assoc, Over.w (pieceHom U hU Y g i').hom]
    change coverComparison U hU Y g i' ≫ pullback.snd (Y i').hom p =
      (cover U hU Y g).f i ≫ pullback.snd (glued U hU Y g).hom p
    rw [coverComparison, pullback.lift_snd]; rfl

@[reassoc]
private lemma ιGluedBaseChange_toX (i : I) :
    (ιGluedBaseChange U hU Y g i).hom.left ≫ (toX U hU Y g).left = (pieceHom U hU Y g i).hom.left := by
  have hcomp : pullback.lift (ιGluedBaseChange U hU Y g i).hom.left (pullback.fst _ _)
      (DescentDatum.isPullback_baseChangeHom p (ιGlued U hU Y g i)).w ≫ coverComparison U hU Y g i = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_ <;> simp [coverComparison]
  have hf := (cover U hU Y g).ι_glueMorphisms (toXPiece U hU Y g)
    (fun a b ↦ compat_toXPiece_aux U hU Y g a b) i
  rw [← pullback.lift_fst (ιGluedBaseChange U hU Y g i).hom.left (pullback.fst _ _)
    (DescentDatum.isPullback_baseChangeHom p (ιGlued U hU Y g i)).w, Category.assoc]
  exact ((congrArg (_ ≫ ·) hf).trans (Category.assoc _ _ _).symm).trans
    (by change (pullback.lift _ _ _ ≫ coverComparison U hU Y g i) ≫ _ = _; rw [hcomp, Category.id_comp])

private def toXHom : DescentDatum.Hom (DescentDatum.baseChange p (glued U hU Y g)) D where
  hom := toX U hU Y g
  map_act := by
    refine Scheme.hom_ext_of_forall _ _ fun z ↦ ?_
    let w := pullback.snd p (((Over.pullback p).obj (glued U hU Y g)).hom ≫ p) z
    obtain ⟨(i : I), y₀, hy₀⟩ := (glueData U hU Y g).ι_jointly_surjective (pullback.fst (glued U hU Y g).hom p w)
    let actionMap : pullback p (((Over.pullback p).obj (Y i)).hom ≫ p) ⟶
        pullback p (((Over.pullback p).obj (glued U hU Y g)).hom ≫ p) :=
      pullback.map p _ p _ (𝟙 S') (ιGluedBaseChange U hU Y g i).hom.left (𝟙 S) (by simp) (by simp)
    have hi : z ∈ Set.range actionMap := by
      rw [Scheme.Pullback.range_map]; exact ⟨⟨_, rfl⟩, by rw [Set.mem_preimage, range_baseChangeHom]; exact ⟨y₀, hy₀⟩⟩
    refine ⟨actionMap.opensRange, Scheme.Hom.mem_opensRange.mpr hi, ?_⟩
    rw [← cancel_epi actionMap.isoOpensRange.hom]; simp only [Scheme.Hom.isoOpensRange_hom_ι_assoc]
    have h : actionMap ≫ pullback.map p _ p (X.hom ≫ p) (𝟙 S') (toX U hU Y g).left (𝟙 S) (by simp) (by simp) =
        pullback.map p _ p (X.hom ≫ p) (𝟙 S') (pieceHom U hU Y g i).hom.left (𝟙 S) (by simp) (by simp) :=
      pullback.hom_ext (by simp [actionMap]) (by
        simp only [actionMap, Category.assoc, pullback.map, pullback.lift_snd]
        rw [pullback.lift_snd_assoc, Category.assoc, ιGluedBaseChange_toX U hU Y g i])
    have hact : actionMap ≫ (DescentDatum.baseChange p (glued U hU Y g)).act =
        (DescentDatum.baseChange p (Y i)).act ≫ (ιGluedBaseChange U hU Y g i).hom.left := (ιGluedBaseChange U hU Y g i).map_act
    rw [reassoc_of% h, (pieceHom U hU Y g i).map_act, ← Category.assoc, hact, Category.assoc, ιGluedBaseChange_toX U hU Y g i]

private lemma preimage_toX (i : I) :
    (toX U hU Y g).left ⁻¹ᵁ U i = (ιGluedBaseChange U hU Y g i).hom.left.opensRange := by
  ext z; simp only [Scheme.Hom.mem_preimage, SetLike.mem_coe, Scheme.Hom.mem_opensRange, ← Set.mem_range]
  constructor
  · intro hz
    obtain ⟨(j : I), yj, hyj⟩ := (glueData U hU Y g).ι_jointly_surjective (pullback.fst (glued U hU Y g).hom p z)
    obtain ⟨zj, hzj⟩ := (range_baseChangeHom (ιGlued U hU Y g j)).ge ⟨yj, hyj⟩
    have hzj_mem : zj ∈ (pieceHom U hU Y g j).hom.left ⁻¹ᵁ U i := by
      rw [Scheme.Hom.mem_preimage, ← ιGluedBaseChange_toX U hU Y g j, Scheme.Hom.comp_apply, hzj]; exact hz
    rw [← preimage_overlap U hU Y g j i, Scheme.Hom.mem_preimage, ← SetLike.mem_coe, ← Scheme.Opens.range_ι] at hzj_mem
    obtain ⟨v, hv⟩ := hzj_mem; rw [range_baseChangeHom]
    refine ⟨((glueData U hU Y g).t j i ≫ (overlap U hU Y g i j).ι) v, ?_⟩
    have hgc : ((glueData U hU Y g).t j i ≫ (overlap U hU Y g i j).ι) ≫ (ιGlued U hU Y g i).left =
        (overlap U hU Y g j i).ι ≫ (ιGlued U hU Y g j).left := (Category.assoc _ _ _).trans ((glueData U hU Y g).glue_condition j i)
    have hgc_v := (Scheme.Hom.comp_apply _ _ v).symm.trans ((congrArg (fun f ↦ f v) hgc).trans (Scheme.Hom.comp_apply _ _ v))
    exact hgc_v.trans (by rw [hv, ← Scheme.Hom.comp_apply,
      ← (DescentDatum.isPullback_baseChangeHom p (ιGlued U hU Y g j)).w, Scheme.Hom.comp_apply, hzj])
  · rintro ⟨w, rfl⟩
    rw [← Scheme.Hom.comp_apply, ιGluedBaseChange_toX U hU Y g i, ← SetLike.mem_coe, ← range_pieceHom U hU Y g i]; exact ⟨w, rfl⟩

private lemma isIso_toX (hcov_top : ⨆ i : I, U i = ⊤) : IsIso (toX U hU Y g).left := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hcov_top fun i ↦ ?_
  have hrange : Set.range (pieceHom U hU Y g i).hom.left = Set.range (U i).ι := by rw [range_pieceHom, Scheme.Opens.range_ι]
  let ei := IsOpenImmersion.isoOfRangeEq (pieceHom U hU Y g i).hom.left (U i).ι hrange
  have hpb : IsPullback ei.hom (ιGluedBaseChange U hU Y g i).hom.left (U i).ι (toX U hU Y g).left :=
    IsOpenImmersion.isPullback _ _ _ _ (by rw [ιGluedBaseChange_toX, IsOpenImmersion.isoOfRangeEq_hom_fac])
      (by rw [Scheme.Opens.opensRange_ι, preimage_toX])
  let k := hpb.isoIsPullback _ _ (isPullback_morphismRestrict (toX U hU Y g).left (U i))
  have h : (toX U hU Y g).left ∣_ U i = k.inv ≫ ei.hom := by rw [Iso.eq_inv_comp, IsPullback.isoIsPullback_hom_fst]
  rw [MorphismProperty.isomorphisms.iff, h]; infer_instance

end Glue

/-- **Effectivity of fpqc descent from a cover by `D`-stable affine opens.** -/
theorem exists_baseChange_hom_isIso_of_forall_isStable_isAffine
    {S S' : Scheme.{u}} {p : S' ⟶ S} [IsAffine S] [IsAffine S'] [Surjective p] [Flat p]
    [QuasiCompact p] {X : Over S'} (D : TauCeti.DescentDatum p X)
    (hcov : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ D.IsStable U ∧ IsAffine U.toScheme) :
    ∃ (Y : Over S) (g : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p Y) D), IsIso g.hom := by
  let I := { U : X.left.Opens // D.IsStable U ∧ IsAffine U.toScheme }
  have hlocal : ∀ i : I, ∃ (Y : Over S)
      (g : DescentDatum.Hom (DescentDatum.baseChange p Y) (D.restrict i.1 i.2.1)), IsIso g.hom := fun i ↦ by
    have : IsAffine (Over.mk (i.1.ι ≫ X.hom)).left := i.2.2
    obtain ⟨Y, -, g, hg⟩ := DescentDatum.exists_isAffine_baseChange_hom_isIso (D.restrict i.1 i.2.1); exact ⟨Y, g, hg⟩
  choose Y g hg using hlocal
  have hcov_top : ⨆ i : I, i.1 = ⊤ := top_le_iff.mp fun x _ ↦ by
    obtain ⟨U, hxU, hst, haff⟩ := hcov x; exact Opens.mem_iSup.mpr ⟨⟨U, hst, haff⟩, hxU⟩
  have : IsIso ((Over.forget S').map (toXHom Subtype.val (fun i ↦ i.2.1) Y g).hom) :=
    isIso_toX Subtype.val (fun i ↦ i.2.1) Y g hcov_top
  exact ⟨glued Subtype.val (fun i ↦ i.2.1) Y g, toXHom Subtype.val (fun i ↦ i.2.1) Y g,
    isIso_of_reflects_iso _ (Over.forget S')⟩

end StableAffineCoverDescent

/-- **Affine neighborhoods of finite sets in projective schemes.** -/
theorem exists_isAffineOpen_subset_of_finite_of_isProjectiveOver
    {K : Type} [Field K] [IsAlgClosed K] (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of K))]
    [X.IsProjectiveOver K] (S : Set X) (hS : S.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ S ⊆ (U : Set X) :=
  let ⟨U, hU, hSU, _⟩ := Scheme.exists_isAffineOpen_superset_of_isProjectiveOver K (W := ⊤) hS (fun _ _ ↦ Opens.mem_top _)
  ⟨U, hU, hSU⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
