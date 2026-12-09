module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientGlueData
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientAux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocal
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocalAux
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Gluing the Global Quotient Scheme (`GroupQuotientGlue`)
Glues local `H`-torsor quotients over `K`-point translates covering `G` into a global quotient `π : G ⟶ Q`. -/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma prop_of_eq_comp_iso (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P] {X' X Y : Scheme.{0}}
    (e : X' ≅ X) {f : X ⟶ Y} {g : X' ⟶ Y} (h : e.hom ≫ f = g) (hf : P f) : P g :=
  h ▸ (MorphismProperty.cancel_left_of_respectsIso P e.hom f).mpr hf

private lemma lift_ι {K : Type} [Field K] {Y X : Over (Spec (.of K))} (U : Y.left.Opens) (f : X ⟶ Y)
    (hf : ∀ x, f.left x ∈ U) : (liftToOpen U f hf).left ≫ U.ι = f.left := congrArg CommaMorphism.left (liftToOpen_comp_openι ..)

section
variable {K : Type} [Field K] [IsAlgClosed K]
  {G H : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
  [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
  [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
  {i : H ⟶ G} [IsMonHom i] [IsClosedImmersion i.left] (ctx : QuotientGlueCtx G H i)
include ctx

private def W_ijk (a b c : GluePoint G) : G.left.Opens := glueW_a ctx a ⊓ glueW_a ctx b ⊓ glueW_a ctx c

private def lift_ijk_i (a b c : GluePoint G) : Over.mk ((W_ijk ctx a b c).ι ≫ G.hom) ⟶ Over.mk ((glueW_a ctx a).ι ≫ G.hom) :=
  liftToOpen (glueW_a ctx a) (openι (W_ijk ctx a b c)) fun x ↦ x.2.1.1
private def lift_ijk_j (a b c : GluePoint G) : Over.mk ((W_ijk ctx a b c).ι ≫ G.hom) ⟶ Over.mk ((glueW_a ctx b).ι ≫ G.hom) :=
  liftToOpen (glueW_a ctx b) (openι (W_ijk ctx a b c)) fun x ↦ x.2.1.2
private def lift_ijk_ab (a b c : GluePoint G) : Over.mk ((W_ijk ctx a b c).ι ≫ G.hom) ⟶ Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) :=
  liftToOpen (glueW_ab ctx a b) (openι (W_ijk ctx a b c)) fun x ↦ x.2.1
private def rot_ijk (a b c : GluePoint G) : Over.mk ((W_ijk ctx a b c).ι ≫ G.hom) ⟶ Over.mk ((W_ijk ctx b c a).ι ≫ G.hom) :=
  liftToOpen (W_ijk ctx b c a) (openι (W_ijk ctx a b c)) fun x ↦ ⟨⟨x.2.1.2, x.2.2⟩, x.2.1.1⟩

private lemma lift_ijk_i_ι (a b c : GluePoint G) : (lift_ijk_i ctx a b c).left ≫ (glueW_a ctx a).ι = (W_ijk ctx a b c).ι := lift_ι (glueW_a ctx a) (openι (W_ijk ctx a b c)) _
private lemma lift_ijk_j_ι (a b c : GluePoint G) : (lift_ijk_j ctx a b c).left ≫ (glueW_a ctx b).ι = (W_ijk ctx a b c).ι := lift_ι (glueW_a ctx b) (openι (W_ijk ctx a b c)) _
private lemma lift_ijk_ab_ι (a b c : GluePoint G) : (lift_ijk_ab ctx a b c).left ≫ (glueW_ab ctx a b).ι = (W_ijk ctx a b c).ι := lift_ι (glueW_ab ctx a b) (openι (W_ijk ctx a b c)) _
private lemma rot_ijk_ι (a b c : GluePoint G) : (rot_ijk ctx a b c).left ≫ (W_ijk ctx b c a).ι = (W_ijk ctx a b c).ι := lift_ι (W_ijk ctx b c a) (openι (W_ijk ctx a b c)) _

private lemma hlift_ijk_i_app (a b c : GluePoint G) (x : (W_ijk ctx a b c).toScheme) :
    (glueW_a ctx a).ι ((lift_ijk_i ctx a b c).left x) = x.1 := by rw [← Scheme.Hom.comp_apply, lift_ijk_i_ι]; rfl

private def π_ijk (a b c : GluePoint G) : (W_ijk ctx a b c).toScheme ⟶ (glueV_ab ctx a b ⊓ glueV_ab ctx a c).toScheme :=
  (liftToOpen (glueV_ab ctx a b ⊓ glueV_ab ctx a c) (lift_ijk_i ctx a b c ≫ glueπ_a ctx a) fun x ↦
    ⟨⟨_, by change (glueW_a ctx a).ι ((lift_ijk_i ctx a b c).left x) ∈ glueW_ab ctx a b
            rw [hlift_ijk_i_app]; exact ⟨x.2.1.1, x.2.1.2⟩, rfl⟩,
     ⟨_, by change (glueW_a ctx a).ι ((lift_ijk_i ctx a b c).left x) ∈ glueW_ab ctx a c
            rw [hlift_ijk_i_app]; exact ⟨x.2.1.1, x.2.2⟩, rfl⟩⟩).left

private lemma π_ijk_ι (a b c : GluePoint G) : π_ijk ctx a b c ≫ (glueV_ab ctx a b ⊓ glueV_ab ctx a c).ι = (lift_ijk_i ctx a b c).left ≫ (glueπ_a ctx a).left := lift_ι (glueV_ab ctx a b ⊓ glueV_ab ctx a c) _ _

private lemma hπ_ijk_surj_and_epi (a b c : GluePoint G) :
    Surjective (π_ijk ctx a b c) ∧ Epi (π_ijk ctx a b c) := by
  have hsurj : Surjective (π_ijk ctx a b c) := ⟨fun y ↦ by
    obtain ⟨w₁, hw₁, hy₁⟩ := y.2.1
    have hw_c : (glueW_a ctx a).ι w₁ ∈ glueW_a ctx c :=
      ((Set.ext_iff.mp (congrArg SetLike.coe (glue_hpre_V ctx a c)) w₁).mp
        (show (glueπ_a ctx a).left w₁ ∈ glueV_ab ctx a c from hy₁.symm ▸ y.2.2)).2
    let w' : (W_ijk ctx a b c).toScheme := ⟨(glueW_a ctx a).ι w₁, ⟨hw₁, hw_c⟩⟩
    refine ⟨w', Subtype.ext ?_⟩
    have hw_eq : (lift_ijk_i ctx a b c).left w' = w₁ :=
      (glueW_a ctx a).ι.isOpenEmbedding.injective (by rw [hlift_ijk_i_app])
    change (glueV_ab ctx a b ⊓ glueV_ab ctx a c).ι (π_ijk ctx a b c w') = y.1
    rw [← Scheme.Hom.comp_apply, π_ijk_ι, Scheme.Hom.comp_apply, hw_eq, hy₁]⟩
  have hiso : IsOpenImmersion (lift_ijk_i ctx a b c).left :=
    have : IsOpenImmersion ((lift_ijk_i ctx a b c).left ≫ (glueW_a ctx a).ι) := by rw [lift_ijk_i_ι]; infer_instance
    IsOpenImmersion.of_comp _ (glueW_a ctx a).ι
  have hpre : (glueπ_a ctx a).left ⁻¹ᵁ (glueV_ab ctx a b ⊓ glueV_ab ctx a c) = glueU_ab ctx a b ⊓ glueU_ab ctx a c := by
    rw [← glue_hpre_V ctx a b, ← glue_hpre_V ctx a c]; rfl
  have hpb : IsPullback (lift_ijk_i ctx a b c).left (π_ijk ctx a b c) (glueπ_a ctx a).left
      (glueV_ab ctx a b ⊓ glueV_ab ctx a c).ι :=
    (IsOpenImmersion.isPullback (π_ijk ctx a b c) (lift_ijk_i ctx a b c).left
      (glueV_ab ctx a b ⊓ glueV_ab ctx a c).ι (glueπ_a ctx a).left (π_ijk_ι ctx a b c).symm (by
        ext w; simp only [Scheme.Opens.opensRange_ι]; rw [hpre]
        refine ⟨fun ⟨hwj, hwk⟩ ↦ ?_, ?_⟩
        · let w₀ : (glueW_a ctx a).toScheme := w
          let x : (W_ijk ctx a b c).toScheme := ⟨(glueW_a ctx a).ι w₀, ⟨⟨w₀.2, hwj.2⟩, hwk.2⟩⟩
          exact ⟨x, (glueW_a ctx a).ι.isOpenEmbedding.injective ((hlift_ijk_i_app ctx a b c x).trans rfl)⟩
        · rintro ⟨x, rfl⟩
          have hx := hlift_ijk_i_app ctx a b c x
          exact ⟨⟨by rw [hx]; exact x.2.1.1, by rw [hx]; exact x.2.1.2⟩,
                 ⟨by rw [hx]; exact x.2.1.1, by rw [hx]; exact x.2.2⟩⟩)).flip
  have : Flat (π_ijk ctx a b c) := MorphismProperty.of_isPullback hpb (glue_hπ_a_props ctx a).1
  exact ⟨hsurj, Flat.epi_of_flat_of_surjective _⟩

private lemma hinclL_ι (a b : GluePoint G) : (glueInclL ctx a b).left ≫ (glueW_a ctx a).ι = (glueW_ab ctx a b).ι := congrArg CommaMorphism.left (glue_hinclL ctx a b)
private lemma hπ_ab_ι (a b : GluePoint G) : (glueπ_ab ctx a b).left ≫ (glueV_ab ctx a b).ι = (glueInclL ctx a b).left ≫ (glueπ_a ctx a).left := congrArg CommaMorphism.left (glueπ_ab_openι ctx a b)
private def V_ijk_iso (a b c : GluePoint G) : pullback (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≅ (glueV_ab ctx a b ⊓ glueV_ab ctx a c).toScheme :=
  (isPullback_opens_inf (glueV_ab ctx a b) (glueV_ab ctx a c)).isoPullback.symm

private def q (a b c : GluePoint G) : (W_ijk ctx a b c).toScheme ⟶ pullback (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι :=
  π_ijk ctx a b c ≫ (V_ijk_iso ctx a b c).inv

private lemma hq1 (a b c : GluePoint G) :
    q ctx a b c ≫ pullback.fst (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι =
      (lift_ijk_ab ctx a b c).left ≫ (glueπ_ab ctx a b).left := by
  rw [← cancel_mono (glueV_ab ctx a b).ι, Category.assoc, Category.assoc]
  have h1 : (V_ijk_iso ctx a b c).inv ≫ pullback.fst (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≫ (glueV_ab ctx a b).ι =
      (glueV_ab ctx a b ⊓ glueV_ab ctx a c).ι := by
    dsimp only [V_ijk_iso, Iso.symm]; rw [← Category.assoc, IsPullback.isoPullback_hom_fst]; simp
  have hL : (lift_ijk_ab ctx a b c).left ≫ (glueInclL ctx a b).left = (lift_ijk_i ctx a b c).left := by
    rw [← cancel_mono (glueW_a ctx a).ι, Category.assoc, hinclL_ι, lift_ijk_ab_ι, lift_ijk_i_ι]
  rw [q, Category.assoc, h1, π_ijk_ι, hπ_ab_ι, ← Category.assoc, hL]

private lemma hq2 (a b c : GluePoint G) :
    q ctx a b c ≫ pullback.snd (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≫ (glueV_ab ctx a c).ι =
      (lift_ijk_i ctx a b c ≫ glueπ_a ctx a).left := by
  have h2 : (V_ijk_iso ctx a b c).inv ≫ pullback.snd (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≫ (glueV_ab ctx a c).ι =
      (glueV_ab ctx a b ⊓ glueV_ab ctx a c).ι := by
    dsimp only [V_ijk_iso, Iso.symm]; rw [← Category.assoc, IsPullback.isoPullback_hom_snd]; simp
  rw [q, Category.assoc, h2, π_ijk_ι]; rfl

private lemma hqt (a b c : GluePoint G) :
    q ctx a b c ≫ pullback.fst (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≫ glueT ctx a b ≫ (glueV_ab ctx b a).ι =
      (lift_ijk_j ctx a b c ≫ glueπ_a ctx b).left := by
  have he_ι : (glueE_ab ctx a b).hom.left ≫ (glueW_ab ctx b a).ι = (glueW_ab ctx a b).ι :=
    congrArg CommaMorphism.left (glueE_ab_hom_openι ctx a b)
  have heL : (lift_ijk_ab ctx a b c).left ≫ (glueE_ab ctx a b).hom.left ≫ (glueInclL ctx b a).left =
      (lift_ijk_j ctx a b c).left := by
    rw [← cancel_mono (glueW_a ctx b).ι, Category.assoc, Category.assoc, hinclL_ι, he_ι, lift_ijk_ab_ι, lift_ijk_j_ι]
  have heL' : (lift_ijk_ab ctx a b c).left ≫ (glueE_ab ctx a b).hom.left ≫ (glueInclL ctx b a).left ≫ (glueπ_a ctx b).left =
      (lift_ijk_j ctx a b c ≫ glueπ_a ctx b).left := by simpa only [Category.assoc, Over.comp_left] using congrArg (· ≫ (glueπ_a ctx b).left) heL
  rw [← Category.assoc _ (pullback.fst _ _), hq1, Category.assoc, reassoc_of% glue_ht_fac ctx a b, hπ_ab_ι, heL']

private def t' (a b c : GluePoint G) :
    pullback (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ⟶ pullback (glueV_ab ctx b c).ι (glueV_ab ctx b a).ι :=
  pullback.lift
    (IsOpenImmersion.lift (glueV_ab ctx b c).ι
      (pullback.fst (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≫ glueT ctx a b ≫ (glueV_ab ctx b a).ι)
      (by rw [Set.range_subset_iff]; intro z
          obtain ⟨w, hw⟩ := (hπ_ijk_surj_and_epi ctx a b c).1.surj ((V_ijk_iso ctx a b c).hom z)
          have hz : z = q ctx a b c w := by
            calc z = (V_ijk_iso ctx a b c).inv ((V_ijk_iso ctx a b c).hom z) := by
                  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
              _ = q ctx a b c w := by rw [← hw]; rfl
          rw [hz]; change (q ctx a b c ≫ pullback.fst _ _ ≫ glueT ctx a b ≫ (glueV_ab ctx b a).ι) w ∈
            Set.range (glueV_ab ctx b c).ι
          rw [hqt, Over.comp_left, Scheme.Hom.comp_apply]
          let u := (lift_ijk_j ctx a b c).left w
          have hu : u ∈ glueU_ab ctx b c := by
            change (glueW_a ctx b).ι u ∈ glueW_ab ctx b c
            rw [← Scheme.Hom.comp_apply, lift_ijk_j_ι]; exact ⟨w.2.1.2, w.2.2⟩
          exact ⟨⟨(glueπ_a ctx b).left u, ⟨u, hu, rfl⟩⟩, rfl⟩))
    (pullback.fst (glueV_ab ctx a b).ι (glueV_ab ctx a c).ι ≫ glueT ctx a b)
    ((IsOpenImmersion.lift_fac _ _ _).trans (Category.assoc _ _ _).symm)

private lemma hstep (a b c : GluePoint G) :
    q ctx a b c ≫ t' ctx a b c = (rot_ijk ctx a b c).left ≫ q ctx b c a := by
  have h1 : (rot_ijk ctx a b c).left ≫ (lift_ijk_ab ctx b c a).left ≫ (glueInclL ctx b c).left =
      (lift_ijk_j ctx a b c).left := by
    rw [← cancel_mono (glueW_a ctx b).ι, Category.assoc, Category.assoc, hinclL_ι,
      lift_ijk_ab_ι, rot_ijk_ι, lift_ijk_j_ι]
  have h2 : (rot_ijk ctx a b c).left ≫ (lift_ijk_i ctx b c a).left = (lift_ijk_j ctx a b c).left := by
    rw [← cancel_mono (glueW_a ctx b).ι, Category.assoc, lift_ijk_i_ι, rot_ijk_ι, lift_ijk_j_ι]
  apply pullback.hom_ext <;> dsimp only [t']
  · rw [← cancel_mono (glueV_ab ctx b c).ι, Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
      IsOpenImmersion.lift_fac, hqt, Category.assoc (rot_ijk ctx a b c).left, ← Category.assoc (q ctx b c a), hq1,
      Category.assoc, hπ_ab_ι]; simpa only [Category.assoc, Over.comp_left] using (congrArg (· ≫ (glueπ_a ctx b).left) h1).symm
  · rw [← cancel_mono (glueV_ab ctx b a).ι, Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd_assoc,
      Category.assoc (pullback.fst _ _), hqt, Category.assoc (rot_ijk ctx a b c).left, hq2,
      Over.comp_left, Over.comp_left, ← Category.assoc, h2]

private def glueData : Scheme.GlueData where
  J := GluePoint G
  U _ := ctx.Q₀.left
  V p := (glueV_ab ctx p.1 p.2).toScheme
  f a b := (glueV_ab ctx a b).ι
  f_id a := by rw [glue_ht_Vaa ctx a]; have : Epi (⊤ : ctx.Q₀.left.Opens).ι.base := (TopCat.epi_iff_surjective _).mpr fun x ↦ ⟨⟨x, trivial⟩, rfl⟩; exact IsOpenImmersion.isIso _
  t a b := glueT ctx a b
  t_id a := glue_ht_id ctx a
  t' a b c := t' ctx a b c
  t_fac a b c := pullback.lift_snd _ _ _
  cocycle a b c := by
    have : Epi (π_ijk ctx a b c) := (hπ_ijk_surj_and_epi ctx a b c).2; have : Epi (q ctx a b c) := epi_comp _ _
    rw [← cancel_epi (q ctx a b c), Category.comp_id, ← Category.assoc, hstep, Category.assoc,
      ← Category.assoc (q ctx b c a), hstep, Category.assoc, hstep, ← Category.assoc, ← Category.assoc, Category.assoc (rot_ijk ctx a b c).left]
    rw [show (rot_ijk ctx a b c).left ≫ (rot_ijk ctx b c a).left ≫ (rot_ijk ctx c a b).left = 𝟙 _ by
      rw [← cancel_mono (W_ijk ctx a b c).ι, Category.assoc, Category.assoc, rot_ijk_ι, rot_ijk_ι, rot_ijk_ι, Category.id_comp]]
    exact Category.id_comp _
  f_open _ _ := inferInstance

private def glueι (a : GluePoint G) : ctx.Q₀.left ⟶ (glueData ctx).glued := (glueData ctx).ι a
private lemma glue_cond (a b : GluePoint G) : (glueV_ab ctx a b).ι ≫ glueι ctx a = glueT ctx a b ≫ (glueV_ab ctx b a).ι ≫ glueι ctx b := ((glueData ctx).glue_condition a b).symm

private def Q_hom : (glueData ctx).glued ⟶ Spec (.of K) :=
  Multicoequalizer.desc (glueData ctx).toGlueData.diagram _ (fun _ ↦ ctx.Q₀.hom) fun ⟨a, b⟩ ↦ by
    let a' : GluePoint G := a; let b' : GluePoint G := b
    change (glueV_ab ctx a' b').ι ≫ ctx.Q₀.hom = (glueT ctx a' b' ≫ (glueV_ab ctx b' a').ι) ≫ ctx.Q₀.hom
    have := (glue_hπ_ab_props ctx a' b').1; have := (glue_hπ_ab_props ctx a' b').2.1
    have : Epi (glueπ_ab ctx a' b').left := Flat.epi_of_flat_of_surjective _
    have hπQ (x y : GluePoint G) : (glueπ_ab ctx x y).left ≫ (glueV_ab ctx x y).ι ≫ ctx.Q₀.hom = (Over.mk ((glueW_ab ctx x y).ι ≫ G.hom)).hom := by
      rw [← Category.assoc, hπ_ab_ι, Category.assoc, Over.w (glueπ_a ctx x), Over.w (glueInclL ctx x y)]
    rw [← cancel_epi (glueπ_ab ctx a' b').left, hπQ a' b', Category.assoc (glueT ctx a' b'),
      reassoc_of% glue_ht_fac ctx a' b', hπQ b' a', Over.w (glueE_ab ctx a' b').hom]
private lemma hQ_ι (a : GluePoint G) : glueι ctx a ≫ Q_hom ctx = ctx.Q₀.hom := Multicoequalizer.π_desc (glueData ctx).toGlueData.diagram _ _ _ a

private def π_glue_piece (a : (glueCoverG ctx).I₀) : (glueCoverG ctx).X a ⟶ (glueData ctx).glued :=
  let a' : GluePoint G := a; (glueπ_a ctx a').left ≫ glueι ctx a'

private lemma π_glue_hglue (a b : (glueCoverG ctx).I₀) :
    pullback.fst ((glueCoverG ctx).f a) ((glueCoverG ctx).f b) ≫ π_glue_piece ctx a =
    pullback.snd ((glueCoverG ctx).f a) ((glueCoverG ctx).f b) ≫ π_glue_piece ctx b := by
  let a' : GluePoint G := a; let b' : GluePoint G := b
  let iso := (isPullback_opens_inf (glueW_a ctx a') (glueW_a ctx b')).isoPullback
  have hinclR : (glueInclR ctx a' b').left ≫ (glueW_a ctx b').ι = (glueW_ab ctx a' b').ι := congrArg CommaMorphism.left (glue_hinclR ctx a' b')
  have hL : G.left.homOfLE (inf_le_left : glueW_a ctx a' ⊓ glueW_a ctx b' ≤ glueW_a ctx a') = (glueInclL ctx a' b').left :=
    (cancel_mono (glueW_a ctx a').ι).1 ((by simp : G.left.homOfLE (inf_le_left : glueW_a ctx a' ⊓ glueW_a ctx b' ≤ glueW_a ctx a') ≫ (glueW_a ctx a').ι = (glueW_a ctx a' ⊓ glueW_a ctx b').ι).trans (hinclL_ι ctx a' b').symm)
  have hR : G.left.homOfLE (inf_le_right : glueW_a ctx a' ⊓ glueW_a ctx b' ≤ glueW_a ctx b') = (glueInclR ctx a' b').left :=
    (cancel_mono (glueW_a ctx b').ι).1 ((by simp : G.left.homOfLE (inf_le_right : glueW_a ctx a' ⊓ glueW_a ctx b' ≤ glueW_a ctx b') ≫ (glueW_a ctx b').ι = (glueW_a ctx a' ⊓ glueW_a ctx b').ι).trans hinclR.symm)
  have h_eq : (glueInclL ctx a' b').left ≫ (glueπ_a ctx a').left ≫ glueι ctx a' =
      (glueInclR ctx a' b').left ≫ (glueπ_a ctx b').left ≫ glueι ctx b' := by
    have heL : (glueE_ab ctx a' b').hom ≫ glueInclL ctx b' a' = glueInclR ctx a' b' := by
      rw [← cancel_mono (openι (glueW_a ctx b')), Category.assoc, glue_hinclL, glue_hinclR]; exact glueE_ab_hom_openι ctx a' b'
    rw [← Category.assoc, ← hπ_ab_ι ctx a' b', Category.assoc, glue_cond ctx a' b', ← Category.assoc _ (glueT ctx a' b'),
      glue_ht_fac ctx a' b', Category.assoc, ← Category.assoc (glueπ_ab ctx b' a').left, hπ_ab_ι]
    rw [Category.assoc (glueInclL ctx b' a').left, ← Category.assoc _ (glueInclL ctx b' a').left,
      show (glueE_ab ctx a' b').hom.left ≫ (glueInclL ctx b' a').left = (glueInclR ctx a' b').left from congrArg CommaMorphism.left heL]
  refine (cancel_epi iso.hom).1 <|
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (glueπ_a ctx a').left ≫ glueι ctx a') ((isPullback_opens_inf (glueW_a ctx a') (glueW_a ctx b')).isoPullback_hom_fst.trans hL))).trans <|
      h_eq.trans ((congrArg (· ≫ (glueπ_a ctx b').left ≫ glueι ctx b') ((isPullback_opens_inf (glueW_a ctx a') (glueW_a ctx b')).isoPullback_hom_snd.trans hR)).symm.trans (Category.assoc _ _ _))

private def π_glue : G ⟶ Over.mk (Q_hom ctx) :=
  Over.homMk ((glueCoverG ctx).glueMorphisms (π_glue_piece ctx) (π_glue_hglue ctx))
    ((glueCoverG ctx).hom_ext _ _ fun a ↦ by
      rw [← Category.assoc, (glueCoverG ctx).ι_glueMorphisms]; dsimp only [π_glue_piece]
      let a' : GluePoint G := a
      change ((glueπ_a ctx a').left ≫ glueι ctx a') ≫ Q_hom ctx = (glueW_a ctx a').ι ≫ G.hom
      rw [Category.assoc, hQ_ι, Over.w (glueπ_a ctx a')]; rfl)

private lemma coverG_ι_π (a : GluePoint G) : (openι (glueW_a ctx a)).left ≫ (π_glue ctx).left = (glueπ_a ctx a).left ≫ glueι ctx a :=
  (glueCoverG ctx).ι_glueMorphisms (π_glue_piece ctx) (π_glue_hglue ctx) (a : (glueCoverG ctx).I₀)

private lemma hpb_a (a : GluePoint G) :
    IsPullback (openι (glueW_a ctx a)).left (glueπ_a ctx a).left (π_glue ctx).left (glueι ctx a) := by
  have : IsOpenImmersion (openι (glueW_a ctx a)).left := inferInstanceAs (IsOpenImmersion (glueW_a ctx a).ι)
  have : IsOpenImmersion (glueι ctx a) := (glueData ctx).ι_isOpenImmersion a
  refine (IsOpenImmersion.isPullback (glueπ_a ctx a).left (openι (glueW_a ctx a)).left (glueι ctx a) (π_glue ctx).left
    (coverG_ι_π ctx a) ?_).flip
  ext x; constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, w, rfl⟩ := (glueCoverG ctx).exists_eq x; let b' : GluePoint G := b
    have hw_eq : (π_glue ctx).left (((glueCoverG ctx).f b) w) = glueι ctx b' ((glueπ_a ctx b').left w) := by
      change ((openι (glueW_a ctx b')).left ≫ (π_glue ctx).left) w = ((glueπ_a ctx b').left ≫ glueι ctx b') w; rw [coverG_ι_π ctx b']
    obtain ⟨z, hz1, _⟩ := ((glueData ctx).ι_eq_iff b' a _ _).mp (hw_eq.symm.trans hy.symm)
    have hw_mem : (glueπ_a ctx b').left w ∈ glueV_ab ctx b' a := by
      change (glueData ctx).f b' a z = (glueπ_a ctx b').left w at hz1; rw [← hz1]; exact z.2
    have hwU : w ∈ glueU_ab ctx b' a := (Set.ext_iff.mp (congrArg SetLike.coe (glue_hpre_V ctx b' a)) w).mp hw_mem
    exact ⟨⟨(glueW_a ctx b').ι w, hwU.2⟩, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(glueπ_a ctx a).left w, by change ((glueπ_a ctx a).left ≫ glueι ctx a) w = ((openι (glueW_a ctx a)).left ≫ (π_glue ctx).left) w; rw [coverG_ι_π ctx a]⟩

private lemma hinv_global : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π_glue ctx = snd H G ≫ π_glue ctx := Over.OverMorphism.ext <| by
  refine Scheme.Cover.hom_ext ((glueCoverG ctx).pullback₁ (snd H G).left) _ _ fun a ↦ ?_
  let a' : GluePoint G := a
  let iso := (isPullback_id_tensor H (openι (glueW_a ctx a'))).isoPullback
  change pullback.fst (snd H G).left (openι (glueW_a ctx a')).left ≫ _ =
    pullback.fst (snd H G).left (openι (glueW_a ctx a')).left ≫ _
  rw [← cancel_epi iso.hom, ← Category.assoc, ← Category.assoc, IsPullback.isoPullback_hom_fst,
    ← Over.comp_left, ← Over.comp_left]; refine congrArg Over.Hom.left ?_
  have h1 : (𝟙 H ⊗ₘ openι (glueW_a ctx a')) ≫ (i ⊗ₘ 𝟙 G) ≫ μ[G] = glueSmul_a ctx a' ≫ openι (glueW_a ctx a') := by
    rw [glue_hsmul_a_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h2 : openι (glueW_a ctx a') ≫ π_glue ctx = glueπ_a ctx a' ≫ Over.homMk (glueι ctx a') (hQ_ι ctx a') :=
    Over.OverMorphism.ext (coverG_ι_π ctx a')
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, glue_hinv_a ctx a', Category.assoc, ← h2, ← Category.assoc, tensorHom_snd_assoc, Category.assoc]

private lemma hiso_piece (a : GluePoint G) :
    IsIso (pullback.snd (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left (hinv_global ctx)))
      (pullback.fst (pullback.fst (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left) (glueι ctx a))) := by
  let φ := pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left (hinv_global ctx))
  let f_Q := pullback.fst (pullback.fst (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left) (glueι ctx a)
  have hιa : (openι (glueW_a ctx a)).left ≫ (π_glue ctx).left = (glueπ_a ctx a).left ≫ glueι ctx a := coverG_ι_π ctx a
  have hc : f_Q ≫ pullback.fst (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left =
      pullback.snd _ (glueι ctx a) ≫ glueι ctx a := pullback.condition
  let eQ : pullback (glueπ_a ctx a).left (glueπ_a ctx a).left ≅
      pullback (pullback.fst (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left) (glueι ctx a) :=
    { hom := pullback.lift (pullback.lift (pullback.fst _ _ ≫ (openι (glueW_a ctx a)).left)
          (pullback.snd _ _ ≫ (openι (glueW_a ctx a)).left)
          (by rw [Category.assoc, Category.assoc, hιa, reassoc_of% pullback.condition]))
        (pullback.fst _ _ ≫ (glueπ_a ctx a).left)
        (((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans <| (congrArg (pullback.fst _ _ ≫ ·) hιa).trans (Category.assoc _ _ _).symm)
      inv := pullback.lift
        ((hpb_a ctx a).lift (f_Q ≫ pullback.fst _ _) (pullback.snd _ _) ((Category.assoc _ _ _).trans hc))
        ((hpb_a ctx a).lift (f_Q ≫ pullback.snd _ _) (pullback.snd _ _)
          ((Category.assoc _ _ _).trans <| (congrArg (f_Q ≫ ·) pullback.condition.symm).trans hc))
        (((hpb_a ctx a).lift_snd _ _ _).trans ((hpb_a ctx a).lift_snd _ _ _).symm)
      hom_inv_id := pullback.hom_ext
        ((hpb_a ctx a).hom_ext (by simp only [f_Q, Category.assoc, pullback.lift_fst_assoc, IsPullback.lift_fst, pullback.lift_fst, Category.id_comp])
          (by simp only [Category.assoc, pullback.lift_fst_assoc, IsPullback.lift_snd, pullback.lift_snd, Category.id_comp]))
        ((hpb_a ctx a).hom_ext (by simp only [f_Q, Category.assoc, IsPullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp])
          (by simp only [Category.assoc, IsPullback.lift_snd, pullback.lift_snd, Category.id_comp, pullback.condition]))
      inv_hom_id := pullback.hom_ext
        (pullback.hom_ext (by simp only [f_Q, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, IsPullback.lift_fst, Category.id_comp])
          (by simp only [f_Q, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc, IsPullback.lift_fst, Category.id_comp]))
        (by simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, IsPullback.lift_snd, Category.id_comp]) }
  have heQ_fst : eQ.hom ≫ f_Q = pullback.lift (pullback.fst _ _ ≫ (openι (glueW_a ctx a)).left)
      (pullback.snd _ _ ≫ (openι (glueW_a ctx a)).left) (by rw [Category.assoc, Category.assoc, hιa, reassoc_of% pullback.condition]) := pullback.lift_fst _ _ _
  have heQ_snd : eQ.hom ≫ pullback.snd _ _ = pullback.fst _ _ ≫ (glueπ_a ctx a).left := pullback.lift_snd _ _ _
  let φ_a := pullback.lift (glueSmul_a ctx a).left (snd H (Over.mk ((glueW_a ctx a).ι ≫ G.hom))).left (congrArg CommaMorphism.left (glue_hinv_a ctx a))
  have hc_sq : (𝟙 H ⊗ₘ openι (glueW_a ctx a)).left ≫ φ = (φ_a ≫ eQ.hom) ≫ f_Q := pullback.hom_ext
    (by rw [Category.assoc, show φ ≫ pullback.fst _ _ = ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left from pullback.lift_fst _ _ _,
          Category.assoc, Category.assoc, reassoc_of% heQ_fst, pullback.lift_fst, ← Category.assoc,
          show φ_a ≫ pullback.fst _ _ = (glueSmul_a ctx a).left from pullback.lift_fst _ _ _,
          ← Over.comp_left, ← Over.comp_left, glue_hsmul_a_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id])
    (by rw [Category.assoc, show φ ≫ pullback.snd _ _ = (snd H G).left from pullback.lift_snd _ _ _,
          Category.assoc, Category.assoc, reassoc_of% heQ_fst, pullback.lift_snd, ← Category.assoc,
          show φ_a ≫ pullback.snd _ _ = (snd H _).left from pullback.lift_snd _ _ _,
          ← Over.comp_left, ← Over.comp_left, tensorHom_snd])
  have hpb_sq : IsPullback (𝟙 H ⊗ₘ openι (glueW_a ctx a)).left (φ_a ≫ eQ.hom) φ f_Q :=
    IsPullback.of_isLimit' ⟨hc_sq⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦
        let liftW := (hpb_a ctx a).lift (c.fst ≫ (snd H G).left) (c.snd ≫ pullback.snd _ (glueι ctx a)) (by
          have h1 := congrArg (· ≫ pullback.snd (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left) c.condition
          have lhs_eq : (c.fst ≫ (snd H G).left) ≫ (π_glue ctx).left = (c.fst ≫ φ) ≫ pullback.snd (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left :=
            (Category.assoc _ _ _).trans <| (congrArg (c.fst ≫ ·) ((congrArg (· ≫ (π_glue ctx).left) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm
          have rhs_eq : (c.snd ≫ f_Q) ≫ pullback.snd (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left =
              (c.snd ≫ pullback.snd _ (glueι ctx a)) ≫ glueι ctx a :=
            (Category.assoc _ _ _).trans <| (congrArg (c.snd ≫ ·) ((congrArg (f_Q ≫ ·) pullback.condition.symm).trans ((Category.assoc _ _ _).symm.trans hc))).trans (Category.assoc _ _ _).symm
          exact lhs_eq.trans (h1.trans rhs_eq))
        (isPullback_id_tensor H (openι (glueW_a ctx a))).lift c.fst liftW ((hpb_a ctx a).lift_fst _ _ _).symm)
      (fun _ ↦ IsPullback.lift_fst _ _ _ _)
      (fun c ↦ pullback.hom_ext
        (by rw [Category.assoc, ← hc_sq, ← Category.assoc, IsPullback.lift_fst, c.condition])
        (by have hmid : (φ_a ≫ eQ.hom) ≫ pullback.snd _ (glueι ctx a) = (snd H _).left ≫ (glueπ_a ctx a).left := by
              rw [Category.assoc, heQ_snd, ← Category.assoc, pullback.lift_fst]; exact congrArg CommaMorphism.left (glue_hinv_a ctx a)
            exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hmid).trans <|
              (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ (glueπ_a ctx a).left) (IsPullback.lift_snd _ _ _ _)).trans ((hpb_a ctx a).lift_snd _ _ _)))
      (fun c m hm1 hm2 ↦ (isPullback_id_tensor H (openι (glueW_a ctx a))).hom_ext
        (hm1.trans (IsPullback.lift_fst _ _ _ _).symm)
        ((hpb_a ctx a).hom_ext
          (by rw [IsPullback.lift_snd, (hpb_a ctx a).lift_fst, ← hm1]
              exact (congrArg (m ≫ ·) (congrArg CommaMorphism.left (tensorHom_snd (𝟙 H) (openι (glueW_a ctx a))).symm)).trans (Category.assoc _ _ _).symm)
          (by rw [IsPullback.lift_snd, (hpb_a ctx a).lift_snd]
              exact (congrArg (m ≫ ·) (congrArg CommaMorphism.left (glue_hinv_a ctx a)).symm).trans <|
                (congrArg (m ≫ ·) ((congrArg (· ≫ (glueπ_a ctx a).left) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _))).trans <|
                (congrArg (m ≫ ·) ((congrArg (φ_a ≫ ·) heQ_snd.symm).trans (Category.assoc _ _ _).symm)).trans <|
                (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm2)))))
  let e_pb := (IsPullback.of_hasPullback φ f_Q).isoIsPullback _ _ hpb_sq
  have hI1 : IsIso e_pb.hom := ⟨⟨e_pb.inv, e_pb.hom_inv_id, e_pb.inv_hom_id⟩⟩
  have hI2 : IsIso φ_a := glue_hφ_a ctx a; have hI3 : IsIso eQ.hom := ⟨⟨eQ.inv, eQ.hom_inv_id, eQ.inv_hom_id⟩⟩
  rw [← (IsPullback.of_hasPullback φ f_Q).isoIsPullback_hom_snd _ _ hpb_sq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hI1 (@IsIso.comp_isIso _ _ _ _ _ _ _ hI2 hI3)

private lemma hiso_global :
    IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left (hinv_global ctx))) := by
  let φ := pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left (hinv_global ctx))
  rw [← MorphismProperty.isomorphisms.iff]
  let 𝒰_Q : Scheme.OpenCover _ := (glueData ctx).openCover.pullback₁ (pullback.fst (π_glue ctx).left (π_glue ctx).left ≫ (π_glue ctx).left)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms Scheme) 𝒰_Q).mpr fun a ↦ ?_
  dsimp only [Scheme.Cover.pullbackHom]; exact (MorphismProperty.isomorphisms.iff _).mpr (hiso_piece ctx a)
end

/-- Constructs the glued quotient scheme `Q` and quotient morphism `π : G ⟶ Q`. -/
theorem exists_quotientGlue_scheme {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (Q : Over (Spec (.of K))) (_ : Smooth Q.hom) (_ : LocallyOfFiniteType Q.hom)
      (π : G ⟶ Q) (_ : Flat π.left) (_ : Surjective π.left) (_ : QuasiCompact π.left) (_ : LocallyOfFinitePresentation π.left)
      (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π = snd H G ≫ π),
      IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left hinv)) := by
  obtain ⟨W, hW_ne, smulW, Q₀, π₀, hsmulW_ι, hinv₀, hπ₀_flat, hπ₀_surj, hπ₀_qc, hQ₀_lft, hQ₀_qc, hQ₀_sep, hφ₀⟩ := exists_open_quotient_torsor G H i
  let ctx : QuotientGlueCtx G H i := ⟨W, hW_ne, smulW, Q₀, π₀, hsmulW_ι, hinv₀, hπ₀_flat, hπ₀_surj, hπ₀_qc, hQ₀_lft, hQ₀_qc, hQ₀_sep, hφ₀⟩
  let Q := Over.mk (Q_hom ctx); let π := π_glue ctx
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} := @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance; have : IsZariskiLocalAtSource @Smooth.{0} := @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  have : IsZariskiLocalAtTarget @Flat.{0} := @HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance; have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{0} := @HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance
  have hsrc (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P] (hP : P ctx.Q₀.hom) : P Q.hom :=
    (IsZariskiLocalAtSource.iff_of_openCover (P := P) (glueData ctx).openCover).mpr fun a ↦ by let a' : GluePoint G := a; change P (glueι ctx a' ≫ Q_hom ctx); rw [hQ_ι]; exact hP
  have htgt (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P] (hP : ∀ a, P (glueπ_a ctx a).left) : P π.left :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := P) (glueData ctx).openCover).mpr fun a ↦ let a' : GluePoint G := a
      prop_of_eq_comp_iso P ((IsPullback.of_hasPullback π.left ((glueData ctx).openCover.f a)).isoIsPullback _ _ (hpb_a ctx a'))
        ((IsPullback.of_hasPullback π.left ((glueData ctx).openCover.f a)).isoIsPullback_hom_snd _ _ (hpb_a ctx a')) (hP a')
  have : LocallyOfFiniteType Q.hom := hsrc @LocallyOfFiniteType.{0} hQ₀_lft; have : Smooth Q.hom := hsrc @Smooth.{0} (glue_hQ₀_sm_and_lfp ctx).1
  have : Flat π.left := htgt @Flat.{0} fun a ↦ (glue_hπ_a_props ctx a).1; have : Surjective π.left := htgt @Surjective.{0} fun a ↦ (glue_hπ_a_props ctx a).2.1
  have : QuasiCompact π.left := htgt @QuasiCompact.{0} fun a ↦ (glue_hπ_a_props ctx a).2.2.1; have : LocallyOfFinitePresentation π.left := htgt @LocallyOfFinitePresentation.{0} fun a ↦ (glue_hπ_a_props ctx a).2.2.2
  exact ⟨Q, ‹_›, ‹_›, π, ‹_›, ‹_›, ‹_›, ‹_›, hinv_global ctx, hiso_global ctx⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
