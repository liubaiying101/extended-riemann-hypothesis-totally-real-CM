module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientAux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocalAux
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Gluing Data Components for Global Quotient (`GroupQuotientGlueData`)

Provides `QuotientGlueCtx`, `K`-point translate covers `glueW_a`, `glueCoverG`, pairwise
intersections `glueW_ab`, open images `glueV_ab`, and transition morphisms `glueT` used by
`GroupQuotientGlue.exists_quotientGlue_scheme`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

/-- Bundled local `H`-torsor quotient data over an open `W ⊆ G` used for gluing. -/
structure QuotientGlueCtx {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left] where
  W : G.left.Opens
  hW_ne : Nonempty W
  smulW : H ⊗ Over.mk (W.ι ≫ G.hom) ⟶ Over.mk (W.ι ≫ G.hom)
  Q₀ : Over (Spec (.of K))
  π₀ : Over.mk (W.ι ≫ G.hom) ⟶ Q₀
  hsmulW_ι : smulW ≫ openι W = (i ⊗ₘ openι W) ≫ μ[G]
  hinv₀ : smulW ≫ π₀ = snd H _ ≫ π₀
  hπ₀_flat : Flat π₀.left
  hπ₀_surj : Surjective π₀.left
  hπ₀_qc : QuasiCompact π₀.left
  hQ₀_lft : LocallyOfFiniteType Q₀.hom
  hQ₀_qc : QuasiCompact Q₀.hom
  hQ₀_sep : IsSeparated Q₀.hom
  hφ₀ : IsIso (pullback.lift smulW.left (snd H (Over.mk (W.ι ≫ G.hom))).left
    (congrArg CommaMorphism.left hinv₀))

/-- `K`-points of `G` indexing the open cover by translates of `W`. -/
abbrev GluePoint {K : Type} [Field K] (G : Over (Spec (.of K))) := 𝟙_ (Over (Spec (.of K))) ⟶ G

section
variable {K : Type} [Field K] [IsAlgClosed K]
  {G H : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
  [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
  [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
  {i : H ⟶ G} [IsMonHom i] [IsClosedImmersion i.left]

lemma glue_hQ₀_sm_and_lfp (ctx : QuotientGlueCtx G H i) :
    Smooth ctx.Q₀.hom ∧ LocallyOfFinitePresentation ctx.π₀.left := by
  have : LocallyOfFiniteType (ctx.W.ι ≫ G.hom) := locallyOfFiniteType_comp ctx.W.ι G.hom
  have : Smooth (ctx.W.ι ≫ G.hom) := inferInstance
  have : LocallyOfFiniteType ctx.Q₀.hom := ctx.hQ₀_lft
  have : IsLocallyNoetherian ctx.Q₀.left := LocallyOfFiniteType.isLocallyNoetherian ctx.Q₀.hom
  have : LocallyOfFiniteType (ctx.π₀.left ≫ ctx.Q₀.hom) := by
    rw [Over.w ctx.π₀]; exact ‹LocallyOfFiniteType (ctx.W.ι ≫ G.hom)›
  have : LocallyOfFiniteType ctx.π₀.left := locallyOfFiniteType_of_comp ctx.π₀.left ctx.Q₀.hom
  have hlfp : LocallyOfFinitePresentation ctx.π₀.left := inferInstance
  have : Flat ctx.π₀.left := ctx.hπ₀_flat; have : Surjective ctx.π₀.left := ctx.hπ₀_surj
  have : LocallyOfFinitePresentation ctx.Q₀.hom := inferInstance
  have : Smooth (ctx.π₀.left ≫ ctx.Q₀.hom) := by rw [Over.w ctx.π₀]; exact ‹Smooth (ctx.W.ι ≫ G.hom)›
  exact ⟨Smooth.of_comp_surjective ctx.π₀.left ctx.Q₀.hom, hlfp⟩

def glueW_a (ctx : QuotientGlueCtx G H i) (a : GluePoint G) : G.left.Opens :=
  (leftTranslation a⁻¹).hom.left ⁻¹ᵁ ctx.W

lemma hf_τ_hom (ctx : QuotientGlueCtx G H i) (a : GluePoint G)
    (x : (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).left) :
    (openι (glueW_a ctx a) ≫ (leftTranslation a⁻¹).hom).left x ∈ ctx.W := x.2

lemma hf_τ_inv (ctx : QuotientGlueCtx G H i) (a : GluePoint G)
    (x : (Over.mk (ctx.W.ι ≫ G.hom)).left) :
    (openι ctx.W ≫ (leftTranslation a).hom).left x ∈ glueW_a ctx a := by
  change (leftTranslation a⁻¹).hom.left ((leftTranslation a).hom.left (ctx.W.ι x)) ∈ ctx.W
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, inv_leftTranslation_eq, IsIso.hom_inv_id, Over.id_left]
  exact x.2

def glueτ (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    Over.mk ((glueW_a ctx a).ι ≫ G.hom) ≅ Over.mk (ctx.W.ι ≫ G.hom) where
  hom := liftToOpen ctx.W (openι (glueW_a ctx a) ≫ (leftTranslation a⁻¹).hom) (hf_τ_hom ctx a)
  inv := liftToOpen (glueW_a ctx a) (openι ctx.W ≫ (leftTranslation a).hom) (hf_τ_inv ctx a)
  hom_inv_id := by
    rw [← cancel_mono (openι (glueW_a ctx a)), Category.assoc, liftToOpen_comp_openι,
      ← Category.assoc, liftToOpen_comp_openι, Category.assoc, inv_leftTranslation_eq,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (openι ctx.W), Category.assoc, liftToOpen_comp_openι,
      ← Category.assoc, liftToOpen_comp_openι, Category.assoc, inv_leftTranslation_eq,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]

private lemma τ_hom_openι (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    (glueτ ctx a).hom ≫ openι ctx.W = openι (glueW_a ctx a) ≫ (leftTranslation a⁻¹).hom := by
  dsimp only [glueτ]; exact liftToOpen_comp_openι ..

def glueπ_a (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    Over.mk ((glueW_a ctx a).ι ≫ G.hom) ⟶ ctx.Q₀ := (glueτ ctx a).hom ≫ ctx.π₀

def glueSmul_a (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    H ⊗ Over.mk ((glueW_a ctx a).ι ≫ G.hom) ⟶ Over.mk ((glueW_a ctx a).ι ≫ G.hom) :=
  (𝟙 H ⊗ₘ (glueτ ctx a).hom) ≫ ctx.smulW ≫ (glueτ ctx a).inv

lemma glue_hsmul_a_ι (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    glueSmul_a ctx a ≫ openι (glueW_a ctx a) = (i ⊗ₘ openι (glueW_a ctx a)) ≫ μ[G] := by
  have hinv_open : (glueτ ctx a).inv ≫ openι (glueW_a ctx a) = openι ctx.W ≫ (leftTranslation a).hom := by
    dsimp only [glueτ]; exact liftToOpen_comp_openι ..
  have hL : (i ⊗ₘ (openι (glueW_a ctx a) ≫ (leftTranslation a⁻¹).hom)) ≫ toUnit (G ⊗ G) ≫ a =
      toUnit (H ⊗ Over.mk ((glueW_a ctx a).ι ≫ G.hom)) ≫ a := by
    rw [← Category.assoc, toUnit_unique (_ ≫ toUnit (G ⊗ G)) (toUnit _)]
  have hR : (i ⊗ₘ (openι (glueW_a ctx a) ≫ (leftTranslation a⁻¹).hom)) ≫ μ[G] =
      (toUnit (H ⊗ Over.mk ((glueW_a ctx a).ι ≫ G.hom)) ≫ a⁻¹) * ((i ⊗ₘ openι (glueW_a ctx a)) ≫ μ[G]) := by
    rw [tensorHom_mul, ← Category.assoc (snd H _),
      comp_leftTranslation_hom (snd H (Over.mk ((glueW_a ctx a).ι ≫ G.hom)) ≫ openι (glueW_a ctx a)) a⁻¹,
      tensorHom_mul]; ac_rfl
  dsimp only [glueSmul_a]
  rw [Category.assoc, Category.assoc, hinv_open, ← Category.assoc ctx.smulW, ctx.hsmulW_ι,
    ← Category.assoc (𝟙 H ⊗ₘ _), tensorHom_comp_tensorHom_assoc, Category.id_comp, τ_hom_openι,
    Category.assoc, comp_leftTranslation_hom μ[G] a, MonObj.comp_mul, hL, hR, ← _root_.mul_assoc,
    ← MonObj.comp_mul, mul_inv_cancel, Hom.one_def, ← Category.assoc,
    toUnit_unique (_ ≫ toUnit _) (toUnit _), ← Hom.one_def, one_mul]

lemma glue_hinv_a (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    glueSmul_a ctx a ≫ glueπ_a ctx a = snd H (Over.mk ((glueW_a ctx a).ι ≫ G.hom)) ≫ glueπ_a ctx a := by
  dsimp only [glueSmul_a, glueπ_a]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ctx.hinv₀, ← Category.assoc, tensorHom_snd, Category.assoc]

lemma glue_hφ_a (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    IsIso (pullback.lift (glueSmul_a ctx a).left (snd H (Over.mk ((glueW_a ctx a).ι ≫ G.hom))).left
      (congrArg CommaMorphism.left (glue_hinv_a ctx a))) := by
  have hτ_inv_hom : (glueτ ctx a).inv ≫ (glueτ ctx a).hom = 𝟙 _ := (glueτ ctx a).inv_hom_id
  have hτ_hom_inv : (glueτ ctx a).hom ≫ (glueτ ctx a).inv = 𝟙 _ := (glueτ ctx a).hom_inv_id
  have hτ_lr : (glueτ ctx a).hom.left ≫ (glueτ ctx a).inv.left = 𝟙 _ := by rw [← Over.comp_left, hτ_hom_inv, Over.id_left]
  have hτ_rl : (glueτ ctx a).inv.left ≫ (glueτ ctx a).hom.left = 𝟙 _ := by rw [← Over.comp_left, hτ_inv_hom, Over.id_left]
  have hinv_π : ctx.π₀.left ≫ 𝟙 ctx.Q₀.left = (glueτ ctx a).inv.left ≫ (glueπ_a ctx a).left := by
    rw [Category.comp_id, ← Over.comp_left,
      show (glueτ ctx a).inv ≫ glueπ_a ctx a = ctx.π₀ by dsimp only [glueπ_a]; rw [← Category.assoc, hτ_inv_hom, Category.id_comp]]
  let eR : pullback (glueπ_a ctx a).left (glueπ_a ctx a).left ≅ pullback ctx.π₀.left ctx.π₀.left :=
    { hom := pullback.map _ _ _ _ (glueτ ctx a).hom.left (glueτ ctx a).hom.left (𝟙 ctx.Q₀.left) rfl rfl
      inv := pullback.map _ _ _ _ (glueτ ctx a).inv.left (glueτ ctx a).inv.left (𝟙 ctx.Q₀.left) hinv_π hinv_π
      hom_inv_id := pullback.hom_ext (by simp [Category.assoc, hτ_lr]) (by simp [Category.assoc, hτ_lr])
      inv_hom_id := pullback.hom_ext (by simp [Category.assoc, hτ_rl]) (by simp [Category.assoc, hτ_rl]) }
  have h2 : (𝟙 H ⊗ₘ (glueτ ctx a).hom) ≫ snd H _ ≫ (glueτ ctx a).inv = snd H _ := by
    rw [← Category.assoc, tensorHom_snd, Category.assoc, hτ_hom_inv, Category.comp_id]
  have hsq : pullback.lift (glueSmul_a ctx a).left (snd H (Over.mk ((glueW_a ctx a).ι ≫ G.hom))).left
        (congrArg CommaMorphism.left (glue_hinv_a ctx a)) =
      (𝟙 H ⊗ₘ (glueτ ctx a).hom).left ≫
        pullback.lift ctx.smulW.left (snd H (Over.mk (ctx.W.ι ≫ G.hom))).left
          (congrArg CommaMorphism.left ctx.hinv₀) ≫ eR.inv := by
    apply pullback.hom_ext
    · dsimp only [eR, pullback.map]; simp only [Category.assoc, pullback.lift_fst]
      rw [pullback.lift_fst_assoc, ← Over.comp_left, ← Over.comp_left]; rfl
    · dsimp only [eR, pullback.map]; simp only [Category.assoc, pullback.lift_snd]
      rw [pullback.lift_snd_assoc, ← Over.comp_left, ← Over.comp_left, h2]
  have hI1 : IsIso (𝟙 H ⊗ₘ (glueτ ctx a).hom).left := inferInstanceAs (IsIso ((Over.forget _).mapIso (Iso.refl H ⊗ᵢ glueτ ctx a)).hom)
  have hI3 : IsIso eR.inv := ⟨⟨eR.hom, eR.inv_hom_id, eR.hom_inv_id⟩⟩
  rw [hsq]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hI1 (@IsIso.comp_isIso _ _ _ _ _ _ _ ctx.hφ₀ hI3)

lemma glue_hπ_a_props (ctx : QuotientGlueCtx G H i) (a : GluePoint G) :
    Flat (glueπ_a ctx a).left ∧ Surjective (glueπ_a ctx a).left ∧
      QuasiCompact (glueπ_a ctx a).left ∧ LocallyOfFinitePresentation (glueπ_a ctx a).left := by
  have : IsIso (glueτ ctx a).hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (glueτ ctx a)).hom)
  have := ctx.hπ₀_flat; have := ctx.hπ₀_surj; have := ctx.hπ₀_qc; have := (glue_hQ₀_sm_and_lfp ctx).2
  change Flat ((glueτ ctx a).hom.left ≫ ctx.π₀.left) ∧ Surjective ((glueτ ctx a).hom.left ≫ ctx.π₀.left) ∧
    QuasiCompact ((glueτ ctx a).hom.left ≫ ctx.π₀.left) ∧
    LocallyOfFinitePresentation ((glueτ ctx a).hom.left ≫ ctx.π₀.left)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

def glueCoverG (ctx : QuotientGlueCtx G H i) : G.left.OpenCover where
  I₀ := GluePoint G; X a := (glueW_a ctx a).toScheme; f a := (glueW_a ctx a).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]; refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩; by_contra! hx
    obtain ⟨z, hz, hzm⟩ := IsLocallyClosed.exists_rationalPoint_mem
      (isClosed_iInter fun a ↦ (glueW_a ctx a).isOpen.isClosed_compl).isLocallyClosed G.hom ⟨x, by simpa using hx⟩
    obtain ⟨w₀, hw₀, hwm⟩ := IsLocallyClosed.exists_rationalPoint_mem
      ctx.W.isOpen.isLocallyClosed G.hom ⟨ctx.hW_ne.some.1, ctx.hW_ne.some.2⟩
    let z' : GluePoint G := Over.homMk z hz; let w' : GluePoint G := Over.homMk w₀ hw₀; let a := z' * w'⁻¹
    have hza : (leftTranslation a⁻¹).hom.left (z (IsLocalRing.closedPoint K)) ∈ ctx.W := by
      have := congrArg (fun m ↦ m.left (IsLocalRing.closedPoint K)) (by simp [a, mul_inv_rev] : z' ≫ (leftTranslation a⁻¹).hom = w')
      simpa [z'] using this ▸ hwm
    exact (Set.mem_iInter.mp hzm a) hza

def glueW_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) : G.left.Opens := glueW_a ctx a ⊓ glueW_a ctx b
def glueInclL (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ⟶ Over.mk ((glueW_a ctx a).ι ≫ G.hom) :=
  liftToOpen (glueW_a ctx a) (openι (glueW_ab ctx a b)) fun x ↦ x.2.1
def glueInclR (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ⟶ Over.mk ((glueW_a ctx b).ι ≫ G.hom) :=
  liftToOpen (glueW_a ctx b) (openι (glueW_ab ctx a b)) fun x ↦ x.2.2

lemma glue_hinclL (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    glueInclL ctx a b ≫ openι (glueW_a ctx a) = openι (glueW_ab ctx a b) := by dsimp only [glueInclL]; exact liftToOpen_comp_openι ..
lemma glue_hinclR (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    glueInclR ctx a b ≫ openι (glueW_a ctx b) = openι (glueW_ab ctx a b) := by dsimp only [glueInclR]; exact liftToOpen_comp_openι ..
private lemma hinclL_app (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) (x : (glueW_ab ctx a b).toScheme) :
    (glueW_a ctx a).ι ((glueInclL ctx a b).left x) = x.1 := by
  change (glueInclL ctx a b ≫ openι (glueW_a ctx a)).left x = x.1; rw [glue_hinclL]; rfl
lemma hsmul_ab_mem (ctx : QuotientGlueCtx G H i) (a b : GluePoint G)
    (x : (H ⊗ Over.mk ((glueW_ab ctx a b).ι ≫ G.hom)).left) :
    ((i ⊗ₘ openι (glueW_ab ctx a b)) ≫ μ[G]).left x ∈ glueW_ab ctx a b := by
  have ha : (i ⊗ₘ openι (glueW_ab ctx a b)) ≫ μ[G] =
      (𝟙 H ⊗ₘ glueInclL ctx a b) ≫ glueSmul_a ctx a ≫ openι (glueW_a ctx a) := by
    rw [glue_hsmul_a_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, glue_hinclL]
  have hb : (i ⊗ₘ openι (glueW_ab ctx a b)) ≫ μ[G] =
      (𝟙 H ⊗ₘ glueInclR ctx a b) ≫ glueSmul_a ctx b ≫ openι (glueW_a ctx b) := by
    rw [glue_hsmul_a_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, glue_hinclR]
  exact ⟨by rw [ha, Over.comp_left, Scheme.Hom.comp_apply]; exact ((𝟙 H ⊗ₘ glueInclL ctx a b) ≫ glueSmul_a ctx a).left x |>.2,
         by rw [hb, Over.comp_left, Scheme.Hom.comp_apply]; exact ((𝟙 H ⊗ₘ glueInclR ctx a b) ≫ glueSmul_a ctx b).left x |>.2⟩
def smul_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    H ⊗ Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ⟶ Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) :=
  liftToOpen (glueW_ab ctx a b) ((i ⊗ₘ openι (glueW_ab ctx a b)) ≫ μ[G]) (hsmul_ab_mem ctx a b)
private lemma smul_ab_openι (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    smul_ab ctx a b ≫ openι (glueW_ab ctx a b) = (i ⊗ₘ openι (glueW_ab ctx a b)) ≫ μ[G] := by dsimp only [smul_ab]; exact liftToOpen_comp_openι ..
private lemma hsmul_ab_L (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    smul_ab ctx a b ≫ glueInclL ctx a b = (𝟙 H ⊗ₘ glueInclL ctx a b) ≫ glueSmul_a ctx a := by
  rw [← cancel_mono (openι (glueW_a ctx a)), Category.assoc, Category.assoc, glue_hinclL,
    smul_ab_openι, glue_hsmul_a_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, glue_hinclL]
def glueU_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) : (glueW_a ctx a).toScheme.Opens := (glueW_a ctx a).ι ⁻¹ᵁ glueW_ab ctx a b

private def eU_hom (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ⟶ Over.mk ((glueU_ab ctx a b).ι ≫ (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).hom) :=
  liftToOpen (glueU_ab ctx a b) (glueInclL ctx a b) fun x ↦ by
    change (glueW_a ctx a).ι ((glueInclL ctx a b).left x) ∈ glueW_ab ctx a b; rw [hinclL_app]; exact x.2
private abbrev openιU (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueU_ab ctx a b).ι ≫ (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).hom) ⟶ Over.mk ((glueW_a ctx a).ι ≫ G.hom) :=
  openι (Y := Over.mk ((glueW_a ctx a).ι ≫ G.hom)) (glueU_ab ctx a b)
private def eU_inv_left (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (glueU_ab ctx a b).toScheme ⟶ (glueW_ab ctx a b).toScheme :=
  IsOpenImmersion.lift (glueW_ab ctx a b).ι ((glueU_ab ctx a b).ι ≫ (glueW_a ctx a).ι)
    (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
private def eU_inv (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueU_ab ctx a b).ι ≫ (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).hom) ⟶ Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) :=
  Over.homMk (eU_inv_left ctx a b) (by dsimp; rw [← Category.assoc,
    show eU_inv_left ctx a b ≫ (glueW_ab ctx a b).ι = (glueU_ab ctx a b).ι ≫ (glueW_a ctx a).ι from IsOpenImmersion.lift_fac _ _ _, Category.assoc])
private lemma eU_inv_ι (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (eU_inv ctx a b).left ≫ (glueW_ab ctx a b).ι = (glueU_ab ctx a b).ι ≫ (glueW_a ctx a).ι :=
  IsOpenImmersion.lift_fac _ _ _
private lemma eU_hom_ι (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (eU_hom ctx a b).left ≫ (glueU_ab ctx a b).ι = (glueInclL ctx a b).left := by
  dsimp only [eU_hom]; exact congrArg CommaMorphism.left (liftToOpen_comp_openι ..)
private lemma inclL_ι (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (glueInclL ctx a b).left ≫ (glueW_a ctx a).ι = (glueW_ab ctx a b).ι :=
  congrArg CommaMorphism.left (glue_hinclL ctx a b)
private def eU (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ≅
      Over.mk ((glueU_ab ctx a b).ι ≫ (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).hom) where
  hom := eU_hom ctx a b; inv := eU_inv ctx a b
  hom_inv_id := by
    ext1; rw [← cancel_mono (glueW_ab ctx a b).ι, Over.comp_left, Category.assoc, eU_inv_ι,
      ← Category.assoc, eU_hom_ι, inclL_ι, Over.id_left, Category.id_comp]
  inv_hom_id := by
    ext1; rw [← cancel_mono (glueU_ab ctx a b).ι, ← cancel_mono (glueW_a ctx a).ι, Over.comp_left,
      Category.assoc, Category.assoc, ← Category.assoc _ (glueU_ab ctx a b).ι, eU_hom_ι,
      inclL_ι, eU_inv_ι, Over.id_left, Category.id_comp]
private lemma heU_L (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (eU ctx a b).hom ≫ openιU ctx a b = glueInclL ctx a b := by ext1; exact eU_hom_ι ctx a b
private lemma heU_invL (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (eU ctx a b).inv ≫ glueInclL ctx a b = openιU ctx a b := by
  ext1; rw [← cancel_mono (glueW_a ctx a).ι, Over.comp_left, Category.assoc, inclL_ι]; exact eU_inv_ι ctx a b
def glueV_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) : ctx.Q₀.left.Opens :=
  have := (glue_hπ_a_props ctx a).1; have := (glue_hπ_a_props ctx a).2.2.2
  ⟨(glueπ_a ctx a).left '' (glueU_ab ctx a b : Set (glueW_a ctx a).toScheme),
    (glueπ_a ctx a).left.isOpenMap _ (glueU_ab ctx a b).isOpen⟩

lemma glue_hpre_V (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (glueπ_a ctx a).left ⁻¹ᵁ glueV_ab ctx a b = glueU_ab ctx a b := by
  have := (glue_hπ_a_props ctx a).1; have := (glue_hπ_a_props ctx a).2.2.2
  refine open_preimage_eq_of_torsor (glueπ_a ctx a) (glueSmul_a ctx a) (glue_hinv_a ctx a) (glue_hφ_a ctx a)
    (glueU_ab ctx a b) ((𝟙 H ⊗ₘ (eU ctx a b).inv) ≫ smul_ab ctx a b ≫ (eU ctx a b).hom) ?_
    (glueπ_a ctx a).left.isOpenMap
  rw [Category.assoc, Category.assoc, heU_L, hsmul_ab_L, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp, heU_invL]

def glueπ_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ⟶ Over.mk ((glueV_ab ctx a b).ι ≫ ctx.Q₀.hom) :=
  liftToOpen (glueV_ab ctx a b) (glueInclL ctx a b ≫ glueπ_a ctx a) fun x ↦
    ⟨(glueInclL ctx a b).left x, by change (glueW_a ctx a).ι ((glueInclL ctx a b).left x) ∈ glueW_ab ctx a b; rw [hinclL_app]; exact x.2, rfl⟩

lemma glueπ_ab_openι (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    glueπ_ab ctx a b ≫ openι (glueV_ab ctx a b) = glueInclL ctx a b ≫ glueπ_a ctx a := by
  dsimp only [glueπ_ab]; exact liftToOpen_comp_openι ..

private lemma hf_πU (ctx : QuotientGlueCtx G H i) (a b : GluePoint G)
    (x : (Over.mk ((glueU_ab ctx a b).ι ≫ (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).hom)).left) :
    (openιU ctx a b ≫ glueπ_a ctx a).left x ∈ glueV_ab ctx a b := ⟨x.1, x.2, rfl⟩

private lemma hπ_ab_eq (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (eU ctx a b).inv ≫ glueπ_ab ctx a b =
      liftToOpen (glueV_ab ctx a b) (openιU ctx a b ≫ glueπ_a ctx a) (hf_πU ctx a b) := by
  rw [← cancel_mono (openι (glueV_ab ctx a b)), Category.assoc, glueπ_ab_openι,
    liftToOpen_comp_openι, ← Category.assoc, heU_invL]

private lemma hpb_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    IsPullback (glueInclL ctx a b).left (glueπ_ab ctx a b).left (glueπ_a ctx a).left (glueV_ab ctx a b).ι := by
  have h1 : IsPullback (glueU_ab ctx a b).ι ((eU ctx a b).inv.left ≫ (glueπ_ab ctx a b).left)
      (glueπ_a ctx a).left (glueV_ab ctx a b).ι :=
    (IsOpenImmersion.isPullback ((eU ctx a b).inv.left ≫ (glueπ_ab ctx a b).left) (glueU_ab ctx a b).ι
      (glueV_ab ctx a b).ι (glueπ_a ctx a).left
      (by rw [← Over.comp_left, hπ_ab_eq]
          exact (congrArg CommaMorphism.left (liftToOpen_comp_openι (glueV_ab ctx a b) (openιU ctx a b ≫ glueπ_a ctx a) (hf_πU ctx a b))).symm)
      (by simp [glue_hpre_V])).flip
  exact h1.of_iso ((Over.forget _).mapIso (eU ctx a b)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← Over.comp_left, heU_invL]; rfl) (by simp) (by simp) (by simp)

lemma hkp_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    IsKernelPair (glueπ_ab ctx a b).left (smul_ab ctx a b).left
      (snd H (Over.mk ((glueW_ab ctx a b).ι ≫ G.hom))).left := by
  let smulU := (𝟙 H ⊗ₘ (eU ctx a b).inv) ≫ smul_ab ctx a b ≫ (eU ctx a b).hom
  have hsmul_U : smulU ≫ openιU ctx a b = (𝟙 H ⊗ₘ openιU ctx a b) ≫ glueSmul_a ctx a := by
    dsimp only [smulU]; rw [Category.assoc, Category.assoc, heU_L, hsmul_ab_L, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.id_comp, heU_invL]
  have hU := isKernelPair_restrict_open (glueπ_a ctx a) (glueSmul_a ctx a) (glue_hinv_a ctx a) (glue_hφ_a ctx a)
    (glueU_ab ctx a b) smulU hsmul_U (glueV_ab ctx a b)
    (liftToOpen (glueV_ab ctx a b) (openιU ctx a b ≫ glueπ_a ctx a) (hf_πU ctx a b)) (liftToOpen_comp_openι ..)
  exact hU.of_iso ((Over.forget _).mapIso (Iso.refl H ⊗ᵢ eU ctx a b)).symm
    ((Over.forget _).mapIso (eU ctx a b)).symm ((Over.forget _).mapIso (eU ctx a b)).symm (Iso.refl _)
    (by simp [smulU, ← Over.comp_left])
    (by exact (congrArg CommaMorphism.left (tensorHom_snd (𝟙 H) (eU ctx a b).inv)).symm)
    (by simp [← Over.comp_left, hπ_ab_eq]) (by simp [← Over.comp_left, hπ_ab_eq])

lemma glue_hπ_ab_props (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Flat (glueπ_ab ctx a b).left ∧ Surjective (glueπ_ab ctx a b).left ∧ QuasiCompact (glueπ_ab ctx a b).left := by
  have hflat : Flat (glueπ_ab ctx a b).left := MorphismProperty.of_isPullback (hpb_ab ctx a b) (glue_hπ_a_props ctx a).1
  have hsurj : Surjective (glueπ_ab ctx a b).left := ⟨fun y ↦ by
    obtain ⟨x, hxU, hxy⟩ := y.2
    let xU : (Over.mk ((glueU_ab ctx a b).ι ≫ (Over.mk ((glueW_a ctx a).ι ≫ G.hom)).hom)).left := ⟨x, hxU⟩
    refine ⟨(eU ctx a b).inv.left xU, Subtype.ext ?_⟩
    have h1 : ((glueπ_ab ctx a b).left ((eU ctx a b).inv.left xU)).1 =
        ((eU ctx a b).inv ≫ glueπ_ab ctx a b ≫ openι (glueV_ab ctx a b)).left xU := rfl
    rw [h1, glueπ_ab_openι, ← Category.assoc, heU_invL]; exact hxy⟩
  have hqc : QuasiCompact (glueπ_ab ctx a b).left := by
    have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
    have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
    have : IsNoetherian G.left := ⟨⟩; have : NoetherianSpace G.left := inferInstance
    have : CompactSpace (glueW_ab ctx a b).toScheme :=
      isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (glueW_ab ctx a b : Set G.left))
    have : QuasiCompact (Over.mk ((glueW_ab ctx a b).ι ≫ G.hom)).hom := HasAffineProperty.iff_of_isAffine.mpr ‹_›
    have := ctx.hQ₀_sep; have : IsSeparated (Over.mk ((glueV_ab ctx a b).ι ≫ ctx.Q₀.hom)).hom :=
      inferInstanceAs (IsSeparated ((glueV_ab ctx a b).ι ≫ ctx.Q₀.hom))
    exact quasiCompact_left_of_quasiCompact_hom (glueπ_ab ctx a b)
  exact ⟨hflat, hsurj, hqc⟩

def glueE_ab (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    Over.mk ((glueW_ab ctx a b).ι ≫ G.hom) ≅ Over.mk ((glueW_ab ctx b a).ι ≫ G.hom) where
  hom := liftToOpen (glueW_ab ctx b a) (openι (glueW_ab ctx a b)) fun x ↦ x.2.symm
  inv := liftToOpen (glueW_ab ctx a b) (openι (glueW_ab ctx b a)) fun x ↦ x.2.symm
  hom_inv_id := liftToOpen_inv_eq (inf_comm (glueW_a ctx a) (glueW_a ctx b))
  inv_hom_id := liftToOpen_inv_eq (inf_comm (glueW_a ctx b) (glueW_a ctx a))

lemma glueE_ab_hom_openι (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (glueE_ab ctx a b).hom ≫ openι (glueW_ab ctx b a) = openι (glueW_ab ctx a b) := by dsimp only [glueE_ab]; exact liftToOpen_comp_openι ..

lemma he_ab_cond (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (smul_ab ctx a b).left ≫ ((glueE_ab ctx a b).hom ≫ glueπ_ab ctx b a).left =
      (snd H (Over.mk ((glueW_ab ctx a b).ι ≫ G.hom))).left ≫ ((glueE_ab ctx a b).hom ≫ glueπ_ab ctx b a).left := by
  have he_smul : (𝟙 H ⊗ₘ (glueE_ab ctx a b).hom) ≫ smul_ab ctx b a = smul_ab ctx a b ≫ (glueE_ab ctx a b).hom := by
    rw [← cancel_mono (openι (glueW_ab ctx b a)), Category.assoc, Category.assoc,
      glueE_ab_hom_openι, smul_ab_openι, smul_ab_openι, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp, glueE_ab_hom_openι]
  have hinv_b : smul_ab ctx b a ≫ glueπ_ab ctx b a = snd H (Over.mk ((glueW_ab ctx b a).ι ≫ G.hom)) ≫ glueπ_ab ctx b a := by
    rw [← cancel_mono (openι (glueV_ab ctx b a)), Category.assoc, Category.assoc, glueπ_ab_openι,
      ← Category.assoc, hsmul_ab_L, Category.assoc, glue_hinv_a ctx b, ← Category.assoc, tensorHom_snd, Category.assoc]
  rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc, ← he_smul, Category.assoc, hinv_b,
    ← Category.assoc, tensorHom_snd, Category.assoc]

def glueT (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (glueV_ab ctx a b).toScheme ⟶ (glueV_ab ctx b a).toScheme :=
  have := (glue_hπ_ab_props ctx a b).1; have := (glue_hπ_ab_props ctx a b).2.1; have := (glue_hπ_ab_props ctx a b).2.2
  ((EffectiveEpi.getStruct (glueπ_ab ctx a b).left).isColimitCoforkOfIsPullback (hkp_ab ctx a b)).desc
    (Cofork.ofπ ((glueE_ab ctx a b).hom ≫ glueπ_ab ctx b a).left (he_ab_cond ctx a b))

lemma glue_ht_fac (ctx : QuotientGlueCtx G H i) (a b : GluePoint G) :
    (glueπ_ab ctx a b).left ≫ glueT ctx a b = (glueE_ab ctx a b).hom.left ≫ (glueπ_ab ctx b a).left := by
  have := (glue_hπ_ab_props ctx a b).1; have := (glue_hπ_ab_props ctx a b).2.1; have := (glue_hπ_ab_props ctx a b).2.2
  dsimp only [glueT]; rw [← Over.comp_left]
  exact ((EffectiveEpi.getStruct (glueπ_ab ctx a b).left).isColimitCoforkOfIsPullback (hkp_ab ctx a b)).fac
    (Cofork.ofπ ((glueE_ab ctx a b).hom ≫ glueπ_ab ctx b a).left (he_ab_cond ctx a b)) WalkingParallelPair.one

lemma glue_ht_id (ctx : QuotientGlueCtx G H i) (a : GluePoint G) : glueT ctx a a = 𝟙 _ := by
  have := (glue_hπ_ab_props ctx a a).1; have := (glue_hπ_ab_props ctx a a).2.1
  have : Epi (glueπ_ab ctx a a).left := Flat.epi_of_flat_of_surjective _
  refine (cancel_epi (glueπ_ab ctx a a).left).1 ?_
  have heid : (glueE_ab ctx a a).hom = 𝟙 _ := by rw [← cancel_mono (openι (glueW_ab ctx a a)), glueE_ab_hom_openι, Category.id_comp]
  simp [glue_ht_fac, heid]
lemma glue_ht_Vaa (ctx : QuotientGlueCtx G H i) (a : GluePoint G) : glueV_ab ctx a a = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ by obtain ⟨w, hw⟩ := (glue_hπ_a_props ctx a).2.1.surj y; exact ⟨w, ⟨w.2, w.2⟩, hw⟩
end
end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
