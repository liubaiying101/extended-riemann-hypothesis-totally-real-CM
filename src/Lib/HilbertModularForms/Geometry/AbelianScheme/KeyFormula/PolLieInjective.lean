module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberInjective
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumberAut
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieGluing
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertConstantDim
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumberMatch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Injectivity on Field Fibers and Bijectivity on Affine Opens for `polLieChern`

1. `polLieChern_injective_field`: under `PolFiberInjective A M`, for every field point
   `x : Spec (.of K) ⟶ S`, the `K`-linear map `polLieChern K (A.baseChange x) M_K` is injective.
2. `polLieChern_bijective_affine`: over a reduced locally Noetherian scheme `S`, for every affine
   open `U : S.affineOpens`, `polLieChern Γ(S, U.1) A_U M_U` is bijective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory MonObj Opposite DualNumber TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.GroupScheme
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped DualNumber TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section FieldFiberInjectivity

private lemma zeroSection_baseChange_fst {S₀ S₁ : Scheme.{0}} (A : AbelianScheme S₀)
    (f : S₁ ⟶ S₀) :
    (A.baseChange f).zeroSection ≫ pullback.fst A.toOver.hom f = f ≫ A.zeroSection := by
  rw [A.zeroSection_baseChange f]; exact pullback.lift_fst _ _ _

private def baseChangeDualNumberIso {S₀ S₁ : Scheme.{0}} (A : AbelianScheme S₀)
    (f : S₁ ⟶ S₀) {K : Type} [Field K] (g : Spec (.of K[ε]) ⟶ S₁) (x₀ : Spec (.of K) ⟶ S₀)
    (hfg : g ≫ f = dualNumberPoint K x₀) :
    (A.baseChange (dualNumberPoint K x₀)).toOver ≅ ((A.baseChange f).baseChange g).toOver := by
  let Aε := A.baseChange (dualNumberPoint K x₀)
  let B := A.baseChange f
  let Bε := B.baseChange g
  let pA : Aε.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom (dualNumberPoint K x₀)
  let pB : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  let qB : Bε.toScheme ⟶ B.toScheme := pullback.fst B.toOver.hom g
  have h1 : pA ≫ A.toOver.hom = (Aε.toOver.hom ≫ g) ≫ f := by
    erw [pullback.condition]; rw [Category.assoc, hfg]; rfl
  let toB : Aε.toScheme ⟶ B.toScheme := pullback.lift pA (Aε.toOver.hom ≫ g) h1
  have h2 : toB ≫ B.toOver.hom = Aε.toOver.hom ≫ g := pullback.lift_snd _ _ _
  let homL : Aε.toScheme ⟶ Bε.toScheme := pullback.lift toB Aε.toOver.hom h2
  have hwL : homL ≫ Bε.toOver.hom = Aε.toOver.hom := pullback.lift_snd _ _ _
  have h3 : (qB ≫ pB) ≫ A.toOver.hom = Bε.toOver.hom ≫ dualNumberPoint K x₀ := by
    erw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, hfg]
    rfl
  let invL : Bε.toScheme ⟶ Aε.toScheme := pullback.lift (qB ≫ pB) Bε.toOver.hom h3
  have hwR : invL ≫ Aε.toOver.hom = Bε.toOver.hom := pullback.lift_snd _ _ _
  refine Over.isoMk (Iso.mk homL invL ?_ ?_) hwL
  · change (homL ≫ invL : Limits.pullback A.toOver.hom (dualNumberPoint K x₀) ⟶ _) = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, pullback.lift_fst]
      change homL ≫ qB ≫ pB = pA
      erw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · erw [Category.assoc, pullback.lift_snd, hwL]; exact (Category.id_comp _).symm
  · change (invL ≫ homL : Limits.pullback B.toOver.hom g ⟶ _) = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, pullback.lift_fst]
      change (invL ≫ toB : Bε.toScheme ⟶ Limits.pullback A.toOver.hom f) = qB
      refine pullback.hom_ext ?_ ?_
      · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst]; rfl
      · erw [Category.assoc, pullback.lift_snd, ← Category.assoc, hwR]; exact pullback.condition.symm
    · erw [Category.assoc, pullback.lift_snd, hwR]; exact (Category.id_comp _).symm

private lemma baseChangeDualNumberIso_hom_fst {S₀ S₁ : Scheme.{0}} (A : AbelianScheme S₀)
    (f : S₁ ⟶ S₀) {K : Type} [Field K] (g : Spec (.of K[ε]) ⟶ S₁) (x₀ : Spec (.of K) ⟶ S₀)
    (hfg : g ≫ f = dualNumberPoint K x₀) :
    (baseChangeDualNumberIso A f g x₀ hfg).hom.left ≫
        pullback.fst (A.baseChange f).toOver.hom g ≫ pullback.fst A.toOver.hom f =
      pullback.fst A.toOver.hom (dualNumberPoint K x₀) := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  erw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]

private lemma baseChangeDualNumberIso_inv_fst {S₀ S₁ : Scheme.{0}} (A : AbelianScheme S₀)
    (f : S₁ ⟶ S₀) {K : Type} [Field K] (g : Spec (.of K[ε]) ⟶ S₁) (x₀ : Spec (.of K) ⟶ S₀)
    (hfg : g ≫ f = dualNumberPoint K x₀) :
    (baseChangeDualNumberIso A f g x₀ hfg).inv.left ≫
        pullback.fst A.toOver.hom (dualNumberPoint K x₀) =
      pullback.fst (A.baseChange f).toOver.hom g ≫ pullback.fst A.toOver.hom f := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  erw [pullback.lift_fst]; rfl

private lemma translateBySection_baseChangeDualNumberIso {S₀ S₁ : Scheme.{0}}
    (A : AbelianScheme S₀) (f : S₁ ⟶ S₀) {K : Type} [Field K] (g : Spec (.of K[ε]) ⟶ S₁)
    (x₀ : Spec (.of K) ⟶ S₀) (hfg : g ≫ f = dualNumberPoint K x₀)
    (y_B : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ ((A.baseChange f).baseChange g).toOver) :
    let e := baseChangeDualNumberIso A f g x₀ hfg
    let y_A : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ (A.baseChange (dualNumberPoint K x₀)).toOver :=
      y_B ≫ e.inv
    translateBySection (A.baseChange (dualNumberPoint K x₀)).toOver y_A ≫ e.hom.left =
      e.hom.left ≫ translateBySection ((A.baseChange f).baseChange g).toOver y_B := by
  intro e y_A
  let Aε := A.baseChange (dualNumberPoint K x₀)
  let B := A.baseChange f
  let Bε := B.baseChange g
  let pA : Aε.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom (dualNumberPoint K x₀)
  let pB : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  let qB : Bε.toScheme ⟶ B.toScheme := pullback.fst B.toOver.hom g
  have he_fst : e.hom.left ≫ qB ≫ pB = pA :=
    baseChangeDualNumberIso_hom_fst A f g x₀ hfg
  have hy_fst : y_A.left ≫ pA = y_B.left ≫ qB ≫ pB := by
    change (y_B ≫ e.inv).left ≫ pA = _
    erw [Over.comp_left, Category.assoc, baseChangeDualNumberIso_inv_fst A f g x₀ hfg]
    rfl
  have hmulB : μ[B.toOver] =
      (CartesianMonoidalCategory.fst B.toOver B.toOver) *
        (CartesianMonoidalCategory.snd B.toOver B.toOver) := by
    rw [Hom.mul_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
  have hmulB_fst : μ[B.toOver].left ≫ pB =
      pullback.lift
          ((CartesianMonoidalCategory.fst B.toOver B.toOver).left ≫ pB)
          ((CartesianMonoidalCategory.snd B.toOver B.toOver).left ≫ pB)
          (by
            have hw (z : B.toOver ⊗ B.toOver ⟶ B.toOver) :
                (z.left ≫ pB) ≫ A.toOver.hom = (z.left ≫ B.toOver.hom) ≫ f := by
              erw [Category.assoc, pullback.condition]; rfl
            rw [hw, hw, Over.w, Over.w]) ≫
        μ[A.toOver].left := by
    rw [hmulB]
    exact pullback_mapGrp_mul_left_fst f (Grp.mk A.toOver) (B.toOver ⊗ B.toOver) _ _
  change (translateBySection Aε.toOver y_A ≫ e.hom.left : Aε.toScheme ⟶ Limits.pullback B.toOver.hom g) = _
  refine pullback.hom_ext ?_ ?_
  · change ((translateBySection Aε.toOver y_A ≫ e.hom.left) ≫ qB : Aε.toScheme ⟶ Limits.pullback A.toOver.hom f) = _
    refine pullback.hom_ext ?_ ?_
    · have hmA := pullback_mapGrp_mul_left_fst (dualNumberPoint K x₀) (Grp.mk A.toOver) Aε.toOver
        (𝟙 Aε.toOver) (toUnit Aε.toOver ≫ y_A)
      have hLA : translateBySection Aε.toOver y_A ≫ pA =
          ((𝟙 Aε.toOver * (toUnit Aε.toOver ≫ y_A)) : Aε.toOver ⟶ Aε.toOver).left ≫ pA := rfl
      have hmB := pullback_mapGrp_mul_left_fst g (Grp.mk B.toOver) Bε.toOver
        (𝟙 Bε.toOver) (toUnit Bε.toOver ≫ y_B)
      have hRB : translateBySection Bε.toOver y_B ≫ qB =
          ((𝟙 Bε.toOver * (toUnit Bε.toOver ≫ y_B)) : Bε.toOver ⟶ Bε.toOver).left ≫ qB := rfl
      have hre : ((e.hom.left ≫ translateBySection Bε.toOver y_B) ≫ qB) ≫ pB =
          e.hom.left ≫ (translateBySection Bε.toOver y_B ≫ qB) ≫ pB := by
        erw [Category.assoc]
      dsimp only [Grp.mk] at hmA hmB hmulB_fst
      erw [Category.assoc, Category.assoc, he_fst]
      conv_lhs => rw [hLA]; erw [hmA]
      erw [hre, hRB, hmB, Category.assoc _ μ[B.toOver].left pB, hmulB_fst]
      conv_rhs => rw [← Category.assoc _ _ μ[A.toOver].left, ← Category.assoc e.hom.left]
      congr 1
      refine pullback.hom_ext ?_ ?_
      · conv_lhs => erw [pullback.lift_fst, Over.id_left, Category.id_comp]
        conv_rhs =>
          erw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc _ _ pB,
            pullback.lift_fst, Over.id_left, Category.id_comp, ← Category.assoc, he_fst]
      · conv_lhs => erw [pullback.lift_snd, Over.comp_left, Category.assoc]
        have hyB_qB : y_B.left ≫ pullback.fst B.toOver.hom g ≫ pB = y_A.left ≫ pA := by
          erw [← hy_fst, Category.assoc]
        conv_rhs =>
          erw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc _ _ pB,
            pullback.lift_snd, Over.comp_left, Category.assoc,
            Category.assoc (Over.Hom.left (toUnit Bε.toOver)) _ (pullback.fst B.toOver.hom g ≫ pB),
            hyB_qB, ← Category.assoc e.hom.left]
        exact congrArg (· ≫ y_A.left ≫ pA)
          (congrArg Over.Hom.left (Subsingleton.elim (toUnit Aε.toOver) (e.hom ≫ toUnit Bε.toOver)))
    · have hw1 : translateBySection Aε.toOver y_A ≫ Aε.toOver.hom = Aε.toOver.hom :=
        Over.w (lift (𝟙 Aε.toOver) (toUnit Aε.toOver ≫ y_A) ≫ μ[Aε.toOver])
      have hw2 : translateBySection Bε.toOver y_B ≫ Bε.toOver.hom = Bε.toOver.hom :=
        Over.w (lift (𝟙 Bε.toOver) (toUnit Bε.toOver ≫ y_B) ≫ μ[Bε.toOver])
      have hqB_w : qB ≫ pullback.snd A.toOver.hom f = Bε.toOver.hom ≫ g := pullback.condition
      have hw_e : e.hom.left ≫ Bε.toOver.hom = Aε.toOver.hom := Over.w e.hom
      conv_lhs => erw [Category.assoc _ qB, hqB_w, Category.assoc,
        ← Category.assoc e.hom.left Bε.toOver.hom g, hw_e, ← Category.assoc _ Aε.toOver.hom g, hw1]
      conv_rhs => erw [Category.assoc _ qB, hqB_w, Category.assoc e.hom.left,
        ← Category.assoc (translateBySection Bε.toOver y_B) Bε.toOver.hom g, hw2,
        ← Category.assoc e.hom.left Bε.toOver.hom g, hw_e]
  · have hw1 : translateBySection Aε.toOver y_A ≫ Aε.toOver.hom = Aε.toOver.hom :=
      Over.w (lift (𝟙 Aε.toOver) (toUnit Aε.toOver ≫ y_A) ≫ μ[Aε.toOver])
    have hw2 : translateBySection Bε.toOver y_B ≫ Bε.toOver.hom = Bε.toOver.hom :=
      Over.w (lift (𝟙 Bε.toOver) (toUnit Bε.toOver ≫ y_B) ≫ μ[Bε.toOver])
    have hw_e : e.hom.left ≫ Bε.toOver.hom = Aε.toOver.hom := Over.w e.hom
    change (translateBySection Aε.toOver y_A ≫ e.hom.left) ≫ Bε.toOver.hom =
      (e.hom.left ≫ translateBySection Bε.toOver y_B) ≫ Bε.toOver.hom
    erw [Category.assoc, hw_e, hw1, Category.assoc, hw2, hw_e]

private lemma polFiberInjective_transport {S₀ S₁ : Scheme.{0}}
    (A : AbelianScheme S₀) (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    (f : S₁ ⟶ S₀) {K : Type} [Field K] (g : Spec (.of K[ε]) ⟶ S₁) (x₀ : Spec (.of K) ⟶ S₀)
    (hfg : g ≫ f = dualNumberPoint K x₀)
    (y_B : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ ((A.baseChange f).baseChange g).toOver)
    (hy_mod : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ y_B.left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
        ((A.baseChange f).baseChange g).zeroSection)
    (hiso : Nonempty
      ((Scheme.Modules.pullback (translateBySection ((A.baseChange f).baseChange g).toOver y_B)).obj
        ((Scheme.Modules.pullback (pullback.fst (A.baseChange f).toOver.hom g)).obj
          ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj M.obj)) ≅
        (Scheme.Modules.pullback (pullback.fst (A.baseChange f).toOver.hom g)).obj
          ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj M.obj))) :
    y_B = η[((A.baseChange f).baseChange g).toOver] := by
  let Aε := A.baseChange (dualNumberPoint K x₀)
  let B := A.baseChange f
  let Bε := B.baseChange g
  let e := baseChangeDualNumberIso A f g x₀ hfg
  let y_A : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ Aε.toOver := y_B ≫ e.inv
  let pA : Aε.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom (dualNumberPoint K x₀)
  let pB : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  let qB : Bε.toScheme ⟶ B.toScheme := pullback.fst B.toOver.hom g
  have he_fst : e.hom.left ≫ qB ≫ pB = pA := baseChangeDualNumberIso_hom_fst A f g x₀ hfg
  have hinv_fst : e.inv.left ≫ pA = qB ≫ pB := baseChangeDualNumberIso_inv_fst A f g x₀ hfg
  have hyA_mod : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ y_A.left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ Aε.zeroSection := by
    have h_fst_yB := congrArg (· ≫ qB ≫ pB) hy_mod
    simp only [Category.assoc] at h_fst_yB
    change _ = Spec.map _ ≫ (Aε.zeroSection : Spec (.of K[ε]) ⟶ Limits.pullback A.toOver.hom (dualNumberPoint K x₀))
    refine pullback.hom_ext ?_ ?_
    · change Spec.map _ ≫ (y_B ≫ e.inv).left ≫ pA =
        Spec.map _ ≫ Aε.zeroSection ≫ pA
      conv_rhs =>
        rw [show Aε.zeroSection = (A.baseChange (dualNumberPoint K x₀)).zeroSection from rfl]
        erw [zeroSection_baseChange_fst A (dualNumberPoint K x₀)]
      conv_lhs =>
        erw [Over.comp_left, Category.assoc _ e.inv.left pA, hinv_fst,
          ← Category.assoc _ y_B.left (qB ≫ pB), h_fst_yB]
        erw [← Category.assoc Bε.zeroSection qB pB, zeroSection_baseChange_fst B g,
          Category.assoc, zeroSection_baseChange_fst A f]
      rw [← Category.assoc g f, hfg]
    · have hw_inv : e.inv.left ≫ Aε.toOver.hom = Bε.toOver.hom := Over.w e.inv
      have hw_yB : y_B.left ≫ Bε.toOver.hom = 𝟙 _ := Over.w y_B
      change Spec.map _ ≫ (y_B ≫ e.inv).left ≫ Aε.toOver.hom =
        (Spec.map _ ≫ Aε.zeroSection) ≫ Aε.toOver.hom
      erw [Over.comp_left, Category.assoc, Category.assoc, hw_inv, hw_yB, Category.comp_id,
        Category.assoc, Aε.zeroSection_comp_toOver_hom, Category.comp_id]
  obtain ⟨isoB⟩ := hiso
  let M_Bε := (Scheme.Modules.pullback qB).obj ((Scheme.Modules.pullback pB).obj M.obj)
  let M_Aε := (Scheme.Modules.pullback pA).obj M.obj
  let e_M : (Scheme.Modules.pullback e.hom.left).obj M_Bε ≅ M_Aε :=
    (Scheme.Modules.pullback e.hom.left).mapIso ((Scheme.Modules.pullbackComp qB pB).app M.obj) ≪≫
      (Scheme.Modules.pullbackComp e.hom.left (qB ≫ pB)).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr he_fst).app M.obj
  have htr := translateBySection_baseChangeDualNumberIso A f g x₀ hfg y_B
  let e_tr : (Scheme.Modules.pullback (translateBySection Aε.toOver y_A)).obj
        ((Scheme.Modules.pullback e.hom.left).obj M_Bε) ≅
      (Scheme.Modules.pullback e.hom.left).obj
        ((Scheme.Modules.pullback (translateBySection Bε.toOver y_B)).obj M_Bε) :=
    (Scheme.Modules.pullbackComp (translateBySection Aε.toOver y_A) e.hom.left).app M_Bε ≪≫
      (Scheme.Modules.pullbackCongr htr).app M_Bε ≪≫
      ((Scheme.Modules.pullbackComp e.hom.left (translateBySection Bε.toOver y_B)).app M_Bε).symm
  have hisoA : Nonempty ((Scheme.Modules.pullback (translateBySection Aε.toOver y_A)).obj M_Aε ≅
      M_Aε) :=
    ⟨(Scheme.Modules.pullback (translateBySection Aε.toOver y_A)).mapIso e_M.symm ≪≫
      e_tr ≪≫ (Scheme.Modules.pullback e.hom.left).mapIso isoB ≪≫ e_M⟩
  have hyB_eq : y_B = η[Aε.toOver] ≫ e.hom := by
    rw [← hpol K x₀ y_A hyA_mod hisoA]; change y_B = (y_B ≫ e.inv) ≫ e.hom
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have hw_e : e.hom.left ≫ Bε.toOver.hom = Aε.toOver.hom := Over.w e.hom
  have hw_A : η[Aε.toOver].left ≫ Aε.toOver.hom = 𝟙 _ := Over.w η[Aε.toOver]
  have hw_B : η[Bε.toOver].left ≫ Bε.toOver.hom = 𝟙 _ := Over.w η[Bε.toOver]
  rw [hyB_eq]; ext1
  refine pullback.hom_ext ?_ (by
    change (η[Aε.toOver] ≫ e.hom).left ≫ Bε.toOver.hom = η[Bε.toOver].left ≫ Bε.toOver.hom
    rw [Over.comp_left, Category.assoc, hw_e, hw_A, hw_B])
  change ((η[Aε.toOver] ≫ e.hom).left ≫ qB : _ ⟶ Limits.pullback A.toOver.hom f) = _
  refine pullback.hom_ext ?_ ?_
  · erw [Over.comp_left, Category.assoc, Category.assoc, he_fst]
    change Aε.zeroSection ≫ pA = Bε.zeroSection ≫ qB ≫ pB
    erw [zeroSection_baseChange_fst A (dualNumberPoint K x₀),
      ← Category.assoc Bε.zeroSection qB pB, zeroSection_baseChange_fst B g]
    rw [Category.assoc]
    erw [zeroSection_baseChange_fst A f, ← Category.assoc g f, hfg]
  · have hw_qB : qB ≫ pullback.snd A.toOver.hom f = Bε.toOver.hom ≫ g := pullback.condition
    conv_lhs => erw [Over.comp_left, Category.assoc _ qB, hw_qB, Category.assoc,
      ← Category.assoc e.hom.left Bε.toOver.hom g, hw_e,
      ← Category.assoc _ Aε.toOver.hom g, hw_A, Category.id_comp]
    conv_rhs => erw [Category.assoc _ qB, hw_qB, ← Category.assoc _ Bε.toOver.hom g,
      hw_B, Category.id_comp]

theorem polLieChern_injective_field {S : Scheme.{0}}
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpol : PolFiberInjective A M) (K : Type) [Field K] (x : Spec (.of K) ⟶ S) :
    Function.Injective (polLieChern K (A.baseChange x)
      ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom x)).obj M)) := by
  let B := A.baseChange x
  let M_K := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom x)).obj M
  rw [injective_iff_map_eq_zero]
  intro v hv
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : CompactSpace B.toScheme := QuasiCompact.compactSpace_of_compactSpace B.toOver.hom
  have : IsSeparated (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated B.toOver.hom)
  have : SheafOfModules.isInvertible B.toScheme M_K.obj := M_K.property
  let y := dualNumberPointOfLie K B v
  have hy := dualNumberPointOfLie_spec_incl K B v
  let e := autOfDualNumberPoint B y hy
  have hpol_der : exposedPolChern K B.toScheme M_K.obj (polDerOfInfinitesimalAut K B.toScheme e) = 0 := by
    rw [polDerOfInfinitesimalAut_autOfDualNumberPoint_dualNumberPointOfLie B v]
    exact hv
  obtain ⟨iso⟩ := nonempty_pullback_iso_of_exposedPolChern_eq_zero B M_K e hpol_der
  have hy_mod : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ y.left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
        (B.baseChange (dualNumberBaseProj K)).zeroSection := by
    change (_ : Spec (.of K) ⟶ Limits.pullback B.toOver.hom (dualNumberBaseProj K)) = _
    refine pullback.hom_ext ?_ ?_
    · change dualNumberBaseIncl K ≫ y.left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K) =
        dualNumberBaseIncl K ≫ (B.baseChange (dualNumberBaseProj K)).zeroSection ≫
          pullback.fst B.toOver.hom (dualNumberBaseProj K)
      have h_ip : dualNumberBaseIncl K ≫ dualNumberBaseProj K = 𝟙 _ := by
        rw [dualNumberBaseIncl, dualNumberBaseProj, ← Spec.map_comp]
        exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp))).trans
          (Spec.map_id (CommRingCat.of K))
      erw [← Category.assoc, hy, zeroSection_baseChange_fst B (dualNumberBaseProj K),
        ← Category.assoc, h_ip, Category.id_comp]
    · have hw1 : y.left ≫ pullback.snd B.toOver.hom (dualNumberBaseProj K) = 𝟙 _ := Over.w y
      have hw2 : (B.baseChange (dualNumberBaseProj K)).zeroSection ≫
          pullback.snd B.toOver.hom (dualNumberBaseProj K) = 𝟙 _ :=
        (B.baseChange (dualNumberBaseProj K)).zeroSection_comp_toOver_hom
      erw [Category.assoc, Category.assoc, hw1, hw2]
      rfl
  have hy_eta : y = η[(B.baseChange (dualNumberBaseProj K)).toOver] :=
    polFiberInjective_transport A M hpol x (dualNumberBaseProj K) x rfl y hy_mod ⟨iso⟩
  exact (dualNumberPointOfLie_eq_eta_iff K B v).mp hy_eta

end FieldFiberInjectivity

section AffineBijectivity

theorem polLieChern_bijective_affine {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M) (U : S.affineOpens) :
    Function.Bijective (polLieChern Γ(S, U.1) (A.baseChange U.2.fromSpec)
      ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom U.2.fromSpec)).obj M)) := by
  let R := Γ(S, U.1)
  let A_U := A.baseChange U.2.fromSpec
  let M_U := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom U.2.fromSpec)).obj M
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  let _ : Module R (Cohomology (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule R A_U.toScheme _ 1
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have : _root_.IsReduced R := IsReduced.component_reduced U.1
  have hsmU : SmoothOfRelativeDimension g A_U.toOver.hom := by
    rw [AbelianScheme.smoothOfRelativeDimension_iff]
    intro q; rw [AbelianScheme.relativeDimension_baseChange]
    exact (AbelianScheme.smoothOfRelativeDimension_iff (A := A) (n := g)).mp ‹_› _
  obtain ⟨hfinP, hprojP, hrkP⟩ := finite_projective_lieAlg R A_U g
  let _ := hfinP; let _ := hprojP
  let T_U : FiniteLocallyFreeSheaf A_U.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree A_U.toScheme).obj (InvertibleSheaf.trivial A_U.toScheme)
  let eTU : T_U.obj ≅ SheafOfModules.unit A_U.toScheme.ringCatSheaf :=
    eqToIso (InvertibleSheaf.trivial_obj A_U.toScheme) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit A_U.toScheme.ringCatSheaf
  have hfibU : ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (A_U.toScheme ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj T_U.obj) 1) = g :=
    fun p ↦ finrank_fiber_one_trivial A_U g p.asIdeal.ResidueField _
  obtain ⟨hfinT, hprojT, hrkT, -⟩ := grauert_constant_fiber_dim_affine A_U T_U 1 g hfibU
  let Q := Cohomology (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1
  let eCoh : Cohomology T_U.obj 1 ≃ₗ[R] Q := cohomologyBaseLinearEquivOfIso R eTU 1
  have := hfinT; have := hprojT; have : Module.Flat R (Cohomology T_U.obj 1) := Module.Flat.of_projective
  have : Module.Finite R Q := Module.Finite.equiv eCoh
  have : Module.Projective R Q := Module.Projective.of_equiv eCoh
  have : Module.Flat R Q := Module.Flat.of_projective
  have hrkQ : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) Q p = g := fun p ↦ by
    rw [Module.rankAtStalk_eq (M := Q) p,
      ← (LinearEquiv.baseChange R p.asIdeal.ResidueField _ _ eCoh).finrank_eq,
      ← Module.rankAtStalk_eq (M := Cohomology T_U.obj 1) p, hrkT p]
  refine bijective_of_residueField_baseChange_injective_proj (polLieChern R A_U M_U)
    (fun p ↦ (hrkP p).trans (hrkQ p).symm) fun p ↦ ?_
  let K := p.asIdeal.ResidueField
  let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let A_Kp := A_U.baseChange fp
  let gpb : A_Kp.toScheme ⟶ A_U.toScheme := pullback.fst A_U.toOver.hom fp
  let _ : A_Kp.toScheme.Over (Spec (.of K)) := ⟨A_Kp.toOver.hom⟩
  let _ : Module K (Cohomology (SheafOfModules.unit A_Kp.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A_Kp.toScheme _ 1
  have : CompactSpace A_U.toScheme := QuasiCompact.compactSpace_of_compactSpace A_U.toOver.hom
  have : IsSeparated (A_U.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A_U.toOver.hom)
  have : CompactSpace A_Kp.toScheme := QuasiCompact.compactSpace_of_compactSpace A_Kp.toOver.hom
  have : IsSeparated (A_Kp.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated A_Kp.toOver.hom)
  let H_A : IsPullback gpb (A_Kp.toScheme ↘ Spec (.of K)) A_U.toOver.hom fp :=
    IsPullback.of_hasPullback A_U.toOver.hom fp
  have hbc := polLieChern_baseChange R K A_U g M_U
  have hpol_K : PolFiberInjective A_U M_U := fun L _ x' y' hy' hiso' ↦
    polFiberInjective_transport A M hpol U.2.fromSpec (dualNumberPoint L x') (x' ≫ U.2.fromSpec)
      (Category.assoc _ x' U.2.fromSpec) y' hy' hiso'
  intro z₁ z₂ hz
  apply (lieAlgBaseChangeEquiv R K A_U g).injective
  apply polLieChern_injective_field A_U M_U hpol_K K fp
  have hz' := congrArg (cechPullbackBaseChange R K gpb H_A 1) hz
  have h1 := LinearMap.congr_fun hbc z₁; have h2 := LinearMap.congr_fun hbc z₂
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
  exact h1.symm.trans (hz'.trans h2)

end AffineBijectivity

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
