module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
import Mathlib.Tactic.Lemma

/-!
# Local Descent Helpers for `globalHodgeLineMapIso` (`HodgeMapIsoAux`)

Provides:
1. `invertiblePullback_right_unitality`, `invertiblePullback_left_unitality`,
   `invertiblePullback_assoc` for `InvertibleSheaf.pullback`.
2. `hodgeLineMapIso_square_comm`: square-commutativity of `hodgeLineMapIso` over affine morphisms.
3. `baseChangeSquareLift` & `localGlobalHodgeMapIso` with `_pull_comm` and `_inv_pull_comm` for
   fpqc gluing via `EtaleHodgeIsoGlue.glueInvertibleHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section InvertiblePullbackCoh

private lemma eqToHom_obj_hom {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} (h : L₁ = L₂) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

/-- Unitality of `InvertibleSheaf.pullbackComp` on the right (`u ≫ 𝟙`). -/
lemma invertiblePullback_right_unitality {X Y : Scheme.{0}} (u : X ⟶ Y) (L : InvertibleSheaf Y) :
    (InvertibleSheaf.pullbackComp u (𝟙 Y)).inv.app L ≫
        (InvertibleSheaf.pullback u).map ((InvertibleSheaf.pullbackId Y).hom.app L) =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj L) (Category.comp_id u)) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, InvertibleSheaf.pullbackId_hom_app_hom, Functor.map_comp,
    eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_obj_hom]
  rw [Scheme.Modules.pseudofunctor_left_unitality_app_assoc u L.obj]
  simp only [eqToHom_trans]

/-- Unitality of `InvertibleSheaf.pullbackComp` on the left (`𝟙 ≫ u`). -/
lemma invertiblePullback_left_unitality {X Y : Scheme.{0}} (u : X ⟶ Y) (L : InvertibleSheaf Y) :
    (InvertibleSheaf.pullbackComp (𝟙 X) u).inv.app L ≫
        (InvertibleSheaf.pullbackId X).hom.app ((InvertibleSheaf.pullback u).obj L) =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj L) (Category.id_comp u)) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullbackId_hom_app_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_obj_hom]
  have hnat := (Scheme.Modules.pullbackId X).hom.naturality
    (eqToHom (InvertibleSheaf.pullback_obj_obj u L).symm)
  dsimp only [Functor.id_map] at hnat
  rw [eqToHom_map] at hnat
  rw [hnat, Scheme.Modules.pseudofunctor_right_unitality_app_assoc u L.obj]
  simp only [eqToHom_trans]

/-- Associativity of `InvertibleSheaf.pullbackComp`. -/
lemma invertiblePullback_assoc {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (L : InvertibleSheaf W) :
    (InvertibleSheaf.pullbackComp f g).inv.app ((InvertibleSheaf.pullback h).obj L) ≫
        (InvertibleSheaf.pullback f).map ((InvertibleSheaf.pullbackComp g h).hom.app L) =
      (InvertibleSheaf.pullbackComp (f ≫ g) h).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (Category.assoc f g h)) ≫
        (InvertibleSheaf.pullbackComp f (g ≫ h)).inv.app L := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullbackComp_hom_app_hom, InvertibleSheaf.pullback_map, eqToHom_obj_hom,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
  have hnat := (Scheme.Modules.pullbackComp f g).inv.naturality
    (eqToHom (InvertibleSheaf.pullback_obj_obj h L))
  dsimp only [Functor.comp_map] at hnat
  rw [eqToHom_map, eqToHom_map, eqToHom_map] at hnat
  rw [← reassoc_of% hnat]
  simp only [eqToHom_trans_assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc f g h L.obj]
  simp only [eqToHom_trans]

end InvertiblePullbackCoh

section LocalSquareComm

lemma hodgeLineMapIso_eq_base {R S : Type} [CommRing R] [CommRing S]
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {φ₁ φ₂ : Spec (.of S) ⟶ Spec (.of R)} (hφ : φ₁ = φ₂)
    {p₁ p₂ : B.toScheme ⟶ A.toScheme} (hp : p₁ = p₂)
    (H₁ : IsPullback p₁ B.toOver.hom A.toOver.hom φ₁)
    (H₂ : IsPullback p₂ B.toOver.hom A.toOver.hom φ₂)
    (hz₁ : B.zeroSection ≫ p₁ = φ₁ ≫ A.zeroSection)
    (hz₂ : B.zeroSection ≫ p₂ = φ₂ ≫ A.zeroSection) :
    (hodgeLineMapIso g φ₁ p₁ H₁ hz₁).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (hodgeLine R A g)) hφ) ≫
        (hodgeLineMapIso g φ₂ p₂ H₂ hz₂).hom := by
  subst hφ; subst hp; simp

/-- Commutativity of `hodgeLineMapIso` across any commutative square of abelian schemes over
`u : Spec R₂ ⟶ Spec R₁`. -/
lemma hodgeLineMapIso_square_comm {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    {A₁ B₁ : AbelianScheme (Spec (.of R₁))} {A₂ B₂ : AbelianScheme (Spec (.of R₂))} (g : ℕ)
    [SmoothOfRelativeDimension g A₁.toOver.hom] [SmoothOfRelativeDimension g B₁.toOver.hom]
    [SmoothOfRelativeDimension g A₂.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (u : Spec (.of R₂) ⟶ Spec (.of R₁))
    (q₁ : B₁.toScheme ⟶ A₁.toScheme) (q₂ : B₂.toScheme ⟶ A₂.toScheme)
    (lA : A₂.toScheme ⟶ A₁.toScheme) (lB : B₂.toScheme ⟶ B₁.toScheme)
    (Hq₁ : IsPullback q₁ B₁.toOver.hom A₁.toOver.hom (𝟙 _))
    (Hq₂ : IsPullback q₂ B₂.toOver.hom A₂.toOver.hom (𝟙 _))
    (HlA : IsPullback lA A₂.toOver.hom A₁.toOver.hom u)
    (HlB : IsPullback lB B₂.toOver.hom B₁.toOver.hom u)
    (hzq₁ : B₁.zeroSection ≫ q₁ = 𝟙 _ ≫ A₁.zeroSection)
    (hzq₂ : B₂.zeroSection ≫ q₂ = 𝟙 _ ≫ A₂.zeroSection)
    (hzlA : A₂.zeroSection ≫ lA = u ≫ A₁.zeroSection)
    (hzlB : B₂.zeroSection ≫ lB = u ≫ B₁.zeroSection)
    (hsq : lB ≫ q₁ = q₂ ≫ lA) :
    (InvertibleSheaf.pullback u).map
        ((InvertibleSheaf.pullbackId (Spec (.of R₁))).inv.app (hodgeLine R₁ A₁ g) ≫
          (hodgeLineMapIso g (𝟙 _) q₁ Hq₁ hzq₁).hom) ≫
        (hodgeLineMapIso g u lB HlB hzlB).hom =
      (hodgeLineMapIso g u lA HlA hzlA).hom ≫
        (InvertibleSheaf.pullbackId (Spec (.of R₂))).inv.app (hodgeLine R₂ A₂ g) ≫
        (hodgeLineMapIso g (𝟙 _) q₂ Hq₂ hzq₂).hom := by
  have H_lhs : IsPullback (lB ≫ q₁) B₂.toOver.hom A₁.toOver.hom (u ≫ 𝟙 _) :=
    HlB.paste_horiz Hq₁
  have H_rhs : IsPullback (q₂ ≫ lA) B₂.toOver.hom A₁.toOver.hom (𝟙 _ ≫ u) :=
    Hq₂.paste_horiz HlA
  have hz_lhs : B₂.zeroSection ≫ (lB ≫ q₁) = (u ≫ 𝟙 _) ≫ A₁.zeroSection := by
    rw [← Category.assoc, hzlB, Category.assoc, hzq₁, ← Category.assoc]
  have hz_rhs : B₂.zeroSection ≫ (q₂ ≫ lA) = (𝟙 _ ≫ u) ≫ A₁.zeroSection := by
    rw [← Category.assoc, hzq₂, Category.assoc, hzlA, ← Category.assoc]
  have h1 := hodgeLineMapIso_comp g (𝟙 _) u q₁ lB Hq₁ HlB H_lhs hzq₁ hzlB hz_lhs
  have h2 := hodgeLineMapIso_comp g u (𝟙 _) lA q₂ HlA Hq₂ H_rhs hzlA hzq₂ hz_rhs
  have heq := hodgeLineMapIso_eq_base g ((Category.comp_id u).trans (Category.id_comp u).symm)
    hsq H_lhs H_rhs hz_lhs hz_rhs
  rw [h1, h2] at heq
  have hL : (InvertibleSheaf.pullback u).map
      ((InvertibleSheaf.pullbackId (Spec (.of R₁))).inv.app (hodgeLine R₁ A₁ g)) =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (hodgeLine R₁ A₁ g))
        (Category.comp_id u).symm) ≫
      (InvertibleSheaf.pullbackComp u (𝟙 _)).inv.app (hodgeLine R₁ A₁ g) := by
    rw [← cancel_epi (eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (hodgeLine R₁ A₁ g))
        (Category.comp_id u))), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← invertiblePullback_right_unitality u (hodgeLine R₁ A₁ g), Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hR : (InvertibleSheaf.pullbackComp (𝟙 _) u).inv.app (hodgeLine R₁ A₁ g) ≫
      (InvertibleSheaf.pullback (𝟙 _)).map (hodgeLineMapIso g u lA HlA hzlA).hom =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (hodgeLine R₁ A₁ g))
        (Category.id_comp u)) ≫
      (hodgeLineMapIso g u lA HlA hzlA).hom ≫
      (InvertibleSheaf.pullbackId (Spec (.of R₂))).inv.app (hodgeLine R₂ A₂ g) := by
    have hnat := (InvertibleSheaf.pullbackId (Spec (.of R₂))).hom.naturality
      (hodgeLineMapIso g u lA HlA hzlA).hom
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    rw [← cancel_mono ((InvertibleSheaf.pullbackId (Spec (.of R₂))).hom.app (hodgeLine R₂ A₂ g))]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id, hnat]
    rw [← Category.assoc, invertiblePullback_left_unitality u (hodgeLine R₁ A₁ g)]
  rw [Functor.map_comp, Category.assoc, hL, Category.assoc, heq, reassoc_of% hR,
    eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end LocalSquareComm

section LocalGlobalHodgeMap

abbrev bcFst {S T : Scheme.{0}} (A : AbelianScheme S) (p : T ⟶ S) :
    (A.baseChange p).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom p
abbrev bcSnd {S T : Scheme.{0}} (A : AbelianScheme S) (p : T ⟶ S) :
    (A.baseChange p).toScheme ⟶ T := pullback.snd A.toOver.hom p
lemma bc_hom_ext {S T X : Scheme.{0}} {A : AbelianScheme S} {p : T ⟶ S}
    {f g : X ⟶ (A.baseChange p).toScheme}
    (h1 : f ≫ bcFst A p = g ≫ bcFst A p) (h2 : f ≫ bcSnd A p = g ≫ bcSnd A p) : f = g :=
  pullback.hom_ext h1 h2
lemma zeroSection_bcFst {S T : Scheme.{0}} (A : AbelianScheme S) (p : T ⟶ S) :
    (A.baseChange p).zeroSection ≫ bcFst A p = p ≫ A.zeroSection := by
  rw [AbelianScheme.zeroSection_baseChange]; exact pullback.lift_fst _ _ _
lemma zeroSection_bcSnd {S T : Scheme.{0}} (A : AbelianScheme S) (p : T ⟶ S) :
    (A.baseChange p).zeroSection ≫ bcSnd A p = 𝟙 T := by
  rw [AbelianScheme.zeroSection_baseChange]; exact pullback.lift_snd _ _ _

/-- Base-change lift of a cartesian square `q : B.toScheme ⟶ A.toScheme` over `f : S' ⟶ S` to an
affine point `p : Spec (.of R) ⟶ S'`. -/
def baseChangeSquareLift {S S' : Scheme.{0}} {A : AbelianScheme S} {B : AbelianScheme S'}
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    (B.baseChange p).toScheme ⟶ (A.baseChange (p ≫ f)).toScheme :=
  show pullback B.toOver.hom p ⟶ pullback A.toOver.hom (p ≫ f) from
    pullback.lift (pullback.fst B.toOver.hom p ≫ q) (pullback.snd B.toOver.hom p)
      (by rw [Category.assoc, H.w, ← Category.assoc, pullback.condition, Category.assoc])

lemma baseChangeSquareLift_fst {S S' : Scheme.{0}} {A : AbelianScheme S} {B : AbelianScheme S'}
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    baseChangeSquareLift f q H p ≫ bcFst A (p ≫ f) = bcFst B p ≫ q :=
  pullback.lift_fst _ _ _

lemma baseChangeSquareLift_snd {S S' : Scheme.{0}} {A : AbelianScheme S} {B : AbelianScheme S'}
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    baseChangeSquareLift f q H p ≫ bcSnd A (p ≫ f) = bcSnd B p :=
  pullback.lift_snd _ _ _

lemma baseChangeLift_fst' {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S) (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S)
    (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂) :
    baseChangeLift A p₁ p₂ φ hφ ≫ bcFst A p₁ = bcFst A p₂ :=
  pullback.lift_fst _ _ _

lemma baseChangeLift_snd' {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S) (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S)
    (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂) :
    baseChangeLift A p₁ p₂ φ hφ ≫ bcSnd A p₁ = bcSnd A p₂ ≫ φ :=
  pullback.lift_snd _ _ _

lemma isPullback_baseChangeSquareLift {S S' : Scheme.{0}} {A : AbelianScheme S}
    {B : AbelianScheme S'} (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    IsPullback (baseChangeSquareLift f q H p) (B.baseChange p).toOver.hom
      (A.baseChange (p ≫ f)).toOver.hom (𝟙 (Spec (.of R))) := by
  have houter : IsPullback (bcFst B p ≫ q) (B.baseChange p).toOver.hom
      A.toOver.hom (p ≫ f) :=
    (IsPullback.of_hasPullback B.toOver.hom p).paste_horiz H
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback A.toOver.hom (p ≫ f))
  · exact houter.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans ((baseChangeSquareLift_fst f q H p).symm.trans (Category.id_comp _).symm))
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp) (by simp)
  · exact (baseChangeSquareLift_snd f q H p).trans (Category.comp_id _).symm

lemma zeroSection_baseChangeSquareLift {S S' : Scheme.{0}} {A : AbelianScheme S}
    {B : AbelianScheme S'} (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    (hz : B.zeroSection ≫ q = f ≫ A.zeroSection)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    (B.baseChange p).zeroSection ≫ baseChangeSquareLift f q H p =
      𝟙 (Spec (.of R)) ≫ (A.baseChange (p ≫ f)).zeroSection := by
  rw [Category.id_comp]
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, baseChangeSquareLift_fst, ← Category.assoc, zeroSection_bcFst,
      Category.assoc, hz, ← Category.assoc, zeroSection_bcFst]
  · rw [Category.assoc, baseChangeSquareLift_snd, zeroSection_bcSnd, zeroSection_bcSnd]

/-- Affine-local Hodge-line comparison over `p : Spec (.of R) ⟶ S'` for a cartesian square `q`
over `f : S' ⟶ S`. -/
def localGlobalHodgeMapIso {S S' : Scheme.{0}} {A : AbelianScheme S} {B : AbelianScheme S'} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    (hz : B.zeroSection ≫ q = f ≫ A.zeroSection)
    (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S') :
    (InvertibleSheaf.pullback p).obj ((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)) ≅
      (InvertibleSheaf.pullback p).obj (globalHodgeLine S' B g) :=
  letI := smooth_baseChange A g (p ≫ f)
  letI := smooth_baseChange B g p
  (InvertibleSheaf.pullbackComp p f).app (globalHodgeLine S A g) ≪≫
    globalHodgeLinePullbackIso S A g R (p ≫ f) ≪≫
    (InvertibleSheaf.pullbackId (Spec (.of R))).symm.app (hodgeLine R (A.baseChange (p ≫ f)) g) ≪≫
    hodgeLineMapIso g (𝟙 _) (baseChangeSquareLift f q H p)
      (isPullback_baseChangeSquareLift f q H p)
      (zeroSection_baseChangeSquareLift f q H hz p) ≪≫
    (globalHodgeLinePullbackIso S' B g R p).symm

lemma localGlobalHodgeMapIso_pull_comm {S S' : Scheme.{0}} {A : AbelianScheme S}
    {B : AbelianScheme S'} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    (hz : B.zeroSection ≫ q = f ≫ A.zeroSection)
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S') (u : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    (InvertibleSheaf.pullback u).map (localGlobalHodgeMapIso g f q H hz R₁ p₁).hom =
      (InvertibleSheaf.pullbackComp u p₁).hom.app
          ((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)) ≫
        (localGlobalHodgeMapIso g f q H hz R₂ (u ≫ p₁)).hom ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S' B g) := by
  have := smooth_baseChange A g (p₁ ≫ f)
  have := smooth_baseChange A g ((u ≫ p₁) ≫ f)
  have := smooth_baseChange A g (u ≫ p₁ ≫ f)
  have := smooth_baseChange B g p₁
  have := smooth_baseChange B g (u ≫ p₁)
  have hsq : baseChangeLift B p₁ (u ≫ p₁) u rfl ≫ baseChangeSquareLift f q H p₁ =
      baseChangeSquareLift f q H (u ≫ p₁) ≫
        baseChangeLift A (p₁ ≫ f) ((u ≫ p₁) ≫ f) u (Category.assoc u p₁ f).symm := by
    refine bc_hom_ext ?_ ?_
    · rw [Category.assoc, baseChangeSquareLift_fst, ← Category.assoc, baseChangeLift_fst',
        Category.assoc, baseChangeLift_fst', baseChangeSquareLift_fst]
    · rw [Category.assoc, baseChangeSquareLift_snd, baseChangeLift_snd', Category.assoc,
        baseChangeLift_snd', ← Category.assoc, baseChangeSquareLift_snd]
  have hSq := hodgeLineMapIso_square_comm g u
    (baseChangeSquareLift f q H p₁) (baseChangeSquareLift f q H (u ≫ p₁))
    (baseChangeLift A (p₁ ≫ f) ((u ≫ p₁) ≫ f) u (Category.assoc u p₁ f).symm)
    (baseChangeLift B p₁ (u ≫ p₁) u rfl)
    (isPullback_baseChangeSquareLift f q H p₁)
    (isPullback_baseChangeSquareLift f q H (u ≫ p₁))
    (isPullback_baseChangeLift A (p₁ ≫ f) ((u ≫ p₁) ≫ f) u (Category.assoc u p₁ f).symm)
    (isPullback_baseChangeLift B p₁ (u ≫ p₁) u rfl)
    (zeroSection_baseChangeSquareLift f q H hz p₁)
    (zeroSection_baseChangeSquareLift f q H hz (u ≫ p₁))
    (zeroSection_baseChangeLift A (p₁ ≫ f) ((u ≫ p₁) ≫ f) u (Category.assoc u p₁ f).symm)
    (zeroSection_baseChangeLift B p₁ (u ≫ p₁) u rfl) hsq
  have hPB_B : (InvertibleSheaf.pullback u).map (globalHodgeLinePullbackIso S' B g R₁ p₁).inv =
      (hodgeLinePullbackIso B g p₁ (u ≫ p₁) u rfl).hom ≫
        (globalHodgeLinePullbackIso S' B g R₂ (u ≫ p₁)).inv ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S' B g) := by
    rw [← cancel_epi ((InvertibleSheaf.pullback u).map (globalHodgeLinePullbackIso S' B g R₁ p₁).hom),
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      ← cancel_mono ((InvertibleSheaf.pullbackComp u p₁).hom.app (globalHodgeLine S' B g))]
    simp only [Category.id_comp, Category.assoc]
    have hcomp := globalHodgeLinePullbackIso_comp S' B g p₁ u
    rw [← cancel_epi ((InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S' B g))]
    simp only [← Category.assoc] at hcomp ⊢
    rw [← hcomp]; simp
  have hPB_A : (InvertibleSheaf.pullback u).map (globalHodgeLinePullbackIso S A g R₁ (p₁ ≫ f)).hom ≫
      (hodgeLinePullbackIso A g (p₁ ≫ f) ((u ≫ p₁) ≫ f) u (Category.assoc u p₁ f).symm).hom =
      (InvertibleSheaf.pullbackComp u (p₁ ≫ f)).hom.app (globalHodgeLine S A g) ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g))
          (Category.assoc u p₁ f).symm) ≫
        (globalHodgeLinePullbackIso S A g R₂ ((u ≫ p₁) ≫ f)).hom := by
    have hcomp := globalHodgeLinePullbackIso_comp S A g (p₁ ≫ f) u
    have hcongr : ∀ {q₁ q₂ : Spec (.of R₂) ⟶ S} (hq : q₁ = q₂)
        (hu₁ : u ≫ (p₁ ≫ f) = q₁) (hu₂ : u ≫ (p₁ ≫ f) = q₂),
        have := smooth_baseChange A g q₁; have := smooth_baseChange A g q₂
        (hodgeLinePullbackIso A g (p₁ ≫ f) q₂ u hu₂).hom ≫
            (globalHodgeLinePullbackIso S A g R₂ q₂).inv =
          (hodgeLinePullbackIso A g (p₁ ≫ f) q₁ u hu₁).hom ≫
            (globalHodgeLinePullbackIso S A g R₂ q₁).inv ≫
            eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g)) hq) := by
      intro q₁ q₂ hq _ _; subst hq; have := smooth_baseChange A g q₁; simp
    have h2 := hcongr (Category.assoc u p₁ f).symm rfl (Category.assoc u p₁ f).symm
    rw [← cancel_mono (globalHodgeLinePullbackIso S A g R₂ ((u ≫ p₁) ≫ f)).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h2, ← Category.assoc ((InvertibleSheaf.pullback u).map _),
      ← cancel_epi ((InvertibleSheaf.pullbackComp u (p₁ ≫ f)).inv.app (globalHodgeLine S A g))]
    simp only [← Category.assoc] at hcomp ⊢
    rw [← hcomp, Iso.hom_inv_id, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hL_assoc : (InvertibleSheaf.pullback u).map
      ((InvertibleSheaf.pullbackComp p₁ f).hom.app (globalHodgeLine S A g)) =
      (InvertibleSheaf.pullbackComp u p₁).hom.app
          ((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)) ≫
        (InvertibleSheaf.pullbackComp (u ≫ p₁) f).hom.app (globalHodgeLine S A g) ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g))
          (Category.assoc u p₁ f)) ≫
        (InvertibleSheaf.pullbackComp u (p₁ ≫ f)).inv.app (globalHodgeLine S A g) := by
    rw [← cancel_epi ((InvertibleSheaf.pullbackComp u p₁).inv.app
      ((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g))), Iso.inv_hom_id_app_assoc]
    exact invertiblePullback_assoc u p₁ f (globalHodgeLine S A g)
  dsimp only [localGlobalHodgeMapIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [hPB_B]
  slice_lhs 3 5 => rw [← Functor.map_comp_assoc]; exact hSq
  simp only [Category.assoc]
  slice_lhs 2 3 => exact hPB_A
  rw [hL_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

lemma localGlobalHodgeMapIso_inv_pull_comm {S S' : Scheme.{0}} {A : AbelianScheme S}
    {B : AbelianScheme S'} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    (hz : B.zeroSection ≫ q = f ≫ A.zeroSection)
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S') (u : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    (InvertibleSheaf.pullback u).map (localGlobalHodgeMapIso g f q H hz R₁ p₁).inv =
      (InvertibleSheaf.pullbackComp u p₁).hom.app (globalHodgeLine S' B g) ≫
        (localGlobalHodgeMapIso g f q H hz R₂ (u ≫ p₁)).inv ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app
          ((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)) := by
  rw [← cancel_epi ((InvertibleSheaf.pullback u).map (localGlobalHodgeMapIso g f q H hz R₁ p₁).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    localGlobalHodgeMapIso_pull_comm]
  simp only [Category.assoc]
  slice_rhs 3 4 => rw [Iso.inv_hom_id_app]
  simp only [Category.id_comp]
  slice_rhs 2 3 => rw [Iso.hom_inv_id]
  simp only [Category.id_comp]
  rw [Iso.hom_inv_id_app]; rfl

end LocalGlobalHodgeMap

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
