module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeMapIsoAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoGlue
import Mathlib.Tactic.Lemma

/-!
# Global Functorial Pullback Isomorphism `globalHodgeLineMapIso` & Étale Identification

Glues `localGlobalHodgeMapIso` via `EtaleHodgeIsoGlue.glueInvertibleHom` into
`globalHodgeLineMapIso g f q H hz : (InvertibleSheaf.pullback f).obj (globalHodgeLine S A g) ≅ globalHodgeLine S' B g`,
proves `_pullback_spec`, `_congr`, `_id`, `_comp`, and identifies the `f = 𝟙 S` case with
`hodgeIso_of_etaleIsog` (`hodgeLineMapIso_id_eq_hodgeLineEtaleIso`,
`globalHodgeLineMapIso_id_eq_hodgeIso_of_etaleIsog`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section GlobalMapIso

/-- Canonical functorial Hodge-line isomorphism
`(InvertibleSheaf.pullback f).obj (globalHodgeLine S A g) ≅ globalHodgeLine S' B g`
associated to any cartesian square `q : B.toScheme ⟶ A.toScheme` over `f : S' ⟶ S` preserving
zero sections. -/
def globalHodgeLineMapIso {S S' : Scheme.{0}} {A : AbelianScheme S} {B : AbelianScheme S'} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    (hz : B.zeroSection ≫ q = f ≫ A.zeroSection) :
    (InvertibleSheaf.pullback f).obj (globalHodgeLine S A g) ≅ globalHodgeLine S' B g where
  hom := glueInvertibleHom
    (fun R p ↦ (localGlobalHodgeMapIso g f q H hz R p).hom)
    (fun p₁ u ↦ localGlobalHodgeMapIso_pull_comm g f q H hz p₁ u)
  inv := glueInvertibleHom
    (fun R p ↦ (localGlobalHodgeMapIso g f q H hz R p).inv)
    (fun p₁ u ↦ localGlobalHodgeMapIso_inv_pull_comm g f q H hz p₁ u)
  hom_inv_id := by
    apply invertible_hom_ext_spec; intro R _ p
    rw [Functor.map_comp, CategoryTheory.Functor.map_id,
      glueInvertibleHom_pullback_spec _ _ (.of R) p,
      glueInvertibleHom_pullback_spec _ _ (.of R) p]
    exact Iso.hom_inv_id _
  inv_hom_id := by
    apply invertible_hom_ext_spec; intro R _ p
    rw [Functor.map_comp, CategoryTheory.Functor.map_id,
      glueInvertibleHom_pullback_spec _ _ (.of R) p,
      glueInvertibleHom_pullback_spec _ _ (.of R) p]
    exact Iso.inv_hom_id _

lemma globalHodgeLineMapIso_pullback_spec {S S' : Scheme.{0}} {A : AbelianScheme S}
    {B : AbelianScheme S'} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (f : S' ⟶ S) (q : B.toScheme ⟶ A.toScheme)
    (H : IsPullback q B.toOver.hom A.toOver.hom f)
    (hz : B.zeroSection ≫ q = f ≫ A.zeroSection)
    (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S') :
    (InvertibleSheaf.pullback p).map (globalHodgeLineMapIso g f q H hz).hom =
      (localGlobalHodgeMapIso g f q H hz R p).hom :=
  glueInvertibleHom_pullback_spec
    (fun R p ↦ (localGlobalHodgeMapIso g f q H hz R p).hom)
    (fun p₁ u ↦ localGlobalHodgeMapIso_pull_comm g f q H hz p₁ u) (.of R) p

lemma globalHodgeLineMapIso_congr {S S' : Scheme.{0}} {A : AbelianScheme S}
    {B : AbelianScheme S'} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {f₁ f₂ : S' ⟶ S} (hf : f₁ = f₂) {q₁ q₂ : B.toScheme ⟶ A.toScheme} (hq : q₁ = q₂)
    (H₁ : IsPullback q₁ B.toOver.hom A.toOver.hom f₁)
    (H₂ : IsPullback q₂ B.toOver.hom A.toOver.hom f₂)
    (hz₁ : B.zeroSection ≫ q₁ = f₁ ≫ A.zeroSection)
    (hz₂ : B.zeroSection ≫ q₂ = f₂ ≫ A.zeroSection) :
    (globalHodgeLineMapIso g f₁ q₁ H₁ hz₁).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g)) hf) ≫
        (globalHodgeLineMapIso g f₂ q₂ H₂ hz₂).hom := by
  subst hf; subst hq; simp

lemma globalHodgeLineMapIso_id {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    (H : IsPullback (𝟙 A.toScheme) A.toOver.hom A.toOver.hom (𝟙 S))
    (hz : A.zeroSection ≫ 𝟙 A.toScheme = 𝟙 S ≫ A.zeroSection) :
    (globalHodgeLineMapIso g (𝟙 S) (𝟙 A.toScheme) H hz).hom =
      (InvertibleSheaf.pullbackId S).hom.app (globalHodgeLine S A g) := by
  apply invertible_hom_ext_spec; intro R _ p
  rw [globalHodgeLineMapIso_pullback_spec]
  have := smooth_baseChange A g p; have := smooth_baseChange A g (p ≫ 𝟙 S)
  have hid_eq : ∀ {q₁ q₂ : Spec (.of R) ⟶ S} (hq : q₁ = q₂)
      (ql : (A.baseChange q₁).toScheme ⟶ (A.baseChange q₂).toScheme)
      (Hl : IsPullback ql (A.baseChange q₁).toOver.hom (A.baseChange q₂).toOver.hom (𝟙 _))
      (hzl : (A.baseChange q₁).zeroSection ≫ ql = 𝟙 _ ≫ (A.baseChange q₂).zeroSection),
      ql = eqToHom (congrArg (fun k ↦ (A.baseChange k).toScheme) hq) →
      have := smooth_baseChange A g q₁; have := smooth_baseChange A g q₂
      (globalHodgeLinePullbackIso S A g R q₂).hom ≫
          (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A.baseChange q₂) g) ≫
          (hodgeLineMapIso g (𝟙 _) ql Hl hzl).hom ≫
          (globalHodgeLinePullbackIso S A g R q₁).inv =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g)) hq.symm) := by
    intro q₁ q₂ hq ql Hl hzl hql; subst hq
    simp only [eqToHom_refl] at hql; subst hql
    have := smooth_baseChange A g q₁
    dsimp only
    rw [hodgeLineMapIso_id g Hl hzl, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id]; simp
  have hql : baseChangeSquareLift (𝟙 S) (𝟙 A.toScheme) H p =
      eqToHom (congrArg (fun k ↦ (A.baseChange k).toScheme) (Category.comp_id p).symm) := by
    have h0 : ∀ {q₁ q₂ : Spec (.of R) ⟶ S} (hq : q₁ = q₂),
        pullback.lift (pullback.fst A.toOver.hom q₁ ≫ 𝟙 A.toScheme) (pullback.snd A.toOver.hom q₁)
          (by rw [Category.comp_id, pullback.condition, hq]) =
          eqToHom (congrArg (fun k ↦ pullback A.toOver.hom k) hq) := by
      intro q₁ q₂ hq; subst hq; apply pullback.hom_ext <;> simp
    exact h0 (Category.comp_id p).symm
  dsimp only [localGlobalHodgeMapIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  rw [hid_eq (Category.comp_id p).symm (baseChangeSquareLift (𝟙 S) (𝟙 A.toScheme) H p)
      (isPullback_baseChangeSquareLift (𝟙 S) (𝟙 A.toScheme) H p)
      (zeroSection_baseChangeSquareLift (𝟙 S) (𝟙 A.toScheme) H hz p) hql]
  rw [← cancel_epi ((InvertibleSheaf.pullbackComp p (𝟙 S)).inv.app (globalHodgeLine S A g)),
    Iso.inv_hom_id_app_assoc, invertiblePullback_right_unitality p (globalHodgeLine S A g)]

lemma globalHodgeLineMapIso_comp {S₀ S₁ S₂ : Scheme.{0}}
    {A₀ : AbelianScheme S₀} {A₁ : AbelianScheme S₁} {A₂ : AbelianScheme S₂} (g : ℕ)
    [SmoothOfRelativeDimension g A₀.toOver.hom] [SmoothOfRelativeDimension g A₁.toOver.hom]
    [SmoothOfRelativeDimension g A₂.toOver.hom]
    (f₁ : S₁ ⟶ S₀) (f₂ : S₂ ⟶ S₁) (q₁ : A₁.toScheme ⟶ A₀.toScheme) (q₂ : A₂.toScheme ⟶ A₁.toScheme)
    (H₁ : IsPullback q₁ A₁.toOver.hom A₀.toOver.hom f₁)
    (H₂ : IsPullback q₂ A₂.toOver.hom A₁.toOver.hom f₂)
    (H₁₂ : IsPullback (q₂ ≫ q₁) A₂.toOver.hom A₀.toOver.hom (f₂ ≫ f₁))
    (hz₁ : A₁.zeroSection ≫ q₁ = f₁ ≫ A₀.zeroSection)
    (hz₂ : A₂.zeroSection ≫ q₂ = f₂ ≫ A₁.zeroSection)
    (hz₁₂ : A₂.zeroSection ≫ (q₂ ≫ q₁) = (f₂ ≫ f₁) ≫ A₀.zeroSection) :
    (globalHodgeLineMapIso g (f₂ ≫ f₁) (q₂ ≫ q₁) H₁₂ hz₁₂).hom =
      (InvertibleSheaf.pullbackComp f₂ f₁).inv.app (globalHodgeLine S₀ A₀ g) ≫
        (InvertibleSheaf.pullback f₂).map (globalHodgeLineMapIso g f₁ q₁ H₁ hz₁).hom ≫
        (globalHodgeLineMapIso g f₂ q₂ H₂ hz₂).hom := by
  apply invertible_hom_ext_spec; intro R _ p
  rw [Functor.map_comp, Functor.map_comp, globalHodgeLineMapIso_pullback_spec,
    globalHodgeLineMapIso_pullback_spec]
  have := smooth_baseChange A₀ g (p ≫ f₂ ≫ f₁)
  have := smooth_baseChange A₀ g ((p ≫ f₂) ≫ f₁)
  have := smooth_baseChange A₁ g (p ≫ f₂)
  have := smooth_baseChange A₂ g p
  have hmap₁ : (InvertibleSheaf.pullback p).map
      ((InvertibleSheaf.pullback f₂).map (globalHodgeLineMapIso g f₁ q₁ H₁ hz₁).hom) =
      (InvertibleSheaf.pullbackComp p f₂).hom.app
          ((InvertibleSheaf.pullback f₁).obj (globalHodgeLine S₀ A₀ g)) ≫
        (localGlobalHodgeMapIso g f₁ q₁ H₁ hz₁ R (p ≫ f₂)).hom ≫
        (InvertibleSheaf.pullbackComp p f₂).inv.app (globalHodgeLine S₁ A₁ g) := by
    have hnat := (InvertibleSheaf.pullbackComp p f₂).hom.naturality
      (globalHodgeLineMapIso g f₁ q₁ H₁ hz₁).hom
    dsimp only [Functor.comp_map] at hnat
    rw [← cancel_mono ((InvertibleSheaf.pullbackComp p f₂).hom.app (globalHodgeLine S₁ A₁ g)),
      Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hnat,
      globalHodgeLineMapIso_pullback_spec]
  rw [hmap₁]
  have hcomp_lift : ∀ {k₁ k₂ : Spec (.of R) ⟶ S₀} (hk : k₁ = k₂)
      (qL : (A₂.baseChange p).toScheme ⟶ (A₀.baseChange k₁).toScheme)
      (qR : (A₁.baseChange (p ≫ f₂)).toScheme ⟶ (A₀.baseChange k₂).toScheme)
      (HqL : IsPullback qL (A₂.baseChange p).toOver.hom (A₀.baseChange k₁).toOver.hom (𝟙 _))
      (HqR : IsPullback qR (A₁.baseChange (p ≫ f₂)).toOver.hom (A₀.baseChange k₂).toOver.hom (𝟙 _))
      (hzL : (A₂.baseChange p).zeroSection ≫ qL = 𝟙 _ ≫ (A₀.baseChange k₁).zeroSection)
      (hzR : (A₁.baseChange (p ≫ f₂)).zeroSection ≫ qR = 𝟙 _ ≫ (A₀.baseChange k₂).zeroSection),
      qL ≫ eqToHom (congrArg (fun k ↦ (A₀.baseChange k).toScheme) hk) =
        baseChangeSquareLift f₂ q₂ H₂ p ≫ qR →
      have := smooth_baseChange A₀ g k₁; have := smooth_baseChange A₀ g k₂
      (globalHodgeLinePullbackIso S₀ A₀ g R k₁).hom ≫
          (InvertibleSheaf.pullbackId _).inv.app (hodgeLine R (A₀.baseChange k₁) g) ≫
          (hodgeLineMapIso g (𝟙 _) qL HqL hzL).hom =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S₀ A₀ g)) hk) ≫
          (globalHodgeLinePullbackIso S₀ A₀ g R k₂).hom ≫
          (InvertibleSheaf.pullbackId _).inv.app (hodgeLine R (A₀.baseChange k₂) g) ≫
          (hodgeLineMapIso g (𝟙 _) qR HqR hzR).hom ≫
          (InvertibleSheaf.pullbackId _).inv.app (hodgeLine R (A₁.baseChange (p ≫ f₂)) g) ≫
          (hodgeLineMapIso g (𝟙 _) (baseChangeSquareLift f₂ q₂ H₂ p)
            (isPullback_baseChangeSquareLift f₂ q₂ H₂ p)
            (zeroSection_baseChangeSquareLift f₂ q₂ H₂ hz₂ p)).hom := by
    intro k₁ k₂ hk qL qR HqL HqR hzL hzR hqeq; subst hk
    have := smooth_baseChange A₀ g k₁
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hqeq ⊢
    congr 1
    have Hc := (isPullback_baseChangeSquareLift f₂ q₂ H₂ p).paste_horiz HqR
    have hzc : (A₂.baseChange p).zeroSection ≫ (baseChangeSquareLift f₂ q₂ H₂ p ≫ qR) =
        (𝟙 _ ≫ 𝟙 _) ≫ (A₀.baseChange k₁).zeroSection := by
      rw [← Category.assoc, zeroSection_baseChangeSquareLift f₂ q₂ H₂ hz₂ p, Category.assoc, hzR]
      simp
    have h2 := hodgeLineMapIso_comp g (𝟙 _) (𝟙 _) qR (baseChangeSquareLift f₂ q₂ H₂ p)
      HqR (isPullback_baseChangeSquareLift f₂ q₂ H₂ p) Hc hzR
      (zeroSection_baseChangeSquareLift f₂ q₂ H₂ hz₂ p) hzc
    have h1 := hodgeLineMapIso_eq_base g (Category.id_comp (𝟙 (Spec (.of R)))).symm hqeq
      HqL Hc hzL hzc
    rw [h1, h2]
    have hnat := (InvertibleSheaf.pullbackId (Spec (.of R))).inv.naturality
      (hodgeLineMapIso g (𝟙 _) qR HqR hzR).hom
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    have hinv_id : (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A₀.baseChange k₁) g) ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (hodgeLine R (A₀.baseChange k₁) g))
          (Category.id_comp (𝟙 _)).symm) ≫
        (InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app (hodgeLine R (A₀.baseChange k₁) g) =
        (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A₀.baseChange k₁) g) ≫
          (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app
            ((InvertibleSheaf.pullback (𝟙 _)).obj (hodgeLine R (A₀.baseChange k₁) g)) := by
      have hu := invertiblePullback_left_unitality (𝟙 (Spec (.of R))) (hodgeLine R (A₀.baseChange k₁) g)
      rw [← cancel_mono ((InvertibleSheaf.pullbackId (Spec (.of R))).hom.app
        ((InvertibleSheaf.pullback (𝟙 _)).obj (hodgeLine R (A₀.baseChange k₁) g)))]
      simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
      rw [hu, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [reassoc_of% hinv_id, reassoc_of% hnat]
  have hqeq : baseChangeSquareLift (f₂ ≫ f₁) (q₂ ≫ q₁) H₁₂ p ≫
      eqToHom (congrArg (fun k ↦ (A₀.baseChange k).toScheme) (Category.assoc p f₂ f₁).symm) =
      baseChangeSquareLift f₂ q₂ H₂ p ≫ baseChangeSquareLift f₁ q₁ H₁ (p ≫ f₂) := by
    have hfst : ∀ {k₁ k₂ : Spec (.of R) ⟶ S₀} (hk : k₁ = k₂),
        eqToHom (congrArg (fun k ↦ (A₀.baseChange k).toScheme) hk) ≫ bcFst A₀ k₂ =
          bcFst A₀ k₁ := by
      intro k₁ k₂ hk; subst hk; exact Category.id_comp _
    have hsnd : ∀ {k₁ k₂ : Spec (.of R) ⟶ S₀} (hk : k₁ = k₂),
        eqToHom (congrArg (fun k ↦ (A₀.baseChange k).toScheme) hk) ≫ bcSnd A₀ k₂ =
          bcSnd A₀ k₁ := by
      intro k₁ k₂ hk; subst hk; exact Category.id_comp _
    refine bc_hom_ext ?_ ?_
    · rw [Category.assoc, hfst (Category.assoc p f₂ f₁).symm, baseChangeSquareLift_fst,
        Category.assoc, baseChangeSquareLift_fst, ← Category.assoc (baseChangeSquareLift f₂ q₂ H₂ p),
        baseChangeSquareLift_fst, Category.assoc]
    · rw [Category.assoc, hsnd (Category.assoc p f₂ f₁).symm, baseChangeSquareLift_snd,
        Category.assoc, baseChangeSquareLift_snd, baseChangeSquareLift_snd]
  have hc := hcomp_lift (Category.assoc p f₂ f₁).symm
    (baseChangeSquareLift (f₂ ≫ f₁) (q₂ ≫ q₁) H₁₂ p) (baseChangeSquareLift f₁ q₁ H₁ (p ≫ f₂))
    (isPullback_baseChangeSquareLift (f₂ ≫ f₁) (q₂ ≫ q₁) H₁₂ p)
    (isPullback_baseChangeSquareLift f₁ q₁ H₁ (p ≫ f₂))
    (zeroSection_baseChangeSquareLift (f₂ ≫ f₁) (q₂ ≫ q₁) H₁₂ hz₁₂ p)
    (zeroSection_baseChangeSquareLift f₁ q₁ H₁ hz₁ (p ≫ f₂)) hqeq
  have hassoc := invertiblePullback_assoc p f₂ f₁ (globalHodgeLine S₀ A₀ g)
  dsimp only [localGlobalHodgeMapIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc]
  rw [reassoc_of% hc]
  have hpre : (InvertibleSheaf.pullback p).map
        ((InvertibleSheaf.pullbackComp f₂ f₁).inv.app (globalHodgeLine S₀ A₀ g)) ≫
      (InvertibleSheaf.pullbackComp p f₂).hom.app
        ((InvertibleSheaf.pullback f₁).obj (globalHodgeLine S₀ A₀ g)) ≫
      (InvertibleSheaf.pullbackComp (p ≫ f₂) f₁).hom.app (globalHodgeLine S₀ A₀ g) =
      (InvertibleSheaf.pullbackComp p (f₂ ≫ f₁)).hom.app (globalHodgeLine S₀ A₀ g) ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S₀ A₀ g))
          (Category.assoc p f₂ f₁).symm) := by
    rw [← cancel_epi ((InvertibleSheaf.pullback p).map
        ((InvertibleSheaf.pullbackComp f₂ f₁).hom.app (globalHodgeLine S₀ A₀ g))),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← cancel_epi ((InvertibleSheaf.pullbackComp p f₂).inv.app
        ((InvertibleSheaf.pullback f₁).obj (globalHodgeLine S₀ A₀ g))),
      Iso.inv_hom_id_app_assoc, reassoc_of% hassoc]
    simp only [Iso.inv_hom_id_app_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% hpre]
  simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc]

end GlobalMapIso

section IsoCompare

/-- Over `Spec (.of R)`, `hodgeLineMapIso` at `𝟙 (Spec (.of R))` for an isomorphism `e : B ≅ A`
of abelian schemes coincides with `hodgeLineEtaleIso R g e.hom`. -/
lemma hodgeLineMapIso_id_eq_hodgeLineEtaleIso (R : Type) [CommRing R]
    {A B : AbelianScheme (Spec (.of R))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (e : B ≅ A) [Etale (AbelianScheme.toOverHom e.hom).left]
    (H : IsPullback (AbelianScheme.toOverHom e.hom).left B.toOver.hom A.toOver.hom (𝟙 _))
    (hz : B.zeroSection ≫ (AbelianScheme.toOverHom e.hom).left = 𝟙 _ ≫ A.zeroSection) :
    (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R A g) ≫
        (hodgeLineMapIso g (𝟙 _) (AbelianScheme.toOverHom e.hom).left H hz).hom =
      (hodgeLineEtaleIso R g e.hom).hom := by
  let f := (AbelianScheme.toOverHom e.hom).left
  have htop : (abelianTopDiffMapIso g (𝟙 (Spec (.of R))) f H).hom =
      (abelianTopDiffEtaleIso R g e.hom).hom := by
    let a : Algebra R R := (Spec.preimage (𝟙 (Spec (.of R)))).hom.toAlgebra
    let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
    have : f.IsOver (Spec (.of R)) := ⟨Over.w (AbelianScheme.toOverHom e.hom)⟩
    have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
    have : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R)) := ‹_›
    have ha : Spec.map (CommRingCat.ofHom (@algebraMap R R _ _ a)) = 𝟙 (Spec (.of R)) := by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
    let H' : IsPullback f (B.toScheme ↘ Spec (.of R)) (A.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (@algebraMap R R _ _ a))) := by rw [ha]; exact H
    have hdiff : (@relativeDifferentialsBaseChangeIso R R _ _ a A.toScheme B.toScheme _ _ f H').hom =
        cotangentMap R f := by
      rw [relativeDifferentialsBaseChangeIso_hom H']
      apply pullback_relativeDifferentials_hom_ext
      intro V b
      rw [@relativeDifferentialsPullbackHom_app_pullbackSections_d R R _ _ a,
        cotangentMap_app_pullbackSections_d R f V b]
    have hFR : (fixedRankRelDiffIso a A.toScheme B.toScheme g H').hom =
        (fixedRankCotangentIso R g e.hom).hom := by
      apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
      simp only [fixedRankRelDiffIso, fixedRankCotangentIso, ObjectProperty.isoMk_hom,
        Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, asIso_hom]
      rw [hdiff]; simp only [eqToHom_trans_assoc]; rfl
    change (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app _ ≫
        (FiniteLocallyFreeSheaf.determinant B.toScheme g).map _ =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app _ ≫
        (FiniteLocallyFreeSheaf.determinant B.toScheme g).map _
    rw [hFR]
  dsimp only [f] at htop
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackId_inv_app_hom,
    hodgeLineMapIso_hom_hom, hodgeLineEtaleIso_hom_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [htop]
  have hnat := (Scheme.Modules.pullbackId (Spec (.of R))).inv.naturality
    (eqToHom (hodgeLine_obj R A g))
  dsimp only [Functor.id_map] at hnat
  rw [← reassoc_of% hnat]
  have hru : (Scheme.Modules.pullbackId (Spec (.of R))).inv.app
        ((Scheme.Modules.pullback A.zeroSection).obj (abelianTopDiff R A g).obj) ≫
      (Scheme.Modules.pullbackComp (𝟙 _) A.zeroSection).hom.app (abelianTopDiff R A g).obj =
      (Scheme.Modules.pullbackCongr (Category.id_comp A.zeroSection).symm).hom.app
        (abelianTopDiff R A g).obj := by
    rw [← cancel_epi ((Scheme.Modules.pullbackId (Spec (.of R))).hom.app _),
      Iso.hom_inv_id_app_assoc,
      ← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 _) A.zeroSection).inv.app _),
      Iso.inv_hom_id_app,
      Scheme.Modules.pseudofunctor_right_unitality_app_assoc A.zeroSection (abelianTopDiff R A g).obj]
    simp [Scheme.Modules.pullbackCongr]
  rw [reassoc_of% hru]
  have hct : ∀ {h₁ h₂ h₃ : Spec (.of R) ⟶ A.toScheme}
      (p₁ : h₁ = h₂) (p₂ : h₂ = h₃) (M : A.toScheme.Modules),
      (Scheme.Modules.pullbackCongr p₁).hom.app M ≫ (Scheme.Modules.pullbackCongr p₂).hom.app M =
        (Scheme.Modules.pullbackCongr (p₁.trans p₂)).hom.app M := by
    intro _ _ _ p₁ p₂ M; subst p₁; subst p₂; simp [Scheme.Modules.pullbackCongr]
  rw [reassoc_of% (hct (Category.id_comp A.zeroSection).symm hz.symm (abelianTopDiff R A g).obj)]

lemma isIso_left_of_abelianIso {S : Scheme.{0}} {A B : AbelianScheme S} (e : A ≅ B) :
    IsIso (AbelianScheme.toOverHom e.hom).left :=
  ⟨⟨(AbelianScheme.toOverHom e.inv).left, by
      rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, Iso.hom_inv_id,
        AbelianScheme.toOverHom_id]; rfl,
    by
      rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, Iso.inv_hom_id,
        AbelianScheme.toOverHom_id]; rfl⟩⟩

lemma isPullback_bcFst {S S' : Scheme.{0}} (A : AbelianScheme S) (f : S' ⟶ S) :
    IsPullback (bcFst A f) (A.baseChange f).toOver.hom A.toOver.hom f :=
  IsPullback.of_hasPullback A.toOver.hom f

lemma overPullbackId_inv_left_comp_bcFst {S : Scheme.{0}} (A : AbelianScheme S) :
    ((Over.pullbackId).inv.app A.toOver).left ≫ bcFst A (𝟙 S) = 𝟙 A.toScheme := by
  simp [Over.pullbackId, conjugateIsoEquiv, bcFst]

lemma overPullbackComp_inv_left_comp_bcFst {S₀ S₁ S₂ : Scheme.{0}}
    (f₁ : S₁ ⟶ S₀) (f₂ : S₂ ⟶ S₁) (A : AbelianScheme S₀) :
    ((Over.pullbackComp f₂ f₁).inv.app A.toOver).left ≫ bcFst A (f₂ ≫ f₁) =
      bcFst (A.baseChange f₁) f₂ ≫ bcFst A f₁ := by
  simp [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp, bcFst]
  rfl

end IsoCompare

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
