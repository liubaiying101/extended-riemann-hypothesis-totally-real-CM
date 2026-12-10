module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeMapIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDetAux
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoComp
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPull
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Canonical Base-Change Isomorphism `globalHodgeLineBaseChangeIso` and Étale Naturality

Constructs
`globalHodgeLineBaseChangeIso f A g : (InvertibleSheaf.pullback f).obj (globalHodgeLine S A g) ≅ globalHodgeLine S' (A.baseChange f) g`
and proves unitality (`_id`), composition coherence (`_comp`), and naturality (`_natural`) with
respect to `hodgeIso_of_etaleIsog`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  CartesianMonoidalCategory MonObj Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section BaseChangeIso

private lemma abelianBaseChangeCompIso_hom_toOverHom {S₀ S₁ S₂ : Scheme.{0}}
    (A : AbelianScheme S₀) (f₁ : S₁ ⟶ S₀) (f₂ : S₂ ⟶ S₁) :
    AbelianScheme.toOverHom (abelianBaseChangeCompIso A f₁ f₂).hom =
      (Over.pullbackComp f₂ f₁).inv.app A.toOver := by
  dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
  erw [AbelianScheme.toOverHom_isoMk_inv]; rfl

/-- Over an arbitrary scheme `S`, `globalHodgeLineMapIso` at `𝟙 S` for an isomorphism `e : B ≅ A`
coincides with `hodgeIso_of_etaleIsog S g e.hom`. -/
lemma globalHodgeLineMapIso_id_eq_hodgeIso_of_etaleIsog {S : Scheme.{0}}
    {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (e : B ≅ A) [Etale (AbelianScheme.toOverHom e.hom).left]
    (H : IsPullback (AbelianScheme.toOverHom e.hom).left B.toOver.hom A.toOver.hom (𝟙 S))
    (hz : B.zeroSection ≫ (AbelianScheme.toOverHom e.hom).left = 𝟙 S ≫ A.zeroSection) :
    (InvertibleSheaf.pullbackId S).inv.app (globalHodgeLine S A g) ≫
        (globalHodgeLineMapIso g (𝟙 S) (AbelianScheme.toOverHom e.hom).left H hz).hom =
      (hodgeIso_of_etaleIsog S g e.hom).hom := by
  apply invertible_hom_ext_spec; intro R _ p
  rw [Functor.map_comp, globalHodgeLineMapIso_pullback_spec, hodgeIso_of_etaleIsog_pullback_spec]
  have := smooth_baseChange A g p; have := smooth_baseChange A g (p ≫ 𝟙 S)
  have := smooth_baseChange B g p
  let ep : B.baseChange p ≅ A.baseChange p := (AbelianScheme.baseChangeFunctor p).mapIso e
  have : Etale (AbelianScheme.toOverHom ep.hom).left := etale_baseChangeFunctor_map e.hom p
  have h1 : ∀ {q₁ : Spec (.of R) ⟶ S} (hq : q₁ = p)
      (ql : (B.baseChange p).toScheme ⟶ (A.baseChange q₁).toScheme)
      (Hl : IsPullback ql (B.baseChange p).toOver.hom (A.baseChange q₁).toOver.hom (𝟙 _))
      (hzl : (B.baseChange p).zeroSection ≫ ql = 𝟙 _ ≫ (A.baseChange q₁).zeroSection),
      ql ≫ eqToHom (congrArg (fun k ↦ (A.baseChange k).toScheme) hq) =
        (AbelianScheme.toOverHom ep.hom).left →
      have := smooth_baseChange A g q₁
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g)) hq.symm) ≫
          (globalHodgeLinePullbackIso S A g R q₁).hom ≫
          (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A.baseChange q₁) g) ≫
          (hodgeLineMapIso g (𝟙 _) ql Hl hzl).hom =
        (globalHodgeLinePullbackIso S A g R p).hom ≫ (hodgeLineEtaleIso R g ep.hom).hom := by
    intro q₁ hq ql Hl hzl hql; subst hq
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hql ⊢
    congr 1; subst hql
    exact hodgeLineMapIso_id_eq_hodgeLineEtaleIso R g ep Hl hzl
  have hql : baseChangeSquareLift (𝟙 S) (AbelianScheme.toOverHom e.hom).left H p ≫
      eqToHom (congrArg (fun k ↦ (A.baseChange k).toScheme) (Category.comp_id p)) =
      (AbelianScheme.toOverHom ep.hom).left := by
    have hfst : ∀ {q₁ q₂ : Spec (.of R) ⟶ S} (hq : q₁ = q₂),
        eqToHom (congrArg (fun k ↦ (A.baseChange k).toScheme) hq) ≫ bcFst A q₂ = bcFst A q₁ := by
      intro q₁ q₂ hq; subst hq; exact Category.id_comp _
    have hsnd : ∀ {q₁ q₂ : Spec (.of R) ⟶ S} (hq : q₁ = q₂),
        eqToHom (congrArg (fun k ↦ (A.baseChange k).toScheme) hq) ≫ bcSnd A q₂ = bcSnd A q₁ := by
      intro q₁ q₂ hq; subst hq; exact Category.id_comp _
    refine bc_hom_ext ?_ ?_
    · rw [Category.assoc, hfst (Category.comp_id p), baseChangeSquareLift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hsnd (Category.comp_id p), baseChangeSquareLift_snd]
      exact (pullback.lift_snd _ _ _).symm
  have hpre : (InvertibleSheaf.pullback p).map
        ((InvertibleSheaf.pullbackId S).inv.app (globalHodgeLine S A g)) ≫
      (InvertibleSheaf.pullbackComp p (𝟙 S)).hom.app (globalHodgeLine S A g) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g))
        (Category.comp_id p).symm) := by
    have hrid : ∀ {X Y : InvertibleSheaf (Spec (.of R))} (u : X ⟶ Y), u ≫ 𝟙 Y = u :=
      fun u ↦ Category.comp_id u
    apply (cancel_mono ((InvertibleSheaf.pullbackComp p (𝟙 S)).inv.app (globalHodgeLine S A g))).mp
    rw [Category.assoc, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [hrid]
    apply (cancel_mono ((InvertibleSheaf.pullback p).map
      ((InvertibleSheaf.pullbackId S).hom.app (globalHodgeLine S A g)))).mp
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.assoc, invertiblePullback_right_unitality, eqToHom_trans, eqToHom_refl]
  dsimp only [localGlobalHodgeMapIso, localGlobalHodgeEtaleIso, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv]
  change ((InvertibleSheaf.pullback p).map
      ((InvertibleSheaf.pullbackId S).inv.app (globalHodgeLine S A g))) ≫
    ((InvertibleSheaf.pullbackComp p (𝟙 S)).hom.app (globalHodgeLine S A g) ≫
      (globalHodgeLinePullbackIso S A g R (p ≫ 𝟙 S)).hom ≫
      (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A.baseChange (p ≫ 𝟙 S)) g) ≫
      (hodgeLineMapIso g (𝟙 _) (baseChangeSquareLift (𝟙 S) (AbelianScheme.toOverHom e.hom).left H p)
        (isPullback_baseChangeSquareLift (𝟙 S) (AbelianScheme.toOverHom e.hom).left H p)
        (zeroSection_baseChangeSquareLift (𝟙 S) (AbelianScheme.toOverHom e.hom).left H hz p)).hom ≫
      (globalHodgeLinePullbackIso S B g R p).inv) =
    (globalHodgeLinePullbackIso S A g R p).hom ≫ (hodgeLineEtaleIso R g ep.hom).hom ≫
      (globalHodgeLinePullbackIso S B g R p).inv
  rw [← Category.assoc, hpre]
  have h1' := h1 (Category.comp_id p) _
    (isPullback_baseChangeSquareLift (𝟙 S) (AbelianScheme.toOverHom e.hom).left H p)
    (zeroSection_baseChangeSquareLift (𝟙 S) (AbelianScheme.toOverHom e.hom).left H hz p) hql
  dsimp only at h1'
  exact (reassoc_of% h1') _

/-- Canonical base-change isomorphism for `globalHodgeLine` along any scheme morphism `f : S' ⟶ S`. -/
def globalHodgeLineBaseChangeIso {S S' : Scheme.{0}} (f : S' ⟶ S) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    haveI := smooth_baseChange A g f
    (InvertibleSheaf.pullback f).obj (globalHodgeLine S A g) ≅
      globalHodgeLine S' (A.baseChange f) g :=
  letI := smooth_baseChange A g f
  globalHodgeLineMapIso g f (bcFst A f) (isPullback_bcFst A f) (zeroSection_bcFst A f)

/-- Canonical `AbelianScheme` isomorphism `A.baseChange (𝟙 S) ≅ A`. -/
def abelianBaseChangeIdIso {S : Scheme.{0}} (A : AbelianScheme S) : A.baseChange (𝟙 S) ≅ A :=
  let isoOver : (A.baseChange (𝟙 S)).toOver ≅ A.toOver := (Over.pullbackId).app A.toOver
  have h1 : η[(A.baseChange (𝟙 S)).toOver] ≫ isoOver.hom = η[A.toOver] := by
    change (Functor.LaxMonoidal.ε (Over.pullback (𝟙 S)) ≫
        (Over.pullback (𝟙 S)).map η[A.toOver]) ≫ (Over.pullbackId).hom.app A.toOver = _
    rw [Category.assoc, (Over.pullbackId).hom.naturality, ← Category.assoc,
      NatTrans.IsMonoidal.unit]; simp
  have h2 : μ[(A.baseChange (𝟙 S)).toOver] ≫ isoOver.hom =
      (isoOver.hom ⊗ₘ isoOver.hom) ≫ μ[A.toOver] := by
    change (Functor.LaxMonoidal.μ (Over.pullback (𝟙 S)) A.toOver A.toOver ≫
        (Over.pullback (𝟙 S)).map μ[A.toOver]) ≫ (Over.pullbackId).hom.app A.toOver = _
    rw [Category.assoc, (Over.pullbackId).hom.naturality, ← Category.assoc,
      NatTrans.IsMonoidal.tensor]
    simp only [Functor.id_obj, Functor.id_map, Functor.LaxMonoidal.id_μ]; rfl
  letI : IsMonHom (isoOver.hom : (A.baseChange (𝟙 S)).toOver ⟶ A.toOver) := ⟨h1, h2⟩
  AbelianScheme.isoMk (A := A.baseChange (𝟙 S)) (B := A) isoOver

private lemma abelianBaseChangeIdIso_inv_toOverHom {S : Scheme.{0}} (A : AbelianScheme S) :
    AbelianScheme.toOverHom (abelianBaseChangeIdIso A).inv =
      (Over.pullbackId).inv.app A.toOver := by
  dsimp only [abelianBaseChangeIdIso]
  erw [AbelianScheme.toOverHom_isoMk_inv]; rfl

/-- Unitality of `globalHodgeLineBaseChangeIso` at `f = 𝟙 S`. -/
lemma globalHodgeLineBaseChangeIso_id {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    have := smooth_baseChange A g (𝟙 S)
    have : Etale (AbelianScheme.toOverHom (abelianBaseChangeIdIso A).inv).left :=
      isIso_toOverHom_of_isIso (abelianBaseChangeIdIso A).inv
    (globalHodgeLineBaseChangeIso (𝟙 S) A g).hom ≫
        (hodgeIso_of_etaleIsog S g (abelianBaseChangeIdIso A).inv).hom =
      (InvertibleSheaf.pullbackId S).hom.app (globalHodgeLine S A g) := by
  have := smooth_baseChange A g (𝟙 S)
  let e : A ≅ A.baseChange (𝟙 S) := (abelianBaseChangeIdIso A).symm
  have : Etale (AbelianScheme.toOverHom e.hom).left := isIso_toOverHom_of_isIso e.hom
  have : IsIso (AbelianScheme.toOverHom e.hom).left := isIso_left_of_abelianIso e
  have hleft : (AbelianScheme.toOverHom e.hom).left ≫ bcFst A (𝟙 S) = 𝟙 A.toScheme := by
    rw [show (AbelianScheme.toOverHom e.hom).left = ((Over.pullbackId).inv.app A.toOver).left from
      congrArg Over.Hom.left (abelianBaseChangeIdIso_inv_toOverHom A)]
    exact overPullbackId_inv_left_comp_bcFst A
  have Hinv : IsPullback (AbelianScheme.toOverHom e.hom).left
      A.toOver.hom (A.baseChange (𝟙 S)).toOver.hom (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]; exact Over.w (AbelianScheme.toOverHom e.hom)⟩
  have hzinv : A.zeroSection ≫ (AbelianScheme.toOverHom e.hom).left =
      𝟙 S ≫ (A.baseChange (𝟙 S)).zeroSection := by
    rw [Category.id_comp]
    exact congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom e.hom))
  have hzcomp : A.zeroSection ≫ ((AbelianScheme.toOverHom e.hom).left ≫ bcFst A (𝟙 S)) =
      (𝟙 S ≫ 𝟙 S) ≫ A.zeroSection := by
    rw [← Category.assoc, hzinv, Category.assoc, zeroSection_bcFst]; simp only [Category.id_comp]
  have hcomp := globalHodgeLineMapIso_comp g (𝟙 S) (𝟙 S) (bcFst A (𝟙 S))
    (AbelianScheme.toOverHom e.hom).left (isPullback_bcFst A (𝟙 S)) Hinv
    (Hinv.paste_horiz (isPullback_bcFst A (𝟙 S))) (zeroSection_bcFst A (𝟙 S)) hzinv hzcomp
  have hcongr := globalHodgeLineMapIso_congr g (Category.id_comp (𝟙 S)) hleft
    (Hinv.paste_horiz (isPullback_bcFst A (𝟙 S))) (.id_horiz _) hzcomp (by simp)
  rw [hcomp, globalHodgeLineMapIso_id A g (.id_horiz _) (by simp)] at hcongr
  change (globalHodgeLineBaseChangeIso (𝟙 S) A g).hom ≫ (hodgeIso_of_etaleIsog S g e.hom).hom = _
  rw [← globalHodgeLineMapIso_id_eq_hodgeIso_of_etaleIsog g e Hinv hzinv]
  have hnat := (InvertibleSheaf.pullbackId S).inv.naturality
    (globalHodgeLineBaseChangeIso (𝟙 S) A g).hom
  dsimp only [Functor.id_map] at hnat
  have hlu := invertiblePullback_left_unitality (𝟙 S) (globalHodgeLine S A g)
  have hcancel : (InvertibleSheaf.pullbackId S).inv.app
        ((InvertibleSheaf.pullback (𝟙 S)).obj (globalHodgeLine S A g)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g))
        (Category.id_comp (𝟙 S)).symm) ≫
      (InvertibleSheaf.pullbackComp (𝟙 S) (𝟙 S)).inv.app (globalHodgeLine S A g) := by
    rw [← cancel_mono ((InvertibleSheaf.pullbackId S).hom.app _), Category.assoc,
      Iso.inv_hom_id_app, hlu, eqToHom_trans, eqToHom_refl]
  rw [← Category.assoc, hnat, Category.assoc, hcancel, Category.assoc]
  dsimp only [globalHodgeLineBaseChangeIso]
  rw [hcongr, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Composition coherence of `globalHodgeLineBaseChangeIso` along `f₂ ≫ f₁`. -/
lemma globalHodgeLineBaseChangeIso_comp {S₀ S₁ S₂ : Scheme.{0}}
    (f₁ : S₁ ⟶ S₀) (f₂ : S₂ ⟶ S₁) (A : AbelianScheme S₀) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    have := smooth_baseChange A g f₁
    have := smooth_baseChange (A.baseChange f₁) g f₂
    have := smooth_baseChange A g (f₂ ≫ f₁)
    have : Etale (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f₁ f₂).hom).left :=
      isIso_toOverHom_of_isIso (abelianBaseChangeCompIso A f₁ f₂).hom
    (globalHodgeLineBaseChangeIso (f₂ ≫ f₁) A g).hom ≫
        (hodgeIso_of_etaleIsog S₂ g (abelianBaseChangeCompIso A f₁ f₂).hom).hom =
      (InvertibleSheaf.pullbackComp f₂ f₁).inv.app (globalHodgeLine S₀ A g) ≫
        (InvertibleSheaf.pullback f₂).map (globalHodgeLineBaseChangeIso f₁ A g).hom ≫
        (globalHodgeLineBaseChangeIso f₂ (A.baseChange f₁) g).hom := by
  have := smooth_baseChange A g f₁; have := smooth_baseChange (A.baseChange f₁) g f₂
  have := smooth_baseChange A g (f₂ ≫ f₁)
  let e := abelianBaseChangeCompIso A f₁ f₂
  have : Etale (AbelianScheme.toOverHom e.hom).left := isIso_toOverHom_of_isIso e.hom
  have : IsIso (AbelianScheme.toOverHom e.hom).left := isIso_left_of_abelianIso e
  have He : IsPullback (AbelianScheme.toOverHom e.hom).left
      ((A.baseChange f₁).baseChange f₂).toOver.hom (A.baseChange (f₂ ≫ f₁)).toOver.hom (𝟙 S₂) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]; exact Over.w (AbelianScheme.toOverHom e.hom)⟩
  have hze : ((A.baseChange f₁).baseChange f₂).zeroSection ≫ (AbelianScheme.toOverHom e.hom).left =
      𝟙 S₂ ≫ (A.baseChange (f₂ ≫ f₁)).zeroSection := by
    rw [Category.id_comp]
    exact congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom e.hom))
  have hleft : (AbelianScheme.toOverHom e.hom).left ≫ bcFst A (f₂ ≫ f₁) =
      bcFst (A.baseChange f₁) f₂ ≫ bcFst A f₁ := by
    rw [show (AbelianScheme.toOverHom e.hom).left = ((Over.pullbackComp f₂ f₁).inv.app A.toOver).left
      from congrArg Over.Hom.left (abelianBaseChangeCompIso_hom_toOverHom A f₁ f₂)]
    exact overPullbackComp_inv_left_comp_bcFst f₁ f₂ A
  have hz1 : ((A.baseChange f₁).baseChange f₂).zeroSection ≫
      ((AbelianScheme.toOverHom e.hom).left ≫ bcFst A (f₂ ≫ f₁)) =
      (𝟙 S₂ ≫ (f₂ ≫ f₁)) ≫ A.zeroSection := by
    rw [← Category.assoc, hze, Category.assoc, zeroSection_bcFst, Category.id_comp, Category.id_comp]
  have hz2 : ((A.baseChange f₁).baseChange f₂).zeroSection ≫
      (bcFst (A.baseChange f₁) f₂ ≫ bcFst A f₁) = (f₂ ≫ f₁) ≫ A.zeroSection := by
    rw [← Category.assoc, zeroSection_bcFst, Category.assoc, zeroSection_bcFst, Category.assoc]
  have h1 := globalHodgeLineMapIso_comp g (f₂ ≫ f₁) (𝟙 S₂)
    (bcFst A (f₂ ≫ f₁)) (AbelianScheme.toOverHom e.hom).left (isPullback_bcFst A (f₂ ≫ f₁)) He
    (He.paste_horiz (isPullback_bcFst A (f₂ ≫ f₁))) (zeroSection_bcFst A (f₂ ≫ f₁)) hze hz1
  have h2 := globalHodgeLineMapIso_comp g f₁ f₂ (bcFst A f₁) (bcFst (A.baseChange f₁) f₂)
    (isPullback_bcFst A f₁) (isPullback_bcFst (A.baseChange f₁) f₂)
    ((isPullback_bcFst (A.baseChange f₁) f₂).paste_horiz (isPullback_bcFst A f₁))
    (zeroSection_bcFst A f₁) (zeroSection_bcFst (A.baseChange f₁) f₂) hz2
  have hcongr := globalHodgeLineMapIso_congr g (Category.id_comp (f₂ ≫ f₁)) hleft
    (He.paste_horiz (isPullback_bcFst A (f₂ ≫ f₁)))
    ((isPullback_bcFst (A.baseChange f₁) f₂).paste_horiz (isPullback_bcFst A f₁)) hz1 hz2
  rw [h1, h2] at hcongr
  change (globalHodgeLineBaseChangeIso (f₂ ≫ f₁) A g).hom ≫
      (hodgeIso_of_etaleIsog S₂ g e.hom).hom = _
  rw [← globalHodgeLineMapIso_id_eq_hodgeIso_of_etaleIsog g e He hze]
  have hnat := (InvertibleSheaf.pullbackId S₂).inv.naturality
    (globalHodgeLineBaseChangeIso (f₂ ≫ f₁) A g).hom
  dsimp only [Functor.id_map] at hnat
  have hlu := invertiblePullback_left_unitality (f₂ ≫ f₁) (globalHodgeLine S₀ A g)
  have hcancel : (InvertibleSheaf.pullbackId S₂).inv.app
        ((InvertibleSheaf.pullback (f₂ ≫ f₁)).obj (globalHodgeLine S₀ A g)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S₀ A g))
        (Category.id_comp (f₂ ≫ f₁)).symm) ≫
      (InvertibleSheaf.pullbackComp (𝟙 S₂) (f₂ ≫ f₁)).inv.app (globalHodgeLine S₀ A g) := by
    rw [← cancel_mono ((InvertibleSheaf.pullbackId S₂).hom.app _), Category.assoc,
      Iso.inv_hom_id_app, hlu, eqToHom_trans, eqToHom_refl]
  rw [← Category.assoc, hnat, Category.assoc, hcancel, Category.assoc]
  dsimp only [globalHodgeLineBaseChangeIso]
  rw [hcongr, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Pullback of an `AbelianScheme` morphism `φ : A ⟶ B` along `f : S' ⟶ S`, typed directly as
`A.baseChange f ⟶ B.baseChange f`. -/
def baseChangeMap {S S' : Scheme.{0}} (f : S' ⟶ S) {A B : AbelianScheme S} (φ : A ⟶ B) :
    A.baseChange f ⟶ B.baseChange f :=
  (AbelianScheme.baseChangeFunctor f).map φ

lemma etale_baseChangeMap {S S' : Scheme.{0}} (f : S' ⟶ S) {A B : AbelianScheme S} (φ : A ⟶ B)
    [Etale (AbelianScheme.toOverHom φ).left] :
    Etale (AbelianScheme.toOverHom (baseChangeMap f φ)).left :=
  etale_baseChangeFunctor_map φ f

private lemma abelianBaseChangeCompIso_natural_hom {S₀ S₁ S₂ : Scheme.{0}}
    {A B : AbelianScheme S₀} (f : S₁ ⟶ S₀) (p : S₂ ⟶ S₁) (φ : A ⟶ B) :
    baseChangeMap p (baseChangeMap f φ) ≫ (abelianBaseChangeCompIso B f p).hom =
      (abelianBaseChangeCompIso A f p).hom ≫ baseChangeMap (p ≫ f) φ := by
  apply AbelianScheme.toOverHom_injective
  rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp,
    abelianBaseChangeCompIso_hom_toOverHom, abelianBaseChangeCompIso_hom_toOverHom]
  exact (Over.pullbackComp p f).inv.naturality (AbelianScheme.toOverHom φ)

private lemma localBaseChangeLift_eq_compIso {S S' : Scheme.{0}} (f : S' ⟶ S) (A : AbelianScheme S)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] {R : Type} [CommRing R]
    (p : Spec (.of R) ⟶ S') :
    have := smooth_baseChange A g f; have := smooth_baseChange A g (p ≫ f)
    have := smooth_baseChange (A.baseChange f) g p
    have : Etale (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f p).hom).left :=
      isIso_toOverHom_of_isIso (abelianBaseChangeCompIso A f p).hom
    (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A.baseChange (p ≫ f)) g) ≫
        (hodgeLineMapIso g (𝟙 _)
          (baseChangeSquareLift f (bcFst A f) (isPullback_bcFst A f) p)
          (isPullback_baseChangeSquareLift f (bcFst A f) (isPullback_bcFst A f) p)
          (zeroSection_baseChangeSquareLift f (bcFst A f) (isPullback_bcFst A f)
            (zeroSection_bcFst A f) p)).hom =
      (hodgeLineEtaleIso R g (abelianBaseChangeCompIso A f p).hom).hom := by
  have := smooth_baseChange A g f; have := smooth_baseChange A g (p ≫ f)
  have := smooth_baseChange (A.baseChange f) g p
  let eA := abelianBaseChangeCompIso A f p
  have : Etale (AbelianScheme.toOverHom eA.hom).left := isIso_toOverHom_of_isIso eA.hom
  have : IsIso (AbelianScheme.toOverHom eA.hom).left := isIso_left_of_abelianIso eA
  have hsq : baseChangeSquareLift f (bcFst A f) (isPullback_bcFst A f) p =
      (AbelianScheme.toOverHom eA.hom).left := by
    rw [show (AbelianScheme.toOverHom eA.hom).left = ((Over.pullbackComp p f).inv.app A.toOver).left
      from congrArg Over.Hom.left (abelianBaseChangeCompIso_hom_toOverHom A f p)]
    refine bc_hom_ext ?_ ?_
    · rw [baseChangeSquareLift_fst]; exact (overPullbackComp_inv_left_comp_bcFst f p A).symm
    · rw [baseChangeSquareLift_snd]; exact (Over.w ((Over.pullbackComp p f).inv.app A.toOver)).symm
  have hcongr := congrArg Iso.hom (hodgeLineMapIso_congr g hsq
    (isPullback_baseChangeSquareLift f (bcFst A f) (isPullback_bcFst A f) p)
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w (AbelianScheme.toOverHom eA.hom)⟩)
    (zeroSection_baseChangeSquareLift f (bcFst A f) (isPullback_bcFst A f) (zeroSection_bcFst A f) p)
    (by rw [Category.id_comp]; exact congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom eA.hom))))
  change (InvertibleSheaf.pullbackId (Spec (.of R))).inv.app (hodgeLine R (A.baseChange (p ≫ f)) g) ≫
      _ = (hodgeLineEtaleIso R g eA.hom).hom
  rw [hcongr]; exact hodgeLineMapIso_id_eq_hodgeLineEtaleIso R g eA _ _

/-- Naturality of `globalHodgeLineBaseChangeIso` with respect to étale isogenies `φ : A ⟶ B`. -/
lemma globalHodgeLineBaseChangeIso_natural {S S' : Scheme.{0}} (f : S' ⟶ S)
    {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left] :
    have := smooth_baseChange A g f; have := smooth_baseChange B g f
    have : Etale (AbelianScheme.toOverHom (baseChangeMap f φ)).left := etale_baseChangeMap f φ
    (InvertibleSheaf.pullback f).map (hodgeIso_of_etaleIsog S g φ).hom ≫
        (globalHodgeLineBaseChangeIso f A g).hom =
      (globalHodgeLineBaseChangeIso f B g).hom ≫
        (hodgeIso_of_etaleIsog S' g (baseChangeMap f φ)).hom := by
  have := smooth_baseChange A g f; have := smooth_baseChange B g f
  have : Etale (AbelianScheme.toOverHom (baseChangeMap f φ)).left := etale_baseChangeMap f φ
  apply invertible_hom_ext_spec; intro R _ p
  have := smooth_baseChange A g (p ≫ f); have := smooth_baseChange B g (p ≫ f)
  have := smooth_baseChange (A.baseChange f) g p; have := smooth_baseChange (B.baseChange f) g p
  rw [Functor.map_comp, Functor.map_comp]
  dsimp only [globalHodgeLineBaseChangeIso]
  rw [globalHodgeLineMapIso_pullback_spec, globalHodgeLineMapIso_pullback_spec,
    hodgeIso_of_etaleIsog_pullback_spec]
  have hmap_pb : (InvertibleSheaf.pullback p).map
      ((InvertibleSheaf.pullback f).map (hodgeIso_of_etaleIsog S g φ).hom) =
      (InvertibleSheaf.pullbackComp p f).hom.app (globalHodgeLine S B g) ≫
        (localGlobalHodgeEtaleIso S g φ R (p ≫ f)).hom ≫
        (InvertibleSheaf.pullbackComp p f).inv.app (globalHodgeLine S A g) := by
    have hnat := (InvertibleSheaf.pullbackComp p f).hom.naturality (hodgeIso_of_etaleIsog S g φ).hom
    dsimp only [Functor.comp_map] at hnat
    rw [← cancel_mono ((InvertibleSheaf.pullbackComp p f).hom.app (globalHodgeLine S A g)),
      Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hnat,
      hodgeIso_of_etaleIsog_pullback_spec]
  rw [hmap_pb]
  let eA := abelianBaseChangeCompIso A f p; let eB := abelianBaseChangeCompIso B f p
  have : Etale (AbelianScheme.toOverHom eA.hom).left := isIso_toOverHom_of_isIso eA.hom
  have : Etale (AbelianScheme.toOverHom eB.hom).left := isIso_toOverHom_of_isIso eB.hom
  let φ_pf : A.baseChange (p ≫ f) ⟶ B.baseChange (p ≫ f) := baseChangeMap (p ≫ f) φ
  let φ_fp : (A.baseChange f).baseChange p ⟶ (B.baseChange f).baseChange p :=
    baseChangeMap p (baseChangeMap f φ)
  have : Etale (AbelianScheme.toOverHom φ_pf).left := etale_baseChangeFunctor_map φ (p ≫ f)
  have : Etale (AbelianScheme.toOverHom φ_fp).left := etale_baseChangeFunctor_map (baseChangeMap f φ) p
  have hnat : φ_fp ≫ eB.hom = eA.hom ≫ φ_pf := abelianBaseChangeCompIso_natural_hom f p φ
  have hEt_l : Etale (AbelianScheme.toOverHom (φ_fp ≫ eB.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hEt_r : Etale (AbelianScheme.toOverHom (eA.hom ≫ φ_pf)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hcomm_iso : (hodgeLineEtaleIso R g φ_pf).hom ≫ (hodgeLineEtaleIso R g eA.hom).hom =
      (hodgeLineEtaleIso R g eB.hom).hom ≫ (hodgeLineEtaleIso R g φ_fp).hom := by
    have h0 : hodgeLineEtaleIso R g (φ_fp ≫ eB.hom) = hodgeLineEtaleIso R g (eA.hom ≫ φ_pf) := by
      congr 1
    rw [hodgeLineEtaleIso_comp, hodgeLineEtaleIso_comp] at h0
    exact (congrArg Iso.hom h0).symm
  dsimp only [localGlobalHodgeMapIso, localGlobalHodgeEtaleIso, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (localBaseChangeLift_eq_compIso f A g p),
    reassoc_of% (localBaseChangeLift_eq_compIso f B g p)]
  congr 2
  exact (reassoc_of% hcomm_iso) _

end BaseChangeIso

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
