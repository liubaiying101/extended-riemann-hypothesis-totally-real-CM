module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TwoObjEtaleComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexCompat
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoComp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Complex Spec-Point Hodge Bridge & `rmPullbackTriv` (`GlobalEval/SpecHodgeBridge`)

Bridges `globalHodgeLineBaseChangeIso` / `hodgeIso_of_etaleIsog` to `globalHodgeLinePullbackIso` /
`hodgeLineEtaleIso` over `Spec (.of ℂ)`:
1. `globalHodgeLineSpecIso`: `globalHodgeLine (Spec ℂ) B g ≅ hodgeLine ℂ B g`.
2. `hodgeIso_of_etaleIsog_comp_specIso`: compatibility with `hodgeIso_of_etaleIsog`.
3. `globalHodgeLineBaseChangeIso_comp_specIso`: compatibility with `globalHodgeLineBaseChangeIso`.
4. `rmPullbackTriv` & `rmPullbackTriv_comp_baseChange`: complex fiber trivialization of
   `x^* globalHodgeLine W ((rmAbelianScheme X).baseChange u) g` at `x ≫ u = X.ηU τ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section SpecBridge

/-- Canonical identification `globalHodgeLine (Spec (.of ℂ)) B g ≅ hodgeLine ℂ B g`. -/
def globalHodgeLineSpecIso (B : AbelianScheme (Spec (.of ℂ))) (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] :
    globalHodgeLine (Spec (.of ℂ)) B g ≅ hodgeLine ℂ B g :=
  haveI := smooth_baseChange B g (𝟙 (Spec (.of ℂ)))
  haveI : Etale (AbelianScheme.toOverHom (abelianBaseChangeIdIso B).inv).left :=
    isIso_toOverHom_of_isIso (abelianBaseChangeIdIso B).inv
  (InvertibleSheaf.pullbackId (Spec (.of ℂ))).symm.app (globalHodgeLine (Spec (.of ℂ)) B g) ≪≫
    globalHodgeLinePullbackIso (Spec (.of ℂ)) B g ℂ (𝟙 (Spec (.of ℂ))) ≪≫
    hodgeLineEtaleIso ℂ g (abelianBaseChangeIdIso B).inv

lemma abelianBaseChangeIdIso_inv_left_comp_bcFst {S : Scheme.{0}} (A : AbelianScheme S) :
    (AbelianScheme.toOverHom (abelianBaseChangeIdIso A).inv).left ≫ BoundaryFrame.bcFst A (𝟙 S) =
      𝟙 A.toScheme := by
  dsimp only [abelianBaseChangeIdIso]
  erw [AbelianScheme.toOverHom_isoMk_inv]
  exact overPullbackId_inv_left_comp_bcFst A

lemma abelianBaseChangeCompIso_hom_left_comp_bcFst {S₀ S₁ S₂ : Scheme.{0}}
    (A : AbelianScheme S₀) (f₁ : S₁ ⟶ S₀) (f₂ : S₂ ⟶ S₁) :
    (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f₁ f₂).hom).left ≫
        BoundaryFrame.bcFst A (f₂ ≫ f₁) =
      BoundaryFrame.bcFst (A.baseChange f₁) f₂ ≫ BoundaryFrame.bcFst A f₁ := by
  dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
  erw [AbelianScheme.toOverHom_isoMk_inv]
  exact overPullbackComp_inv_left_comp_bcFst f₁ f₂ A

private lemma abelianBaseChangeIdIso_inv_natural {S : Scheme.{0}} {A B : AbelianScheme S}
    (φ : A ⟶ B) :
    (abelianBaseChangeIdIso A).inv ≫ baseChangeMap (𝟙 S) φ = φ ≫ (abelianBaseChangeIdIso B).inv := by
  apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
  rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left, Over.comp_left]
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, abelianBaseChangeIdIso_inv_left_comp_bcFst, Category.comp_id]
    have hfst : (AbelianScheme.toOverHom (baseChangeMap (𝟙 S) φ)).left ≫ BoundaryFrame.bcFst B (𝟙 S) =
        BoundaryFrame.bcFst A (𝟙 S) ≫ (AbelianScheme.toOverHom φ).left := pullback.lift_fst _ _ _
    rw [hfst, ← Category.assoc, abelianBaseChangeIdIso_inv_left_comp_bcFst, Category.id_comp]
  · rw [Category.assoc, Category.assoc,
      show (AbelianScheme.toOverHom (baseChangeMap (𝟙 S) φ)).left ≫ BoundaryFrame.bcSnd B (𝟙 S) =
        BoundaryFrame.bcSnd A (𝟙 S) from Over.w (AbelianScheme.toOverHom (baseChangeMap (𝟙 S) φ)),
      show (AbelianScheme.toOverHom (abelianBaseChangeIdIso A).inv).left ≫ BoundaryFrame.bcSnd A (𝟙 S) =
        A.toOver.hom from Over.w (AbelianScheme.toOverHom (abelianBaseChangeIdIso A).inv),
      show (AbelianScheme.toOverHom (abelianBaseChangeIdIso B).inv).left ≫ BoundaryFrame.bcSnd B (𝟙 S) =
        B.toOver.hom from Over.w (AbelianScheme.toOverHom (abelianBaseChangeIdIso B).inv)]
    exact (Over.w (AbelianScheme.toOverHom φ)).symm

/-- `globalHodgeLineSpecIso` intertwines `hodgeIso_of_etaleIsog` with `hodgeLineEtaleIso`. -/
theorem hodgeIso_of_etaleIsog_comp_specIso {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} (g : ℕ)
    [SmoothOfRelativeDimension g B₁.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (φ : B₁ ⟶ B₂) [Etale (AbelianScheme.toOverHom φ).left] :
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g φ).hom ≫ (globalHodgeLineSpecIso B₁ g).hom =
      (globalHodgeLineSpecIso B₂ g).hom ≫ (hodgeLineEtaleIso ℂ g φ).hom := by
  have := smooth_baseChange B₁ g (𝟙 (Spec (.of ℂ)))
  have := smooth_baseChange B₂ g (𝟙 (Spec (.of ℂ)))
  have : Etale (AbelianScheme.toOverHom (abelianBaseChangeIdIso B₁).inv).left :=
    isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom (abelianBaseChangeIdIso B₂).inv).left :=
    isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom (baseChangeMap (𝟙 (Spec (.of ℂ))) φ)).left :=
    etale_baseChangeMap _ φ
  have hnat := (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.naturality
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g φ).hom
  dsimp only [Functor.id_map] at hnat
  have hcomm : (hodgeLineEtaleIso ℂ g (baseChangeMap (𝟙 (Spec (.of ℂ))) φ)).hom ≫
        (hodgeLineEtaleIso ℂ g (abelianBaseChangeIdIso B₁).inv).hom =
      (hodgeLineEtaleIso ℂ g (abelianBaseChangeIdIso B₂).inv).hom ≫
        (hodgeLineEtaleIso ℂ g φ).hom := by
    have : Etale (AbelianScheme.toOverHom ((abelianBaseChangeIdIso B₁).inv ≫ baseChangeMap (𝟙 _) φ)).left :=
      etale_toOverHom_comp _ _
    have : Etale (AbelianScheme.toOverHom (φ ≫ (abelianBaseChangeIdIso B₂).inv)).left :=
      etale_toOverHom_comp _ _
    have h0 : hodgeLineEtaleIso ℂ g ((abelianBaseChangeIdIso B₁).inv ≫ baseChangeMap (𝟙 _) φ) =
        hodgeLineEtaleIso ℂ g (φ ≫ (abelianBaseChangeIdIso B₂).inv) := by
      congr 1; exact abelianBaseChangeIdIso_inv_natural φ
    rw [hodgeLineEtaleIso_comp, hodgeLineEtaleIso_comp] at h0
    exact congrArg Iso.hom h0
  change ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g φ).hom ≫
        (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.app (globalHodgeLine (Spec (.of ℂ)) B₁ g)) ≫
      (globalHodgeLinePullbackIso (Spec (.of ℂ)) B₁ g ℂ (𝟙 (Spec (.of ℂ)))).hom ≫
      (hodgeLineEtaleIso ℂ g (abelianBaseChangeIdIso B₁).inv).hom =
    ((InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.app (globalHodgeLine (Spec (.of ℂ)) B₂ g) ≫
      (globalHodgeLinePullbackIso (Spec (.of ℂ)) B₂ g ℂ (𝟙 (Spec (.of ℂ)))).hom ≫
      (hodgeLineEtaleIso ℂ g (abelianBaseChangeIdIso B₂).inv).hom) ≫
      (hodgeLineEtaleIso ℂ g φ).hom
  rw [hnat, Category.assoc, hodgeIso_of_etaleIsog_pullback_spec]
  dsimp only [localGlobalHodgeEtaleIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hcomm)

private lemma globalHodgeLinePullbackIso_eqToHom {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {f₁ f₂ : Spec (.of ℂ) ⟶ S} (hf : f₁ = f₂) :
    have := smooth_baseChange A g f₁; have := smooth_baseChange A g f₂
    have : Etale (AbelianScheme.toOverHom (eqToIso (congrArg A.baseChange hf)).hom).left :=
      isIso_toOverHom_of_isIso _
    eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g)) hf) ≫
        (globalHodgeLinePullbackIso S A g ℂ f₂).hom ≫
        (hodgeLineEtaleIso ℂ g (eqToIso (congrArg A.baseChange hf)).hom).hom =
      (globalHodgeLinePullbackIso S A g ℂ f₁).hom := by
  subst hf; intro _ _ _
  have : Etale (AbelianScheme.toOverHom (𝟙 (A.baseChange f₁))).left := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
  have h1 : (hodgeLineEtaleIso ℂ g (eqToIso (congrArg A.baseChange (rfl : f₁ = f₁))).hom).hom = 𝟙 _ := by
    change (hodgeLineEtaleIso ℂ g (𝟙 (A.baseChange f₁))).hom = 𝟙 _
    rw [hodgeLineEtaleIso_id]; rfl
  rw [h1, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `globalHodgeLineBaseChangeIso` followed by `globalHodgeLineSpecIso` equals
`globalHodgeLinePullbackIso`. -/
theorem globalHodgeLineBaseChangeIso_comp_specIso {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (p : Spec (.of ℂ) ⟶ S) :
    have := smooth_baseChange A g p
    (globalHodgeLineBaseChangeIso p A g).hom ≫ (globalHodgeLineSpecIso (A.baseChange p) g).hom =
      (globalHodgeLinePullbackIso S A g ℂ p).hom := by
  have := smooth_baseChange A g p
  have := smooth_baseChange (A.baseChange p) g (𝟙 (Spec (.of ℂ)))
  have := smooth_baseChange A g (𝟙 (Spec (.of ℂ)) ≫ p)
  let eComp := abelianBaseChangeCompIso A p (𝟙 (Spec (.of ℂ)))
  let eId := abelianBaseChangeIdIso (A.baseChange p)
  have : Etale (AbelianScheme.toOverHom eComp.hom).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eId.inv).left := isIso_toOverHom_of_isIso _
  have : IsIso (AbelianScheme.toOverHom eComp.hom).left := isIso_left_of_abelianIso eComp
  have hsq : baseChangeSquareLift p (BoundaryFrame.bcFst A p) (isPullback_bcFst A p) (𝟙 (Spec (.of ℂ))) =
      (AbelianScheme.toOverHom eComp.hom).left := by
    refine bc_hom_ext ?_ ?_
    · rw [baseChangeSquareLift_fst]; exact (abelianBaseChangeCompIso_hom_left_comp_bcFst A p _).symm
    · rw [baseChangeSquareLift_snd]; exact (Over.w (AbelianScheme.toOverHom eComp.hom)).symm
  have hloc : (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.app
        (hodgeLine ℂ (A.baseChange (𝟙 (Spec (.of ℂ)) ≫ p)) g) ≫
      (hodgeLineMapIso g (𝟙 _)
        (baseChangeSquareLift p (BoundaryFrame.bcFst A p) (isPullback_bcFst A p) (𝟙 (Spec (.of ℂ))))
        (isPullback_baseChangeSquareLift p (BoundaryFrame.bcFst A p) (isPullback_bcFst A p) (𝟙 (Spec (.of ℂ))))
        (zeroSection_baseChangeSquareLift p (BoundaryFrame.bcFst A p) (isPullback_bcFst A p)
          (zeroSection_bcFst A p) (𝟙 (Spec (.of ℂ))))).hom =
      (hodgeLineEtaleIso ℂ g eComp.hom).hom := by
    have hcongr := congrArg Iso.hom (hodgeLineMapIso_congr g hsq
      (isPullback_baseChangeSquareLift p (BoundaryFrame.bcFst A p) (isPullback_bcFst A p) (𝟙 _))
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w (AbelianScheme.toOverHom eComp.hom)⟩)
      (zeroSection_baseChangeSquareLift p (BoundaryFrame.bcFst A p) (isPullback_bcFst A p) (zeroSection_bcFst A p) (𝟙 _))
      ((congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom eComp.hom))).trans
        (Category.id_comp _).symm))
    rw [hcongr]; exact hodgeLineMapIso_id_eq_hodgeLineEtaleIso ℂ g eComp _ _
  have hcomp_id : eId.inv ≫ eComp.hom = (eqToIso (congrArg A.baseChange (Category.id_comp p).symm)).hom := by
    apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]
    have h_eq_fst : ∀ {q₁ q₂ : Spec (.of ℂ) ⟶ S} (hq : q₁ = q₂),
        (AbelianScheme.toOverHom (eqToIso (congrArg A.baseChange hq)).hom).left ≫ BoundaryFrame.bcFst A q₂ =
          BoundaryFrame.bcFst A q₁ := by intro q₁ q₂ hq; subst hq; exact Category.id_comp _
    refine bc_hom_ext ?_ ?_
    · rw [Category.assoc, abelianBaseChangeCompIso_hom_left_comp_bcFst, ← Category.assoc,
        abelianBaseChangeIdIso_inv_left_comp_bcFst, Category.id_comp, h_eq_fst (Category.id_comp p).symm]
    · rw [Category.assoc,
        show (AbelianScheme.toOverHom eComp.hom).left ≫ BoundaryFrame.bcSnd A (𝟙 _ ≫ p) =
          BoundaryFrame.bcSnd (A.baseChange p) (𝟙 _) from Over.w (AbelianScheme.toOverHom eComp.hom),
        show (AbelianScheme.toOverHom eId.inv).left ≫ BoundaryFrame.bcSnd (A.baseChange p) (𝟙 _) =
          (A.baseChange p).toOver.hom from Over.w (AbelianScheme.toOverHom eId.inv)]
      exact (Over.w (AbelianScheme.toOverHom (eqToIso (congrArg A.baseChange (Category.id_comp p).symm)).hom)).symm
  have hlu : (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.app ((InvertibleSheaf.pullback p).obj
        (globalHodgeLine S A g)) ≫ (InvertibleSheaf.pullbackComp (𝟙 (Spec (.of ℂ))) p).hom.app
        (globalHodgeLine S A g) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g))
        (Category.id_comp p).symm) := by
    rw [← cancel_mono ((InvertibleSheaf.pullbackComp (𝟙 _) p).inv.app (globalHodgeLine S A g)),
      Category.assoc, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]; rw [Category.comp_id]
    rw [← cancel_mono ((InvertibleSheaf.pullbackId (Spec (.of ℂ))).hom.app _), Category.assoc,
      Iso.inv_hom_id_app, invertiblePullback_left_unitality p (globalHodgeLine S A g),
      eqToHom_trans, eqToHom_refl]
  have hnat := (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.naturality
    (globalHodgeLineBaseChangeIso p A g).hom
  dsimp only [Functor.id_map] at hnat
  have : Etale (AbelianScheme.toOverHom (eId.inv ≫ eComp.hom)).left := etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom (eqToIso (congrArg A.baseChange (Category.id_comp p).symm)).hom).left :=
    isIso_toOverHom_of_isIso _
  have het_eq : (hodgeLineEtaleIso ℂ g eComp.hom).hom ≫ (hodgeLineEtaleIso ℂ g eId.inv).hom =
      (hodgeLineEtaleIso ℂ g (eqToIso (congrArg A.baseChange (Category.id_comp p).symm)).hom).hom := by
    have h0 := congrArg Iso.hom (hodgeLineEtaleIso_comp ℂ g eId.inv eComp.hom)
    dsimp only [Iso.trans_hom] at h0
    rw [← h0]; congr 2
  change ((globalHodgeLineBaseChangeIso p A g).hom ≫
        (InvertibleSheaf.pullbackId (Spec (.of ℂ))).inv.app
          (globalHodgeLine (Spec (.of ℂ)) (A.baseChange p) g)) ≫
      (globalHodgeLinePullbackIso (Spec (.of ℂ)) (A.baseChange p) g ℂ (𝟙 (Spec (.of ℂ)))).hom ≫
      (hodgeLineEtaleIso ℂ g (abelianBaseChangeIdIso (A.baseChange p)).inv).hom =
    (globalHodgeLinePullbackIso S A g ℂ p).hom
  rw [hnat, Category.assoc]
  dsimp only [globalHodgeLineBaseChangeIso]
  rw [globalHodgeLineMapIso_pullback_spec]
  dsimp only [localGlobalHodgeMapIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((InvertibleSheaf.pullbackId _).inv.app _), hlu,
    reassoc_of% hloc, het_eq]
  exact globalHodgeLinePullbackIso_eqToHom A g (Category.id_comp p).symm

end SpecBridge

section RMPullbackTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Complex fiber trivialization of `x^* (globalHodgeLine W ((rmAbelianScheme X).baseChange u) g)`
at `x ≫ u = X.ηU τ`, matching `hodgeLineComplexIso (X.u τ)`. -/
def rmPullbackTriv {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) {W : Scheme.{0}}
    (u : W ⟶ X.U_ab.toScheme) (x : Spec (.of ℂ) ⟶ W) (τ : HilbertHalfSpace F)
    (hx : x ≫ u = X.ηU τ) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange u).toOver.hom :=
      smooth_baseChange _ g u
    (InvertibleSheaf.pullback x).obj
        (globalHodgeLine W ((rmAbelianScheme X).baseChange u) g) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  let g := Module.finrank ℚ F
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange u).toOver.hom :=
    smooth_baseChange _ g u
  haveI : SmoothOfRelativeDimension g (((rmAbelianScheme X).baseChange u).baseChange x).toOver.hom :=
    smooth_baseChange _ g x
  haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
    smooth_baseChange _ g (X.ηU τ)
  let eA : ((rmAbelianScheme X).baseChange u).baseChange x ≅
      (rmAbelianScheme X).baseChange (X.ηU τ) :=
    abelianBaseChangeCompIso (rmAbelianScheme X) u x ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange hx)
  haveI : Etale (AbelianScheme.toOverHom eA.inv).left := isIso_toOverHom_of_isIso eA.inv
  letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver :=
    New.pullbackAddObj (A := X.A_U) (X.ηU τ)
  globalHodgeLineBaseChangeIso x ((rmAbelianScheme X).baseChange u) g ≪≫
    hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA.inv ≪≫
    globalHodgeLineSpecIso ((rmAbelianScheme X).baseChange (X.ηU τ)) g ≪≫
    (hodgeLineComplexIso (X.u τ) (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ) g
      card_infinitePlace_eq_finrank).symm

/-- `globalHodgeLineBaseChangeIso u` composed with `rmPullbackTriv X u x τ hx` matches
`globalHodgeLinePullbackIso` directly on `X.U_ab`. -/
theorem rmPullbackTriv_comp_baseChange {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) {W : Scheme.{0}}
    (u : W ⟶ X.U_ab.toScheme) (x : Spec (.of ℂ) ⟶ W) (τ : HilbertHalfSpace F)
    (hx : x ≫ u = X.ηU τ) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange u).toOver.hom :=
      smooth_baseChange _ g u
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
      smooth_baseChange _ g (X.ηU τ)
    letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver :=
      New.pullbackAddObj (A := X.A_U) (X.ηU τ)
    (InvertibleSheaf.pullbackComp x u).inv.app
          (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g) ≫
        (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso u (rmAbelianScheme X) g).hom ≫
        (rmPullbackTriv X u x τ hx).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
            (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)) hx) ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU τ)).hom ≫
        (hodgeLineComplexIso (X.u τ) (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ) g
          card_infinitePlace_eq_finrank).symm.hom := by
  let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange u).toOver.hom :=
    smooth_baseChange _ g u
  have : SmoothOfRelativeDimension g (((rmAbelianScheme X).baseChange u).baseChange x).toOver.hom :=
    smooth_baseChange _ g x
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (x ≫ u)).toOver.hom :=
    smooth_baseChange _ g (x ≫ u)
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
    smooth_baseChange _ g (X.ηU τ)
  let e1 := abelianBaseChangeCompIso (rmAbelianScheme X) u x
  let e2 := eqToIso (congrArg (rmAbelianScheme X).baseChange hx)
  have : Etale (AbelianScheme.toOverHom e1.hom).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom e1.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom e2.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom (e1 ≪≫ e2).inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom (e2.inv ≫ e1.inv)).left := etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom (e1.inv ≫ e1.hom)).left := etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom (𝟙 ((rmAbelianScheme X).baseChange (x ≫ u)))).left := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
  have hcomp := globalHodgeLineBaseChangeIso_comp u x (rmAbelianScheme X) g
  have hcancel : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e1.hom).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (e1 ≪≫ e2).inv).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e2.inv).hom := by
    have h0 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g e2.inv e1.inv)
    have h1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g e1.inv e1.hom)
    dsimp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv] at h0 h1 ⊢
    rw [h0, ← Category.assoc, ← h1]
    have h2 := congrArg Iso.hom
      ((hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g e1.inv_hom_id).trans
        (hodgeIso_of_etaleIsog_id (Spec (.of ℂ)) _ g))
    exact (congrArg (· ≫ _) h2).trans (Category.id_comp _)
  dsimp only [rmPullbackTriv, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc ((InvertibleSheaf.pullbackComp x u).inv.app _), ← hcomp,
    Category.assoc, Category.assoc, ← Category.assoc (hodgeIso_of_etaleIsog _ g e1.hom).hom,
    hcancel, ← Category.assoc, ← globalHodgeLineBaseChangeIso_eqToHom hx (rmAbelianScheme X) g,
    Category.assoc]
  exact congrArg (eqToHom _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (globalHodgeLineBaseChangeIso_comp_specIso (rmAbelianScheme X) g (X.ηU τ))))

end RMPullbackTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
