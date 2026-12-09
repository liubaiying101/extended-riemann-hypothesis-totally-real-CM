module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberRatioAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SpecHodgeBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TorsionSpreadAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TwoObjEtaleComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeExtensionSpec
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Open-Extension Pointwise Evaluation & Fiber Morphism Match (`GlobalEval/FiberRatioOpenEval`)

1. `eval_openExt_at_pt`: evaluates `e_ext ≪≫ hodgeIso_of_etaleIsog W g πQ` at any complex point
   `p' : Spec ℂ ⟶ U` where the induced fiber isogeny lifts to `rmMoebiusMap 1 γ τ`.
2. `openExtPsi`, `openExtPsi_over`, `openExtPsi_zero`, `fiberMorphOfOver_openExtPsi_eq`:
   constructs the over-`U` morphism `ψ` from `(πQ, φU)` and identifies `fiberMorphOfOver` at any
   point `p' : Spec ℂ ⟶ U` with `eA₁.inv ≫ baseChangeMap (p' ≫ U.ι) πQ ≫ fiberAbelianIsoOfPullback ≫ eA₂.hom`.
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
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section OpenEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
  {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
  {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
  {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
  [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
  [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
  {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}

private lemma abelianIso_inv_hom_left {S : Scheme.{0}} {A B : AbelianScheme S} (e : A ≅ B) :
    (AbelianScheme.toOverHom e.inv).left ≫ (AbelianScheme.toOverHom e.hom).left = 𝟙 _ := by
  rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, Iso.inv_hom_id]; rfl

/-- Fiber evaluation of `e_ext ≪≫ hodgeIso_of_etaleIsog W g πQ` at any complex point
`p' : Spec (.of ℂ) ⟶ U.toScheme` where the induced isogeny lifts to `rmMoebiusMap 1 γ τ`. -/
theorem eval_openExt_at_pt
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} (u₁ : W ⟶ X₁.U_ab.toScheme) (u₂ : W ⟶ X₂.U_ab.toScheme)
    (Q₀_quot : AbelianScheme W)
    [SmoothOfRelativeDimension (Module.finrank ℚ F) Q₀_quot.toOver.hom]
    (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot)
    [Etale (AbelianScheme.toOverHom πQ).left]
    {U : W.Opens}
    (φU : (Q₀_quot.baseChange U.ι).toScheme ⟶ ((rmAbelianScheme X₂).baseChange u₂).toScheme)
    (H : IsPullback φU (Q₀_quot.baseChange U.ι).toOver.hom
      ((rmAbelianScheme X₂).baseChange u₂).toOver.hom U.ι)
    (hzU : (Q₀_quot.baseChange U.ι).zeroSection ≫ φU =
      U.ι ≫ ((rmAbelianScheme X₂).baseChange u₂).zeroSection)
    (e_ext :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI := smooth_baseChange (rmAbelianScheme X₂) (Module.finrank ℚ F) u₂
      globalHodgeLine W ((rmAbelianScheme X₂).baseChange u₂) (Module.finrank ℚ F) ≅
        globalHodgeLine W Q₀_quot (Module.finrank ℚ F))
    (heU :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI := smooth_baseChange (rmAbelianScheme X₂) (Module.finrank ℚ F) u₂
      haveI := smooth_baseChange Q₀_quot (Module.finrank ℚ F) U.ι
      (InvertibleSheaf.pullback U.ι).map e_ext.hom ≫
          (globalHodgeLineBaseChangeIso U.ι Q₀_quot (Module.finrank ℚ F)).hom =
        (globalHodgeLineMapIso (Module.finrank ℚ F) U.ι φU H hzU).hom)
    (p' : Spec (.of ℂ) ⟶ U.toScheme) {γ : GL (Fin 2) F} {τ : HilbertHalfSpace F}
    (h1 : (p' ≫ U.ι) ≫ u₁ = X₁.ηU τ) (h2 : (p' ≫ U.ι) ≫ u₂ = X₂.ηU (γ • τ))
    (h_exp :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (p' ≫ U.ι) ≪≫
        eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1)
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (p' ≫ U.ι) ≪≫
        eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2)
      let e_p := fiberAbelianIsoOfPullback φU H hzU p'
      ∀ v : RMComplexSpace F,
        (X₁.u τ).expMap v ≫
            AbelianScheme.toOverHom (eA₁.inv ≫ BoundaryFrame.baseChangeMap (p' ≫ U.ι) πQ ≫
              e_p.hom ≫ eA₂.hom) =
          (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ v)) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI := smooth_baseChange (rmAbelianScheme X₁) g u₁
    haveI := smooth_baseChange (rmAbelianScheme X₂) g u₂
    (InvertibleSheaf.pullback (p' ≫ U.ι)).map (e_ext.hom ≫ (hodgeIso_of_etaleIsog W g πQ).hom) ≫
        (rmPullbackTriv X₁ u₁ (p' ≫ U.ι) τ h1).hom =
      (rmPullbackTriv X₂ u₂ (p' ≫ U.ι) (γ • τ) h2).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
  let g := Module.finrank ℚ F
  let x := p' ≫ U.ι
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  have := smooth_baseChange (rmAbelianScheme X₁) g u₁
  have := smooth_baseChange (rmAbelianScheme X₂) g u₂
  have := smooth_baseChange ((rmAbelianScheme X₁).baseChange u₁) g x
  have := smooth_baseChange ((rmAbelianScheme X₂).baseChange u₂) g x
  have := smooth_baseChange Q₀_quot g x
  have := smooth_baseChange (rmAbelianScheme X₁) g (X₁.ηU τ)
  have := smooth_baseChange (rmAbelianScheme X₂) g (X₂.ηU (γ • τ))
  let e_p := fiberAbelianIsoOfPullback φU H hzU p'
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ x ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1)
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ x ≪≫ eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2)
  let π_x := BoundaryFrame.baseChangeMap x πQ
  let ψ_tot := eA₁.inv ≫ π_x ≫ e_p.hom ≫ eA₂.hom
  have : Etale (AbelianScheme.toOverHom e_p.hom).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₁.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₂.hom).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₂.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom π_x).left := etale_baseChangeMap x πQ
  have : Etale (AbelianScheme.toOverHom (e_p.hom ≫ eA₂.hom)).left := etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom (π_x ≫ e_p.hom ≫ eA₂.hom)).left := etale_toOverHom_comp _ _
  have hEt_tot : Etale (AbelianScheme.toOverHom ψ_tot).left := etale_toOverHom_comp _ _
  have hev := hodgeIso_eval_of_openExtension g φU H hzU e_ext heU p' e_p
    (fiberAbelianIsoOfPullback_he_left φU H hzU p')
  have hnat := globalHodgeLineBaseChangeIso_natural x g πQ
  have hcomp_et : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_p.hom).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g π_x).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_tot).hom := by
    have h1' := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₁.inv (π_x ≫ e_p.hom ≫ eA₂.hom))
    have h2' := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g π_x (e_p.hom ≫ eA₂.hom))
    have h3' := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g e_p.hom eA₂.hom)
    dsimp only [Iso.trans_hom] at h1' h2' h3'
    have hcancel : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.hom).hom = 𝟙 _ := by
      have : Etale (AbelianScheme.toOverHom (eA₂.hom ≫ eA₂.inv)).left := etale_toOverHom_comp _ _
      have : Etale (AbelianScheme.toOverHom (𝟙 (((rmAbelianScheme X₂).baseChange u₂).baseChange x))).left := by
        rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
      exact congrArg Iso.hom
        ((hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₂.hom eA₂.inv).symm.trans
          ((hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g eA₂.hom_inv_id).trans
            (hodgeIso_of_etaleIsog_id (Spec (.of ℂ)) _ g)))
    rw [h1', h2', h3', ← Category.assoc (hodgeIso_of_etaleIsog _ g eA₂.inv).hom,
      ← Category.assoc (hodgeIso_of_etaleIsog _ g eA₂.inv).hom,
      ← Category.assoc (hodgeIso_of_etaleIsog _ g eA₂.inv).hom, hcancel, Category.id_comp, Category.assoc]
  let add₁ : New.AddObj ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)).toOver :=
    New.pullbackAddObj (A := X₁.A_U) (X₁.ηU τ)
  let add₂ : New.AddObj ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))).toOver :=
    New.pullbackAddObj (A := X₂.A_U) (X₂.ηU (γ • τ))
  have hdet := @hodgeLineEtaleIso_complex_of_unif_two F _ _
    ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)) ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ)))
    add₁ add₂ g _ _ card_infinitePlace_eq_finrank
    (X₁.u τ) (X₂.u (γ • τ))
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₁ τ)
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₂ (γ • τ))
    ψ_tot hEt_tot (GlobalAssembly.rmMoebiusEquiv γ τ) h_exp
  let t₁ := (globalHodgeLineSpecIso ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)) g).hom ≫
    (hodgeLineComplexIso (X₁.u τ) (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₁ τ) g
      card_infinitePlace_eq_finrank).symm.hom
  let t₂ := (globalHodgeLineSpecIso ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))) g).hom ≫
    (hodgeLineComplexIso (X₂.u (γ • τ)) (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₂ (γ • τ)) g
      card_infinitePlace_eq_finrank).symm.hom
  have hdet' : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_tot).hom ≫ t₁ =
      t₂ ≫ ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
    dsimp only [t₁, t₂]
    rw [← Category.assoc, hodgeIso_of_etaleIsog_comp_specIso g ψ_tot, Category.assoc, hdet]; rfl
  change ((InvertibleSheaf.pullback x).map (e_ext.hom ≫ (hodgeIso_of_etaleIsog W g πQ).hom)) ≫
      ((globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₁).baseChange u₁) g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom ≫ t₁) =
    ((globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ t₂) ≫
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det))
  calc _ = (InvertibleSheaf.pullback x).map e_ext.hom ≫
        ((InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W g πQ).hom ≫
          (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₁).baseChange u₁) g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom ≫ t₁ := by
          rw [Functor.map_comp]; simp only [Category.assoc]
    _ = ((InvertibleSheaf.pullback x).map e_ext.hom ≫ (globalHodgeLineBaseChangeIso x Q₀_quot g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g π_x).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom ≫ t₁ := by
          rw [hnat]; simp only [Category.assoc]; rfl
    _ = (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
        ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_p.hom).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g π_x).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom) ≫ t₁ := by
          rw [← hev]; simp only [Category.assoc]; rfl
    _ = (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫
        ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_tot).hom ≫ t₁) := by
          rw [hcomp_et]; simp only [Category.assoc]
    _ = _ := by rw [hdet']; simp only [Category.assoc]

/-- Over-`U` morphism `((rmAbelianScheme X₁).baseChange (U.ι ≫ u₁)).toScheme ⟶ (rmAbelianScheme X₂).toScheme`
built from `(πQ, φU)`. -/
def openExtPsi (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} {u₁ : W ⟶ X₁.U_ab.toScheme} {u₂ : W ⟶ X₂.U_ab.toScheme}
    {Q₀_quot : AbelianScheme W} (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot) {U : W.Opens}
    (φU : (Q₀_quot.baseChange U.ι).toScheme ⟶ ((rmAbelianScheme X₂).baseChange u₂).toScheme) :
    ((rmAbelianScheme X₁).baseChange (U.ι ≫ u₁)).toScheme ⟶ (rmAbelianScheme X₂).toScheme :=
  (AbelianScheme.toOverHom (abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ U.ι).inv).left ≫
    (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left ≫
    φU ≫ BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂

theorem openExtPsi_over (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} {u₁ : W ⟶ X₁.U_ab.toScheme} {u₂ : W ⟶ X₂.U_ab.toScheme}
    {Q₀_quot : AbelianScheme W} (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot) {U : W.Opens}
    (φU : (Q₀_quot.baseChange U.ι).toScheme ⟶ ((rmAbelianScheme X₂).baseChange u₂).toScheme)
    (H : IsPullback φU (Q₀_quot.baseChange U.ι).toOver.hom
      ((rmAbelianScheme X₂).baseChange u₂).toOver.hom U.ι) :
    openExtPsi X₁ X₂ πQ φU ≫ (rmAbelianScheme X₂).toOver.hom =
      ((rmAbelianScheme X₁).baseChange (U.ι ≫ u₁)).toOver.hom ≫ (U.ι ≫ u₂) := by
  dsimp only [openExtPsi]
  rw [Category.assoc, Category.assoc, Category.assoc,
    show BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂ ≫ (rmAbelianScheme X₂).toOver.hom =
      ((rmAbelianScheme X₂).baseChange u₂).toOver.hom ≫ u₂ from pullback.condition,
    ← Category.assoc φU, H.w, Category.assoc,
    ← Category.assoc (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left,
    show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left ≫
      (Q₀_quot.baseChange U.ι).toOver.hom = _ from Over.w (AbelianScheme.toOverHom _),
    ← Category.assoc,
    show (AbelianScheme.toOverHom (abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ U.ι).inv).left ≫
      (((rmAbelianScheme X₁).baseChange u₁).baseChange U.ι).toOver.hom = _ from
      Over.w (AbelianScheme.toOverHom _)]

theorem openExtPsi_zero (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} {u₁ : W ⟶ X₁.U_ab.toScheme} {u₂ : W ⟶ X₂.U_ab.toScheme}
    {Q₀_quot : AbelianScheme W} (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot) {U : W.Opens}
    (φU : (Q₀_quot.baseChange U.ι).toScheme ⟶ ((rmAbelianScheme X₂).baseChange u₂).toScheme)
    (hzU : (Q₀_quot.baseChange U.ι).zeroSection ≫ φU =
      U.ι ≫ ((rmAbelianScheme X₂).baseChange u₂).zeroSection) :
    ((rmAbelianScheme X₁).baseChange (U.ι ≫ u₁)).zeroSection ≫ openExtPsi X₁ X₂ πQ φU =
      (U.ι ≫ u₂) ≫ (rmAbelianScheme X₂).zeroSection := by
  dsimp only [openExtPsi]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    show ((rmAbelianScheme X₁).baseChange (U.ι ≫ u₁)).zeroSection ≫
      (AbelianScheme.toOverHom (abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ U.ι).inv).left = _ from
      congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom _)),
    show (((rmAbelianScheme X₁).baseChange u₁).baseChange U.ι).zeroSection ≫
      (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left = _ from
      congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom _)),
    hzU, Category.assoc, zeroSection_bcFst, Category.assoc]

/-- Identifies `fiberMorphOfOver` of `openExtPsi` at `p' : Spec (.of ℂ) ⟶ U.toScheme` with
`eA₁.inv ≫ baseChangeMap (p' ≫ U.ι) πQ ≫ (fiberAbelianIsoOfPullback φU H hzU p').hom ≫ eA₂.hom`. -/
theorem fiberMorphOfOver_openExtPsi_eq (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} {u₁ : W ⟶ X₁.U_ab.toScheme} {u₂ : W ⟶ X₂.U_ab.toScheme}
    {Q₀_quot : AbelianScheme W} (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot)
    {U : W.Opens}
    (φU : (Q₀_quot.baseChange U.ι).toScheme ⟶ ((rmAbelianScheme X₂).baseChange u₂).toScheme)
    (H : IsPullback φU (Q₀_quot.baseChange U.ι).toOver.hom
      ((rmAbelianScheme X₂).baseChange u₂).toOver.hom U.ι)
    (hzU : (Q₀_quot.baseChange U.ι).zeroSection ≫ φU =
      U.ι ≫ ((rmAbelianScheme X₂).baseChange u₂).zeroSection)
    {p' : Spec (.of ℂ) ⟶ U.toScheme} {η₁ : Spec (.of ℂ) ⟶ X₁.U_ab.toScheme}
    {η₂ : Spec (.of ℂ) ⟶ X₂.U_ab.toScheme}
    (h1 : p' ≫ (U.ι ≫ u₁) = η₁) (h2 : p' ≫ (U.ι ≫ u₂) = η₂) :
    let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (p' ≫ U.ι) ≪≫
      eqToIso (congrArg (rmAbelianScheme X₁).baseChange (by rw [Category.assoc]; exact h1))
    let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (p' ≫ U.ι) ≪≫
      eqToIso (congrArg (rmAbelianScheme X₂).baseChange (by rw [Category.assoc]; exact h2))
    fiberMorphOfOver X₁ X₂ (openExtPsi X₁ X₂ πQ φU) (openExtPsi_over X₁ X₂ πQ φU H) h1 h2 =
      AbelianScheme.toOverHom (eA₁.inv ≫ BoundaryFrame.baseChangeMap (p' ≫ U.ι) πQ ≫
        (fiberAbelianIsoOfPullback φU H hzU p').hom ≫ eA₂.hom) := by
  intro eA₁ eA₂
  let A₁ := (rmAbelianScheme X₁).baseChange u₁; let A₂ := (rmAbelianScheme X₂).baseChange u₂
  let eComp₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ U.ι
  apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
  · let lift_f : ((rmAbelianScheme X₁).baseChange η₁).toScheme ⟶
        ((rmAbelianScheme X₁).baseChange (U.ι ≫ u₁)).toScheme :=
      pullback.lift (BoundaryFrame.bcFst (rmAbelianScheme X₁) η₁)
        (((rmAbelianScheme X₁).baseChange η₁).toOver.hom ≫ p')
        (by rw [Category.assoc, h1]; exact pullback.condition)
    have hL : (fiberMorphOfOver X₁ X₂ (openExtPsi X₁ X₂ πQ φU) (openExtPsi_over X₁ X₂ πQ φU H) h1 h2).left ≫
        BoundaryFrame.bcFst (rmAbelianScheme X₂) η₂ = lift_f ≫ openExtPsi X₁ X₂ πQ φU :=
      pullback.lift_fst _ _ _
    rw [hL, AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp,
      Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, Category.assoc]
    have heA₂_fst : (AbelianScheme.toOverHom eA₂.hom).left ≫ BoundaryFrame.bcFst (rmAbelianScheme X₂) η₂ =
        BoundaryFrame.bcFst A₂ (p' ≫ U.ι) ≫ BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂ := by
      dsimp only [eA₂, Iso.trans_hom]; rw [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
      have htr : ∀ {k₁ k₂ : Spec (.of ℂ) ⟶ X₂.U_ab.toScheme} (hk : k₁ = k₂),
          (AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X₂).baseChange hk)).hom).left ≫
            BoundaryFrame.bcFst (rmAbelianScheme X₂) k₂ = BoundaryFrame.bcFst (rmAbelianScheme X₂) k₁ := by
        intro _ _ hk; subst hk; exact Category.id_comp _
      rw [htr (by rw [Category.assoc]; exact h2), abelianBaseChangeCompIso_hom_left_comp_bcFst]
    rw [heA₂_fst, ← Category.assoc (AbelianScheme.toOverHom (fiberAbelianIsoOfPullback φU H hzU p').hom).left]
    dsimp only [openExtPsi]
    rw [← Category.assoc _ _ (BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂),
      ← Category.assoc _ _ (BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂),
      ← Category.assoc _ _ (BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂),
      ← Category.assoc _ _ (BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂),
      ← Category.assoc _ _ (BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂)]
    refine congrArg (· ≫ BoundaryFrame.bcFst (rmAbelianScheme X₂) u₂) ?_
    have hcomp_π : BoundaryFrame.baseChangeMap p' (BoundaryFrame.baseChangeMap U.ι πQ) ≫
        (abelianBaseChangeCompIso Q₀_quot U.ι p').hom =
        (abelianBaseChangeCompIso A₁ U.ι p').hom ≫ BoundaryFrame.baseChangeMap (p' ≫ U.ι) πQ := by
      apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left, Over.comp_left]
      refine bc_hom_ext ?_ ?_
      · rw [Category.assoc, abelianBaseChangeCompIso_hom_left_comp_bcFst, ← Category.assoc,
          show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap p' (BoundaryFrame.baseChangeMap U.ι πQ))).left ≫
            BoundaryFrame.bcFst (Q₀_quot.baseChange U.ι) p' =
            BoundaryFrame.bcFst (A₁.baseChange U.ι) p' ≫
              (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left from pullback.lift_fst _ _ _,
          Category.assoc, show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left ≫
            BoundaryFrame.bcFst Q₀_quot U.ι = BoundaryFrame.bcFst A₁ U.ι ≫ (AbelianScheme.toOverHom πQ).left from
            pullback.lift_fst _ _ _,
          Category.assoc, show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (p' ≫ U.ι) πQ)).left ≫
            BoundaryFrame.bcFst Q₀_quot (p' ≫ U.ι) =
            BoundaryFrame.bcFst A₁ (p' ≫ U.ι) ≫ (AbelianScheme.toOverHom πQ).left from pullback.lift_fst _ _ _,
          ← Category.assoc (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').hom).left,
          abelianBaseChangeCompIso_hom_left_comp_bcFst, Category.assoc]
      · rw [Category.assoc,
          show (AbelianScheme.toOverHom (abelianBaseChangeCompIso Q₀_quot U.ι p').hom).left ≫
            BoundaryFrame.bcSnd Q₀_quot (p' ≫ U.ι) = BoundaryFrame.bcSnd (Q₀_quot.baseChange U.ι) p' from
            Over.w (AbelianScheme.toOverHom _),
          show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap p' (BoundaryFrame.baseChangeMap U.ι πQ))).left ≫
            BoundaryFrame.bcSnd (Q₀_quot.baseChange U.ι) p' = BoundaryFrame.bcSnd (A₁.baseChange U.ι) p' from
            Over.w (AbelianScheme.toOverHom _),
          Category.assoc, show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (p' ≫ U.ι) πQ)).left ≫
            BoundaryFrame.bcSnd Q₀_quot (p' ≫ U.ι) = BoundaryFrame.bcSnd A₁ (p' ≫ U.ι) from
            Over.w (AbelianScheme.toOverHom _),
          show (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').hom).left ≫
            BoundaryFrame.bcSnd A₁ (p' ≫ U.ι) = BoundaryFrame.bcSnd (A₁.baseChange U.ι) p' from
            Over.w (AbelianScheme.toOverHom _)]
    have hcomp_πL := congrArg (fun k ↦ (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').inv).left ≫
      (AbelianScheme.toOverHom k).left) hcomp_π
    rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left, Over.comp_left,
      ← Category.assoc _ (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').hom).left,
      abelianIso_inv_hom_left, Category.id_comp] at hcomp_πL
    rw [← hcomp_πL, Category.assoc, Category.assoc,
      fiberAbelianIsoOfPullback_he_left φU H hzU p',
      ← Category.assoc _ (BoundaryFrame.bcFst (Q₀_quot.baseChange U.ι) p') φU,
      show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap p' (BoundaryFrame.baseChangeMap U.ι πQ))).left ≫
        BoundaryFrame.bcFst (Q₀_quot.baseChange U.ι) p' =
        BoundaryFrame.bcFst (A₁.baseChange U.ι) p' ≫
          (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left from pullback.lift_fst _ _ _,
      Category.assoc]
    have hleft : lift_f ≫ (AbelianScheme.toOverHom eComp₁.inv).left =
        (AbelianScheme.toOverHom eA₁.inv).left ≫
          (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').inv).left ≫
          BoundaryFrame.bcFst (A₁.baseChange U.ι) p' := by
      have : Mono (AbelianScheme.toOverHom eComp₁.hom).left :=
        have : IsIso (AbelianScheme.toOverHom eComp₁.hom).left := isIso_left_of_abelianIso eComp₁
        inferInstance
      refine (cancel_mono (AbelianScheme.toOverHom eComp₁.hom).left).mp ?_
      rw [Category.assoc, abelianIso_inv_hom_left, Category.comp_id]
      refine bc_hom_ext ?_ ?_
      · rw [show lift_f ≫ BoundaryFrame.bcFst (rmAbelianScheme X₁) (U.ι ≫ u₁) =
            BoundaryFrame.bcFst (rmAbelianScheme X₁) η₁ from pullback.lift_fst _ _ _,
          Category.assoc, Category.assoc, Category.assoc,
          abelianBaseChangeCompIso_hom_left_comp_bcFst (rmAbelianScheme X₁) u₁ U.ι,
          ← Category.assoc (BoundaryFrame.bcFst (A₁.baseChange U.ι) p'),
          ← abelianBaseChangeCompIso_hom_left_comp_bcFst A₁ U.ι p']
        simp only [Category.assoc]
        rw [← Category.assoc (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').inv).left,
          abelianIso_inv_hom_left, Category.id_comp,
          ← abelianBaseChangeCompIso_hom_left_comp_bcFst (rmAbelianScheme X₁) u₁ (p' ≫ U.ι)]
        dsimp only [eA₁, Iso.trans_inv]
        rw [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc,
          ← Category.assoc _ (AbelianScheme.toOverHom (abelianBaseChangeCompIso _ _ _).hom).left,
          abelianIso_inv_hom_left, Category.id_comp]
        have htr : ∀ {k₁ k₂ : Spec (.of ℂ) ⟶ X₁.U_ab.toScheme} (hk : k₁ = k₂),
            (AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X₁).baseChange hk)).inv).left ≫
              BoundaryFrame.bcFst (rmAbelianScheme X₁) k₁ = BoundaryFrame.bcFst (rmAbelianScheme X₁) k₂ := by
          intro _ _ hk; subst hk; exact Category.id_comp _
        exact (htr (by rw [Category.assoc]; exact h1)).symm
      · rw [show lift_f ≫ BoundaryFrame.bcSnd (rmAbelianScheme X₁) (U.ι ≫ u₁) =
            ((rmAbelianScheme X₁).baseChange η₁).toOver.hom ≫ p' from pullback.lift_snd _ _ _,
          Category.assoc, Category.assoc, Category.assoc,
          show (AbelianScheme.toOverHom eComp₁.hom).left ≫ BoundaryFrame.bcSnd (rmAbelianScheme X₁) (U.ι ≫ u₁) =
            BoundaryFrame.bcSnd A₁ U.ι from Over.w (AbelianScheme.toOverHom eComp₁.hom),
          show BoundaryFrame.bcFst (A₁.baseChange U.ι) p' ≫ BoundaryFrame.bcSnd A₁ U.ι =
            BoundaryFrame.bcSnd (A₁.baseChange U.ι) p' ≫ p' from pullback.condition,
          ← Category.assoc _ (BoundaryFrame.bcSnd (A₁.baseChange U.ι) p'),
          show (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₁ U.ι p').inv).left ≫
            BoundaryFrame.bcSnd (A₁.baseChange U.ι) p' = BoundaryFrame.bcSnd A₁ (p' ≫ U.ι) from Over.w _,
          ← Category.assoc,
          show (AbelianScheme.toOverHom eA₁.inv).left ≫ BoundaryFrame.bcSnd A₁ (p' ≫ U.ι) =
            ((rmAbelianScheme X₁).baseChange η₁).toOver.hom from Over.w _]
    simpa only [Category.assoc] using congrArg (· ≫ (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap U.ι πQ)).left ≫ φU) hleft
  · exact (Over.w _).trans (Over.w _).symm
end OpenEval
end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
