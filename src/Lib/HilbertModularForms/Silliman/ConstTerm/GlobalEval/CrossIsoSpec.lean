module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberRatioBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SpecHodgeBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinInst
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.AnalyticEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TwoObjEtaleComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossComponentIsog
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossComponentIsogBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeExtensionSpec
import Mathlib.Tactic.HaveI

/-!
# Cross-Component Hodge Isomorphism with Full Complex Spec (`GlobalEval/CrossIsoSpec`)

1. `eval_at_pt_of_hodgeIso`: pointwise fiber determinant evaluation at any `x : Spec ℂ ⟶ W`
   where `e_ext` agrees with `e_p` via `globalHodgeLineBaseChangeIso` and `πQ ≫ e_p` lifts to
   `rmMoebiusMap 1 γ τ`.
2. `hodgeIso_extension_eval_at_genericComplexPt`: extracts the generic-point pullback identity of
   `exists_hodgeIso_extension_of_autInvariant_spec` at `x = genericComplexPt eSpec`, `e_p = eℂ`.
3. `crossOrbitHodgeIso_autInv_with_exp`, `crossOrbitHodgeIsoSpec`, and
   `crossOrbitHodgeIsoSpec_fiber_det_all_tau`: cross-component Hodge isomorphism on `W` retaining
   the `rmMoebiusMap` complex spec and satisfying the fiber determinant formula for ALL `τ : ℍ^F`.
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
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section GenericPointEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Fiber evaluation of `e_ext ≪≫ hodgeIso_of_etaleIsog W g πQ` at any point `x : Spec ℂ ⟶ W`
where `e_ext` matches `e_p` via `globalHodgeLineBaseChangeIso` and `πQ ≫ e_p` lifts to
`rmMoebiusMap 1 γ τ`. -/
theorem eval_at_pt_of_hodgeIso
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} (u₁ : W ⟶ X₁.U_ab.toScheme) (u₂ : W ⟶ X₂.U_ab.toScheme)
    (Q₀_quot : AbelianScheme W) [SmoothOfRelativeDimension (Module.finrank ℚ F) Q₀_quot.toOver.hom]
    (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot) [Etale (AbelianScheme.toOverHom πQ).left]
    (x : Spec (.of ℂ) ⟶ W)
    (e_p : Q₀_quot.baseChange x ≅ ((rmAbelianScheme X₂).baseChange u₂).baseChange x)
    (e_ext :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI := smooth_baseChange (rmAbelianScheme X₂) (Module.finrank ℚ F) u₂
      globalHodgeLine W ((rmAbelianScheme X₂).baseChange u₂) (Module.finrank ℚ F) ≅
        globalHodgeLine W Q₀_quot (Module.finrank ℚ F))
    (hev :
      let g := Module.finrank ℚ F
      haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI := smooth_baseChange (rmAbelianScheme X₂) g u₂
      haveI := smooth_baseChange ((rmAbelianScheme X₂).baseChange u₂) g x
      haveI := smooth_baseChange Q₀_quot g x
      haveI : Etale (AbelianScheme.toOverHom e_p.hom).left := isIso_toOverHom_of_isIso e_p.hom
      (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_p.hom).hom =
        (InvertibleSheaf.pullback x).map e_ext.hom ≫ (globalHodgeLineBaseChangeIso x Q₀_quot g).hom)
    {γ : GL (Fin 2) F} {τ : HilbertHalfSpace F}
    (h1 : x ≫ u₁ = X₁.ηU τ) (h2 : x ≫ u₂ = X₂.ηU (γ • τ))
    (h_exp :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ x ≪≫
        eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1)
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ x ≪≫
        eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2)
      ∀ v : RMComplexSpace F,
        (X₁.u τ).expMap v ≫
            AbelianScheme.toOverHom (eA₁.inv ≫ BoundaryFrame.baseChangeMap x πQ ≫ e_p.hom ≫ eA₂.hom) =
          (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ v)) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI := smooth_baseChange (rmAbelianScheme X₁) g u₁
    haveI := smooth_baseChange (rmAbelianScheme X₂) g u₂
    (InvertibleSheaf.pullback x).map (e_ext.hom ≫ (hodgeIso_of_etaleIsog W g πQ).hom) ≫
        (rmPullbackTriv X₁ u₁ x τ h1).hom =
      (rmPullbackTriv X₂ u₂ x (γ • τ) h2).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
  intro g
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim; have : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  have := smooth_baseChange (rmAbelianScheme X₁) g u₁; have := smooth_baseChange (rmAbelianScheme X₂) g u₂
  have := smooth_baseChange ((rmAbelianScheme X₁).baseChange u₁) g x; have := smooth_baseChange ((rmAbelianScheme X₂).baseChange u₂) g x
  have := smooth_baseChange Q₀_quot g x; have := smooth_baseChange (rmAbelianScheme X₁) g (X₁.ηU τ); have := smooth_baseChange (rmAbelianScheme X₂) g (X₂.ηU (γ • τ))
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ x ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1)
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ x ≪≫ eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2)
  let π_x := BoundaryFrame.baseChangeMap x πQ; let ψ_tot := eA₁.inv ≫ π_x ≫ e_p.hom ≫ eA₂.hom
  have : Etale (AbelianScheme.toOverHom e_p.hom).left := isIso_toOverHom_of_isIso _; have : Etale (AbelianScheme.toOverHom eA₁.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₂.hom).left := isIso_toOverHom_of_isIso _; have : Etale (AbelianScheme.toOverHom eA₂.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom π_x).left := etale_baseChangeMap x πQ; have : Etale (AbelianScheme.toOverHom (e_p.hom ≫ eA₂.hom)).left := etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom (π_x ≫ e_p.hom ≫ eA₂.hom)).left := etale_toOverHom_comp _ _; have hEt_tot : Etale (AbelianScheme.toOverHom ψ_tot).left := etale_toOverHom_comp _ _
  have hnat := globalHodgeLineBaseChangeIso_natural x g πQ
  have hcomp_et : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_p.hom).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g π_x).hom ≫ (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_tot).hom := by
    have h1' := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₁.inv (π_x ≫ e_p.hom ≫ eA₂.hom))
    have h2' := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g π_x (e_p.hom ≫ eA₂.hom))
    have h3' := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g e_p.hom eA₂.hom)
    dsimp only [Iso.trans_hom] at h1' h2' h3'
    have hcancel : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.hom).hom = 𝟙 _ := by
      have : Etale (AbelianScheme.toOverHom (eA₂.hom ≫ eA₂.inv)).left := etale_toOverHom_comp _ _
      have : Etale (AbelianScheme.toOverHom (𝟙 (((rmAbelianScheme X₂).baseChange u₂).baseChange x))).left := by
        rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
      exact congrArg Iso.hom ((hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₂.hom eA₂.inv).symm.trans
        ((hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g eA₂.hom_inv_id).trans (hodgeIso_of_etaleIsog_id (Spec (.of ℂ)) _ g)))
    rw [h1', h2', h3', ← Category.assoc (hodgeIso_of_etaleIsog _ g eA₂.inv).hom,
      ← Category.assoc (hodgeIso_of_etaleIsog _ g eA₂.inv).hom,
      ← Category.assoc (hodgeIso_of_etaleIsog _ g eA₂.inv).hom, hcancel, Category.id_comp, Category.assoc]
  let add₁ : New.AddObj ((Over.pullback (X₁.ηU τ)).obj X₁.A_U) := New.pullbackAddObj (X₁.ηU τ)
  let add₂ : New.AddObj ((Over.pullback (X₂.ηU (γ • τ))).obj X₂.A_U) := New.pullbackAddObj (X₂.ηU (γ • τ))
  let _ : New.AddObj ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)).toOver := add₁
  let _ : New.AddObj ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))).toOver := add₂
  let u₁_τ : New.Uniformisation ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)).toOver (RMComplexSpace F) := X₁.u τ
  let u₂_τ : New.Uniformisation ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))).toOver (RMComplexSpace F) := X₂.u (γ • τ)
  have hdet := @hodgeLineEtaleIso_complex_of_unif_two F _ _
    ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)) ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ)))
    add₁ add₂ g _ _ card_infinitePlace_eq_finrank u₁_τ u₂_τ
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₁ τ)
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₂ (γ • τ))
    ψ_tot hEt_tot (GlobalAssembly.rmMoebiusEquiv γ τ) h_exp
  let t₁ := (globalHodgeLineSpecIso ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)) g).hom ≫
    (hodgeLineComplexIso u₁_τ (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₁ τ) g card_infinitePlace_eq_finrank).symm.hom
  let t₂ := (globalHodgeLineSpecIso ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))) g).hom ≫
    (hodgeLineComplexIso u₂_τ (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X₂ (γ • τ)) g card_infinitePlace_eq_finrank).symm.hom
  have hdet' : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_tot).hom ≫ t₁ =
      t₂ ≫ ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
    dsimp only [t₁, t₂]; rw [← Category.assoc, hodgeIso_of_etaleIsog_comp_specIso g ψ_tot, Category.assoc, hdet]; rfl
  change (InvertibleSheaf.pullback x).map (e_ext.hom ≫ (hodgeIso_of_etaleIsog W g πQ).hom) ≫
      ((globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₁).baseChange u₁) g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom ≫ t₁) =
    ((globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ t₂) ≫ _
  calc _ = (InvertibleSheaf.pullback x).map e_ext.hom ≫
        ((InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W g πQ).hom ≫
          (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₁).baseChange u₁) g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom ≫ t₁ := by rw [Functor.map_comp]; simp only [Category.assoc]
    _ = ((InvertibleSheaf.pullback x).map e_ext.hom ≫ (globalHodgeLineBaseChangeIso x Q₀_quot g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g π_x).hom ≫ (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom ≫ t₁ := by
          rw [hnat]; simp only [Category.assoc]; rfl
    _ = (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
        ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_p.hom).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g π_x).hom ≫ (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom) ≫ t₁ := by
          rw [← hev]; simp only [Category.assoc]; rfl
    _ = (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X₂).baseChange u₂) g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_tot).hom ≫ t₁) := by
          rw [hcomp_et]; simp only [Category.assoc]
    _ = _ := by rw [hdet']; simp only [Category.assoc]

omit [NumberField.IsTotallyReal F] in
/-- Generic-point pullback identity from the witnesses of `exists_hodgeIso_extension_of_autInvariant_spec`. -/
theorem hodgeIso_extension_eval_at_genericComplexPt_of_witness
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (A B : AbelianScheme W) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (eℂ : B.baseChange (genericComplexPt eSpec) ≅ A.baseChange (genericComplexPt eSpec))
    (eK : pullback B.toOver.hom (genericPt W) ≅ pullback A.toOver.hom (genericPt W))
    (heK_snd : eK.hom ≫ pullback.snd A.toOver.hom (genericPt W) = pullback.snd B.toOver.hom (genericPt W))
    (e : globalHodgeLine W A g ≅ globalHodgeLine W B g)
    (heK_bc : Descent.baseChangeMap (K := K) (L := ℂ) eK.hom
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eSpec.hom) heK_snd)) =
      (genericBaseChangeIso eSpec B).hom ≫ (AbelianScheme.toOverHom eℂ.hom).left ≫
        (genericBaseChangeIso eSpec A).inv)
    (he_eval : ∀ (q' : Spec (.of ℂ) ⟶ Spec W.functionField) {η' : Spec (.of ℂ) ⟶ W}
      (hη' : q' ≫ genericPt W = η') (e_η' : B.baseChange η' ≅ A.baseChange η'),
      (AbelianScheme.toOverHom e_η'.hom).left ≫ BoundaryFrame.bcFst A η' =
          pullback.lift (BoundaryFrame.bcFst B η') (BoundaryFrame.bcSnd B η' ≫ q')
            (by rw [Category.assoc, hη']; exact pullback.condition) ≫
            eK.hom ≫ pullback.fst A.toOver.hom (genericPt W) →
        haveI := smooth_baseChange A g η'; haveI := smooth_baseChange B g η'
        haveI : Etale (AbelianScheme.toOverHom e_η'.hom).left := isIso_toOverHom_of_isIso e_η'.hom
        (globalHodgeLineBaseChangeIso η' A g).hom ≫ (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_η'.hom).hom =
          (InvertibleSheaf.pullback η').map e.hom ≫ (globalHodgeLineBaseChangeIso η' B g).hom) :
    haveI := smooth_baseChange A g (genericComplexPt eSpec)
    haveI := smooth_baseChange B g (genericComplexPt eSpec)
    haveI : Etale (AbelianScheme.toOverHom eℂ.hom).left := isIso_toOverHom_of_isIso eℂ.hom
    (globalHodgeLineBaseChangeIso (genericComplexPt eSpec) A g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eℂ.hom).hom =
      (InvertibleSheaf.pullback (genericComplexPt eSpec)).map e.hom ≫
        (globalHodgeLineBaseChangeIso (genericComplexPt eSpec) B g).hom := by
  let q' : Spec (.of ℂ) ⟶ Spec W.functionField := specAlgMap K ℂ ≫ eSpec.inv
  have hq' : q' ≫ genericPt W = genericComplexPt eSpec := Category.assoc ..
  refine he_eval q' hq' eℂ ?_
  have hlift : pullback.lift (BoundaryFrame.bcFst B (genericComplexPt eSpec))
        (BoundaryFrame.bcSnd B (genericComplexPt eSpec) ≫ q')
        (by rw [Category.assoc, hq']; exact pullback.condition) =
      (genericBaseChangeIso eSpec B).inv ≫
        pullback.fst (genericFiberOver eSpec B) (specAlgMap K ℂ) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, ← genericBaseChangeIso_hom_fst, Iso.inv_hom_id_assoc]
    · rw [pullback.lift_snd, Category.assoc]
      have h1 : pullback.fst (genericFiberOver eSpec B) (specAlgMap K ℂ) ≫
            pullback.snd B.toOver.hom (genericPt W) =
          pullback.snd (genericFiberOver eSpec B) (specAlgMap K ℂ) ≫ q' := by
        have hg : pullback.snd B.toOver.hom (genericPt W) = genericFiberOver eSpec B ≫ eSpec.inv := by
          dsimp only [genericFiberOver]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [hg, ← Category.assoc, pullback.condition, Category.assoc]
      rw [h1, ← Category.assoc (genericBaseChangeIso eSpec B).inv, genericBaseChangeIso_inv_snd]
  have heK_over : eK.hom ≫ genericFiberOver eSpec A = genericFiberOver eSpec B :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eSpec.hom) heK_snd)
  rw [hlift, Category.assoc, ← Category.assoc (pullback.fst ..),
    ← Descent.baseChangeMap_fst (K := K) (L := ℂ) eK.hom heK_over, heK_bc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← genericBaseChangeIso_hom_fst, Iso.inv_hom_id_assoc]

end GenericPointEval

section CrossOrbitWithSpec

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
  {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
  {n₁ r n₂ : ℕ} {hn₁ : Odd n₁} {hr : Odd r} {hr3 : 3 ≤ r} {hn₂ : Odd n₂} {i₁ i₂ : ℕ}
  [Fintype (RMLevelIndex P₁ e₁ (r * r * n₁))] [Finite (RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁)))]
  [Fintype (RMLevelIndex P₂ e₂ (r * r * n₂))] [Finite (RMLevelIndex P₂ e₂ (r ^ i₂ * (r * r * n₂)))]
  {OGlob : Type} [CommRing OGlob] [IsNoetherianRing OGlob] {ιO : OGlob →+* ℂ}
  {C₁ : RMLevelClosure P₁ he₁ hn₁ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₁ ιO}
  {C₂ : RMLevelClosure P₂ he₂ hn₂ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₂ ιO}

/-- Existence of a cross-component global Hodge line isomorphism `globalHodgeLine W A_j g ≅
globalHodgeLine W A₀ g` satisfying the fiber determinant formula at EVERY `τ : HilbertHalfSpace F`. -/
theorem exists_crossOrbitHodgeIsoSpec (hpad : RMHasPadding F r 1)
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r * r * n₁)) : OGlob))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r * r * n₂)) : OGlob))
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    [Algebra ↥W.functionField ℂ] (eSpec : Spec W.functionField ≅ Spec (.of ↥W.functionField))
    (u₀ : W ⟶ X₁.U_ab.toScheme) (u_j : W ⟶ X₂.U_ab.toScheme)
    (τ₁ : HilbertHalfSpace F) {γ_j : GL (Fin 2) F} (hγ_j : γ_j ∈ GL2Plus F)
    {𝔞_j : Ideal (𝓞 F)} (h𝔞_j : 𝔞_j ≠ ⊥) (hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤)))
    (hlat_j : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ_j⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞_j • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hη₀ : genericComplexPt eSpec ≫ u₀ = X₁.ηU τ₁) (hη_j : genericComplexPt eSpec ≫ u_j = X₂.ηU (γ_j • τ₁)) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI := smooth_baseChange (rmAbelianScheme X₁) g u₀
    haveI := smooth_baseChange (rmAbelianScheme X₂) g u_j
    ∃ e_iso : globalHodgeLine W ((rmAbelianScheme X₂).baseChange u_j) g ≅
        globalHodgeLine W ((rmAbelianScheme X₁).baseChange u₀) g,
      ∀ {Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) (pY : Y ⟶ W)
        (D : ComplexUniformisationData F Y ⊤ sY)
        (_hτ₁ : (D.η τ₁ ≫ (⊤ : Y.Opens).ι) ≫ pY = genericComplexPt eSpec)
        (hη₁ : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u₀ = X₁.ηU τ)
        (hη₂ : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u_j = X₂.ηU (γ_j • τ))
        (τ : HilbertHalfSpace F),
        let x := (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY
        (InvertibleSheaf.pullback x).map e_iso.hom ≫
            (rmPullbackTriv X₁ u₀ x τ (by rw [Category.assoc]; exact hη₁ τ)).hom =
          (rmPullbackTriv X₂ u_j x (γ_j • τ) (by rw [Category.assoc]; exact hη₂ τ)).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (rmMoebiusMap 1 γ_j τ).toLinearMap.det)) := by
  intro g
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  have := smooth_baseChange (rmAbelianScheme X₁) g u₀; have := smooth_baseChange (rmAbelianScheme X₂) g u_j
  let Q₀ := crossOrbitQuotient X₁ u₀ h𝔞_j hN_j
  have : SmoothOfRelativeDimension g Q₀.quotient.toOver.hom := Q₀.smoothDim
  have : Etale (AbelianScheme.toOverHom Q₀.π).left := Q₀.etale
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₀ (genericComplexPt eSpec) ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange hη₀)
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u_j (genericComplexPt eSpec) ≪≫ eqToIso (congrArg (rmAbelianScheme X₂).baseChange hη_j)
  obtain ⟨φ, φ_d, hM, _, _, _, _, hφ_exp, _, hφ_l, hφ_r, hker⟩ := exists_rm_moebius_ideal_isogeny_cross (hr3₁ := hr3) (hr3₂ := hr3) hpad hpad hT₁ hT₂ X₁ X₂ hγ_j h𝔞_j hlat_j τ₁
  obtain ⟨eℂ₀, heℂ₀⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex_cross X₁ X₂ u₀ (genericComplexPt eSpec) hη₀ Q₀ φ φ_d hM hφ_l hφ_r hker
  let eℂ : Q₀.quotient.baseChange (genericComplexPt eSpec) ≅ ((rmAbelianScheme X₂).baseChange u_j).baseChange (genericComplexPt eSpec) := eℂ₀ ≪≫ eA₂.symm
  have heℂ : AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (genericComplexPt eSpec) Q₀.π ≫ eℂ.hom ≫ eA₂.hom) = AbelianScheme.toOverHom eA₁.hom ≫ φ := by
    dsimp only [eℂ]; rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, eA₂.inv_hom_id, Category.comp_id]; exact heℂ₀
  have heℂ_aut (σ : ℂ ≃ₐ[↥W.functionField] ℂ) :
      semilinearFiberAut Q₀.quotient (autSpec_comp_genericComplexPt eSpec σ) ≫
          (AbelianScheme.toOverHom eℂ.hom).left =
        (AbelianScheme.toOverHom eℂ.hom).left ≫
          semilinearFiberAut ((rmAbelianScheme X₂).baseChange u_j)
            (autSpec_comp_genericComplexPt eSpec σ) := by
    let p₁_K : Spec (.of ↥W.functionField) ⟶ X₁.U_ab.toScheme := eSpec.inv ≫ genericPt W ≫ u₀
    have hp₁ : specAlgMap ↥W.functionField ℂ ≫ p₁_K = X₁.ηU τ₁ := by
      dsimp only [p₁_K]; rw [← Category.assoc, ← Category.assoc]; exact hη₀
    have hσ₂ : New.specMap σ.toRingHom ≫ X₂.ηU (γ_j • τ₁) = X₂.ηU (γ_j • τ₁) := by
      rw [← hη_j, ← Category.assoc, autSpec_comp_genericComplexPt eSpec σ]
    have hφ_comm :
        have hσ₁ : New.specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by
          rw [← hp₁, ← Category.assoc]; exact congrArg (· ≫ p₁_K) (autSpec_hom_specAlgMap σ)
        (X₁.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X₂.fiberMap hσ₂).left :=
      fiberMap_comm_rm_moebius_isogeny_cross (hr3 := hr3) hpad hT₁ hT₂
        X₁ X₂ p₁_K hγ_j h𝔞_j hlat_j hp₁ σ hσ₂ φ hφ_exp
    exact autInvariant_idealQuotient_iso_cross X₁ X₂ u₀ u_j (genericComplexPt eSpec)
      hη₀ hη_j Q₀ eℂ φ heℂ (autSpec_comp_genericComplexPt eSpec σ) hφ_comm
  have h_exp : ∀ v : RMComplexSpace F,
      (X₁.u τ₁).expMap v ≫ AbelianScheme.toOverHom (eA₁.inv ≫
          BoundaryFrame.baseChangeMap (genericComplexPt eSpec) Q₀.π ≫ eℂ.hom ≫ eA₂.hom) =
        (X₂.u (γ_j • τ₁)).expMap (rmMoebiusMap 1 γ_j τ₁ v) := fun v ↦ by
    let φ' : ((rmAbelianScheme X₁).baseChange (X₁.ηU τ₁)).toOver ⟶
        ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ_j • τ₁))).toOver := φ
    have heℂ' : AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (genericComplexPt eSpec) Q₀.π ≫
          eℂ.hom ≫ eA₂.hom) = AbelianScheme.toOverHom eA₁.hom ≫ φ' := heℂ
    rw [AbelianScheme.toOverHom_comp, heℂ',
      ← Category.assoc (AbelianScheme.toOverHom eA₁.inv) (AbelianScheme.toOverHom eA₁.hom),
      ← AbelianScheme.toOverHom_comp, Iso.inv_hom_id, AbelianScheme.toOverHom_id, Category.id_comp]
    exact hφ_exp v
  obtain ⟨eK, heK_snd, e_ext, heK_bc, he_eval⟩ := exists_hodgeIso_extension_of_autInvariant_spec eSpec ((rmAbelianScheme X₂).baseChange u_j) Q₀.quotient g eℂ heℂ_aut
  have hev := hodgeIso_extension_eval_at_genericComplexPt_of_witness eSpec ((rmAbelianScheme X₂).baseChange u_j) Q₀.quotient g eℂ eK heK_snd e_ext heK_bc he_eval
  have he_at_τ₁ := eval_at_pt_of_hodgeIso X₁ X₂ u₀ u_j Q₀.quotient Q₀.π (genericComplexPt eSpec) eℂ e_ext hev hη₀ hη_j h_exp
  have hlat_sub : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) →
      v ᵥ* (γ_j⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v hv ↦ Submodule.smul_le_right ((hlat_j v).mp hv)
  refine ⟨e_ext ≪≫ hodgeIso_of_etaleIsog W g Q₀.π, fun sY pY D hτ₁ hη₁ hη₂ τ ↦ ?_⟩
  exact hodgeIso_fiber_det_all_tau X₁ X₂ eSpec u₀ u_j hγ_j hlat_sub Q₀.quotient Q₀.π
    eℂ heℂ_aut sY pY D τ₁ hτ₁ hη₁ hη₂ h_exp (e_ext ≪≫ hodgeIso_of_etaleIsog W g Q₀.π) he_at_τ₁ τ

/-- Global Hodge line isomorphism `globalHodgeLine W A_j g ≅ globalHodgeLine W A₀ g` with full
complex fiber determinant specification on all of `ℍ^F`. -/
def crossOrbitHodgeIsoSpec (hpad : RMHasPadding F r 1)
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r * r * n₁)) : OGlob))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r * r * n₂)) : OGlob))
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    [Algebra ↥W.functionField ℂ] (eSpec : Spec W.functionField ≅ Spec (.of ↥W.functionField))
    (u₀ : W ⟶ X₁.U_ab.toScheme) (u_j : W ⟶ X₂.U_ab.toScheme)
    (τ₁ : HilbertHalfSpace F) {γ_j : GL (Fin 2) F} (hγ_j : γ_j ∈ GL2Plus F)
    {𝔞_j : Ideal (𝓞 F)} (h𝔞_j : 𝔞_j ≠ ⊥) (hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤)))
    (hlat_j : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ_j⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞_j • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hη₀ : genericComplexPt eSpec ≫ u₀ = X₁.ηU τ₁) (hη_j : genericComplexPt eSpec ≫ u_j = X₂.ηU (γ_j • τ₁)) :
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI := smooth_baseChange (rmAbelianScheme X₁) (Module.finrank ℚ F) u₀
    haveI := smooth_baseChange (rmAbelianScheme X₂) (Module.finrank ℚ F) u_j
    globalHodgeLine W ((rmAbelianScheme X₂).baseChange u_j) (Module.finrank ℚ F) ≅
      globalHodgeLine W ((rmAbelianScheme X₁).baseChange u₀) (Module.finrank ℚ F) :=
  (exists_crossOrbitHodgeIsoSpec (hr3 := hr3) hpad hT₁ hT₂ X₁ X₂ eSpec
    u₀ u_j τ₁ hγ_j h𝔞_j hN_j hlat_j hη₀ hη_j).choose

/-- Fiber determinant identity for `crossOrbitHodgeIsoSpec` at EVERY `τ : HilbertHalfSpace F`. -/
theorem crossOrbitHodgeIsoSpec_fiber_det_all_tau (hpad : RMHasPadding F r 1)
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r * r * n₁)) : OGlob))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r * r * n₂)) : OGlob))
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    [Algebra ↥W.functionField ℂ] (eSpec : Spec W.functionField ≅ Spec (.of ↥W.functionField))
    (u₀ : W ⟶ X₁.U_ab.toScheme) (u_j : W ⟶ X₂.U_ab.toScheme)
    (τ₁ : HilbertHalfSpace F) {γ_j : GL (Fin 2) F} (hγ_j : γ_j ∈ GL2Plus F)
    {𝔞_j : Ideal (𝓞 F)} (h𝔞_j : 𝔞_j ≠ ⊥) (hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤)))
    (hlat_j : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ_j⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞_j • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hη₀ : genericComplexPt eSpec ≫ u₀ = X₁.ηU τ₁) (hη_j : genericComplexPt eSpec ≫ u_j = X₂.ηU (γ_j • τ₁))
    {Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) (pY : Y ⟶ W)
    (D : ComplexUniformisationData F Y ⊤ sY) (hτ₁ : (D.η τ₁ ≫ (⊤ : Y.Opens).ι) ≫ pY = genericComplexPt eSpec)
    (hη₁ : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u₀ = X₁.ηU τ)
    (hη₂ : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u_j = X₂.ηU (γ_j • τ)) (τ : HilbertHalfSpace F) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI := smooth_baseChange (rmAbelianScheme X₁) g u₀
    haveI := smooth_baseChange (rmAbelianScheme X₂) g u_j
    let e_iso := crossOrbitHodgeIsoSpec (hr3 := hr3) hpad hT₁ hT₂ X₁ X₂ eSpec
      u₀ u_j τ₁ hγ_j h𝔞_j hN_j hlat_j hη₀ hη_j
    let x := (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY
    (InvertibleSheaf.pullback x).map e_iso.hom ≫
        (rmPullbackTriv X₁ u₀ x τ (by rw [Category.assoc]; exact hη₁ τ)).hom =
      (rmPullbackTriv X₂ u_j x (γ_j • τ) (by rw [Category.assoc]; exact hη₂ τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (rmMoebiusMap 1 γ_j τ).toLinearMap.det)) :=
  (exists_crossOrbitHodgeIsoSpec (hr3 := hr3) hpad hT₁ hT₂ X₁ X₂ eSpec
    u₀ u_j τ₁ hγ_j h𝔞_j hN_j hlat_j hη₀ hη_j).choose_spec sY pY D hτ₁ hη₁ hη₂ τ

end CrossOrbitWithSpec

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
