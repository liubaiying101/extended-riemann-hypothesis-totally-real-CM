module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCompare
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SectionClearedDenomAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberTrivReduce
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCompareAux
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
import Mathlib.Tactic.Ring

/-!
# Complex Fiber Comparison Between `orbComplexTriv₁` / `cuspGlobTriv₁` and `evalHodgeRaw`

Compares the global complex weight-`k` evaluation `evalViaTriv₁` along `η_unr_unconditional`
and `liftTriv₁ ... (cuspGlobTriv₁ ...)` (and its specialization `orbComplexTriv₁`) directly
to `evalHodgeRaw` on `(evalDataGlob_trueSetup ...).ofCanonicalEmbedding`:

1. `evalViaTriv₁_trans_smul` / `evalViaTriv₁_congr_smul`: scaling a weight-1 fiber trivialization
   by `specCSmulIso z hz` multiplies weight-`k` `evalViaTriv₁` by `z ^ k`.
2. `evalViaTriv₁_cuspGlob_eq_evalHodgeRaw`: for any narrow class `c`, sheet `(o, q₀)` matching
   `(orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c)`, and `γ_q ∈ GL2Plus F`, with
   `γ := classCrossMat P p 𝔫 c * γ_q` and
   `A_c := ((normFactorScale P (orbitBaseClass 𝔫 o))⁻¹ * discrScale F) ^ Module.finrank ℚ F`,
   ```
   evalViaTriv₁ (η_unr_unconditional ... τ) (liftTriv₁ ... (cuspGlobTriv₁ ... τ)) k s =
     (A_c * automorphyFactor 1 γ τ) ^ k * evalHodgeRaw C k s c (γ • τ).
   ```
3. `evalViaTriv₁_orbComplex_eq_evalHodgeRaw`: specialization to `q : Quotient (cuspDiaSetoid p 𝔫)`
   and `orbComplexTriv₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ScalarAndCompareHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma specCSmulHom_mul_eq (z₁ z₂ : ℂ) :
    specCSmulHom z₁ ≫ specCSmulHom z₂ = specCSmulHom (z₁ * z₂) := by
  apply ObjectProperty.hom_ext
  change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
    (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
  rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm]

/-- Postcomposing a weight-1 fiber trivialization by `specCSmulIso z hz` multiplies weight-`k`
`evalViaTriv₁` by `z ^ k`. -/
theorem evalViaTriv₁_trans_smul {U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (η : Spec (.of ℂ) ⟶ U')
    (t : (InvertibleSheaf.pullback η).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (z : ℂ) (hz : z ≠ 0) (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    evalViaTriv₁ η (t ≪≫ specCSmulIso z hz) k s = z ^ k * evalViaTriv₁ η t k s := by
  have h1 : (t ≪≫ specCSmulIso z hz).hom = t.hom ≫
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z)) := rfl
  have hpow : (TauCeti.tensorPowMapIso (t ≪≫ specCSmulIso z hz) k ≪≫
        TauCeti.tensorPowUnitIso k).hom =
      (TauCeti.tensorPowMapIso t k ≪≫ TauCeti.tensorPowUnitIso k).hom ≫ unitEndPowSpec z k := by
    dsimp only [Iso.trans_hom]
    rw [TauCeti.tensorPowMapIso_hom, h1, TauCeti.tensorPowMap_comp, Category.assoc,
      tensorPowUnitIso_conj_smul z k]
    simp only [TauCeti.tensorPowMapIso_hom, Category.assoc]
  unfold evalViaTriv₁
  let x0 : Γ((Scheme.Modules.pullback η).obj (TauCeti.tensorPow ω k).obj, ⊤) :=
    η.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s
  have hmor : eqToHom (InvertibleSheaf.pullback_obj_obj η (TauCeti.tensorPow ω k)).symm ≫
      ((monoidalTensorPowIso (InvertibleSheaf.pullback η) ω k).hom ≫
        (TauCeti.tensorPowMapIso (t ≪≫ specCSmulIso z hz) k ≪≫
          TauCeti.tensorPowUnitIso k).hom).hom =
      (eqToHom (InvertibleSheaf.pullback_obj_obj η (TauCeti.tensorPow ω k)).symm ≫
        ((monoidalTensorPowIso (InvertibleSheaf.pullback η) ω k).hom ≫
          (TauCeti.tensorPowMapIso t k ≪≫ TauCeti.tensorPowUnitIso k).hom).hom) ≫
        (unitEndPowSpec z k).hom := by
    rw [hpow]; simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  have hval := congrArg (fun φ : (Scheme.Modules.pullback η).obj (TauCeti.tensorPow ω k).obj ⟶
      𝟙_ (Spec (.of ℂ)).Modules ↦ fromUnitSpecℂ (φ.app ⊤ x0)) hmor
  exact hval.trans (fromUnitSpecℂ_unitEndPowSpec z k _)

/-- Congruence + scalar rescaling for `evalViaTriv₁`. -/
theorem evalViaTriv₁_congr_smul {U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    {η₁ η₂ : Spec (.of ℂ) ⟶ U'} (hη : η₁ = η₂)
    (t₁ : (InvertibleSheaf.pullback η₁).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (t₂ : (InvertibleSheaf.pullback η₂).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (z : ℂ) (hz : z ≠ 0)
    (ht : t₁.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hη) ≫
      t₂.hom ≫ specCSmulHom z)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    evalViaTriv₁ η₁ t₁ k s = z ^ k * evalViaTriv₁ η₂ t₂ k s :=
  (evalViaTriv₁_congr hη t₁ (t₂ ≪≫ specCSmulIso z hz) ht k s).trans
    (evalViaTriv₁_trans_smul η₂ t₂ z hz k s)

/-- Abstract free-variable coherence lemma comparing two `liftTriv₁` fiber trivializations in
`orbitTriv₀` four-factor form, keeping concrete schemes folded. -/
private lemma triv_hom_compare_abs
    {Y₁ Y₂ W : Scheme.{0}} (pOpen : Y₁ ⟶ Y₂) (ω : InvertibleSheaf Y₂)
    (s_inc : W ⟶ Y₂) (B : InvertibleSheaf W)
    (e_glue : (InvertibleSheaf.pullback s_inc).obj ω ≅ B)
    {η₁ η₂ : Spec (.of ℂ) ⟶ Y₁} (hη : η₁ = η₂)
    {x₁ x₂ : Spec (.of ℂ) ⟶ W} (hx : x₁ = x₂)
    {u₂ : Spec (.of ℂ) ⟶ Y₂}
    (h1p : η₁ ≫ pOpen = x₁ ≫ s_inc)
    (h2p : η₂ ≫ pOpen = u₂)
    (h2u : u₂ = x₂ ≫ s_inc)
    (o₁ : (InvertibleSheaf.pullback x₁).obj B ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (o₂ : (InvertibleSheaf.pullback x₂).obj B ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (ho : o₁ = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj B) hx) ≫ o₂)
    {z₁ z₂ z_rel : ℂ} (hz : z₂ * z_rel = z₁) :
    (InvertibleSheaf.pullbackComp η₁ pOpen).hom.app ω ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) h1p) ≫
        (InvertibleSheaf.pullbackComp x₁ s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback x₁).map e_glue.hom ≫ o₁ ≫ specCSmulHom z₁ =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
          ((InvertibleSheaf.pullback pOpen).obj ω)) hη) ≫
        ((InvertibleSheaf.pullbackComp η₂ pOpen).hom.app ω ≫
          eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) h2p) ≫
          eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) h2u) ≫
          (InvertibleSheaf.pullbackComp x₂ s_inc).inv.app ω ≫
          (InvertibleSheaf.pullback x₂).map e_glue.hom ≫ o₂ ≫ specCSmulHom z₂) ≫
        specCSmulHom z_rel := by
  subst hη; subst hx; subst h2u
  simp only [eqToHom_refl, Category.id_comp] at ho
  subst ho
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [specCSmulHom_mul_eq, hz]

private lemma orbitTriv₀_congr_τ_aux (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {τ₁ τ₂ : HilbertHalfSpace F} (hτ : τ₁ = τ₂) :
    (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₁).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ (mkTrueSetup P p 𝔫) o))
        (congrArg (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)) hτ)) ≫
        (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₂).hom := by
  subst hτ; simp

omit [NumberField.IsTotallyReal F] in
/-- Nonvanishing of the `τ`-independent Hodge comparison scalar
`((normFactorScale P c₀)⁻¹ * discrScale F) ^ Module.finrank ℚ F`. -/
lemma orbHodgeScale_ne_zero (P : PolarizationData F) (c₀ : NarrowClassGroup F) :
    (((normFactorScale P c₀)⁻¹ * discrScale F) ^ Module.finrank ℚ F : ℂ) ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c₀)) (discrScale_ne_zero F))

end ScalarAndCompareHelpers

section MainComparison

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Main complex Hodge evaluation comparison for `cuspGlobTriv₁`:**
for any narrow class `c`, matching sheet `(o, q₀) = (orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c)`,
and `γ_q ∈ GL2Plus F`, letting `γ := classCrossMat P p 𝔫 c * γ_q` and
`A_c := ((normFactorScale P (orbitBaseClass 𝔫 o))⁻¹ * discrScale F) ^ Module.finrank ℚ F`,
weight-`k` evaluation along `η_unr_unconditional` and `liftTriv₁ ... (cuspGlobTriv₁ ...)`
equals `(A_c * automorphyFactor 1 γ τ) ^ k * evalHodgeRaw C k s c (γ • τ)`. -/
theorem evalViaTriv₁_cuspGlob_eq_evalHodgeRaw
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫) (c : NarrowClassGroup F)
    (o : OrbitIndex 𝔫) (ho : o = orbitIdxOfClass 𝔫 c)
    (q₀ : OrbitQ 𝔫) (hq₀ : q₀ = orbitQOfClass 𝔫 c)
    {γ_q : GL (Fin 2) F} (hγ_q : γ_q ∈ GL2Plus F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤))
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    let A_c : ℂ := ((normFactorScale P (orbitBaseClass 𝔫 o))⁻¹ * discrScale F) ^ Module.finrank ℚ F
    let γ : GL (Fin 2) F := classCrossMat P p 𝔫 c * γ_q
    evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
        (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
          (trueCoverGluedHodgeSheaf P p 𝔫)
          (hη_p_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
          (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ)) k s =
      (A_c * automorphyFactor 1 γ τ) ^ k * evalHodgeRaw C k s c (γ • τ) := by
  subst ho; subst hq₀
  intro U pkgHT H_lin C A_c γ
  let o := orbitIdxOfClass 𝔫 c
  let q₀ := orbitQOfClass 𝔫 c
  let c₀ := orbitBaseClass 𝔫 o
  let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
  let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
  let τ' : HilbertHalfSpace F := γ • τ
  let α_c : ℂ := (normFactorScale P c)⁻¹ * discrScale F
  have hα_c : α_c ≠ 0 := mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c)) (discrScale_ne_zero F)
  -- S1: extract the unrescaled fiber trivialization `ft` from `evalHodgeRaw_cast_explicit` at `τ'`.
  obtain ⟨q_unr, hq_p, hq_over, ft, hft, hev_raw⟩ := evalHodgeRaw_cast_explicit (hg := hg)
    U 𝔫 pkgHT.Q.toPow.toQuot ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    (evalDataGlob_trueSetup hg P p 𝔫 hpos)
    (famUnres_trueSetup P p 𝔫) (fun c' ↦ (normFactorScale P c')⁻¹ * discrScale F)
    (fun c' ↦ mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c')) (discrScale_ne_zero F))
    (q_glob_trueSetup P p 𝔫) (hq_glob_over_trueSetup P p 𝔫) (eω_glob_trueSetup P p 𝔫)
    (hgamma₁_glob_trueSetup P p 𝔫) (hdia₁_glob_trueSetup P p 𝔫) rfl k s c τ'
  let η₁ := η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ
  let η₂ := (famUnres_trueSetup P p 𝔫 c).D.η τ' ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q_unr
  -- S2: rescale `ft` to `ft_res` matching `fiberTriv₁` on `fam_trueSetup`, then apply `fiberTriv₁_trueSetup_eq_orbitTriv₀`.
  let sc_c : ℂ := (α_c ^ Module.finrank ℚ F)⁻¹
  have hsc_c : sc_c ≠ 0 := inv_ne_zero (pow_ne_zero _ hα_c)
  let ft_res := ft ≪≫ specCSmulIso sc_c hsc_c
  have hev_res : evalHodgeRaw C k s c τ' = evalViaTriv₁ η₂ ft_res k s :=
    hev_raw.trans (evalViaTriv₁_trans_smul η₂ ft sc_c hsc_c k s).symm
  have h2p : η₂ ≫ pOpen =
      (famUnres_trueSetup P p 𝔫 c).D.η τ' ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (congrArg (fun x ↦ _ ≫ _ ≫ x) hq_p))
  have hft_res : ft_res.hom =
      (InvertibleSheaf.pullbackComp η₂ pOpen).hom.app ω_glob ≫
        eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_glob) h2p) ≫
        eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_glob)
          (fam_eta_comp_q_glob P p 𝔫 c τ')) ≫
        (InvertibleSheaf.pullbackComp (yOrbAbelianComplexPt U.G 𝔫 c₀ ((classCrossMat P p 𝔫 c)⁻¹ • τ'))
          (sheetIncl P p 𝔫 o q₀)).inv.app ω_glob ≫
        (InvertibleSheaf.pullback (yOrbAbelianComplexPt U.G 𝔫 c₀ ((classCrossMat P p 𝔫 c)⁻¹ • τ'))).map
          (sheetGlueIso P p 𝔫 o q₀).hom ≫
        (orbitTriv₀ U o ((classCrossMat P p 𝔫 c)⁻¹ • τ')).hom ≫
        specCSmulHom (A_c⁻¹ * automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ') := by
    have hresc := (fiberTriv₁_rescale ω_glob (famUnres_trueSetup P p 𝔫 c)
      (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) α_c hα_c τ').symm
    have hred := fiberTriv₁_trueSetup_eq_orbitTriv₀ P p 𝔫 c τ'
    exact (congrArg (· ≫ specCSmulHom sc_c) hft).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (hresc.trans hred)))))
  -- S3: identify complex points `η₁ = η₂` via `cancel_mono` + `pullback.hom_ext`.
  have hτ_eq : γ_q • τ = (classCrossMat P p 𝔫 c)⁻¹ • τ' := by
    dsimp only [τ', γ]; rw [← mul_smul, inv_mul_cancel_left]
  have hx_eq : yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • τ) =
      yOrbAbelianComplexPt U.G 𝔫 c₀ ((classCrossMat P p 𝔫 c)⁻¹ • τ') :=
    congrArg (yOrbAbelianComplexPt U.G 𝔫 c₀) hτ_eq
  have hη : η₁ = η₂ := by
    apply (cancel_mono (levelCoverTrueAbelianOpen U 𝔫).ι).mp
    apply pullback.hom_ext
    · have hpOpen_ι : pOpen ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 :=
        Scheme.Hom.resLE_comp_ι _ _
      have hp_eq : η₁ ≫ pOpen = η₂ ≫ pOpen :=
        (hη_p_unconditional P p 𝔫 o q₀ γ_q φO hφO τ).trans
          ((congrArg (· ≫ sheetIncl P p 𝔫 o q₀) hx_eq).trans
            ((fam_eta_comp_q_glob P p 𝔫 c τ').symm.trans h2p.symm))
      exact (Category.assoc _ _ _).trans
        ((congrArg (η₁ ≫ ·) hpOpen_ι.symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (yTrueAbelianOpenμ U.G 𝔫).ι) hp_eq).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (η₂ ≫ ·) hpOpen_ι).trans (Category.assoc _ _ _).symm)))))
    · have hl : (η₁ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ (levelCoverTrue U 𝔫).sY' =
          Spec.map (CommRingCat.ofHom φO) :=
        (Category.assoc _ _ _).trans (hη_over_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
      have hr1 : (η₂ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ (levelCoverTrue U 𝔫).sY' =
          (famUnres_trueSetup P p 𝔫 c).D.η τ' ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
            (q_unr ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY') :=
        (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
      have hr2 : (famUnres_trueSetup P p 𝔫 c).D.η τ' ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
            ((famUnres_trueSetup P p 𝔫 c).sY ≫ Spec.map (CommRingCat.ofHom φO)) =
          (((famUnres_trueSetup P p 𝔫 c).D.η τ' ≫ (famUnres_trueSetup P p 𝔫 c).U.ι) ≫
            (famUnres_trueSetup P p 𝔫 c).sY) ≫ Spec.map (CommRingCat.ofHom φO) :=
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm))
      have hr : (η₂ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ (levelCoverTrue U 𝔫).sY' =
          Spec.map (CommRingCat.ofHom φO) :=
        hr1.trans ((congrArg (fun x ↦ _ ≫ _ ≫ x) hq_over).trans
          (hr2.trans ((congrArg (· ≫ _) ((famUnres_trueSetup P p 𝔫 c).D.h_over τ')).trans
            (Category.id_comp _))))
      exact hl.trans hr.symm
  -- S4 & S5: combine automorphy cocycle + scalar identity and conclude via `evalViaTriv₁_congr_smul`.
  have hA_c : A_c ≠ 0 := orbHodgeScale_ne_zero P c₀
  have hz_rel_ne : A_c * automorphyFactor 1 γ τ ≠ 0 :=
    mul_ne_zero hA_c (BoundaryFrame.automorphyFactor_one_ne_zero γ τ)
  have hz_mul : (A_c⁻¹ * automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ') *
        (A_c * automorphyFactor 1 γ τ) = automorphyFactor 1 γ_q τ := by
    have hγc : classCrossMat P p 𝔫 c ∈ GL2Plus F := classCrossMat_mem_GL2Plus P p 𝔫 c
    have hauto : automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ' * automorphyFactor 1 γ τ =
        automorphyFactor 1 γ_q τ := by
      have h := (GlobalEval.automorphyFactor_one_mul (inv_mem hγc) (mul_mem hγc hγ_q) τ).symm
      rwa [inv_mul_cancel_left] at h
    calc (A_c⁻¹ * automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ') * (A_c * automorphyFactor 1 γ τ)
        = (A_c⁻¹ * A_c) * (automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ' *
            automorphyFactor 1 γ τ) := by ring
      _ = automorphyFactor 1 γ_q τ := by rw [inv_mul_cancel₀ hA_c, one_mul, hauto]
  have htriv : (liftTriv₁ pOpen ω_glob (hη_p_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
        (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ)).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj
          ((InvertibleSheaf.pullback pOpen).obj ω_glob)) hη) ≫
        ft_res.hom ≫ specCSmulHom (A_c * automorphyFactor 1 γ τ) := by
    have hcmp := triv_hom_compare_abs pOpen ω_glob (sheetIncl P p 𝔫 o q₀) (orbitω₀ U o)
      (sheetGlueIso P p 𝔫 o q₀) hη hx_eq (hη_p_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
      h2p (fam_eta_comp_q_glob P p 𝔫 c τ')
      (orbitTriv₀ U o (γ_q • τ)).hom (orbitTriv₀ U o ((classCrossMat P p 𝔫 c)⁻¹ • τ')).hom
      (orbitTriv₀_congr_τ_aux P p 𝔫 o hτ_eq) hz_mul
    exact hcmp.trans (congrArg (fun φ ↦ _ ≫ φ ≫ _) hft_res.symm)
  exact (evalViaTriv₁_congr_smul (ω := (hodgeOfPkg pkgHT).ω) hη _ ft_res
    (A_c * automorphyFactor 1 γ τ) hz_rel_ne htriv k s).trans (congrArg (_ * ·) hev_res.symm)

/-- Specialization of `evalViaTriv₁_cuspGlob_eq_evalHodgeRaw` to `q : Quotient (cuspDiaSetoid p 𝔫)`
and `orbComplexTriv₁`. -/
theorem evalViaTriv₁_orbComplex_eq_evalHodgeRaw
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤))
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let pkg := mkPrimeToPCuspPackage p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    let A : ℂ := ((normFactorScale P (orbitBaseClass 𝔫 (orbIdx pkg q)))⁻¹ * discrScale F) ^
      Module.finrank ℚ F
    let γ : GL (Fin 2) F := classCrossMat P p 𝔫 (pkg.rep q).cl *
      (compat_unconditional P p 𝔫 hg hsqf q).g_q
    evalViaTriv₁
        (η_unr_unconditional P p 𝔫 (orbIdx pkg q) (compQ pkg q)
          (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO τ)
        (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q τ) k s =
      (A * automorphyFactor 1 γ τ) ^ k * evalHodgeRaw C k s (pkg.rep q).cl (γ • τ) := by
  let pkg := mkPrimeToPCuspPackage p 𝔫
  have hq₀ : compQ pkg q = orbitQOfClass 𝔫 (pkg.rep q).cl :=
    orbitClass_injective 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q))
      ((hlabel_class_of_pkg pkg q).trans (orbitClass_orbitIdx_orbitQ 𝔫 (pkg.rep q).cl).symm)
  exact evalViaTriv₁_cuspGlob_eq_evalHodgeRaw hg P p 𝔫 hpos (pkg.rep q).cl
    (orbIdx pkg q) rfl (compQ pkg q) hq₀ (compat_unconditional P p 𝔫 hg hsqf q).hg_pos
    φO hφO k s τ

/-- Equivalent `automorphyFactor (k : ℤ)` form of `evalViaTriv₁_orbComplex_eq_evalHodgeRaw`. -/
theorem evalViaTriv₁_orbComplex_eq_automorphyFactor_evalHodgeRaw
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤))
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let pkg := mkPrimeToPCuspPackage p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    let A : ℂ := ((normFactorScale P (orbitBaseClass 𝔫 (orbIdx pkg q)))⁻¹ * discrScale F) ^
      Module.finrank ℚ F
    let γ : GL (Fin 2) F := classCrossMat P p 𝔫 (pkg.rep q).cl *
      (compat_unconditional P p 𝔫 hg hsqf q).g_q
    evalViaTriv₁
        (η_unr_unconditional P p 𝔫 (orbIdx pkg q) (compQ pkg q)
          (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO τ)
        (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q τ) k s =
      A ^ k * automorphyFactor (k : ℤ) γ τ * evalHodgeRaw C k s (pkg.rep q).cl (γ • τ) := by
  intro U pkg pkgHT H_lin C A γ
  exact (evalViaTriv₁_orbComplex_eq_evalHodgeRaw hg P p 𝔫 hpos hsqf q φO hφO k s τ).trans
    (congrArg (· * _) ((mul_pow A (automorphyFactor 1 γ τ) k).trans
      (congrArg (A ^ k * ·) (automorphyFactor_natCast_eq_pow k γ τ).symm)))

end MainComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
