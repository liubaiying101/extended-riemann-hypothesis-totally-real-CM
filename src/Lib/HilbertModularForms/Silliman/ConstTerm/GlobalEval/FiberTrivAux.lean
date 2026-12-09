module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.GluedLinEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEvalAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
import Mathlib.Tactic.HaveI

/-!
# Auxiliary Lemmas for Global `fiberTriv₁` Reduction (`GlobalEval/FiberTrivAux`)

1. `fam_eta_comp_q_glob`: point identity linking `(fam_trueSetup c).D.η τ ≫ U.ι ≫ q_glob c`
   to `yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_c⁻¹ • τ) ≫ sheetIncl P p 𝔫 o q`.
2. `pullback_classIso_to_rmPullbackTriv`: collapses the `e3 ≪≫ e4 ≪≫ e5` tail of
   `eω_glob_trueSetup` directly onto `rmPullbackTriv (U.G.X c₁) u_j x₀ τ`.
3. `classCrossIso_inv_fiber_eval`: evaluates `(classCrossIso P p 𝔫 c).inv` on `rmPullbackTriv`
   against `orbitTriv₀ U o (γ_c⁻¹ • τ)` scaled by `(det (rmMoebiusMap 1 γ_c τ₀))⁻¹`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section FiberTrivAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Point equality linking `(fam_trueSetup c).D.η τ ≫ U.ι ≫ q_glob_trueSetup c` to
`yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_c⁻¹ • τ) ≫ sheetIncl P p 𝔫 o q`. -/
theorem fam_eta_comp_q_glob (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let o := orbitIdxOfClass 𝔫 c
    let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o
    (fam_trueSetup P p 𝔫 c).D.η τ ≫ (fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c =
      yOrbAbelianComplexPt U.G 𝔫 c₀ ((classCrossMat P p 𝔫 c)⁻¹ • τ) ≫ sheetIncl P p 𝔫 o q := by
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
  change topLift (yOrbComplexPtC U.G 𝔫 o ((classCrossMat P p 𝔫 c)⁻¹ • τ)) ≫
      (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι ≫
      yOrbComplexProj U.G 𝔫 o ≫ sheetIncl P p 𝔫 o q = _
  rw [← Category.assoc, topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj]

lemma eqToHom_pullbackComp_inv_fr {X Y Z : Scheme.{0}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (g : X ⟶ Y) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp g f₁).inv.app L ≫
        (InvertibleSheaf.pullback g).map (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hf)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (g ≫ ·) hf)) ≫
        (InvertibleSheaf.pullbackComp g f₂).inv.app L := by subst hf; simp

lemma eqToHom_pullback_map_fr {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    {L₁ L₂ : InvertibleSheaf Y} (α : L₁ ⟶ L₂) :
    eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hf) ≫ (InvertibleSheaf.pullback f₂).map α =
      (InvertibleSheaf.pullback f₁).map α ≫ eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hf) := by
  subst hf; simp

private lemma pullbackIso_comp_transport_fr {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂)
    (u : Uniformisation ((Over.pullback q₂).obj X.A_U) (RMComplexSpace F))
    (h0₁ : ((rmAbelianScheme X).baseChange q₁).zeroSection = ((transportUniformisation (A := X.A_U) hq.symm u).expMap 0).left)
    (h0₂ : ((rmAbelianScheme X).baseChange q₂).zeroSection = (u.expMap 0).left)
    (hg : Fintype.card (InfinitePlace F) = Module.finrank ℚ F) :
    let g := Module.finrank ℚ F; haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI := smooth_baseChange (rmAbelianScheme X) g q₁; haveI := smooth_baseChange (rmAbelianScheme X) g q₂
    letI := liftAddObjRM X q₁; letI := liftAddObjRM X q₂
    (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₁).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := X.A_U) hq.symm u) h0₁ g hg).symm.hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)) hq) ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₂).hom ≫
        (hodgeLineComplexIso u h0₂ g card_infinitePlace_eq_finrank).symm.hom := by
  subst hq; simp [transportUniformisation]

/-- Polymorphic `subst hc` helper collapsing `e3 ≪≫ e4 ≪≫ e5` of `eω_glob_trueSetup` directly
onto `rmPullbackTriv (U.G.X c₁) u_j x₀ τ`. -/
theorem pullback_classIso_to_rmPullbackTriv
    {U₀ W : Scheme.{0}} {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    (η : Spec (.of ℂ) ⟶ U₀) (f_top : U₀ ⟶ W) (x₀ : Spec (.of ℂ) ⟶ W) (hx₀ : η ≫ f_top = x₀)
    (u_j : W ⟶ ((mkTrueSetup P p 𝔫).G.X c₁).U_ab.toScheme)
    (p_U : U₀ ⟶ ((mkTrueSetup P p 𝔫).G.X c₂).U_ab.toScheme)
    (hp_eq : (f_top ≫ u_j) ≫ eqToHom (congrArg (fun c' ↦ ((mkTrueSetup P p 𝔫).G.X c').U_ab.toScheme) hc) = p_U)
    (τ : HilbertHalfSpace F) (hp_η : η ≫ p_U = ((mkTrueSetup P p 𝔫).G.X c₂).ηU τ)
    (h0_tr : ((rmAbelianScheme ((mkTrueSetup P p 𝔫).G.X c₂)).baseChange (η ≫ p_U)).zeroSection =
      ((transportUniformisation (A := ((mkTrueSetup P p 𝔫).G.X c₂).A_U) hp_η.symm
        (((mkTrueSetup P p 𝔫).G.X c₂).u τ)).expMap 0).left)
    (hg : Fintype.card (InfinitePlace F) = Module.finrank ℚ F) :
    let U := mkTrueSetup P p 𝔫; let g := Module.finrank ℚ F
    letI := U.G.instFin2 c₁; letI := U.G.instFin2 c₂
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₁)).toOver.hom := (U.G.X c₁).relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₂)).toOver.hom := (U.G.X c₂).relDim
    haveI := smooth_baseChange (rmAbelianScheme (U.G.X c₁)) g u_j
    haveI := smooth_baseChange (rmAbelianScheme (U.G.X c₂)) g (η ≫ p_U)
    letI := liftAddObjRM (U.G.X c₂) (η ≫ p_U)
    let L₁ := globalHodgeLine (U.G.X c₁).U_ab.toScheme (rmAbelianScheme (U.G.X c₁)) g
    let L₂ := globalHodgeLine (U.G.X c₂).U_ab.toScheme (rmAbelianScheme (U.G.X c₂)) g
    have hx_j : x₀ ≫ u_j = (U.G.X c₁).ηU τ := by
      subst hc; rw [← hx₀, Category.assoc]
      simpa only [eqToHom_refl, Category.comp_id] using (congrArg (η ≫ ·) hp_eq).trans hp_η
    (InvertibleSheaf.pullbackComp η f_top).inv.app ((InvertibleSheaf.pullback u_j).obj L₁) ≫
        (InvertibleSheaf.pullback η).map
          ((InvertibleSheaf.pullbackComp f_top u_j).hom.app L₁ ≫
            (pullback_globalHodgeLine_eqToHom P p 𝔫 hc (f_top ≫ u_j)).hom ≫
            (eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hp_eq)).hom) ≫
        (InvertibleSheaf.pullbackComp η p_U).hom.app L₂ ≫
        (globalHodgeLinePullbackIso (U.G.X c₂).U_ab.toScheme (rmAbelianScheme (U.G.X c₂)) g ℂ (η ≫ p_U)).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := (U.G.X c₂).A_U) hp_η.symm ((U.G.X c₂).u τ))
          h0_tr g hg).symm.hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ((InvertibleSheaf.pullback u_j).obj L₁)) hx₀) ≫
        (InvertibleSheaf.pullback x₀).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme (U.G.X c₁)) g).hom ≫
        (rmPullbackTriv (U.G.X c₁) u_j x₀ τ hx_j).hom := by
  subst hc; subst hx₀
  intro U g L₁ L₂ hx_j
  dsimp only [pullback_globalHodgeLine_eqToHom, eqToIso.hom]
  have hp_eq' : f_top ≫ u_j = p_U := by simpa only [eqToHom_refl, Category.comp_id] using hp_eq
  subst hp_eq'
  have hmid : (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁)
        (Category.comp_id (f_top ≫ u_j)).symm) :
        (InvertibleSheaf.pullback (f_top ≫ u_j)).obj L₁ ⟶
          (InvertibleSheaf.pullback ((f_top ≫ u_j) ≫ eqToHom rfl)).obj L₁) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hp_eq) = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_refl]
  rw [hmid, Category.comp_id]
  simp only [eqToHom_refl]
  rw [reassoc_of% (invertiblePullback_assoc η f_top u_j L₁),
    Iso.inv_hom_id_app_assoc,
    pullbackIso_comp_transport_fr (U.G.X c₁) hp_η ((U.G.X c₁).u τ) h0_tr
      (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 (U.G.X c₁) τ) hg,
    eqToHom_trans_assoc,
    ← rmPullbackTriv_comp_baseChange (U.G.X c₁) u_j (η ≫ f_top) τ hx_j]
  rw [Category.id_comp]
  dsimp only [L₁, g]
  rw [Iso.hom_inv_id_app_assoc]

/-- Fiber evaluation of `(classCrossIso P p 𝔫 c).inv` at `x₀ = yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_c⁻¹ • τ)`. -/
theorem classCrossIso_inv_fiber_eval (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let γ_c := classCrossMat P p 𝔫 c
    let τ₀ := γ_c⁻¹ • τ; let x₀ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ₀
    letI := U.G.instFin2 c_j
    have hxj : x₀ ≫ orbToAbelian U.G 𝔫 o (1, q) = (U.G.X c_j).ηU τ := by
      rw [yOrbAbelianComplexPt_comp_orbToAbelian, ← classCrossMat_smul P p 𝔫 c,
        ← gl2_mul_smul, mul_inv_cancel, one_smul]
    (InvertibleSheaf.pullback x₀).map (classCrossIso P p 𝔫 c).inv ≫
        (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o (1, q)) x₀ τ hxj).hom =
      (orbitTriv₀ U o τ₀).hom ≫ ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ ((rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)⁻¹)) := by
  intro U o q c₀ c_j γ_c τ₀ x₀ hxj
  let g := Module.finrank ℚ F; let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ := U.G.instFin1 c₀; let _ := U.G.instFin2 c₀
  let _ : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ * U.G.r c₀ * 1)) := U.G.instFin1 c_j
  let _ : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ ^ U.G.i c_j * (U.G.r c₀ * U.G.r c₀ * 1))) :=
    U.G.instFin2 c_j
  let _ := orbitFuncFieldAlg U c₀
  let D_unif := yOrbComplexUnifData U o
  have hτ₁ : (D_unif.η (yOrbTauμ U.G 𝔫 c₀) ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫
      yOrbComplexProj U.G 𝔫 o = genericComplexPt (specFunctionFieldIso W) := by
    dsimp only [D_unif, yOrbComplexUnifData]; rw [topLift_comp_ι, yOrbComplexPtC_proj]
    exact (yOrbAbelianComplexPt_tau U.G 𝔫 c₀).trans (orbitGenericComplexPt_eq U c₀).symm
  have hη₁ (τ' : HilbertHalfSpace F) :
      (D_unif.η τ' ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o ≫
        orbToAbelian₀ U o = (U.G.X c₀).ηU τ' := by
    dsimp only [D_unif, yOrbComplexUnifData]
    rw [topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj]; exact yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ'
  have hη₂ (τ' : HilbertHalfSpace F) :
      (D_unif.η τ' ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o ≫
        orbToAbelian U.G 𝔫 o (1, q) = (U.G.X c_j).ηU (γ_c • τ') := by
    dsimp only [D_unif, yOrbComplexUnifData]
    rw [topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj, yOrbAbelianComplexPt_comp_orbToAbelian,
      ← classCrossMat_smul P p 𝔫 c]
  have hdet_raw := crossOrbitHodgeIsoSpec_fiber_det_all_tau (hr3 := U.G.hr3 c₀) (U.G.hpad c₀)
    (U.G.isUnit_card_base c₀) (U.G.isUnit_card_base c_j) (U.G.X c₀) (U.G.X c_j)
    (specFunctionFieldIso W) (orbToAbelian₀ U o) (orbToAbelian U.G 𝔫 o (1, q)) (yOrbTauμ U.G 𝔫 c₀)
    (classCrossMat_mem_GL2Plus P p 𝔫 c) (classCrossIdeal_ne_bot P p 𝔫 c)
    (isUnit_absNorm_classCrossIdeal P p 𝔫 c ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀))
    (classCrossMat_lat P p 𝔫 c) (orbToAbelian₀_genericPt U o) (by
      rw [orbitGenericComplexPt_eq U c₀, yOrbAbelianPtμ_comp_orbToAbelian, classCrossMat_smul])
    (yOrbComplexBase U.G 𝔫 o) (yOrbComplexProj U.G 𝔫 o) D_unif hτ₁ hη₁ hη₂ τ₀
  have hx₀_unif : (D_unif.η τ₀ ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o = x₀ := by
    dsimp only [D_unif, yOrbComplexUnifData, x₀]; rw [topLift_comp_ι, yOrbComplexPtC_proj]
  have hτ_eq : γ_c • τ₀ = τ := by dsimp only [τ₀]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₀)).toOver.hom := (U.G.X c₀).relDim
  have : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
  have := smooth_baseChange (rmAbelianScheme (U.G.X c₀)) g (orbToAbelian₀ U o)
  have := smooth_baseChange (rmAbelianScheme (U.G.X c_j)) g (orbToAbelian U.G 𝔫 o (1, q))
  let e_raw := crossOrbitHodgeIsoSpec (hr3 := U.G.hr3 c₀) (U.G.hpad c₀)
    (U.G.isUnit_card_base c₀) (U.G.isUnit_card_base c_j) (U.G.X c₀) (U.G.X c_j)
    (specFunctionFieldIso W) (orbToAbelian₀ U o) (orbToAbelian U.G 𝔫 o (1, q)) (yOrbTauμ U.G 𝔫 c₀)
    (classCrossMat_mem_GL2Plus P p 𝔫 c) (classCrossIdeal_ne_bot P p 𝔫 c)
    (isUnit_absNorm_classCrossIdeal P p 𝔫 c ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀))
    (classCrossMat_lat P p 𝔫 c) (orbToAbelian₀_genericPt U o) (by
      rw [orbitGenericComplexPt_eq U c₀, yOrbAbelianPtμ_comp_orbToAbelian, classCrossMat_smul])
  have hdet_x₀ : (InvertibleSheaf.pullback x₀).map e_raw.hom ≫
        (rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) x₀ τ₀
          (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ₀)).hom =
      (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o (1, q)) x₀ τ hxj).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)) := by
    have htr : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ W} (hy : y₁ = y₂) {τ' : HilbertHalfSpace F} (hτ : τ' = τ)
        (h1 : y₁ ≫ orbToAbelian₀ U o = (U.G.X c₀).ηU τ₀) (h2 : y₁ ≫ orbToAbelian U.G 𝔫 o (1, q) = (U.G.X c_j).ηU τ'),
        (InvertibleSheaf.pullback y₁).map e_raw.hom ≫ (rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) y₁ τ₀ h1).hom =
          (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o (1, q)) y₁ τ' h2).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)) →
        (InvertibleSheaf.pullback y₂).map e_raw.hom ≫ (rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) y₂ τ₀ (hy ▸ h1)).hom =
          (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o (1, q)) y₂ τ (hτ ▸ hy ▸ h2)).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)) := by
      intro _ _ hy _ hτ _ _ H; subst hy; subst hτ; exact H
    exact htr hx₀_unif hτ_eq _ _ hdet_raw
  have hdet_ne : (rmMoebiusMap 1 γ_c τ₀).toLinearMap.det ≠ 0 := by
    rw [det_rmMoebiusMap_one_eq]; exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
      inv_ne_zero (UpperHalfPlane.denom_ne_zero _ _)
  let mDet : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ (rmMoebiusMap 1 γ_c τ₀).toLinearMap.det))
  let mDetInv : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ ((rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)⁻¹))
  have hsm : mDet ≫ mDetInv = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
        (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ = 𝟙 _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, inv_mul_cancel₀ hdet_ne, map_one,
      Scheme.Modules.globalSectionsSmul_one]
  have hcancel : ∀ {A B D : InvertibleSheaf (Spec (.of ℂ))} (e : A ≅ B) (f : A ⟶ D) (g : B ⟶ D)
      (m mi : D ⟶ D), m ≫ mi = 𝟙 D → e.hom ≫ g = f ≫ m → e.inv ≫ f = g ≫ mi := by
    intro A B D e f g m mi hm h
    calc e.inv ≫ f = e.inv ≫ (f ≫ m) ≫ mi := by rw [Category.assoc, hm, Category.comp_id]
      _ = (e.inv ≫ e.hom) ≫ g ≫ mi := by rw [← h]; simp only [Category.assoc]
      _ = g ≫ mi := by rw [e.inv_hom_id, Category.id_comp]
  exact hcancel ((InvertibleSheaf.pullback x₀).mapIso e_raw)
    (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o (1, q)) x₀ τ hxj).hom
    (rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) x₀ τ₀
      (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ₀)).hom mDet mDetInv hsm hdet_x₀

end FiberTrivAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
