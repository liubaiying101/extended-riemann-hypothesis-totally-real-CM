module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberTrivAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberTrivLift
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Global Rescaled `fiberTriv₁` Reduction to `orbitTriv₀` (`GlobalEval/FiberTrivReduce`)

Reduces `fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c) (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ`
for EVERY narrow class `c : NarrowClassGroup F` and EVERY `τ : ℍ^F` directly to
`sheetGlueIso P p 𝔫 o q` + `orbitTriv₀ (mkTrueSetup P p 𝔫) o ((classCrossMat P p 𝔫 c)⁻¹ • τ)`
scaled by `(((normFactorScale P c₀)⁻¹ ^ g)⁻¹) * automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ`.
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
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section FiberTrivReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma pullback_globalHodgeLine_eqToHom_heq (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) {U₀ : Scheme.{0}} {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    (u : U₀ ⟶ ((mkTrueSetup P p 𝔫).G.X c₁).U_ab.toScheme) :
    let U := mkTrueSetup P p 𝔫; let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₁)).toOver.hom := (U.G.X c₁).relDim
    HEq (pullback_globalHodgeLine_eqToHom P p 𝔫 hc u).hom
      (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (globalHodgeLine (U.G.X c₁).U_ab.toScheme (rmAbelianScheme (U.G.X c₁)) g))
        (Category.comp_id u).symm)) := by
  subst hc; dsimp only [pullback_globalHodgeLine_eqToHom, eqToIso.hom]; exact HEq.rfl

private theorem eω_orb_trueSetup_eq (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
    let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o (1, q))).toOver.hom :=
      smooth_baseChange _ g _
    let e_glue := mkTrueCoverGluedPullbackIsoExplicitBundle
      (yTrueSubOpenμ U.G 𝔫) (pairwise_disjoint_yTrueSubOpenμ U.G 𝔫) (iSup_yTrueSubOpenμ U.G 𝔫)
      (fun o' ↦ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
      (yTrueSubOpenIsoμ U.G 𝔫) (orbitω₀ U) o q
    let u_𝔞 : Γ(W, ⊤)ˣ :=
      (isUnit_absNorm_classCrossIdeal P p 𝔫 c ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀)).unit
    eω_orb_trueSetup P p 𝔫 c =
      e_glue ≪≫ globalSectionsSmulIso (orbitω₀ U o) u_𝔞 ≪≫ (classCrossIso P p 𝔫 c).symm ≪≫
        (globalHodgeLineBaseChangeIso (orbToAbelian U.G 𝔫 o (1, q)) (rmAbelianScheme (U.G.X c_j)) g).symm := rfl

private theorem eω_glob_trueSetup_eq (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
    let f_top : (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).toScheme ⟶ (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme :=
      (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι ≫ yOrbComplexProj U.G 𝔫 o
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c)).toOver.hom := (U.G.X c).relDim
    let e1 : (InvertibleSheaf.pullback ((fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)).obj
          (trueCoverGluedHodgeSheaf P p 𝔫) ≅
        (InvertibleSheaf.pullback f_top).obj
          ((InvertibleSheaf.pullback ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
            (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι)).obj (trueCoverGluedHodgeSheaf P p 𝔫)) :=
      eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj _) (by
        change (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι ≫ yOrbComplexProj U.G 𝔫 o ≫
            (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
          f_top ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι
        simp only [f_top, Category.assoc])) ≪≫
        (InvertibleSheaf.pullbackComp f_top _).symm.app (trueCoverGluedHodgeSheaf P p 𝔫)
    have hp_eq : (f_top ≫ orbToAbelian U.G 𝔫 o (1, q)) ≫
        eqToHom (congrArg (fun c' ↦ (U.G.X c').U_ab.toScheme) (orbitClass_orbitIdx_orbitQ 𝔫 c)) =
        classPU P p 𝔫 c := by simp only [f_top, classPU, Category.assoc]; rfl
    eω_glob_trueSetup P p 𝔫 c =
      e1 ≪≫ (InvertibleSheaf.pullback f_top).mapIso (eω_orb_trueSetup P p 𝔫 c) ≪≫
        (InvertibleSheaf.pullbackComp f_top (orbToAbelian U.G 𝔫 o (1, q))).app
          (globalHodgeLine (U.G.X c_j).U_ab.toScheme (rmAbelianScheme (U.G.X c_j)) g) ≪≫
        pullback_globalHodgeLine_eqToHom P p 𝔫 (orbitClass_orbitIdx_orbitQ 𝔫 c)
          (f_top ≫ orbToAbelian U.G 𝔫 o (1, q)) ≪≫
        eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
          (globalHodgeLine (U.G.X c).U_ab.toScheme (rmAbelianScheme (U.G.X c)) g)) hp_eq) := rfl

private theorem fiberTriv₁_collapse_G {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (G : S7CommonGlobalModels P p m_aux hpm)
    {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U_op : Y.Opens) [Nonempty U_op]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U_op sY)
    {Y_mod W : Scheme.{0}} (ω : InvertibleSheaf Y_mod)
    (f_top : U_op.toScheme ⟶ W) (s_inc : W ⟶ Y_mod)
    (u_j : W ⟶ (G.X c₁).U_ab.toScheme) (p_U : U_op.toScheme ⟶ (G.X c₂).U_ab.toScheme)
    (hp_eq : (f_top ≫ u_j) ≫ eqToHom (congrArg (fun c' ↦ (G.X c').U_ab.toScheme) hc) = p_U)
    (q : Y ⟶ Y_mod) (hq : U_op.ι ≫ q = f_top ≫ s_inc)
    (hp_η : ∀ τ : HilbertHalfSpace F, D.η τ ≫ p_U = (G.X c₂).ηU τ)
    {B : InvertibleSheaf W}
    (e_orb :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      (InvertibleSheaf.pullback s_inc).obj ω ≅
        (InvertibleSheaf.pullback u_j).obj (globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)))
    (e_glue : (InvertibleSheaf.pullback s_inc).obj ω ≅ B)
    (e_scale : B ≅ B)
    (e_cross :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) ((rmAbelianScheme (G.X c₁)).baseChange u_j).toOver.hom :=
        smooth_baseChange _ _ _
      globalHodgeLine W ((rmAbelianScheme (G.X c₁)).baseChange u_j) (Module.finrank ℚ F) ≅ B)
    (he_orb :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) ((rmAbelianScheme (G.X c₁)).baseChange u_j).toOver.hom :=
        smooth_baseChange _ _ _
      e_orb = e_glue ≪≫ e_scale ≪≫ e_cross.symm ≪≫
        (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)).symm)
    (e_hc :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      (InvertibleSheaf.pullback (f_top ≫ u_j)).obj
          (globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)) ≅
        (InvertibleSheaf.pullback ((f_top ≫ u_j) ≫
            eqToHom (congrArg (fun c' ↦ (G.X c').U_ab.toScheme) hc))).obj
          (globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)))
    (he_hc :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      HEq e_hc.hom (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)))
        (Category.comp_id (f_top ≫ u_j)).symm)))
    (e1 : (InvertibleSheaf.pullback (U_op.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback f_top).obj ((InvertibleSheaf.pullback s_inc).obj ω))
    (he1 : e1 = eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq) ≪≫
      (InvertibleSheaf.pullbackComp f_top s_inc).symm.app ω)
    (eω :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      (InvertibleSheaf.pullback (U_op.ι ≫ q)).obj ω ≅
        (InvertibleSheaf.pullback p_U).obj (globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)))
    (heω :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      let L₁ := globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)
      let L₂ := globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)
      eω = e1 ≪≫ (InvertibleSheaf.pullback f_top).mapIso e_orb ≪≫
        (InvertibleSheaf.pullbackComp f_top u_j).app L₁ ≪≫ e_hc ≪≫
        eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hp_eq))
    (τ : HilbertHalfSpace F) (x₀ : Spec (.of ℂ) ⟶ W) (hx₀ : D.η τ ≫ f_top = x₀)
    (hx_j : x₀ ≫ u_j = (G.X c₁).ηU τ) (hpt : D.η τ ≫ U_op.ι ≫ q = x₀ ≫ s_inc)
    (t₀ : (InvertibleSheaf.pullback x₀).obj B ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (m1 m2 m12 m3 m123 : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (hscale : (InvertibleSheaf.pullback x₀).map e_scale.hom ≫ t₀ = t₀ ≫ m1)
    (hcross :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      (InvertibleSheaf.pullback x₀).map e_cross.inv ≫
        (rmPullbackTriv (G.X c₁) u_j x₀ τ hx_j).hom = t₀ ≫ m2)
    (hmul1 : m1 ≫ m2 = m12) (hmul2 : m12 ≫ m3 = m123)
    (α : ℂ) (hα : α ≠ 0) (hm3 : ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ ((α ^ Module.finrank ℚ F)⁻¹))) = m3) :
    let fam := rescaleHodgePullbackFamily (hodgePullbackFamily_of_lift P c₂ (G.X c₂) Y U_op sY D p_U hp_η) α hα
    (fiberTriv₁ ω fam q eω τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt) ≫
        (InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback x₀).map e_glue.hom ≫ t₀ ≫ m123 := by
  intro fam
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
  have := smooth_baseChange (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F) u_j
  have heω_hom :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      let L₁ := globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)
      let L₂ := globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)
      let e_tail : (InvertibleSheaf.pullback f_top).obj ((InvertibleSheaf.pullback u_j).obj L₁) ≅
          (InvertibleSheaf.pullback p_U).obj L₂ :=
        (InvertibleSheaf.pullbackComp f_top u_j).app L₁ ≪≫ e_hc ≪≫
          eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hp_eq)
      eω.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq) ≫
        (InvertibleSheaf.pullbackComp f_top s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback f_top).map e_orb.hom ≫ e_tail.hom := by
    rw [heω, he1]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc]
  have hlift := fiberTriv₁_lift_eq_rmPullbackTriv_G G hc Y U_op sY D ω f_top s_inc u_j p_U hp_eq q hq hp_η
    e_orb e_hc he_hc eω heω_hom τ x₀ hx₀ hx_j hpt
  have horb := orbit_chain_collapse x₀ e_glue e_scale e_cross
    (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)).symm
    t₀ (rmPullbackTriv (G.X c₁) u_j x₀ τ hx_j).hom m1 m2 m12 hscale hcross hmul1
  rw [← he_orb] at horb
  have hresc := fiberTriv₁_rescale ω
    (hodgePullbackFamily_of_lift P c₂ (G.X c₂) Y U_op sY D p_U hp_η) q eω α hα τ
  have hunres :
      (fiberTriv₁ ω (hodgePullbackFamily_of_lift P c₂ (G.X c₂) Y U_op sY D p_U hp_η) q eω τ).hom =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt) ≫
          (InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω ≫
          (InvertibleSheaf.pullback x₀).map e_glue.hom ≫ t₀ ≫ m12 :=
    hlift.trans (congrArg (fun φ ↦
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt) ≫
        (InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω ≫ φ) horb)
  have hg_eq : (hodgePullbackFamily_of_lift P c₂ (G.X c₂) Y U_op sY D p_U hp_η).g =
      Module.finrank ℚ F := rfl
  rw [hg_eq, hm3] at hresc
  exact hresc.trans ((congrArg (· ≫ m3) hunres).trans
    (reassoc_four_mul (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt))
      ((InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω)
      ((InvertibleSheaf.pullback x₀).map e_glue.hom) t₀ m12 m3 m123 hmul2))

private theorem famUnres_trueSetup_eq_lift (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c
    haveI : Nonempty (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens) :=
      ⟨⟨yOrbComplexPtC U.G 𝔫 o (orbitTwistedTau U.G 𝔫 (orbitBaseClass 𝔫 o)) specCPt, trivial⟩⟩
    famUnres_trueSetup P p 𝔫 c =
      hodgePullbackFamily_of_lift P c (U.G.X c) (yOrbComplexScheme U.G 𝔫 o) ⊤
        (yOrbComplexBase U.G 𝔫 o) (classUnifData P p 𝔫 c) (classPU P p 𝔫 c)
        (classUnifData_η_comp_pU P p 𝔫 c) := rfl

private theorem sheetIncl_eq_trueSub (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    sheetIncl P p 𝔫 o q =
      (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).inv ≫
        (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).ι := rfl

private theorem sheetGlueIso_heq (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    HEq (sheetGlueIso P p 𝔫 o q)
      (mkTrueCoverGluedPullbackIsoExplicitBundle (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫)
        (pairwise_disjoint_yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫)
        (iSup_yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫)
        (fun o' ↦ (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
        (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫) (orbitω₀ (mkTrueSetup P p 𝔫)) o q) := HEq.rfl

variable (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- **Master `fiberTriv₁` reduction on all of `ℍ^F`:** reduces the rescaled `fiberTriv₁` of
`trueCoverGluedHodgeSheaf P p 𝔫` at class `c` and `τ : ℍ^F` to `sheetGlueIso` + `orbitTriv₀` at
`γ_c⁻¹ • τ` scaled by `(((normFactorScale P c₀)⁻¹ ^ g)⁻¹) * automorphyFactor 1 γ_c⁻¹ τ`. -/
theorem fiberTriv₁_trueSetup_eq_orbitTriv₀ (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o
    let x₀ := yOrbAbelianComplexPt U.G 𝔫 c₀ ((classCrossMat P p 𝔫 c)⁻¹ • τ)
    (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c)
        (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (trueCoverGluedHodgeSheaf P p 𝔫))
          (fam_eta_comp_q_glob P p 𝔫 c τ)) ≫
        (InvertibleSheaf.pullbackComp x₀ (sheetIncl P p 𝔫 o q)).inv.app (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (InvertibleSheaf.pullback x₀).map (sheetGlueIso P p 𝔫 o q).hom ≫
        (orbitTriv₀ U o ((classCrossMat P p 𝔫 c)⁻¹ • τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (((((normFactorScale P c₀)⁻¹ * discrScale F) ^ Module.finrank ℚ F)⁻¹) *
            automorphyFactor 1 (classCrossMat P p 𝔫 c)⁻¹ τ))) := by
  let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
  let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
  let γ_c := classCrossMat P p 𝔫 c; let τ₀ := γ_c⁻¹ • τ
  let x₀ := yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 c₀ τ₀
  let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
  let W := (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 c₀).toScheme
  let f_top : (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).toScheme ⟶ W :=
    (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).ι ≫ yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 o
  let s_inc := (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).inv ≫
    (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).ι
  let η : Spec (.of ℂ) ⟶ (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).toScheme :=
    (classUnifData P p 𝔫 c).η τ
  have : SmoothOfRelativeDimension g (rmAbelianScheme ((mkTrueSetup P p 𝔫).G.X c_j)).toOver.hom :=
    ((mkTrueSetup P p 𝔫).G.X c_j).relDim
  have : SmoothOfRelativeDimension g (rmAbelianScheme ((mkTrueSetup P p 𝔫).G.X c)).toOver.hom :=
    ((mkTrueSetup P p 𝔫).G.X c).relDim
  have : SmoothOfRelativeDimension g ((rmAbelianScheme ((mkTrueSetup P p 𝔫).G.X c_j)).baseChange
      (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o (1, q))).toOver.hom := smooth_baseChange _ g _
  have hx₀ : η ≫ f_top = x₀ := by
    dsimp only [η, classUnifData, f_top, x₀, τ₀]; rw [← Category.assoc, topLift_comp_ι, yOrbComplexPtC_proj]
  have hxj : x₀ ≫ orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o (1, q) = ((mkTrueSetup P p 𝔫).G.X c_j).ηU τ := by
    rw [yOrbAbelianComplexPt_comp_orbToAbelian, ← classCrossMat_smul P p 𝔫 c, ← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hq_eq : (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).ι ≫ q_glob_trueSetup P p 𝔫 c =
      f_top ≫ s_inc := by
    change (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).ι ≫ yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 o ≫ s_inc = _
    simp only [f_top, Category.assoc]
  have hp_eq : (f_top ≫ orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o (1, q)) ≫
      eqToHom (congrArg (fun c' ↦ ((mkTrueSetup P p 𝔫).G.X c').U_ab.toScheme) (orbitClass_orbitIdx_orbitQ 𝔫 c)) =
      classPU P p 𝔫 c := by simp only [f_top, classPU, Category.assoc]; rfl
  have : Nonempty (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens) :=
    ⟨⟨yOrbComplexPtC (mkTrueSetup P p 𝔫).G 𝔫 o (orbitTwistedTau (mkTrueSetup P p 𝔫).G 𝔫 c₀) specCPt, trivial⟩⟩
  let u_𝔞 : Γ(W, ⊤)ˣ :=
    (isUnit_absNorm_classCrossIdeal P p 𝔫 c
      ((yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 c₀).ι ≫ yOrbBaseμ (mkTrueSetup P p 𝔫).G 𝔫 c₀)).unit
  let e1 : (InvertibleSheaf.pullback ((⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).ι ≫
        q_glob_trueSetup P p 𝔫 c)).obj ω_glob ≅
      (InvertibleSheaf.pullback f_top).obj ((InvertibleSheaf.pullback s_inc).obj ω_glob) :=
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob) hq_eq) ≪≫
      (InvertibleSheaf.pullbackComp f_top s_inc).symm.app ω_glob
  let heω_check :
      (InvertibleSheaf.pullback ((⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o).Opens).ι ≫
          q_glob_trueSetup P p 𝔫 c)).obj ω_glob ≅
        (InvertibleSheaf.pullback (classPU P p 𝔫 c)).obj
          (globalHodgeLine ((mkTrueSetup P p 𝔫).G.X c).U_ab.toScheme (rmAbelianScheme ((mkTrueSetup P p 𝔫).G.X c)) g) :=
    eω_glob_trueSetup P p 𝔫 c
  have hu_spec : (Units.map x₀.appTop.hom.toMonoidHom u_𝔞 : Γ(Spec (.of ℂ), ⊤)) =
      toSpecℂ ⊤ (Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℂ) := by
    change x₀.appTop.hom (u_𝔞 : Γ(W, ⊤)) = _; rw [IsUnit.unit_spec, map_natCast, map_natCast]
  have hsm_scale : (InvertibleSheaf.pullback x₀).map (globalSectionsSmulIso (orbitω₀ (mkTrueSetup P p 𝔫) o) u_𝔞).hom ≫
        (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₀).hom =
      (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₀).hom ≫ ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℂ))) := by
    have hsm_u : (globalSectionsSmulIso (𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
          (Units.map x₀.appTop.hom.toMonoidHom u_𝔞)).hom =
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℂ))) := by
      apply ObjectProperty.hom_ext; exact congrArg (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul hu_spec
    rw [pullback_globalSectionsSmulIso, globalSectionsSmulIso_natural, hsm_u]
  have hmul1 : (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℂ))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ ((rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)⁻¹)) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) =
    (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ ((Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℂ) * ((rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)⁻¹))) :
        𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) := by
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫ (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm]
  have hmul2 : (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ ((Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℂ) * ((rmMoebiusMap 1 γ_c τ₀).toLinearMap.det)⁻¹))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ ((((normFactorScale P c)⁻¹ * discrScale F) ^ g)⁻¹))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) =
    (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ (((((normFactorScale P c₀)⁻¹ * discrScale F) ^ g)⁻¹) * automorphyFactor 1 γ_c⁻¹ τ))) :
        𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) := by
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫ (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul]
    refine congrArg (fun z ↦ (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z)) ?_
    have hcross := cross_automorphyFactor_inv_eq P card_infinitePlace_eq_finrank
      (classCrossMat_mem_GL2Plus P p 𝔫 c) (classCrossIdeal_ne_bot P p 𝔫 c)
      (by intro v; simpa only [orbitClass_orbitIdx_orbitQ 𝔫 c] using classCrossMat_lat P p 𝔫 c v) τ
    simp only [mul_pow, mul_inv]
    linear_combination (discrScale F ^ g)⁻¹ * hcross
  have hcol := fiberTriv₁_collapse_G (mkTrueSetup P p 𝔫).G (orbitClass_orbitIdx_orbitQ 𝔫 c)
    (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o) ⊤ (yOrbComplexBase (mkTrueSetup P p 𝔫).G 𝔫 o)
    (classUnifData P p 𝔫 c) ω_glob
    f_top s_inc (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o (1, q)) (classPU P p 𝔫 c) hp_eq
    (q_glob_trueSetup P p 𝔫 c) hq_eq (classUnifData_η_comp_pU P p 𝔫 c)
    (eω_orb_trueSetup P p 𝔫 c)
    (mkTrueCoverGluedPullbackIsoExplicitBundle
      (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫) (pairwise_disjoint_yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫)
      (iSup_yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫)
      (fun o' ↦ (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
      (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫) (orbitω₀ (mkTrueSetup P p 𝔫)) o q)
    (globalSectionsSmulIso (orbitω₀ (mkTrueSetup P p 𝔫) o) u_𝔞) (classCrossIso P p 𝔫 c)
    (eω_orb_trueSetup_eq P p 𝔫 c)
    (pullback_globalHodgeLine_eqToHom P p 𝔫 (orbitClass_orbitIdx_orbitQ 𝔫 c)
      (f_top ≫ orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o (1, q)))
    (pullback_globalHodgeLine_eqToHom_heq P p 𝔫 (orbitClass_orbitIdx_orbitQ 𝔫 c)
      (f_top ≫ orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o (1, q)))
    e1 rfl heω_check (eω_glob_trueSetup_eq P p 𝔫 c)
    τ x₀ hx₀ hxj (by rw [hq_eq, ← Category.assoc, hx₀])
    (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₀).hom
    _ _ _ _ _ hsm_scale (classCrossIso_inv_fiber_eval P p 𝔫 c τ) hmul1 hmul2
    ((normFactorScale P c)⁻¹ * discrScale F)
    (mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c)) (discrScale_ne_zero F)) rfl
  exact fiberTriv₁_congr_res ω_glob
    (congrArg (fun f ↦ rescaleHodgePullbackFamily f ((normFactorScale P c)⁻¹ * discrScale F)
      (mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c)) (discrScale_ne_zero F)))
      (famUnres_trueSetup_eq_lift P p 𝔫 c).symm)
    HEq.rfl HEq.rfl τ x₀ (sheetIncl_eq_trueSub P p 𝔫 o q).symm
    (rescale_lift_eta_eq P c ((mkTrueSetup P p 𝔫).G.X c)
      (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 o) ⊤ (yOrbComplexBase (mkTrueSetup P p 𝔫).G 𝔫 o)
      (classUnifData P p 𝔫 c) (classPU P p 𝔫 c) (classUnifData_η_comp_pU P p 𝔫 c)
      ((normFactorScale P c)⁻¹ * discrScale F)
      (mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c)) (discrScale_ne_zero F))
      (q_glob_trueSetup P p 𝔫 c) τ (by rw [hq_eq, ← Category.assoc, hx₀]))
    (fam_eta_comp_q_glob P p 𝔫 c τ) (sheetGlueIso_heq P p 𝔫 o q).symm
    (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₀).hom _ hcol

end FiberTrivReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
