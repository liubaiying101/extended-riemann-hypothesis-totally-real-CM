module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberTrivAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleGlobEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Mathlib.Tactic.HaveI

/-!
# Canonical Factor Hodge Isomorphism & Complex Fiber Evaluation (`CanonicalFactorHodgeIso`)

On `mkTrueSetup P p 𝔫`, constructs the explicit canonical factor Hodge-line isomorphism
`canonicalFactorHodgeIso_trueSetup P p 𝔫 o q j` from `exists_crossOrbitIdealRel` +
`crossOrbitHodgeIsoSpec` + `sheetGlueIso`, and computes its exact complex fiber action relative
to `cuspGlobTriv₁` and `hodgeLineComplexIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section CanonFac

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Chosen cross-orbit `GL₂⁺(F)` matrix for factor `j` on orbit `o` (from `exists_crossOrbitIdealRel`). -/
def factorCrossMat (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : GL (Fin 2) F :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose

/-- Chosen cross-orbit integral ideal for factor `j` on orbit `o` (norm invertible over `OGlob`). -/
def factorCrossIdeal (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : Ideal (𝓞 F) :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose_spec.choose

lemma factorCrossMat_mem_GL2Plus (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    factorCrossMat P p 𝔫 o j ∈ GL2Plus F :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose_spec.choose_spec.1

lemma factorCrossIdeal_ne_bot (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    factorCrossIdeal P p 𝔫 o j ≠ ⊥ :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose_spec.choose_spec.2.1

lemma isUnit_absNorm_factorCrossIdeal (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {W : Scheme.{0}} (sW : W ⟶ Spec (.of (mkTrueSetup P p 𝔫).G.OGlob)) :
    IsUnit ((Ideal.absNorm (factorCrossIdeal P p 𝔫 o j) : ℕ) : Γ(W, ⊤)) :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose_spec.choose_spec.2.2.1 sW

lemma isUnit_absNorm_factorCrossIdeal_oUnr (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    IsUnit ((Ideal.absNorm (factorCrossIdeal P p 𝔫 o j) : ℕ) : (mkTrueSetup P p 𝔫).S.OUnr) := by
  let U := mkTrueSetup P p 𝔫
  have h := isUnit_absNorm_factorCrossIdeal P p 𝔫 o j (Spec.map (CommRingCat.ofHom U.S.toUnr))
  have h' := h.map (Scheme.ΓSpecIso (.of U.S.OUnr)).hom.hom
  rwa [map_natCast] at h'

lemma factorCrossMat_smul (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (τ : HilbertHalfSpace F) :
    factorCrossMat P p 𝔫 o j • τ =
      orbitElem (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 • τ :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose_spec.choose_spec.2.2.2.1 τ

lemma factorCrossMat_lat (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (v : Fin 2 → F) :
    let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    v ∈ polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* ((factorCrossMat P p 𝔫 o j)⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        factorCrossIdeal P p 𝔫 o j • polarizationLattice ((P.t c_j) : FractionalIdeal (𝓞 F)⁰ F) :=
  (exists_crossOrbitIdealRel (mkTrueSetup P p 𝔫) o j).choose_spec.choose_spec.2.2.2.2 v

/-- Cross-component Hodge isomorphism on `(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme` for any factor `j`. -/
def factorCrossIso (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    haveI : SmoothOfRelativeDimension g
        ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o j)).toOver.hom :=
      smooth_baseChange _ g _
    globalHodgeLine (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
        ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o j)) g ≅
      orbitω₀ U o := by
  let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
  letI := U.G.instFin1 c₀; letI := U.G.instFin2 c₀
  letI : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ * U.G.r c₀ * 1)) := U.G.instFin1 c_j
  letI : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ ^ U.G.i c_j * (U.G.r c₀ * U.G.r c₀ * 1))) :=
    U.G.instFin2 c_j
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI := orbitFuncFieldAlg U c₀
  exact crossOrbitHodgeIsoSpec (hr3 := U.G.hr3 c₀) (U.G.hpad c₀) (U.G.isUnit_card_base c₀)
    (U.G.isUnit_card_base c_j) (U.G.X c₀) (U.G.X c_j)
    (specFunctionFieldIso (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme)
    (orbToAbelian₀ U o) (orbToAbelian U.G 𝔫 o j) (yOrbTauμ U.G 𝔫 c₀)
    (factorCrossMat_mem_GL2Plus P p 𝔫 o j) (factorCrossIdeal_ne_bot P p 𝔫 o j)
    (isUnit_absNorm_factorCrossIdeal P p 𝔫 o j
      ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀))
    (factorCrossMat_lat P p 𝔫 o j) (orbToAbelian₀_genericPt U o) (by
      rw [orbitGenericComplexPt_eq U c₀, yOrbAbelianPtμ_comp_orbToAbelian, factorCrossMat_smul])

lemma factorCrossIso_fiber_eval (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (τ₀ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let x₀ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ₀
    have hxj : x₀ ≫ orbToAbelian U.G 𝔫 o j = (U.G.X c_j).ηU (γ_j • τ₀) := by
      rw [yOrbAbelianComplexPt_comp_orbToAbelian, ← factorCrossMat_smul P p 𝔫 o j]
    (InvertibleSheaf.pullback x₀).map (factorCrossIso P p 𝔫 o j).hom ≫ (orbitTriv₀ U o τ₀).hom =
      (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o j) x₀ (γ_j • τ₀) hxj).hom ≫
        specCSmulHom (rmMoebiusMap 1 γ_j τ₀).toLinearMap.det := by
  let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
  let γ_j := factorCrossMat P p 𝔫 o j; let x₀ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ₀
  let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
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
    rw [topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj]
    exact yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ'
  have hη₂ (τ' : HilbertHalfSpace F) :
      (D_unif.η τ' ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o ≫
        orbToAbelian U.G 𝔫 o j = (U.G.X c_j).ηU (γ_j • τ') := by
    dsimp only [D_unif, yOrbComplexUnifData]
    rw [topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj, yOrbAbelianComplexPt_comp_orbToAbelian,
      ← factorCrossMat_smul P p 𝔫 o j]
  have hraw := crossOrbitHodgeIsoSpec_fiber_det_all_tau (hr3 := U.G.hr3 c₀) (U.G.hpad c₀)
    (U.G.isUnit_card_base c₀) (U.G.isUnit_card_base c_j) (U.G.X c₀) (U.G.X c_j)
    (specFunctionFieldIso W) (orbToAbelian₀ U o) (orbToAbelian U.G 𝔫 o j) (yOrbTauμ U.G 𝔫 c₀)
    (factorCrossMat_mem_GL2Plus P p 𝔫 o j) (factorCrossIdeal_ne_bot P p 𝔫 o j)
    (isUnit_absNorm_factorCrossIdeal P p 𝔫 o j ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀))
    (factorCrossMat_lat P p 𝔫 o j) (orbToAbelian₀_genericPt U o) (by
      rw [orbitGenericComplexPt_eq U c₀, yOrbAbelianPtμ_comp_orbToAbelian, factorCrossMat_smul])
    (yOrbComplexBase U.G 𝔫 o) (yOrbComplexProj U.G 𝔫 o) D_unif hτ₁ hη₁ hη₂ τ₀
  have hx₀_unif : (D_unif.η τ₀ ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫
      yOrbComplexProj U.G 𝔫 o = x₀ := by
    dsimp only [D_unif, yOrbComplexUnifData, x₀]; rw [topLift_comp_ι, yOrbComplexPtC_proj]
  have htr : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ W} (hy : y₁ = y₂)
      (h1 : y₁ ≫ orbToAbelian₀ U o = (U.G.X c₀).ηU τ₀)
      (h2 : y₁ ≫ orbToAbelian U.G 𝔫 o j = (U.G.X c_j).ηU (γ_j • τ₀)),
      (InvertibleSheaf.pullback y₁).map (factorCrossIso P p 𝔫 o j).hom ≫
          (rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) y₁ τ₀ h1).hom =
        (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o j) y₁ (γ_j • τ₀) h2).hom ≫
          specCSmulHom (rmMoebiusMap 1 γ_j τ₀).toLinearMap.det →
      (InvertibleSheaf.pullback y₂).map (factorCrossIso P p 𝔫 o j).hom ≫
          (rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) y₂ τ₀ (hy ▸ h1)).hom =
        (rmPullbackTriv (U.G.X c_j) (orbToAbelian U.G 𝔫 o j) y₂ (γ_j • τ₀) (hy ▸ h2)).hom ≫
          specCSmulHom (rmMoebiusMap 1 γ_j τ₀).toLinearMap.det := by
    intro _ _ hy _ _ H; subst hy; exact H
  exact htr hx₀_unif _ _ hraw

/-- Orbit-level Hodge isomorphism `(orbToAbelian j)^* rmHodgeLine ≅ sheetIncl^* ω_glob`. -/
def factorOrbHodgeIso (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫; let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    (InvertibleSheaf.pullback (orbToAbelian U.G 𝔫 o j)).obj (rmHodgeLine (U.G.X c_j)) ≅
      (InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q)).obj (trueCoverGluedHodgeSheaf P p 𝔫) :=
  let U := mkTrueSetup P p 𝔫; let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let g := Module.finrank ℚ F
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
  haveI : SmoothOfRelativeDimension g
      ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o j)).toOver.hom :=
    smooth_baseChange _ g _
  globalHodgeLineBaseChangeIso (orbToAbelian U.G 𝔫 o j) (rmAbelianScheme (U.G.X c_j)) g ≪≫
    factorCrossIso P p 𝔫 o j ≪≫
    (sheetGlueIso P p 𝔫 o q).symm

/-- Projection from `levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩` to `(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme`. -/
def subOpenToOrbAbelian (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme ⟶
      (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)).toScheme :=
  levelCoverTrueSubOpenProj (mkTrueSetup P p 𝔫) 𝔫 o q ≫
    (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).hom

lemma factorToUnramifiedAbelian_trueSetup_eq (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    factorToUnramifiedAbelian (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j =
      subOpenToOrbAbelian P p 𝔫 o q ≫ orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o j := by
  let U := mkTrueSetup P p 𝔫
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  dsimp only [factorToUnramifiedAbelian, subOpenToOrbAbelian]
  rw [trueCoverHodgeLinInput_trueSetup_factorToAugOpen_comp_finiteToAbelian, Category.assoc]

lemma subOpenToOrbAbelian_comp_sheetIncl (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    subOpenToOrbAbelian P p 𝔫 o q ≫ sheetIncl P p 𝔫 o q =
      (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).ι ≫
        levelCoverTrueOpenProj (mkTrueSetup P p 𝔫) 𝔫 := by
  dsimp only [subOpenToOrbAbelian, sheetIncl]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact Scheme.Hom.resLE_comp_ι _ _

/-- Canonical `InvertibleSheaf` isomorphism on `levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩`
matching `S7OptionCBridgeData.eω_fac` and `mkNormalizedTateTriv_of_bridge`'s `e_fac`. -/
def canonicalFactorHodgeIso (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫; let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    (InvertibleSheaf.pullback (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).obj
        (rmHodgeLine (U.G.X c_j)) ≅
      (InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) :=
  let U := mkTrueSetup P p 𝔫; let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let pW := subOpenToOrbAbelian P p 𝔫 o q
  let u_j := orbToAbelian U.G 𝔫 o j
  let ω_g := trueCoverGluedHodgeSheaf P p 𝔫
  eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (rmHodgeLine (U.G.X c_j)))
      (factorToUnramifiedAbelian_trueSetup_eq P p 𝔫 o q j)) ≪≫
    (InvertibleSheaf.pullbackComp pW u_j).symm.app (rmHodgeLine (U.G.X c_j)) ≪≫
    (InvertibleSheaf.pullback pW).mapIso (factorOrbHodgeIso P p 𝔫 o q j) ≪≫
    (InvertibleSheaf.pullbackComp pW (sheetIncl P p 𝔫 o q)).app ω_g ≪≫
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_g)
      (subOpenToOrbAbelian_comp_sheetIncl P p 𝔫 o q)) ≪≫
    (InvertibleSheaf.pullbackComp (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
      (levelCoverTrueOpenProj U 𝔫)).symm.app ω_g

/-- Underlying `Scheme.Modules` isomorphism of `canonicalFactorHodgeIso`, for `e_fac` / `eω_fac`. -/
def canonicalFactorHodgeObjIso (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :=
  (ObjectProperty.ι _).mapIso (canonicalFactorHodgeIso P p 𝔫 o q j)

end CanonFac

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
