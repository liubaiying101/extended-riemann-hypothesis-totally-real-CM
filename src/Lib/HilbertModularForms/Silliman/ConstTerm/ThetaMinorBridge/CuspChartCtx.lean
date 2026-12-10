module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.SubopenLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspOrbit
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspSectionLanding
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.Spec
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocus
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspChartLanding

/-!
# Even-Cusp `RMThetaChartCtx` and Hartogs `qExp` Builders

1. `chooseEvenFactor` & `chooseEvenFactor_isEven`: picks an orbit factor `j_c` making
   `orbitElem (j_c.1 * h_c) j_c.2 * spec.g_q ⟦c⟧` 2-adically even under `hsqf`.
2. `mkRMThetaChartCtx_of_OC` & `mkRMThetaChartCtx_of_spec`: constructs `ctx c : RMThetaChartCtx`
   (with `m₀ = 0`) at every `p`-unramified cusp `c`.
3. `mkPuncturedQExpHom` & `puncturedFun_mkPuncturedQExpHom`: Hartogs `q`-expansion ring hom
   from `formalPuncturedTopEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField Opposite Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section ContextAndHartogs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Selected orbit factor `j c` making `orbitElem (j.1 * h_c) j.2 * spec.g_q ⟦c⟧` 2-adically even. -/
def chooseEvenFactor {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg) (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb)
    (c : CuspPUnramFin p 𝔫) :
    OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg ⟦c⟧)) × OrbitQ 𝔫 :=
  (exists_orbit_factor_even_cusp U.G 𝔫 hsqf (orbitBaseClass 𝔫 (orbIdx pkg ⟦c⟧))
    (spec.cp_q ⟦c⟧) (yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) (orbIdx pkg ⟦c⟧) (compQ pkg ⟦c⟧))).choose

lemma chooseEvenFactor_isEven {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg) (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb)
    (c : CuspPUnramFin p 𝔫) :
    let o := orbIdx pkg ⟦c⟧
    let h_c := yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o (compQ pkg ⟦c⟧)
    let j_c := chooseEvenFactor hsqf I spec c
    IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j_c.2)
      (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) (j_c.1 * h_c) j_c.2 * spec.g_q ⟦c⟧) :=
  (exists_orbit_factor_even_cusp U.G 𝔫 hsqf (orbitBaseClass 𝔫 (orbIdx pkg ⟦c⟧))
    (spec.cp_q ⟦c⟧) (yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) (orbIdx pkg ⟦c⟧) (compQ pkg ⟦c⟧))).choose_spec

lemma yOrbUnrAct_toGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    (yOrbUnrAct U 𝔫 o h).asIso.hom ≫ yOrbUnrToGlobal U 𝔫 o =
      yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o) h).asIso.hom :=
  pullback.lift_fst _ _ _

/-- Generic `RMThetaChartCtx` (with `m₀ = 0`) for an abstract `OC : TrueOrbitCuspChartInput`
given that the shifted factor lands `(OC.chartOrb ⟦c⟧).c` in `D₊(Sum.inl 0)`. -/
def mkRMThetaChartCtx_of_OC (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (hc_V₀ :
      let o := cuspCompOrbIdx OC c
      let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) ∈
        (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 c₀ j_c.2))).opens (Sum.inl 0)) :
    RMThetaChartCtx (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2))
      (ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c ≫
        factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) j_c) where
  m₀ := 0
  hι_m₀ := by
    let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
    let o := cuspCompOrbIdx OC c
    let q₀ := OC.compQ ⟦c⟧
    let q_c := cuspCompQ OC c
    let c₀ := orbitBaseClass 𝔫 o
    let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o q₀
    let c_j := orbitClass 𝔫 c₀ j_c.2
    let V₀ := (rmAugC0Bundle (U.G.C0_aug c_j)).opens (Sum.inl 0)
    let ι_sub := ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c
    have hfac_null : factorToUnramifiedAbelian U 𝔫 H_lin o q_c j_c ≫
          rmAugNullMapToC0 (U.G.X c_j) (U.G.C0_aug c_j) =
        levelCoverTrueSubOpenProj U 𝔫 o q_c ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).hom ≫
          (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbFactorμ U.G 𝔫 c₀ j_c := by
      dsimp only [factorToUnramifiedAbelian]
      rw [Category.assoc, Category.assoc, finiteToAbelianOfRmMinCompactAug_comp,
        H_lin.factorToAugOpen_toNull o q_c j_c]
    have hproj_true : levelCoverTrueSubOpenProj U 𝔫 o q_c ≫
          (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).hom ≫
          (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yTrueιμ U.G 𝔫 o q_c =
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
          levelCoverTrueToGlobal U 𝔫 := by
      rw [yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q_c⟩, ← Category.assoc,
        show levelCoverTrueSubOpenProj U 𝔫 o q_c ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q_c⟩).ι =
          (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 from
          Scheme.Hom.resLE_comp_ι _ _,
        Category.assoc,
        show levelCoverTrueOpenProj U 𝔫 ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 from
          Scheme.Hom.resLE_comp_ι _ _]
    have hc_eq : (OC.chart c).c = yTrueUnrι U 𝔫 o q_c
        ((yOrbUnrAct U 𝔫 o h_c).asIso.hom (OC.chartOrb ⟦c⟧).c) := by
      change ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
        ((chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).c) = _
      rw [chartOfYOrbUnr_c]
      exact congrArg (fun f ↦ f (OC.chartOrb ⟦c⟧).c) (yTrueUnrι_act U 𝔫 (OC.cuspStepG c) o q₀)
    have : IsOpenImmersion (yTrueιμ U.G 𝔫 o q_c) := inferInstance
    have hcomp_true : ι_sub ≫ levelCoverTrueSubOpenProj U 𝔫 o q_c ≫
          (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).hom ≫
          (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yTrueιμ U.G 𝔫 o q_c =
        B_c.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 :=
      (congrArg (ι_sub ≫ ·) hproj_true).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ ((levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫))
            (ι_sub_comp_eq_ι_cl hg OC c hL_ne B_c hbdry_c)))
    intro x _
    rw [← preimage_rmAugC0Bundle_inl_eq_rmThetaOpen (U.G.X c_j) (U.G.C0_aug c_j) 0]
    change rmAugNullMapToC0 (U.G.X c_j) (U.G.C0_aug c_j)
      ((ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q_c j_c) x) ∈ V₀
    rw [← Scheme.Hom.comp_apply, Category.assoc, hfac_null]
    let y_x : yOrbμ U.G 𝔫 c₀ := (yOrbAbelianOpenμ U.G 𝔫 c₀).ι
      ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).hom (levelCoverTrueSubOpenProj U 𝔫 o q_c (ι_sub x)))
    change yOrbFactorμ U.G 𝔫 c₀ j_c y_x ∈ V₀
    have hy_true : yTrueιμ U.G 𝔫 o q_c y_x =
        levelCoverTrueToGlobal U 𝔫 ((levelCoverTrueAbelianOpen U 𝔫).ι
          (B_c.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c x)) :=
      congrArg (fun f ↦ f x) hcomp_true
    have hsp_Y' : (levelCoverTrueAbelianOpen U 𝔫).ι
        (B_c.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c x) ⤳
        (OC.chart c).c := by
      let p_x : Spec ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) :=
        Spec.map (CommRingCat.ofHom (B_c.e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _)))
          ((formalPuncturedCusp (OC.chart c).T _).ι x)
      have hpt : (levelCoverTrueAbelianOpen U 𝔫).ι
          (B_c.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c x) =
          (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c p_x :=
        congrArg (fun f ↦ f x)
          (B_c.puncturedClosedMor_comp hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c)
      rw [hpt]
      have h1 := (IsLocalRing.specializes_closedPoint p_x).map
        ((levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c).continuous
      rwa [fromSpecStalk_closedPoint_eq_of_mem_affine (OC.chart c).hW (OC.chart c).hc_mem] at h1
    have hc_g : levelCoverTrueToGlobal U 𝔫 (OC.chart c).c =
        yTrueιμ U.G 𝔫 o q_c ((yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom
          (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c)) := by
      rw [hc_eq]
      exact (congrArg (fun f ↦ f ((yOrbUnrAct U 𝔫 o h_c).asIso.hom (OC.chartOrb ⟦c⟧).c))
          (yTrueUnrι_toGlobal U 𝔫 o q_c)).trans
        (congrArg (fun z ↦ yTrueιμ U.G 𝔫 o q_c z)
          (congrArg (fun f ↦ f (OC.chartOrb ⟦c⟧).c) (yOrbUnrAct_toGlobal U 𝔫 o h_c)))
    have hsp_true : yTrueιμ U.G 𝔫 o q_c y_x ⤳
        yTrueιμ U.G 𝔫 o q_c ((yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom
          (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c)) := by
      rw [hy_true, ← hc_g]; exact hsp_Y'.map (levelCoverTrueToGlobal U 𝔫).continuous
    have hsp_orb : y_x ⤳ (yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom
        (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) :=
      (yTrueιμ U.G 𝔫 o q_c).isOpenEmbedding.isInducing.specializes_iff.mp hsp_true
    have hsp_C0 : yOrbFactorμ U.G 𝔫 c₀ j_c y_x ⤳
        yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) := by
      have h1 := hsp_orb.map (yOrbFactorμ U.G 𝔫 c₀ j_c).continuous
      have hfc : yOrbFactorμ U.G 𝔫 c₀ j_c
            ((yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c)) =
          yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) :=
        congrArg (fun f ↦ f (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c))
          (yOrbActμ_comp_factor U.G 𝔫 c₀ h_c j_c)
      rwa [hfc] at h1
    exact hsp_C0.mem_open V₀.isOpen hc_V₀

/-- Closed-point landing hypothesis for `mkRMThetaChartCtx_of_OC` from `OrbitChartQExpSpec`. -/
lemma chooseEvenFactor_closedPoint_mem_inl0 (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg) (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb)
    (c : CuspPUnramFin p 𝔫) :
    let o := orbIdx pkg ⟦c⟧
    let c₀ := orbitBaseClass 𝔫 o
    let h_c := yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o (compQ pkg ⟦c⟧)
    let j_c := chooseEvenFactor hsqf I spec c
    yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (I.chartOrb ⟦c⟧).c) ∈
      (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 c₀ j_c.2))).opens (Sum.inl 0) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  intro o c₀ h_c j_c
  exact orbitChart_closedPoint_mem_inl0 hg (I.chartOrb ⟦c⟧) (spec.hg_q_gl2 ⟦c⟧) (spec.td_q ⟦c⟧)
    (spec.hM ⟦c⟧) (spec.hφ ⟦c⟧) (I.hsec_cusp ⟦c⟧) (j_c.1 * h_c, j_c.2)
    (chooseEvenFactor_isEven hsqf I spec c)

/-- Generic Hartogs `q`-expansion ring hom `Γ(Z, W) →+* T` induced by a morphism
`ι : (formalPuncturedSpec T I).toScheme ⟶ Z` landing in `W`. -/
def mkPuncturedQExpHom {T : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    {Z : Scheme.{0}} (ι : (formalPuncturedSpec T I).toScheme ⟶ Z)
    (W : Z.Opens) (hle : (⊤ : (formalPuncturedSpec T I).toScheme.Opens) ≤ ι ⁻¹ᵁ W) :
    Γ(Z, W) →+* T :=
  (TateScheme.formalPuncturedTopEquiv T I hcodim).toRingHom.comp (ι.appLE W ⊤ hle).hom

lemma puncturedFun_mkPuncturedQExpHom {T : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    {Z : Scheme.{0}} (ι : (formalPuncturedSpec T I).toScheme ⟶ Z)
    (W : Z.Opens) (hle : (⊤ : (formalPuncturedSpec T I).toScheme.Opens) ≤ ι ⁻¹ᵁ W)
    (a : Γ(Z, W)) :
    (ι.appLE W ⊤ hle).hom a =
      puncturedFun T I (mkPuncturedQExpHom I hcodim ι W hle a) := by
  have hsymm (t : T) : (TateScheme.formalPuncturedTopEquiv T I hcodim).symm t =
      puncturedFun T I t := by
    change _ = (formalPuncturedSpec T I).ι.appTop.hom ((Scheme.ΓSpecIso (.of T)).inv t)
    exact (ConcreteCategory.congr_hom ((formalPuncturedSpec T I).ι_appTop)
      ((Scheme.ΓSpecIso (.of T)).inv t)).symm
  rw [← hsymm]
  exact ((TateScheme.formalPuncturedTopEquiv T I hcodim).symm_apply_apply _).symm

end ContextAndHartogs

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
