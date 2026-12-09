module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.AugIdealSameOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.DisjSameOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.StabImage

/-!
# Orbit-Chart Glue

Packages the orbit-chart fields (`chartOrb`, `hsec_cusp`, `haug_locus`, `hdisj_same_orb`,
`hstab_orb`, `hL_ne_orb`, `hU_fin_orb`) into `S7OrbitChartInstData`, builds `TrueOrbitCuspChartInput`,
and derives boundary membership (`hz_gen_of_trueOrbitChart`, `hz_cl_of_trueOrbitChart`) and
lattice/unit nondegeneracy (`hL_ne_of_orbitChart`, `hU_fin_of_orbitChart`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section OrbitChartGlue

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Section cusp-locus property exported by `OrbitChartInst.SecCuspAugLocus`. -/
def OrbitChartSecCuspProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))) : Prop :=
  ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) × OrbitQ 𝔫,
      ((chartOrb q).section_ ≫ yOrbUnrToGlobal U 𝔫 (orbIdx pkg q) ≫
          yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) j.2))

/-- Augmentation-ideal containment property exported by `OrbitChartInst.SecCuspAugLocus`. -/
def OrbitChartAugLocusProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))) : Prop :=
  ∀ (q : Quotient (cuspDiaSetoid p 𝔫))
    (sec : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx pkg q)),
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ∀ (hpt : sec (closedPoint U.S.OUnr) = (chartOrb q).c),
      (∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) × OrbitQ 𝔫,
        (sec ≫ yOrbUnrToGlobal U 𝔫 (orbIdx pkg q) ≫
            yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) j)
          (genericPoint (Spec (.of U.S.OUnr))) ∈
          rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) j.2))) →
      ∀ Q_id : Ideal (chartOrb q).T, Q_id.IsPrime →
        Q_id.comap (formalRingQ0LatAdicLiftHom (chartOrb q).ψ) =
          RingHom.ker (sectionCompletedEvalHom (chartOrb q) sec hpt) →
        FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id

/-- Same-orbit section disjointness property exported by `OrbitChartInst`. -/
def OrbitChartDisjProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))) : Prop :=
  ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
    ∀ (ho : orbIdx pkg q₁ = orbIdx pkg q₂)
      (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q₁))),
      (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx pkg q₁) h).asIso.hom ≫
          eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠ (chartOrb q₂).section_

/-- Borel stabilizer-image property exported by `OrbitChartInst.StabBorelAct`. -/
def OrbitChartStabProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))) : Prop :=
  ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
    (∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
        (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q))),
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) h =
        ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
      (chartOrb q).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx pkg q) h).asIso.hom =
        (chartOrb q).section_) ↔
      cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q

/-- Exact remaining exports from `OrbitChartInst` (over arbitrary `U, pkg`). -/
structure S7OrbitChartInstData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫) : Type 1 where
  chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))
  hL_ne_orb : ∀ q, (chartOrb q).L ≠ ⊥
  hU_fin_orb : ∀ q, (chartOrb q).U.FiniteIndex
  hsec_cusp : OrbitChartSecCuspProp U 𝔫 pkg chartOrb
  haug_locus : OrbitChartAugLocusProp U 𝔫 pkg chartOrb
  hdisj_same_orb : OrbitChartDisjProp U 𝔫 pkg chartOrb
  hstab_orb : OrbitChartStabProp U 𝔫 pkg chartOrb

/-- Specialization of `S7OrbitChartInstData` to `mkTrueSetup P p 𝔫` and `mkPrimeToPCuspPackage`. -/
abbrev S7OrbitChartInstInput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) : Type 1 :=
  S7OrbitChartInstData (mkTrueSetup P p 𝔫) 𝔫 (mkPrimeToPCuspPackage p 𝔫)

/-- Assemble `TrueOrbitCuspChartInput` directly from `S7OrbitChartInstData`. -/
def mkTrueOrbitCuspChartInput_of_orbitChartInst
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {pkg : PrimeToPCuspPackage F p 𝔫} {M_key : ℕ}
    (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (I : S7OrbitChartInstData U 𝔫 pkg) :
    TrueOrbitCuspChartInput U 𝔫 Q where
  pkg := pkg
  orbIdx := orbIdx pkg
  compQ := compQ pkg
  chartOrb := I.chartOrb
  cuspStepG := cuspStepG U 𝔫
  hcuspStepG_dia :=
    trueCuspStepDiaProp_of_stabImage U 𝔫 (orbIdx pkg) (compQ pkg) I.chartOrb
      ((trueCuspStabImageProp_iff U 𝔫 (orbIdx pkg) (compQ pkg) I.chartOrb).mpr I.hstab_orb)
  hstab_image :=
    (trueCuspStabImageProp_iff U 𝔫 (orbIdx pkg) (compQ pkg) I.chartOrb).mpr I.hstab_orb
  hlabel_class := hlabel_class_of_pkg pkg
  haug_same_orb :=
    haug_same_orb_of_cuspLocus U 𝔫 (orbIdx pkg) I.chartOrb I.hsec_cusp I.haug_locus
  hdisj_same_orb := I.hdisj_same_orb

/-- Every transported cusp generic point lies outside `levelCoverTrueAbelianOpen U 𝔫`. -/
theorem hz_gen_of_trueOrbitChart {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (hsec_cusp : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) × OrbitQ 𝔫,
        ((OC.chartOrb q).section_ ≫ yOrbUnrToGlobal U 𝔫 (OC.orbIdx q) ≫
            yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) j)
          (genericPoint (Spec (.of U.S.OUnr))) ∈
          rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) j.2)))
    (c : CuspPUnramFin p 𝔫) :
    (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉
      levelCoverTrueAbelianOpen U 𝔫 := by
  let o := OC.orbIdx ⟦c⟧
  let q₀ := OC.compQ ⟦c⟧
  obtain ⟨j, hj⟩ := hsec_cusp ⟦c⟧
  have hy_orb : yOrbUnrToGlobal U 𝔫 o
      ((OC.chartOrb ⟦c⟧).section_ (genericPoint (Spec (.of U.S.OUnr)))) ∉
      yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o) := by
    rw [mem_yOrbAbelianOpenμ_iff]
    exact fun h_all ↦ h_all j hj
  have hy_true : yTrueιμ U.G 𝔫 o q₀ (yOrbUnrToGlobal U 𝔫 o
      ((OC.chartOrb ⟦c⟧).section_ (genericPoint (Spec (.of U.S.OUnr))))) ∉
      yTrueAbelianOpenμ U.G 𝔫 :=
    (mem_yTrueAbelianOpenOfField_comp U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q₀ _).not.mpr hy_orb
  have hy0 : yTrueUnrι U 𝔫 o q₀
      ((OC.chartOrb ⟦c⟧).section_ (genericPoint (Spec (.of U.S.OUnr)))) ∉
      levelCoverTrueAbelianOpen U 𝔫 := by
    intro hmem
    change levelCoverTrueToGlobal U 𝔫 _ ∈ yTrueAbelianOpenμ U.G 𝔫 at hmem
    rw [← Scheme.Hom.comp_apply, yTrueUnrι_toGlobal, Scheme.Hom.comp_apply] at hmem
    exact hy_true hmem
  have hsec_eq : (OC.chart c).section_ =
      ((OC.chartOrb ⟦c⟧).section_ ≫ yTrueUnrι U 𝔫 o q₀) ≫
        ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom := by
    change (OC.toS7OrbitCuspChartData.chart c).section_ = _
    rw [OC.toS7OrbitCuspChartData.chart_section c]
    change (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ ≫ _ = _
    rw [chartOfYOrbUnr_section]; rfl
  have hpt_eq : (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) =
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
        (yTrueUnrι U 𝔫 o q₀ ((OC.chartOrb ⟦c⟧).section_ (genericPoint (Spec (.of U.S.OUnr))))) :=
    (congrArg (fun f : Spec (.of U.S.OUnr) ⟶ (levelCoverTrue U 𝔫).Y' ↦
      f (genericPoint (Spec (.of U.S.OUnr)))) hsec_eq).trans
      ((Scheme.Hom.comp_apply _ _ _).trans (congrArg _ (Scheme.Hom.comp_apply _ _ _)))
  rw [hpt_eq]
  intro hmem
  exact hy0 (((isInvariant_levelCoverTrueAbelianOpen U 𝔫).apply_mem_iff (OC.cuspStepG c)).mp hmem)

/-- Every transported cusp closed point lies outside `levelCoverTrueAbelianOpen U 𝔫`. -/
theorem hz_cl_of_trueOrbitChart {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (hsec_cusp : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) × OrbitQ 𝔫,
        ((OC.chartOrb q).section_ ≫ yOrbUnrToGlobal U 𝔫 (OC.orbIdx q) ≫
            yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) j)
          (genericPoint (Spec (.of U.S.OUnr))) ∈
          rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) j.2)))
    (c : CuspPUnramFin p 𝔫) :
    (OC.chart c).c ∉ levelCoverTrueAbelianOpen U 𝔫 := by
  let _ : IsDomain (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDomain
  have hgen : genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')) ⤳
      closedPoint (levelCoverTrue U 𝔫).E.O' :=
    genericPoint_specializes _
  have hsp : (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ⤳
      (OC.chart c).c := by
    rw [← (OC.chart c).section_closedPoint]
    exact hgen.map (OC.chart c).section_.continuous
  intro hmem
  exact hz_gen_of_trueOrbitChart OC hsec_cusp c
    (hsp.mem_open (levelCoverTrueAbelianOpen U 𝔫).isOpen hmem)

/-- Nondegeneracy of `(OC.chart c).L` inherited from `OC.chartOrb ⟦c⟧`. -/
theorem hL_ne_of_orbitChart {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (hL_ne_orb : ∀ q, (OC.chartOrb q).L ≠ ⊥) (c : CuspPUnramFin p 𝔫) :
    (OC.chart c).L ≠ ⊥ :=
  hL_ne_orb ⟦c⟧

/-- Finite-index unit subgroup `(OC.chart c).U` inherited from `OC.chartOrb ⟦c⟧`. -/
theorem hU_fin_of_orbitChart {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (hU_fin_orb : ∀ q, (OC.chartOrb q).U.FiniteIndex) (c : CuspPUnramFin p 𝔫) :
    (OC.chart c).U.FiniteIndex :=
  hU_fin_orb ⟦c⟧

end OrbitChartGlue

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
