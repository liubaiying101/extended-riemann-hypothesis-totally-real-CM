module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.HFracTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.StabImage
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.AutRingNaturality
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI

/-!
# Reduction of `levelCoverTrue` Cusp Automorphisms to `yOrbUnr`

Reduces `Stab_{H₁}((OC.chart c).section_)`-invariance of formal `q`-series (at both
closed and generic points) and diamond-step transitions `g : (levelCoverTrue U 𝔫).G` to `OrbitG0`
stabilizers of `(OC.chartOrb ⟦c⟧).section_` on `yOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section TrueCoverReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma orbClosedPt_act_eq {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) {f : Y ⟶ Y}
    (hfix : D.section_ ≫ f = D.section_) : f D.c = D.c := by
  have h := congrArg (fun k : Spec (.of O') ⟶ Y ↦ k (closedPoint O')) hfix
  change f (D.section_ (closedPoint O')) = D.section_ (closedPoint O') at h
  rwa [D.section_closedPoint] at h

lemma orbGenericPt_act_eq {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) {f : Y ⟶ Y}
    (hfix : D.section_ ≫ f = D.section_) : f D.genericPoint = D.genericPoint :=
  congrArg (fun k : Spec (.of O') ⟶ Y ↦ k D.genericBasePoint) hfix

lemma σY'_mul_hom (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (a b : (levelCoverTrue U 𝔫).G) :
    ((levelCoverTrue U 𝔫).σY' a).asIso.hom ≫ ((levelCoverTrue U 𝔫).σY' b).asIso.hom =
      ((levelCoverTrue U 𝔫).σY' (b * a)).asIso.hom := by
  rw [map_mul, Aut.mul_asIso]; rfl

/-- Conjugates a step `g : L.G` moving `c₁` to `c₂` (with `⟦c₁⟧ = ⟦c₂⟧`) to a stabilizer element
`g_s = (OC.cuspStepG c₁)⁻¹ * g * OC.cuspStepG c₂` of the orbit chart section at `⟦c₁⟧`. -/
def cuspStepConjG {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c₁ c₂ : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue U 𝔫).G) : (levelCoverTrue U 𝔫).G :=
  (OC.cuspStepG c₁)⁻¹ * g * OC.cuspStepG c₂

lemma cuspStepConjG_act_sq {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c₁ c₂ : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue U 𝔫).G) :
    ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c₁ c₂ g)⁻¹).asIso.hom ≫
        ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c₂)).asIso.hom =
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c₁)).asIso.hom ≫
        ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom := by
  rw [σY'_mul_hom, σY'_mul_hom]; congr 2; dsimp only [cuspStepConjG]; group

lemma eDia_cuspStepConjG_eq {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (hstep : OC.cuspStepG = cuspStepG U 𝔫)
    (c₁ c₂ : CuspPUnramFin p 𝔫) (g : (levelCoverTrue U 𝔫).G) :
    (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk (cuspStepConjG OC c₁ c₂ g)) =
      (cuspStepRay p c₂)⁻¹ * (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) *
        cuspStepRay p c₁ := by
  dsimp only [cuspStepConjG]
  rw [hstep, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    map_mul, map_mul, map_inv, eDia_cuspStepG, eDia_cuspStepG, inv_inv]
  rw [mul_comm (cuspStepRay p c₁), mul_comm ((levelCoverTrue U 𝔫).eDia _ * cuspStepRay p c₁),
    ← mul_assoc]

lemma cuspStepConjG_fixes_orbitSec {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) {c₁ c₂ : CuspPUnramFin p 𝔫}
    (hq : (⟦c₁⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦c₂⟧) {g : (levelCoverTrue U 𝔫).G}
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_) :
    (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫
        ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c₁ c₂ g)⁻¹).asIso.hom =
      (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ := by
  let L := levelCoverTrue U 𝔫
  have h1 : (OC.chart c₁).section_ =
      (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫ (L.σY' (OC.cuspStepG c₁)).asIso.hom :=
    OC.toS7OrbitCuspChartData.chart_section c₁
  have h2 : (OC.chart c₂).section_ =
      (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫ (L.σY' (OC.cuspStepG c₂)).asIso.hom :=
    (OC.toS7OrbitCuspChartData.chart_section c₂).trans (by rw [hq]; rfl)
  rw [h1, h2] at hsec
  apply (cancel_mono (L.σY' (OC.cuspStepG c₂)).asIso.hom).mp
  rw [Category.assoc, cuspStepConjG_act_sq, ← Category.assoc]; exact hsec

lemma orbitStab_of_trueCoverStab (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫)
    (D_orb :
      let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (g_s : TrueCoverGroup U.G 𝔫)
    (hfix : (chartOfYOrbUnr U 𝔫 o q₀ D_orb).section_ ≫
        ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom =
      (chartOfYOrbUnr U 𝔫 o q₀ D_orb).section_) :
    ((g_s⁻¹.1 o).1.2 • q₀ = q₀) ∧
    (∃ hd : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_s) ∈ diamondStab 𝔫,
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o) (yTrueActElem U.G 𝔫 g_s⁻¹ o q₀) =
        ⟨(levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_s), hd⟩) ∧
    D_orb.section_ ≫ (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g_s⁻¹ o q₀)).asIso.hom =
      D_orb.section_ := by
  have : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  have hpt : ((chartOfYOrbUnr U 𝔫 o q₀ D_orb).section_ ≫
      ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom) (closedPoint (levelCoverTrue U 𝔫).E.O') =
      (chartOfYOrbUnr U 𝔫 o q₀ D_orb).c := by
    rw [hfix]; exact (chartOfYOrbUnr U 𝔫 o q₀ D_orb).section_closedPoint
  have hq : (g_s⁻¹.1 o).1.2 • q₀ = q₀ :=
    (chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫 D_orb D_orb g_s⁻¹ hpt).2
  have hproj := orbitG0Proj_yTrueActElem_of_mem U 𝔫 g_s o q₀ rfl hq
  have hsec' : (D_orb.section_ ≫
        (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g_s⁻¹ o q₀)).asIso.hom) ≫ yTrueUnrι U 𝔫 o q₀ =
      D_orb.section_ ≫ yTrueUnrι U 𝔫 o q₀ := by
    have hcomp := chartOfYOrbUnr_section_comp_act U 𝔫 o q₀ D_orb g_s⁻¹
    rw [hq] at hcomp
    exact hcomp.symm.trans (hfix.trans (chartOfYOrbUnr_section U 𝔫 o q₀ D_orb))
  exact ⟨hq, hproj, (cancel_mono (yTrueUnrι U 𝔫 o q₀)).mp hsec'⟩

lemma yOrbUnrAct_comp_yTrueUnrι_of_fix (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (g : TrueCoverGroup U.G 𝔫)
    (hq : (g.1 o).1.2 • q₀ = q₀) :
    (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q₀)).asIso.hom ≫ yTrueUnrι U 𝔫 o q₀ =
      yTrueUnrι U 𝔫 o q₀ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom := by
  have h := yTrueUnrι_act U 𝔫 g o q₀; rw [hq] at h; exact h.symm

lemma exists_H1_stab_of_orbitStab
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (h_orb : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧)))
    (hproj : orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧)) h_orb = 1)
    (hfix_orb : (OC.chartOrb ⟦c⟧).section_ ≫
        (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) h_orb).asIso.hom = (OC.chartOrb ⟦c⟧).section_) :
    ∃ (h : (levelCoverTrue U 𝔫).H₁)
      (_hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart c).section_),
      yTrueActElem U.G 𝔫 (cuspStepConjG OC c c h.1 : TrueCoverGroup U.G 𝔫)⁻¹
        (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) = h_orb := by
  let L := levelCoverTrue U 𝔫
  let o := OC.orbIdx ⟦c⟧; let q₀ := OC.compQ ⟦c⟧
  obtain ⟨g_s, hg_dia, hg_el⟩ :=
    exists_trueCoverGroup_eq_yTrueActElem U 𝔫 o q₀ 1 (one_mem _) h_orb hproj
  let g_sL : L.G := g_s; let s_c := OC.cuspStepG c; let g : L.G := s_c * g_sL * s_c⁻¹
  have hg_mem : g ∈ L.H₁ := by
    rw [← QuotientGroup.eq_one_iff]; apply L.eDia.injective
    rw [map_one, show (QuotientGroup.mk g : L.G ⧸ L.H₁) =
        QuotientGroup.mk s_c * QuotientGroup.mk g_sL * (QuotientGroup.mk s_c)⁻¹ from rfl,
      map_mul, map_mul, map_inv, show L.eDia (QuotientGroup.mk g_sL) = 1 from hg_dia,
      mul_one, mul_inv_cancel]
  have hconj : cuspStepConjG OC c c g = g_sL := by dsimp only [cuspStepConjG, g, s_c]; group
  have hq : (g_s⁻¹.1 o).1.2 • q₀ = q₀ := by
    have h1 : (g_s⁻¹.1 o).1.2 = 1 := by
      change ((g_s.1 o).1.2)⁻¹ = 1; rw [← eDia_levelCoverTrue_eq U 𝔫 g_s o]; exact hg_dia
    rw [h1, one_smul]
  have hfix_q : (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ ≫
      (L.σY' g_sL⁻¹).asIso.hom = (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ := by
    change (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ ≫
        ((levelCoverTrue U 𝔫).σY' (g_s⁻¹ : TrueCoverGroup U.G 𝔫)).asIso.hom = _
    rw [chartOfYOrbUnr_section_comp_act U 𝔫 o q₀ (OC.chartOrb ⟦c⟧) g_s⁻¹, hq, hg_el, hfix_orb,
      ← chartOfYOrbUnr_section U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)]
  have hfix_c : (OC.chart c).section_ ≫ (L.σY' g⁻¹).asIso.hom = (OC.chart c).section_ := by
    rw [show (OC.chart c).section_ =
        (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ ≫ (L.σY' s_c).asIso.hom from
        OC.toS7OrbitCuspChartData.chart_section c,
      Category.assoc, ← cuspStepConjG_act_sq OC c c g, hconj, ← Category.assoc, hfix_q]
  exact ⟨⟨g, hg_mem⟩, hfix_c, by
    change yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹ o q₀ = h_orb
    rw [hconj]; exact hg_el⟩

lemma orbitG0Proj_cuspStepConjG_H1
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (h : (levelCoverTrue U 𝔫).H₁)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
      (OC.chart c).section_) :
    orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧))
      (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c h.1 : TrueCoverGroup U.G 𝔫)⁻¹
        (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) = 1 := by
  let L := levelCoverTrue U 𝔫
  let g_s : TrueCoverGroup U.G 𝔫 := cuspStepConjG OC c c h.1
  obtain ⟨-, ⟨hd, hproj⟩, -⟩ := orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
    (OC.chartOrb ⟦c⟧) g_s (cuspStepConjG_fixes_orbitSec OC rfl hfix)
  refine hproj.trans (Subtype.ext ?_)
  have hh1 : (QuotientGroup.mk h.1 : L.G ⧸ L.H₁) = 1 := (QuotientGroup.eq_one_iff h.1).mpr h.2
  change L.eDia (QuotientGroup.mk ((OC.cuspStepG c)⁻¹ * h.1 * OC.cuspStepG c)) = 1
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hh1,
    mul_one, inv_mul_cancel, map_one]

/-- Shared two-step open-immersion reduction of `formalCuspRingEquivOfAut` from `OC.chart c` to
`OC.chartOrb ⟦c⟧` (handles both closed and generic points). -/
theorem formalCuspRingEquivOfAut_trueCover_eq_orbit
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue U 𝔫).G)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c).section_)
    {z₀ : yOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧)} {z₁ z₂ : (levelCoverTrue U 𝔫).Y'}
    (hz₁ : z₁ = yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) z₀)
    (hz₂ : z₂ = ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom z₁)
    (hf₀ : (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
      (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
        (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom z₀ = z₀)
    (hf₁ : ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c c g)⁻¹).asIso.hom z₁ = z₁)
    (hf₂ : ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom z₂ = z₂)
    {T : Type} [CommRing T]
    (e₀ : AdicCompletion (maximalIdeal ((yOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧)).presheaf.stalk z₀))
      ((yOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧)).presheaf.stalk z₀) ≃+* T) :
    letI : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) :=
      isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
    let e₁ := (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq _ hz₁)).trans e₀
    let e₂ := (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq _ hz₂)).trans e₁
    formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom hf₂ e₂ e₂ =
      formalCuspRingEquivOfAut (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
        (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
          (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom hf₀ e₀ e₀ := by
  let o := OC.orbIdx ⟦c⟧; let q₀ := OC.compQ ⟦c⟧
  let : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  let g_s : TrueCoverGroup U.G 𝔫 := cuspStepConjG OC c c g
  have hq := (orbitStab_of_trueCoverStab U 𝔫 o q₀ (OC.chartOrb ⟦c⟧) g_s
    (cuspStepConjG_fixes_orbitSec OC rfl hfix)).1
  let e₁ := (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq _ hz₁)).trans e₀
  exact (formalCuspRingEquivOfAut_openImmersion
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
      ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom
      ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
      (cuspStepConjG_act_sq OC c c g) hz₂ hz₂ hf₁ hf₂ e₁ e₁).trans
    (formalCuspRingEquivOfAut_openImmersion
      (yTrueUnrι U 𝔫 o q₀) (yTrueUnrι U 𝔫 o q₀)
      (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g_s⁻¹ o q₀)).asIso.hom
      ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom
      (yOrbUnrAct_comp_yTrueUnrι_of_fix U 𝔫 o q₀ g_s⁻¹ hq) hz₁ hz₁ hf₀ hf₁ e₀ e₀)


end TrueCoverReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
