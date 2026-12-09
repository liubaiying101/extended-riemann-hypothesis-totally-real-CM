module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.AutRingNaturality

/-!
# Stabilizer-Invariance Reduction from `levelCoverTrue` to `yOrbUnr`

Reduces closed-point and generic-point `Stab_{H₁}((OC.chart c).section_)`-invariance on
`levelCoverTrue U 𝔫` to `Stab_{ker(orbitG0Proj)}((OC.chartOrb ⟦c⟧).section_)`-invariance on
`yOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧)`.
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

private lemma bundle_aut_congr_cl
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {b : Y ⟶ Spec (.of O')}
    {D₁ D₂ : FormalCuspChartData (F := F) O' b} (hD : D₁ = D₂)
    {B₁ : CompletedStalkHFracBundle D₁} {B₂ : CompletedStalkHFracBundle D₂} (hB : HEq B₁ B₂)
    (a : Y ⟶ Y) [IsIso a] (hf₁ : a D₁.c = D₁.c) (hf₂ : a D₂.c = D₂.c)
    {f₁ : D₁.T} {f₂ : D₂.T} (hf : HEq f₁ f₂) :
    (formalCuspRingEquivOfAut a hf₁ B₁.e_cl B₁.e_cl f₁ = f₁) ↔
      (formalCuspRingEquivOfAut a hf₂ B₂.e_cl B₂.e_cl f₂ = f₂) := by
  subst hD; cases hB; cases hf; rfl

private lemma bundle_aut_congr_gen
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {b : Y ⟶ Spec (.of O')}
    {D₁ D₂ : FormalCuspChartData (F := F) O' b} (hD : D₁ = D₂)
    {B₁ : CompletedStalkHFracBundle D₁} {B₂ : CompletedStalkHFracBundle D₂} (hB : HEq B₁ B₂)
    (a : Y ⟶ Y) [IsIso a]
    (hf₁ : a D₁.genericPoint = D₁.genericPoint) (hf₂ : a D₂.genericPoint = D₂.genericPoint)
    {f₁ : D₁.TK} {f₂ : D₂.TK} (hf : HEq f₁ f₂) :
    (formalCuspRingEquivOfAut a hf₁ B₁.e_gen B₁.e_gen f₁ = f₁) ↔
      (formalCuspRingEquivOfAut a hf₂ B₂.e_gen B₂.e_gen f₂ = f₂) := by
  subst hD; cases hB; cases hf; rfl

private lemma ofOI_inv_cl
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y₁ Y₂ : Scheme.{0}}
    {b₁ : Y₁ ⟶ Spec (.of O')} {b₂ : Y₂ ⟶ Spec (.of O')}
    (D₁ : FormalCuspChartData (F := F) O' b₁) (B₁ : CompletedStalkHFracBundle D₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι : ι ≫ b₂ = b₁)
    (a₁ : Y₁ ⟶ Y₁) [IsIso a₁] (a₂ : Y₂ ⟶ Y₂) [IsIso a₂] (hsq : a₁ ≫ ι = ι ≫ a₂)
    (hf₁ : a₁ D₁.c = D₁.c)
    (hf₂ : a₂ (chartOfOpenImmersion D₁ ι hι).c = (chartOfOpenImmersion D₁ ι hι).c)
    (f : D₁.T) :
    (formalCuspRingEquivOfAut a₂ hf₂
        (completedStalkHFracBundle_ofOpenImmersion D₁ B₁ ι hι).e_cl
        (completedStalkHFracBundle_ofOpenImmersion D₁ B₁ ι hι).e_cl f = f) ↔
      (formalCuspRingEquivOfAut a₁ hf₁ B₁.e_cl B₁.e_cl f = f) := by
  have heq := congrArg (fun e : D₁.T ≃+* D₁.T ↦ e f)
    (formalCuspRingEquivOfAut_openImmersion ι ι a₁ a₂ hsq
      (chartOfOpenImmersion_c D₁ ι hι) (chartOfOpenImmersion_c D₁ ι hι) hf₁ hf₂ B₁.e_cl B₁.e_cl)
  exact ⟨fun h ↦ heq.symm.trans h, fun h ↦ heq.trans h⟩

private lemma ofOI_inv_gen
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y₁ Y₂ : Scheme.{0}}
    {b₁ : Y₁ ⟶ Spec (.of O')} {b₂ : Y₂ ⟶ Spec (.of O')}
    (D₁ : FormalCuspChartData (F := F) O' b₁) (B₁ : CompletedStalkHFracBundle D₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι : ι ≫ b₂ = b₁)
    (a₁ : Y₁ ⟶ Y₁) [IsIso a₁] (a₂ : Y₂ ⟶ Y₂) [IsIso a₂] (hsq : a₁ ≫ ι = ι ≫ a₂)
    (hf₁ : a₁ D₁.genericPoint = D₁.genericPoint)
    (hf₂ : a₂ (chartOfOpenImmersion D₁ ι hι).genericPoint =
      (chartOfOpenImmersion D₁ ι hι).genericPoint)
    (f : D₁.TK) :
    (formalCuspRingEquivOfAut a₂ hf₂
        (completedStalkHFracBundle_ofOpenImmersion D₁ B₁ ι hι).e_gen
        (completedStalkHFracBundle_ofOpenImmersion D₁ B₁ ι hι).e_gen f = f) ↔
      (formalCuspRingEquivOfAut a₁ hf₁ B₁.e_gen B₁.e_gen f = f) := by
  have hη : (chartOfOpenImmersion D₁ ι hι).genericPoint = ι D₁.genericPoint :=
    congrArg (fun k : Spec (.of O') ⟶ Y₂ ↦ k D₁.genericBasePoint)
      (chartOfOpenImmersion_section D₁ ι hι)
  have heq := congrArg (fun e : D₁.TK ≃+* D₁.TK ↦ e f)
    (formalCuspRingEquivOfAut_openImmersion ι ι a₁ a₂ hsq hη hη hf₁ hf₂ B₁.e_gen B₁.e_gen)
  exact ⟨fun h ↦ heq.symm.trans h, fun h ↦ heq.trans h⟩

private lemma trueCover_inv_cl_step
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (c : CuspPUnramFin p 𝔫) (g : (levelCoverTrue U 𝔫).G)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c).section_)
    (hfx : (OC.chartOrb ⟦c⟧).section_ ≫
      (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
        (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
          (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom = (OC.chartOrb ⟦c⟧).section_)
    (f : CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O') :
    let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hfix)
        (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl
        (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl f = f) ↔
      (formalCuspRingEquivOfAut
        (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
          (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
            (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom
        (orbClosedPt_act_eq (OC.chartOrb ⟦c⟧) hfx)
        (B_orb ⟦c⟧).e_cl (B_orb ⟦c⟧).e_cl f = f) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
  have hfix₁ := cuspStepConjG_fixes_orbitSec OC rfl hfix
  have hq := (orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
    (OC.chartOrb ⟦c⟧) (cuspStepConjG OC c c g) hfix₁).1
  have hf₁ := orbClosedPt_act_eq
    (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧)) hfix₁
  have hD₂ : OC.chart c = chartOfOpenImmersion
      (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
      ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c)) := rfl
  have hB₂ : HEq (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c)
      (completedStalkHFracBundle_ofOpenImmersion
        (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
        (completedStalkHFracBundle_ofOpenImmersion (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
          (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
          (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)))
        ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
        ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c))) := HEq.refl _
  have hD₁ : chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧) =
      chartOfOpenImmersion (OC.chartOrb ⟦c⟧)
        (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
        (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) := rfl
  refine (bundle_aut_congr_cl hD₂ hB₂ _ (cuspClosedPt_act_eq OC hfix)
    (hD₂ ▸ cuspClosedPt_act_eq OC hfix) (HEq.refl f)).trans ?_
  refine (ofOI_inv_cl
    (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
    (completedStalkHFracBundle_ofOpenImmersion (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
      (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
      (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)))
    ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
    ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c))
    ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c c g)⁻¹).asIso.hom
    ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
    (cuspStepConjG_act_sq OC c c g) hf₁ (hD₂ ▸ cuspClosedPt_act_eq OC hfix) f).trans ?_
  refine (bundle_aut_congr_cl hD₁ (HEq.refl _) _ hf₁ (hD₁ ▸ hf₁) (HEq.refl f)).trans ?_
  exact ofOI_inv_cl (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
    (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
    (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
    (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
      (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
        (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom
    ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c c g)⁻¹).asIso.hom
    (yOrbUnrAct_comp_yTrueUnrι_of_fix U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
      (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹ hq)
    (orbClosedPt_act_eq (OC.chartOrb ⟦c⟧) hfx) (hD₁ ▸ hf₁) f

private lemma trueCover_inv_gen_step
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (c : CuspPUnramFin p 𝔫) (g : (levelCoverTrue U 𝔫).G)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c).section_)
    (hfx : (OC.chartOrb ⟦c⟧).section_ ≫
      (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
        (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
          (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom = (OC.chartOrb ⟦c⟧).section_)
    (f : CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')) :
    let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (orbGenericPt_act_eq (OC.chart c) hfix)
        (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_gen
        (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_gen f = f) ↔
      (formalCuspRingEquivOfAut
        (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
          (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
            (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom
        (orbGenericPt_act_eq (OC.chartOrb ⟦c⟧) hfx)
        (B_orb ⟦c⟧).e_gen (B_orb ⟦c⟧).e_gen f = f) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
  have hfix₁ := cuspStepConjG_fixes_orbitSec OC rfl hfix
  have hq := (orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
    (OC.chartOrb ⟦c⟧) (cuspStepConjG OC c c g) hfix₁).1
  have hf₁ := orbGenericPt_act_eq
    (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧)) hfix₁
  have hD₂ : OC.chart c = chartOfOpenImmersion
      (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
      ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c)) := rfl
  have hB₂ : HEq (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c)
      (completedStalkHFracBundle_ofOpenImmersion
        (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
        (completedStalkHFracBundle_ofOpenImmersion (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
          (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
          (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)))
        ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
        ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c))) := HEq.refl _
  have hD₁ : chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧) =
      chartOfOpenImmersion (OC.chartOrb ⟦c⟧)
        (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
        (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) := rfl
  refine (bundle_aut_congr_gen hD₂ hB₂ _ (orbGenericPt_act_eq (OC.chart c) hfix)
    (hD₂ ▸ orbGenericPt_act_eq (OC.chart c) hfix) (HEq.refl f)).trans ?_
  refine (ofOI_inv_gen
    (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
    (completedStalkHFracBundle_ofOpenImmersion (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
      (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
      (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)))
    ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
    ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c))
    ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c c g)⁻¹).asIso.hom
    ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
    (cuspStepConjG_act_sq OC c c g) hf₁
    (hD₂ ▸ orbGenericPt_act_eq (OC.chart c) hfix) f).trans ?_
  refine (bundle_aut_congr_gen hD₁ (HEq.refl _) _ hf₁ (hD₁ ▸ hf₁) (HEq.refl f)).trans ?_
  exact ofOI_inv_gen (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
    (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
    (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
    (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧)
      (yTrueActElem U.G 𝔫 (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹
        (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))).asIso.hom
    ((levelCoverTrue U 𝔫).σY' (cuspStepConjG OC c c g)⁻¹).asIso.hom
    (yOrbUnrAct_comp_yTrueUnrι_of_fix U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
      (cuspStepConjG OC c c g : TrueCoverGroup U.G 𝔫)⁻¹ hq)
    (orbGenericPt_act_eq (OC.chartOrb ⟦c⟧) hfx) (hD₁ ▸ hf₁) f

/-- Closed-point `Stab_{H₁}`-invariance at `OC.chart c` ↔ `Stab_{ker(orbitG0Proj)}`-invariance on
`OC.chartOrb ⟦c⟧`. -/
theorem stab_inv_cl_iff_orbit
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O') :
    let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) B_true.e_cl B_true.e_cl f = f) ↔
      (∀ (h_orb : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧)))
        (_hproj : orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧)) h_orb = 1)
        (hfix_orb : (OC.chartOrb ⟦c⟧).section_ ≫
            (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) h_orb).asIso.hom = (OC.chartOrb ⟦c⟧).section_),
        formalCuspRingEquivOfAut (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) h_orb).asIso.hom
          (orbClosedPt_act_eq (OC.chartOrb ⟦c⟧) hfix_orb)
          (B_orb ⟦c⟧).e_cl (B_orb ⟦c⟧).e_cl f = f) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  constructor
  · intro H h_orb hproj hfix_orb
    obtain ⟨h, hfix, hel⟩ := exists_H1_stab_of_orbitStab OC c h_orb hproj hfix_orb
    have hfx := (orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
      (OC.chartOrb ⟦c⟧) (cuspStepConjG OC c c h.1)
      (cuspStepConjG_fixes_orbitSec OC rfl hfix)).2.2
    have hcongr := formalCuspRingEquivOfAut_congr
      (congrArg (fun x ↦ (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) x).asIso.hom) hel)
      (orbClosedPt_act_eq (OC.chartOrb ⟦c⟧) hfx)
      (orbClosedPt_act_eq (OC.chartOrb ⟦c⟧) hfix_orb)
      (B_orb ⟦c⟧).e_cl (B_orb ⟦c⟧).e_cl
    exact (congrArg (fun e : (OC.chartOrb ⟦c⟧).T ≃+* (OC.chartOrb ⟦c⟧).T ↦ e f) hcongr).symm.trans
      ((trueCover_inv_cl_step OC B_orb c h.1 hfix hfx f).mp (H h hfix))
  · intro H h hfix
    have hfx := (orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
      (OC.chartOrb ⟦c⟧) (cuspStepConjG OC c c h.1)
      (cuspStepConjG_fixes_orbitSec OC rfl hfix)).2.2
    exact (trueCover_inv_cl_step OC B_orb c h.1 hfix hfx f).mpr
      (H _ (orbitG0Proj_cuspStepConjG_H1 OC c h hfix) hfx)

/-- Generic-point `Stab_{H₁}`-invariance at `OC.chart c` ↔ `Stab_{ker(orbitG0Proj)}`-invariance on
`OC.chartOrb ⟦c⟧`. -/
theorem stab_inv_gen_iff_orbit
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')) :
    let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (orbGenericPt_act_eq (OC.chart c) hfix) B_true.e_gen B_true.e_gen f = f) ↔
      (∀ (h_orb : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧)))
        (_hproj : orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx ⟦c⟧)) h_orb = 1)
        (hfix_orb : (OC.chartOrb ⟦c⟧).section_ ≫
            (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) h_orb).asIso.hom = (OC.chartOrb ⟦c⟧).section_),
        formalCuspRingEquivOfAut (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) h_orb).asIso.hom
          (orbGenericPt_act_eq (OC.chartOrb ⟦c⟧) hfix_orb)
          (B_orb ⟦c⟧).e_gen (B_orb ⟦c⟧).e_gen f = f) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  constructor
  · intro H h_orb hproj hfix_orb
    obtain ⟨h, hfix, hel⟩ := exists_H1_stab_of_orbitStab OC c h_orb hproj hfix_orb
    have hfx := (orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
      (OC.chartOrb ⟦c⟧) (cuspStepConjG OC c c h.1)
      (cuspStepConjG_fixes_orbitSec OC rfl hfix)).2.2
    have hcongr := formalCuspRingEquivOfAut_congr
      (congrArg (fun x ↦ (yOrbUnrAct U 𝔫 (OC.orbIdx ⟦c⟧) x).asIso.hom) hel)
      (orbGenericPt_act_eq (OC.chartOrb ⟦c⟧) hfx)
      (orbGenericPt_act_eq (OC.chartOrb ⟦c⟧) hfix_orb)
      (B_orb ⟦c⟧).e_gen (B_orb ⟦c⟧).e_gen
    exact (congrArg (fun e : (OC.chartOrb ⟦c⟧).TK ≃+* (OC.chartOrb ⟦c⟧).TK ↦ e f) hcongr).symm.trans
      ((trueCover_inv_gen_step OC B_orb c h.1 hfix hfx f).mp (H h hfix))
  · intro H h hfix
    have hfx := (orbitStab_of_trueCoverStab U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
      (OC.chartOrb ⟦c⟧) (cuspStepConjG OC c c h.1)
      (cuspStepConjG_fixes_orbitSec OC rfl hfix)).2.2
    exact (trueCover_inv_gen_step OC B_orb c h.1 hfix hfx f).mpr
      (H _ (orbitG0Proj_cuspStepConjG_H1 OC c h hfix) hfx)

end TrueCoverReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
