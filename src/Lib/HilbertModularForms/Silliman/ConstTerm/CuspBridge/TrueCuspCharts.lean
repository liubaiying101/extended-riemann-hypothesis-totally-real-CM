module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelBoundaryBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueOrbChartEmbed
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
import Mathlib.Tactic.HaveI

/-!
# Multi-Cusp Formal Tate Charts, `hsec_dia`, and Mod-`p` Separation on `levelCoverTrue`

Packages `TrueOrbitCuspChartInput` over `Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key`
(with `hπ_over := Q.hπ_over`), together with:
- `pkg : PrimeToPCuspPackage F p 𝔫`,
- `hcuspStepG_dia` (`eDia`-compatibility of `cuspStepG`) and `hstab_image` (stabilizer-image
  identification with `Stab_{G_dia}`),
- `hlabel_class` (narrow-class cusp-label specification),
- `toS7OrbitCuspChartData`, `chart`, `hsec_dia`, `toMultiCuspTateModel`, `hsep`, and
  `uniqueOrbitFiber`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section TrueMultiCusp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `eDia`-compatibility predicate for `cuspStepG` on `levelCoverTrue U 𝔫`: for every diamond
class `[𝔞]` and every `p`-unramified cusp `c`, some lift `g ∈ (levelCoverTrue U 𝔫).G` of
`rayClassMk 𝔫 𝔞` moves the `c`-section to the `cuspDiaAct p 𝔞 c`-section via `σY' g⁻¹`. -/
def TrueCuspStepDiaProp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (compQ : Quotient (cuspDiaSetoid p 𝔫) → OrbitQ 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q)))
    (cuspStepG : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).G) : Prop :=
  let L := levelCoverTrue U 𝔫
  ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫),
    ∃ g : L.G,
      L.eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞 ∧
      ((chartOfYOrbUnr U 𝔫 (orbIdx ⟦c⟧) (compQ ⟦c⟧) (chartOrb ⟦c⟧)).section_ ≫
          (L.σY' (cuspStepG c)).asIso.hom) ≫
          (L.σY' g⁻¹).asIso.hom =
        (chartOfYOrbUnr U 𝔫 (orbIdx ⟦cuspDiaAct p 𝔞 c⟧) (compQ ⟦cuspDiaAct p 𝔞 c⟧)
            (chartOrb ⟦cuspDiaAct p 𝔞 c⟧)).section_ ≫
          (L.σY' (cuspStepG (cuspDiaAct p 𝔞 c))).asIso.hom

/-- Stabilizer-image compatibility predicate on `levelCoverTrue U 𝔫`:
`im(Stab_G(sec_q) → G_dia) = Stab_{G_dia}(Quotient.out q)`. -/
def TrueCuspStabImageProp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (compQ : Quotient (cuspDiaSetoid p 𝔫) → OrbitQ 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q))) : Prop :=
  let L := levelCoverTrue U 𝔫
  ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
    (∃ g : L.G,
      L.eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞 ∧
      (chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_ ≫
          (L.σY' g⁻¹).asIso.hom =
        (chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_) ↔
      cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q

/-- Analytic Tate-chart cusp-label predicate under any canonical embedding `φO : U.S.OUnr →+* ℂ`
(`φO.comp U.S.toUnr = U.G.ιO`): `chartOrb q` is the formal `q`-expansion chart at a `P`-cusp
representative `𝒜_P` of `(Quotient.out q).1` on `yOrbUnr U 𝔫 (orbIdx q)`. -/
def TrueCuspLabelTateProp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (compQ : Quotient (cuspDiaSetoid p 𝔫) → OrbitQ 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q))) : Prop :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (φO : U.S.OUnr →+* ℂ),
    φO.comp U.S.toUnr = U.G.ιO →
    ∃ (𝒜_P : CuspRep F) (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ yOrbUnr U 𝔫 (orbIdx q))),
      𝒜_P.toCusp P 𝔫 = (Quotient.out q).1 ∧
      (∀ τ : HilbertHalfSpace F,
        η τ ≫ yOrbUnrBase U 𝔫 (orbIdx q) = Spec.map (CommRingCat.ofHom φO)) ∧
      (∀ τ : HilbertHalfSpace F,
        η τ ≫ yOrbUnrToGlobal U 𝔫 (orbIdx q) ≫
            yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) (1, compQ q) =
          ((U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) (compQ q))).point
            (𝒜_P.mat • τ)).left) ∧
      ∀ a : Γ(yOrbUnr U 𝔫 (orbIdx q), (chartOrb q).W),
        ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
          ∃ hW : η τ (closedPoint ℂ) ∈ (chartOrb q).W,
            HasSum
              (fun ν : PosSupport (chartOrb q).M_hi ↦
                φO (((chartOrb q).φ a).1.1.coeff ν) * eF ν.1 τ)
              (evalSectionAtComplexPt (η τ) (chartOrb q).W hW a)

/-- Per-`G_dia`-orbit cusp-chart input on `levelCoverTrue U 𝔫` over
`Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key` (`hπ_over := Q.hπ_over`), equipped
with `PrimeToPCuspPackage`, `eDia`/stabilizer-image compatibility (`hcuspStepG_dia`, `hstab_image`),
and analytic cusp-label compatibility (`hlabel_class`). -/
structure TrueOrbitCuspChartInput (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key) : Type 2 where
  pkg : PrimeToPCuspPackage F p 𝔫
  orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫
  compQ : Quotient (cuspDiaSetoid p 𝔫) → OrbitQ 𝔫
  chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q))
  cuspStepG : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).G
  hcuspStepG_dia : TrueCuspStepDiaProp U 𝔫 orbIdx compQ chartOrb cuspStepG
  hstab_image : TrueCuspStabImageProp U 𝔫 orbIdx compQ chartOrb
  hlabel_class : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) (compQ q) = (pkg.rep q).cl
  haug_same_orb : ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)) (ho : orbIdx q₁ = orbIdx q₂)
    (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx q₂) :=
      (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
        eqToHom (congrArg (yOrbUnr U 𝔫) ho)
    ∀ (hpt : sec₁ (closedPoint U.S.OUnr) = (chartOrb q₂).c)
      (Q_id : Ideal (chartOrb q₂).T), Q_id.IsPrime →
      Q_id.comap (formalRingQ0LatAdicLiftHom (chartOrb q₂).ψ) =
        RingHom.ker (sectionCompletedEvalHom (chartOrb q₂) sec₁ hpt) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id
  hdisj_same_orb : ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
    ∀ (ho : orbIdx q₁ = orbIdx q₂) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
      (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
          eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠ (chartOrb q₂).section_

namespace TrueOrbitCuspChartInput

variable {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}

/-- Assembles `S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q.toPow.toQuot` from
`TrueOrbitCuspChartInput`, discharging `hπ_over` via `Q.hπ_over`. -/
def toS7OrbitCuspChartData (C : TrueOrbitCuspChartInput U 𝔫 Q) :
    S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q.toPow.toQuot where
  hπ_over := Q.hπ_over
  orbitChart q := chartOfYOrbUnr U 𝔫 (C.orbIdx q) (C.compQ q) (C.chartOrb q)
  cuspStepG := C.cuspStepG

/-- `FormalCuspChartData` at EVERY `p`-unramified cusp `c : CuspPUnramFin p 𝔫` on
`levelCoverTrue U 𝔫`. -/
def chart (C : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) :
    FormalCuspChartData (F := F) (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).sY' :=
  C.toS7OrbitCuspChartData.chart c

/-- Automatic `G_dia`-invariance `hsec_dia` of the quotient cusp sections on
`quotient (levelCoverTrue U 𝔫).σY'`. -/
theorem hsec_dia (C : TrueOrbitCuspChartInput U 𝔫 Q)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫) :
    (C.chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
        projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ =
      (C.chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫
        projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ :=
  C.toS7OrbitCuspChartData.hsec_dia 𝔞 g hg hg'

/-- Underlying `MultiCuspTateModel P p 𝔫 (levelCoverTrue U 𝔫).E.O'`. -/
def toMultiCuspTateModel (C : TrueOrbitCuspChartInput U 𝔫 Q) :
    MultiCuspTateModel P p 𝔫 (levelCoverTrue U 𝔫).E.O' :=
  C.toS7OrbitCuspChartData.toMultiCuspTateModel

/-- **Mod-`p` Cusp Separation `hsep` on `quotient (levelCoverTrue U 𝔫).σY'`:**
combines `multiCusp_closedPoint_ne`, `isNormalScheme_levelCoverTrue`,
`isGRing_stalk_levelCoverTrue`, `augIdeal_le_prime_ofOpenImmersion`, and unconditional
cross-component separation. -/
theorem hsep (C : TrueOrbitCuspChartInput U 𝔫 Q)
    {c₁ c₂ : CuspPUnramFin p 𝔫} (hne : ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    C.toMultiCuspTateModel.sec c₁ (closedPoint (levelCoverTrue U 𝔫).E.O') ≠
      C.toMultiCuspTateModel.sec c₂ (closedPoint (levelCoverTrue U 𝔫).E.O') := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  refine multiCusp_closedPoint_ne C.toS7OrbitCuspChartData
    (isNormalScheme_levelCoverTrue U 𝔫) (isGRing_stalk_levelCoverTrue U 𝔫) ?_ ?_ hne
  · intro q₁ q₂ g hpt Q_id hQp hQ
    let g' : TrueCoverGroup U.G 𝔫 := g
    obtain ⟨ho, hq⟩ := chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫
      (C.chartOrb q₁) (C.chartOrb q₂) g' hpt
    have : IsOpenImmersion (yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂)) :=
      isOpenImmersion_yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂)
    let h_el := yTrueActElem U.G 𝔫 g' (C.orbIdx q₁) (C.compQ q₁)
    let sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (C.orbIdx q₂) :=
      (C.chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (C.orbIdx q₁) h_el).asIso.hom ≫
        eqToHom (congrArg (yOrbUnr U 𝔫) ho)
    have hsec₁ : sec₁ ≫ yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂) =
        (C.toS7OrbitCuspChartData.orbitChart q₁).section_ ≫
          ((levelCoverTrue U 𝔫).σY' g).asIso.hom :=
      ((Category.assoc _ _ _).trans
        ((congrArg ((C.chartOrb q₁).section_ ≫ ·)
          ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (eqToHom_comp_yTrueUnrι U 𝔫 ho hq)))).trans
          (Category.assoc _ _ _).symm)).trans
        (chartOfYOrbUnr_section_comp_act U 𝔫 (C.orbIdx q₁) (C.compQ q₁) (C.chartOrb q₁) g').symm
    exact @augIdeal_le_prime_ofOpenImmersion F _ _ _ U.S.OUnr _ _ _ _ _ _ _ _
      (C.chartOrb q₂) (yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂)) _
      (yTrueUnrι_base U 𝔫 (C.orbIdx q₂) (C.compQ q₂))
      ((C.toS7OrbitCuspChartData.orbitChart q₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
      hpt sec₁ hsec₁ (C.haug_same_orb q₁ q₂ ho h_el) Q_id hQp hQ
  · intro q₁ q₂ hq_ne g heq
    let g' : TrueCoverGroup U.G 𝔫 := g
    by_cases ho : C.orbIdx q₁ = C.orbIdx q₂
    · have heq1 : (chartOfYOrbUnr U 𝔫 (C.orbIdx q₁) (C.compQ q₁) (C.chartOrb q₁)).section_ ≫
          ((levelCoverTrue U 𝔫).σY' g').asIso.hom =
          (chartOfYOrbUnr U 𝔫 (C.orbIdx q₂) (C.compQ q₂) (C.chartOrb q₂)).section_ := heq
      have hpt : ((chartOfYOrbUnr U 𝔫 (C.orbIdx q₁) (C.compQ q₁) (C.chartOrb q₁)).section_ ≫
          ((levelCoverTrue U 𝔫).σY' g').asIso.hom) (closedPoint (levelCoverTrue U 𝔫).E.O') =
          (chartOfYOrbUnr U 𝔫 (C.orbIdx q₂) (C.compQ q₂) (C.chartOrb q₂)).c := by
        rw [heq1]
        exact (chartOfYOrbUnr U 𝔫 (C.orbIdx q₂) (C.compQ q₂) (C.chartOrb q₂)).section_closedPoint
      have hq := (chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫
        (C.chartOrb q₁) (C.chartOrb q₂) g' hpt).2
      have : IsOpenImmersion (yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂)) :=
        isOpenImmersion_yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂)
      let h_el := yTrueActElem U.G 𝔫 g' (C.orbIdx q₁) (C.compQ q₁)
      have heq' : ((C.chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (C.orbIdx q₁) h_el).asIso.hom ≫
            eqToHom (congrArg (yOrbUnr U 𝔫) ho)) ≫ yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂) =
          (C.chartOrb q₂).section_ ≫ yTrueUnrι U 𝔫 (C.orbIdx q₂) (C.compQ q₂) :=
        ((Category.assoc _ _ _).trans
          ((congrArg ((C.chartOrb q₁).section_ ≫ ·)
            ((Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (eqToHom_comp_yTrueUnrι U 𝔫 ho hq)))).trans
            (Category.assoc _ _ _).symm)).trans
        ((chartOfYOrbUnr_section_comp_act U 𝔫 (C.orbIdx q₁) (C.compQ q₁) (C.chartOrb q₁) g').symm.trans
          (heq1.trans (chartOfYOrbUnr_section U 𝔫 (C.orbIdx q₂) (C.compQ q₂) (C.chartOrb q₂))))
      exact C.hdisj_same_orb q₁ q₂ hq_ne ho h_el ((cancel_mono _).mp heq')
    · exact chartOfYOrbUnr_orbit_disjoint_of_ne_orb U 𝔫 ho (C.compQ q₁) (C.compQ q₂)
        (C.chartOrb q₁) (C.chartOrb q₂) g' heq

/-- Unique (`Nat.card = 1`) cusp-orbit fiber over every closed boundary point of
`quotient (levelCoverTrue U 𝔫).σY'`. -/
@[instance_reducible]
def uniqueOrbitFiber (C : TrueOrbitCuspChartInput U 𝔫 Q) (c₀ : CuspPUnramFin p 𝔫) :
    Unique { q : Quotient (cuspDiaSetoid p 𝔫) //
      Quotient.lift (fun c ↦ C.toMultiCuspTateModel.sec c (closedPoint (levelCoverTrue U 𝔫).E.O'))
        (fun _ _ h ↦ congrArg (fun f : Spec (.of (levelCoverTrue U 𝔫).E.O') ⟶ _ ↦
          f (closedPoint (levelCoverTrue U 𝔫).E.O')) (cuspDiaSetoid_sec_eq C.toMultiCuspTateModel h))
        q = C.toMultiCuspTateModel.sec c₀ (closedPoint (levelCoverTrue U 𝔫).E.O') } :=
  multiCusp_uniqueOrbitFiber C.toMultiCuspTateModel (fun _ _ hne ↦ C.hsep hne) c₀

end TrueOrbitCuspChartInput

end TrueMultiCusp

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
