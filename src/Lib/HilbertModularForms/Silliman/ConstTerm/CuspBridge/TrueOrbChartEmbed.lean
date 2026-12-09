module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.MultiCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitCodim
import Mathlib.Tactic.HaveI

/-!
# Orbit Cusp-Chart Embedding & Cross-Component Separation on `levelCoverTrue`

1. `standardCuspChart_yOrbUnr`: transfers `standardCuspChart_Y_tame_unr` onto `yOrbUnr U 𝔫 o` via
   `FormalCuspChartData.ofFiniteCover`.
2. `chartOfYOrbUnr`: embeds any `FormalCuspChartData` on `yOrbUnr U 𝔫 o` into `levelCoverTrue U 𝔫`
   along the clopen immersion `yTrueUnrι U 𝔫 o q`, with UNCONDITIONAL cross-component (`o₁ ≠ o₂`
   or `(g.1 o₁).1.2 • q₁ ≠ q₂`) orbit disjointness.
3. `evalSectionAtComplexPt`: evaluates `a ∈ Γ(Y, W)` at a `ℂ`-point `x : Spec ℂ ⟶ Y` landing in `W`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-! ### 1. Standard-`∞` `FormalCuspChartData` Transfer onto `yOrbUnr U 𝔫 o` -/

section StandardCuspYOrbUnr

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Standard-`∞` `FormalCuspChartData` on `yOrbUnr U 𝔫 o` transferred from
`standardCuspChart_Y_tame_unr U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)` via
`FormalCuspChartData.ofFiniteCover`. -/
def standardCuspChart_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hConst : OrbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (hW_ne :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ
        (standardCuspChart_Y_tame_unr U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).W))
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι_T :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      (standardCuspChart_Y_tame_unr U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).T →+*
        FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ a : U.S.OUnr,
      ι_T (FormalRingQ0Lat.constHom U.S.OUnr a) = FormalRingQ0Lat.constHom U.S.OUnr a)
    (qExpK :
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
        isIntegral_yOrbUnr_of_constants U 𝔫 o hConst
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr) :=
        isDomain_formalRingQ0Lat
      (yOrbUnr U 𝔫 o).functionField →+*
        FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr))
    (hqExpK :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
        isIntegral_yOrbUnr_of_constants U 𝔫 o hConst
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr) :=
        isDomain_formalRingQ0Lat
      let D_Z := standardCuspChart_Y_tame_unr U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      ∀ b : Γ(Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2), D_Z.W),
        qExpK ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W)
            ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b)) =
          algebraMap _ _ (ι_T (D_Z.φ b))) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
    isIntegral_yOrbUnr_of_constants U 𝔫 o hConst
  letI : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  letI : IsLocallyNoetherian (Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) :=
    have : IsProper (sY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) :=
      isProper_sY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
    LocallyOfFiniteType.isLocallyNoetherian
      (sY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
  haveI : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  (standardCuspChart_Y_tame_unr U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ofFiniteCover
    (ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr U hg _)
    (isNormalScheme_yOrbUnr U 𝔫 o)
    (isGRing_stalk_yOrbUnr U 𝔫 o)
    (yOrbUnrToTame U 𝔫 o j)
    (yOrbUnrToTame_base U 𝔫 o j)
    hW_ne ι_T hι_inj hι_int hι_const qExpK hqExpK

end StandardCuspYOrbUnr

/-! ### 2. Embedding Per-Orbit Charts Into `levelCoverTrue U 𝔫` & Unconditional Cross-Component Separation -/

section OrbitChartEmbedding

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Evaluates a section `a ∈ Γ(Y, W)` at a `ℂ`-point `x : Spec ℂ ⟶ Y` landing in `W`. -/
def evalSectionAtComplexPt {Y : Scheme.{0}} (x : Spec (.of ℂ) ⟶ Y) (W : Y.Opens)
    (hx : x (closedPoint ℂ) ∈ W) (a : Γ(Y, W)) : ℂ :=
  have htop : x ⁻¹ᵁ W = ⊤ :=
    eq_top_iff.mpr fun p _ ↦ by
      have hp : p = closedPoint ℂ := Subsingleton.elim p (closedPoint ℂ)
      exact hp ▸ hx
  (Scheme.ΓSpecIso (.of ℂ)).hom
    (((Spec (.of ℂ)).presheaf.map (eqToHom htop.symm).op) (x.app W a))

/-- Embeds a `FormalCuspChartData` on `yOrbUnr U 𝔫 o` into `levelCoverTrue U 𝔫` along the clopen
component immersion `yTrueUnrι U 𝔫 o q`. -/
def chartOfYOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (D_orb :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)) :
    FormalCuspChartData (F := F) (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).sY' :=
  haveI : IsOpenImmersion (yTrueUnrι U 𝔫 o q) := isOpenImmersion_yTrueUnrι U 𝔫 o q
  chartOfOpenImmersion D_orb (yTrueUnrι U 𝔫 o q) (yTrueUnrι_base U 𝔫 o q)

theorem chartOfYOrbUnr_section (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (D_orb :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)) :
    (chartOfYOrbUnr U 𝔫 o q D_orb).section_ = D_orb.section_ ≫ yTrueUnrι U 𝔫 o q := by
  have : IsOpenImmersion (yTrueUnrι U 𝔫 o q) := isOpenImmersion_yTrueUnrι U 𝔫 o q
  exact chartOfOpenImmersion_section D_orb (yTrueUnrι U 𝔫 o q) (yTrueUnrι_base U 𝔫 o q)

theorem chartOfYOrbUnr_c (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (D_orb :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)) :
    (chartOfYOrbUnr U 𝔫 o q D_orb).c = yTrueUnrι U 𝔫 o q D_orb.c := rfl

theorem chartOfYOrbUnr_section_comp_act (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (D_orb :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (g : TrueCoverGroup U.G 𝔫) :
    (chartOfYOrbUnr U 𝔫 o q D_orb).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom =
      (D_orb.section_ ≫ (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q)).asIso.hom) ≫
        yTrueUnrι U 𝔫 o ((g.1 o).1.2 • q) :=
  (congrArg (· ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
    (chartOfYOrbUnr_section U 𝔫 o q D_orb)).trans
  ((Category.assoc _ _ _).trans
  ((congrArg (D_orb.section_ ≫ ·) (yTrueUnrι_act U 𝔫 g o q)).trans
    (Category.assoc _ _ _).symm))

/-- If the `g`-translate of `(chartOfYOrbUnr o₁ q₁ D₁).section_` lands at
`(chartOfYOrbUnr o₂ q₂ D₂).c` on `levelCoverTrue U 𝔫`, then AUTOMATICALLY `o₁ = o₂` and
`(g.1 o₁).1.2 • q₁ = q₂`. -/
theorem chartOfYOrbUnr_eq_pair_of_closedPoint_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫}
    (D₁ :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o₁))
    (D₂ :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o₂))
    (g : TrueCoverGroup U.G 𝔫)
    (hpt : ((chartOfYOrbUnr U 𝔫 o₁ q₁ D₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
        (closedPoint (levelCoverTrue U 𝔫).E.O') = (chartOfYOrbUnr U 𝔫 o₂ q₂ D₂).c) :
    o₁ = o₂ ∧ (g.1 o₁).1.2 • q₁ = q₂ := by
  have hpt0 : ((D₁.section_ ≫ (yOrbUnrAct U 𝔫 o₁ (yTrueActElem U.G 𝔫 g o₁ q₁)).asIso.hom) ≫
      yTrueUnrι U 𝔫 o₁ ((g.1 o₁).1.2 • q₁)) (closedPoint U.S.OUnr) =
      yTrueUnrι U 𝔫 o₂ q₂ D₂.c :=
    (congrArg (fun f : Spec (.of U.S.OUnr) ⟶ _ ↦ f (closedPoint U.S.OUnr))
      (chartOfYOrbUnr_section_comp_act U 𝔫 o₁ q₁ D₁ g).symm).trans hpt
  exact yTrueUnrι_injective_pair U 𝔫 ((Scheme.Hom.comp_apply _ _ _).symm.trans hpt0)

theorem eqToHom_comp_yTrueUnrι (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫} (ho : o₁ = o₂) (hq : q₁ = q₂) :
    eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫ yTrueUnrι U 𝔫 o₂ q₂ = yTrueUnrι U 𝔫 o₁ q₁ := by
  subst ho hq; exact Category.id_comp _

/-- **Unconditional Cross-Orbit Disjointness:** sections coming from different `OrbitIndex 𝔫`
components `o₁ ≠ o₂` are ALWAYS `TrueCoverGroup`-orbit disjoint on `levelCoverTrue U 𝔫`. -/
theorem chartOfYOrbUnr_orbit_disjoint_of_ne_orb (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {o₁ o₂ : OrbitIndex 𝔫} (hne : o₁ ≠ o₂) (q₁ q₂ : OrbitQ 𝔫)
    (D₁ :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o₁))
    (D₂ :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o₂))
    (g : TrueCoverGroup U.G 𝔫) :
    (chartOfYOrbUnr U 𝔫 o₁ q₁ D₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom ≠
      (chartOfYOrbUnr U 𝔫 o₂ q₂ D₂).section_ := by
  intro heq
  have hpt : ((chartOfYOrbUnr U 𝔫 o₁ q₁ D₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
      (closedPoint (levelCoverTrue U 𝔫).E.O') = (chartOfYOrbUnr U 𝔫 o₂ q₂ D₂).c := by
    rw [heq]; exact (chartOfYOrbUnr U 𝔫 o₂ q₂ D₂).section_closedPoint
  exact hne (chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫 D₁ D₂ g hpt).1

/-- **Unconditional Cross-Component Disjointness:** if `(g.1 o₁).1.2 • q₁ ≠ q₂`, then the
`g`-translate of `(chartOfYOrbUnr o₁ q₁ D₁).section_` cannot equal
`(chartOfYOrbUnr o₁ q₂ D₂).section_`. -/
theorem chartOfYOrbUnr_orbit_disjoint_of_ne_q (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {q₁ q₂ : OrbitQ 𝔫}
    (D₁ D₂ :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (g : TrueCoverGroup U.G 𝔫) (hne : (g.1 o).1.2 • q₁ ≠ q₂) :
    (chartOfYOrbUnr U 𝔫 o q₁ D₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom ≠
      (chartOfYOrbUnr U 𝔫 o q₂ D₂).section_ := by
  intro heq
  have hpt : ((chartOfYOrbUnr U 𝔫 o q₁ D₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
      (closedPoint (levelCoverTrue U 𝔫).E.O') = (chartOfYOrbUnr U 𝔫 o q₂ D₂).c := by
    rw [heq]; exact (chartOfYOrbUnr U 𝔫 o q₂ D₂).section_closedPoint
  exact hne (chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫 D₁ D₂ g hpt).2

end OrbitChartEmbedding

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
