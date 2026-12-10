module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalPuncturedBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.HFracTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.FactorPullback

/-!
# Punctured Cusp Subopen Lifting (`SubopenLift`)

Lifts `B.puncturedClosedMor` cleanly into `(levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c,
cuspCompQ OC c⟩).toScheme` (`ι_sub_of_ι_cl`) and verifies both `ι_sub ≫ ι = ι_cl` and
`Spec (.of O')` base compatibility (`ι_sub_hι_over_of_ι_cl`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section PuncturedSubopenLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Component `OrbitIndex` of cusp `c` on `levelCoverTrue U 𝔫`. -/
abbrev cuspCompOrbIdx {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) : OrbitIndex 𝔫 :=
  OC.orbIdx ⟦c⟧

/-- Component `OrbitQ` of cusp `c` after translating by `OC.cuspStepG c`. -/
abbrev cuspCompQ {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) : OrbitQ 𝔫 :=
  ((OC.cuspStepG c).1 (OC.orbIdx ⟦c⟧)).1.2 • OC.compQ ⟦c⟧

theorem puncturedClosedMor_landsIn_subOpen (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    let _ : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
    Set.range (B.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c ≫ 𝟙 _) ⊆
      Set.range (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι := by
  intro _
  let o := OC.orbIdx ⟦c⟧
  let q₀ := OC.compQ ⟦c⟧
  let q_c := cuspCompQ OC c
  let g : TrueCoverGroup U.G 𝔫 := OC.cuspStepG c
  let ι_cl := B.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c
  rintro y ⟨x, hx⟩
  rw [← hx]
  have hid : (ι_cl ≫ 𝟙 (levelCoverTrueAbelianOpen U 𝔫).toScheme) x = ι_cl x := rfl
  rw [hid]
  have hcomp_pt : (levelCoverTrueAbelianOpen U 𝔫).ι (ι_cl x) =
      (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c
        (Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _)))
          ((formalPuncturedCusp (OC.chart c).T _).ι x)) := by
    rw [← Scheme.Hom.comp_apply, B.puncturedClosedMor_comp]
    rfl
  have hsp_cl : (levelCoverTrueAbelianOpen U 𝔫).ι (ι_cl x) ⤳ (OC.chart c).c := by
    rw [hcomp_pt]
    have h0 : (Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp
        (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _)))
        ((formalPuncturedCusp (OC.chart c).T _).ι x)) ⤳
        closedPoint ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) :=
      IsLocalRing.specializes_closedPoint _
    have h1 := h0.map ((levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c).continuous
    rwa [fromSpecStalk_closedPoint_eq_of_mem_affine (OC.chart c).hW (OC.chart c).hc_mem] at h1
  let _ : IsOpenImmersion (yTrueUnrι U 𝔫 o q_c) := isOpenImmersion_yTrueUnrι U 𝔫 o q_c
  have hc_eq : (OC.chart c).c = yTrueUnrι U 𝔫 o q_c
      ((yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q₀)).asIso.hom (OC.chartOrb ⟦c⟧).c) := by
    change ((OC.toS7OrbitCuspChartData.chart c).c) = _
    change ((levelCoverTrue U 𝔫).σY' g).asIso.hom
      ((chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).c) = _
    rw [chartOfYOrbUnr_c, ← Scheme.Hom.comp_apply, yTrueUnrι_act]; rfl
  have hmem_range : (levelCoverTrueAbelianOpen U 𝔫).ι (ι_cl x) ∈
      (yTrueUnrι U 𝔫 o q_c).opensRange :=
    hsp_cl.mem_open (yTrueUnrι U 𝔫 o q_c).opensRange.isOpen ⟨_, hc_eq.symm⟩
  obtain ⟨z₀, hz₀⟩ := hmem_range
  have hglobal : levelCoverTrueToGlobal U 𝔫 ((levelCoverTrueAbelianOpen U 𝔫).ι (ι_cl x)) =
      yTrueιμ U.G 𝔫 o q_c (yOrbUnrToGlobal U 𝔫 o z₀) := by
    rw [← hz₀, ← Scheme.Hom.comp_apply, yTrueUnrι_toGlobal, Scheme.Hom.comp_apply]
  have hsub : levelCoverTrueOpenProj U 𝔫 (ι_cl x) ∈ yTrueSubOpenμ U.G 𝔫 ⟨o, q_c⟩ := by
    change (yTrueAbelianOpenμ U.G 𝔫).ι (levelCoverTrueOpenProj U 𝔫 (ι_cl x)) ∈
      yTrueCompOpenOfField U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q_c
    have hcomm : (yTrueAbelianOpenμ U.G 𝔫).ι (levelCoverTrueOpenProj U 𝔫 (ι_cl x)) =
        levelCoverTrueToGlobal U 𝔫 ((levelCoverTrueAbelianOpen U 𝔫).ι (ι_cl x)) :=
      congrArg (fun f : (levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫)).toScheme ⟶
          yTrueμ U.G 𝔫 ↦ f (ι_cl x))
        (Scheme.Hom.resLE_comp_ι (levelCoverOfFieldToGlobal U 𝔫 (orbitFieldFamμ U.G 𝔫)) le_rfl)
    rw [hcomm, hglobal]
    have hy_orb : yOrbUnrToGlobal U 𝔫 o z₀ ∈ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o) := by
      rw [← mem_yTrueAbelianOpenOfField_comp U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q_c, ← hglobal]
      exact (ι_cl x).2
    exact ⟨⟨yOrbUnrToGlobal U 𝔫 o z₀, hy_orb⟩, rfl⟩
  exact ⟨⟨ι_cl x, hsub⟩, rfl⟩

/-- Lifts `B.puncturedClosedMor` directly into `(levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).toScheme`
for `OptionCCuspTrivData.ι_sub`. -/
def ι_sub_of_ι_cl (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
      (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme :=
  letI : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  IsOpenImmersion.lift (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι
    (B.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c ≫ 𝟙 _)
    (puncturedClosedMor_landsIn_subOpen hg OC c hL_ne B hbdry_c)

theorem ι_sub_comp_eq_ι_cl (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    let _ : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
    ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ≫
        (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι =
      B.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c := by
  let _ : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  exact (IsOpenImmersion.lift_fac _ _ _).trans (Category.comp_id _)

theorem puncturedClosedMor_hι_over (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    let _ : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
    B.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
      (formalPuncturedCusp (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O')) := by
  intro _
  let D := OC.chart c
  rw [← Category.assoc, B.puncturedClosedMor_comp, Category.assoc, Category.assoc]
  congr 1
  rw [← D.hW.fromSpecStalk_eq_fromSpecStalk D.hc_mem, IsAffineOpen.fromSpecStalk]
  rw [Category.assoc, ← specMap_openBaseRingHom (levelCoverTrue U 𝔫).sY' D.hW,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro o
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  have hof : algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c)
      (AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c))
        ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c))
      ((levelCoverTrue U 𝔫).Y'.presheaf.germ D.W D.c D.hc_mem
        (openBaseRingHom (levelCoverTrue U 𝔫).sY' D.W o)) =
      AdicCompletion.of (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c))
        ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c)
        ((levelCoverTrue U 𝔫).Y'.presheaf.germ D.W D.c D.hc_mem
          (openBaseRingHom (levelCoverTrue U 𝔫).sY' D.W o)) := rfl
  rw [hof]
  change B.e_cl (AdicCompletion.of (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c))
    ((levelCoverTrue U 𝔫).Y'.presheaf.stalk D.c) _) = _
  rw [B.e_cl_of, D.hψ_germ, D.hφ_base]

theorem ι_sub_hι_over_of_ι_cl (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    (ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ≫
        (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι) ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O')) :=
  (congrArg (· ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY')
    (ι_sub_comp_eq_ι_cl hg OC c hL_ne B hbdry_c)).trans
    (puncturedClosedMor_hι_over hg OC c hL_ne B hbdry_c)

end PuncturedSubopenLift

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
