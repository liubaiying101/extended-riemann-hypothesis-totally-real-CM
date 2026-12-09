module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameSecCusp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.YOrbBaseFactor
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChartLemmas
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.SecCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0C0FFCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibreUnr
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.ByContra

/-!
# Unconditional `hsec_cusp` and `haug_locus` for `chartOrbOfChoice` / `chartOrb` (`SecCuspAugLocus`)

Proves unconditionally (for every `p`-unramified cusp orbit `q` and every `ch : GeneralCuspLiftChoice U 𝔫 q`):
1. `chartOrbOfChoice_sec_cusp` / `chartOrb_hsec_cusp`: the chart section sends the generic point of
   `Spec U.S.OUnr` into `rmAugCuspLocus` on an orbit factor `j`.
2. `chartOrbOfChoice_aug_locus` / `chartOrb_haug_locus`: any prime `Q_id : Ideal D.T` lying over
   `ker (sectionCompletedEvalHom D sec hpt)` for a cusp-locus section `sec` contains `augIdeal`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section SecCuspAugLocus

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Section compatibility `canonYTameUnrChart.section_ ≫ tameUnrToC0NormUnr = c0CanonChart.section_`. -/
theorem canonYTameUnrChart_section_comp_c0 (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    (canonYTameUnrChart U hg c).section_ ≫ tameUnrToC0NormUnr U c =
      (c0CanonChart U hg c).section_ := by
  have := isIntegral_Y_tame_unr U c
  have := isLocallyNoetherian_Y_tame_unr U c
  have : IsDominant (tameUnrToC0NormUnr U c) := ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
  have hc : tameUnrToC0NormUnr U c (canonYTameUnrChart U hg c).c ∈ (c0CanonChart U hg c).W := by
    rw [← c0ChartOf_c U c (canonYTameUnrChart U hg c) (ringKrullDim_stalk_le_canonYTameUnrChart U hg c)]
    exact (c0CanonChart U hg c).hc_mem
  have hFF : ∀ w : (C0NormUnr U c).functionField,
      chartFuncFieldQExp (canonYTameUnrChart U hg c)
          ((dominantFunctionFieldMap (tameUnrToC0NormUnr U c)).hom w) =
        chartFracMap (RingHom.id (canonYTameUnrChart U hg c).T) Function.injective_id
          (chartFuncFieldQExp (c0CanonChart U hg c) w) := by
    intro w
    have h1 := (chartFuncFieldQExp_c0ChartOf U c (canonYTameUnrChart U hg c)
      (ringKrullDim_stalk_le_canonYTameUnrChart U hg c) w).symm
    have hid : chartFracMap (RingHom.id (canonYTameUnrChart U hg c).T) Function.injective_id =
        RingHom.id _ :=
      IsFractionRing.ringHom_ext fun _ ↦ chartFracMap_algebraMap _ _ _
    exact h1.trans (congrArg (fun f : FractionRing _ →+* FractionRing _ ↦ f _) hid).symm
  exact section_comp_eq_of_chartFuncFieldQExp (canonYTameUnrChart U hg c) (c0CanonChart U hg c)
    (tameUnrToC0NormUnr U c) hc (RingHom.id _) Function.injective_id (fun _ ↦ rfl) hFF

/-- The generic point of `(c0CanonChart U hg c).section_` lands in `rmAugCuspLocus (U.G.C0_aug c)`. -/
theorem c0CanonChart_sec_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    selfNormTo (U.G.C0_aug c).scheme.left
        (normUnrToNorm U (U.G.C0_aug c).scheme.hom
          ((c0CanonChart U hg c).section_ (genericPoint (Spec (.of U.S.OUnr))))) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  rw [← canonYTameUnrChart_section_comp_c0 U hg c, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (f := tameUnrToC0NormUnr U c),
    ← (isPullback_tameUnrToC0NormUnr U c).w, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (f := tameToC0Norm U.G c),
    tameToC0Norm_selfNormTo U.G c]
  exact canonYTameUnrChart_sec_mem_cuspLocus U hg c

/-- Section compatibility `(z0JoinChart U hg 𝔫 ch).section_ ≫ z0NormUnrToC0NormUnr = (c0CanonChart U hg ch.c_q).section_`. -/
theorem z0JoinChart_section_comp_c0 (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (z0JoinChart U hg 𝔫 ch).section_ ≫ z0NormUnrToC0NormUnr U 𝔫 ch =
      (c0CanonChart U hg ch.c_q).section_ := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isDominant_z0NormUnrToC0NormUnr U 𝔫 ch
  let ref := z0ChartRefine U 𝔫 ch
  let D_Z := c0CanonChart U hg ch.c_q
  let D_Y := z0JoinChart U hg 𝔫 ch
  let toZ := z0NormUnrToC0NormUnr U 𝔫 ch
  have hspec := z0JoinChart_spec U hg 𝔫 ch
  have hc : toZ D_Y.c ∈ D_Z.W := by
    rw [hspec.1]; exact D_Z.hc_mem
  have hL_le : D_Z.L ≤ fullLat ref.M_hi := fun ν hν ↦ ref.hM₀ hν
  let ι_T : D_Z.T →+* FullLatT ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch) U.S.OUnr :=
    formalRingQ0LatOfLeUnitLe hL_le ref.hM₀ inf_le_left (hL₀ := D_Z.hL) (hL₁ := le_rfl)
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul ref.M_hi (z0ChartU ch)) U.S.OUnr
  have hι_inj : Function.Injective ι_T :=
    OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le ref.hM₀ inf_le_left U.S.OUnr
  have hcomp_fqs : (fullLatToFQS ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)
      (O := U.S.OUnr)).comp ι_T = chartToFQS D_Z ref.M_hi ref.hM₀ :=
    RingHom.ext fun _ ↦ rfl
  have hFF : ∀ w : (C0NormUnr U ch.c_q).functionField,
      chartFuncFieldQExp D_Y ((dominantFunctionFieldMap toZ).hom w) =
        chartFracMap ι_T hι_inj (chartFuncFieldQExp D_Z w) := by
    intro w
    apply (chartFracMap (fullLatToFQS ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)
      (O := U.S.OUnr)) (fullLatToFQS_injective ref.M_hi (z0ChartU ch)
      (z0ChartU_le_totPos ch))).injective
    refine (hspec.2.1 _).trans ((z0UnrQExpO_comp_c0 U hg 𝔫 ch ref.M_hi ref.hM₀ ref.hMa w).trans ?_)
    have hcf : chartFracMap ((fullLatToFQS ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)
          (O := U.S.OUnr)).comp ι_T)
        ((fullLatToFQS_injective ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)).comp hι_inj) =
        chartFracMap (chartToFQS D_Z ref.M_hi ref.hM₀)
          (chartToFQS_injective D_Z ref.M_hi ref.hM₀) :=
      IsFractionRing.ringHom_ext (A := D_Z.T) fun t ↦ by
        rw [chartFracMap_algebraMap, chartFracMap_algebraMap, hcomp_fqs]
    exact (RingHom.congr_fun hcf _).symm.trans
      (chartFracMap_comp' ι_T hι_inj (fullLatToFQS ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)
        (O := U.S.OUnr)) (fullLatToFQS_injective ref.M_hi (z0ChartU ch) (z0ChartU_le_totPos ch))
        (chartFuncFieldQExp D_Z w)).symm
  exact section_comp_eq_of_chartFuncFieldQExp D_Y D_Z toZ hc ι_T hι_inj
    (fun t ↦ MultiCusp.constCoeffHom_formalRingQ0LatOfLeUnitLe hL_le ref.hM₀ inf_le_left U.S.OUnr t)
    hFF

/-- Reverse of `c0Cusp_of_baseCusp`: if `y : Z0JNormUnr U 𝔫 ch` maps into `rmAugCuspLocus` on the
`C0_aug ch.c_q` side, then it maps into `rmAugCuspLocus` on every base projection `j₀`. -/
theorem baseCusp_of_c0Cusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (j₀ : OrbitG0 U.G 𝔫 ch.c₀ × OrbitQ 𝔫)
    (y : Z0JNormUnr U 𝔫 ch)
    (hy : selfNormTo (U.G.C0_aug ch.c_q).scheme.left
        (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom (z0NormUnrToC0NormUnr U 𝔫 ch y)) ∈
      rmAugCuspLocus (U.G.C0_aug ch.c_q)) :
    ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j₀).left
        (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
          (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2)) := by
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  let z : Z0 := selfNormTo Z0
    (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom y)
  have hz_C0 : (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z =
      selfNormTo (U.G.C0_aug ch.c_q).scheme.left
        (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom (z0NormUnrToC0NormUnr U 𝔫 ch y)) := by
    dsimp only [z]
    rw [← Scheme.Hom.comp_apply,
      ← selfNormMap_selfNormTo (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left,
      ← z0NormToC0Norm, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := normUnrToNorm U _),
      (isPullback_z0NormUnrToC0NormUnr U 𝔫 ch).w,
      Scheme.Hom.comp_apply]
  have hz_base_eq : (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z =
      selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
        (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y)) := by
    dsimp only [z]
    rw [← Scheme.Hom.comp_apply,
      ← selfNormMap_selfNormTo (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left,
      ← z0NormToBaseNorm, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := normUnrToNorm U _),
      (isPullback_z0NormUnrToBaseNormUnr U 𝔫 ch).w,
      Scheme.Hom.comp_apply]
  have heq :
      ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j₀).left
          (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
            (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y))) =
        ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inl j₀)).left z := by
    rw [← hz_base_eq, ← Scheme.Hom.comp_apply, ← Over.comp_left,
      joinToBase_proj U.G 𝔫 ch.c₀ ch.c_q ch.g_q j₀]
    rfl
  rw [heq]
  by_contra hnot
  have hz_inr : ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inr ())).left z ∈
      rmAugCuspLocus (U.G.C0_aug ch.c_q) := by
    change (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z ∈ _
    rw [hz_C0]; exact hy
  exact forall_not_mem_cuspLocus_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2 z
    (.inl j₀) hnot (.inr ()) hz_inr

/-- **Unconditional `hsec_cusp` for any `ch : GeneralCuspLiftChoice U 𝔫 q`:** the chart section
maps `genericPoint (Spec (.of U.S.OUnr))` into `rmAugCuspLocus` on an orbit factor. -/
theorem chartOrbOfChoice_sec_cusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) × OrbitQ 𝔫,
      ((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ yOrbUnrToGlobal U 𝔫 (orbIdx ch.pkg q) ≫
          yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) j.2)) := by
  let j₀ : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) × OrbitQ 𝔫 := (1, QuotientGroup.mk 1)
  refine ⟨j₀, ?_⟩
  have hsec_eq :
      ((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ yOrbUnrToBaseNorm U 𝔫 (orbIdx ch.pkg q))
        (genericPoint (Spec (.of U.S.OUnr))) =
      z0NormUnrToBaseNormUnr U 𝔫 ch.normalize
        ((z0JoinChart U hg 𝔫 ch.normalize).section_ (genericPoint (Spec (.of U.S.OUnr)))) := by
    have h1 : (chartOrbOfChoice U hg 𝔫 ch).section_ ≫ yOrbUnrToBaseNorm U 𝔫 (orbIdx ch.pkg q) =
        (z0BaseChart U hg 𝔫 ch.normalize).section_ :=
      (chartOrbOfChoice_spec U hg 𝔫 ch).hsec
    have h2 : (z0JoinChart U hg 𝔫 ch.normalize).section_ ≫ z0NormUnrToBaseNormUnr U 𝔫 ch.normalize =
        (z0BaseChart U hg 𝔫 ch.normalize).section_ :=
      (z0BaseChart_spec U hg 𝔫 ch.normalize).hsec
    have h3 : (chartOrbOfChoice U hg 𝔫 ch).section_ ≫ yOrbUnrToBaseNorm U 𝔫 (orbIdx ch.pkg q) =
        (z0JoinChart U hg 𝔫 ch.normalize).section_ ≫ z0NormUnrToBaseNormUnr U 𝔫 ch.normalize :=
      h1.trans h2.symm
    exact congrArg (fun f : Spec (.of U.S.OUnr) ⟶ _ ↦ f (genericPoint (Spec (.of U.S.OUnr)))) h3
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    yOrbFactor_eq_baseProj U 𝔫 (orbIdx ch.pkg q) j₀,
    ← Scheme.Hom.comp_apply (f := (chartOrbOfChoice U hg 𝔫 ch).section_), hsec_eq]
  refine baseCusp_of_c0Cusp U 𝔫 ch.normalize j₀
    ((z0JoinChart U hg 𝔫 ch.normalize).section_ (genericPoint (Spec (.of U.S.OUnr)))) ?_
  rw [← Scheme.Hom.comp_apply (f := (z0JoinChart U hg 𝔫 ch.normalize).section_),
    z0JoinChart_section_comp_c0 U hg 𝔫 ch.normalize]
  exact c0CanonChart_sec_mem_cuspLocus U hg ch.normalize.c_q

/-- **Unconditional `haug_locus` for any `ch : GeneralCuspLiftChoice U 𝔫 q`.** -/
theorem chartOrbOfChoice_aug_locus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q)
    (sec : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx ch.pkg q))
    (hpt : sec (closedPoint U.S.OUnr) = (chartOrbOfChoice U hg 𝔫 ch).c)
    (hcusp : ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) × OrbitQ 𝔫,
      (sec ≫ yOrbUnrToGlobal U 𝔫 (orbIdx ch.pkg q) ≫
          yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) j.2)))
    (Q_id : Ideal (chartOrbOfChoice U hg 𝔫 ch).T) (hQp : Q_id.IsPrime)
    (hQ : Q_id.comap (formalRingQ0LatAdicLiftHom (chartOrbOfChoice U hg 𝔫 ch).ψ) =
      RingHom.ker (sectionCompletedEvalHom (chartOrbOfChoice U hg 𝔫 ch) sec hpt)) :
    FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id := by
  have _ : Q_id.IsPrime := hQp
  have hpt_gen : chartPrimePoint (chartOrbOfChoice U hg 𝔫 ch) Q_id =
      sec (genericPoint (Spec (.of U.S.OUnr))) :=
    chartPrimePoint_of_section (chartOrbOfChoice U hg 𝔫 ch) sec hpt Q_id hQ
  have hbase : baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))
      (yOrbUnrToBaseNorm U 𝔫 (orbIdx ch.pkg q)
        (chartPrimePoint (chartOrbOfChoice U hg 𝔫 ch) Q_id)) := by
    rw [hpt_gen]
    exact baseProj_mem_cuspLocus_of_yOrb U 𝔫 (orbIdx ch.pkg q)
      (sec (genericPoint (Spec (.of U.S.OUnr)))) hcusp
  exact (chartOrbOfChoice_spec U hg 𝔫 ch).haug_prime Q_id hbase

/-- **Unconditional `hsec_cusp`** for the default family `chartOrb`. -/
theorem chartOrb_hsec_cusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) × OrbitQ 𝔫,
      ((chartOrb U hg 𝔫 hpr q).section_ ≫
          yOrbUnrToGlobal U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ≫
          yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
        rmAugCuspLocus
          (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) j.2)) :=
  chartOrbOfChoice_sec_cusp U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q)

/-- **Unconditional `haug_locus`** for the default family `chartOrb`. -/
theorem chartOrb_haug_locus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) (q : Quotient (cuspDiaSetoid p 𝔫))
    (sec : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))
    (hpt : sec (closedPoint U.S.OUnr) = (chartOrb U hg 𝔫 hpr q).c)
    (hcusp : ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) × OrbitQ 𝔫,
      (sec ≫ yOrbUnrToGlobal U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ≫
          yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
        rmAugCuspLocus
          (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) j.2)))
    (Q_id : Ideal (chartOrb U hg 𝔫 hpr q).T) (hQp : Q_id.IsPrime)
    (hQ : Q_id.comap (formalRingQ0LatAdicLiftHom (chartOrb U hg 𝔫 hpr q).ψ) =
      RingHom.ker (sectionCompletedEvalHom (chartOrb U hg 𝔫 hpr q) sec hpt)) :
    FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id :=
  chartOrbOfChoice_aug_locus U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q) sec hpt hcusp Q_id hQp hQ

end SecCuspAugLocus

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
