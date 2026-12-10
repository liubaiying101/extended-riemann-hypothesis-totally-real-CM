module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitCuspSectionEval
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CuspSepPartialEis
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OUnrComplexEmb
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitCuspSepHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreRatioEval
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Analytic Separation of `chartOrbOfChoice` Sections at Distinct Adelic Cusps (`OrbitCuspSectionSep`)

Proves `section_comp_act_ne_of_adelicCusp_ne`: if `γ * ch₁.g_q` and `ch₂.g_q` represent distinct
adelic cusps in `AdelicCusp F 𝔫`, then `D₁.section_ ≫ yOrbUnrAct (mk γ) ≫ eqToHom ≠ D₂.section_`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  MvPolynomial NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section SectionEvalAndSep

private lemma evalSection_act_tendsto (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (o : OrbitIndex 𝔫) (ho : orbIdx ch.pkg q = o)
    {φO : U.S.OUnr →+* ℂ} (hφO_inj : Function.Injective φO) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    {s : OrbitBaseSegreCoord U.G 𝔫 (orbitBaseClass 𝔫 o)}
    (hs : segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ≠ 0)
    [Nonempty (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)]
    {Ls : ℂ}
    (hLs_t : Tendsto (slash (segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℤ)
      ((γ : GL (Fin 2) F) * ch.g_q) (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s).1) atImInfty (𝓝 Ls))
    (a : Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s))
    (N : ℕ) (H_a : HolomorphicHalfSpaceRing F)
    (ha_eq : yOrbSegreToFracℂ U.G 𝔫 (orbitBaseClass 𝔫 o) s a =
      algebraMap (HolomorphicHalfSpaceRing F) _ H_a /
        algebraMap _ _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ^ N))
    (hH_inv : ∀ δ ∈ orbitΓSub U.G 𝔫 (orbitBaseClass 𝔫 o),
      slash ((N * segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℕ) : ℤ) δ H_a.1 = H_a.1)
    (hc : ((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom) (closedPoint U.S.OUnr) ∈
      yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) :
    Tendsto (fun k ↦ slash ((N * segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℕ) : ℤ)
        ((γ : GL (Fin 2) F) * ch.g_q) H_a.1 (vertRay k))
      atTop (𝓝 (φO ((((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
          (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom).appLE
            (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) ⊤
            (spec_preimage_eq_top_of_closedPoint_mem _ hc) ≫
        (Scheme.ΓSpecIso (.of U.S.OUnr)).hom).hom
          ((yOrbUnrToGlobal U 𝔫 o).app (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) a)) * Ls ^ N)) := by
  have : (atImInfty (F := F)).NeBot := neBot_atImInfty
  obtain ⟨Ls', LH, hLs', hLH, hmul⟩ := evalSection_act_mul_segre_lim_eq U hg 𝔫 ch o ho
    hφO_inj hφO γ hs a N H_a ha_eq hH_inv hc
  rw [tendsto_nhds_unique hLs_t hLs', hmul]
  exact hLH.comp tendsto_vertRay_atImInfty



private lemma limit_eq_of_span_act (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (o : OrbitIndex 𝔫) (ho : orbIdx ch.pkg q = o)
    {φO : U.S.OUnr →+* ℂ} (hφO_inj : Function.Injective φO) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    {s : OrbitBaseSegreCoord U.G 𝔫 (orbitBaseClass 𝔫 o)}
    (hs : segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ≠ 0)
    [Nonempty (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)]
    {Ls : ℂ} (hLs : Ls ≠ 0)
    (hLs_t : Tendsto (slash (segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℤ)
      ((γ : GL (Fin 2) F) * ch.g_q) (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s).1) atImInfty (𝓝 Ls))
    (hc : ((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom) (closedPoint U.S.OUnr) ∈
      yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)
    {D n : ℕ} {φR : HolomorphicHalfSpaceRing F} {Lφ : ℂ}
    (hφ_lim : Tendsto (fun k ↦ slash ((D * segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℕ) : ℤ)
      ((γ : GL (Fin 2) F) * ch.g_q) φR.1 (vertRay k)) atTop (𝓝 Lφ))
    (c : Fin n → ℂ)
    (a : Fin n → Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s))
    (hspan : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) φR /
        algebraMap _ _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ^ D) =
      ∑ i : Fin n, algebraMap ℂ _ (c i) *
        yOrbSegreToFracℂ U.G 𝔫 (orbitBaseClass 𝔫 o) s (a i)) :
    Lφ / Ls ^ D = ∑ i : Fin n, c i *
      φO ((((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
          (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom).appLE
            (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) ⊤
            (spec_preimage_eq_top_of_closedPoint_mem _ hc) ≫
        (Scheme.ΓSpecIso (.of U.S.OUnr)).hom).hom
          ((yOrbUnrToGlobal U 𝔫 o).app (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) (a i))) := by
  have hrep (i : Fin n) := yOrbSegre_section_eq_hol_div_segre_pow hg U.G 𝔫 (orbitBaseClass 𝔫 o) hs (a i)
  choose N H hH_eq hH_inv using hrep
  have hspan' : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) φR /
        algebraMap _ _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ^ D) =
      ∑ i : Fin n, algebraMap ℂ _ (c i) *
        (algebraMap _ _ (H i) / algebraMap _ _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ^ N i)) :=
    hspan.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hH_eq i])
  exact limit_eq_of_span_div_pow ((γ : GL (Fin 2) F) * ch.g_q) hs c N H _ hLs _
    hφ_lim (hLs_t.comp tendsto_vertRay_atImInfty)
    (fun i ↦ evalSection_act_tendsto U hg 𝔫 ch o ho hφO_inj hφO γ hs hLs_t
      (a i) (N i) (H i) (hH_eq i) (hH_inv i) hc) (fun _ ↦ rfl) hspan'


private lemma sum_eval_congr {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y Z : Scheme.{0}} (π : Y ⟶ Z) {W : Z.Opens}
    {f g : Spec (.of O) ⟶ Y} (h : f = g)
    (hf : f (closedPoint O) ∈ π ⁻¹ᵁ W) (hg : g (closedPoint O) ∈ π ⁻¹ᵁ W)
    (φO : O →+* ℂ) {n : ℕ} (c : Fin n → ℂ) (a : Fin n → Γ(Z, W)) :
    ∑ i : Fin n, c i * φO ((f.appLE (π ⁻¹ᵁ W) ⊤ (spec_preimage_eq_top_of_closedPoint_mem f hf) ≫
      (Scheme.ΓSpecIso (.of O)).hom).hom (π.app W (a i))) =
    ∑ i : Fin n, c i * φO ((g.appLE (π ⁻¹ᵁ W) ⊤ (spec_preimage_eq_top_of_closedPoint_mem g hg) ≫
      (Scheme.ΓSpecIso (.of O)).hom).hom (π.app W (a i))) := by
  cases h; rfl

private lemma segre_lim_ne_zero_of_mem (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (o : OrbitIndex 𝔫) (ho : orbIdx ch.pkg q = o)
    {φO : U.S.OUnr →+* ℂ} (hφO_inj : Function.Injective φO) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    {s : OrbitBaseSegreCoord U.G 𝔫 (orbitBaseClass 𝔫 o)}
    (hs : segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ≠ 0)
    [Nonempty (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)]
    (hc : ((chartOrbOfChoice U hg 𝔫 ch).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom) (closedPoint U.S.OUnr) ∈
      yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) :
    ∃ L_s : ℂ, L_s ≠ 0 ∧
      Tendsto (slash (segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℤ) ((γ : GL (Fin 2) F) * ch.g_q)
        (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s).1) atImInfty (𝓝 L_s) := by
  let sE := segreE0Coord U.G 𝔫 (orbitBaseClass 𝔫 o)
  let aE : Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s) :=
    (yOrbToBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)).app
      (orbitBaseBasicOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)
      (segreRatioSection U.G 𝔫 (orbitBaseClass 𝔫 o) s sE)
  obtain ⟨_, hsE_eq⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ U.G 𝔫 (orbitBaseClass 𝔫 o) s sE hs
  have haE_eq : yOrbSegreToFracℂ U.G 𝔫 (orbitBaseClass 𝔫 o) s aE =
      algebraMap (HolomorphicHalfSpaceRing F) _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) sE) /
        algebraMap _ _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ^ 1) := by
    rw [pow_one]; exact (yOrbSegreToFracℂ_app_base U.G 𝔫 (orbitBaseClass 𝔫 o) s _).trans hsE_eq
  obtain ⟨L_s, L_E, hLs_t, hLE_t, hmul⟩ := evalSection_act_mul_segre_lim_eq U hg 𝔫 ch o ho
    hφO_inj hφO γ hs aE 1 (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) sE) haE_eq
    (fun δ hδ ↦ by rw [one_mul]; exact (mem_classicalSubgroupForms_iff.mp
      (segreThetaForm_mem hg U.G 𝔫 (orbitBaseClass 𝔫 o) sE)).1 δ hδ.1) hc
  have hLE_ne : L_E ≠ 0 := by
    have : (atImInfty (F := F)).NeBot := neBot_atImInfty
    obtain ⟨K, L, hL_E0, -, hL_rays⟩ := segreThetaForm_finite_cusp_rays hg U.G 𝔫 (orbitBaseClass 𝔫 o)
    obtain ⟨ν, c, hc_ne, hL_t⟩ := hL_rays ((γ : GL (Fin 2) F) * ch.g_q)
      (mul_mem γ.2.1 ch.normalize.hg_q_gl2)
    rw [one_mul] at hLE_t
    rw [tendsto_nhds_unique hLE_t (hL_t sE)]
    exact mul_ne_zero hc_ne (hL_E0 ν)
  exact ⟨L_s, fun h0 ↦ hLE_ne (by rw [← hmul, h0, pow_one, mul_zero]), hLs_t⟩

private lemma ratio_eq_of_sec_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    {q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)}
    (ch₁ : GeneralCuspLiftChoice U 𝔫 q₁) (ch₂ : GeneralCuspLiftChoice U 𝔫 q₂)
    (o : OrbitIndex 𝔫) (ho₁ : orbIdx ch₁.pkg q₁ = o) (ho₂ : orbIdx ch₂.pkg q₂ = o)
    {φO : U.S.OUnr →+* ℂ} (hφO_inj : Function.Injective φO) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (γ₁ γ₂ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    {s : OrbitBaseSegreCoord U.G 𝔫 (orbitBaseClass 𝔫 o)}
    (hs : segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ≠ 0)
    [Nonempty (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)]
    (hsec_eq : (chartOrbOfChoice U hg 𝔫 ch₁).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho₁) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ₁)).asIso.hom =
      (chartOrbOfChoice U hg 𝔫 ch₂).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho₂) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ₂)).asIso.hom)
    (hc₁ : ((chartOrbOfChoice U hg 𝔫 ch₁).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho₁) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ₁)).asIso.hom) (closedPoint U.S.OUnr) ∈
      yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)
    (hc₂ : ((chartOrbOfChoice U hg 𝔫 ch₂).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho₂) ≫
        (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ₂)).asIso.hom) (closedPoint U.S.OUnr) ∈
      yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)
    {Ls₁ Ls₂ : ℂ} (hLs₁ : Ls₁ ≠ 0) (hLs₂ : Ls₂ ≠ 0)
    (hLs₁_t : Tendsto (slash (segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℤ)
      ((γ₁ : GL (Fin 2) F) * ch₁.g_q) (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s).1) atImInfty (𝓝 Ls₁))
    (hLs₂_t : Tendsto (slash (segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℤ)
      ((γ₂ : GL (Fin 2) F) * ch₂.g_q) (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s).1) atImInfty (𝓝 Ls₂))
    {D n : ℕ} {φR : HolomorphicHalfSpaceRing F} {L₁ L₂ : ℂ}
    (hL₁ : Tendsto (fun k ↦ slash ((D * segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℕ) : ℤ)
      ((γ₁ : GL (Fin 2) F) * ch₁.g_q) φR.1 (vertRay k)) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun k ↦ slash ((D * segreWeight U.G 𝔫 (orbitBaseClass 𝔫 o) : ℕ) : ℤ)
      ((γ₂ : GL (Fin 2) F) * ch₂.g_q) φR.1 (vertRay k)) atTop (𝓝 L₂))
    (c : Fin n → ℂ)
    (a : Fin n → Γ(yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o), yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s))
    (hspan : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) φR /
        algebraMap _ _ (segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ^ D) =
      ∑ i : Fin n, algebraMap ℂ _ (c i) *
        yOrbSegreToFracℂ U.G 𝔫 (orbitBaseClass 𝔫 o) s (a i)) :
    L₁ / Ls₁ ^ D = L₂ / Ls₂ ^ D :=
  (limit_eq_of_span_act U hg 𝔫 ch₁ o ho₁ hφO_inj hφO γ₁ hs hLs₁ hLs₁_t hc₁ hL₁ c a hspan).trans
    ((sum_eval_congr (yOrbUnrToGlobal U 𝔫 o) hsec_eq hc₁ hc₂ φO c a).trans
      (limit_eq_of_span_act U hg 𝔫 ch₂ o ho₂ hφO_inj hφO γ₂ hs hLs₂ hLs₂_t hc₂ hL₂ c a hspan).symm)

/-- **Analytic section separation:** if `γ * ch₁.g_q` and `ch₂.g_q` give distinct adelic cusps,
the `γ`-translate of `ch₁`'s chart section differs from `ch₂`'s chart section. -/
theorem section_comp_act_ne_of_adelicCusp_ne (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    {q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)}
    (ch₁ : GeneralCuspLiftChoice U 𝔫 q₁) (ch₂ : GeneralCuspLiftChoice U 𝔫 q₂)
    (ho : orbIdx ch₁.pkg q₁ = orbIdx ch₂.pkg q₂)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 (orbIdx ch₁.pkg q₁)))
    (hne : mkAdelicCusp 𝔫 (diagEmb ((γ : GL (Fin 2) F) * ch₁.g_q)⁻¹ *
        componentRep P (orbitBaseClass 𝔫 (orbIdx ch₂.pkg q₂))) ≠
      mkAdelicCusp 𝔫 (diagEmb ch₂.g_q⁻¹ *
        componentRep P (orbitBaseClass 𝔫 (orbIdx ch₂.pkg q₂)))) :
    (chartOrbOfChoice U hg 𝔫 ch₁).section_ ≫
        (yOrbUnrAct U 𝔫 (orbIdx ch₁.pkg q₁) (QuotientGroup.mk γ)).asIso.hom ≫
        eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠
      (chartOrbOfChoice U hg 𝔫 ch₂).section_ := by
  intro heq
  let o₂ := orbIdx ch₂.pkg q₂; let c₀ := orbitBaseClass 𝔫 o₂; let wS := segreWeight U.G 𝔫 c₀
  let γ₂ : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨γ.1, Eq.mp (congrArg (fun o ↦ γ.1 ∈ diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o)) ho) γ.2⟩
  let sec₁ := (chartOrbOfChoice U hg 𝔫 ch₁).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
    (yOrbUnrAct U 𝔫 o₂ (QuotientGroup.mk γ₂)).asIso.hom
  let sec₂ := (chartOrbOfChoice U hg 𝔫 ch₂).section_ ≫ eqToHom (rfl : yOrbUnr U 𝔫 o₂ = _) ≫
    (yOrbUnrAct U 𝔫 o₂ (QuotientGroup.mk (1 : diamondOrbitSubgroup P 𝔫 c₀))).asIso.hom
  have hsec₂_eq : sec₂ = (chartOrbOfChoice U hg 𝔫 ch₂).section_ := by
    simp [sec₂, QuotientGroup.mk_one, map_one]; exact Category.comp_id _
  have hsec₁_eq : sec₁ = sec₂ := by
    rw [hsec₂_eq, ← heq, yOrbUnrAct_eqToHom_comm U 𝔫 ho γ]
  obtain ⟨s, hs_mem⟩ := exists_segreCoord_mem_yOrbUnr U 𝔫 o₂ (chartOrbOfChoice U hg 𝔫 ch₂).c
  let W := yOrbSegreOpen U.G 𝔫 c₀ s
  let W_unr := yOrbUnrToGlobal U 𝔫 o₂ ⁻¹ᵁ W
  let : Nonempty W := ⟨⟨yOrbUnrToGlobal U 𝔫 o₂ (chartOrbOfChoice U hg 𝔫 ch₂).c, hs_mem⟩⟩
  have hneU : Nonempty (orbitBaseBasicOpen U.G 𝔫 c₀ s) :=
    ⟨⟨yOrbToBaseμ U.G 𝔫 c₀ (yOrbUnrToGlobal U 𝔫 o₂ (chartOrbOfChoice U hg 𝔫 ch₂).c), hs_mem⟩⟩
  have hs : segreThetaForm U.G 𝔫 c₀ s ≠ 0 := segreThetaForm_ne_zero_of_nonempty U.G 𝔫 c₀ hneU
  have hc₂ : sec₂ (closedPoint U.S.OUnr) ∈ W_unr := by
    rw [hsec₂_eq, (chartOrbOfChoice U hg 𝔫 ch₂).section_closedPoint]; exact hs_mem
  have hc₁ : sec₁ (closedPoint U.S.OUnr) ∈ W_unr := hsec₁_eq ▸ hc₂
  obtain ⟨φO, hφO_inj, hφO⟩ := exists_oUnr_complex_embedding U
  -- Nonvanishing of the cusp limit of `segreThetaForm s` at both `g₁` and `g₂` via `segreE0Coord`.
  let g₁ : GL (Fin 2) F := (γ : GL (Fin 2) F) * ch₁.g_q
  let g₂ : GL (Fin 2) F := ch₂.g_q
  have hg₁ : g₁ ∈ GL2Plus F := mul_mem γ.2.1 ch₁.normalize.hg_q_gl2
  have hg₂ : g₂ ∈ GL2Plus F := ch₂.normalize.hg_q_gl2
  obtain ⟨Ls₁, hLs₁, hLs₁_t⟩ := segre_lim_ne_zero_of_mem U hg 𝔫 ch₁ o₂ ho hφO_inj hφO γ₂ hs hc₁
  obtain ⟨Ls₂, hLs₂, hLs₂_t0⟩ := segre_lim_ne_zero_of_mem U hg 𝔫 ch₂ o₂ rfl hφO_inj hφO 1 hs hc₂
  -- Separate `g₁` and `g₂` using `exists_separating_gamma_forms` and `gamma_form_div_segre_pow_in_complex_span`.
  let w₀ : ℕ := orbitIndexInOne U.G 𝔫 c₀ * wS
  have hw₀ : 0 < w₀ := Nat.mul_pos (orbitIndexInOne_pos U.G 𝔫 c₀) (segreWeight_pos U.G 𝔫 c₀)
  obtain ⟨d, F₁, F₀, L₁₁, L₀₁, L₁₂, L₀₂, hd, hF₁₁, hF₀₁, hF₁₂, hF₀₂, hL₀₁, hL₀₂, hrat_ne⟩ :=
    exists_separating_gamma_forms hg P 𝔫 c₀ hg₁ hg₂ hne hw₀
  let d' : ℕ := 2 * d; let D : ℕ := d' * orbitIndexInOne U.G 𝔫 c₀
  have hwt : d * (2 * w₀) = D * wS := by dsimp only [w₀, d', D]; ring
  have hratio_eq (φ : ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((d * (2 * w₀) : ℕ) : ℤ))
      {L₁ L₂ : ℂ}
      (hL₁ : Tendsto (fun n ↦ slash ((d * (2 * w₀) : ℕ) : ℤ) g₁ φ.1 (vertRay n)) atTop (𝓝 L₁))
      (hL₂ : Tendsto (fun n ↦ slash ((d * (2 * w₀) : ℕ) : ℤ) g₂ φ.1 (vertRay n)) atTop (𝓝 L₂)) :
      L₁ / Ls₁ ^ D = L₂ / Ls₂ ^ D := by
    let φR : HolomorphicHalfSpaceRing F := ⟨φ.1, (mem_classicalSubgroupForms_iff.mp φ.2).2.1⟩
    have hφR : φR.1 ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((D * wS : ℕ) : ℤ) := hwt ▸ φ.2
    obtain ⟨n, c, a, hspan⟩ := gamma_form_div_segre_pow_in_complex_span hg U.G 𝔫 c₀
      ch₂.normalize.hg_q_gl2 ch₂.normalize.td_q (Nat.mul_pos two_pos hd) hφR s hs
    have hL₁' : Tendsto (fun k ↦ slash ((D * wS : ℕ) : ℤ) ((γ₂ : GL (Fin 2) F) * ch₁.g_q) φR.1 (vertRay k)) atTop (𝓝 L₁) := by
      rwa [← hwt]
    have hL₂' : Tendsto (fun k ↦ slash ((D * wS : ℕ) : ℤ) (((1 : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F) * ch₂.g_q) φR.1 (vertRay k)) atTop (𝓝 L₂) := by
      rw [Subgroup.coe_one, one_mul, ← hwt]; exact hL₂
    exact ratio_eq_of_sec_eq U hg 𝔫 ch₁ ch₂ o₂ ho rfl hφO_inj hφO γ₂ 1 hs hsec₁_eq hc₁ hc₂
      hLs₁ hLs₂ hLs₁_t hLs₂_t0 hL₁' hL₂' c a hspan
  have e₁ := hratio_eq F₁ hF₁₁ hF₁₂; have e₀ := hratio_eq F₀ hF₀₁ hF₀₂
  exact hrat_ne (by rw [← div_div_div_cancel_right₀ (pow_ne_zero D hLs₁), e₁, e₀,
    div_div_div_cancel_right₀ (pow_ne_zero D hLs₂)])

end SectionEvalAndSep

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
