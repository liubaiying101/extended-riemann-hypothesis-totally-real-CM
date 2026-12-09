module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CommonAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitCuspSepHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreSectionHol
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFiniteIndexQSeries
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitTwistedQExpCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Ext

/-!
# Cusp-Limit Evaluation of `chartOrbOfChoice` Sections (`OrbitCuspSectionEval`)

Proves `evalSection_act_mul_segre_lim_eq`: relates the `U.S.OUnr`-section evaluation of any
`a ∈ Γ(yOrbμ, yOrbSegreOpen s)` along `D.section_ ≫ eqToHom ≫ yOrbUnrAct (mk γ)` to the
`atImInfty` limits of `slash (N * wS) (γ * ch.g_q) H_a` and `slash wS (γ * ch.g_q) θ_s`.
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

private lemma appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    {V : Y.Opens} {U : X.Opens} (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V) :
    f.appLE V U hf = g.appLE V U hg := by cases h; rfl

private lemma section_eqToHom_comp_eval {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (σ : Y ⟶ Y) {V : Y.Opens}
    (hc : (D.section_ ≫ eqToHom (rfl : Y = Y) ≫ σ) (closedPoint O) ∈ V) (a : Γ(Y, V)) :
    ∃ hc' : D.c ∈ σ ⁻¹ᵁ V,
      ((D.section_ ≫ eqToHom (rfl : Y = Y) ≫ σ).appLE V ⊤
          (spec_preimage_eq_top_of_closedPoint_mem _ hc) ≫
        (Scheme.ΓSpecIso (.of O)).hom).hom a =
      D.evalStalkHom (Y.presheaf.germ (σ ⁻¹ᵁ V) D.c hc' (σ.app V a)) := by
  have hsec : D.section_ ≫ eqToHom (rfl : Y = Y) ≫ σ = D.section_ ≫ σ := by simp
  have hc₀ : (D.section_ ≫ σ) (closedPoint O) ∈ V := hsec ▸ hc
  have hc' : D.c ∈ σ ⁻¹ᵁ V := D.section_closedPoint ▸ hc₀
  refine ⟨hc', ?_⟩
  rw [← section_appLE_eq_evalStalkHom D hc' (σ.app V a),
    appLE_congr hsec _ (spec_preimage_eq_top_of_closedPoint_mem _ hc₀)]
  have hcomp : σ.app V ≫ D.section_.appLE (σ ⁻¹ᵁ V) ⊤
        (spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ hc')) =
      (D.section_ ≫ σ).appLE V ⊤ (spec_preimage_eq_top_of_closedPoint_mem _ hc₀) := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app]; exact (Category.assoc _ _ _).symm
  exact (ConcreteCategory.congr_hom (hcomp =≫ (Scheme.ΓSpecIso (.of O)).hom) a).symm

/-- Section evaluation of `a ∈ Γ(yOrbμ, yOrbSegreOpen s)` at `D.section_ ≫ eqToHom ≫ yOrbUnrAct (mk γ)`
equals the cusp-limit ratio `L_H / L_s^N` at `γ * ch.g_q`. -/
theorem evalSection_act_mul_segre_lim_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (o : OrbitIndex 𝔫) (ho : orbIdx ch.pkg q = o)
    {φO : U.S.OUnr →+* ℂ} (hφO_inj : Function.Injective φO) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    {s : OrbitBaseSegreCoord U.G 𝔫 (orbitBaseClass 𝔫 o)}
    (hs : segreThetaForm U.G 𝔫 (orbitBaseClass 𝔫 o) s ≠ 0)
    [Nonempty (yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s)]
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
    let c₀ := orbitBaseClass 𝔫 o
    let wS := segreWeight U.G 𝔫 c₀
    let g₁ := (γ : GL (Fin 2) F) * ch.g_q
    let sec := (chartOrbOfChoice U hg 𝔫 ch).section_ ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
      (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom
    let W := yOrbSegreOpen U.G 𝔫 c₀ s
    let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W
    ∃ (L_s L_H : ℂ),
      Tendsto (slash (wS : ℤ) g₁ (segreThetaForm U.G 𝔫 c₀ s).1) atImInfty (𝓝 L_s) ∧
      Tendsto (slash ((N * wS : ℕ) : ℤ) g₁ H_a.1) atImInfty (𝓝 L_H) ∧
      φO ((sec.appLE W_unr ⊤ (spec_preimage_eq_top_of_closedPoint_mem sec hc) ≫
        (Scheme.ΓSpecIso (.of U.S.OUnr)).hom).hom ((yOrbUnrToGlobal U 𝔫 o).app W a)) *
        L_s ^ N = L_H := by
  cases ho
  let ch' := ch.normalize
  let o := orbIdx ch.pkg q
  let c₀ := orbitBaseClass 𝔫 o
  let wS := segreWeight U.G 𝔫 c₀
  let θs := segreThetaForm U.G 𝔫 c₀ s
  let Y := yOrbUnr U 𝔫 o
  let D := chartOrbOfChoice U hg 𝔫 ch
  have hspec := chartOrbOfChoice_spec U hg 𝔫 ch
  let h : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk γ
  let σ : Y ⟶ Y := (yOrbUnrAct U 𝔫 o h).asIso.hom
  let W := yOrbSegreOpen U.G 𝔫 c₀ s
  let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W
  let sec := D.section_ ≫ eqToHom (rfl : Y = Y) ≫ σ
  let a_unr : Γ(Y, W_unr) := (yOrbUnrToGlobal U 𝔫 o).app W a
  obtain ⟨hc', hsec_eval⟩ := section_eqToHom_comp_eval D σ hc a_unr
  let g₁ := (γ : GL (Fin 2) F) * ch'.g_q
  have hg₁ : g₁ ∈ GL2Plus F := mul_mem γ.2.1 ch'.hg_q_gl2
  obtain ⟨M_H, Q_H, hcH⟩ := exists_isConvergentQSeries_of_finiteIndex hg P c₀
    (orbitΓSub_le_one U.G 𝔫 c₀) (finiteIndex_orbitΓSub_in_one U.G 𝔫 c₀) H_a.2 hH_inv hg₁
  obtain ⟨M_s, Q_s, hcs⟩ := exists_isConvergentQSeries_of_finiteIndex hg P c₀
    (orbitΓSub_le_one U.G 𝔫 c₀) (finiteIndex_orbitΓSub_in_one U.G 𝔫 c₀) θs.2
    (fun δ hδ ↦ (mem_classicalSubgroupForms_iff.mp (segreThetaForm_mem hg U.G 𝔫 c₀ s)).1 δ hδ.1) hg₁
  let I_sup : FractionalIdeal (𝓞 F)⁰ F := ((D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ⊔ M_H) ⊔ M_s
  have hI_ne : I_sup ≠ 0 := fun h0 ↦
    D.M_hi.ne_zero (le_antisymm (h0 ▸ (le_sup_left.trans le_sup_left)) bot_le)
  let M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I_sup hI_ne
  have hle_D : (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_left.trans le_sup_left
  have hle_H : (M_H : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_right.trans le_sup_left
  have hle_s : (M_s : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_right
  have hle_big : (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := hspec.hM.trans hle_D
  let Q_H' := formalQSeriesOfLe hle_H ℂ Q_H
  let Q_s' := formalQSeriesOfLe hle_s ℂ Q_s
  have hcH' : IsConvergentQSeries Q_H' (gl2SlashHol ((N : ℤ) * (wS : ℤ)) g₁ hg₁ H_a).1 := by
    change IsConvergentQSeries Q_H' (slash ((N : ℤ) * (wS : ℤ)) g₁ H_a.1)
    rw [← Nat.cast_mul]; exact OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hle_H hcH
  have hcs' : IsConvergentQSeries Q_s' (gl2SlashHol (wS : ℤ) g₁ hg₁ θs).1 :=
    OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hle_s hcs
  have hcsN' : IsConvergentQSeries (Q_s' ^ N) (gl2SlashHol (wS : ℤ) g₁ hg₁ θs ^ N).1 := by
    have hfn : (gl2SlashHol (wS : ℤ) g₁ hg₁ θs ^ N).1 =
        fun τ ↦ (gl2SlashHol (wS : ℤ) g₁ hg₁ θs).1 τ ^ N :=
      funext fun τ ↦ by rw [SubmonoidClass.coe_pow, Pi.pow_apply]
    rw [hfn]; exact isConvergentQSeries_pow hcs' N
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDomain (FormalQSeries F ch'.cp_q.M_big U.G.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F ch'.cp_q.M_big U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_sup ℂ) := isDomain_formalQSeries
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let : Nonempty (σ ⁻¹ᵁ W_unr : Y.Opens) := ⟨⟨D.c, hc'⟩⟩
  let : Nonempty W_unr := ⟨⟨σ D.c, hc'⟩⟩
  let f₁ : FormalQSeries F D.M_hi U.S.OUnr :=
    chartToFQS D D.M_hi le_rfl (D.ψ (Y.presheaf.germ (σ ⁻¹ᵁ W_unr) D.c hc' (σ.app W_unr a_unr)))
  have hq₁ : algebraMap (FormalQSeries F D.M_hi U.S.OUnr) _ f₁ =
      formalQSeriesFracOfLe hspec.hM U.S.OUnr
        (yOrbUnrQExpO U 𝔫 o ch'.td_q ((Y.germToFunctionField (σ ⁻¹ᵁ W_unr)).hom (σ.app W_unr a_unr))) := by
    dsimp only [f₁]
    rw [← chartFracMap_algebraMap (chartToFQS D D.M_hi le_rfl) (chartToFQS_injective D D.M_hi le_rfl),
      ← chartFuncFieldQExp_stalk D, TopCat.Presheaf.germ_stalkSpecializes_apply, hspec.hFF]
  have hgerm_σ : (Y.germToFunctionField (σ ⁻¹ᵁ W_unr)).hom (σ.app W_unr a_unr) =
      (dominantFunctionFieldMap σ).hom ((Y.germToFunctionField W_unr).hom a_unr) :=
    (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap σ W_unr) a_unr).symm
  have hgerm_g : (Y.germToFunctionField W_unr).hom a_unr =
      (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
        (((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom a) :=
    (ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) W) a).symm
  have hact_comm : σ ≫ yOrbUnrToGlobal U 𝔫 o =
      yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 c₀ h).asIso.hom :=
    pullback.lift_fst _ _ _
  have hff_act (x : (yOrbμ U.G 𝔫 c₀).functionField) :
      (dominantFunctionFieldMap σ).hom ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom x) =
        (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
          ((dominantFunctionFieldMap (yOrbActμ U.G 𝔫 c₀ h).asIso.hom).hom x) := by
    change (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) ≫ dominantFunctionFieldMap σ) x =
      (dominantFunctionFieldMap (yOrbActμ U.G 𝔫 c₀ h).asIso.hom ≫
        dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)) x
    rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
      dominantFunctionFieldMap_congr' hact_comm]
  have hcomm_le : ∀ z : FractionRing (FormalQSeries F ch'.cp_q.M_big U.S.OUnr),
      formalQSeriesFracOfLe hle_D ℂ
        (mapFracFormalQSeriesRing D.M_hi hφO_inj (formalQSeriesFracOfLe hspec.hM U.S.OUnr z)) =
      formalQSeriesFracOfLe hle_big ℂ (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj z) :=
    RingHom.congr_fun (IsFractionRing.ringHom_ext
      (A := FormalQSeries F ch'.cp_q.M_big U.S.OUnr) (K := FractionRing _)
      (f1 := (formalQSeriesFracOfLe hle_D ℂ).comp
        ((mapFracFormalQSeriesRing D.M_hi hφO_inj).comp (formalQSeriesFracOfLe hspec.hM U.S.OUnr)))
      (f2 := (formalQSeriesFracOfLe hle_big ℂ).comp (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj))
      fun r ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          formalQSeriesFracOfLe_algebraMap, mapFracFormalQSeriesRing_algebraMap,
          formalQSeriesFracOfLe_algebraMap, mapFracFormalQSeriesRing_algebraMap,
          formalQSeriesFracOfLe_algebraMap]
        congr 1; ext ν
        change (if h1 : ν.1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
          φO (if h2 : ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) then r.coeff ⟨ν.1, h2, ν.2.2⟩ else 0)
          else 0) =
          if h2 : ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) then φO (r.coeff ⟨ν.1, h2, ν.2.2⟩) else 0
        by_cases h2 : ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F)
        · simp [show ν.1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) from hspec.hM h2, h2]
        · simp [h2])
  have hcomp_φ : (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj).comp
      (mapFracFormalQSeriesRing ch'.cp_q.M_big U.S.toUnr_injective) =
      mapFracFormalQSeriesRing ch'.cp_q.M_big U.G.hιO :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F ch'.cp_q.M_big U.G.OGlob)
      (K := FractionRing _) fun r ↦ by
        simp only [RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]
        congr 1; ext ν; exact RingHom.congr_fun hφO (r.coeff ν)
  let x_tw : OrbitTwistedField U.G 𝔫 c₀ :=
    yOrbμFunctionFieldEquiv U.G 𝔫 c₀ (((yOrbμ U.G 𝔫 c₀).germToFunctionField W).hom a)
  have hu_eq : gl2SmulFracℂ ch'.hg_q_gl2
        (orbitTwistedToFracℂ U.G 𝔫 c₀ (orbitTwistedFieldAct U.G 𝔫 c₀ h x_tw)) =
      algebraMap (HolomorphicHalfSpaceRing F) _ (gl2SlashHol ((N : ℤ) * (wS : ℤ)) g₁ hg₁ H_a) /
        algebraMap _ _ (gl2SlashHol (wS : ℤ) g₁ hg₁ θs ^ N) := by
    rw [orbitTwistedToFracℂ_act U.G 𝔫 c₀ γ x_tw, show orbitTwistedToFracℂ U.G 𝔫 c₀ x_tw = _ from ha_eq]
    exact gl2SmulFracℂ_comp_div_eq_slash_div γ.2.1 ch'.hg_q_gl2 (wS : ℤ) N H_a hs
  have hfrac_eq : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
        (formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁)) =
      algebraMap (FormalQSeries F M_sup ℂ) _ Q_H' / algebraMap _ _ (Q_s' ^ N) := by
    rw [← formalQSeriesFracOfLe_algebraMap, ← mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj,
      hq₁, hgerm_σ, hgerm_g, hff_act, hcomm_le, yOrbUnrQExpO_toGlobal U 𝔫 o ch'.td_q,
      ← RingHom.comp_apply (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj), hcomp_φ,
      yOrbμFunctionFieldEquiv_act U.G 𝔫 c₀ h]
    exact compatQFrac_eq_div hle_big
      (td_qExpO_compat U.G 𝔫 c₀ ch'.hg_q_gl2 ch'.td_q (orbitTwistedFieldAct U.G 𝔫 c₀ h x_tw))
      (pow_ne_zero N (gl2SlashHol_ne_zero hg₁ hs)) hcH' hcsN' hu_eq
  have hQsN_ne : Q_s' ^ N ≠ 0 := fun h0 ↦ by
    apply pow_ne_zero N (gl2SlashHol_ne_zero (w := (wS : ℤ)) hg₁ hs)
    apply Subtype.ext; funext τ
    have hsum := (hcsN' τ).2; rw [h0] at hsum
    exact hsum.unique (isConvergentQSeries_zero (M := M_sup) τ).2
  have hser_eq : formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁) * Q_s' ^ N = Q_H' := by
    apply IsFractionRing.injective (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
    rw [RingHom.map_mul]
    exact (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQsN_ne)).mp hfrac_eq
  have h0 := congrArg FormalQSeries.constCoeffHom hser_eq
  rw [RingHom.map_mul, RingHom.map_pow] at h0
  have h0D : (0 : F) ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := (D.M_hi : FractionalIdeal (𝓞 F)⁰ F).zero_mem
  have hm0 : (PosSupport.zero M_sup).1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := h0D
  have hcf1 : FormalQSeries.constCoeffHom (formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁)) =
      φO (D.evalStalkHom (Y.presheaf.germ (σ ⁻¹ᵁ W_unr) D.c hc' (σ.app W_unr a_unr))) := by
    change (if h : (PosSupport.zero M_sup).1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
      φO (f₁.coeff ⟨(PosSupport.zero M_sup).1, h, (PosSupport.zero M_sup).2.2⟩) else 0) = _
    simp only [hm0, ↓reduceDIte]; congr 1
    change (if h : (0 : F) ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
      (D.ψ (Y.presheaf.germ (σ ⁻¹ᵁ W_unr) D.c hc' (σ.app W_unr a_unr))).1.1.coeff ⟨0, h, Or.inl rfl⟩ else 0) = _
    simp [h0D, FormalCuspChartData.evalStalkHom, FormalRingQ0Lat.constCoeffHom,
      FormalQSeries.constCoeffHom, PosSupport.zero]
  refine ⟨FormalQSeries.constCoeffHom Q_s', FormalQSeries.constCoeffHom Q_H',
    tendsto_atImInfty_of_isConvergentQSeries hcs', ?_, ?_⟩
  · have ht := tendsto_atImInfty_of_isConvergentQSeries hcH'
    change Tendsto (slash ((N : ℤ) * (wS : ℤ)) g₁ H_a.1) _ _ at ht
    rwa [← Nat.cast_mul] at ht
  · change φO ((sec.appLE W_unr ⊤ (spec_preimage_eq_top_of_closedPoint_mem sec hc) ≫
      (Scheme.ΓSpecIso (.of U.S.OUnr)).hom).hom a_unr) * _ = _
    rw [hsec_eval, ← hcf1]; exact h0

end SectionEvalAndSep
end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
