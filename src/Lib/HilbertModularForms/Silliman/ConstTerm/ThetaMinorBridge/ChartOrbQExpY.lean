module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ChartOrbPunctured
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspChartLanding
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.QExpAnalyticMatch
import Mathlib.Tactic.HaveI

/-!
# `hq_eval_Y`, `hq_eval`, and `AffineCuspChart` Construction

1. `hq_eval_Y_of_OC`: combines `qExp_pullback_eq_yOrbUnrQExpO`, `yOrbUnrQExpO_toMinCompact_mapFrac`,
   and `exists_minCompactAug_section_qSeries_on_tube` to prove `atImInfty` `q`-series evaluation on
   `W_Y = rmMinCompactAugToNull ⁻¹ᵁ D₊(Sum.inl 0)` inside `U.G.Y c_j`.
2. `mkAffineCuspChart_of_OC`: builds `AffineCuspChart` with `Y = U.G.Y c_j`, `W_Y`, and
   `U_Y = augMinCompactOpen`.
3. `hartogs_app_surjective_on_open` & `hq_eval_of_hq_eval_Y`: derives `hq_eval` on
   `Γ(X.U_ab, rmThetaOpen X 0)` from `hq_eval_Y` by algebraic Hartogs on normal `U.G.Y c_j`.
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
  Lib.HilbertModularForms.Geometry.Engine.GAGA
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
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField Topology MonoidalCategory

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section QExpYAndAbelian

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Algebraic Hartogs extension of regular functions from `U.ι ⁻¹ᵁ W` to `W` on a locally
Noetherian normal scheme `Y` whose boundary `Y \ U` has codimension `≥ 2`. -/
lemma hartogs_app_surjective_on_open {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U_op : Y.Opens) (hcodim : ∀ x ∉ U_op, 2 ≤ Order.coheight x) (W : Y.Opens) :
    Function.Surjective (U_op.ι.app W).hom := by
  have hcod' : ∀ x ∉ U_op.ι.opensRange, 2 ≤ Order.coheight x := fun x hx ↦
    hcodim x (by rwa [← U_op.opensRange_ι])
  have hiso : IsIso ((Scheme.Modules.restrictAdjunction U_op.ι).unit.app
      (𝟙_ (InvertibleSheaf Y)).obj) :=
    hartogs_isIso_restrictAdjunction_of_isInvertible (𝟙_ (InvertibleSheaf Y)) U_op.ι hcod'
  let e_unit := asIso ((Scheme.Modules.restrictAdjunction U_op.ι).unit.app
    (𝟙_ (InvertibleSheaf Y)).obj)
  have hbij : Function.Bijective (e_unit.hom.app W) :=
    ConcreteCategory.bijective_of_isIso (e_unit.hom.app W)
  exact hbij.2

/-- Preimage identity `p_ab ⁻¹ᵁ rmThetaOpen X m₀ = U_Y.ι ⁻¹ᵁ (ν ⁻¹ᵁ D₊(Sum.inl m₀))`. -/
lemma preimage_rmThetaOpen_eq_preimage_WY (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F)
    (m₀ : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c) ⁻¹ᵁ
        rmThetaOpen (M.X c) m₀ =
      (augMinCompactOpen (M.X c) (M.C_aug c)).ι ⁻¹ᵁ
        (rmMinCompactAugToNull (M.X c) (M.C_aug c) ⁻¹ᵁ
          (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl m₀)) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  rw [← preimage_rmAugC0Bundle_inl_eq_rmThetaOpen (M.X c) (M.C0_aug c) m₀,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    finiteToAbelianOfRmMinCompactAug_comp (M.X c) (M.C_aug c) (M.hA3 c)]

/-- Main `hq_eval_Y` theorem for `W_Y = ν ⁻¹ᵁ D₊(Sum.inl 0)` on `U.G.Y c_j`. -/
theorem hq_eval_Y_of_OC (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) cp)
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ (OC.chartOrb ⟦c⟧).M_hi)
    (hφ : @ChartOrbQExpCompatProp F _ _ _ P p m_aux _ _ hpm U 𝔫 (cuspCompOrbIdx OC c)
      U.S.isAdicComplete_oUnr (OC.chartOrb ⟦c⟧) g cp td hM)
    (hev :
      let o := cuspCompOrbIdx OC c
      let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      IsEvenCuspMat P (orbitClass 𝔫 c₀ j_c.2) (orbitElem U.G 𝔫 c₀ (j_c.1 * h_c) j_c.2 * g))
    (hc_V₀ :
      let o := cuspCompOrbIdx OC c
      let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) ∈
        (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 c₀ j_c.2))).opens (Sum.inl 0))
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let o := cuspCompOrbIdx OC c
    let c₀ := orbitBaseClass 𝔫 o
    let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
    let k_ev := (j_c.1 * h_c, j_c.2)
    let c_j := orbitClass 𝔫 c₀ j_c.2
    let W_Y := rmMinCompactAugToNull (U.G.X c_j) (U.G.C_aug c_j) ⁻¹ᵁ
      (rmAugC0Bundle (U.G.C0_aug c_j)).opens (Sum.inl 0)
    let U_Y := augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)
    let ι_Y := ι_Y_of_OC hg H_lin OC c j_c hL_ne B_c hbdry_c
    let q_Y (τ : HilbertHalfSpace F) :=
      yOrbAbelianComplexPt U.G 𝔫 c₀ (g • τ) ≫ orbToAug U.G 𝔫 o k_ev
    letI : IsNoetherianRing (OC.chart c).T :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne (levelCoverTrue U 𝔫).E.O'
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsIntegrallyClosed (OC.chart c).T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
    ∀ (hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart c).T
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'),
        2 ≤ Order.coheight x)
      (hle : (⊤ : (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
        (ι_Y ≫ U_Y.ι) ⁻¹ᵁ W_Y)
      (f : Γ(U.G.Y c_j, W_Y)),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        LandsIn (q_Y τ ≫ U_Y.ι) W_Y ∧
          QSeriesEvalP3
            (TateCuspData.mapFormalQSeries φO
              (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
                (ι_Y ≫ U_Y.ι) W_Y hle f).1.1)
            τ (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  intro o c₀ h_c k_ev c_j W_Y U_Y ι_Y q_Y
  let : IsNoetherianRing (OC.chart c).T :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne (levelCoverTrue U 𝔫).E.O'
  let : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let : IsIntegrallyClosed (OC.chart c).T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    (fun (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] ↦ (inferInstance : IrreducibleSpace Z))
      (yOrbUnr U 𝔫 o)
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (U.G.Y c_j) := isIntegral_Y_glob U.G c_j
  let : AlgebraicGeometry.IsIntegral (U.G.C_aug c_j).scheme.left := isIntegral_C_aug_glob U.G c_j
  have : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have : IsDominant (yOrbμToMinCompact U.G 𝔫 c₀ k_ev) := isDominant_yOrbμToMinCompact U.G 𝔫 c₀ k_ev
  let : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ) := isDomain_formalQSeries
  intro hcodim hle f
  obtain ⟨hWY_ne, Q_f, Y₀, -, hQf_eq, hQf_ev⟩ :=
    exists_minCompactAug_section_qSeries_on_tube hg hg_gl2 td k_ev hev f
  let π_Y := yOrbUnrToGlobal U 𝔫 o ≫ yOrbμToMinCompact U.G 𝔫 c₀ k_ev
  have hcW : π_Y (OC.chartOrb ⟦c⟧).c ∈ W_Y := by
    change rmMinCompactAugToNull (U.G.X c_j) (U.G.C_aug c_j) (π_Y (OC.chartOrb ⟦c⟧).c) ∈
      (rmAugC0Bundle (U.G.C0_aug c_j)).opens (Sum.inl 0)
    have hcomp : π_Y ≫ rmMinCompactAugToNull (U.G.X c_j) (U.G.C_aug c_j) =
        yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 c₀ k_ev := by
      dsimp only [π_Y]; rw [Category.assoc, yOrbμToMinCompact_toNull]
    exact (congrArg (fun m ↦ m (OC.chartOrb ⟦c⟧).c) hcomp).symm ▸ hc_V₀
  let φ_c : Γ(yOrbUnr U 𝔫 o, (OC.chartOrb ⟦c⟧).W) →+* (OC.chart c).T :=
    (OC.chart c).φ.comp (chartOrbSectionIso OC c).inv.hom
  have hφ_unit (s : Γ(yOrbUnr U 𝔫 o, (OC.chartOrb ⟦c⟧).W))
      (hcs : (OC.chartOrb ⟦c⟧).c ∈ (yOrbUnr U 𝔫 o).basicOpen s) : IsUnit (φ_c s) := by
    have : IsOpenImmersion (yTrueUnrι U 𝔫 o (OC.compQ ⟦c⟧)) := isOpenImmersion_yTrueUnrι U 𝔫 _ _
    let D := OC.chartOrb ⟦c⟧; let D₁ := chartOfYOrbUnr U 𝔫 o (OC.compQ ⟦c⟧) D
    let ι₁ := yTrueUnrι U 𝔫 o (OC.compQ ⟦c⟧)
    let α := ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
    let b := (chartOrbSectionIso OC c).inv.hom s
    have hmem_bo {X₁ X₂ : Scheme.{0}} {V₁ : X₁.Opens} (hV₁ : IsAffineOpen V₁)
        (m : X₁ ⟶ X₂) [IsOpenImmersion m] {x : X₁} {u : Γ(X₂, (hV₁.fromSpec ≫ m).opensRange)}
        (hx : x ∈ X₁.basicOpen ((openImmersionAppLEIso hV₁ m).hom.hom u)) :
        m x ∈ X₂.basicOpen u := by
      rw [openImmersionAppLEIso_hom, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.basicOpen_res, ← Scheme.Hom.preimage_basicOpen] at hx
      exact hx.2
    have h1 : D.c ∈ (yOrbUnr U 𝔫 o).basicOpen
        ((openImmersionAppLEIso D.hW ι₁).hom.hom ((openImmersionAppLEIso D₁.hW α).hom.hom b)) := by
      have heq : (openImmersionAppLEIso D.hW ι₁).hom.hom
          ((openImmersionAppLEIso D₁.hW α).hom.hom b) = s :=
        ConcreteCategory.congr_hom (chartOrbSectionIso OC c).inv_hom_id s
      rwa [heq]
    have h2 : (OC.chart c).c ∈ (levelCoverTrue U 𝔫).Y'.basicOpen b :=
      hmem_bo D₁.hW α (hmem_bo D.hW ι₁ h1)
    change IsUnit ((OC.chart c).φ b)
    rw [← (OC.chart c).hψ_germ]; exact h2.2.map (OC.chart c).ψ
  obtain ⟨s, t, N, hφs_u, hpull_T, hff_eq⟩ :=
    qExp_pullback_mul_rel (OC.chartOrb ⟦c⟧).hW (OC.chartOrb ⟦c⟧).hc_mem
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim φ_c hφ_unit π_Y W_Y hcW
      (ι_Y ≫ U_Y.ι) (ι_Y_comp_ι_eq_chartOrb hg H_lin hLin OC c j_c hL_ne B_c hbdry_c) hle hWY_ne f
  let q_f := mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
    (ι_Y ≫ U_Y.ι) W_Y hle f
  have hmul_ser : ((OC.chartOrb ⟦c⟧).φ t).1.1 =
      ((OC.chartOrb ⟦c⟧).φ (s ^ N)).1.1 * (show FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr from q_f.1.1) := by
    rw [← chart_φ_comp_sectionIso_inv OC c t, ← chart_φ_comp_sectionIso_inv OC c (s ^ N)]
    exact congrArg (fun x : (OC.chart c).T ↦ x.1.1) hpull_T
  have hsN_ne : ((OC.chartOrb ⟦c⟧).φ (s ^ N)).1.1 ≠ 0 := by
    rw [← chart_φ_comp_sectionIso_inv OC c (s ^ N)]
    have hne : φ_c (s ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero N hφs_u.ne_zero
    intro h0; exact hne (Subtype.ext (Subtype.ext h0))
  have hφO_inj := oUnr_hom_injective U φO
  have hser_eq : TateCuspData.mapFormalQSeries φO q_f.1.1 = formalQSeriesOfLe hM ℂ Q_f := by
    apply IsFractionRing.injective (FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ)
      (FractionRing (FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ))
    have hqY : algebraMap (FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr) _
          (show FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr from q_f.1.1) =
        formalQSeriesFracOfLe hM U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap π_Y).hom
            (((U.G.Y c_j).germToFunctionField W_Y).hom f))) := by
      apply mul_left_cancel₀
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hsN_ne)
      rw [← map_mul, ← hmul_ser, hφ t, hff_eq, map_mul, map_mul, ← map_pow, ← hφ (s ^ N)]
    change algebraMap (FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ) _
      (TateCuspData.mapFormalQSeries φO
        (show FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr from q_f.1.1)) = _
    rw [← mapFracFormalQSeriesRing_algebraMap (OC.chartOrb ⟦c⟧).M_hi hφO_inj, hqY,
      formalQSeriesFracOfLe_comm_mapFrac hM hφO_inj]
    have hdom : (dominantFunctionFieldMap π_Y).hom (((U.G.Y c_j).germToFunctionField W_Y).hom f) =
        (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
          ((dominantFunctionFieldMap (yOrbμToMinCompact U.G 𝔫 c₀ k_ev)).hom
            (((U.G.Y c_j).germToFunctionField W_Y).hom f)) :=
      ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp _ _) _
    rw [hdom, yOrbUnrQExpO_toMinCompact_mapFrac td k_ev φO hφO, hQf_eq,
      formalQSeriesFracOfLe_algebraMap]
  rw [hser_eq]
  exact eventually_atImInfty_of_tube fun τ hτ ↦
    ⟨(hQf_ev τ hτ).1, qSeriesEvalP3_formalQSeriesOfLe hM Q_f (hQf_ev τ hτ).2⟩

/-- Derives `hq_eval` on `Γ(X.U_ab, rmThetaOpen X m₀)` from `hq_eval_Y` on `W_Y` by Hartogs
extension on normal `rmMinCompactAug`. -/
theorem hq_eval_of_hq_eval_Y (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (m₀ : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)]
    [IsDomain (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)]
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr), 2 ≤ Order.coheight x)
    (φ_unr : O_unr →+* ℂ) (τ_cusp : HilbertHalfSpace F → HilbertHalfSpace F) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
    let I_a := FormalRingQ0Lat.augIdeal O_unr
    let W_Y := rmMinCompactAugToNull (M.X c) (M.C_aug c) ⁻¹ᵁ
      (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl m₀)
    let U_Y := augMinCompactOpen (M.X c) (M.C_aug c)
    let p_ab := finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)
    ∀ (ι_Y : (formalPuncturedSpec T I_a).toScheme ⟶ U_Y.toScheme)
      (hle_Y : (⊤ : (formalPuncturedSpec T I_a).toScheme.Opens) ≤ (ι_Y ≫ U_Y.ι) ⁻¹ᵁ W_Y)
      (hle_f : (⊤ : (formalPuncturedSpec T I_a).toScheme.Opens) ≤
        (ι_Y ≫ p_ab) ⁻¹ᵁ rmThetaOpen (M.X c) m₀)
      (q_Y : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_Y.toScheme))
      (_hq_ab : ∀ τ, q_Y τ ≫ p_ab = (M.X c).ηU (τ_cusp τ))
      (_hq_eval_Y : ∀ f : Γ(M.Y c, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        LandsIn (q_Y τ ≫ U_Y.ι) W_Y ∧
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr
            (mkPuncturedQExpHom I_a hcodim (ι_Y ≫ U_Y.ι) W_Y hle_Y f).1.1) τ
            (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)))
      (a : Γ((M.X c).U_ab.toScheme, rmThetaOpen (M.X c) m₀)),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∃ _hτ : LandsIn ((M.X c).ηU (τ_cusp τ)) (rmThetaOpen (M.X c) m₀),
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr
            (mkPuncturedQExpHom I_a hcodim (ι_Y ≫ p_ab) (rmThetaOpen (M.X c) m₀) hle_f a).1.1) τ
            (ofSection a (.of ℂ) ((M.X c).ηU (τ_cusp τ))) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  intro T I_a W_Y U_Y p_ab ι_Y hle_Y hle_f q_Y hq_ab hq_eval_Y a
  have : IsNormalScheme (M.Y c) := isNormalScheme_rmMinCompactAug (M.X c) (M.C_aug c)
  have : IsProper (M.sY c) := (isFinite_and_isProper_rmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)).2
  let : IsLocallyNoetherian (M.Y c) := LocallyOfFiniteType.isLocallyNoetherian (M.sY c)
  have hpre : U_Y.ι ⁻¹ᵁ W_Y = p_ab ⁻¹ᵁ rmThetaOpen (M.X c) m₀ :=
    (preimage_rmThetaOpen_eq_preimage_WY M c m₀).symm
  have hsurj := hartogs_app_surjective_on_open U_Y
    (fun _ hx ↦ two_le_coheight_rmMinCompactAug_boundary M.hιO hg (M.X c) (M.C_aug c) (M.hA3 c)
      (not_not.mp hx)) W_Y
  let a_U : Γ(U_Y.toScheme, U_Y.ι ⁻¹ᵁ W_Y) :=
    (p_ab.appLE (rmThetaOpen (M.X c) m₀) (U_Y.ι ⁻¹ᵁ W_Y) hpre.le).hom a
  obtain ⟨f, hf⟩ := hsurj a_U
  have hf_le : (U_Y.ι.appLE W_Y (U_Y.ι ⁻¹ᵁ W_Y) le_rfl).hom f = a_U := by
    change (U_Y.ι.app W_Y ≫ U_Y.toScheme.presheaf.map (𝟙 _)) f = a_U
    rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact hf
  have hq_eq : mkPuncturedQExpHom I_a hcodim (ι_Y ≫ p_ab) (rmThetaOpen (M.X c) m₀) hle_f a =
      mkPuncturedQExpHom I_a hcodim (ι_Y ≫ U_Y.ι) W_Y hle_Y f := by
    apply puncturedFun_injective_of_hcodim I_a hcodim
    rw [← puncturedFun_mkPuncturedQExpHom, ← puncturedFun_mkPuncturedQExpHom]
    have hle_ι : (⊤ : (formalPuncturedSpec T I_a).toScheme.Opens) ≤ ι_Y ⁻¹ᵁ (U_Y.ι ⁻¹ᵁ W_Y) :=
      hle_Y
    rw [← appLE_comp_theta ι_Y p_ab hpre.le hle_ι a,
      ← appLE_comp_theta ι_Y U_Y.ι le_rfl hle_ι f, hf_le]
  filter_upwards [hq_eval_Y f] with τ ⟨hτW, hτQ⟩
  have hτU : LandsIn (q_Y τ) (U_Y.ι ⁻¹ᵁ W_Y) := landsIn_preimage.mpr hτW
  have hτ_ab : LandsIn ((M.X c).ηU (τ_cusp τ)) (rmThetaOpen (M.X c) m₀) := by
    rw [← hq_ab τ]; exact landsIn_preimage.mp (hpre ▸ hτU)
  refine ⟨hτ_ab, ?_⟩
  rw [hq_eq, ← hq_ab τ, ← ofSection_appLE (x := q_Y τ) p_ab hpre.le a hτU,
    show (p_ab.appLE _ _ hpre.le).hom a = a_U from rfl, ← hf_le,
    ofSection_appLE (x := q_Y τ) U_Y.ι le_rfl f hτU]
  exact hτQ

end QExpYAndAbelian

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
