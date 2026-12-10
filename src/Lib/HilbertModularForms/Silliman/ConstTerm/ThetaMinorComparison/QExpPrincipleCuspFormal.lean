module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexFactorEvalAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.MinorFormal
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCuspAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SubOpenChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.TightenedThetaMinorAssembly
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCuspScalar
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal Extraction and Cleared-Denominator Algebra for `QExpPrincipleCusp`

1. `cuspGlob_eval_congr_q`: congruence of `evalViaTriv₁` in `q : OrbitQ 𝔫`.
2. `formal_minor_rel_of_chartOrb_rel`: formal extraction pulling a `FactorSectionRel` on
   `W₁ := E ⊓ r ⁻¹ᵁ W_D` along `ι_sub` and `formalPuncturedTopEquiv` into `FormalQSeries F M_hi ℂ`.
3. `cleared_denom_formal_cancel`: eliminates `φ(A), φ(B)` using the function-field ratio
   `germ(A) * germ(a₁') = germ(B) * germ(b₁')` and `GenOrbitChartCompat.hφ_spec`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter FractionalIdeal IsLocalRing MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section FormalHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Congruence of `evalViaTriv₁` at `cuspGlobTriv₁` along `hq : q₁ = q₂`. -/
lemma cuspGlob_eval_congr_q (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {q₁ q₂ : OrbitQ 𝔫} (hq : q₁ = q₂)
    (g_q : GL (Fin 2) F) (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ) (hg : 2 ≤ Module.finrank ℚ F)
    (t : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤))
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₁ g_q φO hφO τ)
        (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
          (trueCoverGluedHodgeSheaf P p 𝔫)
          (hη_p_unconditional P p 𝔫 o q₁ g_q φO hφO τ)
          (cuspGlobTriv₁ P p 𝔫 o q₁ g_q τ)) k t =
      evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₂ g_q φO hφO τ)
        (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
          (trueCoverGluedHodgeSheaf P p 𝔫)
          (hη_p_unconditional P p 𝔫 o q₂ g_q φO hφO τ)
          (cuspGlobTriv₁ P p 𝔫 o q₂ g_q τ)) k t := by
  subst hq; rfl

/-- Abstract formal relation in `FormalQSeries F (OC.chart c).M_hi ℂ` extracted from a chart-open
`FactorSectionRel` on `W₁ := E ⊓ r ⁻¹ᵁ W_D` via `MinorFormal` and `SubOpenChart`. -/
lemma formal_minor_rel_of_chartOrb_rel
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    {g_q : Quotient (cuspDiaSetoid p 𝔫) → GL (Fin 2) F}
    {cp_q : ∀ q, OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) (g_q q)}
    (ebr : ExactTightenedOptionCBridge hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true g_q cp_q)
    (c : CuspPUnramFin p 𝔫) (hstep : OC.cuspStepG c = 1)
    (e : (InvertibleSheaf.pullback
        (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) ≅
      (InvertibleSheaf.pullback
        (factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) (ebr.br.j c))).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (ebr.br.j c).2))))
    (he : ebr.br.eω_fac c = (ObjectProperty.ι _).mapIso e.symm)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (k : ℕ)
    (t : Γ((TauCeti.tensorPow
      ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) k).obj, ⊤))
    (m : Fin (Module.finrank ℚ F) →
      OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (ebr.br.j c).2))
    (A B : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W))
    (hrel :
      let o := cuspCompOrbIdx OC c; let q_c := cuspCompQ OC c; let j := ebr.br.j c
      let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let X := U.G.X c_j
      let p_L := factorToUnramifiedAbelian U 𝔫 H_lin o q_c j
      let r := subOpenToYOrbUnr U 𝔫 o q_c
      let W₁ := p_L ⁻¹ᵁ rmThetaOpen X (ebr.br.ctx c).m₀ ⊓ r ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W
      FactorSectionRel
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)
        (rmHodgeLine X) (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι p_L e k t
        (rmThetaOpen X (ebr.br.ctx c).m₀) (gluedLocalMinor X (ebr.br.ctx c).m₀ m) W₁ le_top inf_le_left
        ((r.appLE (OC.chartOrb ⟦c⟧).W W₁ inf_le_right).hom A)
        ((r.appLE (OC.chartOrb ⟦c⟧).W W₁ inf_le_right).hom B)) :
    let NT := mkTightenedNormalizedTateTriv ebr
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart c).T := NT.TT.instNoethT c
    letI : IsIntegrallyClosed (OC.chart c).T := NT.TT.instICT c
    TateCuspData.mapFormalQSeries φO ((OC.chartOrb ⟦c⟧).φ A).1.1 *
        (TateCuspData.mapFormalQSeries φO
          ((NT.TT.trivHodge c).tateQExp (NT.TT.hcodim c) k ⊤ le_top t).1.1 :
            FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ) =
      TateCuspData.mapFormalQSeries φO ((OC.chartOrb ⟦c⟧).φ B).1.1 *
        (TateCuspData.mapFormalQSeries U.G.ιO (ebr.h_glob c m) :
            FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ) ^ k := by
  intro NT
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  let _ := hU_fin c
  let _ : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c).T := NT.TT.instNoethT c
  let _ : IsIntegrallyClosed (OC.chart c).T := NT.TT.instICT c
  let o := cuspCompOrbIdx OC c; let q_c := cuspCompQ OC c; let j := ebr.br.j c
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let X := U.G.X c_j
  let p_L := factorToUnramifiedAbelian U 𝔫 H_lin o q_c j
  let r := subOpenToYOrbUnr U 𝔫 o q_c
  let W₁ := p_L ⁻¹ᵁ rmThetaOpen X (ebr.br.ctx c).m₀ ⊓ r ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W
  let ι_s := ι_sub_of_ι_cl hg OC c (hL_ne c) (B_true c) (ebr.br.hbdry_c c)
  have hη_E : (⊤ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_s ⁻¹ᵁ (p_L ⁻¹ᵁ rmThetaOpen X (ebr.br.ctx c).m₀) := by
    rw [← Scheme.Hom.comp_preimage]
    exact (ebr.br.ctx c).htop_Dθ
  have hη_W : (⊤ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_s ⁻¹ᵁ (r ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W) := by
    dsimp only [r]
    rw [← subOpen_preimage_chartW_eq_chartOrbW_of_cuspStepG_eq_one OC c hstep]
    exact top_le_ι_sub_preimage_chartW hg OC c (hL_ne c) (B_true c) (ebr.br.hbdry_c c)
  have hη_W₁ : (⊤ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_s ⁻¹ᵁ W₁ := fun x hx ↦ ⟨hη_E hx, hη_W hx⟩
  have hform := trivSections_normalized_factor_rel NT c e he k t m W₁ le_top inf_le_left hη_W₁
    ((r.appLE (OC.chartOrb ⟦c⟧).W W₁ inf_le_right).hom A)
    ((r.appLE (OC.chartOrb ⟦c⟧).W W₁ inf_le_right).hom B) hrel
  change (ι_s.appLE W₁ ⊤ hη_W₁).hom ((r.appLE (OC.chartOrb ⟦c⟧).W W₁ inf_le_right).hom A) * _ =
    (ι_s.appLE W₁ ⊤ hη_W₁).hom ((r.appLE (OC.chartOrb ⟦c⟧).W W₁ inf_le_right).hom B) * _ at hform
  rw [ι_sub_appLE_subOpen_chartOrbW_of_cuspStepG_eq_one hg OC c hstep (hL_ne c) (B_true c)
        (ebr.br.hbdry_c c) W₁ inf_le_right hη_W₁ A,
      ι_sub_appLE_subOpen_chartOrbW_of_cuspStepG_eq_one hg OC c hstep (hL_ne c) (B_true c)
        (ebr.br.hbdry_c c) W₁ inf_le_right hη_W₁ B] at hform
  let eH := AnalyticFrame.formalPuncturedTopEquiv (OC.chart c).T
    (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (NT.TT.hcodim c)
  have hpf (x : (OC.chart c).T) :
      eH (puncturedFun (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') x) = x :=
    formalPuncturedTopEquiv_pullback_const _ _ (NT.TT.hcodim c) x
  dsimp only at hform
  have hT : (OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom A) *
      eH ((NT.TT.trivHodge c).trivSections k ⊤ le_top t) =
      (OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom B) *
      ((ebr.br.compat c).h_T m) ^ k := by
    have h1 := (eH.map_mul _ _).symm.trans
      ((congrArg eH hform).trans ((eH.map_mul _ _).trans (congrArg _ (eH.map_pow _ k))))
    rwa [hpf, hpf, hpf] at h1
  have hQ : (((OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom A)).1.1 :
        FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr) *
      (((NT.TT.trivHodge c).tateQExp (NT.TT.hcodim c) k ⊤ le_top t).1.1 :
        FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr) =
      (((OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom B)).1.1 :
        FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr) *
      (((ebr.br.compat c).h_T m).1.1 :
        FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr) ^ k :=
    congrArg (fun x : (OC.chart c).T ↦ (x.1.1 : FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi U.S.OUnr)) hT
  rw [chart_φ_comp_sectionIso_inv OC c A, chart_φ_comp_sectionIso_inv OC c B, ebr.hh_glob c m] at hQ
  let mφ := TateCuspData.mapFormalQSeries (M := (OC.chartOrb ⟦c⟧).M_hi) φO
  have hC := (mφ.map_mul _ _).symm.trans
    ((congrArg mφ hQ).trans ((mφ.map_mul _ _).trans (congrArg _ (mφ.map_pow _ k))))
  have hcomp : mφ (TateCuspData.mapFormalQSeries U.S.toUnr (ebr.h_glob c m)) =
      (TateCuspData.mapFormalQSeries U.G.ιO (ebr.h_glob c m) :
        FormalQSeries F (OC.chartOrb ⟦c⟧).M_hi ℂ) := by
    ext ν; exact RingHom.congr_fun hφO ((ebr.h_glob c m).coeff ν)
  exact hC.trans (congrArg (fun x ↦ mφ ((OC.chartOrb ⟦c⟧).φ B).1.1 * x ^ k) hcomp)

/-- Eliminates `φ(A), φ(B)` from `φ(A) * T = φ(B) * H ^ k` via the function-field ratio
`germ(A) * germ(a₁') = germ(B) * germ(b₁')` and `GenOrbitChartCompat.hφ_spec`, yielding
`(D_a_hi * N_b_hi) * T = (D_b_hi * N_a_hi) * H ^ k` with `D_a_hi * N_b_hi ≠ 0`. -/
lemma cleared_denom_formal_cancel
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : letI := U.S.isAdicComplete_oUnr; GenOrbitChartCompat U 𝔫 o D)
    (φO : U.S.OUnr →+* ℂ) (hφO_inj : Function.Injective φO)
    {V : (yOrbUnr U 𝔫 o).Opens} [Nonempty V]
    (A B : Γ(yOrbUnr U 𝔫 o, D.W)) (hA_ne : A ≠ 0)
    (a₁' b₁' : Γ(yOrbUnr U 𝔫 o, V)) (hb₁'_ne : b₁' ≠ 0)
    (hff_rel :
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
      letI : IrreducibleSpace (yOrbUnr U 𝔫 o) := irr_of_int (yOrbUnr U 𝔫 o)
      letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom A *
          ((yOrbUnr U 𝔫 o).germToFunctionField V).hom a₁' =
        ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom B *
          ((yOrbUnr U 𝔫 o).germToFunctionField V).hom b₁')
    (N_a D_a N_b D_b : FormalQSeries F C.cp.M_big ℂ) (hDa_ne : D_a ≠ 0) (hDb_ne : D_b ≠ 0)
    (hq_a :
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
      letI : IrreducibleSpace (yOrbUnr U 𝔫 o) := irr_of_int (yOrbUnr U 𝔫 o)
      letI : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
      mapFracFormalQSeriesRing C.cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o C.td (((yOrbUnr U 𝔫 o).germToFunctionField V).hom a₁')) =
        algebraMap _ _ N_a / algebraMap _ _ D_a)
    (hq_b :
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
      letI : IrreducibleSpace (yOrbUnr U 𝔫 o) := irr_of_int (yOrbUnr U 𝔫 o)
      letI : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
      mapFracFormalQSeriesRing C.cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o C.td (((yOrbUnr U 𝔫 o).germToFunctionField V).hom b₁')) =
        algebraMap _ _ N_b / algebraMap _ _ D_b)
    (T_ser H_ser : FormalQSeries F D.M_hi ℂ) (k : ℕ)
    (hform_C :
      TateCuspData.mapFormalQSeries φO (D.φ A).1.1 * T_ser =
        TateCuspData.mapFormalQSeries φO (D.φ B).1.1 * H_ser ^ k) :
    let N_a_hi := formalQSeriesOfLe C.hM_le ℂ N_a
    let D_a_hi := formalQSeriesOfLe C.hM_le ℂ D_a
    let N_b_hi := formalQSeriesOfLe C.hM_le ℂ N_b
    let D_b_hi := formalQSeriesOfLe C.hM_le ℂ D_b
    D_a_hi * N_b_hi ≠ 0 ∧ (D_a_hi * N_b_hi) * T_ser = (D_b_hi * N_a_hi * H_ser ^ k) := by
  intro N_a_hi D_a_hi N_b_hi D_b_hi
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) := irr_of_int (yOrbUnr U 𝔫 o)
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let Y₀s := yOrbUnr U 𝔫 o
  let φA_C : FormalQSeries F D.M_hi ℂ := TateCuspData.mapFormalQSeries φO (D.φ A).1.1
  let φB_C : FormalQSeries F D.M_hi ℂ := TateCuspData.mapFormalQSeries φO (D.φ B).1.1
  let Φ_ff := (formalQSeriesFracOfLe C.hM_le ℂ).comp
    ((mapFracFormalQSeriesRing C.cp.M_big hφO_inj).comp (yOrbUnrQExpO U 𝔫 o C.td))
  have hΦ_chart (s : Γ(Y₀s, D.W)) :
      Φ_ff ((Y₀s.germToFunctionField D.W).hom s) =
        algebraMap (FormalQSeries F D.M_hi ℂ) _ (TateCuspData.mapFormalQSeries φO (D.φ s).1.1) := by
    have h1 := congrArg (mapFracFormalQSeriesRing D.M_hi hφO_inj) (C.hφ_spec s)
    rw [mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_comm_mapFrac] at h1
    exact h1.symm
  have hΦ_a : Φ_ff ((Y₀s.germToFunctionField V).hom a₁') =
      algebraMap _ _ N_a_hi / algebraMap _ _ D_a_hi := by
    change formalQSeriesFracOfLe C.hM_le ℂ
      (mapFracFormalQSeriesRing C.cp.M_big hφO_inj (yOrbUnrQExpO U 𝔫 o C.td _)) = _
    rw [hq_a, map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]
  have hΦ_b : Φ_ff ((Y₀s.germToFunctionField V).hom b₁') =
      algebraMap _ _ N_b_hi / algebraMap _ _ D_b_hi := by
    change formalQSeriesFracOfLe C.hM_le ℂ
      (mapFracFormalQSeriesRing C.cp.M_big hφO_inj (yOrbUnrQExpO U 𝔫 o C.td _)) = _
    rw [hq_b, map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]
  have hDa_hi_ne : D_a_hi ≠ 0 := formalQSeriesOfLe_ne_zero' C.hM_le hDa_ne
  have hDb_hi_ne : D_b_hi ≠ 0 := formalQSeriesOfLe_ne_zero' C.hM_le hDb_ne
  have hNb_hi_ne : N_b_hi ≠ 0 := by
    intro h0
    have hb_nz : (Y₀s.germToFunctionField V).hom b₁' ≠ 0 :=
      (map_ne_zero_iff _ (Y₀s.germToFunctionField_injective V)).mpr hb₁'_ne
    have hΦ_nz : Φ_ff ((Y₀s.germToFunctionField V).hom b₁') ≠ 0 :=
      (map_ne_zero_iff Φ_ff Φ_ff.injective).mpr hb_nz
    rw [hΦ_b, h0, map_zero, zero_div] at hΦ_nz
    exact hΦ_nz rfl
  have hφA_ne : φA_C ≠ 0 := by
    intro h0
    have hA_nz : (Y₀s.germToFunctionField D.W).hom A ≠ 0 :=
      (map_ne_zero_iff _ (Y₀s.germToFunctionField_injective D.W)).mpr hA_ne
    have hΦ_nz : Φ_ff ((Y₀s.germToFunctionField D.W).hom A) ≠ 0 :=
      (map_ne_zero_iff Φ_ff Φ_ff.injective).mpr hA_nz
    rw [hΦ_chart A] at hΦ_nz
    exact hΦ_nz (by rw [show TateCuspData.mapFormalQSeries φO (D.φ A).1.1 = 0 from h0, map_zero])
  have hcross : φA_C * N_a_hi * D_b_hi = φB_C * N_b_hi * D_a_hi := by
    apply IsFractionRing.injective (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ))
    have hff := congrArg Φ_ff hff_rel
    rw [map_mul, map_mul, hΦ_chart A, hΦ_chart B, hΦ_a, hΦ_b] at hff
    have hDa_K : algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ)) D_a_hi ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDa_hi_ne
    have hDb_K : algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ)) D_b_hi ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDb_hi_ne
    simp only [map_mul]
    field_simp [hDa_K, hDb_K] at hff ⊢
    linear_combination hff
  refine ⟨mul_ne_zero hDa_hi_ne hNb_hi_ne, ?_⟩
  apply mul_left_cancel₀ hφA_ne
  calc φA_C * (D_a_hi * N_b_hi * T_ser)
      = D_a_hi * N_b_hi * (φA_C * T_ser) := by ring
    _ = (φB_C * N_b_hi * D_a_hi) * H_ser ^ k := by rw [hform_C]; ring
    _ = (φA_C * N_a_hi * D_b_hi) * H_ser ^ k := by rw [hcross]
    _ = φA_C * (D_b_hi * N_a_hi * H_ser ^ k) := by ring

end FormalHelpers

section TubeHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Openness of the tube `{Im τ > Y₀}` around a point `τ₀` with `∀ w, Y₀ < (τ₀ w).im`. -/
lemma eventually_tube_im_nhd {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) {τ₀ : HilbertHalfSpace F}
    (hτ₀ : ∀ w, Y₀ < (τ₀ w).im) :
    ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      ∀ w, Y₀ < (UpperHalfPlane.ofComplex (z w)).im := by
  have hopen : IsOpen (⋂ w : InfinitePlace F, {z : InfinitePlace F → ℂ | Y₀ < (z w).im}) :=
    isOpen_iInter_of_finite fun w ↦
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply w))
  filter_upwards [hopen.mem_nhds (Set.mem_iInter.mpr fun w ↦ hτ₀ w)] with z hz w
  have hzw : Y₀ < (z w).im := Set.mem_iInter.mp hz w
  have hpos : 0 < (z w).im := lt_of_le_of_lt hY₀ hzw
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  exact hzw

/-- Nonvanishing of `TateCuspData.mapFormalQSeries U.G.ιO (ebr.h_glob c (ebr.br.i₃ c))`
from `ebr.br.hunit₃ c`. -/
lemma ebr_h_glob_map_ne_zero
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    {g_q : Quotient (cuspDiaSetoid p 𝔫) → GL (Fin 2) F}
    {cp_q : ∀ q, OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) (g_q q)}
    (ebr : ExactTightenedOptionCBridge hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true g_q cp_q)
    (c : CuspPUnramFin p 𝔫) :
    TateCuspData.mapFormalQSeries U.G.ιO (ebr.h_glob c (ebr.br.i₃ c)) ≠ 0 := by
  have hhT_ne : (ebr.br.compat c).h_T (ebr.br.i₃ c) ≠ 0 := by
    intro h0; have hu := ebr.br.hunit₃ c; dsimp only at hu; rw [h0] at hu
    have hp0 : puncturedFun (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') 0 = 0 := by
      change ((formalPuncturedSpec _ _).ι.appTop.hom) ((Scheme.ΓSpecIso _).inv 0) = 0
      rw [map_zero, map_zero]
    rw [hp0] at hu
    have hbot : (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.basicOpen 0 = ⊥ :=
      Scheme.basicOpen_zero _ ⊤
    exact (hbot ▸ hu : _ ∈ (⊥ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens))
  have hglob_ne : ebr.h_glob c (ebr.br.i₃ c) ≠ 0 := fun h0 ↦ hhT_ne <| by
    apply Subtype.ext; apply Subtype.ext
    change ((ebr.br.compat c).h_T (ebr.br.i₃ c)).1.1 = 0
    rw [ebr.hh_glob c (ebr.br.i₃ c), h0, map_zero]; rfl
  exact mapFormalQSeries_ne_zero U.G.hιO hglob_ne

end TubeHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
