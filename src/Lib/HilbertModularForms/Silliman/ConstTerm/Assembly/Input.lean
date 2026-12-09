module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.GenericStalkCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.OrbitChartGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.SubopenLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface

/-!
# Input Specifications for Constant-Term Assembly
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Compactification.TateScheme
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Geometry.Engine.GAGA
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section SiegelAndBridgeInputs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Exact remaining export of `SiegelYOrbInst`: `CompletedStalkHFracBundle` for every
`G_dia`-orbit cusp chart `chartOrb q`. -/
structure S7SiegelYOrbInstData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (pkg : PrimeToPCuspPackage F p 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))) : Type 1 where
  hfrac_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (chartOrb q)

/-- Specialization of `S7SiegelYOrbInstData` to `mkTrueSetup P p 𝔫` and `orbitIn.chartOrb`. -/
abbrev S7SiegelYOrbInstInput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (orbitIn : S7OrbitChartInstInput P p 𝔫) : Type 1 :=
  S7SiegelYOrbInstData (mkTrueSetup P p 𝔫) 𝔫 (mkPrimeToPCuspPackage p 𝔫) orbitIn.chartOrb

/-- Option-C cusp-bridge data (`hbdry_c` + per-cusp theta/Voronoi data on `ι_sub`). -/
structure S7OptionCBridgeData (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex)
    (B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)) : Type 2 where
  hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
    ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint
  j : ∀ c : CuspPUnramFin p 𝔫,
    OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫
  instIntUnr : ∀ c : CuspPUnramFin p 𝔫,
    AlgebraicGeometry.IsIntegral
      (unramifiedCurve U (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2))
  hL_pos : ∀ c : CuspPUnramFin p 𝔫,
    ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν
  ctx : ∀ c : CuspPUnramFin p 𝔫,
    let _ := hU_fin c
    RMThetaChartCtx (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2))
      (ι_sub_of_ι_cl hg OC c (hL_ne c) (B_true c) (hbdry_c c) ≫
        factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) (j c))
  compat : ∀ c : CuspPUnramFin p 𝔫,
    RMThetaQExpCompat (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2))
      (ctx c)
  compat_unr : ∀ c : CuspPUnramFin p 𝔫,
    RMThetaUnrQExpCompat U (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2)
      (ctx c) (compat c)
  Ych : ∀ c : CuspPUnramFin p 𝔫,
    AffineCuspChart (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2))
      (ctx c) (compat c)
  i₃ : ∀ c : CuspPUnramFin p 𝔫,
    Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2))
        (U.G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2))
        (U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2) *
          U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2) * 1)
  hunit₃ : ∀ c : CuspPUnramFin p 𝔫,
    let _ : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
    let ϖ : (levelCoverTrue U 𝔫).E.O' :=
      @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    let hϖ : Irreducible ϖ :=
      @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    (⟨specialFiberPointOfDVR (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
        (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O' ϖ hϖ,
      specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ (hL_pos c)⟩ :
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme) ∈
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.basicOpen
        (puncturedFun (OC.chart c).T
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') ((compat c).h_T (i₃ c)))
  eω_fac : ∀ c : CuspPUnramFin p 𝔫,
    ((InvertibleSheaf.pullback
        (factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) (j c))).obj
      (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (j c).2)))).obj ≅
    ((InvertibleSheaf.pullback
        (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι).obj
      ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj :=
    fun c ↦ Classical.choice
      (factorHodgeLineIso U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) (j c))

/-- Core Tate-eval context bundled as a single structure parameter to prevent `whnf` unfolding. -/
structure S7TateCoreCtx (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) pkgHT.Q.toPow.toQuot) : Type 2 where
  hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥
  hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex
  e_cl : ∀ c : CuspPUnramFin p 𝔫,
    AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c))
      ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) ≃+*
      CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O'
  e_gen : ∀ c : CuspPUnramFin p 𝔫,
    let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk z))
      ((levelCoverTrue U 𝔫).Y'.presheaf.stalk z) ≃+*
      CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')
  ι_cl : ∀ c : CuspPUnramFin p 𝔫,
    (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme
  hι_cl : ∀ c : CuspPUnramFin p 𝔫,
    ι_cl c ≫ H.U'.ι =
      (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom ((e_cl c).toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c
  ι_gen : ∀ c : CuspPUnramFin p 𝔫,
    (formalPuncturedCusp (CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O'))
      (FormalRingQ0Lat.augIdeal (FractionRing (levelCoverTrue U 𝔫).E.O'))).toScheme ⟶ H.U'.toScheme
  hι_gen : ∀ c : CuspPUnramFin p 𝔫,
    let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    ι_gen c ≫ H.U'.ι =
      (formalPuncturedCusp (CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O'))
        (FormalRingQ0Lat.augIdeal (FractionRing (levelCoverTrue U 𝔫).E.O'))).ι ≫
        Spec.map (CommRingCat.ofHom ((e_gen c).toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk z) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk z
  triv_cl : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback (ι_cl c)).obj H.ω ≅ InvertibleSheaf.trivial _
  triv_gen : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback (ι_gen c)).obj H.ω ≅ InvertibleSheaf.trivial _

/-- `Stab_{H₁}` invariant lattice and unit-group data per cusp. -/
structure S7TateStabData {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q) : Type 1 where
  Lat : CuspPUnramFin p 𝔫 → Submodule ℤ F
  hLat_le : ∀ c : CuspPUnramFin p 𝔫, Lat c ≤ (OC.chart c).L
  U_grp : CuspPUnramFin p 𝔫 → Subgroup (𝓞 F)ˣ
  hU_le : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U ≤ U_grp c
  hU_grp : ∀ c : CuspPUnramFin p 𝔫, U_grp c ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL_small : ∀ (c : CuspPUnramFin p 𝔫),
    ∀ u ∈ U_grp c, ∀ ν ∈ Lat c, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat c
  hUL_big : ∀ (c : CuspPUnramFin p 𝔫),
    ∀ u ∈ U_grp c, ∀ ν ∈ (OC.chart c).L, ((u : (𝓞 F)ˣ) : F) * ν ∈ (OC.chart c).L

/-- Remaining `TateEvalAssembly` `Prop` obligations (`hstab_ring_*`, `hcocycle_*`, `hconst_cl_gen`). -/
structure S7TateCocycleProp {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) pkgHT.Q.toPow.toQuot}
    (C : S7TateCoreCtx hg U 𝔫 H_lin pkgHT OC H) (S : S7TateStabData OC) : Prop where
  hstab_ring_cl : ∀ (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O'),
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) (C.e_cl c) (C.e_cl c) f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0)
  hstab_ring_gen : ∀ (c : CuspPUnramFin p 𝔫)
      (f : CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')),
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hfix) (C.e_gen c) (C.e_gen c) f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0)
  hcocycle_stab_cl : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
      (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart c).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hfix) (C.e_cl c) (C.e_cl c) x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hfix) (C.e_cl c) (C.e_cl c)
      let τ := formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (C.ι_cl c) (C.ι_cl c) τ
        (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspClosedPt_act_eq OC hfix)
          (levelCoverTrue U 𝔫).E.O' (C.e_cl c) (C.e_cl c) hconst (C.ι_cl c) (C.ι_cl c)
          (C.hι_cl c) (C.hι_cl c))
        (C.triv_cl c) (C.triv_cl c)) = 1
  hcocycle_stab_gen : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
      (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart c).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
            (cuspGenericPt_act_eq OC hfix) (C.e_gen c) (C.e_gen c) x) =
        FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x),
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
        (cuspGenericPt_act_eq OC hfix) (C.e_gen c) (C.e_gen c)
      let τ := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O')
        σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (C.ι_gen c) (C.ι_gen c) τ
        (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspGenericPt_act_eq OC hfix)
          (FractionRing (levelCoverTrue U 𝔫).E.O') (C.e_gen c) (C.e_gen c) hconst
          (C.ι_gen c) (C.ι_gen c) (C.hι_gen c) (C.hι_gen c))
        (C.triv_gen c) (C.triv_gen c)) = 1
  hcocycle_dia_cl : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (g : (levelCoverTrue U 𝔫).G)
      (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
      let c' := cuspDiaAct p 𝔞 c
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl c')
      let τ := formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g (C.ι_cl c) (C.ι_cl c') τ
        (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspClosedPt_act_eq OC hsec_g)
          (levelCoverTrue U 𝔫).E.O' (C.e_cl c) (C.e_cl c') hconst (C.ι_cl c) (C.ι_cl c')
          (C.hι_cl c) (C.hι_cl c'))
        (C.triv_cl c) (C.triv_cl c')) =
        puncturedCuspGlobalRingHom _ _
          (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
            (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c))
  hcocycle_dia_gen : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (g : (levelCoverTrue U 𝔫).G)
      (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
            (cuspGenericPt_act_eq OC hsec_g) (C.e_gen c) (C.e_gen (cuspDiaAct p 𝔞 c)) x) =
        FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x),
      let c' := cuspDiaAct p 𝔞 c
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspGenericPt_act_eq OC hsec_g) (C.e_gen c) (C.e_gen c')
      let τ := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O')
        σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g (C.ι_gen c) (C.ι_gen c') τ
        (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspGenericPt_act_eq OC hsec_g)
          (FractionRing (levelCoverTrue U 𝔫).E.O') (C.e_gen c) (C.e_gen c') hconst
          (C.ι_gen c) (C.ι_gen c') (C.hι_gen c) (C.hι_gen c'))
        (C.triv_gen c) (C.triv_gen c')) =
        puncturedCuspGlobalRingHom _ _
          (FormalRingQ0Lat.constHom (FractionRing (levelCoverTrue U 𝔫).E.O')
            (algebraMap (levelCoverTrue U 𝔫).E.O' (FractionRing (levelCoverTrue U 𝔫).E.O')
              (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)))
  hconst_cl_gen : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
      (W : (levelCoverTrue U 𝔫).Y'.Opens)
      (hsecW : Set.range (OC.chart c).section_.base ⊆ (W : Set (levelCoverTrue U 𝔫).Y'))
      (s : Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj, H.U'.ι ⁻¹ᵁ W)),
      let s_cl := pullCuspFormalSeries H hg (C.hU_fin c) (C.hL_ne c) (levelCoverTrue U 𝔫).E.O'
        isIntegrallyClosed_formalRingQ0Lat_of_dvr
        (hsecW ⟨closedPoint (levelCoverTrue U 𝔫).E.O', (OC.chart c).section_closedPoint⟩)
        (C.e_cl c) (C.ι_cl c) (C.hι_cl c) (C.triv_cl c) (2 * r.1 + 1) s
      let s_gen := pullCuspFormalSeries H hg (C.hU_fin c) (C.hL_ne c)
        (FractionRing (levelCoverTrue U 𝔫).E.O') isIntegrallyClosed_formalRingQ0Lat_of_field
        (hsecW ⟨genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')), rfl⟩)
        (C.e_gen c) (C.ι_gen c) (C.hι_gen c) (C.triv_gen c) (2 * r.1 + 1) s
      FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') s_gen =
        algebraMap (levelCoverTrue U 𝔫).E.O' (FractionRing (levelCoverTrue U 𝔫).E.O')
          (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' s_cl)

/-- Remaining analytic downstream bridge obligations (`P3Inst.ComplexDlogBridge`): renormalized
boundary trivialization `wTriv` and complex-analytic cleared-denominator / boundary matching. -/
structure S7AnalyticGlueBridgeData (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) hpos)
    (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)
    (evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO) : Type 2 where
  wTriv : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ
  hwTriv : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → wTriv c₁ = wTriv c₂
  stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  stdQExpLinear : StdQExpLinear U 𝔫 pkgHT stdM
  hconv_std_compat : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (c : NarrowClassGroup F),
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (stdQExpLinear q r c s₀))
      (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ))
  hraw_orb : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (mkS7HodgeSheafODataTrue hg U 𝔫
      pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm).ℰ_O r, ⊤)),
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift (mkS7HodgeSheafODataTrue hg U 𝔫
          pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm)
          pkgHT.Q.hπ_over pkgHT.eℒ C q r s))
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s)
  hbdry_orb : ∀ (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (mkS7HodgeSheafODataTrue hg U 𝔫
      pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm).ℰ_O r, ⊤)),
    (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData (mkS7HodgeSheafODataTrue
        hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) E) hpos
        (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot
          H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm) E wTriv hwTriv) q r s).1
        (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (Quotient.out q_orb) :
        (levelCoverTrue U 𝔫).E.O') * TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s

end SiegelAndBridgeInputs

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
