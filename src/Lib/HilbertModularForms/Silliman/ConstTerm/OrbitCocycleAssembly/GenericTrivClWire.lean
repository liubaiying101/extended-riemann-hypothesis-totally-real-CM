module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.TateAndAnalyticGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.AutRingCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.CocyclePullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PullbackTrivAlong
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PuncturedGenToClosed

/-!
# Generic-Point Trivialization and Cocycle Reduction for Arbitrary `(hbdry_c, triv_cl)`

Establishes generic-point trivialization (`triv_gen_of_trivCl`), constant-term compatibility
(`hconst_cl_gen_of_trivCl`), and generic stabilizer/diamond cocycles (`hcocycle_stab_gen_of_cl_of_trivCl`,
`hcocycle_dia_gen_of_cl_of_trivCl`) parameterized on `(hbdry_c, triv_cl)` rather than
`OPT : S7OptionCBridgeData`, so orbit-transported `triv_cl` applies directly.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section GenericTrivClWire

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
  {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
  {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
  (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
    ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
  (triv_cl : ∀ c : CuspPUnramFin p 𝔫,
    let _ := hU_fin c
    (InvertibleSheaf.pullback
      ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_c c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)

/-- Generic-point formal Hodge trivialization obtained by pulling back `triv_cl c` along
`puncturedGenericToClosed`. -/
def triv_gen_of_trivCl (c : CuspPUnramFin p 𝔫) :
    (InvertibleSheaf.pullback
      ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_η_of_trueCover OC c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _ :=
  let _ := hU_fin c
  pullbackTrivAlong (puncturedGenericToClosed hg (OC.chart c) (hL_ne c))
    ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c))
    ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫) (hbdry_η_of_trueCover OC c))
    (puncturedGenericToClosed_comp_mor hg (OC.chart c) (hL_ne c) (B_true c)
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c) (hbdry_η_of_trueCover OC c))
    (triv_cl c)

/-- Unconditional proof of `S7TateCocycleProp.hconst_cl_gen` for
`toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl (triv_gen_of_trivCl hbdry_c triv_cl)`. -/
theorem hconst_cl_gen_of_trivCl
    (r : Fin (hodgeOfPkg pkgHT).m) (c : CuspPUnramFin p 𝔫)
    (W : (levelCoverTrue U 𝔫).Y'.Opens)
    (hsecW : Set.range (OC.chart c).section_.base ⊆ (W : Set (levelCoverTrue U 𝔫).Y'))
    (s : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω (2 * r.1 + 1)).obj,
      (hodgeOfPkg pkgHT).U'.ι ⁻¹ᵁ W)) :
    let H := hodgeOfPkg pkgHT
    let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
      (triv_gen_of_trivCl hbdry_c triv_cl)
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
        (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' s_cl) := by
  let _ := hU_fin c
  let H := hodgeOfPkg pkgHT
  let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
    (triv_gen_of_trivCl hbdry_c triv_cl)
  let p_c := puncturedGenericToClosed hg (OC.chart c) (hL_ne c)
  have hp_c : p_c ≫ C.ι_cl c = C.ι_gen c :=
    puncturedGenericToClosed_comp_mor hg (OC.chart c) (hL_ne c) (B_true c)
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c) (hbdry_η_of_trueCover OC c)
  have hsec_eq := pullCuspSection_pullbackTrivAlong H
    (hsecW ⟨closedPoint (levelCoverTrue U 𝔫).E.O', (OC.chart c).section_closedPoint⟩)
    (hsecW ⟨genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')), rfl⟩)
    (C.e_cl c) (C.e_gen c) (C.ι_cl c) (C.ι_gen c) (C.hι_cl c) (C.hι_gen c)
    p_c hp_c (C.triv_cl c) (2 * r.1 + 1) s
  have hser_eq :
      pullCuspFormalSeries H hg (C.hU_fin c) (C.hL_ne c)
        (FractionRing (levelCoverTrue U 𝔫).E.O') isIntegrallyClosed_formalRingQ0Lat_of_field
        (hsecW ⟨genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')), rfl⟩)
        (C.e_gen c) (C.ι_gen c) (C.hι_gen c) (C.triv_gen c) (2 * r.1 + 1) s =
      (OC.chart c).iotaT (pullCuspFormalSeries H hg (C.hU_fin c) (C.hL_ne c)
        (levelCoverTrue U 𝔫).E.O' isIntegrallyClosed_formalRingQ0Lat_of_dvr
        (hsecW ⟨closedPoint (levelCoverTrue U 𝔫).E.O', (OC.chart c).section_closedPoint⟩)
        (C.e_cl c) (C.ι_cl c) (C.hι_cl c) (C.triv_cl c) (2 * r.1 + 1) s) := by
    dsimp only [pullCuspFormalSeries]
    rw [show C.triv_gen c = pullbackTrivAlong p_c (C.ι_cl c) (C.ι_gen c) hp_c (C.triv_cl c) from rfl,
      hsec_eq]
    exact hartogs_puncturedGenericToClosed_appTop hg (OC.chart c) (hL_ne c) _
  exact (congrArg (FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O'))
    hser_eq).trans (constCoeffHom_iotaT (OC.chart c) _)

private lemma cocycle_gen_eq_appTop_cl_of_trivCl
    (k : ℕ) {c₁ c₂ : CuspPUnramFin p 𝔫} (g : (levelCoverTrue U 𝔫).G)
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_)
    (hconst_gen : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hsec) (B_true c₁).e_gen (B_true c₂).e_gen x) =
      FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x) :
    let _ := hU_fin c₁
    let H := hodgeOfPkg pkgHT
    let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
      (triv_gen_of_trivCl hbdry_c triv_cl)
    let hconst_cl := chart_constCoeff_aut_of_bundle (OC.chart c₁) (OC.chart c₂)
      (B_true c₁) (B_true c₂) ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom hsec
      (cuspClosedPt_act_eq OC hsec)
    let τ_cl := formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hsec) (C.e_cl c₁) (C.e_cl c₂)) hconst_cl
    let τ_gen := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O')
      (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspGenericPt_act_eq OC hsec) (C.e_gen c₁) (C.e_gen c₂)) hconst_gen
    evalUnitEndTop (formalCuspCocycleEnd H.linω k g (C.ι_gen c₁) (C.ι_gen c₂) τ_gen
      (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspGenericPt_act_eq OC hsec)
        (FractionRing (levelCoverTrue U 𝔫).E.O') (C.e_gen c₁) (C.e_gen c₂) hconst_gen
        (C.ι_gen c₁) (C.ι_gen c₂) (C.hι_gen c₁) (C.hι_gen c₂))
      (C.triv_gen c₁) (C.triv_gen c₂)) =
    (puncturedGenericToClosed hg (OC.chart c₁) (hL_ne c₁)).appTop
      (evalUnitEndTop (formalCuspCocycleEnd H.linω k g (C.ι_cl c₁) (C.ι_cl c₂) τ_cl
        (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspClosedPt_act_eq OC hsec)
          (levelCoverTrue U 𝔫).E.O' (C.e_cl c₁) (C.e_cl c₂) hconst_cl
          (C.ι_cl c₁) (C.ι_cl c₂) (C.hι_cl c₁) (C.hι_cl c₂))
        (C.triv_cl c₁) (C.triv_cl c₂))) := by
  let _ := hU_fin c₁
  let _ := hU_fin c₂
  let H := hodgeOfPkg pkgHT
  let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
    (triv_gen_of_trivCl hbdry_c triv_cl)
  let p₁ := puncturedGenericToClosed hg (OC.chart c₁) (hL_ne c₁)
  let p₂ := puncturedGenericToClosed hg (OC.chart c₂) (hL_ne c₂)
  have hp₁ : p₁ ≫ C.ι_cl c₁ = C.ι_gen c₁ :=
    puncturedGenericToClosed_comp_mor hg (OC.chart c₁) (hL_ne c₁) (B_true c₁)
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c₁) (hbdry_η_of_trueCover OC c₁)
  have hp₂ : p₂ ≫ C.ι_cl c₂ = C.ι_gen c₂ :=
    puncturedGenericToClosed_comp_mor hg (OC.chart c₂) (hL_ne c₂) (B_true c₂)
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c₂) (hbdry_η_of_trueCover OC c₂)
  let hconst_cl := chart_constCoeff_aut_of_bundle (OC.chart c₁) (OC.chart c₂)
    (B_true c₁) (B_true c₂) ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom hsec
    (cuspClosedPt_act_eq OC hsec)
  have hsq := puncturedGenericToClosed_comm_aut hg (OC.chart c₁) (OC.chart c₂)
    (hL_ne c₁) (hL_ne c₂) (B_true c₁) (B_true c₂) ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
    hsec (cuspClosedPt_act_eq OC hsec) (cuspGenericPt_act_eq OC hsec) hconst_cl hconst_gen
  exact evalUnitEndTop_formalCuspCocycleEnd_pullback H.linω k g
    (C.ι_cl c₁) (C.ι_cl c₂) (C.ι_gen c₁) (C.ι_gen c₂) p₁ p₂ hp₁ hp₂ _ _ hsq _ _
    (C.triv_cl c₁) (C.triv_cl c₂)

/-- Deduces `S7TateCocycleProp.hcocycle_stab_gen` from `S7TateCocycleProp.hcocycle_stab_cl` for
`toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl (triv_gen_of_trivCl hbdry_c triv_cl)`. -/
theorem hcocycle_stab_gen_of_cl_of_trivCl
    (hcl :
      let H := hodgeOfPkg pkgHT
      let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
        (triv_gen_of_trivCl hbdry_c triv_cl)
      HPosProp F p 𝔫 →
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
          (C.triv_cl c) (C.triv_cl c)) = 1)
    (hpos : HPosProp F p 𝔫) (r : Fin (hodgeOfPkg pkgHT).m)
    (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
      (OC.chart c).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hfix) (B_true c).e_gen (B_true c).e_gen x) =
      FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x) :
    let H := hodgeOfPkg pkgHT
    let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
      (triv_gen_of_trivCl hbdry_c triv_cl)
    let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
      (cuspGenericPt_act_eq OC hfix) (C.e_gen c) (C.e_gen c)
    let τ := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O') σ_T hconst
    evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (C.ι_gen c) (C.ι_gen c) τ
      (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspGenericPt_act_eq OC hfix)
        (FractionRing (levelCoverTrue U 𝔫).E.O') (C.e_gen c) (C.e_gen c) hconst
        (C.ι_gen c) (C.ι_gen c) (C.hι_gen c) (C.hι_gen c))
      (C.triv_gen c) (C.triv_gen c)) = 1 := by
  let _ := hU_fin c
  have hconst_cl := chart_constCoeff_aut_of_bundle (OC.chart c) (OC.chart c) (B_true c) (B_true c)
    ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom hfix (cuspClosedPt_act_eq OC hfix)
  refine (cocycle_gen_eq_appTop_cl_of_trivCl hbdry_c triv_cl (2 * r.1 + 1) h.1 hfix hconst).trans ?_
  refine (congrArg (puncturedGenericToClosed hg (OC.chart c) (hL_ne c)).appTop
    (hcl hpos r c h hfix hconst_cl)).trans ?_
  exact map_one (puncturedGenericToClosed hg (OC.chart c) (hL_ne c)).appTop.hom

/-- Deduces `S7TateCocycleProp.hcocycle_dia_gen` from `S7TateCocycleProp.hcocycle_dia_cl` for
`toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl (triv_gen_of_trivCl hbdry_c triv_cl)`. -/
theorem hcocycle_dia_gen_of_cl_of_trivCl
    (hcl :
      let H := hodgeOfPkg pkgHT
      let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
        (triv_gen_of_trivCl hbdry_c triv_cl)
      HPosProp F p 𝔫 →
      ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
        (g : (levelCoverTrue U 𝔫).G)
        (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
          rayClassMk (narrowRayModulus 𝔫) 𝔞)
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
              (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)))
    (hpos : HPosProp F p 𝔫) (r : Fin (hodgeOfPkg pkgHT).m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue U 𝔫).G)
    (hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
      rayClassMk (narrowRayModulus 𝔫) 𝔞)
    (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart (cuspDiaAct p 𝔞 c)).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hsec_g) (B_true c).e_gen (B_true (cuspDiaAct p 𝔞 c)).e_gen x) =
      FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x) :
    let H := hodgeOfPkg pkgHT
    let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl
      (triv_gen_of_trivCl hbdry_c triv_cl)
    let c' := cuspDiaAct p 𝔞 c
    let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
      (cuspGenericPt_act_eq OC hsec_g) (C.e_gen c) (C.e_gen c')
    let τ := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O') σ_T hconst
    evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g (C.ι_gen c) (C.ι_gen c') τ
      (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspGenericPt_act_eq OC hsec_g)
        (FractionRing (levelCoverTrue U 𝔫).E.O') (C.e_gen c) (C.e_gen c') hconst
        (C.ι_gen c) (C.ι_gen c') (C.hι_gen c) (C.hι_gen c'))
      (C.triv_gen c) (C.triv_gen c')) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (algebraMap (levelCoverTrue U 𝔫).E.O' (FractionRing (levelCoverTrue U 𝔫).E.O')
            (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c))) := by
  let _ := hU_fin c
  have hconst_cl := chart_constCoeff_aut_of_bundle (OC.chart c) (OC.chart (cuspDiaAct p 𝔞 c))
    (B_true c) (B_true (cuspDiaAct p 𝔞 c)) ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom hsec_g
    (cuspClosedPt_act_eq OC hsec_g)
  refine (cocycle_gen_eq_appTop_cl_of_trivCl hbdry_c triv_cl (2 * r.1 + 1) g hsec_g hconst).trans ?_
  refine (congrArg (puncturedGenericToClosed hg (OC.chart c) (hL_ne c)).appTop
    (hcl hpos r 𝔞 c g hg_dia hsec_g hconst_cl)).trans ?_
  rw [puncturedGenericToClosed_appTop_globalRingHom hg (OC.chart c) (hL_ne c),
    (OC.chart c).iotaT_constHom]

end GenericTrivClWire

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
