module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitCocycleBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitComplexCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabRingBridge

/-!
# Stabilizer-Ring and Hodge-Cocycle Data on `levelCoverTrue`

## Hypothesis Bundles
1. `OrbitBorelStabData`: split affine-Borel `q`-expansion action of
   `Stab_{ker(orbitG0Proj)}((OC.chartOrb q).section_)` on `OC.chartOrb q` (closed & generic points).
2. `OrbitTrivComplexCompat`: for each orbit `q`, a cusp matrix `γ_q ∈ GL2Plus F` representing
   `(Quotient.out q).1`, its complex lift `η_unr` over `φO`, Borel-lift and `q`-series
   equivariance for `g_s ∈ Stab_G(sec_q)`, and complex `q`-expansion convergence of a pair of
   consecutive-weight (`k₀` and `k₀ + 1`) nonzero global sections of `H.ω^{⊗ k}`.
3. `S7StabCocycleBridgeInput`: bundles `φO`, `OC.cuspStepG = cuspStepG U 𝔫`, per-orbit
   `OrbitBorelStabData`, and per-orbit `(ι_orb, hι_orb, triv_orb, OrbitTrivComplexCompat)`.

## Key Exports
- All-`p` (including `p = 2`) stabilizer-ring characterization:
  `S7TateStabSuppData`, `mkS7TateStabSuppData`, `hstab_ring_cl_supp`, `hstab_ring_gen_supp`,
  `mkS7TateStabData`, `hstab_ring_cl`, `hstab_ring_gen`.
- Orbit-step trivialization transport and closed-point cocycle results:
  `transportTrivClFromOrbit`, `hcocycle_orbit_stab_wt1`, `hcocycle_dia_cl_of_orbit_stab`,
  `hcocycle_stab_cl_of_dia_cl`, `hcocycle_dia_cl`, `hcocycle_stab_cl`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section Facade

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Combined upstream input bundle for Track G3 on `mkTrueSetup P p 𝔫`. -/
structure S7StabCocycleBridgeInput (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q)) :
    Type 1 where
  φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ
  hstep : OC.cuspStepG = cuspStepG (mkTrueSetup P p 𝔫) 𝔫
  hL_ne : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).L ≠ ⊥
  hU_fin : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).U.FiniteIndex
  stab : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    OrbitBorelStabData (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO
  ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (formalPuncturedCusp
      (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
    (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫)
      pkgHT.m pkgHT.hm).U'.toScheme
  hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    ι_orb q ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
        ((orbitEmbeddedBundle OC B_orb q).e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.presheaf.stalk
            (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c)
            _))) ≫
      (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.fromSpecStalk
        (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c
  triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (InvertibleSheaf.pullback (ι_orb q)).obj
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫)
        pkgHT.m pkgHT.hm).ω ≅ InvertibleSheaf.trivial _
  compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    OrbitTrivComplexCompat hg P p 𝔫 pkgHT OC B_orb φO q
      (hL_ne q) (hU_fin q) (ι_orb q) (hι_orb q) (triv_orb q)

/-- End-to-end closed-point diamond cocycle matching `S7TateCocycleProp.hcocycle_dia_cl`. -/
theorem hcocycle_dia_cl {hg : 2 ≤ Module.finrank ℚ F}
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫)}
    {OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q}
    {B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q)}
    (I : S7StabCocycleBridgeInput hg P p 𝔫 pkgHT OC B_orb)
    (C : S7TateCoreCtx hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) pkgHT OC
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm))
    (he_cl : C.e_cl = fun c ↦ (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl)
    (htriv_cl : ∀ c : CuspPUnramFin p 𝔫,
      C.triv_cl c = transportTrivClFromOrbit OC I.ι_orb I.triv_orb C.ι_cl
        (fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (I.ι_orb ⟦c₀⟧) (I.hι_orb ⟦c₀⟧)
          (C.ι_cl c₀) (congrFun he_cl c₀ ▸ C.hι_cl c₀)) c)
    (hpos : HPosProp F p 𝔫)
    (r : Fin (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm).m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hg_dia : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g) =
      rayClassMk (narrowRayModulus 𝔫) 𝔞)
    (hsec_g : (OC.chart c).section_ ≫
        ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart (cuspDiaAct p 𝔞 c)).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
          (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm).linω
        (2 * r.1 + 1) g (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c))
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c))) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι
          (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
            (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm)
          g (cuspClosedPt_act_eq OC hsec_g) (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) hconst (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c))
          (C.hι_cl c) (C.hι_cl (cuspDiaAct p 𝔞 c)))
        (C.triv_cl c) (C.triv_cl (cuspDiaAct p 𝔞 c))) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)) := by
  cases C with
  | mk _ _ e_cl _ ι_cl hι_cl _ _ triv_cl _ =>
    dsimp only at he_cl htriv_cl hconst ⊢
    subst he_cl
    rw [htriv_cl c, htriv_cl (cuspDiaAct p 𝔞 c)]
    have h := hcocycle_dia_cl_of_orbit_stab OC I.hstep B_orb I.ι_orb I.hι_orb I.triv_orb
      ι_cl hι_cl hpos
      (fun q g_s hfix_q hconst_s ↦ hcocycle_orbit_stab_wt1 (I.compat q) hpos g_s hfix_q hconst_s)
      (2 * r.1 + 1) 𝔞 c g hg_dia hsec_g hconst
    have hcast : ((2 * r.1 + 1 : ℕ) : ℤ) = (2 * r.1 + 1 : ℤ) := by push_cast; rfl
    exact h.trans (by rw [hcast])

/-- End-to-end closed-point stabilizer cocycle matching `S7TateCocycleProp.hcocycle_stab_cl`. -/
theorem hcocycle_stab_cl {hg : 2 ≤ Module.finrank ℚ F}
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫)}
    {OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q}
    {B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q)}
    (I : S7StabCocycleBridgeInput hg P p 𝔫 pkgHT OC B_orb)
    (C : S7TateCoreCtx hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) pkgHT OC
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm))
    (he_cl : C.e_cl = fun c ↦ (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl)
    (htriv_cl : ∀ c : CuspPUnramFin p 𝔫,
      C.triv_cl c = transportTrivClFromOrbit OC I.ι_orb I.triv_orb C.ι_cl
        (fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (I.ι_orb ⟦c₀⟧) (I.hι_orb ⟦c₀⟧)
          (C.ι_cl c₀) (congrFun he_cl c₀ ▸ C.hι_cl c₀)) c)
    (hpos : HPosProp F p 𝔫)
    (r : Fin (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm).m)
    (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).H₁)
    (hfix : (OC.chart c).section_ ≫
        ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom =
      (OC.chart c).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hfix) (C.e_cl c) (C.e_cl c) x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
          (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm).linω
        (2 * r.1 + 1) h.1 (C.ι_cl c) (C.ι_cl c)
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hfix) (C.e_cl c) (C.e_cl c)) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι
          (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
            (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm)
          h.1 (cuspClosedPt_act_eq OC hfix) (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (C.e_cl c) (C.e_cl c) hconst (C.ι_cl c) (C.ι_cl c) (C.hι_cl c) (C.hι_cl c))
        (C.triv_cl c) (C.triv_cl c)) = 1 :=
  hcocycle_stab_cl_of_dia_cl C hpos (hcocycle_dia_cl I C he_cl htriv_cl hpos) r c h hfix hconst

/-- Post-U2 `S7TateCocycleProp.hstab_ring_cl` directly from `hstab_ring_cl_supp`. -/
theorem hstab_ring_cl {hg : 2 ≤ Module.finrank ℚ F}
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : U.S.OUnr →+* ℂ)
    (SD : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      OrbitBorelStabData U 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO)
    (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O') :
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c
    let S := mkS7TateStabData OC B_orb φO SD
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) B_true.e_cl B_true.e_cl f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0) :=
  hstab_ring_cl_supp OC B_orb φO SD c f

/-- Post-U2 `S7TateCocycleProp.hstab_ring_gen` directly from `hstab_ring_gen_supp`. -/
theorem hstab_ring_gen {hg : 2 ≤ Module.finrank ℚ F}
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : U.S.OUnr →+* ℂ)
    (SD : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      OrbitBorelStabData U 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO)
    (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')) :
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c
    let S := mkS7TateStabData OC B_orb φO SD
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hfix) B_true.e_gen B_true.e_gen f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0) :=
  hstab_ring_gen_supp OC B_orb φO SD c f

end Facade

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
