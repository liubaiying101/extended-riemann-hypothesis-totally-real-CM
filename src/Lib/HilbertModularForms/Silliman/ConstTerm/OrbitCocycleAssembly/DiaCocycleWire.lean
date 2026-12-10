module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.OrbitCocycleWire
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitCocycleBridge

/-!
# All-Cusp Closed-Point Diamond Cocycle Transport

Transports `hcocycle_orbit_stab_wt1_unconditional` across `transportTrivClOfCtx` to prove
`S7TateCocycleProp.hcocycle_dia_cl` (`hcocycle_dia_cl_unconditional`) on
`orbitIn_unconditional` + `siegelIn_unconditional`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section DiaCocycleWire

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma hcocycle_dia_cl_of_wt1
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F}
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫)}
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (hstep : OC.cuspStepG = cuspStepG (mkTrueSetup P p 𝔫) 𝔫)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (ι_orb : ∀ q, (formalPuncturedCusp (embOrbChartOf OC q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg pkgHT).U'.toScheme)
    (hι_orb : ∀ q, orbIotaCompat OC B_orb q (ι_orb q))
    (triv_orb : ∀ q, (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg pkgHT).ω ≅
      InvertibleSheaf.trivial _)
    (C : S7TateCoreCtx hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) pkgHT
      OC (hodgeOfPkg pkgHT))
    (he_cl : C.e_cl = fun c ↦ (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl)
    (htriv_cl : ∀ c, C.triv_cl c = transportTrivClOfCtx OC B_orb ι_orb hι_orb triv_orb C he_cl c)
    (hpos : HPosProp F p 𝔫)
    (hwt1 : ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (g_s : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
      (hfix_q : (embOrbChartOf OC q).section_ ≫
          ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom =
        (embOrbChartOf OC q).section_)
      (hconst_s : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
        (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom
          (orbClosedPt_act_eq _ hfix_q) (orbitEmbeddedBundle OC B_orb q).e_cl
          (orbitEmbeddedBundle OC B_orb q).e_cl x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x),
      evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω 1 g_s (ι_orb q) (ι_orb q)
          (formalPuncturedCuspIsoOfRingEquiv _ _ hconst_s)
          (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g_s (orbClosedPt_act_eq _ hfix_q)
            _ _ _ hconst_s (ι_orb q) (ι_orb q) (hι_orb q) (hι_orb q)) (triv_orb q) (triv_orb q)) =
        puncturedCuspGlobalRingHom _ _ (FormalRingQ0Lat.constHom _
          (cuspDiaRaySign p 1 ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s))
            (Quotient.out q))))
    (r : Fin (hodgeOfPkg pkgHT).m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (c : CuspPUnramFin p 𝔫) (g : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hg_dia : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g) =
      rayClassMk (narrowRayModulus 𝔫) 𝔞)
    (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart (cuspDiaAct p 𝔞 c)).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω (2 * r.1 + 1) g
        (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c))
        (formalPuncturedCuspIsoOfRingEquiv _ _ hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g (cuspClosedPt_act_eq OC hsec_g)
          _ _ _ hconst (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c)) (C.hι_cl c)
          (C.hι_cl (cuspDiaAct p 𝔞 c))) (C.triv_cl c) (C.triv_cl (cuspDiaAct p 𝔞 c))) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom _ (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)) := by
  cases C with
  | mk _ _ e_cl _ ι_cl hι_cl _ _ triv_cl _ =>
    dsimp only [transportTrivClOfCtx] at he_cl htriv_cl hconst ⊢; subst he_cl
    rw [htriv_cl c, htriv_cl (cuspDiaAct p 𝔞 c)]
    have h := hcocycle_dia_cl_of_orbit_stab OC hstep B_orb ι_orb hι_orb triv_orb ι_cl hι_cl hpos
      hwt1 (2 * r.1 + 1) 𝔞 c g hg_dia hsec_g hconst
    exact h.trans (by rw [show ((2 * r.1 + 1 : ℕ) : ℤ) = (2 * r.1 + 1 : ℤ) by
      simp [Nat.cast_add, Nat.cast_mul]])

/-- All-cusp closed-point diamond cocycle matching `S7TateCocycleProp.hcocycle_dia_cl` for
`transportTrivClFromOrbit` on `orbitIn_unconditional` + `siegelIn_unconditional`. -/
theorem hcocycle_dia_cl_unconditional
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (formalPuncturedCusp
        (embOrbChartOf (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)) q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg pkgHT).U'.toScheme)
    (hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      orbIotaCompat
        (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q (ι_orb q))
    (triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
    (k₀ : Quotient (cuspDiaSetoid p 𝔫) → ℕ)
    (hconv : ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (k : ℕ), (k = k₀ q ∨ k = k₀ q + 1) →
      hasConvCuspSection (hodgeOfPkg pkgHT) hg
        (embOrbChartOf (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)) q)
        (orbitEmbeddedBundle
          (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
            (orbitIn_unconditional P p 𝔫 hg hsqf))
          (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q)
        ((orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb q)
        ((orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb q)
        (ι_orb q) (hι_orb q) (triv_orb q) (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
        (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
          (compQ (mkPrimeToPCuspPackage p 𝔫) q)
          (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO)
        (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q) k)
    (C : S7TateCoreCtx hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) pkgHT
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
      (hodgeOfPkg pkgHT))
    (he_cl : C.e_cl = fun c ↦ (completedStalkHFracBundle_trueCover_of_orbit
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
      (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb c).e_cl)
    (htriv_cl : ∀ c : CuspPUnramFin p 𝔫,
      C.triv_cl c = transportTrivClOfCtx
        (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb ι_orb hι_orb triv_orb C he_cl c)
    (hpos : HPosProp F p 𝔫) (r : Fin (hodgeOfPkg pkgHT).m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hg_dia : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g) =
      rayClassMk (narrowRayModulus 𝔫) 𝔞)
    (hsec_g : ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).section_ ≫
        ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom =
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
        (orbitIn_unconditional P p 𝔫 hg hsqf)).chart (cuspDiaAct p 𝔞 c)).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq _ hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω (2 * r.1 + 1) g
        (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c))
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' _ hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g (cuspClosedPt_act_eq _ hsec_g)
          (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c))
          hconst (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c)) (C.hι_cl c) (C.hι_cl (cuspDiaAct p 𝔞 c)))
        (C.triv_cl c) (C.triv_cl (cuspDiaAct p 𝔞 c))) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)) :=
  hcocycle_dia_cl_of_wt1
    (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf)) rfl
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb ι_orb hι_orb triv_orb C he_cl htriv_cl hpos
    (fun q g_s hfix_q hconst_s ↦ hcocycle_orbit_stab_wt1_unconditional P p 𝔫 hg hsqf pkgHT
      φO hφO q (ι_orb q) (hι_orb q) (triv_orb q) (k₀ q) (hconv q) hpos g_s hfix_q hconst_s)
    r 𝔞 c g hg_dia hsec_g hconst

end DiaCocycleWire

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
