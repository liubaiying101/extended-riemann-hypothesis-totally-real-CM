module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.FormalTrivEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.OrbTrivTransportAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.BdryOrbCoreTrivCl
import Mathlib.Tactic.HaveI

/-!
# Orbit Trivialization Transport and Representative Evaluation

Transports a cusp-indexed `FormalTateHodgeTriv` family `D` along `ι_cl` into:
1. `trivOrbOfCusp`: per-orbit trivialization `triv_orb` along `ι_orb_unconditional`.
2. `hasConvCuspSection_of_tateQExp_conv`: converts formal `tateQExp` convergence at `Quotient.out q`
   into `hasConvCuspSection` at `(q, k)` matching `PreAssemblyConvWtProp`.
3. `tateTrivOfOrbit_tateQExp_out_eq` & `tateTrivOfOrbit_constTerm_out_eq`: shows that under
   `HPosProp F p 𝔫`, `tateTrivOfOrbit` recovers `(D (Quotient.out q)).tateQExp` and its constant
   term at every orbit representative `Quotient.out q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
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
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section OrbTrivTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **(T0)** Per-orbit weight-1 trivialization along `ι_orb_unconditional`, extracted from a
cusp-indexed `FormalTateHodgeTriv` family `D` at `Quotient.out q`. -/
def trivOrbOfCusp {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (D : ∀ c : CuspPUnramFin p 𝔫,
      FormalTateHodgeTriv (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω
        ((oc_unconditional P p 𝔫 hg hsqf).chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))
    (hD : ∀ c : CuspPUnramFin p 𝔫,
      letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
        isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
      let OC := oc_unconditional P p 𝔫 hg hsqf
      letI := hU_fin_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb c
      (D c).ι = (bTrue_unconditional P p 𝔫 hg hsqf c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q c))
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    (InvertibleSheaf.pullback (ι_orb_unconditional P p 𝔫 hg hsqf q)).obj
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅ InvertibleSheaf.trivial _ :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  trivOrbOfCusp_abs
    (pkgHT := pkgHT_unconditional P p 𝔫 hg)
    (OC := oc_unconditional P p 𝔫 hg hsqf)
    (B_orb := (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb)
    (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb
    (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb
    (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
    rfl (ι_orb_unconditional P p 𝔫 hg hsqf) (hι_orb_unconditional P p 𝔫 hg hsqf) D hD q

/-- **(T-conv)** Converts formal `tateQExp` convergence at `Quotient.out q` into
`hasConvCuspSection` at `(q, k)` (exact body of `PreAssemblyConvWtProp` with
`triv_orb := trivOrbOfCusp D hD`). -/
theorem hasConvCuspSection_of_tateQExp_conv
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (D : ∀ c : CuspPUnramFin p 𝔫,
      FormalTateHodgeTriv (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω
        ((oc_unconditional P p 𝔫 hg hsqf).chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))
    (hD : ∀ c : CuspPUnramFin p 𝔫,
      letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
        isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
      let OC := oc_unconditional P p 𝔫 hg hsqf
      letI := hU_fin_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb c
      (D c).ι = (bTrue_unconditional P p 𝔫 hg hsqf c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q c))
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (hcodim : ∀ x ∉ formalPuncturedSpec ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'),
      2 ≤ Order.coheight x)
    (k : ℕ)
    (hconv :
      let U := mkTrueSetup P p 𝔫
      let pkg := mkPrimeToPCuspPackage p 𝔫
      let pkgHT := pkgHT_unconditional P p 𝔫 hg
      let H := hodgeOfPkg pkgHT
      let I' := orbitIn_unconditional P p 𝔫 hg hsqf
      let OC := oc_unconditional P p 𝔫 hg hsqf
      letI := hU_fin_of_orbitChart OC I'.hU_fin_orb (Quotient.out q)
      letI : IsDomain (OC.chart (Quotient.out q)).T := isDomain_formalRingQ0Lat
      letI : IsNoetherianRing (OC.chart (Quotient.out q)).T :=
        isNoetherianRing_formalRingQ0Lat_of_ne_bot hg
          (hL_ne_of_orbitChart OC I'.hL_ne_orb (Quotient.out q)) _
      letI : IsIntegrallyClosed (OC.chart (Quotient.out q)).T :=
        isIntegrallyClosed_formalRingQ0Lat_of_dvr
      let η := η_unr_unconditional P p 𝔫 (orbIdx pkg q) (compQ pkg q)
        (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO
      let t₁ := orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q
      ∃ (C_k : ℂ) (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)),
        (D (Quotient.out q)).tateQExp hcodim k ⊤ le_top s ≠ 0 ∧
        IsConvergentQSeries
          (TateCuspData.mapFormalQSeries φO
            ((D (Quotient.out q)).tateQExp hcodim k ⊤ le_top s).1.1)
          (fun τ ↦ C_k * evalViaTriv₁ (η τ) (t₁ τ) k s) ∧
        ∀ g_s : (levelCoverTrue U 𝔫).G,
          IsConvergentQSeries
            (TateCuspData.mapFormalQSeries φO
              ((D (Quotient.out q)).tateQExp hcodim k ⊤ le_top
                (linSectionsAct (H.linω.tensorPow k) g_s s)).1.1)
            (fun τ ↦ C_k * evalViaTriv₁ (η τ) (t₁ τ) k
              (linSectionsAct (H.linω.tensorPow k) g_s s))) :
    hasConvCuspSection (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)) hg
      (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q)
      (orbitEmbeddedBundle (oc_unconditional P p 𝔫 hg hsqf)
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb q)
      (ι_orb_unconditional P p 𝔫 hg hsqf q) (hι_orb_unconditional P p 𝔫 hg hsqf q)
      (trivOrbOfCusp D hD q)
      (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
      (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
        (compQ (mkPrimeToPCuspPackage p 𝔫) q)
        (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO)
      (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q) k :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  hasConvCuspSection_of_tateQExp_conv_abs
    (pkgHT := pkgHT_unconditional P p 𝔫 hg)
    (OC := oc_unconditional P p 𝔫 hg hsqf)
    (B_orb := (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb)
    (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb
    (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb
    (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
    rfl (ι_orb_unconditional P p 𝔫 hg hsqf) (hι_orb_unconditional P p 𝔫 hg hsqf) D hD q
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      (compQ (mkPrimeToPCuspPackage p 𝔫) q)
      (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO)
    (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q) hcodim k hconv

/-- **(T-raw)** Under `HPosProp F p 𝔫`, the `tateQExp` of `tateTrivOfOrbit` built from
`trivOrbOfCusp D hD` equals `(D (Quotient.out q)).tateQExp` at every orbit representative
`Quotient.out q`. -/
theorem tateTrivOfOrbit_tateQExp_out_eq
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (D : ∀ c : CuspPUnramFin p 𝔫,
      FormalTateHodgeTriv (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω
        ((oc_unconditional P p 𝔫 hg hsqf).chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))
    (hD : ∀ c : CuspPUnramFin p 𝔫,
      letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
        isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
      let OC := oc_unconditional P p 𝔫 hg hsqf
      letI := hU_fin_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb c
      (D c).ι = (bTrue_unconditional P p 𝔫 hg hsqf c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q c))
    (hpos : HPosProp F p 𝔫) (q : Quotient (cuspDiaSetoid p 𝔫))
    (hcodim : ∀ x ∉ formalPuncturedSpec ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'),
      2 ≤ Order.coheight x)
    (k : ℕ) (t : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤)) :
    let TT' := tateTrivOfOrbit P p 𝔫 hg hsqf
      (ι_orb_unconditional P p 𝔫 hg hsqf) (hι_orb_unconditional P p 𝔫 hg hsqf) (trivOrbOfCusp D hD)
    letI : IsDomain ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T :=
      isDomain_formalRingQ0Lat
    letI : IsNoetherianRing ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T :=
      TT'.instNoethT (Quotient.out q)
    letI : IsIntegrallyClosed ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T :=
      TT'.instICT (Quotient.out q)
    (TT'.trivHodge (Quotient.out q)).tateQExp (TT'.hcodim (Quotient.out q)) k ⊤ le_top t =
      (D (Quotient.out q)).tateQExp hcodim k ⊤ le_top t :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  tateTrivOfOrbit_tateQExp_out_eq_abs
    (pkgHT := pkgHT_unconditional P p 𝔫 hg)
    (OC := oc_unconditional P p 𝔫 hg hsqf)
    (B_orb := (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb)
    (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb
    (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb
    (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
    rfl (ι_orb_unconditional P p 𝔫 hg hsqf) (hι_orb_unconditional P p 𝔫 hg hsqf) D hD hpos q
    hcodim k t

private lemma tateQExp_eq_of_eq_k {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
    {I : Ideal T} (D : FormalTateHodgeTriv ω T I)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (t₁ : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (t₂ : Γ((TauCeti.tensorPow ω k₂).obj, ⊤))
    (ht : HEq t₁ t₂) :
    D.tateQExp hcodim k₁ ⊤ le_top t₁ = D.tateQExp hcodim k₂ ⊤ le_top t₂ := by
  subst hk; cases ht; rfl

private lemma constTerm_eq_of_tateQExp_eq
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC) (c : CuspPUnramFin p 𝔫)
    (Dc : FormalTateHodgeTriv (hodgeOfPkg pkgHT).ω (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'))
    (hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x)
    (hqexp : ∀ (k : ℕ) (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)),
      letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
      letI : IsNoetherianRing (OC.chart c).T := TT.instNoethT c
      letI : IsIntegrallyClosed (OC.chart c).T := TT.instICT c
      (TT.trivHodge c).tateQExp (TT.hcodim c) k ⊤ le_top t = Dc.tateQExp hcodim k ⊤ le_top t)
    (q' : ℕ) (r : Fin pkgHT.m)
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q').obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤)) :
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart c).T := TT.instNoethT c
    letI : IsIntegrallyClosed (OC.chart c).T := TT.instICT c
    TT.tateConstTermLiftLinear q' r c s =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (Dc.tateQExp hcodim (2 * (pkgHT.m * q' + r.1) + 1) ⊤ le_top
          (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q' r s)) := by
  let _ : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c).T := TT.instNoethT c
  let _ : IsIntegrallyClosed (OC.chart c).T := TT.instICT c
  have h1 := tateConstTermLiftLinear_apply_trivCl TT q' r c s
  have h2 : formalPuncturedTopEquiv (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (TT.hcodim c)
        ((TT.trivHodge c).trivSections (2 * (TT.hodge.m * q' + r.1) + 1) ⊤ le_top
          (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q' r s)) =
      (TT.trivHodge c).tateQExp (TT.hcodim c) (2 * (TT.hodge.m * q' + r.1) + 1) ⊤ le_top
        (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q' r s) := rfl
  have h3 := tateQExp_eq_of_eq_k (TT.trivHodge c) (TT.hcodim c)
    (show 2 * (TT.hodge.m * q' + r.1) + 1 = 2 * (pkgHT.m * q' + r.1) + 1 from rfl)
    (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q' r s)
    (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q' r s) HEq.rfl
  have h4 := hqexp (2 * (pkgHT.m * q' + r.1) + 1)
    (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q' r s)
  exact h1.trans (congrArg (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O')
    (h2.trans (h3.trans h4)))

/-- **(T-raw corollary)** Constant-term evaluation of `tateTrivOfOrbit` at `Quotient.out q`
matches `FormalRingQ0Lat.constCoeffHom` applied to `(D (Quotient.out q)).tateQExp`. -/
theorem tateTrivOfOrbit_constTerm_out_eq
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (D : ∀ c : CuspPUnramFin p 𝔫,
      FormalTateHodgeTriv (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω
        ((oc_unconditional P p 𝔫 hg hsqf).chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))
    (hD : ∀ c : CuspPUnramFin p 𝔫,
      letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
        isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
      let OC := oc_unconditional P p 𝔫 hg hsqf
      letI := hU_fin_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb c
      (D c).ι = (bTrue_unconditional P p 𝔫 hg hsqf c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q c))
    (hpos : HPosProp F p 𝔫) (q' : ℕ) (r : Fin (pkgHT_unconditional P p 𝔫 hg).m)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (hcodim : ∀ x ∉ formalPuncturedSpec ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'),
      2 ≤ Order.coheight x)
    (s : Γ((TauCeti.tensorPow (pkgHT_unconditional P p 𝔫 hg).Q.toPow.toQuot.ℒ_even q').obj ⊗
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ℰ_O r, ⊤)) :
    let TT' := tateTrivOfOrbit P p 𝔫 hg hsqf
      (ι_orb_unconditional P p 𝔫 hg hsqf) (hι_orb_unconditional P p 𝔫 hg hsqf) (trivOrbOfCusp D hD)
    letI : IsDomain ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T :=
      isDomain_formalRingQ0Lat
    letI : IsNoetherianRing ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T :=
      TT'.instNoethT (Quotient.out q)
    letI : IsIntegrallyClosed ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T :=
      TT'.instICT (Quotient.out q)
    TT'.tateConstTermLiftLinear q' r (Quotient.out q) s =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
        ((D (Quotient.out q)).tateQExp hcodim
          (2 * ((pkgHT_unconditional P p 𝔫 hg).m * q' + r.1) + 1) ⊤ le_top
          (liftSectionToHodgePowO (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg))
            (pkgHT_unconditional P p 𝔫 hg).Q.hπ_over (pkgHT_unconditional P p 𝔫 hg).eℒ q' r s)) :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  constTerm_eq_of_tateQExp_eq
    (tateTrivOfOrbit P p 𝔫 hg hsqf (ι_orb_unconditional P p 𝔫 hg hsqf)
      (hι_orb_unconditional P p 𝔫 hg hsqf) (trivOrbOfCusp D hD))
    (Quotient.out q) (D (Quotient.out q)) hcodim
    (fun k t ↦ tateTrivOfOrbit_tateQExp_out_eq D hD hpos q hcodim k t) q' r s

end OrbTrivTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
