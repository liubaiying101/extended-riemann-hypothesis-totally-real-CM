module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamNormalize
import Mathlib.Tactic.HaveI

/-!
# Convergence Data for `hconv_wt`

From the normalised convergence statement of `SeamNormalize` at the orbit representative
`Quotient.out q` and a global section `s` of weight `k` whose complex evaluation is nonzero at one
point, produces the hypothesis of `hasConvCuspSection_of_tateQExp_conv` (`OrbTrivTransport`).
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
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SeamConvWt

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The hypothesis of `hasConvCuspSection_of_tateQExp_conv` from normalised convergence and one
nonvanishing section. -/
theorem tateQExp_conv_data_of_normalized
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (D : ∀ c : CuspPUnramFin p 𝔫,
      FormalTateHodgeTriv (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω
        ((oc_unconditional P p 𝔫 hg hsqf).chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (hcodim : ∀ x ∉ formalPuncturedSpec ((oc_unconditional P p 𝔫 hg hsqf).chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'),
      2 ≤ Order.coheight x)
    (k : ℕ) (Θ : ℂ) (hΘ : Θ ≠ 0) (τs : HilbertHalfSpace F)
    (s : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤))
    (hs : evalViaTriv₁
      (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
        (compQ (mkPrimeToPCuspPackage p 𝔫) q)
        (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO τs)
      (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q τs) k s ≠ 0)
    (hN :
      let OC := oc_unconditional P p 𝔫 hg hsqf
      let I' := orbitIn_unconditional P p 𝔫 hg hsqf
      letI := hU_fin_of_orbitChart OC I'.hU_fin_orb (Quotient.out q)
      letI : IsDomain (OC.chart (Quotient.out q)).T := isDomain_formalRingQ0Lat
      letI : IsNoetherianRing (OC.chart (Quotient.out q)).T :=
        isNoetherianRing_formalRingQ0Lat_of_ne_bot hg
          (hL_ne_of_orbitChart OC I'.hL_ne_orb (Quotient.out q)) _
      letI : IsIntegrallyClosed (OC.chart (Quotient.out q)).T :=
        isIntegrallyClosed_formalRingQ0Lat_of_dvr
      ∀ t : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤),
        IsConvergentQSeries
          (TateCuspData.mapFormalQSeries φO ((D (Quotient.out q)).tateQExp hcodim k ⊤ le_top t).1.1)
          (fun τ ↦ Θ ^ k *
            evalViaTriv₁
              (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
                (compQ (mkPrimeToPCuspPackage p 𝔫) q)
                (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO τ)
              (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q τ) k t)) :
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
            (linSectionsAct (H.linω.tensorPow k) g_s s)) := by
  intro U pkg pkgHT H I' OC η t₁
  refine ⟨Θ ^ k, s, fun h0 ↦ hs ?_, hN s, fun g_s ↦ hN _⟩
  have h := hN s
  rw [h0] at h
  have hz : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (0 : (OC.chart (Quotient.out q)).T).1.1) 0 := by
    change IsConvergentQSeries (TateCuspData.mapFormalQSeries φO
      (0 : FormalQSeries F (OC.chart (Quotient.out q)).M_hi (mkTrueSetup P p 𝔫).S.OUnr)) 0
    rw [map_zero]
    exact isConvergentQSeries_zero
  have h2 := (h τs).2.unique (hz τs).2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero k hΘ)

end SeamConvWt

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
