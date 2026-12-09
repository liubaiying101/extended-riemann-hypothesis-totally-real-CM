module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCusp
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamFormalScale
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SeamTheta
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchUnconditional
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactNormRatioAux
import Mathlib.Tactic.HaveI

/-!
# Normalised Formal Tate Trivialization at a Cusp

For every cusp `c`, constructs `Dc : FormalTateHodgeTriv` along the closed-point punctured-cusp
morphism such that, when `cuspStepG U 𝔫 c = 1` and `⟦c⟧ = q`, the formal Tate `q`-expansions of
`Dc` converge to `Θ ^ k * evalViaTriv₁ (η_unr_unconditional …) (orbComplexTriv₁ …)` with
`Θ = seamTheta P pkg q (s_c q) b τ` (for every `τ`), where `b, u` realise the cusp match of
`exact_weight1_norm_ratio_unconditional`. `Dc` is the formal Tate trivialization
`NT.TT.trivHodge c` rescaled by the `p`-adic unit `s_tot · N(𝔞_j) · N(pkg.J q)`.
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

section SeamNormalize

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The uniform shift `cp.m_shift k` lies in the period ideal. -/
lemma m_shift_mem_periodIdeal {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g)
    (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    cp.m_shift k ∈ (periodIdeal P (orbitClass 𝔫 c₀ k.2) : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨y, hy, hyeq⟩ := FractionalIdeal.mem_singleton_mul.mp (cp.hm_shift k)
  rw [hyeq, ← nsmul_eq_mul]
  exact FractionalIdeal.mem_coeToSubmodule.mp (nsmul_mem (FractionalIdeal.mem_coeToSubmodule.mpr hy) _)

/-- **Normalised trivialization at a cusp.** -/
theorem exists_normalized_triv_at_cusp
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (s_c : Quotient (cuspDiaSetoid p 𝔫) → ℤˣ) (c : CuspPUnramFin p 𝔫) :
    letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
      isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
    let U := mkTrueSetup P p 𝔫
    let pkg := mkPrimeToPCuspPackage p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let OC := oc_unconditional P p 𝔫 hg hsqf
    let I' := orbitIn_unconditional P p 𝔫 hg hsqf
    letI := hU_fin_of_orbitChart OC I'.hU_fin_orb c
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart c).T :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg (hL_ne_of_orbitChart OC I'.hL_ne_orb c) _
    letI : IsIntegrallyClosed (OC.chart c).T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
    ∃ Dc : FormalTateHodgeTriv (hodgeOfPkg pkgHT).ω (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'),
      Dc.ι = (bTrue_unconditional P p 𝔫 hg hsqf c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC I'.hL_ne_orb c) (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_c_unconditional P p 𝔫 hg hsqf pkgHT.Q c) ∧
      (cuspStepG U 𝔫 c = 1 → ∀ q : Quotient (cuspDiaSetoid p 𝔫),
        (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)) = q →
        ∃ (b : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (Θ : ℂ),
          b ∈ BorelPlus F ∧ u ∈ K1 𝔫 ∧
          cuspRepToGL pkg.P' (pkg.rep q) =
            diagEmb b *
              (diagEmb (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) 1 (compQ pkg q) *
                (compat_unconditional P p 𝔫 hg hsqf q).g_q)⁻¹ *
                componentRep P (pkg.rep q).cl) * u ∧
          Θ ≠ 0 ∧ (∀ τ, Θ = seamTheta P pkg q (s_c q) b τ) ∧
          ∀ (hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart c).T
              (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x)
            (φO : U.S.OUnr →+* ℂ) (_ : φO.comp U.S.toUnr = U.G.ιO) (k : ℕ)
            (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)),
            IsConvergentQSeries
              (TateCuspData.mapFormalQSeries φO (Dc.tateQExp hcodim k ⊤ le_top t).1.1)
              (fun τ ↦ Θ ^ k *
                evalViaTriv₁
                  (η_unr_unconditional P p 𝔫 (orbIdx pkg q) (compQ pkg q)
                    (compat_unconditional P p 𝔫 hg hsqf q).g_q φO ‹_› τ)
                  (orbComplexTriv₁ P p 𝔫 hg hsqf φO ‹_› q τ) k t)) := by
  intro U pkg pkgHT OC I'
  let _ : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  let hL_ne := hL_ne_of_orbitChart OC I'.hL_ne_orb
  let hU_fin := hU_fin_of_orbitChart OC I'.hU_fin_orb
  let B_true := bTrue_unconditional P p 𝔫 hg hsqf
  let hbdry := hbdry_c_unconditional P p 𝔫 hg hsqf pkgHT.Q
  let ebr := mkExactTightenedOptionCBridge_trueSetup hg P p hsqf pkgHT I'
    (compat_unconditional P p 𝔫 hg hsqf) hL_ne hU_fin B_true hbdry
  let NT := mkTightenedNormalizedTateTriv ebr
  let _ := hU_fin c
  have hι : (NT.TT.trivHodge c).ι = (B_true c).puncturedClosedMor hg (hL_ne c)
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry c) :=
    ι_sub_comp_eq_ι_cl hg OC c (hL_ne c) (B_true c) (hbdry c)
  by_cases hstep : cuspStepG U 𝔫 c = 1
  swap
  · exact ⟨NT.TT.trivHodge c, hι, fun h ↦ absurd h hstep⟩
  obtain ⟨s_j, hK_ne, hconv⟩ := qexp_principle_at_cusp_unconditional P p 𝔫 hg hsqf hL_ne hU_fin
    B_true hbdry c hstep
  obtain ⟨b, u, hb, hu, hmatch, hratio⟩ :=
    exact_weight1_norm_ratio_unconditional P p 𝔫 hg hsqf (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
  obtain ⟨s_tot, hΘ⟩ := hratio (ebr.br.j c)
    (m_shift_mem_periodIdeal (compat_unconditional P p 𝔫 hg hsqf ⟦c⟧).cp (ebr.br.j c))
    (ebr.s_sign c) s_j (s_c ⟦c⟧)
  have h1 := isUnit_absNorm_factorCrossIdeal_oUnr (P := P) (p := p) (𝔫 := 𝔫)
    (orbIdx pkg ⟦c⟧) (ebr.br.j c)
  have h2 : IsUnit ((Ideal.absNorm (pkg.J ⟦c⟧ : Ideal (𝓞 F)) : ℕ) : U.S.OUnr) :=
    isUnit_natCast_oUnr_of_not_dvd U (pkg.hpJ ⟦c⟧)
  let a : U.S.OUnrˣ := Units.map (Int.castRingHom U.S.OUnr).toMonoidHom s_tot * h1.unit * h2.unit
  let _ : IsDomain (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDomain
  let _ : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  refine ⟨constUnitScale (NT.TT.trivHodge c) a, hι, fun _ q hq ↦ ?_⟩
  subst hq
  obtain ⟨φ₀, -⟩ := ThetaMinorBridge.exists_complex_embedding_extending_ιO U
  have ha (φO : U.S.OUnr →+* ℂ) : φO (a : U.S.OUnr) = ((s_tot : ℤ) : ℂ) *
      (Ideal.absNorm (factorCrossIdeal P p 𝔫 (orbIdx pkg ⟦c⟧) (ebr.br.j c)) : ℂ) *
      (Ideal.absNorm (pkg.J ⟦c⟧ : Ideal (𝓞 F)) : ℂ) := by
    simp [a, IsUnit.unit_spec]
  refine ⟨b, u, φ₀ (a : U.S.OUnr) * _, hb, hu, hmatch,
    mul_ne_zero ((a.isUnit.map φ₀).ne_zero) hK_ne, fun τ ↦ (congrArg (· * _) (ha φ₀)).trans (hΘ τ),
    fun hcodim φO hφO k t ↦ ?_⟩
  have hc := isConvergentQSeries_tateQExp_constUnitScale (hIC := NT.TT.instICT c) hg (hL_ne c)
    (NT.TT.trivHodge c) a hcodim k ⊤ le_top t φO (hconv φO hφO k t)
  refine isConvergentQSeries_congr_fn hc fun τ ↦ ?_
  change φO _ ^ k * (_ ^ k * _) = _
  rw [ha φO, ha φ₀, mul_pow _ (_⁻¹ * _ * _)]
  exact (mul_assoc _ _ _).symm

end SeamNormalize

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
