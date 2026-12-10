module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.TightenedOrbitSiegel
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorVoronoi
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactNormRatio
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.DiamondEquiv

/-!
# Unconditional Cusp-Match and Weight-1 Normalization Ratio (`CuspMatchUnconditional`)

Discharges the orbit-index, component-coset, and adelic cusp-match hypotheses of
`exact_weight1_norm_ratio` unconditionally on `mkPrimeToPCuspPackage p 𝔫` and
`(compat_unconditional P p 𝔫 hg hsqf q).g_q`:

1. `orbIdx_eq_orbitIdxOfClass_rep`: `orbIdx pkg q = orbitIdxOfClass 𝔫 (pkg.rep q).cl`.
2. `compQ_eq_orbitQOfClass_rep`: `compQ pkg q = orbitQOfClass 𝔫 (pkg.rep q).cl`.
3. `exists_cuspMatch_unconditional`: constructs `(b, u) ∈ BorelPlus F × K1 𝔫` matching
   `cuspRepToGL pkg.P' (pkg.rep q)` with `orbitElem U.G 𝔫 c₀ 1 q₀ * (compat_unconditional …).g_q`.
4. `exact_weight1_norm_ratio_unconditional`: fully instantiated corollary of
   `exact_weight1_norm_ratio` on `(orbIdx pkg q, compQ pkg q, (compat_unconditional …).g_q)`
   universally quantified over `(j, m_s, s_sign, s_j, s_c)`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section CuspMatchUnconditional

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `orbIdx pkg q` coincides definitionally with `orbitIdxOfClass 𝔫 (pkg.rep q).cl`. -/
theorem orbIdx_eq_orbitIdxOfClass_rep
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    orbIdx pkg q = orbitIdxOfClass 𝔫 (pkg.rep q).cl :=
  rfl

/-- `compQ pkg q` coincides with `orbitQOfClass 𝔫 (pkg.rep q).cl`. -/
theorem compQ_eq_orbitQOfClass_rep
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    compQ pkg q = orbitQOfClass 𝔫 (pkg.rep q).cl :=
  orbitClass_injective 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q))
    ((hlabel_class_of_pkg pkg q).trans (orbitClass_orbitIdx_orbitQ 𝔫 (pkg.rep q).cl).symm)

/-- Unconditional adelic cusp-match (`hmatch` hypothesis of `exact_weight1_norm_ratio`) for
`pkg := mkPrimeToPCuspPackage p 𝔫` and `(compat_unconditional P p 𝔫 hg hsqf q).g_q`. -/
theorem exists_cuspMatch_unconditional
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let pkg := mkPrimeToPCuspPackage p 𝔫; let U := mkTrueSetup P p 𝔫
    ∃ (b : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), b ∈ BorelPlus F ∧ u ∈ K1 𝔫 ∧
      cuspRepToGL pkg.P' (pkg.rep q) =
        diagEmb b *
          (diagEmb (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) 1 (compQ pkg q) *
            (compat_unconditional P p 𝔫 hg hsqf q).g_q)⁻¹ *
            componentRep P (pkg.rep q).cl) * u := by
  intro pkg U
  let ch := (splitChoice_unconditional P p 𝔫 q).normalize
  have hg_eq : (compat_unconditional P p 𝔫 hg hsqf q).g_q = ch.g_q := rfl
  have hmat : orbitElem U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) 1 (compQ pkg q) * ch.g_q =
      ch.𝒜_P.mat := by
    rw [ch.hg_q]
    exact mul_inv_cancel_left _ _
  have hcl : ch.𝒜_P.cl = (pkg.rep q).cl :=
    ch.h𝒜_cl.trans (ch.hc_q.trans (hlabel_class_of_pkg pkg q))
  have hcusp : mkAdelicCusp 𝔫 (cuspRepToGL P ch.𝒜_P) =
      mkAdelicCusp 𝔫 (cuspRepToGL pkg.P' (pkg.rep q)) :=
    ch.h𝒜_cusp.trans (pkg.hrep_cusp q).symm
  obtain ⟨b, hb, u, hu, hmatch⟩ := Quotient.exact hcusp
  refine ⟨b, u, hb, hu, ?_⟩
  rw [hg_eq, hmat, ← hcl]
  exact hmatch

/-- Fully instantiated unconditional weight-1 normalization ratio on
`(o, q₀, g_q) := (orbIdx pkg q, compQ pkg q, (compat_unconditional P p 𝔫 hg hsqf q).g_q)`,
universally quantified over `(j, m_s, s_sign, s_j, s_c)`. -/
theorem exact_weight1_norm_ratio_unconditional
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let pkg := mkPrimeToPCuspPackage p 𝔫; let U := mkTrueSetup P p 𝔫
    let o := orbIdx pkg q; let q₀ := compQ pkg q; let c₀ := orbitBaseClass 𝔫 o
    let g_q := (compat_unconditional P p 𝔫 hg hsqf q).g_q
    ∃ (b : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), b ∈ BorelPlus F ∧ u ∈ K1 𝔫 ∧
      cuspRepToGL pkg.P' (pkg.rep q) =
        diagEmb b *
          (diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀ * g_q)⁻¹ * componentRep P (pkg.rep q).cl) * u ∧
      ∀ (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) {m_s : F},
        m_s ∈ (periodIdeal P (orbitClass 𝔫 c₀ j.2) : FractionalIdeal (𝓞 F)⁰ F) →
        ∀ (s_sign s_j s_c : ℤˣ),
        let c_j := orbitClass 𝔫 c₀ j.2
        let γ_j := factorCrossMat P p 𝔫 o j; let 𝔞_j := factorCrossIdeal P p 𝔫 o j
        let γ' := E12 m_s * (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q)
        let C_orb : ℂ :=
          (evenCuspDlogConst P c_j γ' s_sign)⁻¹ * detNormFactor 1 γ_j * ((s_j : ℤ) : ℂ)
        ∃ s_tot : ℤˣ, ∀ τ : HilbertHalfSpace F,
          (((s_tot : ℤ) : ℂ) * (Ideal.absNorm 𝔞_j : ℂ) *
              (Ideal.absNorm (pkg.J q : Ideal (𝓞 F)) : ℂ)) * C_orb =
            ((s_c : ℤ) : ℂ) * (twoPiIPow F 1)⁻¹ * ((discrScale F ^ Module.finrank ℚ F)⁻¹) *
              normFactor P 1 c₀ * normFactor pkg.P' 1 (pkg.rep q).cl *
              (automorphyFactor 1 b τ)⁻¹ := by
  intro pkg U o q₀ c₀ g_q
  obtain ⟨b, u, hb, hu, hmatch⟩ := exists_cuspMatch_unconditional P p 𝔫 hg hsqf q
  refine ⟨b, u, hb, hu, hmatch, fun j m_s hm_s s_sign s_j s_c ↦ ?_⟩
  exact exact_weight1_norm_ratio P p 𝔫 pkg q o (orbIdx_eq_orbitIdxOfClass_rep pkg q)
    q₀ (compQ_eq_orbitQOfClass_rep pkg q) j g_q hm_s hb hu hmatch s_sign s_j s_c

end CuspMatchUnconditional

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
