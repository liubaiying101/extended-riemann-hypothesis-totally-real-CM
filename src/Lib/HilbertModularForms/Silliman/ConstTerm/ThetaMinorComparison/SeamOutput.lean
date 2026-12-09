module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdQExpDef

/-!
# Orbit-Cusp Trivialization Output Data

Packages the four orbit-cusp trivialization and convergence fields of `S7PreAssemblyInput`
(`triv_orb`, `k₀`, `hconv_wt`, `hraw_orb`) on the canonical punctured-cusp morphisms
`ι_orb_unconditional` / `hι_orb_unconditional`, and combines them with `stdM`, `stdQExpLinear`,
and `hconv_std_compat` into `S7PreAssemblyInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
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
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SeamOutput

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Output contract of the Option-C seam: a complex embedding `φO` of `OUnr` extending `ιO`, a
per-orbit weight-1 trivialization `triv_orb` along `ι_orb_unconditional`, base weights `k₀`, and
the two analytic obligations `hconv_wt`, `hraw_orb` of `S7PreAssemblyInput`. -/
structure S7OptionCSeamOutput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    Type 2 where
  φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ
  hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO
  triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (InvertibleSheaf.pullback (ι_orb_unconditional P p 𝔫 hg hsqf q)).obj
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅ InvertibleSheaf.trivial _
  k₀ : Quotient (cuspDiaSetoid p 𝔫) → ℕ
  hconv_wt : PreAssemblyConvWtProp P p 𝔫 hg hsqf φO hφO (ι_orb_unconditional P p 𝔫 hg hsqf)
    (hι_orb_unconditional P p 𝔫 hg hsqf) triv_orb k₀
  hraw_orb : PreAssemblyRawOrbProp (pkgHT_unconditional P p 𝔫 hg)
    (oc_unconditional P p 𝔫 hg hsqf)
    (tateTrivOfOrbit P p 𝔫 hg hsqf (ι_orb_unconditional P p 𝔫 hg hsqf)
      (hι_orb_unconditional P p 𝔫 hg hsqf) triv_orb)

/-- `StdQExpBridge.hconv_std_compat` in the exact shape of `PreAssemblyConvStdProp`. -/
theorem preAssemblyConvStdProp_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) :
    PreAssemblyConvStdProp (pkgHT_unconditional P p 𝔫 hg) (StandardQExp.stdM P p 𝔫)
      (StandardQExp.stdQExpLinear hg P p 𝔫) :=
  fun hpos φO' hφO' q r s₀ c ↦ StandardQExp.hconv_std_compat hg P p 𝔫 hpos φO' hφO' q r s₀ c

/-- Assembles `S7PreAssemblyInput` from the Option-C seam output and the unconditional
`StdQExpBridge` exports. -/
def S7OptionCSeamOutput.toPreAssemblyInput {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (S : S7OptionCSeamOutput P p 𝔫 hg hsqf) : S7PreAssemblyInput P p 𝔫 hg hsqf where
  φO := S.φO
  hφO := S.hφO
  ι_orb := ι_orb_unconditional P p 𝔫 hg hsqf
  hι_orb := hι_orb_unconditional P p 𝔫 hg hsqf
  triv_orb := S.triv_orb
  k₀ := S.k₀
  hconv_wt := S.hconv_wt
  stdM := StandardQExp.stdM P p 𝔫
  stdQExpLinear := StandardQExp.stdQExpLinear hg P p 𝔫
  hconv_std_compat := preAssemblyConvStdProp_unconditional P p 𝔫 hg
  hraw_orb := S.hraw_orb

end SeamOutput

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
