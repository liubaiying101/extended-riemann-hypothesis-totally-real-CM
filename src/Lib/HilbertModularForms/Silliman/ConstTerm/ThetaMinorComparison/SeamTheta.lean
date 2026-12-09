module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchUnconditional

/-!
# Orbit-Cusp Normalization Constant

`seamTheta P pkg q s_c b τ` is the weight-1 constant relating the normalised formal Tate
`q`-expansion at the orbit cusp `q` to `evalViaTriv₁ (η_unr_unconditional …) (orbComplexTriv₁ …)`;
it is the right-hand side of `exact_weight1_norm_ratio_unconditional`.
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

section SeamTheta

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Weight-1 seam normalisation constant at the orbit cusp `q` (sign `s_c`, Borel matrix `b`). -/
def seamTheta (P : PolarizationData F) {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (q : Quotient (cuspDiaSetoid p 𝔫)) (s_c : ℤˣ)
    (b : GL (Fin 2) F) (τ : HilbertHalfSpace F) : ℂ :=
  ((s_c : ℤ) : ℂ) * (twoPiIPow F 1)⁻¹ * ((discrScale F ^ Module.finrank ℚ F)⁻¹) *
    normFactor P 1 (orbitBaseClass 𝔫 (orbIdx pkg q)) * normFactor pkg.P' 1 (pkg.rep q).cl *
    (automorphyFactor 1 b τ)⁻¹

end SeamTheta

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
