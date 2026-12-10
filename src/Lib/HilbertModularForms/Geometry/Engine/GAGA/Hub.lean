module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.AllCuspNormConst
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.CharZeroDescent
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.CuspThetaUnit
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.CyclotomicBridge
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.GAGABaseChange
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.GAGACoverBridge
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaKoecherPkg
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaModularLaw
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaPoissonCoset
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadForm
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadGaussCollapse

/-!
# Hilbert Modular GAGA and Theta-Line Bundle Hub

Re-exports the GAGA, theta modular-law, cusp-unit, key-formula descent, and cyclotomic
compactification bridges:
- **Theta modular law (`ThetaModularLaw`, `ThetaKoecherPkg`):** unconditional full-level `c ≠ 0`
  and `c = 0` theta modular transformation law `slash_rmThetaAb_pow_eight` /
  `slash_rmLevelThetaCoord_pow_eight`, Koecher boundedness for `rmThetaCongSubgroup`, and
  `thetaModularLawPkg`.
- **Cusp theta units (`CuspThetaUnit`):** unconditional cusp unit property of `θ_0(0)`,
  `θ_0(0)^2`, and `θ_0(0)^{4·2^g}` (matching `rmMinCompactAugThetaLine`, weight `2·2^g`,
  uniformly valid at all primes including `p = 2`) in `FormalRingQ0Lat ... R` (`cuspThetaUnitPkg`).
- **Characteristic-0 key-formula descent (`CharZeroDescent`, `GAGABaseChange`):** unconditional
  integral `halfTheta_pow_iso_thetaLine` (`L₀^{⊗ (4·2^g)} ≅ L_Y|_U`), field-extension flat
  base-change descent (`nonempty_iso_trivial_of_fieldBaseChange` /
  `nonempty_iso_of_fieldBaseChange`), complex base change and codimension-2 Hartogs on
  `augMinCompactComplex`, and `charZeroKeyFormulaPkg_of_hodgeKey` /
  `charZeroKeyFormulaPkg_of_complexHodgeKey`.
- **All-cusps constant terms (`AllCuspNormConst`):** unconditional `allCuspNormConstPkg` for
  `ModularForms k (K1 𝔫)`, `ModularFormsChar k 𝔫 ψ`, `CuspForms k (K1 𝔫)`, `diamond 𝔫 𝔞`,
  `qExp P k`, `C_pkSpace`, and `C_pkChar`.
- **GAGA and cyclotomic bridges (`GAGACoverBridge`, `CyclotomicBridge`):** Koecher +
  Lagrange–Sturm `RouteCppGAGAPkg` constructors (`routeCppGAGAPkg_of_componentInput`,
  `routeCppGAGAPkg_of_towerComponentInput`), `cuspEquiv`, `charEquiv`, and
  `rmCyclotomicMinCompactData_of_routeCppGAGA`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section HubSummary

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Bundled unconditional analytic hub of Track `S10` at level `K₁(𝔫)`, prime `p`, weight `k`,
and odd polarization choice `he` at component `c`. -/
structure RouteCppS10AnalyticHub (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {p0 : ℕ} {e : F} {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (c : NarrowClassGroup F) (he : IsOddPolChoice (P.t c) p0 e) : Prop where
  thetaModular : ThetaModularLawPkg P hn hr hr1 c he
  allCuspNormConst : AllCuspNormConstPkg P p k 𝔫

/-- Unconditional instantiation of `RouteCppS10AnalyticHub`. -/
theorem routeCppS10AnalyticHub (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {p0 : ℕ} {e : F} {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (c : NarrowClassGroup F) (he : IsOddPolChoice (P.t c) p0 e) :
    RouteCppS10AnalyticHub P p k 𝔫 hn hr hr1 c he where
  thetaModular := thetaModularLawPkg P hn hr hr1 c he
  allCuspNormConst := allCuspNormConstPkg P p k 𝔫

end HubSummary

end Lib.HilbertModularForms.Geometry.Engine.GAGA
