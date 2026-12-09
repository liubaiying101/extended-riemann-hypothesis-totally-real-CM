module

public import Lib.HilbertGalois.Quaternion.EllipticOrbital1D
public import Lib.HilbertGalois.Quaternion.HyperbolicVanishing
public import Lib.HilbertGalois.Quaternion.IndefOrbitalMatch
public import Lib.HilbertGalois.Quaternion.IndefPetersson
public import Lib.HilbertGalois.Quaternion.IndefQuatHecke
public import Lib.HilbertGalois.Quaternion.IndefWeightInner
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.IndefCompactQuot
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP21
import Mathlib.Tactic.TypeStar

/-!
# General-weight indefinite Shimura-curve elliptic trace formula

Unfolds `trace_indefConvOp_eq_bergmanIntegral` into `Dˣ(F)`-conjugacy classes
`ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)` (combining the two `D.plusGroup τ₀`-orientations
into `ellOrbital1D k θ + ellOrbital1D k (-θ)` with multiplicity 1), shows hyperbolic and parabolic
orbits vanish, and evaluates the finite elliptic orbital sum.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Elliptic angle `θ ∈ (0, π)` of `δ ∈ Dˣ(F)` at a split infinite place `τ₀` with
`IsIndefElliptic D τ₀ δ`. -/
def indefEllAngle (D : QuatAlg F) (τ₀ : InfinitePlace F) (δ : D.Carrierˣ) : ℝ :=
  Real.arccos (realEmb τ₀ (D.trd δ.val) / (2 * Real.sqrt (realEmb τ₀ (D.nrd δ.val))))

/-- General-weight elliptic orbital term for a `Dˣ(F)`-conjugacy class
`c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)` on an indefinite Shimura curve
(invariant under `δ ↦ δ * a` for `a ∈ D.centerUnitsIn K` and matching `IndefOrbitalMatch`). -/
def indefOrbitalTerm (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ)
    (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) : ℂ :=
  let δ : D.Carrierˣ := c.out.out
  if IsIndefElliptic D τ₀ δ then
    (((realEmb τ₀ (D.nrd δ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
      (ellOrbital1D (w.k τ₀) (indefEllAngle D τ₀ δ) +
        ellOrbital1D (w.k τ₀) (-indefEllAngle D τ₀ δ)) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ) *
      ∑' q : Quotient (quatEllDoubleCosetSetoid D K δ),
        ((quatEllStabCard D K δ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D.diagEmb δ * q.out)
  else 0

/-- General-weight **Indefinite Shimura-Curve Elliptic Trace Formula**: for any
`D.IsIndefiniteCurveQuat τ₀`, `[F : ℚ] ≥ 2`, `w` with `3 ≤ w.k τ₀`, `∀ τ, 2 ≤ w.k τ`, constant
central weight `2 detPow + k = k₀`, compact open `K`, and test function `φ` supported off
`D.centerUnits`, `Tr(indefConvLin D τ₀ w K φ | IndefQuatForms D τ₀ hsplit w K)` equals the finite
sum of `indefOrbitalTerm` over `ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)`. -/
theorem trace_indefConvOp_eq_ellipticSum (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (hnc : ∀ γ ∈ D.centerUnits, ∀ g : D.QuatAdelic, φ (g⁻¹ * D.diagEmb γ * g) = 0) :
    haveI : FiniteDimensional ℂ (IndefQuatForms D τ₀ hsplit w K) :=
      finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hg w K hopen hcpt
    (Set.Finite {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) |
        indefOrbitalTerm D τ₀ w K φ c ≠ 0}) ∧
      LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefConvLin D τ₀ w K hφ).restrict
          (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit w K hφ hf)) =
      ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K),
        indefOrbitalTerm D τ₀ w K φ c := by
  simpa only [show indefOrbitalTerm = ITF.indefOrbitalTerm from rfl] using
    ITF.trace_indefConvOp_eq_ellipticSum_impl D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ hnc

end Lib.HilbertGalois
