module

public import Lib.HilbertGalois.Quaternion.IndefCompactQuot
public import Lib.HilbertGalois.Quaternion.IndefQuatHecke
public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP01
public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP20
import Lib.HilbertGalois.Quaternion.IndefPeterssonTail
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem trace_indefConvOp_eq_ellipticSum_impl (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
  classical
  refine ⟨finite_indefOrbitalTerm_support D τ₀ hcurve hg w K hopen hcpt hφ, ?_⟩
  obtain ⟨μ_q, hunfold, htrace⟩ :=
    trace_indefConvOp_eq_bergmanIntegral D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ
  have hterm_q (q : IndefDoubleCoset D τ₀ K) :=
    indefTraceOrbit_integral_eq D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ hnc q
      (μ_q q) (hunfold q)
  have hsum_q := indefTraceOrbit_summable_q D τ₀ hsplit hcurve hg w K hopen hcpt hφ
  have hsum_pair := indefTraceOrbit_summable_pair D τ₀ hsplit hcurve hg w K hopen hcpt hφ
  rw [htrace, tsum_congr hterm_q, ← hsum_pair.tsum_sigma' hsum_q,
    ← (Equiv.sigmaFiberEquiv (indefTraceProj D τ₀ K)).tsum_eq
      (fun p ↦ indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2)]
  change (∑' f : (Σ c, {p // indefTraceProj D τ₀ K p = c}),
      indefTraceOrbitTerm D τ₀ hsplit w K φ f.2.1.1 f.2.1.2) = _
  rw [Summable.tsum_sigma'
      (f := fun f : (Σ c, {p // indefTraceProj D τ₀ K p = c}) ↦
        indefTraceOrbitTerm D τ₀ hsplit w K φ f.2.1.1 f.2.1.2)
      (fun c ↦ hsum_pair.subtype _)
      ((Equiv.sigmaFiberEquiv (indefTraceProj D τ₀ K)).summable_iff.mpr hsum_pair)]
  exact tsum_congr (trace_indefConvOp_fiber_eq D τ₀ hsplit hcurve hg w hw hw₀ K hopen hcpt hZ hφ
    hsum_q hsum_pair)

end Lib.HilbertGalois.ITF
