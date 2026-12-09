module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertGalois.Quaternion.BergmanPoincareCusp
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Petersson.Integrability
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Spectral side of a twisted Bergman trace formula

Let `R` be an operator on adelic functions of the form `(R f)(z, g) = f(τ z, θ g)` such that
`R ∘ T_φ` preserves `S_k(K₁(𝔫))`. Then

`Tr(R ∘ T_φ | S_k(K₁(𝔫))) = ∑_c ∫_{PΓ_c \ ℍ^F} bergmanTwistedDiag c z · (∏ Im z)^k`,

where, writing `θ(g_c) = γ · g_{c'} · u` with `γ ∈ GL₂⁺(F)` and `u ∈ K₁(𝔫)`,
`bergmanTwistedDiag c z = j_k(γ⁻¹, τ z) · K_{k,φ}^{(c', c)}(γ⁻¹ τ z, z)`.

For the Galois involution `σ` of a real quadratic extension this is the spectral side of the
`σ`-twisted trace formula; no property of `τ, θ` is used beyond the invariance hypothesis.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The component `c'` with `g ∈ GL₂⁺(F) · g_{c'} · K₁(𝔫)`. -/
def twistComponent (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : NarrowClassGroup F :=
  (exists_eq_mul_componentRep_mul P 𝔫 g).exists.choose

/-- A choice of `γ ∈ GL₂⁺(F)` with `g ∈ γ · g_{c'} · K₁(𝔫)`. -/
def twistGamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : GL (Fin 2) F :=
  (exists_eq_mul_componentRep_mul P 𝔫 g).exists.choose_spec.choose

omit [NumberField.IsTotallyReal F] in
theorem twistGamma_spec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    twistGamma P 𝔫 g ∈ GL2Plus F ∧ ∃ u ∈ K1 𝔫,
      g = diagEmb (twistGamma P 𝔫 g) * componentRep P (twistComponent P 𝔫 g) * u :=
  (exists_eq_mul_componentRep_mul P 𝔫 g).exists.choose_spec.choose_spec

/-- Twisted diagonal Bergman kernel `j_k(γ⁻¹, τ z) · K^{(c', c)}(γ⁻¹ τ z, z)` attached to
`θ(g_c) = γ g_{c'} u`. -/
def bergmanTwistedDiag (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (τ : HilbertHalfSpace F → HilbertHalfSpace F)
    (θ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F) : ℂ :=
  automorphyFactor (k : ℤ) (twistGamma P 𝔫 (θ (componentRep P c)))⁻¹ (τ z) *
    bergmanPoincareKernel P k 𝔫 φ (twistComponent P 𝔫 (θ (componentRep P c))) c
      ((twistGamma P 𝔫 (θ (componentRep P c)))⁻¹ • τ z) z

/-- Value of a cusp form at `(w, θ(g_c))` in terms of its `c'`-component. -/
theorem cuspForm_apply_twist (P : PolarizationData F) {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (w : HilbertHalfSpace F) :
    f w g = automorphyFactor k (twistGamma P 𝔫 g)⁻¹ w *
      f ((twistGamma P 𝔫 g)⁻¹ • w) (componentRep P (twistComponent P 𝔫 g)) := by
  obtain ⟨hγ, u, hu, hg⟩ := twistGamma_spec P 𝔫 g
  set γ := twistGamma P 𝔫 g
  set c' := twistComponent P 𝔫 g
  have hinv : f w g = f w (diagEmb γ * componentRep P c') := by
    conv_lhs => rw [hg]
    exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu w _
  have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ⁻¹ (inv_mem hγ)
    (diagEmb γ * componentRep P c')) w
  rw [hinv, ← haut, slash, map_inv, inv_mul_cancel_left]

/-- **Spectral side of the twisted Bergman trace formula.** -/
theorem trace_twist_comp_gl2ConvLin (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (τ : HilbertHalfSpace F → HilbertHalfSpace F)
    (θ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (R : AdelicFn F →ₗ[ℂ] AdelicFn F) (hR : ∀ f z g, R f z g = f (τ z) (θ g))
    (hRT : ∀ f ∈ CuspForms (k : ℤ) (K1 𝔫),
      (R.comp (gl2ConvLin (K1 𝔫) hφ)) f ∈ CuspForms (k : ℤ) (K1 𝔫)) :
    LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫)) ((R.comp (gl2ConvLin (K1 𝔫) hφ)).restrict hRT) =
      ∑' c : NarrowClassGroup F, ∫ z, bergmanTwistedDiag P k 𝔫 φ τ θ c z * ((prodIm z) ^ k : ℂ)
        ∂(hilbertQuotMeasure P 𝔫 c) := by
  classical
  let A0 : Module.End ℂ (CuspForms (k : ℤ) (K1 𝔫)) := (R.comp (gl2ConvLin (K1 𝔫) hφ)).restrict hRT
  let W := CuspForms (F := F) (k : ℤ) (K1 𝔫)
  let : NormedAddCommGroup W := (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toNormedAddCommGroup
  let : InnerProductSpace ℂ W :=
    InnerProductSpace.ofCore (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toCore
  let A : Module.End ℂ W := A0
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  have hker (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
      bergmanTwistedDiag P k 𝔫 φ τ θ c z * ((prodIm z) ^ k : ℂ) =
        ∑ i, peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c) := by
    set γ := twistGamma P 𝔫 (θ (componentRep P c)) with hγdef
    set c' := twistComponent P 𝔫 (θ (componentRep P c)) with hc'def
    set z' : HilbertHalfSpace F := γ⁻¹ • τ z with hz'def
    let g : W := ⟨poincareAdelicAdj P k 𝔫 φ c' z', poincareAdelicAdj_mem_cuspForms P hk 𝔫 hZ hφ c' z'⟩
    let ev : W →ₗ[ℂ] ℂ := ⟨⟨fun f ↦ f.1 z (componentRep P c), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hg_expand : g.1 z (componentRep P c) =
        ∑ i, inner ℂ (b i) g * (b i).1 z (componentRep P c) := by
      simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul] using
        congrArg ev (b.sum_repr' g).symm
    have hval (i : Fin (Module.finrank ℂ W)) :
        (A (b i)).1 z (componentRep P c) =
          automorphyFactor (k : ℤ) γ⁻¹ (τ z) * inner ℂ g (b i) := by
      have hTmem : gl2ConvOp (K1 𝔫) φ (b i).1 ∈ CuspForms (k : ℤ) (K1 𝔫) :=
        gl2ConvOp_mem_cuspForms hφ (b i).2
      have hinner : inner ℂ g (b i) = gl2ConvOp (K1 𝔫) φ (b i).1 z' (componentRep P c') :=
        peterssonInner_poincareAdelicAdj P hk 𝔫 hZ hφ c' z' (b i).2
      rw [hinner]
      change R (gl2ConvOp (K1 𝔫) φ (b i).1) z (componentRep P c) = _
      rw [hR, cuspForm_apply_twist P 𝔫 hTmem (θ (componentRep P c)) (τ z)]
    have hcomp : bergmanPoincareKernel P k 𝔫 φ c' c z' z =
        ∑ i, inner ℂ g (b i) * conj ((b i).1 z (componentRep P c)) := by
      rw [show bergmanPoincareKernel P k 𝔫 φ c' c z' z = conj (g.1 z (componentRep P c)) from by
          simpa [g] using congrArg conj (poincareAdelicAdj_component P hk 𝔫 hZ hφ c' c z' z).symm,
        hg_expand, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, inner_conj_symm]
    rw [bergmanTwistedDiag, ← hγdef, ← hc'def, ← hz'def, hcomp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [peterssonIntegrand, hval i]
    simp only [prodIm, zpow_natCast, Complex.ofReal_pow]; ring
  have hint (c : NarrowClassGroup F) (i : Fin (Module.finrank ℂ W)) :
      Integrable (fun z ↦ peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c))
        (hilbertQuotMeasure P 𝔫 c) :=
    integrable_peterssonIntegrand_quotMeasureAt
      (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
      (isCompact_level1 F 𝔫.1) (b i).2 (A (b i)).2 (componentRep P c)
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have htr : LinearMap.trace ℂ W A = ∑ i, inner ℂ (b i) (A (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis A, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hsum : (∑ c : NarrowClassGroup F, ∑ i,
      ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c)
        ∂(hilbertQuotMeasure P 𝔫 c)) = LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫)) A0 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ i : Fin (Module.finrank ℂ W), (∑ c : NarrowClassGroup F,
        ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c)
          ∂(hilbertQuotMeasure P 𝔫 c)) = inner ℂ (b i) (A (b i)) from fun i ↦
      (peterssonInner_eq_sum_narrowClass P (k : ℤ) 𝔫 (b i) (A (b i))).symm]
    convert htr.symm
  rw [← hsum, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [hker c]
  exact (integral_finsetSum Finset.univ fun i _ ↦ hint c i).symm

end Lib.HilbertGalois
