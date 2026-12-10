module

public import Lib.HilbertGalois.Quaternion.GL2CharProj
public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertGalois.Quaternion.SiegelTrunc
import Lib.HilbertGalois.Quaternion.BergmanPoincareCusp
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Petersson.Integrability
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Truncated Bergman kernel trace formula on `CuspForms`

Round-6 thin assembly skeleton wired to `BergmanPoincareCusp`:
* `tendsto_truncated_bergman_trace`: expands `poincareAdelicAdj P k 𝔫 φ c z ∈ CuspForms k (K1 𝔫)`
  in an orthonormal Petersson basis `{b_i}` (`peterssonInnerCore`), evaluates
  `bergmanPoincareKernel P k 𝔫 φ c c z z = ∑ i, (T_φ b_i)_c(z) * conj (b_i)_c(z)` via
  `peterssonInner_poincareAdelicAdj`, and passes `T → ∞` via DCT (`exists_mem_siegelTruncSet` +
  `integrable_peterssonIntegrand_quotMeasureAt`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The truncated diagonal Bergman kernel integral over `siegelTruncSet P c T` converges as
`T → ∞` to `Tr(gl2ConvLin | CuspForms k (K1 𝔫))`. -/
theorem tendsto_truncated_bergman_trace (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
      atTop
      (nhds (LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫))
        ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)))) := by
  classical
  let _ := hodd
  let Tφ0 : Module.End ℂ (CuspForms (k : ℤ) (K1 𝔫)) :=
    (gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)
  let W := CuspForms (F := F) (k : ℤ) (K1 𝔫)
  let : NormedAddCommGroup W := (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toCore
  let Tφ : Module.End ℂ W := Tφ0
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  have hker (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
      bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) =
        ∑ i, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) := by
    let g : W := ⟨poincareAdelicAdj P k 𝔫 φ c z, poincareAdelicAdj_mem_cuspForms P hk 𝔫 hZ hφ c z⟩
    let ev : W →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 z (componentRep P c)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hg_expand : g.1 z (componentRep P c) =
        ∑ i, inner ℂ (b i) g * (b i).1 z (componentRep P c) := by
      simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul] using
        congrArg ev (b.sum_repr' g).symm
    have hinner (i : Fin (Module.finrank ℂ W)) :
        inner ℂ g (b i) = (Tφ (b i)).1 z (componentRep P c) := by
      change peterssonInner (k : ℤ) 𝔫 g (b i) = gl2ConvOp (K1 𝔫) φ (b i).1 z (componentRep P c)
      exact peterssonInner_poincareAdelicAdj P hk 𝔫 hZ hφ c z (b i).2
    have hcomp : bergmanPoincareKernel P k 𝔫 φ c c z z =
        ∑ i, (Tφ (b i)).1 z (componentRep P c) * conj ((b i).1 z (componentRep P c)) := by
      have h0 : bergmanPoincareKernel P k 𝔫 φ c c z z = conj (g.1 z (componentRep P c)) := by
        simpa [g] using congrArg conj (poincareAdelicAdj_component P hk 𝔫 hZ hφ c c z z).symm
      rw [h0, hg_expand, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← inner_conj_symm, hinner i, starRingEnd_self_apply]
    rw [hcomp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [peterssonIntegrand, prodIm, zpow_natCast, Complex.ofReal_pow]
    ring
  have hopen : IsOpen (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
    isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have hcpt : IsCompact (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
    isCompact_level1 F 𝔫.1
  have hint (c : NarrowClassGroup F) (i : Fin (Module.finrank ℂ W)) :
      Integrable (fun z ↦ peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c))
        (hilbertQuotMeasure P 𝔫 c) :=
    integrable_peterssonIntegrand_quotMeasureAt hopen hcpt (b i).2 (Tφ (b i)).2 (componentRep P c)
  have htend (c : NarrowClassGroup F) (i : Fin (Module.finrank ℂ W)) :
      Tendsto
        (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T,
          peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
            ∂(hilbertQuotMeasure P 𝔫 c))
        atTop
        (nhds (∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
          ∂(hilbertQuotMeasure P 𝔫 c))) := by
    let f_int := fun z ↦ peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
    have h_eq : (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T, f_int z ∂(hilbertQuotMeasure P 𝔫 c)) =
        fun T : ℝ ↦ ∫ z, (siegelTruncSet P c T).indicator f_int z ∂(hilbertQuotMeasure P 𝔫 c) := by
      funext T
      exact (integral_indicator (measurableSet_siegelTruncSet P c T)).symm
    rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f_int z‖)
      (Eventually.of_forall fun T ↦
        (hint c i).aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P c T))
      (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ siegelTruncSet P c T <;> simp [hz])
      (hint c i).norm
      (ae_of_all _ fun z ↦ ?_)
    obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P c z
    exact tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨T₀, fun T hT ↦ (Set.indicator_of_mem (hT₀ T hT) f_int).symm⟩)
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hsum_tend :
      Tendsto
        (fun T : ℝ ↦ ∑ c : NarrowClassGroup F, ∑ i,
          ∫ z in siegelTruncSet P c T,
            peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
              ∂(hilbertQuotMeasure P 𝔫 c))
        atTop
        (nhds (∑ c : NarrowClassGroup F, ∑ i,
          ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
            ∂(hilbertQuotMeasure P 𝔫 c))) :=
    tendsto_finsetSum _ fun c _ ↦ tendsto_finsetSum _ fun i _ ↦ htend c i
  have h_eq_fn :
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c)) =
      fun T : ℝ ↦ ∑ c : NarrowClassGroup F, ∑ i,
        ∫ z in siegelTruncSet P c T,
          peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
            ∂(hilbertQuotMeasure P 𝔫 c) := by
    funext T
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [hker c]
    exact integral_finsetSum Finset.univ fun i _ ↦ (hint c i).integrableOn
  have h_lim_eq :
      (∑ c : NarrowClassGroup F, ∑ i,
        ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
          ∂(hilbertQuotMeasure P 𝔫 c)) =
      LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫)) Tφ0 := by
    rw [Finset.sum_comm]
    have h_inner_sum : ∀ i : Fin (Module.finrank ℂ W),
        (∑ c : NarrowClassGroup F,
          ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
            ∂(hilbertQuotMeasure P 𝔫 c)) = inner ℂ (b i) (Tφ (b i)) := fun i ↦ by
      change _ = peterssonInner (k : ℤ) 𝔫 (b i) (Tφ (b i))
      exact (peterssonInner_eq_sum_narrowClass P (k : ℤ) 𝔫 (b i) (Tφ (b i))).symm
    simp_rw [h_inner_sum]
    have htr : LinearMap.trace ℂ W Tφ = ∑ i, inner ℂ (b i) (Tφ (b i)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis Tφ, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    convert htr.symm
  rw [h_eq_fn]
  exact h_lim_eq ▸ hsum_tend

end Lib.HilbertGalois
