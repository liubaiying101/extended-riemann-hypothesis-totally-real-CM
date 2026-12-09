module

public import Lib.HilbertGalois.Carayol.CarayolFundDomain
public import Lib.HilbertGalois.Carayol.CarayolPoincareConv
import Lib.HilbertGalois.Carayol.CarayolFiniteDim
import Lib.HilbertGalois.Carayol.CarayolPoincareReprod
import Lib.HilbertGalois.Carayol.CarayolPoincareSeries
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cocompact Poincaré–Bergman Kernel and Hilbert–Schmidt / Finite-Rank Trace Identity

For a finite linear combination of right-translation / Hecke operators
`T = indefHeckeSum D τ₀ w I a h` preserving `IndefQuatForms D τ₀ hsplit w K`:
1. Constructs `poincareKernelRight` and `poincareKernel` on `IndefWeightSpace F τ₀ w`.
2. Proves the reproducing kernel action `(T P_{z, c, v₀})(y, g) = poincareKernel ... z y g c v₀`.
3. Proves the cocompact Hilbert–Schmidt / finite-rank trace identity:
   `LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K) (T.restrict hT) =`
   `  ∑ᶠ c, ∫ z in F_c, LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (poincareKernel ... z z c.out c) * z.im ^ k₀`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section PoincareKernel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Right-translation operator `f z g ↦ f z (g * h)` on `IndefQuatFn D τ₀ w`. -/
def indefRightTranslate (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (h : D.QuatAdelic) : IndefQuatFn D τ₀ w →ₗ[ℂ] IndefQuatFn D τ₀ w where
  toFun f z := quatRightTranslate h (f z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite `ℂ`-linear combination of right-translation operators `∑ i ∈ I, a i • R_{h i}`. -/
def indefHeckeSum (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic) :
    IndefQuatFn D τ₀ w →ₗ[ℂ] IndefQuatFn D τ₀ w :=
  ∑ i ∈ I, a i • indefRightTranslate D τ₀ w (h i)

omit [NumberField.IsTotallyReal F] in
lemma indefHeckeSum_apply (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (f : IndefQuatFn D τ₀ w) (z : UpperHalfPlane) (g : D.QuatAdelic) :
    indefHeckeSum D τ₀ w I a h f z g = ∑ i ∈ I, a i • f z (g * h i) := by
  simp [indefHeckeSum, indefRightTranslate, quatRightTranslate, Finset.sum_apply]

section
open Classical

/-- Cocompact Poincaré–Bergman kernel for a single right translation `h` (zero if central parity fails). -/
def poincareKernelRight (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪)
    (h : D.QuatAdelic) (z y : UpperHalfPlane) (g : D.QuatAdelic) (c : QuatCurveComponents D τ₀ K) :
    IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w :=
  if hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1 then
    { toFun := fun v₀ ↦ poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y (g * h)
      map_add' := fun v₁ v₂ ↦ by
        have h1 := poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z y v₁ (g * h)
        have h2 := poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z y v₂ (g * h)
        rw [poincareSeries, poincareSeries, poincareSeries, ← (h1.tsum_add h2)]
        refine tsum_congr fun q ↦ ?_
        split_ifs <;> simp [map_add]
      map_smul' := fun r v₀ ↦ by
        have h1 := poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z y v₀ (g * h)
        rw [poincareSeries, poincareSeries, RingHom.id_apply, ← (h1.hasSum.const_smul r).tsum_eq]
        refine tsum_congr fun q ↦ ?_
        split_ifs <;> simp [map_smul] }
  else 0

end

/-- Cocompact Poincaré–Bergman kernel for `indefHeckeSum D τ₀ w I a h`. -/
def poincareKernel (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (z y : UpperHalfPlane) (g : D.QuatAdelic) (c : QuatCurveComponents D τ₀ K) :
    IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w :=
  ∑ i ∈ I, a i • poincareKernelRight D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK (h i) z y g c

lemma poincareKernel_apply_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (z y : UpperHalfPlane) (g : D.QuatAdelic) (c : QuatCurveComponents D τ₀ K)
    (v₀ : IndefWeightSpace F τ₀ w) :
    poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h z y g c v₀ =
      indefHeckeSum D τ₀ w I a h (poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀) y g := by
  rw [poincareKernel, indefHeckeSum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.smul_apply, poincareKernelRight]
  split_ifs
  rfl

/-- **Cocompact Hilbert–Schmidt / Finite-Rank Trace Formula** for `T = indefHeckeSum D τ₀ w I a h`
on `IndefQuatForms D τ₀ hsplit w K` (`w.k τ₀ ≥ 3`). -/
theorem petersson_trace_eq_kernel_integral (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hT : ∀ f ∈ IndefQuatForms D τ₀ hsplit w K,
      indefHeckeSum D τ₀ w I a h f ∈ IndefQuatForms D τ₀ hsplit w K) :
    LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefHeckeSum D τ₀ w I a h).restrict hT) =
      ∑ᶠ c : QuatCurveComponents D τ₀ K,
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
            (poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK
              I a h z z c.out c) *
            (z.im : ℂ) ^ (w.k τ₀) := by
  classical
  have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
  let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
  obtain ⟨n, b, _, hb_repr, hb_tr⟩ :=
    exists_petersson_orthonormalBasis D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let T := indefHeckeSum D τ₀ w I a h
  let T_sub : IndefQuatForms D τ₀ hsplit w K →ₗ[ℂ] IndefQuatForms D τ₀ hsplit w K := T.restrict hT
  rw [hb_tr T_sub]
  by_cases hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1
  · let e := indefWeightUnitaryEquiv D τ₀ hindef w
    let ι₀ := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
    let u₀ (α : ι₀) : IndefWeightSpace F τ₀ w := e.symm (EuclideanSpace.basisFun ι₀ ℂ α)
    have htr_pt (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) :
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
            (poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h z z c.out c) =
          ∑ k : Fin n, ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ := by
      let A := poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h z z c.out c
      let A_eu : EuclideanSpace ℂ ι₀ →ₗ[ℂ] EuclideanSpace ℂ ι₀ :=
        (e.toLinearMap.comp A).comp e.symm.toLinearMap
      have htr_conj : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
          LinearMap.trace ℂ (EuclideanSpace ℂ ι₀) A_eu := by
        rw [show A = e.symm.toLinearMap.comp (e.toLinearMap.comp A) from by ext v; simp,
          LinearMap.trace_comp_comm']
      rw [htr_conj, LinearMap.trace_eq_sum_inner A_eu (EuclideanSpace.basisFun ι₀ ℂ)]
      have hterm_α (α : ι₀) :
          ⟪EuclideanSpace.basisFun ι₀ ℂ α, A_eu (EuclideanSpace.basisFun ι₀ ℂ α)⟫_ℂ =
            ∑ k : Fin n,
              ⟪e ((b k).1 z c.out), EuclideanSpace.basisFun ι₀ ℂ α⟫_ℂ *
              ⟪EuclideanSpace.basisFun ι₀ ℂ α, e ((T_sub (b k)).1 z c.out)⟫_ℂ := by
        let P_α : IndefQuatForms D τ₀ hsplit w K :=
          ⟨poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z (u₀ α),
           poincareSeries_mem_indefQuatForms D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z (u₀ α)⟩
        have hP_eval : A (u₀ α) = (T_sub P_α).1 z c.out :=
          poincareKernel_apply_eq D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h z z c.out c (u₀ α)
        have hTP : (T_sub P_α).1 z c.out =
            ∑ k : Fin n, peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b k) P_α • (T_sub (b k)).1 z c.out := by
          have h1 := congrArg (fun g : IndefQuatForms D τ₀ hsplit w K ↦ (T_sub g).1 z c.out) (hb_repr P_α)
          rw [map_sum] at h1
          simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at h1
          exact h1.symm
        have hcoeff (k : Fin n) : peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b k) P_α =
            ⟪e ((b k).1 z c.out), EuclideanSpace.basisFun ι₀ ℂ α⟫_ℂ := by
          have hsym := (peterssonCore D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK).conj_inner_symm (b k) P_α
          change starRingEnd ℂ (peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK P_α (b k)) =
            peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b k) P_α at hsym
          rw [← hsym, peterssonInner_poincareSeries D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z (u₀ α) (b k)]
          dsimp only [u₀]; rw [e.apply_symm_apply]; exact inner_conj_symm _ _
        change ⟪EuclideanSpace.basisFun ι₀ ℂ α, e (A (u₀ α))⟫_ℂ = _
        rw [hP_eval, hTP, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, inner_smul_right, hcoeff k]
      simp_rw [hterm_α]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have h1 := (inner_conj_symm (𝕜 := ℂ) (e ((b k).1 z c.out)) (EuclideanSpace.basisFun ι₀ ℂ α)).symm
      rw [h1, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]
      simp [RCLike.inner_apply, mul_comm]
    simp only [peterssonInner, finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hint_k (k : Fin n) : IntegrableOn (fun z : UpperHalfPlane ↦
        ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀))
        (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) :=
      integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK (b k) (T_sub (b k)) c
    have hint_sum (s : Finset (Fin n)) : IntegrableOn (fun z : UpperHalfPlane ↦
          ∑ k ∈ s, ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀))
          (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) ∧
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            ∑ k ∈ s, ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) =
          ∑ k ∈ s, ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hint_k a).add ih.1, (integral_add (hint_k a) ih.1).trans (by rw [ih.2])⟩
    rw [← (hint_sum Finset.univ).2]
    refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      fun z _ ↦ ?_
    rw [htr_pt c z, Finset.sum_mul]
  · push Not at hZ
    rcases hZ with ⟨u, hu, hne⟩
    have hbot : IndefQuatForms D τ₀ hsplit w K = ⊥ :=
      indefQuatForms_eq_bot_of_centralSign_ne_one D τ₀ hindef hsplit hw_ge hw_par hK ⟨u, hu, hne⟩
    have hzero : ∀ f : IndefQuatForms D τ₀ hsplit w K, f = 0 := fun f ↦
      Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ f.2))
    have hL : ∑ k : Fin n, peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b k) (T_sub (b k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hzero (T_sub (b k)), hzero (b k)]
        simp [peterssonInner, finsum_eq_sum_of_fintype]
    have hR : ∑ᶠ c : QuatCurveComponents D τ₀ K,
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
            (poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h z z c.out c) *
            (z.im : ℂ) ^ (w.k τ₀) = 0 := by
      have hnh : ¬ ∀ u ∈ centralStab D K, centralSign c_w u = 1 := fun h ↦ hne (h u hu)
      simp [poincareKernel, poincareKernelRight, hnh, finsum_eq_sum_of_fintype]
    rw [hL, hR]

end PoincareKernel

end Lib.HilbertGalois.Carayol
